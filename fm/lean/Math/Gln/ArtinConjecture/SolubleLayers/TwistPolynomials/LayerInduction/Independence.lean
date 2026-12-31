import Gln.ArtinConjecture.SolubleLayers.TwistPolynomials.LayerInduction.GaugeFixing
import Gln.ArtinConjecture.SolubleLayers.TwistPolynomials.LayerInduction.RankAlgebra
import Gln.ArtinConjecture.SolubleLayers.TwistPolynomials.Gauge
noncomputable section
namespace ArtinSoluble.G.LayerInduction
open Matrix Charts Sum
variable {F F' R R' P B Z Δ α β : Type} [Field F] [Field F'] [CommRing R] [CommRing R'] [Fintype P] [DecidableEq P] [Fintype B] [DecidableEq B]
  [Fintype Z] [DecidableEq Z] [CommGroup Δ] [Fintype Δ] [DecidableEq Δ] [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
  {cB : B → B} {cZ : Z → Z} {r : ℕ}

def mat (g : Pair B R) (a : α → B) (b : β → B) (f : α ⊕ β → B) : Matrix (α ⊕ β) (α ⊕ β) R :=
  of fun i j => i.elim (fun i => g false (a i) (f j)) fun i => g false (b i) (f j) - g true (b i) (f j)

def sumIndexedMatrix (G : Pair (B × Δ) R) (a : α → B) (b : β → B) (f : α ⊕ β → B) : Matrix ((α ⊕ β) × Δ) ((α ⊕ β) × Δ) R :=
  of fun i j => mat (fun e => of fun q q' => G e (q, i.2) (q', j.2)) a b f i.1 j.1

structure Rows (cB : B → B) (r : ℕ) (a : α → B) (b : β → B) (f : α ⊕ β → B) : Prop where
  card : Fintype.card β = r
  ia : Function.Injective a
  ib : Function.Injective b
  inj : Function.Injective f
  ne : ∀ i j, f j ≠ cB (a i)

def IndepU (cB : B → B) (r : ℕ) (G : Pair (B × Δ) R) : Prop :=
  ∀ (α β : Type) [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β] (a : α → B) (b : β → B) f, Rows cB r a b f → (sumIndexedMatrix G a b f).det ≠ 0

variable {a : α → B} {b : β → B} {f : α ⊕ β → B}

theorem det_sumIndexedMatrix_map (j : R →+* R') (G : Pair (B × Δ) R) : (sumIndexedMatrix (fun e => (G e).map j) a b f).det = j (sumIndexedMatrix G a b f).det := by
  rw [j.map_det]; congr 1; ext ⟨i | i, k⟩ x <;> simp [sumIndexedMatrix, mat]

theorem Rows.det_ne [Infinite F'] (h : Rows cB r a b f) (hc : Function.Involutive cB) (hr : Even r) {g : Pair B F} {U : Pair B F'}
    (hU : IsUniv cB r U) (s : ∀ H : Pair B F', SkewPair cB r H → Spec (ents g) (ents H)) : (mat g a b f).det ≠ 0 := by
  let M : Matrix B B F' := of fun x y => if ∃ i, a i = x ∧ f (inl i) = y then 1 else 0
  let H : Pair B F' := fun e => M - adj cB M - U false + U e
  have key : ∀ {K : Type} [Field K] (g : Pair B K), MvPolynomial.aeval (ents g)
      (mat (fun e => of fun x y => (.X (e, x, y) : MvPolynomial _ ℤ)) a b f).det = (mat g a b f).det := fun g => by
    rw [AlgHom.map_det]; congr 1; ext (i | i) j <;> simp [mat, ents]
  intro h0
  have := s H ⟨fun e => skew_iff.2 (by simp only [H, map_add, map_sub, adj_adj hc, skew_iff.1 (hU.skew _)]; abel),
    by simpa only [H, diff, add_sub_add_left_eq_sub] using hU.rank⟩ _ ((key g).trans h0)
  rw [key, show mat H a b f = fromBlocks 1 0 ((diff U).submatrix b (f ∘ inl)) ((diff U).submatrix b (f ∘ inr)) by
    ext (i | i) (j | j) <;> simp [mat, H, M, adj_apply, h.ne, h.ia.eq_iff, h.inj.eq_iff, diff, one_apply] <;> ring, det_fromBlocks_zero₁₂, det_one, one_mul] at this
  exact hU.det_ne hc hr h.card h.ib (h.inj.comp inr_injective) this

theorem Rows.det_ne_of_full [IsAlgClosed F] [Uncountable F] (h : Rows cB r a b f) (hc : Function.Involutive cB) (hr : Even r) (h2 : (2 : F) ≠ 0)
    (en : enough r ≤ Fintype.card {q // cB q = q}) {g : Pair B F} (rk : (diff g).rank ≤ r) (fu : Full cB r (polys g)) : (mat g a b f).det ≠ 0 := by
  obtain ⟨U, hU⟩ := exists_univ h2 hc r
  have gen := hU.general h2 hc hr en
  have s := fu U hU.toSkewPair
  obtain ⟨G, e, rG, sG⟩ := gen.exists_pair (a := polys g) (y := polys g) (y' := polys U) (fun f hf => hf F g rk) (by
    convert s.comp (Sum.elim id id) using 1 <;> ext (x | x) <;> rfl)
  have s1 : ∀ H : Pair B F, SkewPair cB r H → Spec (ents G) (ents H) := fun H hH => (sG.comp inl).trans (hU.spec H hH)
  obtain ⟨d, d0, hd⟩ := gen.unique (e ▸ s) rG rk e.symm
  obtain ⟨G, n, hd⟩ : ∃ G : Pair B F, (mat G a b f).det ≠ 0 ∧ ∀ e, g e = gauge d (G e) := by
    refine hd.elim (fun e => ⟨G, h.det_ne hc hr hU s1, e⟩) fun e => ⟨fun e => (G e)ᵀ, h.det_ne hc hr hU fun H hH => ?_, e⟩
    exact (s1 (fun e => (H e)ᵀ) ⟨fun e x y => hH.skew e y x, (rank_transpose (diff H)).trans_le hH.rank⟩).comp
      fun x : Bool × B × B => (x.1, x.2.2, x.2.1)
  rw [show mat g a b f = diagonal (fun i => d (Sum.elim a b i)) * mat G a b f * diagonal fun j => (d (f j))⁻¹ by
    ext (i | i) j <;> simp [mat, hd, gauge] <;> ring]
  simp [Finset.prod_eq_zero_iff, d0, n]

theorem above_mat {g : Pair B R} {G : Pair (B × Δ) R} (h : ∀ e, Above (g e) (G e)) : Above (mat g a b f) (sumIndexedMatrix G a b f) := by
  constructor <;> rintro (i | i) <;> simp [sumIndexedMatrix, mat, (h _).inv, (h _).push]

theorem Above.shift {g : Matrix B B F} {G} (h : Above (Δ := Δ) g G) {v} (hv : G *ᵥ v = 0) (d : Δ) : G *ᵥ (fun x => v (x.1, d * x.2)) = 0 := by
  ext ⟨q, k⟩
  refine .trans ?_ (congrFun hv (q, d * k))
  exact Fintype.sum_equiv (.prodCongr (.refl _) (.mulLeft d)) _ _ fun ⟨q', l⟩ => by simp [h.inv]

theorem Above.const {g : Matrix B B F} {G} (h : Above (Δ := Δ) g G) (hg : g.det ≠ 0) {v} (hv : G *ᵥ v = 0) (e : ∀ q k, v (q, k) = v (q, 1)) : v = 0 := by
  obtain ⟨u, rfl⟩ : ∃ u : B → F, v = fun x => u x.1 := ⟨fun q => v (q, 1), funext fun x => e _ _⟩
  rw [eq_zero_of_mulVec_eq_zero hg (v := u) (funext fun q => by
    simpa [mulVec, dotProduct, Fintype.sum_prod_type, ← Finset.sum_mul, h.push] using congrFun hv (q, 1))]; rfl

theorem Above.det_p {g : Matrix B B F} {G} (h : Above (Δ := Δ) g G) (hg : g.det ≠ 0) (p : ℕ) [Fact p.Prime] [CharP F p]
    (hp : Fintype.card Δ = p) : G.det ≠ 0 := by
  have := isCyclic_of_prime_card (Nat.card_eq_fintype_card.trans hp)
  obtain ⟨γ, hγ⟩ := IsCyclic.exists_monoid_generator (α := Δ)
  let T : Module.End F (B × Δ → F) := LinearMap.funLeft F F fun x => (x.1, γ * x.2)
  have hT : ∀ (n : ℕ) v x, (T ^ n) v x = v (x.1, γ ^ n * x.2) := fun n => by
    induction n with
    | zero => simp
    | succ n ih => intro v x; rw [pow_succ, Module.End.mul_apply, ih, pow_succ', mul_assoc]; rfl
  have Tp : T ^ p = 1 := LinearMap.ext fun v => funext fun x => by simp [hT, ← hp]
  have nil : (T - 1) ^ p = 0 := by simpa [Tp] using congrArg (Polynomial.aeval T) (sub_pow_char (p := p) (.X : Polynomial F) 1)
  have key : ∀ (n : ℕ) v, G *ᵥ v = 0 → ((T - 1) ^ n) v = 0 → v = 0 := fun n => by
    induction n with
    | zero => simp
    | succ n ih =>
      intro v hv e
      have : T v = v := sub_eq_zero.1 (ih (T v - v) (by rw [mulVec_sub, hv, sub_zero]; exact h.shift hv γ) (by rwa [pow_succ] at e))
      refine h.const hg hv fun q k => ?_
      obtain ⟨j, rfl⟩ := hγ k
      simpa [Module.End.pow_apply, Function.iterate_fixed this] using (hT j v (q, 1)).symm
  exact fun h0 => (exists_mulVec_eq_zero_iff.2 h0).elim fun v hv => hv.1 (key p v hv.2 (by simp [nil]))

structure Two (γ : Δ) : Prop where
  ne : γ ≠ 1
  all : ∀ k, k = 1 ∨ k = γ

theorem Two.sq {γ : Δ} (t : Two γ) : γ * γ = 1 := (t.all _).resolve_right (by simp [t.ne])
theorem Two.univ {γ : Δ} (t : Two γ) : Finset.univ = {1, γ} := by ext; simp [t.all]
theorem Two.sum {γ : Δ} (t : Two γ) (f : Δ → R) : ∑ k, f k = f 1 + f γ := by rw [t.univ, Finset.sum_pair t.ne.symm]
theorem Two.card {γ : Δ} (t : Two γ) : Fintype.card Δ = 2 := by rw [← Finset.card_univ, t.univ, Finset.card_pair t.ne.symm]

def om (γ : Δ) (G : Matrix (B × Δ) (B × Δ) R) : Matrix B B R := of fun q q' => G (q, 1) (q', 1) - G (q, 1) (q', γ)

theorem Above.det_two {g : Matrix B B R} {G} (h : Above g G) {γ : Δ} (t : Two γ) : G.det = g.det * (om γ G).det := by
  let e : B ⊕ B ≃ B × Δ := .ofBijective (Sum.elim (·, 1) (·, γ))
    ⟨by rintro (a | a) (b | b) <;> simp [t.ne, t.ne.symm], fun ⟨q, k⟩ => (t.all k).elim (fun e => ⟨inl q, by simp [e]⟩) fun e => ⟨inr q, by simp [e]⟩⟩
  have he : ⇑e = Sum.elim (·, 1) (·, γ) := rfl
  have h1 := fun q q' => h.inv q q' γ 1 1
  have h2 := fun q q' => h.inv q q' γ 1 γ
  simp only [mul_one, t.sq] at h1 h2
  have : fromBlocks 1 0 (-1) 1 * G.submatrix e e * fromBlocks 1 0 1 1 = fromBlocks g (G.submatrix e e).toBlocks₁₂ 0 (om γ G) := by
    conv_lhs => rw [← fromBlocks_toBlocks (G.submatrix e e), fromBlocks_multiply, fromBlocks_multiply]
    ext (i | i) (j | j) <;> simp [toBlocks₁₁, toBlocks₁₂, toBlocks₂₁, toBlocks₂₂, he, om, h1, h2, ← h.push _ _ 1, t.sum] <;> ring
  simpa using congrArg det this

theorem IndepU.indep {G : Pair (B × Δ) F} (h : IndepU cB r G) : Indep cB Prod.fst r G := by
  intro W X₁ X₂ e1 e2 dj u v
  obtain ⟨E⟩ : Nonempty (W ⊕ X₁ ≃ X₂) := Fintype.card_eq.1 (by simp [e1, e2])
  have := h W X₁ Subtype.val Subtype.val (fun i => E i) ⟨by simpa, Subtype.val_injective, Subtype.val_injective,
    Subtype.val_injective.comp E.injective, fun i j e => dj _ i.2 (e ▸ (E j).2)⟩
  obtain ⟨k, hk⟩ := mulVec_surjective_iff_isUnit.2 ((isUnit_iff_isUnit_det _).2 this.isUnit)
    fun x => x.1.elim (fun q : W => u (q.1, x.2)) fun q : X₁ => v (q.1, x.2)
  have e : ∀ (M : Matrix (B × Δ) (B × Δ) F) a, (M *ᵥ ∑ x, Pi.single ((E x.1).1, x.2) (k x)) a = ∑ x, M a (E x.1, x.2) * k x := by
    simp [mulVec_sum, mul_comm]
  refine ⟨_, fun a ha => ?_, fun a ha => (e _ _).trans (congrFun hk (inl ⟨_, ha⟩, a.2)), fun a ha => (e _ _).trans (congrFun hk (inr ⟨_, ha⟩, a.2))⟩
  rw [Finset.sum_apply]
  exact Finset.sum_eq_zero fun x _ => Pi.single_eq_of_ne (by rintro rfl; exact ha (E _).2) _

theorem IndepU.rank {G : Pair (B × Δ) F} (h : IndepU cB r G) (hb : Function.Injective b) (e : Fintype.card β = r) :
    Fintype.card Δ * r ≤ ((diff G).submatrix (Prod.map b id) (Prod.map b id)).rank := by
  let j : Empty ⊕ β ≃ β := Equiv.emptySum _ _
  have := rank_of_isUnit _ ((isUnit_iff_isUnit_det _).2 (h Empty β Empty.elim b (b ∘ j) ⟨e, fun a => a.elim, hb, hb.comp j.injective, by simp⟩).isUnit)
  refine le_trans (le_of_eq ?_) (rank_submatrix_le _ (Prod.map j id) (Prod.map j id))
  refine Eq.trans ?_ (this.symm.trans (congrArg Matrix.rank ?_))
  · simp [e, mul_comm]
  · ext ⟨i | i, k⟩ x; exacts [i.elim, rfl]

theorem rank_add (M N : Matrix B B F) : (M + N).rank ≤ M.rank + N.rank := by
  rw [Matrix.rank, mulVecLin_add]
  exact (Submodule.finrank_mono (LinearMap.range_add_le _ _)).trans (Submodule.finrank_add_le_finrank_add_finrank _ _)

theorem rank_smul (x : F) (M : Matrix B B F) : (x • M).rank ≤ M.rank := by simpa using rank_mul_le_right (x • 1 : Matrix B B F) M

theorem exists_raise (h2 : (2 : F) ≠ 0) (hc : Function.Involutive cB) (k : ℕ) {D : Matrix B B F} (hD : IsSkew cB D) {n : ℕ}
    (hn : n < Fintype.card B) (h : n ≤ D.rank + 2 * k) : ∃ M, IsSkew cB M ∧ M.rank ≤ 2 * k ∧ n ≤ (D + M).rank := by
  have add : ∀ {M N : Matrix B B F}, IsSkew cB M → IsSkew cB N → IsSkew cB (M + N) := fun h h' a b => by simp [h a b, h' a b, add_comm]
  have nul : ∀ M : Matrix B B F, M.rank + Module.finrank F (LinearMap.ker M.mulVecLin) = Fintype.card B := fun M =>
    M.mulVecLin.finrank_range_add_finrank_ker.trans (by simp)
  induction k generalizing D with
  | zero => exact ⟨0, by simpa [IsSkew] using h⟩
  | succ k ih =>
    by_cases h0 : n ≤ D.rank
    · exact ⟨0, by simpa [IsSkew]⟩
    have n1 := nul D
    have ex : ∀ ℓ : (B → F) →ₗ[F] F, ∃ v a, D *ᵥ v = 0 ∧ ℓ v = 0 ∧ v a ≠ 0 := fun ℓ => by
      obtain ⟨v, h1, h2⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
        (LinearMap.ker_ne_bot_of_finrank_lt (f := ℓ ∘ₗ (LinearMap.ker D.mulVecLin).subtype) (by rw [Module.finrank_self]; omega))
      obtain ⟨a, ha⟩ := Function.ne_iff.1 (show v.1 ≠ 0 by simpa using h2)
      exact ⟨v, a, v.2, h1, ha⟩
    obtain ⟨u, a, hu, -, ua⟩ := ex 0
    obtain ⟨v, b, hv, va : v a = 0, vb⟩ := ex (.proj a)
    obtain ⟨N, sN, rN, hN⟩ : ∃ N : Matrix B B F, IsSkew cB N ∧ N.rank ≤ 2 ∧ ∀ x, N *ᵥ x = Pi.single (cB a) (x b) - Pi.single (cB b) (x a) := by
      refine ⟨vecMulVec (Pi.single (cB a) 1) (Pi.single b 1) + vecMulVec (-Pi.single (cB b) 1) (Pi.single a 1), fun x y => ?_,
        (rank_add _ _).trans (add_le_add (rank_vecMulVec_le _ _) (rank_vecMulVec_le _ _)), fun x => ?_⟩
      · simp only [Matrix.add_apply, vecMulVec_apply, Pi.neg_apply, Pi.single_apply, hc.eq_iff, hc _]; ring
      · rw [add_mulVec, vecMulVec_mulVec, vecMulVec_mulVec]; ext i; simp [Pi.single_apply, sub_eq_add_neg]
    have left : ∀ u x, D *ᵥ u = 0 → (u ∘ cB) ⬝ᵥ D *ᵥ x = 0 := fun u x hu => by
      rw [dotProduct_mulVec, show (u ∘ cB) ᵥ* D = 0 from funext (hc.surjective.forall.2 fun i => ?_), zero_dotProduct]
      simp only [vecMul, dotProduct]
      rw [← hc.bijective.sum_comp]
      simpa [hD _ _, hc _, mulVec, dotProduct, mul_comm] using congrFun hu i
    have ker : ∀ x, (D + N) *ᵥ x = 0 → x b = 0 ∧ D *ᵥ x = 0 := fun x hx => by
      rw [add_mulVec, hN] at hx
      have xa : x a = 0 := by simpa [left v x hv, hc _, va, vb] using congrArg ((v ∘ cB) ⬝ᵥ ·) hx
      have xb : x b = 0 := by simpa [left u x hu, hc _, xa, ua] using congrArg ((u ∘ cB) ⬝ᵥ ·) hx
      simpa [xa, xb] using hx
    have := Submodule.finrank_lt_finrank_of_lt (s := LinearMap.ker (D + N).mulVecLin) (t := LinearMap.ker D.mulVecLin)
      (SetLike.lt_iff_le_and_exists.2 ⟨fun x hx => (ker x hx).2, v, hv, fun h => vb (ker v h).1⟩)
    have n2 := nul (D + N)
    obtain ⟨_, -, -, _, -⟩ := exists_wedges h2 hc hD
    obtain ⟨_, -, -, _, -⟩ := exists_wedges h2 hc (add hD sN)
    obtain ⟨M, m1, m2, m3⟩ := ih (add hD sN) (by omega)
    exact ⟨N + M, add sN m1, (rank_add _ _).trans (by omega), by rwa [← add_assoc]⟩

theorem Normal.sl {π : P → B} {m : F} {g g' : Matrix (B ⊕ Z) (B ⊕ Z) F} {G} (h : Normal π m g G) (t : Z → F)
    (s : SatisfiesResolventIdentity g (diagonal (Sum.elim 0 fun z => m * t z)) g') : ∃ G', SatisfiesResolventIdentity G (diagonal (Sum.elim 0 t)) G' ∧
      ∀ w x, G' (inl w) (inl x) = G (inl w) (inl x) - ∑ z, g' (inl (π w)) (inr z) * t z * g (inr z) (inl (π x)) := by
  refine ⟨fromBlocks (of fun w x => G (inl w) (inl x) - ∑ z, g' (inl (π w)) (inr z) * t z * g (inr z) (inl (π x)))
    (g'.submatrix (inl ∘ π) inr) (g'.submatrix inr (inl ∘ π)) (m • g'.submatrix inr inr), sl_diag.2 ?_, fun _ _ => rfl⟩
  rintro (a | a) (b | b) <;> simp [h.inrInrEq, h.wz, h.zw] <;> (conv_rhs => rw [← sl_diag.1 s]) <;>
    simp [mul_add, Finset.mul_sum] <;> exact Finset.sum_congr rfl fun _ _ => by ring

def free (G : Pair (P ⊕ Z) R) : Pair P R := fun e => (G e).toBlocks₁₁

def subst (g H : Pair B F) (G : Pair (B × Δ) F) : Pair (B × Δ) F :=
  fun e => of fun w x => G e w x + (H e w.1 x.1 - g e w.1 x.1) * (Fintype.card Δ : F)⁻¹

structure IndependenceSetting (c : B × Δ → B × Δ) (cB : B → B) (cZ : Z → Z) (r : ℕ) (g : Pair (B ⊕ Z) F) (G : Pair (B × Δ ⊕ Z) F) : Prop where
  cover : Cover c cB Prod.fst (Fintype.card Δ)
  even : Even r
  two : (2 : F) ≠ 0
  normal : ∀ e, Normal Prod.fst (Fintype.card Δ : F) (g e) (G e)
  above : ∀ e, Above (free g e) (free G e)
  pair : SkewPair cB r (free g)
  skew : ∀ e, IsSkew c (free G e)
  dom : (∀ M : Matrix B B F, IsSkew cB M → ∃ t : Z → F, (∀ z, t (cZ z) = -t z) ∧ ∀ e, (g e).toBlocks₁₂ * diagonal t * (g e).toBlocks₂₁ = M) ∧
    ∀ f : MvPolynomial (Bool × B × B) F, (∀ t : Z → F, (∀ z, t (cZ z) = -t z) → (∀ e, ev (pminor (g e)) (Sum.elim 0 t) ≠ 0) →
      f.eval (ents fun e => (matrixResolventSlope (g e) (Sum.elim 0 t)).toBlocks₁₁) = 0) → ∀ H : Pair B F, SkewPair cB r H → f.eval (ents H) = 0

theorem reg_subst (g : Pair B F) (G : Pair (B × Δ) F) (x e) : HasRegularEntries x fun y => subst g (pairOfEntryList y) G e := fun a b =>
  add_mem ((reg x).algebraMap_mem (G e a b)) (mul_mem (sub_mem (reg_apply (e, a.1, b.1)) ((reg x).algebraMap_mem (g e a.1 b.1))) ((reg x).algebraMap_mem _))

namespace IndependenceSetting
variable {c : B × Δ → B × Δ} {g : Pair (B ⊕ Z) F} {G : Pair (B × Δ ⊕ Z) F} (S : IndependenceSetting c cB cZ r g G)
include S

theorem cl (m0 : (Fintype.card Δ : F) ≠ 0) {H : Pair B F} (hH : SkewPair cB r H) :
    InZariskiClosure {y | ∃ t : Z → F, (∀ z, t (cZ z) = -t z) ∧ ∀ e, (∃ g', SatisfiesResolventIdentity (g e) (diagonal (Sum.elim 0 t)) g' ∧ g'.toBlocks₁₁ = pairOfEntryList y e) ∧
      ∃ G', SatisfiesResolventIdentity (G e) (diagonal (Sum.elim 0 fun z => t z / Fintype.card Δ)) G' ∧ G'.toBlocks₁₁ = subst (free g) (pairOfEntryList y) (free G) e} (ents H) := by
  refine fun f hf => S.dom.2 f (fun t ht h0 => hf _ ⟨t, ht, fun e => ?_⟩) H hH
  have s : SatisfiesResolventIdentity (g e) (diagonal (Sum.elim 0 t)) (matrixResolventSlope (g e) (Sum.elim 0 t)) := sl_iff.2 ⟨by rw [← ev_pminor]; exact h0 e, rfl⟩
  obtain ⟨G', h1, h2⟩ := (S.normal e).sl (g' := matrixResolventSlope (g e) (Sum.elim 0 t)) (fun z => t z / Fintype.card Δ) (by simpa only [mul_div_cancel₀ _ m0] using s)
  refine ⟨⟨_, s, rfl⟩, G', h1, ?_⟩
  ext w x
  simp only [toBlocks₁₁, subst, free, pairOfEntryList, ents, of_apply, h2]
  rw [← sl_diag.1 s (inl w.1) (inl x.1)]
  simp [sub_eq_add_neg, Finset.sum_mul]
  exact Finset.sum_congr rfl fun _ _ => by ring

theorem limit (m0 : (Fintype.card Δ : F) ≠ 0) {H : Pair B F} (hH : SkewPair cB r H) :
    Translates cB Prod.fst (Limit c cZ G) (subst (free g) H (free G)) := fun C hC => by
  refine (isLim_limit c cZ G).congr (H := subst (free g) (fun e => H e + (Fintype.card Δ : F) • C) (free G)) ?_
    fun e a _ b _ => by simp [subst]; field_simp; ring
  refine (S.cl m0 (H := fun e => H e + (Fintype.card Δ : F) • C) ⟨fun e a b => by simp [hH.skew e a b, hC a b, add_comm], by simpa [diff] using hH.rank⟩).map
    (fun y => ents (subst (free g) (pairOfEntryList y) (free G))) (fun s => reg_subst _ _ _ _ _ _) (.of_forall fun y ⟨t, ht, h⟩ => ?_)
  exact ⟨Sum.elim 0 fun z => t z / Fintype.card Δ, by simp [ht, neg_div], by simp, fun e => (h e).2.imp fun G' h => ⟨h.1, fun a _ b _ => congrFun₂ h.2 a b⟩⟩

theorem translates : Translates cB Prod.fst (Limit c cZ G) (free G) := fun C hC => by
  by_cases m0 : (Fintype.card Δ : F) = 0
  · obtain ⟨t, ht, h⟩ := S.dom.1 C hC
    refine fun f hf => hf _ ⟨Sum.elim 0 (-t), by simp [ht], by simp, fun e => ?_⟩
    refine ((S.normal e).sl (g' := g e) (-t) (sl_diag.2 (by simp [m0]))).imp fun G' h' => ⟨h'.1, fun a _ b _ => ?_⟩
    rw [h'.2, ents, Matrix.add_apply, submatrix_apply, ← h e, mul_apply]
    simp [free, toBlocks₁₁, toBlocks₁₂, toBlocks₂₁]
  · exact (isLim_limit c cZ G).congr (S.limit m0 S.pair C hC) (by simp [subst])

theorem rank_omega_block_le [Infinite F] {γ : Δ} (t : Two γ) (hI : 2 * r + 2 ≤ Nat.card {q // cB q = q}) (bd : ¬ Attains c (Limit c cZ G) (2 * r + 2)) :
    (diff fun e => om γ (free G e)).rank ≤ r := by
  obtain ⟨s, s1, s2, -⟩ := S.cover.section (X := ∅) (by simp [Loose])
  have h2 := S.two
  let D := (2 : F) • (diff (free G)).submatrix s s - diff (free g)
  let E : Matrix B B F := diagonal fun q => if (s q).2 = 1 then 1 else -1
  rw [show (diff fun e => om γ (free G e)) = E * D * E by
    ext q q'
    have h1 := fun e => (S.above e).inv q q' γ 1 1
    have h3 := fun e => (S.above e).inv q q' γ 1 γ
    simp only [mul_one, t.sq] at h1 h3
    have : ∀ q, s q = (q, 1) ∨ s q = (q, γ) := by simp [Prod.ext_iff, s1, t.all]
    rcases this q with e | e <;> rcases this q' with e' | e' <;>
      simp [E, D, diff, om, e, e', t.ne, h1, h3, ← (S.above _).push q q' 1, t.sum] <;> ring]
  refine (rank_mul_le_left _ _).trans ((rank_mul_le_right _ _).trans (not_lt.1 fun hr => bd ?_))
  obtain ⟨k, hk⟩ := S.even
  obtain ⟨M, m1, m2, m3⟩ := exists_raise S.two S.cover.invB k (D := D) (n := 2 * r + 1)
    (fun a b => by simp [D, s2, skew_diff S.skew (s a) (s b), skew_diff S.pair.skew a b]; ring)
    (hI.trans ((Finite.card_subtype_le _).trans_eq Nat.card_eq_fintype_card)) (by omega)
  have hH : SkewPair cB r fun e => cond e 0 M := ⟨Bool.forall_bool.2 ⟨m1, by simp [IsSkew]⟩, by simp [diff]; omega⟩
  refine attains_of_loose (isLim_limit c cZ G) S.cover S.two (fun e a b => ?_) (S.limit (by simpa [t.card]) hH) ⟨r + 1, by ring⟩ hI
    (X := Set.range s) (a := s) (b := s) ?_ (by simp) (by simp) (Nat.succ_le_succ (m3.trans (le_trans (le_of_eq ?_) (rank_smul 2 _))))
  · simp only [subst, of_apply, S.cover.comm, S.skew e a b, S.pair.skew e a.1 b.1, hH.skew e a.1 b.1]; ring
  · rintro _ ⟨q, rfl⟩ _ ⟨q', rfl⟩; simp +contextual [← s2, s1]
  · congr 1; ext q q'; simp [D, diff, subst, s1, t.card]; field_simp; ring

end IndependenceSetting
end ArtinSoluble.G.LayerInduction
