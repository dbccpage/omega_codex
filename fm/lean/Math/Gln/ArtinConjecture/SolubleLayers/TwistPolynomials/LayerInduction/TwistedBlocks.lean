import Gln.ArtinConjecture.SolubleLayers.TwistPolynomials.LayerInduction.Independence
noncomputable section
namespace ArtinSoluble.G.LayerInduction
open Matrix Charts Sum
variable {F P B Δ σ σ' : Type} [Field F] [Fintype P] [DecidableEq P] [Fintype B] [DecidableEq B] [CommGroup Δ] [Fintype Δ] [DecidableEq Δ]
  {cB : B → B} {r : ℕ}

theorem spec_poly {x x' : σ → F} (s : Spec x x') (f : σ' → MvPolynomial σ ℤ) {y y' : σ' → F} (h : ∀ i, (f i).aeval x = y i)
    (h' : ∀ i, (f i).aeval x' = y' i) : Spec y y' := fun g => by
  simpa only [MvPolynomial.aeval_bind₁, h, h'] using s (MvPolynomial.bind₁ f g)

theorem spec_eq {x x' : σ → F} (s : Spec x x') (f g : MvPolynomial σ ℤ) : f.aeval x = g.aeval x → f.aeval x' = g.aeval x' := by
  have := s (f - g)
  rwa [map_sub, map_sub, sub_eq_zero, sub_eq_zero] at this

theorem general_equiv {H : Pair B F} (h : General r H) (E : P ≃ B) : General r fun e => (H e).submatrix E E := by
  obtain ⟨k, T, _, _, _, _, c, π, I, H₀, h1, h2, h3, h4, h5, h6, h7⟩ := h.spec
  refine ⟨fun e => ⟨(h.rigid e).four.trans (Nat.card_congr E).ge, fun X n n' th => ?_⟩, (rank_submatrix_le (diff H) E E).trans h.rank_le,
    k, T, _, ‹_›, ‹_›, ‹_›, c, π ∘ E, I, fun e => (H₀ e).submatrix E E, h1, h2, h3.comp E.surjective, h4, h5,
    fun C hC => (h6 C hC).comp fun x : Bool × P × P => (x.1, E x.2.1, E x.2.2), fun X s e => ?_⟩
  · exact (h.rigid e).no_cut _ (n.preimage E.symm.surjective) (n'.preimage E.symm.surjective)
      fun a ha a' ha' b hb b' hb' => by simpa using th _ ha _ ha' _ hb _ hb'
  · obtain ⟨a, b, m, d⟩ := h7 X s e
    exact ⟨E.symm ∘ a, E.symm ∘ b, by simpa using m, fun z => d (.trans (congrArg det (by ext; simp [diff])) z)⟩

def Twisted (u v : Δ → F) (x : F) : Prop :=
  ∃ θ : Δ → F, (∀ k, θ k ^ Fintype.card Δ = 1) ∧ ∑ k, θ k = 0 ∧ (∑ k, u k * θ k) * ∑ k, v k * θ k = x

variable [IsAlgClosed F]

open MvPolynomial in
theorem twisted_spec {x x' : σ → F} (s : Spec x x') (u v : Δ → MvPolynomial σ ℤ) (f : MvPolynomial σ ℤ) :
    Twisted (fun k => (u k).aeval x) (fun k => (v k).aeval x) (f.aeval x) → Twisted (fun k => (u k).aeval x') (fun k => (v k).aeval x') (f.aeval x') := by
  rintro ⟨θ, h1, h2, h3⟩
  obtain ⟨θ', s⟩ := s.extend θ fun k => .of_pow (Fintype.card_pos (α := Δ)) (by rw [h1]; exact isIntegral_one)
  exact ⟨θ', fun k => by simpa [h1] using spec_eq s (X (inr k) ^ Fintype.card Δ) 1, by simpa [h2] using s (∑ k, X (inr k)), by
    let m : (Δ → MvPolynomial σ ℤ) → MvPolynomial (σ ⊕ Δ) ℤ := fun u => ∑ k, rename inl (u k) * X (inr k)
    have hm : ∀ u (x : σ → F) θ, (m u).aeval (Sum.elim x θ) = ∑ k, (u k).aeval x * θ k := fun u x θ =>
      (map_sum _ _ _).trans (Finset.sum_congr rfl fun k _ => by rw [map_mul, aeval_rename, aeval_X]; rfl)
    simpa [aeval_rename, h3, hm] using spec_eq s (m u * m v) (rename inl f)⟩

theorem Above.transpose {g : Matrix B B F} {G} (h : Above (Δ := Δ) g G) : Above gᵀ Gᵀ :=
  ⟨fun _ _ _ _ _ => h.inv .., fun q q' k => (circ_sum (fun k l => G (q', k) (q, l)) (h.inv _ _) k k).trans (h.push ..)⟩

theorem above_diff {g : Pair B F} {G : Pair (B × Δ) F} (h : ∀ e, Above (g e) (G e)) : Above (diff g) (diff G) := by
  constructor <;> simp [diff, (h _).inv, (h _).push]

variable [CharZero F]

theorem Above.rank {g : Matrix B B F} {G} (h : Above (Δ := Δ) g G) :
    G.rank = g.rank + ((Fintype.card Δ : F) • G - g.submatrix Prod.fst Prod.fst).rank := by
  have m0 : (Fintype.card Δ : F) ≠ 0 := by simp
  refine le_antisymm ?_ ?_
  · refine le_trans ?_ ((rank_add _ _).trans (add_le_add (rank_submatrix_le g Prod.fst Prod.fst) le_rfl))
    simpa using rank_smul (Fintype.card Δ : F)⁻¹ ((Fintype.card Δ : F) • G)
  let E : Matrix (B × Δ) (B × Δ) F := (1 : Matrix B B F).submatrix Prod.fst Prod.fst
  have GE : G * E = g.submatrix Prod.fst Prod.fst := by ext ⟨q, k⟩ x; simp [E, mul_apply, one_apply, Fintype.sum_prod_type_right, h.push]
  have EG : E * G = g.submatrix Prod.fst Prod.fst := by
    ext x ⟨q, k⟩; simpa [E, mul_apply, one_apply, Fintype.sum_prod_type_right] using h.transpose.push q x.1 k
  have Eg : E * g.submatrix (Prod.fst : B × Δ → B) (Prod.fst : B × Δ → B) = (Fintype.card Δ : F) • g.submatrix Prod.fst Prod.fst := by
    ext x y; simp [E, mul_apply, one_apply, Fintype.sum_prod_type]
  have le : g.rank ≤ _ := rank_submatrix_le (g.submatrix (Prod.fst : B × Δ → B) (Prod.fst : B × Δ → B)) (·, 1) (·, 1)
  refine (add_le_add le le_rfl).trans ?_
  generalize g.submatrix (Prod.fst : B × Δ → B) (Prod.fst : B × Δ → B) = N at *
  generalize (Fintype.card Δ : F) = m at *
  unfold Matrix.rank
  rw [← Submodule.finrank_sup_add_finrank_inf_eq, (Submodule.eq_bot_iff (_ ⊓ _)).2, finrank_bot, add_zero]
  · refine Submodule.finrank_mono (sup_le ?_ ?_) <;> rintro _ ⟨v, rfl⟩
    exacts [⟨E *ᵥ v, by simp [GE]⟩, ⟨m • v - E *ᵥ v, by simp [GE, mulVec_sub, mulVec_smul]⟩]
  · rintro _ ⟨⟨u, rfl⟩, v, e⟩
    have : E *ᵥ (m • G - N) *ᵥ v = E *ᵥ N *ᵥ u := congrArg _ e
    simpa [mul_sub, EG, Eg, smul_mulVec, m0] using this.symm

variable [Uncountable F]

theorem not_thin (hc : Function.Involutive cB) (hp : (Fintype.card Δ).Prime) (new : ∀ q, ∃ q', q' ≠ q ∧ q' ≠ cB q) {g : Matrix B B F} {G}
    (ab : Above (Δ := Δ) g G) (va : Varies cB G) {X : Set (B × Δ)} (n : X.Nontrivial) (n' : Xᶜ.Nontrivial) :
    ¬ ∀ C, IsSkew cB C → Thin (G + C.submatrix Prod.fst Prod.fst) X := by
  obtain ⟨U, hU⟩ := exists_univ (two_ne_zero' F) hc 0
  have key : ∀ {g : Matrix B B F} {G} {X : Set (B × Δ)}, Above g G → Varies cB G → X.Nontrivial →
      (∀ C, IsSkew cB C → Thin (G + C.submatrix Prod.fst Prod.fst) X) → ∃ a ∈ X, ∃ a' ∈ X, a.1 ≠ a'.1 := by
    rintro g G X ab va ⟨⟨q, k⟩, ha, ⟨q₁, k'⟩, ha', n⟩ th
    by_contra! H
    obtain rfl : q = q₁ := H _ ha _ ha'
    obtain ⟨q', n1, n2⟩ := new q
    obtain ⟨x, hx⟩ := circ_const hp (fun k l => G (q, k) (q', l)) (ab.inv _ _) (k := k) (k' := k') (by simpa using n) fun l => by
      have : ∑ l', (G (q, k) (q', l') - G (q, k') (q', l')) = ∑ _l : Δ, (G (q, k) (q', l) - G (q, k') (q', l)) := Finset.sum_congr rfl fun l' _ => by
        have t := fun C hC => th C hC _ ha _ ha' (q', l') (fun h => n1 (H _ h _ ha)) (q', l) fun h => n1 (H _ h _ ha)
        have t0 := t 0 (by simp [IsSkew])
        simp only [Matrix.add_apply, submatrix_apply, Matrix.zero_apply] at t t0
        exact mul_left_cancel₀ (hU.ne_zero hc true n2) (by linear_combination t _ (hU.skew true) - t0)
      rw [Finset.sum_const] at this
      simpa [ab.push, sub_eq_zero] using this
    exact (va q q' n1 n2 x).1 hx
  intro th
  obtain ⟨a, ha, a', ha', na⟩ := key ab va n th
  obtain ⟨b, hb, b', hb', nb⟩ := key ab.transpose (fun q q' h h' x => (va q q' h h' x).symm) n' fun C hC a ha a' ha' b hb b' hb' =>
    (th Cᵀ (fun x y => hC y x) b (not_not.1 hb) b' (not_not.1 hb') a ha a' ha').trans (mul_comm _ _)
  have t := fun x : F => th (x • U true) (fun i j => by simp [hU.skew _ i j]) a ha a' ha' b hb b' hb'
  simp only [Matrix.add_apply, submatrix_apply, Matrix.smul_apply, smul_eq_mul] at t
  exact hU.minor_ne hc true na nb (by linear_combination (t 1 + t (-1)) / 2 - t 0)

theorem exists_step (hc : Function.Involutive cB) (hp : (Fintype.card Δ).Prime) (en : enough (Fintype.card Δ * r) ≤ Fintype.card {q // cB q = q})
    {g₀ : Pair B F} {G₀ : Pair (B × Δ) F} (ab : ∀ e, Above (g₀ e) (G₀ e)) (va : ∀ e, Varies cB (G₀ e)) (pr : SkewPair cB r g₀)
    (ind : IndepU cB r G₀) (rk : (diff G₀).rank ≤ Fintype.card Δ * r) {a : Bool → Finset (B × Δ) → F} {b : Bool → Finset B → F}
    (sp : ∀ H, SkewPair cB r H → Spec (Sum.elim a.uncurry b.uncurry) (Sum.elim (polys (subst g₀ H G₀)) (polys H)))
    (inC : InC (Fintype.card Δ * r) a.uncurry) (inv : ∀ e (d : Δ), part (Prod.map id (d * ·)) (a e) = a e) [Fintype σ] (s₀ : σ)
    (art : ∀ e, ∃ f : σ → Finset B → F, f s₀ = b e ∧ (∀ s, f s ∅ = 1) ∧ ∀ t, ev (a e) (t ∘ Prod.fst) = ∏ s, ev (f s) t) :
    ∃ (G : Pair (B × Δ) F) (g : Pair B F), General (Fintype.card Δ * r) G ∧ (diff g).rank ≤ r ∧
      ∀ e, Above (g e) (G e) ∧ pminor (G e) = a e ∧ pminor (g e) = b e := by
  have m0 : (Fintype.card Δ : F) ≠ 0 := by simp
  have big : 4 ≤ Fintype.card B := le_trans (by unfold enough; omega) (en.trans (Fintype.card_subtype_le _))
  have new : ∀ q, ∃ q', q' ≠ q ∧ q' ≠ cB q := fun q => by
    simpa using Finset.exists_mem_notMem_of_card_lt_card (s := {q, cB q}) (t := .univ) (Finset.card_le_two.trans_lt (by simp; omega))
  let T := fun (C : Matrix B B F) e => G₀ e + C.submatrix Prod.fst Prod.fst
  obtain ⟨C, hC, sC⟩ : ∃ C, IsSkew cB C ∧ ∀ C', IsSkew cB C' → Spec (ents (T C)) (ents (T C')) := by
    obtain ⟨t, ht⟩ := exists_generic (σ' := B × B) (ents G₀)
    exact ⟨of fun q q' => t (q, q') - t (cB q', cB q), fun _ _ => by simp [hc _], fun C hC => spec_poly (ht F _ (fun x => C x.1 x.2 / 2) (.refl _))
      (fun x => .X (inl x) + (.X (inr (x.2.1.1, x.2.2.1)) - .X (inr (cB x.2.2.1, cB x.2.1.1)))) (fun x => by simp [T, ents])
      fun x => by simp [T, ents, hC _ _, neg_div]⟩
  have dT : diff (T C) = diff G₀ := by simp [diff, T]
  have gen : General (Fintype.card Δ * r) (T C) := by
    refine ⟨fun e => ⟨?_, fun X n n' th => not_thin hc hp new (ab e) (va e) n n' fun C' hC' x hx x' hx' y hy y' hy' => ?_⟩, dT ▸ rk,
      F, B, _, ‹_›, ‹_›, ‹_›, cB, Prod.fst, Finset.univ.filter (fun q => cB q = q), G₀, two_ne_zero, hc, Prod.fst_surjective, by simp,
      by rwa [← Fintype.card_subtype], sC, fun X _ e => ?_⟩
    · simpa using big.trans (Nat.le_mul_of_pos_right _ hp.pos)
    · have := sC C' hC' (.X (e, x, y) * .X (e, x', y') - .X (e, x, y') * .X (e, x', y))
      simp only [map_sub, map_mul, MvPolynomial.aeval_X, sub_eq_zero] at this
      exact this (th x hx x' hx' y hy y' hy')
    · obtain ⟨Y, s, eY⟩ := Finset.exists_subset_card_eq ((Nat.le_mul_of_pos_left r hp.pos).trans e.ge)
      obtain ⟨x, y, h⟩ := (le_rank_iff _ _).1 (ind.rank (β := Y) Subtype.val_injective (by simpa))
      exact ⟨Prod.map Subtype.val id ∘ x, Prod.map Subtype.val id ∘ y, fun i => ⟨s (x i).1.2, s (y i).1.2⟩, h⟩
  have s := sp (fun e => g₀ e + (Fintype.card Δ : F) • C) ⟨fun e a b => by simp [pr.skew e a b, hC a b, add_comm], by simpa [diff] using pr.rank⟩
  rw [show subst g₀ (fun e => g₀ e + (Fintype.card Δ : F) • C) G₀ = T C by ext; simp [subst, T]; field_simp] at s
  obtain ⟨G, eG, rG, sG, iG⟩ := gen.exists_invariant inC s
  have eG' : ∀ e, pminor (G e) = a e := fun e => funext fun J => congrFun eG (e, J)
  have iG' : ∀ e q q' d k l, G e (q, d * k) (q', d * l) = G e (q, k) (q', l) := fun e q q' d k l =>
    congrFun₂ (iG (.prodCongr (.refl _) (.mulLeft d)) (fun e => congrFun (inv e d)) (fun e => by ext ⟨_, _⟩ ⟨_, _⟩; simp [T, (ab e).inv]) e) (q, k) (q', l)
  obtain ⟨g, ag⟩ : ∃ g : Pair B F, ∀ e, Above (g e) (G e) := ⟨fun e => of fun q q' => ∑ l, G e (q, l) (q', 1),
    fun e => ⟨iG' e, fun q q' k => (circ_sum (fun k l => G e (q, k) (q', l)) (iG' e q q') 1 k).symm⟩⟩
  have sG' : Spec (ents G) (ents (T C)) := sG.comp inl
  refine ⟨G, g, gen.of_spec sG' rG, ?_, fun e => ⟨ag e, eG' e, ?_⟩⟩
  · let N := fun (g : Pair B F) (G : Pair (B × Δ) F) e => (Fintype.card Δ : F) • G e - (g e).submatrix Prod.fst Prod.fst
    have hN : ∀ {g G}, (∀ e, Above (g e) (G e)) → (diff G).rank = (diff g).rank + (diff (N g G)).rank := fun h => by
      rw [(above_diff h).rank]; congr 2; ext; simp [N, diff]; ring
    have : Spec (ents (N g G)) (ents (N g₀ G₀)) := spec_poly sG' (fun x => Fintype.card Δ * .X x - ∑ l, .X (x.1, x.2.1, (x.2.2.1, l)))
      (fun ⟨e, ⟨_, _⟩, _⟩ => by simp [N, ents, (ag e).push]) fun ⟨e, ⟨_, _⟩, _⟩ => by simp [N, T, ents, Finset.sum_add_distrib, (ab e).push]; ring
    have h1 := gen.rank_eq
    rw [dT] at h1
    have := this.rank_le; have := hN ag; have := hN ab; have := pr.rank; omega
  obtain ⟨f, f0, f1, hf⟩ := art e
  obtain ⟨U, hU⟩ := exists_univ (two_ne_zero' F) hc r
  have U0 : ∀ {i j}, j ≠ cB i → U e i j * U e j i ≠ 0 := fun n => mul_ne_zero (hU.ne_zero hc e n) (hU.ne_zero hc e (mt hc.eq_iff.2 n.symm))
  have con : Connected (f s₀) := f0 ▸ (connected_of_bracket_ne_zero (a := pminor (U e)) det_isEmpty fun X ⟨i, hi⟩ ⟨j, hj⟩ => by
    obtain ⟨i, hi, j, hj, n⟩ : ∃ i ∈ X, ∃ j ∉ X, j ≠ cB i := by
      obtain ⟨k, n, n'⟩ := new i
      have := hc.injective.ne n
      rw [Finset.mem_compl] at hj; clear * - hi hj this n'; by_cases k ∈ X <;> grind
    exact ⟨i, hi, j, hj, by rw [bracket_principalMinor _ (ne_of_mem_of_not_mem hi hj)]; exact neg_ne_zero.2 (U0 n)⟩).of_spec (a := b e)
      ((sp U hU.toSkewPair).comp fun J => inr (e, J))
  have : Nontrivial B := Fintype.one_lt_card_iff_nontrivial.1 (by omega)
  have := Fintype.ofFinite (Δ →* Fˣ)
  have bl := (blocks (η := fun θ : Δ →* Fˣ => (Units.coeHom F).comp θ) (fun _ _ h => MonoidHom.ext fun k => Units.ext (DFunLike.congr_fun h k))
    (by simpa only [Nat.card_eq_fintype_card] using CommGroup.card_monoidHom_of_hasEnoughRootsOfUnity Δ F) (iG' e)).1
  simp only [eG', hf] at bl
  obtain ⟨θ, hθ⟩ := Connected.factor f1 (by intro; exact det_isEmpty) bl con
  rw [f0] at hθ
  generalize (Units.coeHom F).comp θ = ϑ at hθ
  obtain rfl | n1 := eq_or_ne ϑ 1
  · rw [← hθ]; congr 1; ext; simp [(ag e).push]
  obtain ⟨i⟩ : Nonempty B := inferInstance
  obtain ⟨j, n, n'⟩ := new i
  have hb : ∀ (x : Bool × (B × Δ) × (B × Δ) → F) (b : Bool → Finset B → F),
      MvPolynomial.aeval (R := ℤ) (Sum.elim x b.uncurry) (-br (fun J => .X (inr (e, J))) i j) = -br (b e) i j := by simp [br]
  have t1 := twisted_spec (x' := Sum.elim (ents (T C)) (fun e => pminor (g₀ e + (Fintype.card Δ : F) • C)).uncurry) sG
    (fun l => .X (inl (e, (i, 1), (j, l)))) (fun l => .X (inl (e, (j, 1), (i, l)))) (-br (fun J => .X (inr (e, J))) i j)
    ⟨ϑ, by simp [← map_pow], sum_hom_units_eq_zero ϑ n1, by rw [hb, ← hθ, bracket_principalMinor _ n.symm]; simp [ents]⟩
  rw [hb, bracket_principalMinor _ n.symm] at t1
  classical
  obtain ⟨x, hx⟩ := Infinite.exists_notMem_finset ((Fintype.piFinset fun _ : Δ => Polynomial.nthRootsFinset (Fintype.card Δ) (1 : F)).image
    fun θ => (∑ k, G₀ e (i, 1) (j, k) * θ k) * ∑ k, G₀ e (j, 1) (i, k) * θ k)
  obtain ⟨C', hC', ex⟩ : ∃ C' : Matrix B B F, IsSkew cB C' ∧ (g₀ e i j + Fintype.card Δ * C' i j) * (g₀ e j i + Fintype.card Δ * C' j i) = x := by
    obtain ⟨y, hy⟩ := IsAlgClosed.exists_pow_nat_eq (x / (U e i j * U e j i)) two_pos
    refine ⟨of fun a b => (y * U e a b - g₀ e a b) / Fintype.card Δ, fun a b => by simp only [of_apply, hU.skew e a b, pr.skew e a b]; ring, ?_⟩
    simp only [of_apply, mul_div_cancel₀ _ m0]
    linear_combination (eq_div_iff (U0 n')).1 hy
  obtain ⟨θ, h1, h2, h3⟩ := twisted_spec (sC C' hC') (fun l => .X (e, (i, 1), (j, l))) (fun l => .X (e, (j, 1), (i, l)))
    ((∑ l, .X (e, (i, 1), (j, l))) * ∑ l, .X (e, (j, 1), (i, l))) (by simpa [ents, T, Finset.sum_add_distrib, (ab e).push] using t1)
  refine (hx (Finset.mem_image.2 ⟨θ, by simpa [Polynomial.mem_nthRootsFinset hp.pos] using h1, .trans ?_ ex⟩)).elim
  simpa [ents, T, Finset.sum_add_distrib, (ab e).push, add_mul, ← Finset.mul_sum, h2] using h3

end ArtinSoluble.G.LayerInduction
