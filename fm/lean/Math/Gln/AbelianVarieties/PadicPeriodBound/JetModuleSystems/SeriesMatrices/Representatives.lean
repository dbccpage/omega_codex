import Gln.AbelianVarieties.PadicPeriodBound.JetModuleSystems.SeriesMatrices.SmallSubspaces

open Filter Topology Matrix Fintype NumberField
open scoped NNReal Kronecker
noncomputable section
namespace JetModuleSystems.S
open AbcFoundations HCone HeightLimitLattices PeriodBoundConeSystems Classical MvPolynomial Module Vl
open MumfordTateTateForms.N (mx)
set_option linter.unusedSectionVars false
attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

variable {V k : Type} [Field k] [Fintype V] {ι κ μ ν : Type} [Fintype ι] [Fintype κ] [Fintype μ] [Fintype ν] {s s' : Option V → ℕ} {n : ℕ}
  {φ φ' : Matrix κ ι (LL V k)} {θ θ' : Matrix (κ × Box s) (ι × Box s) k} {w w' u u' : ℝ}
abbrev SeriesVectorSubspace (V k : Type) [Field k] (ι : Type) := Submodule (LevelCoefficients V k) (ι → LL V k)
def mK (φ : Matrix κ ι (LL V k)) : (ι → LL V k) →ₗ[LevelCoefficients V k] κ → LL V k where
  toFun x := φ *ᵥ x
  map_add' := mulVec_add φ
  map_smul' c x := by ext1; simp only [mulVec, dotProduct, Pi.smul_apply, ← HahnSeries.C_mul_eq_smul, Finset.mul_sum, mul_left_comm, RingHom.id_apply]
def MapsOrderModulo (m n : ℕ) (φ : Matrix κ ι (LL V k)) (W : SeriesVectorSubspace V k κ) : Prop := ∀ x ∈ Lat V k ι m, φ *ᵥ x ∈ Lat V k κ n ⊔ W
theorem MapsOrderModulo.sup {m W W'} (h : MapsOrderModulo m n φ W') {x} (hx : x ∈ Lat V k ι m ⊔ W) : φ *ᵥ x ∈ Lat V k κ n ⊔ (W' ⊔ W.map (mK φ)) := by
  obtain ⟨l, hl, y, hy, rfl⟩ := Submodule.mem_sup.1 hx
  rw [mulVec_add, ← sup_assoc]; exact Submodule.add_mem_sup (h l hl) ⟨y, hy, rfl⟩
theorem memL {W W' : SeriesVectorSubspace V k κ} {x} (h : x ∈ Lat V k κ n ⊔ W) : x ∈ Lat V k κ n ⊔ (W ⊔ W') := SetLike.le_def.1 (sup_le_sup_left le_sup_left _) h
theorem memR {W W' : SeriesVectorSubspace V k κ} {x} (h : x ∈ Lat V k κ n ⊔ W') : x ∈ Lat V k κ n ⊔ (W ⊔ W') := SetLike.le_def.1 (sup_le_sup_left le_sup_right _) h
theorem lat_le {m} (l : m ≤ n) : Lat V k ι n ≤ Lat V k ι m := fun _ h i => SeriesOrderGe.le (h i) (Nat.cast_le.2 l)
theorem ge_mulVec {c d : ℤ} {x} (h : ∀ a' a, SeriesOrderGe c (φ a' a)) (hx : ∀ a, SeriesOrderGe d (x a)) (a') : SeriesOrderGe (c + d) ((φ *ᵥ x) a') := .sum fun a _ => (h a' a).mul (hx a)
def zi (V k : Type) [Field k] (i : ι) (r : ℤ) : ι → LL V k := Pi.single i (HahnSeries.single r 1)
theorem mem_of_ge {c : ℤ} {x : ι → LL V k} (h : ∀ i, SeriesOrderGe c (x i)) {W : SeriesVectorSubspace V k ι} (P : ℕ) (a : ∀ y, (∀ i, SeriesOrderGe (c + P) (y i)) → y ∈ W)
    (a' : ∀ i (r : Fin P), zi V k i (c + r) ∈ W) : x ∈ W := by
  have e : ∀ i, (∑ i, ∑ r : Fin P, (x i).coeff (c + r) • zi V k i (c + r)) i =
      ∑ r : Fin P, (x i).coeff (c + r) • HahnSeries.single (c + r) 1 := fun i => by
    rw [Finset.sum_apply, Finset.sum_eq_single i (fun j _ n => by simp [zi, Finset.sum_apply, Pi.single_eq_of_ne' n]) (by simp)]; simp [zi, Finset.sum_apply]
  exact (sub_add_cancel x _).subst (motive := (· ∈ W)) (W.add_mem (a _ fun i => by rw [Pi.sub_apply, e]; exact (h i).cut P)
    (W.sum_mem fun i _ => W.sum_mem fun r _ => W.smul_mem _ (a' i r)))
theorem exists_small_subspace_of_order_ge {m d : ℕ} (h : ∀ a' a, SeriesOrderGe (n - m - d) (φ a' a)) : ∃ W, IsSmallSubspace (d * card κ) W ∧ MapsOrderModulo m n φ W :=
  ⟨_, (IsSmallSubspace.span fun a : Fin d × κ => zi V k a.2 (n - m - d + m + a.1)).le (by simp), fun _ hx =>
    mem_of_ge (ge_mulVec h hx) d (fun _ a => Submodule.mem_sup_left fun i => (a i).le (by omega))
      fun i r => Submodule.mem_sup_right (Submodule.subset_span ⟨(r, i), rfl⟩)⟩
theorem mapsOrderModulo_of_monomials {m : ℕ} {W} (h : ∀ i, ∀ r : ℕ, m ≤ r → φ *ᵥ zi V k i r ∈ Lat V k κ n ⊔ W) : MapsOrderModulo m n φ W := fun x hx => by
  obtain ⟨P, p⟩ := ex_ge fun a : κ × ι => φ a.1 a.2
  exact mem_of_ge (W := (Lat V k κ n ⊔ W).comap (mK φ)) hx (P + n) (fun y a => Submodule.mem_sup_left fun i =>
    (ge_mulVec (fun a' a => p (a', a)) a i).le (by omega)) fun i r => h i (m + r) le_self_add
variable (s) in
def R0 (w u : ℝ) (φ : Matrix κ ι (LL V k)) (θ : Matrix (κ × Box s) (ι × Box s) k) : Prop := ∃ (W : SeriesVectorSubspace V k κ) (U : Submodule k (ι × Box s → k)),
  IsSmallSubspace w W ∧ cod U ≤ u ∧ MapsOrderModulo (s none) (s none) φ W ∧ ∀ x ∈ U, emb (θ *ᵥ x) - φ *ᵥ emb x ∈ Lat V k κ (s none) ⊔ W
theorem rep_iff {ε} : Rep ε s φ θ ↔ R0 s (ε * (s none * card ι)) (ε * card (ι × Box s)) φ θ := exists₂_congr fun W U =>
  and_assoc.symm.trans (and_congr_right fun _ => and_congr_left fun _ => by rw [cod]; constructor <;> intro <;> linarith)
namespace R0
theorem le (h : R0 s w u φ θ) (l : w ≤ w') (l' : u ≤ u') : R0 s w' u' φ θ := let ⟨W, U, a, c, d⟩ := h; ⟨W, U, a.le l, c.trans l', d⟩
theorem nn (h : R0 s w u φ θ) : 0 ≤ w ∧ 0 ≤ u := let ⟨_, _, a, c, _⟩ := h; ⟨a.nn, (cod_nn _).trans c⟩
theorem add (h : R0 s w u φ θ) (h' : R0 s w' u' φ' θ') : R0 s (w + w') (u + u') (φ + φ') (θ + θ') :=
  let ⟨W, U, a, c, d, e⟩ := h; let ⟨W', U', a', c', d', e'⟩ := h'
  ⟨W ⊔ W', U ⊓ U', a.sup a', (cod_inf _ _).trans (add_le_add c c'), fun x hx => by rw [add_mulVec]; exact add_mem (memL (d x hx)) (memR (d' x hx)),
    fun x hx => by rw [add_mulVec, add_mulVec, emb_add, add_sub_add_comm]; exact add_mem (memL (e x hx.1)) (memR (e' x hx.2))⟩
theorem small (θ : Matrix (κ × Box s) (ι × Box s) k) {W} (a : IsSmallSubspace w W) (p : MapsOrderModulo 0 (s none) φ W) : R0 s w θ.rank φ θ :=
  ⟨W, LinearMap.ker θ.mulVecLin, a, (cod_ker _).le, fun x hx => p x (lat_le (Nat.zero_le _) hx), fun x hx => by
    rw [show θ *ᵥ x = 0 from hx, emb_zero, zero_sub]; exact neg_mem (p _ (emb_lat x))⟩
theorem nr (h : R0 s w u φ θ) (h' : R0 s w' u' φ θ') : (θ - θ').rank ≤ u + u' + (w + w') * bv s :=
  let ⟨_, U, a, c, _, e⟩ := h; let ⟨_, U', a', c', _, e'⟩ := h'
  (rank_le_cod (U := U ⊓ U') fun x hx => by
    change emb ((θ - θ') *ᵥ x) ∈ Lat V k κ (s none) ⊔ _
    rw [sub_mulVec, emb_sub, ← sub_sub_sub_cancel_right _ _ (φ *ᵥ emb x)]; exact sub_mem (memL (e x hx.1)) (memR (e' x hx.2))).trans
    (add_le_add ((cod_inf _ _).trans (add_le_add c c')) (pre_le (a.sup a')))
theorem mul {χ : Matrix μ κ (LL V k)} {η : Matrix (μ × Box s) (κ × Box s) k} (h' : R0 s w' u' χ η) (h : R0 s w u φ θ) : R0 s (w' + w) (u' + u) (χ * φ) (η * θ) :=
  let ⟨W, U, a, c, d, e⟩ := h; let ⟨W', U', a', c', d', e'⟩ := h'
  ⟨_, U'.comap θ.mulVecLin ⊓ U, a'.sup (a.map (mK χ)), (cod_inf _ _).trans (add_le_add ((cod_comap _ _).trans c') c),
    fun x hx => by rw [← mulVec_mulVec]; exact d'.sup (d x hx), fun x hx => by
      rw [← mulVec_mulVec, ← mulVec_mulVec, ← sub_add_sub_cancel _ (χ *ᵥ emb (θ *ᵥ x)), ← mulVec_sub]
      exact add_mem (memL (e' _ hx.1)) (d'.sup (e x hx.2))⟩
variable [DecidableEq ι] {χ : Matrix ι κ (LL V k)} {W₁ : SeriesVectorSubspace V k ι} (h : R0 s w u φ θ) (i : χ * φ = 1) (a₁ : IsSmallSubspace w' W₁) (p : MapsOrderModulo (s none) (s none) χ W₁)
include h i a₁ p
theorem inv {η : Matrix (ι × Box s) (κ × Box s) k} {ζ : Matrix μ (κ × Box s) k} (z : ∀ x, ζ *ᵥ x = 0 → θ *ᵥ η *ᵥ x = x) :
    R0 s (w' + w) (u + ζ.rank) χ η := by
  obtain ⟨W, U, a, c, -, e⟩ := h
  refine ⟨W₁ ⊔ W.map (mK χ), U.comap η.mulVecLin ⊓ LinearMap.ker ζ.mulVecLin, a₁.sup (a.map _),
    (cod_inf _ _).trans (add_le_add ((cod_comap _ _).trans c) (cod_ker _).le), fun x hx => memL (p x hx), fun x hx => ?_⟩
  have := neg_mem (p.sup (e (η *ᵥ x) hx.1))
  rw [z x hx.2, mulVec_sub, mulVec_mulVec (emb (η *ᵥ x)) χ φ, i, one_mulVec, neg_sub] at this
  exact this
theorem rank : (card (ι × Box s) : ℝ) - θ.rank ≤ u + (w' + w) * bv s := by
  obtain ⟨W, U, a, c, -, e⟩ := h
  have f := rank_le_cod (θ := 1) (U := U ⊓ LinearMap.ker θ.mulVecLin) (U' := pre s (Lat V k ι (s none) ⊔ (W₁ ⊔ W.map (mK χ)))) fun x hx => by
    have := neg_mem (p.sup (e _ hx.1))
    rw [show θ *ᵥ x = 0 from hx.2, emb_zero, zero_sub, mulVec_neg, neg_neg, mulVec_mulVec, i, one_mulVec] at this
    rw [one_mulVec]; exact this
  have g := cod_inf U (LinearMap.ker θ.mulVecLin)
  rw [cod_ker] at g; rw [rank_one] at f
  linarith [pre_le (s := s) (a₁.sup (a.map (mK χ))), show (θ.rank : ℝ) = finrank k (LinearMap.range θ.mulVecLin) from rfl]
end R0
theorem mulCoeffMatrix_mulVec (t : Matrix κ ι (MvPolynomial (Option V) k)) (x : ι × Box s → k) (y : κ × Box s') :
    (truncatedMulMatrix s' s t *ᵥ x) y = (∑ i, t y.1 i * pol x i).coeff (mon y.2) := by
  simp only [mulVec, dotProduct, truncatedMulMatrix, Fintype.sum_prod_type, pol, Finset.mul_sum, coeff_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun e _ => ?_
  rw [mul_comm, ← coeff_C_mul, mul_left_comm, C_mul_monomial, mul_one]
theorem card_edge {V : Type} [Fintype V] [DecidableEq V] {s : V → ℕ} (v : V) (d : ℕ) :
    card {a : ι × ExponentBox₅ s // s v ≤ a.2 v + d} * s v ≤ d * card (ι × ExponentBox₅ s) := by
  suffices card ({a : ι × ExponentBox₅ s // s v ≤ a.2 v + d} × Fin (s v)) ≤ card (Fin d × ι × ExponentBox₅ s) by rwa [card_prod, card_prod (Fin d), card_fin, card_fin] at this
  refine card_le_of_injective (fun a => (⟨a.1.1.2 v + d - s v, by have := a.1.2; have := (a.1.1.2 v).2; omega⟩, a.1.1.1, Function.update a.1.1.2 v a.2)) ?_
  rintro ⟨⟨⟨i, e⟩, h⟩, c⟩ ⟨⟨⟨i', e'⟩, h'⟩, c'⟩ z
  simp only [Prod.mk.injEq, Fin.mk.injEq, Subtype.mk.injEq] at *
  refine ⟨⟨z.2.1, funext fun v' => ?_⟩, by simpa using congrFun z.2.2 v⟩
  by_cases q : v' = v
  · subst q; exact Fin.ext (by have := z.1; dsimp only at h h'; omega)
  · simpa [q] using congrFun z.2.2 v'
theorem cod_edge {V J : Type} [Fintype V] [DecidableEq V] [Fintype J] {s : V → ℕ} (f : J → V) {d : J → ℕ} {ε : ℝ} (p : ∀ v, 0 < s v)
    (h : ∀ v, (d v : ℝ) ≤ ε * s (f v)) : cod (⨅ v, zc k fun a : ι × ExponentBox₅ s => s (f v) ≤ a.2 (f v) + d v) ≤ card J * (ε * card (ι × ExponentBox₅ s)) := by
  refine (cod_iInf _).trans ((Finset.sum_le_card_nsmul _ _ _ fun v _ => (codim_zeroCoordinates_le_card _).trans ?_).trans_eq (nsmul_eq_mul _ _))
  have := (Nat.cast_le (α := ℝ)).2 (card_edge (ι := ι) (s := s) (f v) (d v))
  push_cast at this
  refine le_of_mul_le_mul_right (le_trans (by convert this) ?_) (Nat.cast_pos.2 (p (f v)))
  exact (mul_le_mul_of_nonneg_right (h v) (Nat.cast_nonneg _)).trans_eq (by ring)
theorem R0.poly {t : Matrix κ ι (MvPolynomial (Option V) k)} {ε : ℝ} (e : 0 ≤ ε) (p : ∀ v, 0 < s v)
    (h : ∀ a' a v, ((t a' a).degreeOf (some v) : ℝ) ≤ ε * s (some v)) : R0 s 0 (card V * (ε * card (ι × Box s))) (t.map (pl V k)) (truncatedMulMatrix s s t) := by
  refine ⟨⊥, _, .bot, cod_edge some (d := fun v => ⌊ε * s (some v)⌋₊) p fun v => Nat.floor_le (by positivity),
    fun x hx => Submodule.mem_sup_left fun i => (ge_mulVec (fun _ _ => polynomialSeries_orderGe_zero _) hx i).le (by simp), fun x hx => Submodule.mem_sup_left fun i => ?_⟩
  have : (emb (truncatedMulMatrix s s t *ᵥ x) - t.map (pl V k) *ᵥ emb x) i = pl V k (pol (truncatedMulMatrix s s t *ᵥ x) i - ∑ a, t i a * pol x a) := by
    simp [emb_eq, mulVec, dotProduct]
  refine this ▸ order_ge_polynomialToSeries_iff.2 fun m l => ?_
  rw [coeff_sub]
  by_cases b : ∃ c : Box s, mon c = m
  · obtain ⟨c, rfl⟩ := b
    rw [pol_mon, mulCoeffMatrix_mulVec, sub_self]
  rw [by_contra fun n => b ((pol_ne n).imp fun _ => And.left), zero_sub, neg_eq_zero, coeff_sum]
  refine Finset.sum_eq_zero fun a _ => by_contra fun n => b (ex_mon fun v => ?_)
  rw [coeff_mul] at n
  obtain ⟨q, hq, n⟩ := Finset.exists_ne_zero_of_sum_ne_zero n
  obtain ⟨c, e, z⟩ := pol_ne (right_ne_zero_of_mul n)
  obtain _ | v := v
  · exact l
  have a₁ := (monomial_le_degreeOf (some v) (mem_support_iff.2 (left_ne_zero_of_mul n))).trans (Nat.le_floor (h i a v))
  have a₂ := not_le.1 fun y => z (mem_zeroCoordinates_iff.1 ((Submodule.mem_iInf _).1 hx v) (a, c) y)
  have a₃ : (c (some v) : ℕ) = q.2 (some v) := DFunLike.congr_fun e _
  rw [← Finset.HasAntidiagonal.mem_antidiagonal.1 hq, Finsupp.add_apply]
  simp only at a₂; omega
theorem mulCoeffMatrix_map_C (c : Matrix κ ι k) : truncatedMulMatrix s s (c.map C) = c ⊗ₖ (1 : Matrix (Box s) (Box s) k) := evalAtModule_map_C (ψ := J k s) c
def bk [DecidableEq ν] {β : Type} (t : ν → Matrix (κ × β) (ι × β) k) : Matrix ((κ × ν) × β) ((ι × ν) × β) k :=
  fun y x => if y.1.2 = x.1.2 then t x.1.2 (y.1.1, y.2) (x.1.1, x.2) else 0
theorem IsSmallSubspace.iSup {K E : Type} [Field K] [AddCommGroup E] [Module K E] {W : ν → Submodule K E} {w : ν → ℝ} (h : ∀ q, IsSmallSubspace (w q) (W q)) :
    IsSmallSubspace (∑ q, w q) (⨆ q, W q) := by
  rw [← Finset.sup_univ_eq_iSup]
  induction (Finset.univ : Finset ν) using Finset.induction_on with
  | empty => simpa using IsSmallSubspace.bot
  | insert a s n i => rw [Finset.sup_insert, Finset.sum_insert n]; exact (h a).sup i
theorem R0.bd [DecidableEq ν] {φ : ν → Matrix κ ι (LL V k)} {θ : ν → Matrix (κ × Box s) (ι × Box s) k} {w u : ν → ℝ}
    (h : ∀ q, R0 s (w q) (u q) (φ q) (θ q)) : R0 s (∑ q, w q) (∑ q, u q) (blockDiagonal φ) (bk θ) := by
  choose W U a c d e using h
  have key : ∀ y : κ × ν → LL V k, (∀ q, (fun i => y (i, q)) ∈ Lat V k κ (s none) ⊔ W q) →
      y ∈ Lat V k _ (s none) ⊔ ⨆ q, (W q).map (mK (mx _ (·, q))) := fun y hy => by
    rw [show y = ∑ q, mx _ (·, q) *ᵥ fun i => y (i, q) from funext fun ⟨i, q⟩ => by simp [Finset.sum_apply, mulVec, dotProduct, mx, ite_and]]
    refine Submodule.sum_mem _ fun q _ => SetLike.le_def.1 (sup_le_sup_left (sup_le bot_le (le_iSup (fun q => (W q).map (mK (mx _ (·, q)))) q)) _)
      (MapsOrderModulo.sup (fun x hx => Submodule.mem_sup_left fun i => (ge_mulVec (c := 0) (fun _ _ => ?_) hx i).le (by simp)) (hy q))
    rw [mx]; split_ifs; exacts [.single 1, .zero]
  have f : ∀ (x : ι × ν → LL V k) q, (fun i => (blockDiagonal φ *ᵥ x) (i, q)) = φ q *ᵥ fun i => x (i, q) := fun x q => by
    ext1; simp [mulVec, dotProduct, Fintype.sum_prod_type, blockDiagonal_apply]
  refine ⟨_, ⨅ q, (U q).comap (LinearMap.funLeft k k fun a => ((a.1, q), a.2)), .iSup fun q => (a q).map _,
    (cod_iInf _).trans (Finset.sum_le_sum fun q _ => (cod_comap _ _).trans (c q)), fun x hx => key _ fun q => f x q ▸ d q _ fun i => hx _,
    fun x hx => key _ fun q => ?_⟩
  convert e q _ ((Submodule.mem_iInf _).1 hx q) using 2 with i
  refine congrArg₂ (· - ·) (Finset.sum_congr rfl fun c _ => ?_) (congrFun (f _ q) i)
  simp [mulVec, dotProduct, Fintype.sum_prod_type, bk, LinearMap.funLeft_apply]

end JetModuleSystems.S
