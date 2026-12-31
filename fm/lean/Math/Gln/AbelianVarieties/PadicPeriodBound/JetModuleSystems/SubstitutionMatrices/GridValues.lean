import Gln.AbelianVarieties.PadicPeriodBound.JetModuleSystems.SeriesMatrices.Representatives
import Gln.AbelianVarieties.PadicPeriodBound.JetModuleSystems.JetHull.LimitStatements
import Gln.AbelianVarieties.PadicPeriodBound.ConeSystems.AsymptoticRankAgreement

open Filter Topology Matrix Fintype NumberField Metric
open scoped NNReal Kronecker
noncomputable section
namespace JetModuleSystems.S
open AbcFoundations HCone HeightLimitLattices PeriodBoundConeSystems Classical
open JetTheory (NameSampleSpace Ren coord iv nm FZ Loc pr Indep finsetBoxSum)
open MumfordTateTateForms.N (mx)
open PeriodBoundJetGap (Fld)
open MvPolynomial Vl
section
variable {K V ι κ ν : Type} [Field K] [Fintype V] [Fintype ι] [Fintype κ] [Fintype ν] {s : V → ℕ}
def boxVandermonde (R : Type) [CommRing R] (s : V → ℕ) : Matrix (ExponentBox₅ s) (ExponentBox₅ s) R := fun y e => ∏ u, ((y u : ℕ) : R) ^ (e u : ℕ)
theorem isUnit_gridVandermonde {i : Fintype (ExponentBox₅ s)} {_ : DecidableEq (ExponentBox₅ s)} (h : ∀ u, ∀ a < s u, (a : K) = 0 → a = 0) : IsUnit (boxVandermonde K s) := by
  obtain rfl : i = Pi.instFintype := Subsingleton.elim _ _
  have v : ∀ u, IsUnit (vandermonde fun a : Fin (s u) => ((a : ℕ) : K)).det := fun u => (det_vandermonde_ne_zero_iff.2 (Function.Injective.of_lt_imp_ne fun a a' l e =>
    Nat.sub_ne_zero_of_lt l (h u _ ((Nat.sub_le _ _).trans_lt a'.2) (by rw [Nat.cast_sub (le_of_lt l), sub_eq_zero]; exact e.symm)))).isUnit
  refine .of_mul_eq_one (.of fun e y => ∏ u, (vandermonde fun a : Fin (s u) => ((a : ℕ) : K))⁻¹ (e u) (y u)) (Matrix.ext fun y y' => ?_)
  have := fun u => congrFun₂ (mul_nonsing_inv _ (v u)) (y u) (y' u)
  simp only [mul_apply, vandermonde_apply, one_apply] at this
  simp only [mul_apply, boxVandermonde, of_apply, ← Finset.prod_mul_distrib]
  rw [← piFinset_univ, ← Finset.prod_univ_sum (fun _ => Finset.univ) fun u (a : Fin (s u)) => ((y u : ℕ) : K) ^ (a : ℕ) * (vandermonde fun a : Fin (s u) => ((a : ℕ) : K))⁻¹ a (y' u)]
  simp [this, Finset.prod_boole, one_apply, funext_iff]
theorem rank_col {θ θ' : Matrix κ ι K} {B : ι → Prop} {i : Fintype {a // B a}} (h : ∀ z, ¬B z → ∀ y, θ y z = θ' y z) : ((θ - θ').rank : ℝ) ≤ card {a // B a} := by
  obtain rfl : i = Subtype.fintype B := Subsingleton.elim _ _
  simpa using (rank_le_cod (U := zc K B) (U' := ⊥) fun u hu => funext fun y => Finset.sum_eq_zero fun z _ => by
    by_cases b : B z
    · rw [mem_zeroCoordinates_iff.1 hu z b, mul_zero]
    · exact mul_eq_zero_of_left (sub_eq_zero.2 (h z b y)) _).trans (add_le_add_left (codim_zeroCoordinates_le_card B) _)
variable [DecidableEq ι] [DecidableEq κ] (e : ι ≃ ν × ExponentBox₅ s) {d : ℕ} {P : MvPolynomial V ℤ}
omit [DecidableEq ι] in
theorem diagonal_aeval_mulVec_eq {w : κ → V → K} {g : κ → ν → K} {B : Matrix κ ι K} (h : ∀ y z, B y z = g y (e z).1 * ∏ u, w y u ^ ((e z).2 u : ℕ)) (p : ∀ v, P.degreeOf v ≤ d)
    {t : ι → K} (z : ∀ v a, s v ≤ a.2 v + d → t (e.symm a) = 0) : diagonal (fun y => aeval (w y) P) *ᵥ B *ᵥ t =
      B *ᵥ fun i => ∑ c, (P * monomial (mon c) 1).coeff (mon (e i).2) * t (e.symm ((e i).1, c)) := funext fun y => by
  rw [mulVec_diagonal]
  simp only [mulVec, dotProduct, h, ← e.symm.sum_comp, e.apply_symm_apply, sum_prod_type, Finset.mul_sum]
  refine Finset.sum_congr rfl fun q _ => Eq.trans (Finset.sum_congr rfl fun c _ => ?_) Finset.sum_comm
  by_cases n : t (e.symm (q, c)) = 0
  · simp [n]
  have := box_sum (e := s) (aeval (w y)).toLinearMap (P * monomial (mon c) 1) fun m a => .inl
    (lt_of_coeff (fun v => (Nat.add_le_add_right (p v) _).trans_lt ((add_comm _ _).trans_lt (not_le.1 fun l => n (z v _ l)))) a)
  simp only [AlgHom.toLinearMap_apply, map_mul, aeval_monomial, map_one, one_mul, Finsupp.prod_fintype _ _ fun _ => pow_zero _, mon_apply, zsmul_eq_mul] at this
  refine Eq.trans (b := g y q * t (e.symm (q, c)) * (aeval (w y) P * ∏ u, w y u ^ (c u : ℕ))) (by ring) ?_
  rw [← this, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by ring
end
variable {b : Base} {V : Type} [Fintype V] {K : ℕ → Type} [∀ j, Field (K j)] {ι κ : ExponentialSizeIndexSets b} {i : ℕ → ℕ}
def dgM (K : ℕ → Type) [∀ j, Field (K j)] (h : ∀ᶠ j in (b.U : Filter ℕ), i j ≠ 0) (w : ∀ j, ι.ι j → V → ℤ) : U.IndexedModules K (fun _ => V) i ι where
  w := w
  φ j := (diagonalRingHom _ _).comp (Pi.ringHom fun y => (aeval fun u => (w j y u : K j) : _ →ₐ[ℤ] _))
  blk := h.mono fun j h => ⟨fun v y z n => by rw [by_contra fun e : y ≠ z => n (diagonal_apply_ne _ e)]; exact fun _ => rfl, fun v =>
    (congrArg (· ^ i j) (sub_eq_zero.2 (congrArg diagonal (funext fun y => aeval_X (R := ℤ) (fun u => (w j y u : K j)) v)))).trans (zero_pow h)⟩
theorem twI_ev (h : ∀ᶠ j in (b.U : Filter ℕ), i j ≠ 0) {s : ℕ → V → ℕ} {ν : ℕ → Type} [∀ j, Fintype (ν j)] (e : ∀ j, ι.ι j ≃ ν j × ExponentBox₅ (s j)) {w : ∀ j, ι.ι j → V → ℤ} {w' : ∀ j, κ.ι j → V → ℤ}
    {g : ∀ j, ι.ι j → ν j → K j} {g' : ∀ j, κ.ι j → ν j → K j} {B : Mat K ι ι} {B' : Mat K κ ι}
    (a : ∀ᶠ j in (b.U : Filter ℕ), IsUnit (B j) ∧ (∀ y z, B j y z = g j y (e j z).1 * ∏ u, (w j y u : K j) ^ ((e j z).2 u : ℕ)) ∧
      ∀ y z, B' j y z = g' j y (e j z).1 * ∏ u, (w' j y u : K j) ^ ((e j z).2 u : ℕ)) {d : ℕ → ℕ}
    (l : ∀ ε > (0 : ℝ), ∀ᶠ j in (b.U : Filter ℕ), ∀ u, 0 < s j u ∧ d j ≤ ε * s j u) : U.TwI (dgM K h w) (dgM K h w') (fun j => B' j * (B j)⁻¹) d := fun η p => by
  filter_upwards [a, l (η / (card V + 1)) (by positivity)] with j ⟨u, a, a'⟩ l
  have c := (cod_comap (LinearMap.funLeft _ _ (e j).symm ∘ₗ (B j)⁻¹.mulVecLin) _).trans (cod_edge id (fun v => (l v).1) fun v => (l v).2)
  have u := (isUnit_iff_isUnit_det _).1 u
  refine ⟨_, sub_nonneg.1 (le_trans ?_ ((sub_le_sub_left c (η * card (ι.ι j))).trans_eq (by rw [cod]; ring))), fun P p t ht => ?_⟩
  · rw [← card_congr (e j), ← mul_assoc, sub_nonneg]
    gcongr; rw [mul_div_assoc', div_le_iff₀ (by positivity)]; linarith
  have z : ∀ v a, _ → ((B j)⁻¹ *ᵥ t) ((e j).symm a) = 0 := fun v => mem_zeroCoordinates_iff.1 ((Submodule.mem_iInf _).1 ht v)
  have k := diagonal_aeval_mulVec_eq (e j) a p z
  rw [mulVec_mulVec (M := B j), mul_nonsing_inv _ u, one_mulVec] at k
  rw [← mulVec_mulVec, ← mulVec_mulVec]
  refine (congrArg _ ((congrArg _ k).trans ?_)).trans (diagonal_aeval_mulVec_eq (e j) a' p z).symm
  rw [mulVec_mulVec, nonsing_inv_mul _ u, one_mulVec]

end JetModuleSystems.S
