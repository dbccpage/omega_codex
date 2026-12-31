import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.AffineAction.Towers.Orthogonality.SimilitudeDerivative
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.LogarithmWeights.Steps.Part09

noncomputable section
namespace ProPGrothendieck.SO.A.B
open Module Filter Topology ProPGrothendieck.SO.C ProPGrothendieck.VirtuallySolubleAction
open ProPGrothendieck.SurfaceGroupOuterActions.C (IsZeroExtendedHom)
open ProPGrothendieck.HyperbolicCurves (lg)
variable {p : ℕ} [Fact p.Prime] {Y : SurfaceActionWeightCriterion.ClosedProPSurfaceGroup p} {U O : Subgroup Y.Q}
theorem exists_twisted_pow_apply_eq_conj {T u : MulAut Y.Q} {g : Y.Q} (hu : ∀ y, u y = g * T y * g⁻¹) (gO : g ∈ O) (le : U ≤ O) (kb : ∀ y ∈ O, u y * y⁻¹ ∈ U) (m : ℕ) :
    ∃ c ∈ U, ∀ y, (u ^ m) y = (c * g ^ m) * (T ^ m) y * (c * g ^ m)⁻¹ := by
  induction m with
  | zero => exact ⟨1, one_mem _, fun y => by simp⟩
  | succ m ih =>
    obtain ⟨c, hc, e⟩ := ih
    refine ⟨u (c * g ^ m) * (c * g ^ m)⁻¹ * c, mul_mem (kb _ (mul_mem (le hc) (pow_mem gO m))) hc, fun y => ?_⟩
    have k : u (c * g ^ m) * (c * g ^ m)⁻¹ * c * g ^ (m + 1) = u (c * g ^ m) * g := by rw [pow_succ]; group
    rw [pow_succ', MulAut.mul_apply, e, map_mul, map_mul, map_inv, pow_succ' T, MulAut.mul_apply, hu ((T ^ m) y), k]
    group
theorem log_twisted_eq_log {G : Subgroup (MulAut Y.Q)} (H : AdK p G) {T u : MulAut Y.Q} (mT : T ∈ G) {g : Y.Q} (hu : ∀ y, u y = g * T y * g⁻¹) (gO : g ∈ O) (le : U ≤ O) (kb : ∀ y ∈ O, u y * y⁻¹ ∈ U)
    {e : ℕ} (pe : ∀ y ∈ O, y ^ p ^ e ∈ U) (o : IsOpen (U : Set Y.Q)) {l : Y.Q → ℂ_[p]} (hl : IsZeroExtendedHom U l) : lg u l = lg T l := funext fun y => by
  refine ((ad_tend H mT (growth_property_of_homomorphism H o hl) y).congr' ?_).limUnder_eq
  filter_upwards [eventually_ge_atTop e] with j hj
  obtain ⟨c, hc, q⟩ := exists_twisted_pow_apply_eq_conj hu gO le kb (p ^ j)
  have hU : c * g ^ p ^ j ∈ U := mul_mem hc (by
    obtain ⟨b, rfl⟩ := Nat.exists_eq_add_of_le hj
    rw [pow_add, pow_mul]
    exact pow_mem (pe _ gO) _)
  have := congrFun (form_comp_conj hl hU) ((T ^ p ^ j) y)
  rw [Function.comp_apply, MulAut.conj_apply] at this
  rw [q, this]
def laE {T : (Y.Q → ℂ_[p]) → Y.Q → ℂ_[p]} (hT : grT T) (o : IsOpen (U : Set Y.Q)) : End ℂ_[p] (laF U) where
  toFun l := ⟨T l.1, mem_laF_iff_Ho.2 (hT.ho o (mem_laF_iff_Ho.1 l.2))⟩
  map_add' a b := Subtype.ext (hT.ad o (mem_laF_iff_Ho.1 a.2) (mem_laF_iff_Ho.1 b.2))
  map_smul' c a := Subtype.ext (hT.sm c o (mem_laF_iff_Ho.1 a.2))
theorem laE_pow_apply_coe {T : (Y.Q → ℂ_[p]) → Y.Q → ℂ_[p]} (hT : grT T) (o : IsOpen (U : Set Y.Q)) (n : ℕ) (l : laF U) : ((laE hT o ^ n) l).1 = T^[n] l.1 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [pow_succ', End.mul_apply, Function.iterate_succ_apply', ← ih]; rfl
theorem laE_sub_smul_pow_apply_coe {T : (Y.Q → ℂ_[p]) → Y.Q → ℂ_[p]} (hT : grT T) (o : IsOpen (U : Set Y.Q)) (β : ℂ_[p]) (n : ℕ) (l : laF U) : (((laE hT o - β • 1) ^ n) l).1 = (fun f => T f - β • f)^[n] l.1 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [pow_succ', End.mul_apply, Function.iterate_succ_apply', ← ih]; rfl
def formPullback₂ {k : MulAut Y.Q} (c : Continuous k) (e : IsOpenInvariant k U) : End ℂ_[p] (laF U) where
  toFun l := ⟨l.1 ∘ k, mem_laF_iff_Ho.2 (isForm_comp_of_isOpenInvariant (mem_laF_iff_Ho.1 l.2) c e)⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
theorem formPullback_sub_one_pow_coe {k : MulAut Y.Q} (c : Continuous k) (e : IsOpenInvariant k U) (n : ℕ) (l : laF U) : (((formPullback₂ c e - 1) ^ n) l).1 = ((pb k - 1) ^ n) l.1 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [pow_succ', End.mul_apply, pow_succ', End.mul_apply, ← ih]; rfl
theorem unipotent_logarithm_comparison {T : (Y.Q → ℂ_[p]) → Y.Q → ℂ_[p]} (hT : grT T) (o : IsOpen (U : Set Y.Q)) {u : MulAut Y.Q} (c : Continuous u) (c' : Continuous ⇑u⁻¹) (e : IsOpenInvariant u U) {Nu : End ℂ_[p] (Y.Q → ℂ_[p])} (L : IsUnipotentLogarithm U u Nu) {n : ℕ} (n0 : n ≠ 0)
    (h : ∀ l, IsZeroExtendedHom U l → lg u l = (n : ℂ_[p]) • T l) (k : ℕ) : (∃ g, (formPullback₂ c' e.inv - 1) ^ k = laE hT o ^ k * g) ∧ (∃ g, laE hT o ^ k = g * (formPullback₂ c' e.inv - 1) ^ k) ∧
      ∀ S : Submodule ℂ_[p] (laF U), (∀ x ∈ S, formPullback₂ c e x ∈ S) → ∀ x ∈ S, laE hT o x ∈ S := by
  have n0' : (n : ℂ_[p]) ≠ 0 := Nat.cast_ne_zero.2 n0
  have L' := L
  obtain ⟨m, z, rfl⟩ := L
  have hE : (formPullback₂ c e - 1) ^ m = 0 := LinearMap.ext fun l => Subtype.ext ((formPullback_sub_one_pow_coe c e m l).trans (z _ (mem_laF_iff_Ho.1 l.2)))
  have hM : (n : ℂ_[p]) • laE hT o = ∑ i ∈ Finset.range m, ((-1) ^ i / (i + 1) : ℂ_[p]) • (formPullback₂ c e - 1) ^ (i + 1) := LinearMap.ext fun l => Subtype.ext (by
    have a := SO.P.log_pow_form_eq_smul L' 1 (mem_laF_iff_Ho.1 l.2)
    rw [pow_one, one_smul, h _ (mem_laF_iff_Ho.1 l.2)] at a
    change (n : ℂ_[p]) • T l.1 = _
    rw [a, LinearMap.sum_apply, LinearMap.sum_apply, Submodule.coe_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [LinearMap.smul_apply, LinearMap.smul_apply, Submodule.coe_smul, formPullback_sub_one_pow_coe])
  have i1 : (1 + (formPullback₂ c e - 1)) * formPullback₂ c' e.inv = 1 := LinearMap.ext fun l => Subtype.ext (funext fun y => by
    rw [add_sub_cancel]
    change l.1 (u⁻¹ (u y)) = l.1 y
    rw [MulAut.inv_apply_self])
  have i2 : formPullback₂ c' e.inv * (1 + (formPullback₂ c e - 1)) = 1 := LinearMap.ext fun l => Subtype.ext (funext fun y => by
    rw [add_sub_cancel]
    change l.1 (u (u⁻¹ y)) = l.1 y
    rw [MulAut.apply_inv_self])
  obtain ⟨⟨g, a⟩, g', b⟩ := inv_sub_one_pow_associated_log_pow (c := fun i => ((-1) ^ i / (i + 1) : ℂ_[p])) (by simp) hE hM i1 i2 k
  rw [smul_pow] at a b
  refine ⟨⟨(n : ℂ_[p]) ^ k • g, by rw [a, smul_mul_assoc, mul_smul_comm]⟩, ⟨((n : ℂ_[p]) ^ k)⁻¹ • g', by rw [smul_mul_assoc, ← b, inv_smul_smul₀ (pow_ne_zero _ n0')]⟩, fun S hS x hx => ?_⟩
  have s1 : ∀ x ∈ S, (formPullback₂ c e - 1) x ∈ S := fun x hx => sub_mem (hS x hx) hx
  have sp : ∀ j : ℕ, ∀ x ∈ S, ((formPullback₂ c e - 1) ^ j) x ∈ S := fun j => by
    induction j with
    | zero => intro x hx; simpa using hx
    | succ j i => intro x hx; rw [pow_succ', End.mul_apply]; exact s1 _ (i x hx)
  have := congrArg (fun A : End ℂ_[p] (laF U) => A x) hM
  simp only [LinearMap.smul_apply, LinearMap.sum_apply] at this
  rw [← inv_smul_smul₀ n0' (laE hT o x), this]
  exact S.smul_mem _ (sum_mem fun i _ => S.smul_mem _ (sp _ x hx))
end ProPGrothendieck.SO.A.B
