import Gln.AnabelianGeometry.ReciprocityLaw.UnrestrictedRamification.WeilPairingMultiplier
import Gln.AnabelianGeometry.ReciprocityLaw.UnrestrictedRamification.HodgeTateDeterminant

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.Strong
open Filter Topology Matrix Weights
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal (padicAbsGaloisGroup padicInertiaSubgroup inertiaCyclotomicChar)
open AbsoluteGrothendieck.L0 (chi)

namespace WeightOne
variable {K : Type} [Field K] {X : Extension K} {Y : X.Level} {p : ℕ} [Fact p.Prime]
  (P : Presentation (cusps Y)) (V : Y.Layer p)

theorem isClass_coe (f : Y.H1 p) : IsClass (cusps Y) f.1 := ⟨f.2.1, f.2.2.1, f.2.2.2⟩

variable (p) in
def bilinForm : LinearMap.BilinForm ℚ_[p] (Y.H1 p) := by
  refine .mk₂ _ (fun f f' => P.form f.1 f'.1) ?_ ?_ ?_ ?_ <;> intros <;>
    simp only [Presentation.form, intersectionForm, ← Finset.sum_add_distrib, Finset.mul_sum,
      Submodule.coe_add, Submodule.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul] <;>
    exact Finset.sum_congr rfl fun _ _ => by ring

theorem bilinForm_apply (f f' : Y.H1 p) : bilinForm p P f f' = P.form f.1 f'.1 := rfl

theorem det_sq_mul (r : Y.R) {z w : ℂ_[p]} (h : ∀ f f' : Y.proj.ker → ℚ_[p], IsClass (cusps Y) f →
      IsClass (cusps Y) f' →
      algebraMap _ _ (P.form (f ∘ MulAut.conjNormal r) (f' ∘ MulAut.conjNormal r)) * z =
        w * algebraMap _ _ (P.form f f')) :
    algebraMap _ _ (determinant V.ρ (Y.proj r)) ^ 2 * z ^ V.N = w ^ V.N := by
  let W := LinearMap.toMatrix₂ V.basis V.basis (bilinForm p P)
  let M := (V.ρ (Y.proj r)).val
  have hW : W.det ≠ 0 := (LinearMap.separatingLeft_iff_det_ne_zero V.basis).1 fun f hf =>
    Subtype.ext (P.eq_zero_of_form (isClass_coe f) fun f' hf' => hf ⟨f', hf'.1, hf'.2, hf'.3⟩)
  have hM (i) : (toLin V.basis V.basis Mᵀ (V.basis i)).1 = (V.basis i).1 ∘ MulAut.conjNormal r := by
    refine funext fun x => .trans ?_ (congrFun (V.conj r x) i).symm
    rw [toLin_self, Submodule.coe_sum, Finset.sum_apply]
    rfl
  have e : z • (algebraMap _ ℂ_[p]).mapMatrix (M * W * Mᵀ) = w • (algebraMap _ ℂ_[p]).mapMatrix W := by
    rw [LinearMap.mul_toMatrix₂_mul V.basis V.basis V.basis V.basis]
    ext i j
    simp only [Matrix.smul_apply, RingHom.mapMatrix_apply, map_apply, W, LinearMap.toMatrix₂_apply,
      LinearMap.compl₁₂_apply, bilinForm_apply, hM]
    exact (mul_comm _ _).trans (h _ _ (isClass_coe _) (isClass_coe _))
  replace e := congrArg det e
  simp only [det_smul, ← RingHom.map_det] at e
  simp only [det_mul, det_transpose, map_mul, Fintype.card_fin] at e
  refine mul_right_cancel₀ ((map_ne_zero (algebraMap _ ℂ_[p])).2 hW) ?_
  rw [determinant_apply]
  linear_combination e

theorem eq_of_period (odd : p ≠ 2) {m n : ℕ} {z : ℂ_[p]} (hz : z ≠ 0)
    (h : ∀ᶠ s : padicAbsGaloisGroup p in 𝓝 1, s ∈ padicInertiaSubgroup p → chi p s ^ n * s • z = chi p s ^ m * z) : m = n := by
  obtain ⟨U, hU⟩ := DeRham.eventually_nhds_one_iff.1 h
  by_contra hne
  refine hz (AbsoluteGrothendieck.FreeProPHodgeTateWeights.tate_eq_zero_of_smul_eq_cyclotomicCharPow_mul (AbsoluteGrothendieck.FreeProPHodgeTateWeights.diffQuotientLimitZero_of_ne_two odd) (U.toSubgroup.subgroupOf _)
    (U.isOpen.preimage continuous_subtype_val) (m - n) (by omega) z fun s hs => ?_)
  let χ : ℤ_[p]ˣ →* ℂ_[p] := (AbsoluteGrothendieck.GaussFieldAbelConverse.zc p).toMonoidHom.comp (Units.coeHom _)
  have h0 : χ (inertiaCyclotomicChar p s) ≠ 0 := ((Group.isUnit _).map χ).ne_zero
  change s.1 • z = χ (inertiaCyclotomicChar p s ^ (m - n : ℤ)) * z
  rw [map_zpow, zpow_sub₀ h0, zpow_natCast, zpow_natCast, div_mul_eq_mul_div,
    eq_div_iff (pow_ne_zero _ h0), mul_comm]
  exact hU s hs s.2

theorem two_mul_weight [NumberField K] (odd : p ≠ 2) {κ : AlgebraicClosure K →+* PadicAlgCl p} {a : ℕ}
    (hP : MultiplierWeightOne κ P)
    (ha : HasHodgeTateWeight (determinant V.ρ) (PullBack.embedding Y κ) a) : 2 * a = V.N := by
  obtain ⟨z, hz, hP⟩ := hP
  obtain ⟨w, hw, ha⟩ := ha.exists_period
  refine eq_of_period odd (mul_ne_zero (pow_ne_zero V.N hz) (pow_ne_zero 2 hw)) ?_
  filter_upwards [((isOpen_decomposition κ).isOpenMap_subtype_val.comp
    (isOpenMap_localProj X κ)).image_mem_nhds
      (hP.and ((eventually_localGroup X κ).2 ⟨Y.R, fun _ => id⟩)), ha]
  rintro s ⟨e, ⟨hP, he⟩, (rfl : e.1.2 = s)⟩ ha hI
  replace ha : algebraMap _ _ (determinant V.ρ (Y.proj ⟨_, he⟩)) * e.1.2 • w = chi p e.1.2 ^ a * w := by
    have := ha (Y.proj ⟨_, he⟩) fun y => (congrArg κ (Y.proj_apply _ y)).trans (e.2 _)
    rwa [Algebra.smul_def, Algebra.smul_def, map_pow] at this
  have hdet := det_sq_mul P V _ (hP hI he)
  have hs (x : ℂ_[p]) : e.1.2 • x = DeRham.act e.1.2 x := rfl
  simp only [hs, map_mul, map_pow] at ha hdet ⊢
  linear_combination z ^ V.N * congrArg (· ^ 2) ha - DeRham.act e.1.2 w ^ 2 * hdet

end WeightOne

open WeightOne in
theorem balancedOfWeightOne : BalancedOfWeightOne := by
  intro K _ _ X hX p _ ι v odd hι hT h1 Y V κ hκ
  obtain ⟨κ, rfl⟩ := PullBack.exists_embedding κ
  obtain ⟨a, ha, -⟩ := determinantWeight _ p _ V.ρ _ (PullBack.hodgeTate_layer V hX.type (hT κ))
  obtain ⟨P⟩ := nonempty_presentation Y hX
  have hP := multiplierWeightOne P hX odd hι (PullBack.isOver_embedding.1 hκ) (hT κ) h1
  exact ⟨a, two_mul_weight P V odd hP ((ha a).2 rfl), (ha a).2 rfl⟩

end MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.Strong
