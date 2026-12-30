import Mathlib
import Gln.AnabelianGeometry.Foundations.LFunctions.GaussSums.ResidueField
import Gln.AnabelianGeometry.Foundations.Curves.RepartitionDuality.Duality

noncomputable section

open scoped Classical

namespace PadicSections
namespace G
namespace FunctionFieldLFunctionRoots

variable {l : ℕ} [Fact l.Prime] {ka K : Type} [Field ka] [Field K] [Algebra ka K]

theorem isHecke_inv {R : Type} [CommGroup R] {M : Finset (B.HPlace ka K)}
    {ch : Ide ka K →* Rˣ} (hch : IsHecke M ch) : IsHecke M ch⁻¹ := by
  obtain ⟨⟨n, hn, hpow⟩, hc, hu⟩ := hch
  refine ⟨⟨n, hn, fun x => ?_⟩, fun x hx => ?_, fun x hx hM => ?_⟩
  · rw [MonoidHom.inv_apply, inv_pow, hpow, inv_one]
  · rw [MonoidHom.inv_apply, hc x hx, inv_one]
  · rw [MonoidHom.inv_apply, hu x hx hM, inv_one]

theorem isLocU_eq {R : Type} [CommMonoid R] {M : Finset (B.HPlace ka K)}
    {ch : Ide ka K →* Rˣ} (hch : IsHecke M ch) (v : B.HPlace ka K) (X : Ide ka K)
    (hX : IsLocU v X) :
    ch X = ch (localUnitIdeleOfResidue v (residueUnit₂ v ((X : B.HPlace ka K → Kˣ) v : K))) := by
  refine hecke_eq_of_congruent_on_conductor hch _ _ (fun w => ?_) (valuation_localUnitIdeleOfResidue v _) fun w _ => ?_
  · by_cases hw : w = v
    · subst hw; exact hX.2
    · rw [hX.1 w hw]; simp
  · rw [localUnitIdeleOfResidue_apply]
    by_cases hw : w = v
    · subst hw
      simp only [if_true, Units.val_mk0]
      exact close_resU w hX.2
    · rw [if_neg hw, hX.1 w hw]; simp

theorem ofUnitHom_heckeLocalUnitChar_ne_one {R : Type} [CommRing R] {M : Finset (B.HPlace ka K)}
    {ch : Ide ka K →* Rˣ} (hch : IsHecke M ch) (v : B.HPlace ka K) (hv : v ∈ HeckeConductorPlaces M ch) :
    MulChar.ofUnitHom (heckeLocalUnitChar hch v) ≠ 1 := by
  obtain ⟨-, X, hX, hne⟩ := Finset.mem_filter.1 hv
  intro h
  apply hne
  rw [isLocU_eq hch v X hX]
  set r := residueUnit₂ v ((X : B.HPlace ka K → Kˣ) v : K)
  have h1 := congrArg (fun χ : MulChar (PlaceResidueField ka K v) R => χ (r : PlaceResidueField ka K v)) h
  simp only [MulChar.ofUnitHom_coe, MulChar.one_apply_coe] at h1
  exact Units.ext h1

theorem weilDifferentialLocalForm_smul (om : (B.HPlace ka K → K) →ₗ[ka] ka) (pi : B.HPlace ka K → Kˣ)
    (K0 : B.HDiv ka K) (v : B.HPlace ka K) (a : ka) (y : K) :
    weilDifferentialLocalForm om pi K0 v (algebraMap ka K a * y) = a * weilDifferentialLocalForm om pi K0 v y := by
  unfold weilDifferentialLocalForm
  have e : Function.update (0 : B.HPlace ka K → K) v ((pi v : K) ^ (-(K0 v) - 1) * (algebraMap ka K a * y)) =
      a • Function.update (0 : B.HPlace ka K → K) v ((pi v : K) ^ (-(K0 v) - 1) * y) := by
    funext w
    by_cases hw : w = v
    · subst hw; simp [Algebra.smul_def]; ring
    · simp [Function.update_of_ne hw]
  rw [e, map_smul, smul_eq_mul]

theorem compAddMonoidHom_residueAdditiveForm_ne_one {g : ℤ} {K0 : B.HDiv ka K} {om : (B.HPlace ka K → K) →ₗ[ka] ka}
    (hW : WeilDifferentialData ka K g K0 om) {pi : B.HPlace ka K → Kˣ} (hpi : ∀ V, B.IsUnif V (pi V : K))
    {ψ : AddChar ka (PadicAlgCl l)} (hψ : ψ ≠ 1) (v : B.HPlace ka K) :
    ψ.compAddMonoidHom (residueAdditiveForm hW hpi v) ≠ 1 := by
  obtain ⟨y, hy, hly⟩ := PadicSections.G.LocalFunctionalDuality.exists_weilDifferentialLocalForm_ne_zero hW pi hpi v
  obtain ⟨t0, ht0⟩ := AddChar.ne_one_iff.1 hψ
  set c := weilDifferentialLocalForm om pi K0 v y
  set a : ka := t0 * c⁻¹
  have hz : algebraMap ka K a * y ∈ v.1 := v.1.mul_mem _ _ (v.2.1 a) hy
  let r : PlaceResidueField ka K v := IsLocalRing.residue v.1 ⟨algebraMap ka K a * y, hz⟩
  have hLr : residueAdditiveForm hW hpi v r = t0 := by
    show weilDifferentialLocalForm om pi K0 v (resLift v r) = t0
    have h := valuation_resLift_residue_sub_lt_one v ⟨algebraMap ka K a * y, hz⟩
    have e : resLift v r = (resLift v r - algebraMap ka K a * y) + algebraMap ka K a * y := by ring
    rw [e, locF_add₂, weilDifferentialLocalForm_smul,
      show weilDifferentialLocalForm om pi K0 v (resLift v r - algebraMap ka K a * y) = 0 from
        weilDifferential_update_eq_zero_of_lt_one hW hpi v _ h, zero_add]
    simp only [a]
    field_simp
    rfl
  exact AddChar.ne_one_iff.2 ⟨r, by simp only [AddChar.compAddMonoidHom_apply, hLr]; exact ht0⟩

theorem localResidueGaussSum_ne_zero {g : ℤ} {K0 : B.HDiv ka K} {om : (B.HPlace ka K → K) →ₗ[ka] ka}
    (hW : WeilDifferentialData ka K g K0 om) {pi : B.HPlace ka K → Kˣ} (hpi : ∀ V, B.IsUnif V (pi V : K))
    {ψ : AddChar ka (PadicAlgCl l)} (hψ : ψ ≠ 1) {M : Finset (B.HPlace ka K)}
    {ch : Ide ka K →* (PadicAlgCl l)ˣ} (hch : IsHecke M ch) (v : B.HPlace ka K)
    (hv : v ∈ HeckeConductorPlaces M ch) [Fintype (PlaceResidueField ka K v)] : localResidueGaussSum ψ om pi K0 ch v ≠ 0 := by
  rw [localResidueGaussSum_eq_gaussSum hW hpi ψ hch v]
  exact gaussSum_ne_zero_of_nontrivial (Nat.cast_ne_zero.2 Fintype.card_ne_zero)
    (ofUnitHom_heckeLocalUnitChar_ne_one hch v hv) (AddChar.IsPrimitive.of_ne_one (compAddMonoidHom_residueAdditiveForm_ne_one hW hpi hψ v))

end FunctionFieldLFunctionRoots
end G
end PadicSections
