import Gln.ArtinConjecture.GaloisFields.Families.LevelChange.GlobalConjugation
set_option autoImplicit false
set_option maxHeartbeats 800000
open NumberField IsDedekindDomain CategoryTheory
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.LevelInclusion
open ArtinGalois.Fam ArtinGaloisProofs.PositiveMonoidSymmetry ArtinGaloisProofs.OperatorSupportExpansion

variable {B : Base} {D : Datum B} {c : Coef B} {W0 : BasicWeightData D} {n : ℕ} {𝔞 : Ideal (LevelWeightDiamondAlgebra D c n)} {cc : ℕ}

lemma rho_eq (hop : OpHyp D c W0 n 𝔞 cc) (hop' : OpHyp D c W0 n 𝔞 (cc + 1)) (u : LevelSubgroup D n (cc + 1)) :
    coefficientModuleRep D c W0 n 𝔞 (cc + 1) u = coefficientModuleRep D c W0 n 𝔞 cc ⟨u.1, levelSubgroup_le₂ n cc u.2⟩ := by
  unfold coefficientModuleRep twRep
  rw [dif_pos ⟨hop'.2.2.2.1, hop'.2.2.2.2⟩, dif_pos ⟨hop.2.2.2.1, hop.2.2.2.2⟩]
  rfl

def levelInclusionLinear (hop : OpHyp D c W0 n 𝔞 cc) (hop' : OpHyp D c W0 n 𝔞 (cc + 1)) :
    Fu D (LevelSubgroup D n cc) (coefficientModuleRep D c W0 n 𝔞 cc) →ₗ[LevelWeightDiamondAlgebra D c n ⧸ 𝔞] Fu D (LevelSubgroup D n (cc + 1)) (coefficientModuleRep D c W0 n 𝔞 (cc + 1)) where
  toFun f := ⟨f.1, fun u g => by
    rw [rho_eq hop hop' u⁻¹]
    exact f.2 ⟨u.1, levelSubgroup_le₂ n cc u.2⟩ g⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def incl (hop : OpHyp D c W0 n 𝔞 cc) (hop' : OpHyp D c W0 n 𝔞 (cc + 1)) : CoefficientModuleCochains W0 n 𝔞 cc ⟶ CoefficientModuleCochains W0 n 𝔞 (cc + 1) :=
  Rep.ofHom
    { toLinearMap := levelInclusionLinear hop hop'
      isIntertwining' := fun γ => by
        apply LinearMap.ext; intro f; apply Subtype.ext; funext g; rfl }

lemma incl_apply (hop : OpHyp D c W0 n 𝔞 cc) (hop' : OpHyp D c W0 n 𝔞 (cc + 1)) (f) (g : FiniteAdelicGL₁₁ D) :
    ((incl hop hop').hom.toLinearMap f).1 g = f.1 g := rfl

lemma incl_cancel (hop : OpHyp D c W0 n 𝔞 cc) (hop' : OpHyp D c W0 n 𝔞 (cc + 1)) {X : Rep (LevelWeightDiamondAlgebra D c n ⧸ 𝔞) (GL (Fin D.N) D.K)}
    {φ φ' : X ⟶ CoefficientModuleCochains W0 n 𝔞 cc} (h : φ ≫ incl hop hop' = φ' ≫ incl hop hop') : φ = φ' := by
  apply Rep.hom_ext
  ext f g
  have := congrArg (fun ψ : X ⟶ CoefficientModuleCochains W0 n 𝔞 (cc + 1) => (ψ.hom.toLinearMap f).1 g) h
  exact this

end ArtinGaloisProofs.LevelInclusion

namespace ArtinGaloisProofs.LevelInclusion
open ArtinGalois.Fam ArtinGaloisProofs.PositiveMonoidSymmetry ArtinGaloisProofs.OperatorSupportExpansion
variable {B : Base} {D : Datum B} {c : Coef B} {W0 : BasicWeightData D} {n : ℕ} {𝔞 : Ideal (LevelWeightDiamondAlgebra D c n)} {cc : ℕ}

theorem reps_down (hcc : 1 ≤ cc) {w : RamanujanSelberg.Pl D.K} {t : FiniteAdelicGL₁₁ D} (ht : IsSupportedOnPlaces (· = w) t) {Rs : Finset (FiniteAdelicGL₁₁ D)}
    (hR : IsReps D (LevelSubgroup D n (cc + 1)) t Rs) (hRt : ∀ x ∈ Rs, x * t⁻¹ ∈ LevelSubgroup D n (cc + 1))
    (hRs : ∀ x ∈ Rs, IsSupportedOnPlaces (· = w) x)
    (hF : ∀ v ∈ LevelSubgroup D n cc, IsSupportedOnPlaces (· = w) v → ∃ b ∈ LevelSubgroup D n (cc + 1), ∃ b' ∈ LevelSubgroup D n cc, v * t = b * t * b')
    (hG : ∀ a ∈ LevelSubgroup D n (cc + 1), IsSupportedOnPlaces (· = w) a → t⁻¹ * a * t ∈ LevelSubgroup D n cc →
      t⁻¹ * a * t ∈ LevelSubgroup D n (cc + 1)) :
    IsReps D (LevelSubgroup D n cc) t Rs := by
  have hle := levelSubgroup_le₂ (D := D) n cc
  have uniq : ∀ x1 ∈ Rs, ∀ x2 ∈ Rs, x1⁻¹ * x2 ∈ LevelSubgroup D n cc → x1 = x2 := by
    intro x1 hx1 x2 hx2 h12
    have ha1 := hRt x1 hx1
    have ha2 := hRt x2 hx2
    have has : IsSupportedOnPlaces (· = w) ((x1 * t⁻¹)⁻¹ * (x2 * t⁻¹)) :=
      isSupportedOnPlaces_mul (isSupportedOnPlaces_inv (isSupportedOnPlaces_mul (hRs x1 hx1) (isSupportedOnPlaces_inv ht))) (isSupportedOnPlaces_mul (hRs x2 hx2) (isSupportedOnPlaces_inv ht))
    have e : t⁻¹ * ((x1 * t⁻¹)⁻¹ * (x2 * t⁻¹)) * t = x1⁻¹ * x2 := by group
    have h' := hG _ ((LevelSubgroup D n (cc + 1)).mul_mem ((LevelSubgroup D n (cc + 1)).inv_mem ha1) ha2) has (by rw [e]; exact h12)
    rw [e] at h'
    have hx2' := hR.2 x2 (hR.1 x2 hx2)
    exact hx2'.unique ⟨hx1, h'⟩ ⟨hx2, by simp [(LevelSubgroup D n (cc + 1)).one_mem]⟩
  refine ⟨fun x hx => ?_, fun y hy => ?_⟩
  · obtain ⟨a, ha, b, hb, e⟩ := hR.1 x hx
    exact ⟨a, hle ha, b, hle hb, e⟩
  · obtain ⟨u, hu, u', hu', rfl⟩ := hy
    have hm : ArtinGaloisProofs.LocalLevelHeckeOperator.adelicRestrictToPlaces D (· = w) u ∈ LevelSubgroup D n cc := ArtinGaloisProofs.OperatorSupportExpansion.levelSubgroup_mask hcc _ u hu
    have hm' : ArtinGaloisProofs.LocalLevelHeckeOperator.adelicRestrictToPlaces D (· = w) u' ∈ LevelSubgroup D n cc := ArtinGaloisProofs.OperatorSupportExpansion.levelSubgroup_mask hcc _ u' hu'
    set m := ArtinGaloisProofs.LocalLevelHeckeOperator.adelicRestrictToPlaces D (· = w) u with hmdef
    set m' := ArtinGaloisProofs.LocalLevelHeckeOperator.adelicRestrictToPlaces D (· = w) u' with hm'def
    have hms : IsSupportedOnPlaces (· = w) m := isSupportedOnPlaces_adelicRestrictToPlaces _ u
    have hms' : IsSupportedOnPlaces (· = w) m' := isSupportedOnPlaces_adelicRestrictToPlaces _ u'
    have hrs : IsSupportedOnPlaces (fun x => ¬ x = w) (m⁻¹ * u) := isSupportedOnPlaces_compl_restrict_inv_mul _ u
    have hd : Disj (D := D) (fun x => ¬ x = w) (· = w) := fun x h h' => h h'
    have c1 : (m⁻¹ * u) * t = t * (m⁻¹ * u) := mul_comm_of_isSupportedOnPlaces_disjoint hd hrs ht
    have c2 : (m⁻¹ * u) * m' = m' * (m⁻¹ * u) := mul_comm_of_isSupportedOnPlaces_disjoint hd hrs hms'
    have ey : u * t * u' = m * t * m' * ((m⁻¹ * u) * (m'⁻¹ * u')) := by
      calc u * t * u' = m * ((m⁻¹ * u) * t) * u' := by group
        _ = m * t * ((m⁻¹ * u) * m') * (m'⁻¹ * u') := by rw [c1]; group
        _ = _ := by rw [c2]; group
    obtain ⟨b, hb, b', hb', eb⟩ := hF m hm hms
    have hbt : ∃ a ∈ LevelSubgroup D n (cc + 1), ∃ a' ∈ LevelSubgroup D n (cc + 1), b * t = a * t * a' :=
      ⟨b, hb, 1, (LevelSubgroup D n (cc + 1)).one_mem, by group⟩
    obtain ⟨x, ⟨hx, hxu⟩, -⟩ := hR.2 _ hbt
    have hr : (m⁻¹ * u) * (m'⁻¹ * u') ∈ LevelSubgroup D n cc :=
      (LevelSubgroup D n cc).mul_mem ((LevelSubgroup D n cc).mul_mem ((LevelSubgroup D n cc).inv_mem hm) hu)
        ((LevelSubgroup D n cc).mul_mem ((LevelSubgroup D n cc).inv_mem hm') hu')
    have hxy : x⁻¹ * (u * t * u') ∈ LevelSubgroup D n cc := by
      have e2 : x⁻¹ * (u * t * u') = (x⁻¹ * (b * t)) * (b' * m' * ((m⁻¹ * u) * (m'⁻¹ * u'))) := by
        rw [ey, eb]; group
      rw [e2]
      exact (LevelSubgroup D n cc).mul_mem (hle hxu) ((LevelSubgroup D n cc).mul_mem ((LevelSubgroup D n cc).mul_mem hb' hm') hr)
    refine ⟨x, ⟨hx, hxy⟩, ?_⟩
    rintro x1 ⟨hx1, hx1u⟩
    apply uniq x1 hx1 x hx
    have e3 : x1⁻¹ * x = (x1⁻¹ * (u * t * u')) * (x⁻¹ * (u * t * u'))⁻¹ := by group
    rw [e3]
    exact (LevelSubgroup D n cc).mul_mem hx1u ((LevelSubgroup D n cc).inv_mem hxy)

theorem doubleCosetOp_comm₂ (hop : OpHyp D c W0 n 𝔞 cc) (hop' : OpHyp D c W0 n 𝔞 (cc + 1)) {t : FiniteAdelicGL₁₁ D}
    {A : LatticeCoefficientModule D c W0 n 𝔞 →ₗ[LevelWeightDiamondAlgebra D c n ⧸ 𝔞] LatticeCoefficientModule D c W0 n 𝔞} {ψ : CoefficientModuleCochains W0 n 𝔞 cc ⟶ CoefficientModuleCochains W0 n 𝔞 cc}
    {ψ' : CoefficientModuleCochains W0 n 𝔞 (cc + 1) ⟶ CoefficientModuleCochains W0 n 𝔞 (cc + 1)} {Rs : Finset (FiniteAdelicGL₁₁ D)}
    (hR : IsReps D (LevelSubgroup D n cc) t Rs) (hR' : IsReps D (LevelSubgroup D n (cc + 1)) t Rs)
    (hRt : ∀ x ∈ Rs, x * t⁻¹ ∈ LevelSubgroup D n (cc + 1))
    (hψ : IsDoubleCosetOperatorOnReps D (LevelSubgroup D n cc) (coefficientModuleRep D c W0 n 𝔞 cc) t A ψ)
    (hψ' : IsDoubleCosetOperatorOnReps D (LevelSubgroup D n (cc + 1)) (coefficientModuleRep D c W0 n 𝔞 (cc + 1)) t A ψ') :
    ψ ≫ incl hop hop' = incl hop hop' ≫ ψ' := by
  apply Rep.hom_ext
  ext f g
  change (Rep.fn D ψ f).1 g = (Rep.fn D ψ' ((incl hop hop').hom.toLinearMap f)).1 g
  rw [hψ Rs hR (fun x hx => levelSubgroup_le₂ n cc (hRt x hx)) f g, hψ' Rs hR' hRt _ g]
  refine Finset.sum_congr rfl fun x hx => ?_
  rw [dif_pos (levelSubgroup_le₂ n cc (hRt x hx)), dif_pos (hRt x hx), rho_eq hop hop']
  rfl

theorem doubleCoset_comp_incl (hop : OpHyp D c W0 n 𝔞 cc) (hop' : OpHyp D c W0 n 𝔞 (cc + 1)) {t : FiniteAdelicGL₁₁ D}
    {mact : FiniteAdelicGL₁₁ D → LatticeCoefficientModule D c W0 n 𝔞 →ₗ[LevelWeightDiamondAlgebra D c n ⧸ 𝔞] LatticeCoefficientModule D c W0 n 𝔞} {ψ : CoefficientModuleCochains W0 n 𝔞 cc ⟶ CoefficientModuleCochains W0 n 𝔞 cc}
    {ψ' : CoefficientModuleCochains W0 n 𝔞 (cc + 1) ⟶ CoefficientModuleCochains W0 n 𝔞 (cc + 1)} {Rs : Finset (FiniteAdelicGL₁₁ D)}
    (hR : IsReps D (LevelSubgroup D n cc) t Rs) (hR' : IsReps D (LevelSubgroup D n (cc + 1)) t Rs)
    (hψ : IsDoubleCosetOperator D (LevelSubgroup D n cc) (coefficientModuleRep D c W0 n 𝔞 cc) t mact ψ)
    (hψ' : IsDoubleCosetOperator D (LevelSubgroup D n (cc + 1)) (coefficientModuleRep D c W0 n 𝔞 (cc + 1)) t mact ψ') :
    ψ ≫ incl hop hop' = incl hop hop' ≫ ψ' := by
  apply Rep.hom_ext
  ext f g
  change (Rep.fn D ψ f).1 g = (Rep.fn D ψ' ((incl hop hop').hom.toLinearMap f)).1 g
  rw [hψ Rs hR f g, hψ' Rs hR' _ g]
  rfl

end ArtinGaloisProofs.LevelInclusion
