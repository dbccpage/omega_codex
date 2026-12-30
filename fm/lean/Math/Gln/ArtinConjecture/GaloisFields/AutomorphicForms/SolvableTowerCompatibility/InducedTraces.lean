import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.SolvableTowerCompatibility.AbelianRestriction
set_option autoImplicit false
open NumberField IsDedekindDomain Filter
open scoped Classical Matrix
noncomputable section
namespace ArtinGaloisProofs.AbelianParameterLocalExtension
open ArtinGalois.Aut ArtinGalois.Pair ArtinGalois.Par ArtinGalois.LocalGlobalCompatibilityInputs ArtinGalois.E ArtinGalois.BaseChangeIntermediate ArtinGalois.EL
open LocalCorrespondence (lf WD)

section loc
variable {x : LocalCorrespondence.LF}
def z0 {n : ℕ} (V : WD x n) : WD x n :=
  { ρ := V.ρ, N := 0, smooth := V.smooth, nil := IsNilpotent.zero, rel := fun w => by simp, ss := V.ss }

theorem ind_z0 {m n : ℕ} {ι : Type} [Fintype ι] {y : ι → LocalCorrespondence.LF} {e : ∀ i, LocalCorrespondence.Ext x (y i)} {U : ∀ i, WD (y i) m}
    {V : WD x n} (h : WD.IsInd e U V) : WD.IsInd e (fun i => z0 (U i)) (z0 V) := by
  obtain ⟨hn, j, hs, hj⟩ := h
  exact ⟨hn, j, hs, fun i => ⟨by simp [z0], (hj i).2⟩⟩

theorem range_mul {n m : ℕ} (A : Matrix (Fin n) (Fin m) ℂ) (X : GL (Fin m) ℂ) :
    LinearMap.range (A * X.val).mulVecLin = LinearMap.range A.mulVecLin := by
  rw [Matrix.mulVecLin_mul]
  refine LinearMap.range_comp_of_range_eq_top _ (LinearMap.range_eq_top.2 fun y => ⟨(X⁻¹).val *ᵥ y, ?_⟩)
  simp [Matrix.mulVec_mulVec, Units.mul_inv]

theorem ind_iso {m n : ℕ} {ι : Type} [Fintype ι] {y : ι → LocalCorrespondence.LF} {e : ∀ i, LocalCorrespondence.Ext x (y i)} {U U' : ∀ i, WD (y i) m}
    {V : WD x n} (h : WD.IsInd e U V) (hI : ∀ i, (U' i).Iso (U i)) : WD.IsInd e U' V := by
  obtain ⟨hn, j, hs, hj⟩ := h
  choose X hXN hXρ using hI
  refine ⟨hn, fun i => j i * (X i).val, ?_, fun i => ⟨?_, fun w' w hw => ?_⟩⟩
  · rw [← hs]
    refine iSup_congr fun i => iSup_congr fun w => ?_
    rw [← Matrix.mul_assoc, range_mul]
  · rw [← Matrix.mul_assoc, (hj i).1, Matrix.mul_assoc, hXN i, Matrix.mul_assoc]
  · rw [← Matrix.mul_assoc, (hj i).2 w' w hw, Matrix.mul_assoc, hXρ i w', Matrix.mul_assoc]

theorem iso_z0 (ha : WDa) {n : ℕ} {U V : WD x n} (h : U.tr = V.tr) : (z0 V).Iso (z0 U) := by
  obtain ⟨hm, g, hg⟩ := (ha x).1 n n U V h
  exact ⟨g, by simp [z0], fun w => hg w⟩
end loc

section fam
variable {F : Type} [Field F] [NumberField F]
def fz0 (φ : Fam F) : Fam F :=
  { φ with fin := fun v => z0 (φ.fin v), unr := by filter_upwards [φ.unr] with v hv; exact ⟨rfl, hv.2⟩ }

variable {K : Type} [Field K] [NumberField K] [Algebra F K]
theorem ind_fz0 {φ' : Fam K} {φ : Fam F} (h : Ind φ' φ) : Ind (fz0 φ') (fz0 φ) :=
  ⟨fun v ι _ w e he => ind_z0 (h.1 v ι w e he), h.2.1, h.2.2⟩
end fam

section indtr
variable {a : LocalCorrespondence.ArtinMapFamily} {ε : LocalCorrespondence.EpsilonFactorFunction} {r : LocalCorrespondence.Rec}
variable {F : Type} [Field F] [NumberField F] {K : Type} [Field K] [NumberField K] [Algebra F K]

theorem indTr (hL : LocalCorrespondence.IsLocalLanglandsData a ε r) (hOE : OpsEx) (hR : ArtinGalois.FamilyRanksAndTraces.Ranks) (ha : WDa) {X ρ : Fam K} {ψ θ : Fam F}
    (hX : Ind X ψ) (hρ : Ind ρ θ) (q : RamanujanSelberg.Pl F → Prop)
    (hq : ∀ w : RamanujanSelberg.Pl K, q (w.under (𝓞 F)) → (X.fin w).tr = (ρ.fin w).tr) (hn : X.n = ρ.n) :
    ∀ v, q v → (ψ.fin v).tr = (θ.fin v).tr := by
  have hψθ : ψ.n = θ.n := by rw [hR.1 F K X ψ hX, hR.1 F K ρ θ hρ, hn]
  have hI := (hOE a ε r hL F K).2.2.2.1
  obtain ⟨nX, fX, reX, characterValueIs, drX, dcX, uX⟩ := X
  obtain ⟨nρ, fρ, reρ, coρ, drρ, dcρ, uρ⟩ := ρ
  obtain ⟨nψ, fψ, reψ, coψ, drψ, dcψ, uψ⟩ := ψ
  obtain ⟨nθ, fθ, reθ, coθ, drθ, dcθ, uθ⟩ := θ
  simp only at hn hψθ hq
  subst hn hψθ
  let Y : Fam K := ⟨nX, fun w => if q (w.under (𝓞 F)) then z0 (fρ w) else z0 (fX w), reX, characterValueIs, drX, dcX, by
    filter_upwards [uX, uρ] with w h1 h2
    split_ifs
    · exact ⟨rfl, h2.2⟩
    · exact ⟨rfl, h1.2⟩⟩
  let H : Fam F := ⟨nψ, fun v => if q v then z0 (fθ v) else z0 (fψ v), reψ, coψ, drψ, dcψ, by
    filter_upwards [uψ, uθ] with w h1 h2
    split_ifs
    · exact ⟨rfl, h2.2⟩
    · exact ⟨rfl, h1.2⟩⟩
  have hX0 := ind_fz0 hX
  have hρ0 := ind_fz0 hρ
  have c1 : Ind Y (fz0 ⟨nψ, fψ, reψ, coψ, drψ, dcψ, uψ⟩) := by
    refine ⟨fun v ι _ w e he => ?_, hX.2.1, hX.2.2⟩
    have base := hX0.1 v ι w e he
    by_cases hv : q v
    · refine ind_iso base fun i => ?_
      have hw : q ((w i).1.under (𝓞 F)) := by rw [(w i).2]; exact hv
      show (if q ((w i).1.under (𝓞 F)) then z0 (fρ (w i).1) else z0 (fX (w i).1)).Iso (z0 (fX (w i).1))
      rw [if_pos hw]
      exact iso_z0 ha (hq _ hw)
    · have : (fun i => Y.fin (w i).1) = fun i => z0 (fX (w i).1) := funext fun i => by
        have hw : ¬ q ((w i).1.under (𝓞 F)) := by rw [(w i).2]; exact hv
        show (if q ((w i).1.under (𝓞 F)) then z0 (fρ (w i).1) else z0 (fX (w i).1)) = _
        rw [if_neg hw]
      rw [this]; exact base
  have c2 : Ind Y H := by
    refine ⟨fun v ι _ w e he => ?_, hX.2.1, hX.2.2⟩
    by_cases hv : q v
    · have : (fun i => Y.fin (w i).1) = fun i => z0 (fρ (w i).1) := funext fun i => by
        have hw : q ((w i).1.under (𝓞 F)) := by rw [(w i).2]; exact hv
        show (if q ((w i).1.under (𝓞 F)) then z0 (fρ (w i).1) else z0 (fX (w i).1)) = _
        rw [if_pos hw]
      rw [this]
      show WD.IsInd e _ (if q v then z0 (fθ v) else z0 (fψ v))
      rw [if_pos hv]; exact hρ0.1 v ι w e he
    · have : (fun i => Y.fin (w i).1) = fun i => z0 (fX (w i).1) := funext fun i => by
        have hw : ¬ q ((w i).1.under (𝓞 F)) := by rw [(w i).2]; exact hv
        show (if q ((w i).1.under (𝓞 F)) then z0 (fρ (w i).1) else z0 (fX (w i).1)) = _
        rw [if_neg hw]
      rw [this]
      show WD.IsInd e _ (if q v then z0 (fθ v) else z0 (fψ v))
      rw [if_neg hv]; exact hX0.1 v ι w e he
  have hF := ((hI Y _ H c1).1 c2)
  intro v hv
  have := finite_trace_eq_of_family_iso hF v
  change (z0 (fψ v)).tr = (if q v then z0 (fθ v) else z0 (fψ v)).tr at this
  rw [if_pos hv] at this
  exact this
end indtr
end ArtinGaloisProofs.AbelianParameterLocalExtension
