import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.BoundedParameters.MackeySummands
set_option autoImplicit false
open NumberField IsDedekindDomain Filter
open scoped Classical Matrix
noncomputable section
namespace ArtinGaloisProofs.e_l1c
open ArtinGalois.Aut ArtinGalois.Pair ArtinGalois.Par ArtinGalois.LocalGlobalCompatibilityInputs ArtinGalois.E ArtinGalois.BaseChangeIntermediate ArtinGalois.ConverseMainTheoremsReduction ArtinGalois.EL
open LocalCorrespondence (WD lf)

section ypart
variable {x : LocalCorrespondence.LF}

theorem tr_of_iso {n : ℕ} {V U : WD x n} (h : V.Iso U) : U.tr = V.tr := by
  obtain ⟨X, -, hX⟩ := h
  funext w
  have : U.ρ w = X.val * V.ρ w * (X⁻¹ : GL (Fin n) ℂ).val := by
    calc U.ρ w = U.ρ w * X.val * (X⁻¹ : GL (Fin n) ℂ).val := by
          rw [Matrix.mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one, Matrix.mul_one]
      _ = _ := by rw [hX w]
  simp only [WD.tr]
  rw [this, Matrix.trace_mul_comm, ← Matrix.mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one,
    Matrix.one_mul]

theorem tr_of_iso_cast {n m : ℕ} (h : n = m) {V : WD x n} {U : WD x m} (hi : (h ▸ V : WD x m).Iso U) :
    U.tr = V.tr := by subst h; exact tr_of_iso hi

theorem tr_dual_cast (hR : ArtinGalois.FamilyRanksAndTraces.Ranks) {n m : ℕ} (h : n = m) {V : WD x n} {U : WD x m}
    (hd : (h ▸ V : WD x m).IsDual U) (w : x.W) : U.tr w = V.tr w⁻¹ := by
  subst h; exact hR.2.2.2.2.1 x n V U hd w

theorem nrm_zero_fun : (LocalCorrespondence.LF.nrm 0 : x.W → ℂ) = 1 := by funext w; exact nrm_zero w
end ypart

section ypart2
variable {F : Type} [Field F] [NumberField F]

theorem tr_ofSum (hR : ArtinGalois.FamilyRanksAndTraces.Ranks) {A : RamanujanSelberg.RealIsobaricSum F} {X : Fam F} (hA : A.Unitary)
    (θ : Fin A.r → Fam F) (hθ : ∀ v, WD.IsSum (fun i => (θ i).fin v) (fun i => (A.x i : ℂ)) (X.fin v))
    (u : RamanujanSelberg.Pl F) : (X.fin u).tr = ∑ i, ((θ i).fin u).tr := by
  rw [tr_isSum hR _ _ _ (hθ u)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [hA i]; simp [nrm_zero_fun]

theorem y_part (hM : Main) (hB : Base) (hO : Ops) (hFS : FunSum) (hR : ArtinGalois.FamilyRanksAndTraces.Ranks) {a : LocalCorrespondence.ArtinMapFamily} {ε : LocalCorrespondence.EpsilonFactorFunction}
    {r : LocalCorrespondence.Rec} (hL : LocalCorrespondence.IsLocalLanglandsData a ε r) (A : RamanujanSelberg.RealIsobaricSum F) (X : Fam F) (hA : IsSum A) (hX : OfSum r A X) :
    ∃ Y : Fam F, Functional ε r Y ∧ HasAutomorphicDeterminant r Y ∧ Poly Y ∧
      ∀ u, (Y.fin u).tr = fun w => (X.fin u).tr w * (X.fin u).tr w⁻¹ := by
  have e := hO.1 a ε r hL F F
  have k := hO.2.1 a ε r hL F F
  choose gd hgd using fun i => (hB.tw F).2.1 (A.f i) (hA.2 i)
  let A' : RamanujanSelberg.RealIsobaricSum F := ⟨A.r, gd, fun _ => 0⟩
  have hA' : IsSum A' := ⟨fun _ => rfl, fun i => (hgd i).1⟩
  obtain ⟨X'', hX''⟩ := (hM.comp a ε r hL F A' hA'.2).1
  obtain ⟨Y, hY⟩ := (e.1 X X'').1
  have cX := (hM.comp a ε r hL F A hA.2).2 X hX
  have cX'' := (hM.comp a ε r hL F A' hA'.2).2 X'' hX''
  have pX : Poly X := (k.2.2.2.2.1 X X).2.2 (hM.small a ε r hL F A X hA hX)
  have pX'' : Poly X'' := (k.2.2.2.2.1 X'' X'').2.2 (hM.small a ε r hL F A' X'' hA' hX'')
  have tY := k.2.2.1 X X'' Y hY
  refine ⟨Y, ((hFS a ε r hL F F A A' X X'' Y hA hA' hX hX'').2.1 hY).1, tY.1 cX.2.2.1 cX''.2.2.1,
    tY.2.1 pX pX'', fun u => ?_⟩
  obtain ⟨θ, hθ, hθs, -⟩ := hX
  obtain ⟨θ'', hθ'', hθ''s, -⟩ := hX''
  have hdual : ∀ i, ((θ'' i).fin u).tr = fun w => ((θ i).fin u).tr w⁻¹ := by
    intro i
    obtain ⟨θd, hθd⟩ := (e.1 (θ i) (θ i)).2.1
    have hod : OfForm r (gd i) θd := ((hM.compTw a ε r hL F (A.f i) (gd i) (θ i) θd (hθ i) (hgd i).1).1 hθd (hgd i).2.2)
    obtain ⟨-, hn, hiso⟩ := family_iso_of_ofForm hM hO hL hod (hθ'' i)
    rw [tr_of_iso_cast hn (hiso u)]
    obtain ⟨hn', hfin, -⟩ := hθd
    funext w
    exact tr_dual_cast hR hn' (hfin u) w
  rw [hR.2.2.2.1 _ _ _ _ _ _ _ (hY.1 u)]
  funext w
  rw [Pi.mul_apply, tr_ofSum hR hA.1 θ hθs u, tr_ofSum hR (fun _ => rfl) θ'' hθ''s u]
  simp only [Finset.sum_apply, hdual]
  rfl
end ypart2
end ArtinGaloisProofs.e_l1c
