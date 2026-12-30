import Gln.ArtinConjecture.GaloisFields.Families.AuxiliaryPlaces.HeckeCompatibility
import Gln.ArtinConjecture.GaloisFields.PadicGroups.JacquetLifting.Main
import Gln.ArtinConjecture.GaloisFields.PadicGroups.JacquetModules.Admissibility
import Gln.ArtinConjecture.GaloisFields.PadicGroups.SmoothRepresentations.Admissibility
set_option autoImplicit false
open NumberField IsDedekindDomain
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.SelectedPartAuxiliaryPlace
open ArtinGalois.Fam ArtinGaloisProofs.NebentypusDeterminant ArtinGalois.CohomologicalHeckeSystems ArtinGaloisProofs.f43
open ArtinGalois.ParahoricJacquetModule (ParahoricEigenvectors InvertiblePartEigenspace GEv centralBlockOperator hkJ RootsCong TwoBlockEigenspaceLine)
open ArtinGalois.CyclicBaseChangeInputs (lp lm IsChi)
open DworkFamily.St (Ql)
open LocalCorrespondence (WD)

def C3 {p : ℕ} [Fact p.Prime] (ι : Ql p ≃+* ℂ) (a : LocalCorrespondence.ArtinMapFamily) (r : LocalCorrespondence.Rec) {x : LocalCorrespondence.LF} {N : ℕ} (b : ℕ) (σ : LocalCorrespondence.Irr x N)
    (χ : x.K →*₀ ℂ) (Φ : x.W) : Prop :=
  ∃ U : Fin N → WD x 1, WD.IsSum U 0 (r x N σ) ∧
    ∀ k : Fin N, (k.val < b + 1 → (U k).Unr ∧ ‖ι.symm ((U k).ρ Φ 0 0) - 1‖ < 1) ∧
      (b + 1 ≤ k.val → (∀ w, LocalCorrespondence.LF.deg w = 0 → (U k).ρ w 0 0 = χ (a x w : x.K)) ∧ (U k).N = 0 ∧
        ‖ι.symm ((U k).ρ Φ 0 0) + 1‖ < 1)

theorem local43 (h43 : TwoBlockEigenspaceLine) {p : ℕ} [Fact p.Prime] (hp : p ≠ 2) (ι : Ql p ≃+* ℂ) {a : LocalCorrespondence.ArtinMapFamily} {ε : LocalCorrespondence.EpsilonFactorFunction} {r : LocalCorrespondence.Rec}
    (hL : LocalCorrespondence.IsLocalLanglandsData a ε r) {x : LocalCorrespondence.LF} {b N : ℕ} (hN : N = 2 * b + 1) (σ : LocalCorrespondence.Irr x N) (hg : σ.Generic) (q : ℕ)
    (hqq : q = x.q) (hq : ‖ι.symm (q : ℂ) - 1‖ < 1) (ϖ : x.Kˣ) (χ : x.K →*₀ ℂ) (hχ : IsChi 1 ϖ χ) (Φ : x.W)
    (hΦ : (a x Φ : x.K) = ϖ) :
    (C3 ι a r b σ χ Φ → Module.finrank ℂ ↥(Cut ι q b (EigenspaceHeckeOperator σ (b + 1) hχ le_rfl)) = 1) ∧
      (¬ C3 ι a r b σ χ Φ → Cut ι q b (EigenspaceHeckeOperator σ (b + 1) hχ le_rfl) = ⊥) := by
  subst hN hqq
  have hF : ArtinGalois.ParahoricJacquetModule.InvertiblePartIsoJacquet := ArtinGalois.ParahoricJacquetModule.invertiblePartIsoJacquetOfAdmissible_holds ArtinGalois.ParahoricJacquetModule.jacAdm_holds ArtinGalois.ParahoricJacquetModule.parahoricEigenspaceFinite_holds
  obtain ⟨h1, h2⟩ := h43 p hp ι a ε r hL x b σ hg hq ϖ χ hχ Φ hΦ
  have e := selected_span_eq_generalised_eigenvectors ι hF σ hg hχ hq
  refine ⟨fun h => ?_, fun h => ?_⟩
  · have h' := h1 h
    rw [← e, Submodule.finrank_map_subtype_eq] at h'
    exact h'
  · have h' := h2 h
    rw [← e] at h'
    refine (Submodule.eq_bot_iff _).2 fun v hv => Subtype.ext ?_
    exact (Submodule.eq_bot_iff _).1 h' _ ⟨v, hv, rfl⟩

variable {B : Base} {D : Datum B} {c : Coef B} {n : ℕ} {χ : Arith D} {φ : RamanujanSelberg.G D.K D.N → ℂ} {f : AbstractLevelHeckeAlgebra D c n →+* Ql B.p}
variable {cc : ℕ} (hE : EvF n χ φ f) (hcc : 1 ≤ cc)
  (hm : ∀ u ∈ LevelSubgroup D n cc, ∀ v ∈ LevelSubgroup D n cc, invNebentypusAtPoint f (u * v) = invNebentypusAtPoint f u * invNebentypusAtPoint f v)
  {w : RamanujanSelberg.Pl D.K} {i : Fin D.r} (hn : n ≠ 0) (hv : PlaceLiesAbove w (D.q i n)) {π : (w.adicCompletion D.K)ˣ}
  (hπ : Valued.v (π : w.adicCompletion D.K) = WithZero.exp (-1 : ℤ))
  (σ σ' : LocalCorrespondence.Irr (LocalCorrespondence.lf w) D.N) (e : σ'.V ≃ₗ[ℂ] σ.V) (he : ∀ g v, e (σ'.π g v) = σ.π (th w g) (e v))
  (Uw : Subgroup (GL (Fin D.N) (w.adicCompletion D.K))) (hU : (Uw : Set _) = UpLoc f cc w)

theorem th_diag {k : ℕ} {t : GL (Fin D.N) (w.adicCompletion D.K)}
    (ht : t.val = Matrix.diagonal (fun a : Fin D.N => if a.val < k then
      (if Str D w then (π : w.adicCompletion D.K) else (π : w.adicCompletion D.K)⁻¹) else 1)) :
    th w t = dg (x := LocalCorrespondence.lf w) π (pz k) := by
  by_cases hs : Str D w
  · rw [show th w t = t by simp [th, hs]]
    refine Units.ext ?_
    rw [ht, uniformizerDiagonal_val₂]
    simp [dv, hs, pz]
  · have e1 : t = th w (dg (x := LocalCorrespondence.lf w) π (pz k)) := by
      rw [show th w (dg (x := LocalCorrespondence.lf w) π (pz k)) = inverseTransposeHom₄ (dg (x := LocalCorrespondence.lf w) π (pz k)) by simp [th, hs]]
      refine Units.ext ?_
      show _ = ((dg (x := LocalCorrespondence.lf w) π (pz k))⁻¹).val.transpose
      rw [ht, diagonalElement_inv_val]
      refine Eq.trans ?_ (Matrix.diagonal_transpose _).symm
      refine congrArg Matrix.diagonal (funext fun a => ?_)
      simp only [dv, if_neg hs]
      split_ifs <;> simp
    rw [e1, th_th]

include hE hcc hm hn hπ hU he in
set_option maxHeartbeats 800000 in
theorem local_X (P M : ℕ → Module.End ℂ (Fix σ Uw)) (tP tM : ℕ → GL (Fin D.N) (w.adicCompletion D.K))
    (hP : ∀ k ≤ B.b + 1, (tP k).val = Matrix.diagonal (fun a : Fin D.N => if a.val < k then
      (if Str D w then (π : w.adicCompletion D.K) else (π : w.adicCompletion D.K)⁻¹) else 1) ∧ ArtinGalois.CuspidalCohomologyInputs.IsLocalHeckeOperator σ Uw (tP k) (P k))
    (hM : ∀ k ≤ B.b, (tM k).val = Matrix.diagonal (fun a : Fin D.N => if a.val < B.b + 1 + k then
      (if Str D w then (π : w.adicCompletion D.K) else (π : w.adicCompletion D.K)⁻¹) else 1) ∧ ArtinGalois.CuspidalCohomologyInputs.IsLocalHeckeOperator σ Uw (tM k) (M k))
    (q : ℕ) :
    let X : Submodule ℂ (Fix σ Uw) := NebentypusEigenspace f cc w σ Uw ⊓ ArtinGalois.Fam.gE (P (B.b + 1)) {a | ‖B.iC.symm a‖ = 1} ⊓
      (⨅ j : Fin (B.b + 2), ArtinGalois.Fam.gE (signedPowerCoefficient B.iC q B.b j.val • P j.val - dP B.iC B.b j.val • 1) {a | ‖B.iC.symm a‖ < 1}) ⊓
      (⨅ j : Fin (B.b + 1), ArtinGalois.Fam.gE (cM B.iC q j.val • M j.val - binomialCoefficientImage B.iC B.b j.val • P (B.b + 1)) {a | ‖B.iC.symm a‖ < 1})
    X = (Cut B.iC q B.b (EigenspaceHeckeOperator σ' (B.b + 1) (residualNebentypusCharacter_isChi (f := f) hv hπ) le_rfl)).map (eigenspaceToFixedVectors hv hπ σ σ' e Uw) ∧
      Function.Injective (eigenspaceToFixedVectors (f := f) hv hπ σ σ' e Uw) := by
  intro X
  let j := eigenspaceToFixedVectors (f := f) hv hπ σ σ' e Uw
  let H := EigenspaceHeckeOperator σ' (B.b + 1) (residualNebentypusCharacter_isChi (f := f) hv hπ) le_rfl
  have hjv := coe_jmap_apply hE hcc hm hn hv hπ σ σ' e he Uw hU
  have hj : Function.Injective j := fun u u' h => Subtype.ext (e.injective (by rw [← hjv, ← hjv, h]))
  have hPj : ∀ k ≤ B.b + 1, ∀ u, P k (j u) = j (H k u) := fun k hk u =>
    hk_eq hE hcc hm hn hv hπ σ σ' e he Uw hU (th_diag (hP k hk).1) (hP k hk).2 u
  have hMj : ∀ k ≤ B.b, ∀ u, M k (j u) = j (H (B.b + 1 + k) u) := fun k hk u =>
    hk_eq hE hcc hm hn hv hπ σ σ' e he Uw hU (th_diag (hM k hk).1) (hM k hk).2 u
  have hneb : ∀ u, j u ∈ NebentypusEigenspace f cc w σ Uw := fun u => by
    rw [mem_nebentypusEigenspace_iff hE hcc hm hn hv hπ σ Uw, hjv]
    exact (mem_parahoric_eigenspace_iff σ σ' e he _ u.1).1 u.2
  have hmem : ∀ u, j u ∈ X ↔ u ∈ Cut B.iC q B.b H := fun u => by
    simp only [X, Cut, Submodule.mem_inf, Submodule.mem_iInf, hneb u, true_and]
    refine and_congr (and_congr (gE_map j hj (hPj _ le_rfl) _ u) (forall_congr' fun k => gE_map j hj (fun v => ?_) _ u))
      (forall_congr' fun k => gE_map j hj (fun v => ?_) _ u)
    · simp [hPj k.val (by omega) v]
    · simp [hMj k.val (by omega) v, hPj (B.b + 1) le_rfl v]
  refine ⟨le_antisymm (fun v hv' => ?_) ?_, hj⟩
  · have h1 : v ∈ NebentypusEigenspace f cc w σ Uw := hv'.1.1.1
    have h2 : e.symm v.1 ∈ ParahoricEigenvectors σ' (B.b + 1) 1 π (residualNebentypusCharacter f hv hπ) := by
      rw [mem_parahoric_eigenspace_iff σ σ' e he, e.apply_symm_apply]
      exact (mem_nebentypusEigenspace_iff hE hcc hm hn hv hπ σ Uw v).1 h1
    have h3 : j ⟨e.symm v.1, h2⟩ = v := Subtype.ext (by rw [hjv]; exact e.apply_symm_apply _)
    exact ⟨_, (hmem ⟨e.symm v.1, h2⟩).1 (by rw [h3]; exact hv'), h3⟩
  · rintro _ ⟨u, hu, rfl⟩
    exact (hmem u).2 hu

end ArtinGaloisProofs.SelectedPartAuxiliaryPlace
