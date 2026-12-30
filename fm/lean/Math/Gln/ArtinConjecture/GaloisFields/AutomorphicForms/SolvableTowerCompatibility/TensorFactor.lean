import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.SolvableTowerCompatibility.SinglePrime
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.SolvableTowerCompatibility.InducedTraces
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.SolvableTowerCompatibility.SumOfFamilies
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.SolvableTowerCompatibility.GaloisDecomposition
set_option autoImplicit false
open NumberField IsDedekindDomain Filter
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.AbelianParameterLocalExtension
open ArtinGalois.Aut ArtinGalois.Pair ArtinGalois.Par ArtinGalois.LocalGlobalCompatibilityInputs ArtinGalois.E ArtinGalois.BaseChangeIntermediate ArtinGalois.EL
open LocalCorrespondence (lf WD)

theorem under_surj {F L : Type} [Field F] [NumberField F] [Field L] [NumberField L] [Algebra F L]
    (v : RamanujanSelberg.Pl F) : ∃ w : RamanujanSelberg.Pl L, w.under (𝓞 F) = v := by
  obtain ⟨p, hp, hne⟩ := v
  obtain ⟨P, hP, rfl⟩ := p.exists_ideal_over_prime_of_isIntegral_of_isDomain (S := 𝓞 L) (by simp)
  exact ⟨⟨P, hP, by aesop⟩, rfl⟩

section core
variable {a : LocalCorrespondence.ArtinMapFamily} {ε : LocalCorrespondence.EpsilonFactorFunction} {r : LocalCorrespondence.Rec}

theorem piece (hL : LocalCorrespondence.IsLocalLanglandsData a ε r) (hR : ArtinGalois.FamilyRanksAndTraces.Ranks) (hOE : OpsEx) (hOK : OpsKeep) (hOP : OpsProj) (hC : Comp)
    (hD : WeakTransferIffDataEq) (hS : LocalCorrespondence.LocalDataNonempty) (hM : Main) (ha : WDa) (hL2 : L2c) (hTw : Towers) (hSm : SmallSum) (hFS : FunSum)
    {K C : Type} [Field K] [NumberField K] [Field C] [NumberField C] (d : Dec ℚ K C) [IsGalois ℚ C]
    (hab : ∀ s t : Gal(C/ℚ), s * t = t * s) (i : Fin d.r) {σ : RamanujanSelberg.Form K} (hσ : Sph σ.φ) (hT : HasTowerBaseChanges σ)
    (htw : IsTw σ σ) {φ : Fam K} (hφ : OfForm r σ φ) {l : RamanujanSelberg.Pl ℚ}
    (hAb : ∀ u : RamanujanSelberg.Pl K, u.under (𝓞 ℚ) = l → Abel (φ.fin u)) (hφd : HasDat φ (cuspFormDatum σ)) :
    letI := d.nf i; letI := d.a₁ i; letI := d.a₂ i
    ∃ (ρ : Fam (d.M i)) (ψ θ : Fam C), Res φ ρ ∧ Ind ρ θ ∧ Functional ε r ψ ∧ Poly ψ ∧ HasAutomorphicDeterminant r ψ ∧
      (∀ v : RamanujanSelberg.Pl C, v.under (𝓞 ℚ) = l → (ψ.fin v).tr = (θ.fin v).tr) ∧
      (∀ᶠ v : RamanujanSelberg.Pl C in cofinite, (ψ.fin v).tr = (θ.fin v).tr) := by
  letI := d.nf i; letI := d.a₁ i; letI := d.a₂ i
  obtain ⟨hG, hnil⟩ := dec_gal d hab i
  obtain ⟨S, hS1, hS2, hS3⟩ := inv_singlePrime_of_spherical_ofForm (M := d.M i) hL hR hOE hOP hC hD hS hM ha hL2 hTw hnil hT htw hAb hσ hφ
  obtain ⟨X, hX⟩ := (hC a ε r hL (d.M i) S hS1.2).1
  obtain ⟨ρ, hρ⟩ := ((hOE a ε r hL K (d.M i)).1 φ φ).2.2.2.2
  obtain ⟨ψ, hψ⟩ := (hOE a ε r hL C (d.M i)).2.1 X
  obtain ⟨θ, hθ⟩ := (hOE a ε r hL C (d.M i)).2.1 ρ
  obtain ⟨w₀, hw₀⟩ := under_surj (F := ℚ) (L := d.M i) l
  have hn : X.n = ρ.n := rank_of_tr (hS3 X ρ hX hρ w₀ hw₀)
  have hXc := (hC a ε r hL (d.M i) S hS1.2).2 X hX
  have hρd := ((hOK a ε r hL K (d.M i)).2.1 φ ρ hρ).2.2.2 _ hφd
  have hnear : ArtinGalois.Par.Near X ρ := ((hOK a ε r hL (d.M i) (d.M i)).2.2.2.2.2 X ρ _ _ hXc.2.1 hρd).2 ⟨hn, hS2⟩
  have key := indTr hL hOE hR ha hψ hθ
    (fun v => ∀ w : RamanujanSelberg.Pl (d.M i), w.under (𝓞 C) = v → (X.fin w).tr = (ρ.fin w).tr) (fun w hw => hw w rfl) hn
  refine ⟨ρ, ψ, θ, hρ, hθ, (hFS a ε r hL C (d.M i) S S X X X hS1 hS1 hX hX).2.2 ψ hψ, ?_, ?_, ?_, ?_⟩
  · have hsm := hSm a ε r hL (d.M i) S X hS1 hX
    have pX := ((hOK a ε r hL (d.M i) (d.M i)).2.2.2.2.1 X X).2.2 hsm
    exact ((hOK a ε r hL C (d.M i)).1 X ψ hψ).2.2.1 pX
  · exact ((hOK a ε r hL C (d.M i)).1 X ψ hψ).2.1 hXc.2.2.1
  · intro v hv
    refine key v fun w hw => hS3 X ρ hX hρ w ?_
    rw [← under_tr (A := ℚ) (B := C) w, hw, hv]
  · filter_upwards [((Filter.eventually_cofinite.1 hnear).image fun w : RamanujanSelberg.Pl (d.M i) => w.under (𝓞 C)).compl_mem_cofinite] with v hv
    refine key v fun w hw => ?_
    by_contra hne
    exact hv ⟨w, hne, hw⟩

theorem core (hR : ArtinGalois.FamilyRanksAndTraces.Ranks) : ArtinGalois.AbelianUnramifiedComparison.AbelianComparisonReduction := by
  intro _ hM hB hO hMk hFG hFS hE22 hL2 ha _ _ _
  intro a ε r hL K C _ _ hTR hAG l σ P φ φ₀ X₀ φC XC hTow hAb hφ hWI hInd hX₀ hRφ hRX c hc μ hμ
  obtain ⟨hOE, hOK, hOP, -, hOF⟩ := hO
  have hS : LocalCorrespondence.LocalDataNonempty := hM.llc.2.1
  have hC := hM.comp
  have hD := hB.dict
  have hSm := hM.small
  have hNP := hB.nearPar
  have hTw := hB.towers
  haveI := hTR
  haveI : IsGalois ℚ C := hAG.toIsGalois
  have hab : ∀ s t : Gal(C/ℚ), s * t = t * s := fun s t => hAG.toIsMulCommutative.is_comm.comm s t
  have hsol : Group.IsSolvable Gal(C/ℚ) := by
    letI : CommGroup Gal(C/ℚ) := { (inferInstance : Group Gal(C/ℚ)) with mul_comm := hab }
    infer_instance
  have hσ : Sph σ.φ := hWI.1
  have hP : IsSum P := (hD ℚ K).2.2.1 σ P hWI
  obtain ⟨PC, hPC, -, hPCt⟩ := invariant_of_isSolvable hL hR hOE hOP hC hD hS hM hTw (C := C) hsol hP hX₀
  obtain ⟨Y, hY⟩ := (hC a ε r hL C PC hPC.2).1
  have hYt : ∀ w, (Y.fin w).tr = (XC.fin w).tr := fun w => hPCt Y XC hY hRX w trivial
  have hφs : OfSum r (single σ) φ := ((hOE a ε r hL K K).2.2.2.2.2 σ φ).2 hφ
  have hφd : HasDat φ (cuspFormDatum σ) := by
    have := ((hC a ε r hL K (single σ) fun _ => hσ).2 φ hφs).2.1
    rwa [sumDatum_single_eq] at this
  obtain ⟨χ₀, hχ1, hχs, hχd⟩ := triv hL hOE hC hS hM hB K
  have htw : IsTw σ σ := ⟨hσ, χ₀, hχ1, hχs, by
    filter_upwards [hχd] with v hv m hm
    show cuspFormDatum σ v m = cuspFormDatum σ v m * cuspFormDatum χ₀ v m
    rw [hv m hm]; simp⟩
  obtain ⟨d⟩ := (hB.mackey ℚ K C).1
  choose ρ ψ θ hρ hθ hfψ hpψ hdψ hl hae using fun i =>
    piece hL hR hOE hOK hOP hC hD hS hM ha hL2 hTw hSm hFS d hab i hσ hTow htw hφ hAb hφd
  have hr : 0 < d.r := by
    obtain ⟨f1⟩ : Nonempty (K →ₐ[ℚ] AlgebraicClosure ℚ) := ⟨IsAlgClosed.lift⟩
    obtain ⟨f2⟩ : Nonempty (C →ₐ[ℚ] AlgebraicClosure ℚ) := ⟨IsAlgClosed.lift⟩
    obtain ⟨p, -⟩ := d.univ (AlgebraicClosure ℚ) f1.toRingHom f2.toRingHom (Subsingleton.elim _ _)
    exact Fin.pos p.1
  obtain ⟨k, hk⟩ : ∃ k, d.r = k + 1 := ⟨d.r - 1, by omega⟩
  obtain ⟨Z, hfZ, hpZ, hdZ, htZ⟩ := fold hL hR hOE hOK hOP hOF hNP hSm k (fun j => ψ (Fin.cast hk.symm j))
    (fun j => ⟨hfψ _, hpψ _, hdψ _⟩)
  have hZ : ∀ v, (Z.fin v).tr = ∑ i, ((ψ i).fin v).tr := fun v => by
    rw [htZ v]; exact Fintype.sum_equiv (finCongr hk.symm) _ _ (fun _ => rfl)
  have hmk := hMk ℚ K C d φ φ₀ φC θ hInd hRφ (fun i => ⟨ρ i, hρ i, hθ i⟩)
  have hφC : ∀ v, (φC.fin v).tr = ∑ i, ((θ i).fin v).tr := fun v => by
    have := hmk.1 v; simpa using this
  have hX₀c := (hC a ε r hL ℚ P hP.2).2 X₀ hX₀
  have hφ₀d : HasDat φ₀ (ind ℚ (cuspFormDatum σ)) := ((hOK a ε r hL ℚ K).1 φ φ₀ hInd).2.2.2 _ hφd
  have hn0 : X₀.n = φ₀.n := by
    obtain ⟨hσn, -⟩ := hφ
    rw [hX₀c.1, hWI.2.2.1, hR.1 ℚ K φ φ₀ hInd, ← hσn, mul_comm]
  have hN0 : ArtinGalois.Par.Near X₀ φ₀ :=
    ((hOK a ε r hL ℚ ℚ).2.2.2.2.2 X₀ φ₀ _ _ hX₀c.2.1 hφ₀d).2 ⟨hn0, ((hD ℚ K).1 σ P hσ hP).1 hWI⟩
  have hNC : ∀ᶠ w : RamanujanSelberg.Pl C in cofinite, (XC.fin w).tr = (φC.fin w).tr := by
    filter_upwards [ArtinGaloisProofs.WeakTransferDataEquality.under_ae (K := C) hN0] with w hw
    exact res_eq hS hRX hRφ w hw
  have hNYZ : ArtinGalois.Par.Near Y Z := by
    filter_upwards [hNC, eventually_all.2 hae] with v h1 h2
    rw [hYt, h1, hφC, hZ]
    exact Finset.sum_congr rfl fun i _ => (h2 i).symm
  have hYf := (hFS a ε r hL C C PC PC Y Y Y hPC hPC hY hY).1
  have hYp := ((hOK a ε r hL C C).2.2.2.2.1 Y Y).2.2 (hSm a ε r hL C PC Y hPC hY)
  have hYd := ((hC a ε r hL C PC hPC.2).2 Y hY).2.2.1
  have hG := hFG a ε r hL C Y Z hNYZ hYf hfZ hYp
  have hE := ((hE22 a ε r hL C Y Z hNYZ hYd hdZ hG).1 c).2.1 μ hμ
  calc mult (XC.fin c) μ = mult (Y.fin c) μ := mult_of_tr ha _ _ (hYt c).symm μ
    _ = mult (Z.fin c) μ := hE
    _ = mult (φC.fin c) μ := mult_of_tr ha _ _ (by
        rw [hZ, hφC]; exact Finset.sum_congr rfl fun i _ => hl i c hc) μ
end core
end ArtinGaloisProofs.AbelianParameterLocalExtension
