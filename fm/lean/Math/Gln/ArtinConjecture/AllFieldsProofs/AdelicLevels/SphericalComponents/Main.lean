import Gln.ArtinConjecture.AllFieldsProofs.AdelicLevels.SphericalComponents.LocalFixedVector
import Gln.ArtinConjecture.AllFieldsProofs.AdelicLevels.SphericalComponents.CongruenceWitness
import Gln.ArtinConjecture.GaloisFields.HeckeAlgebras.SpectralCount.FiniteSubsum
import Gln.ArtinConjecture.GaloisFields.HeckeAlgebras.SpectralCount.EigenvalueProjection
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.SphericalFixedVector
open NumberField
open scoped Classical
open AdelicSymplecticBasics (Pl Fv)
open AutomorphicComparison (Rp GLv)
open UnitaryLift (cP)
open UnitaryBaseChange
open ArtinAllFieldsProofs.EligibleFormCount.Count
attribute [local instance] UnitaryBaseChange.DefiniteFrameBoxes.dS UnitaryBaseChange.DefiniteFrameBoxes.starModule_matrixAlgebra

set_option maxHeartbeats 1000000 in
theorem main : EigensystemSeparation := by
  intro k _ _ n unr so p _ ι κ l M i w₁ W₀ N₀ σ₀ hH hSp hC h₁ m m' θ hm hmm hθ hθ' hfd
  obtain ⟨hn, hAF, hHM, hκ, hla, hsp, hp1, h1W, h1cW, hW, htor, hU₀, hS₀, hLev, -⟩ := hC
  have hθ1 : θ 1 = 1 := hθ' 1 (one_mem _)
  have HH := fun N σ w hw => hH k n unr so l M i N σ w hw hn hAF hHM
  have SS := hSp k n unr so l M i w₁ (hsp w₁ hp1) h₁ m θ hn hAF hHM hθ ⟨m', hθ'⟩
  generalize hZ : UnitaryBaseChange.DefiniteFrameBoxes.conjTransposeFrame n unr so = Z at *
  have hSB : ∀ w : Pl k, w ∉ Z.SB := fun w => by subst hZ; exact Finset.notMem_empty w
  have := hfd
  let T : Submodule ℂ M.Y → Submodule ℂ M.Y := fun N => Submodule.span ℂ (LevelCharacterVectors Z M w₁ h₁ m θ N)
  let CS : Set (Submodule ℂ M.Y) := {N | ∃ σ, IsConstituentWithLocalComponents Z M N σ ∧ IsSphericalAtNonsplitPlaces Z M N}
  have hV1 : T ⊤ ≤ ⨆ N ∈ CS, T N := by
    simp only [T]
    rw [Submodule.span_le, ← Submodule.span_iUnion₂]
    exact SS
  obtain ⟨P, hPs, hPV⟩ := ArtinGaloisProofs.B3spec.fin_sub _ T CS hV1
  let P' := P.filter (fun N => ∃ y ∈ LevelCharacterVectors Z M w₁ h₁ m θ N, y ≠ 0)
  have hP'V : T ⊤ ≤ ⨆ N ∈ P', T N := by
    refine hPV.trans (iSup₂_le fun N hN => ?_)
    by_cases hne : ∃ y ∈ LevelCharacterVectors Z M w₁ h₁ m θ N, y ≠ 0
    · exact le_iSup₂_of_le (f := fun N (_ : N ∈ P') => T N) N (Finset.mem_filter.2 ⟨hN, hne⟩) le_rfl
    · have : T N = ⊥ := Submodule.span_eq_bot.2 (fun x hx => by
        by_contra h0; exact hne ⟨x, hx, h0⟩)
      rw [this]; exact bot_le
  let σc : Submodule ℂ M.Y → ∀ w : Pl k, Rp (GLv (Fin (2 * n + 1)) w) := fun N =>
    if h : ∃ σ, IsConstituentWithLocalComponents Z M N σ ∧ IsSphericalAtNonsplitPlaces Z M N then h.choose else σ₀
  have hPC : ∀ N ∈ P', IsConstituentWithLocalComponents Z M N (σc N) ∧ IsSphericalAtNonsplitPlaces Z M N ∧ ∃ y ∈ LevelCharacterVectors Z M w₁ h₁ m θ N, y ≠ 0 := by
    intro N hN
    obtain ⟨hN1, hne⟩ := Finset.mem_filter.1 hN
    have hE : ∃ σ, IsConstituentWithLocalComponents Z M N σ ∧ IsSphericalAtNonsplitPlaces Z M N := hPs hN1
    have e : σc N = hE.choose := dif_pos hE
    rw [e]
    exact ⟨hE.choose_spec.1, hE.choose_spec.2, hne⟩
  have hHk : ∀ N ∈ P', ∀ w (hw : w ∉ Z.SB), cP w ≠ w → w ≠ w₁ → w ≠ cP w₁ → _ := fun N hN w hw hs e1 e2 =>
    HH N (σc N) w hw (hPC N hN).1 hs (by
      obtain ⟨y, hy, hy0⟩ := (hPC N hN).2.2
      exact ⟨y, hy.1, hy0, fun x hx => levelVector_fixed_at_split_place Z M h₁ m θ hθ1 hy hw hs e1 e2 hx⟩)
  have hcard0 : ∀ w, cP w ≠ w → w ≠ w₁ → w ≠ cP w₁ → Multiset.card (AutomorphicTensorProduct.sat (σ₀ w)) = 2 * n + 1 := fun w hs e1 e2 =>
    (HH N₀ σ₀ w (hSB w) hU₀ hs (loc_fix Z M N₀ (hSB w) hs (σ₀ w) (hU₀.2 w (hSB w) hs) (hLev.2 w hs e1 e2))).2.1
  let Bd := P'.filter (fun N => ¬ Good p ι κ W₀ w₁ σ₀ (σc N))
  let WP : Submodule ℂ M.Y → Pl k × ℕ → Prop := fun N b =>
    OkD (n := n) p W₀ w₁ b ∧
      ¬ ‖nvD (n := n) p ι κ W₀ b (baseHeckeEigenvalue W₀ (σc N) b) - nvD (n := n) p ι κ W₀ b (baseHeckeEigenvalue W₀ σ₀ b)‖ < 1
  let wit : Submodule ℂ M.Y → Pl k × ℕ := fun N => if h : ∃ b, WP N b then h.choose else (w₁, 0)
  have hwit : ∀ N ∈ Bd, WP N (wit N) := by
    intro N hN
    obtain ⟨hN1, hbad⟩ := Finset.mem_filter.1 hN
    have hE : ∃ b, WP N b := exists_witness_of_not_good p ι κ W₀ w₁ σ₀ (σc N) hκ hsp hW h1W h1cW
      (fun w hs e1 e2 => ⟨(hHk N hN1 w (hSB w) hs e1 e2).2.1, hcard0 w hs e1 e2⟩) hbad
    have : wit N = hE.choose := dif_pos hE
    rw [this]; exact hE.choose_spec
  let I := Bd.image wit
  have hI : ∀ b ∈ I, OkD (n := n) p W₀ w₁ b := by
    intro b hb
    obtain ⟨N, hN, rfl⟩ := Finset.mem_image.1 hb
    exact (hwit N hN).1
  have hstep : CongruentEigenvectors Z M p ι κ W₀ w₁ h₁ σ₀ m θ I ⊆ ↑(⨆ N ∈ P' \ Bd, T N) := by
    intro y hy
    have hyV : y ∈ ⨆ N ∈ P', T N := hP'V (Submodule.subset_span hy.1)
    choose hb J c hR hc hcg using hy.2
    let Tb : Pl k × ℕ → (M.Y →ₗ[ℂ] M.Y) := fun b =>
      if h : b ∈ I then ∑ x ∈ J b h, M.π (unitaryElementAtSplitPlace Z b.1 (hb b h) x) else 0
    let cc : Submodule ℂ M.Y → ℂ := fun N => if h : N ∈ Bd then c (wit N) (Finset.mem_image_of_mem wit h) else 0
    refine ArtinGaloisProofs.B3spec.filt Tb LinearMap.id Function.injective_id T (fun N => baseHeckeEigenvalue W₀ (σc N)) P' Bd wit ?_ y cc ?_ hyV
    · intro N hN j hj x hx
      have hm' : wit j ∈ I := Finset.mem_image_of_mem wit hj
      obtain ⟨hs, e1, e2, hjN, -⟩ := hI _ hm'
      have hK := hHk N hN (wit j).1 (hb _ hm') hs e1 e2
      have hTb : Tb (wit j) = ∑ x ∈ J _ hm', M.π (unitaryElementAtSplitPlace Z (wit j).1 (hb _ hm') x) := dif_pos hm'
      induction hx using Submodule.span_induction with
      | mem z hz =>
        have hfix := fun x hx => levelVector_fixed_at_split_place Z M h₁ m θ hθ1 hz (hb _ hm') hs e1 e2 (x := x) hx
        have heig := hK.2.2 z hz.1 hfix (wit j).2 hjN (J _ hm')
        have hJ := hR _ hm'
        unfold IsHeckeCosetRepresentatives at hJ
        rw [hTb, LinearMap.sum_apply]
        simp only [LinearMap.id_apply]
        show HcD Z M (wit j).1 (hb _ hm') (J _ hm') z = baseHeckeEigenvalue W₀ (σc N) (wit j) • z
        unfold baseHeckeEigenvalue
        by_cases h0 : (wit j).1 ∈ W₀
        · rw [if_pos h0] at hJ
          rw [if_pos h0]
          exact heig.2 hJ
        · rw [if_neg h0] at hJ
          rw [if_neg h0]
          exact heig.1 hJ
      | zero => simp
      | add a b _ _ ha hb => rw [map_add, map_add, ha, hb, smul_add]
      | smul a z _ hz => rw [map_smul, map_smul, hz, smul_comm]
    · intro j hj
      have hm' : wit j ∈ I := Finset.mem_image_of_mem wit hj
      have hcj : cc j = c (wit j) hm' := dif_pos hj
      have hTb : Tb (wit j) = ∑ x ∈ J _ hm', M.π (unitaryElementAtSplitPlace Z (wit j).1 (hb _ hm') x) := dif_pos hm'
      refine ⟨?_, fun he => (hwit j hj).2 ?_⟩
      · rw [hTb, LinearMap.sum_apply, hcj]
        exact hc _ hm'
      · rw [← he, hcj]; exact hcg _ hm'
  let Pg := P' \ Bd
  have hPgC : ∀ N ∈ Pg, N ∈ P' ∧ Good p ι κ W₀ w₁ σ₀ (σc N) := by
    intro N hN
    obtain ⟨h1, h2⟩ := Finset.mem_sdiff.1 hN
    refine ⟨h1, ?_⟩
    by_contra hg
    exact h2 (Finset.mem_filter.2 ⟨h1, hg⟩)
  let ρ : FiniteAdelicUnitaryGroup₃ k (UnitaryBaseChange.MatrixAlgebraWithInvolution₂ n k) → (M.Y →ₗ[ℂ] M.Y) := fun g => M.π g
  obtain ⟨t, htP, hti, htsup⟩ := ArtinGaloisProofs.B3spec.greedy ρ Pg (fun N hN =>
    ⟨(hPC N (hPgC N hN).1).1.1.2.1, (hPC N (hPgC N hN).1).1.1.2.2⟩)
  let πf : Fin t.card → Submodule ℂ M.Y := fun y => (t.equivFin.symm y : Submodule ℂ M.Y)
  have hπt : ∀ y, πf y ∈ Pg := fun y => htP (t.equivFin.symm y).2
  have hind : iSupIndep πf := hti.independent.comp t.equivFin.symm.injective
  have hle : ∀ N ∈ Pg, N ≤ ⨆ y, πf y := by
    intro N hN
    refine (Finset.le_sup (f := id) hN).trans ?_
    rw [← htsup]
    refine Finset.sup_le fun x hx => le_iSup_of_le (t.equivFin ⟨x, hx⟩) ?_
    simp [πf]
  refine ⟨I, hI, t.card, πf, fun y => σc (πf y), hind, fun y => ?_, ?_⟩
  ·
    obtain ⟨hyP, hgood⟩ := hPgC (πf y) (hπt y)
    obtain ⟨hU, hSA, -⟩ := hPC (πf y) hyP
    unfold ConstituentCongruenceClauses
    rw [hZ]
    exact ⟨hU, hSA, fun w hs e1 e2 => ⟨(hHk (πf y) hyP w (hSB w) hs e1 e2).1, fun hp => hgood.1 w hs e1 e2 hp⟩,
      hgood.2⟩
  ·
    have hEig : Submodule.span ℂ (CongruentEigenvectors Z M p ι κ W₀ w₁ h₁ σ₀ m θ I) ≤ ⨆ N ∈ Pg, T N := Submodule.span_le.2 hstep
    have hPg : (⨆ N ∈ Pg, T N) ≤ ⨆ y, T (πf y) := by
      refine iSup₂_le fun N hN => Submodule.span_le.2 fun z hz => ?_
      obtain ⟨φs, hvals, hsum, hequi⟩ := ArtinGaloisProofs.B3spec.proj ρ πf hind
        (fun y => (hPC (πf y) (hPgC (πf y) (hπt y)).1).1.1.2.1) (LinearMap.toSpanSingleton ℂ M.Y z)
        (fun v => Submodule.smul_mem _ v (hle N hN hz.1))
      have hzs : z = ∑ y, φs y 1 := by
        have h := LinearMap.congr_fun hsum 1
        rw [LinearMap.toSpanSingleton_apply, one_smul, LinearMap.sum_apply] at h
        exact h
      rw [hzs]
      refine Submodule.sum_mem _ fun y _ => ?_
      have hy : φs y 1 ∈ LevelCharacterVectors Z M w₁ h₁ m θ (πf y) := ⟨hvals y 1, fun u hu hk =>
        hequi u _ LinearMap.id (fun v => by
          simp only [LinearMap.toSpanSingleton_apply, LinearMap.id_apply]
          show M.π u (v • z) = _
          rw [map_smul, hz.2 u hu hk, smul_comm]) y 1⟩
      exact (le_iSup (fun y => T (πf y)) y) (Submodule.subset_span hy)
    have hVle : (⨆ y, T (πf y)) ≤ T ⊤ :=
      iSup_le fun y => Submodule.span_mono fun z hz => ⟨Submodule.mem_top, hz.2⟩
    have hfd2 : FiniteDimensional ℂ (⨆ y, T (πf y) : Submodule ℂ M.Y) := Submodule.finiteDimensional_of_le hVle
    have h1 := Submodule.finrank_mono (hEig.trans hPg)
    have h2 := ArtinGaloisProofs.B3spec.finrank_biSup_le_sum _ (fun y => T (πf y))
      (fun y => (le_iSup (fun y => T (πf y)) y).trans hVle) Finset.univ
    have e : (⨆ y ∈ (Finset.univ : Finset (Fin t.card)), T (πf y)) = ⨆ y, T (πf y) :=
      iSup_congr fun y => iSup_pos (Finset.mem_univ y)
    rw [e] at h2
    exact h1.trans h2

end ArtinAllFieldsProofs.SphericalFixedVector
