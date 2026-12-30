import Gln.ArtinConjecture.GaloisFields.PadicGroups.SchurOrthogonality.Statement
import Gln.ArtinConjecture.GaloisFields.PadicGroups.SchurOrthogonality.InvariantFormUniqueness
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix Filter Topology MeasureTheory
open scoped ComplexConjugate
noncomputable section
namespace ArtinGaloisProofs.SplitSchurOrthogonality
open SymplecticTransfer AdelicSymplecticBasics SymplecticTransfer.G1 WhittakerFunctionals LocalCorrespondence LocalCorrespondence.LF ArtinGaloisProofs.SupercuspidalFixedPlace

theorem mirabolic_last_row_apply {x : LocalCorrespondence.LF} {m : ℕ} {p : x.G (m + 1)} (h : eA (m + 1) x.K ᵥ* p.val = eA (m + 1) x.K)
    (i : Fin (m + 1)) : p.val (Fin.last m) i = if i = Fin.last m then 1 else 0 := by
  rw [← LocalHarmonicAnalysis.MirabolicRankinSelberg.lastBasisVector_vecMul₂ p.val i, h]
  simp [eA, Fin.ext_iff]

theorem xPUniq_holds : ArtinGalois.AutomorphicHeckeAnalysis.WhittakerSchurOrthogonality.BernsteinZelevinskyPairingUnique := by
  intro F k _ _ _ _ _ G Q m hN hNy σ₁ σ₂ hsc hdu hω Λ₁ Λ₂ hΛ₁ hΛ₂ z1 z2 B hBP
  classical
  have hgen : σ₁.Generic := ArtinGalois.EllipticWhittakerLocal.sCGenSt_holds Q.x (m + 1) σ₁ (by omega) hsc
  obtain ⟨c₀, -, hc₀⟩ := ArtinGaloisProofs.KirillovCellSupport.psi_one Q.D
  obtain ⟨b₀, hb₀⟩ : ∃ b₀, Λ₂ b₀ ≠ 0 := by
    by_contra h
    exact z2 (LinearMap.ext fun b => by simpa using not_exists_not.1 h b)
  obtain ⟨lb, hlb⟩ := stab_ex (m := m) b₀
  have hE : ∀ l, ∃ e : σ₁.V, max c₀ lb ≤ l → IsKirillovDeltaVector Q.D.ψ Λ₁ l e := fun l => by
    by_cases h : max c₀ lb ≤ l
    · obtain ⟨e, he⟩ := exists_isKirillovDeltaVector Q.D hgen hΛ₁ z1 (l := l)
        (fun j hj hu => hc₀ j (principalCongruenceSubgroupGL_anti ((le_max_left _ _).trans h) hj) hu)
      exact ⟨e, fun _ => he⟩
    · exact ⟨0, fun h' => absurd h' h⟩
  choose E hE using hE
  let S : Setup Q.D σ₁ σ₂ :=
    { Λ₁ := Λ₁, Λ₂ := Λ₂, h1 := hΛ₁, h2 := hΛ₂, n1 := z1, n2 := z2
      cs := fun a => sc_cs ArtinGalois.EllipticWhittakerLocal.supercuspidalWhittakerMirabolicSupport_holds Q.D.cont Q.D.ne hsc (whittakerFunctional_apply_mem_whittakerModel Λ₁ hΛ₁ a)
      ct := fun b => (isLocallyConstant_of_mem_whittakerModel (whittakerFunctional_apply_mem_whittakerModel Λ₂ hΛ₂ b)).continuous.comp continuous_blockEmbedding₃
      L := max c₀ lb, E := E, hE := hE, b₀ := b₀, hb₀ := hb₀
      fb₀ := fun k hk => hlb k (principalCongruenceSubgroupGL_anti (le_max_right _ _) hk) }
  have hsc' : ∀ a, ∃ C : Set (Q.x.G m), IsCompact C ∧
      ∀ h, kf S.Λ₁ a h ≠ 0 → ∃ u c, UniT u ∧ c ∈ C ∧ h = u * c := by
    intro a
    obtain ⟨C, hC, h⟩ := ArtinGalois.EllipticWhittakerLocal.supercuspidalWhittakerMirabolicSupport_holds Q.x Q.D.ψ Q.D.cont Q.D.ne m σ₁ hsc _ (whittakerFunctional_apply_mem_whittakerModel Λ₁ hΛ₁ a)
    refine ⟨C, hC, fun g hg => ?_⟩
    obtain ⟨u, c, hu, hc, e⟩ := h g (by rw [eval_eq_apply_blockDiagOne]; exact hg)
    exact ⟨u, c, (ArtinGaloisProofs.KirillovCellSupport.unitriangular_iff u).2 hu, hc, e⟩
  have hB : IsBlockDiagInvariantForm B := fun g a b => hBP (dG g) (mirabolic_last_row_apply (eA_vecMul_dG_eq_self g)) a b
  have hBx : ∀ (c : Fin m → Q.x.K) a b, B (σ₁.π (LocalHarmonicAnalysis.MirabolicRankinSelberg.xk (Nat.lt_succ_self m) c) a)
      (σ₂.π (LocalHarmonicAnalysis.MirabolicRankinSelberg.xk (Nat.lt_succ_self m) c) b) = B a b := fun c a b =>
    hBP _ (mirabolic_last_row_apply (LocalHarmonicAnalysis.MirabolicRankinSelberg.eA_vecMul_xk c)) a b
  obtain ⟨C, hC⟩ := S.uniq_main hgen hsc' hB hBx
  obtain ⟨κ, κ0, hκ⟩ := ArtinGaloisProofs.SupercuspidalFixedPlace.per_eq Q m
  refine ⟨C / κ, fun a b => ?_⟩
  rw [hκ, hC a b]
  show C * kirillovBilinearIntegral Λ₁ Λ₂ a b = C / κ * (κ * kirillovBilinearIntegral Λ₁ Λ₂ a b)
  field_simp

end ArtinGaloisProofs.SplitSchurOrthogonality

theorem ArtinGalois.AutomorphicHeckeAnalysis.SpectralMassPieces.xSchur_holds : ArtinGalois.AutomorphicHeckeAnalysis.SpectralMassPieces.XSchur := ArtinGalois.AutomorphicHeckeAnalysis.WhittakerSchurOrthogonality.xSchur_of_mirabolicInvariantPairingUnique ArtinGaloisProofs.SplitSchurOrthogonality.xPUniq_holds
