import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.ThetaSpectralDecomposition.SatakeSums
set_option autoImplicit false
set_option maxHeartbeats 800000
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.HeckeSpectralProjection
open NumberField DworkFamily.St ArtinGalois.FieldTowers ArtinGalois.AW ArtinGalois.PW ArtinGalois.AW.Places ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.AsaiFamilyMasses ArtinGalois.EllipticWhittakerLocal ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.SliceCentralCharacter ArtinGalois.AutomorphicHeckeAnalysis.Sp ArtinGaloisProofs.ThetaSpectralExpansion

def HeckeWordRelation {k : Fld} [NumberField k] [IsCMField k] {k' L K : Fld} [NumberField K] [NumberField L]
    {hS : Setting k k' L K} {T : ArtinGalois.TwistedNonvanishingTowers₂.Twist k k' L K hS} {Tw : Tower2 k} {n : ℕ} {gc : ArtinGalois.TwistedNonvanishingTowers₂.GoodnessConstants} {g : GlobalChoices k}
    {κ : ℕ} {O : ℝ} (S : Sys T Tw n gc g κ O) (t : RamanujanSelberg.G k (2 * n + 1)) : Prop :=
  ∀ i μ, IsSupportedOffS T Tw n gc μ → ∃ (J : ℕ) (c : Fin J → ℂ)
    (l : Fin J → List (Σ w : RamanujanSelberg.Pl k, GL (Fin (2 * n + 1)) (w.adicCompletion k))), (∀ j, ∀ p ∈ l j, p.1 ∉ Tw.S) ∧
    (∀ a : RamanujanSelberg.Pl k → Fin (2 * n + 1) → ℂ, (∀ w b, a w b ≠ 0) → ∑ j, c j * ((l j).map fun p => sphericalHeckeEigenvalue₂ p.1 (a p.1) p.2).prod =
      mono (fun p => (∑ b, a (wOf p) b ^ deg p - mu p) / (Real.sqrt (deg p) : ℂ)) μ) ∧
    ∀ s, g.InAdelicSymmetricSpace s → S.Φf i μ s =
      ∑ j, c j * (l j).foldr (fun p f => RamanujanSelberg.hecke p.1 p.2 f) (fun x => S.Φf i 0 (g.act s (x * t⁻¹))) t

def fib {k : Fld} [NumberField k] {N J : ℕ} (φ : Fin J → RamanujanSelberg.G k N → ℂ) {ι : Type} (gj : Fin J → ι) (τ : ι) :
    RamanujanSelberg.G k N → ℂ := fun z => ∑ j ∈ Finset.univ.filter (fun j => gj j = τ), φ j z

def comp {k : Fld} [NumberField k] {N J : ℕ} (t : RamanujanSelberg.G k N) (φ : Fin J → RamanujanSelberg.G k N → ℂ) {ι : Type} (gj : Fin J → ι)
    (τ : ι) : RamanujanSelberg.G k N → ℂ := fun y => fib φ gj τ (y * t)

theorem core (hC : ThC) (hCu : ThetaTranslateAdmissible) (hFin : SpectralFinitenessCM) (hM : ThetaComponentMemFamily) (hMS : MemShape)
    (hIn : ArtinGalois.BaseChangeLemmaOfInputs.In) (hSubgroupTreeOfCharts : Tree) (hSat : SatakeG) (hFC : ArtinGalois.BaseChangeLemmaOfInputs.FamCount) :
    ForallGlobalChoices fun k _ _ _ _ _ _ _ _ T gc g n O => ∃ κ₀ : ℕ, ∀ κ ≥ κ₀, ∀ Tw : Tower2 k, Tw.N = 2 * n + 1 →
      ∀ (S : Sys T Tw n gc g κ O) t, TOk S t → HeckeWordRelation S t → ∀ i, ∃ (J : ℕ) (φ : Fin J → RamanujanSelberg.G k (2 * n + 1) → ℂ)
        (a : Fin J → RamanujanSelberg.Pl k → Multiset ℂ) (gj : Fin J → Mem Tw i),
        EigDec Tw.S (fun z => g.θ (S.Φ i 0) (z * t⁻¹)) J φ a ∧
        (∀ j, (gj j).1 = fun w : {w : RamanujanSelberg.Pl k // w ∉ Tw.S} => a j w.1) ∧
        (∀ x, g.θ (S.Φ i 0) x = ∑ᶠ τ, comp t φ gj τ x) ∧
        ∀ μ, IsSupportedOffS T Tw n gc μ → (g.Z _).WhittakerCoefficientAt (g.θ (S.Φ i μ)) 1 =
          ∑ᶠ τ : Mem Tw i, (g.Z _).WhittakerCoefficientAt (comp t φ gj τ) 1 * mon T Tw n gc i μ ((W0 T Tw n gc).ev i τ).2 := by
  intro k _ _ k' L K _ _ hS T gc hB g n O hn
  obtain ⟨κ1, h1⟩ := hCu hIn hSubgroupTreeOfCharts hSat hFC k k' L K hS T gc hB g n O hn
  obtain ⟨κ2, h2⟩ := hM hIn hSubgroupTreeOfCharts hSat hFC k k' L K hS T gc hB g n O hn
  obtain ⟨κ3, h3⟩ := (th_of inv (thetaHeckeWordExpansion_of hkFin thR hC)) hIn hSubgroupTreeOfCharts hSat hFC k k' L K hS T gc hB g n O hn
  refine ⟨max κ1 (max κ2 κ3), fun κ hκ Tw hN S t ht hrel i => ?_⟩
  have hκ1 : κ1 ≤ κ := le_trans (le_max_left _ _) hκ
  have hκ2 : κ2 ≤ κ := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hκ
  have hκ3 : κ3 ≤ κ := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hκ
  obtain ⟨J, φ, a, hdec⟩ := hFin k (2 * n + 1) Tw.S (fun z => g.θ (S.Φ i 0) (z * t⁻¹)) (by omega)
    (h1 κ hκ1 Tw hN S t ht i)
  have hmem := h2 κ hκ2 Tw hN S t ht i J φ a hdec
  have hfin : i.2.1.Finite := by
    obtain ⟨C, hC'⟩ := hFC k hB Tw
    obtain ⟨t₀, -, hF0⟩ := i.2.2
    exact (hC' i.1).1.subset (by rw [hF0]; exact fun x hx => hx.1)
  let gj : Fin J → Mem Tw i := fun j => ⟨_, hmem j, hfin⟩
  let _ : Fintype (Mem Tw i) := Fintype.ofFinite _
  obtain ⟨hsum, hcusp, hsat, hdist⟩ := hdec
  have hdecF : ∀ z, g.θ (S.Φ i 0) (z * t⁻¹) = ∑ τ, fib φ gj τ z := by
    intro z
    rw [show g.θ (S.Φ i 0) (z * t⁻¹) = ∑ j, φ j z from hsum z]
    exact (Finset.sum_fiberwise Finset.univ gj (fun j => φ j z)).symm
  have hsatF : ∀ τ : Mem Tw i, ∀ w ∉ Tw.S, RamanujanSelberg.Sat w (fib φ gj τ) (Finset.univ.val.map (sv Tw n τ.1 w)) := by
    intro τ w hw
    have ht' : τ.1 ∈ Tw.Floor i.1 := floor_of Tw i τ
    have hcard : (satAt Tw τ.1 w).card = 2 * n + 1 := (ArtinGaloisProofs.g1true.satAt_card Tw ht' w hw).trans hN
    have hm : Finset.univ.val.map (sv Tw n τ.1 w) = satAt Tw τ.1 w := ArtinGaloisProofs.g1true.map_getD _ hcard
    rw [hm]
    refine sat_sum hkFin w _ hcard _ φ fun j hj => ?_
    have hj' : gj j = τ := (Finset.mem_filter.1 hj).2
    have e : a j w = satAt Tw τ.1 w := by
      rw [← hj']
      simp only [satAt, dif_pos hw, gj]
    rw [← e]
    exact hsat j w hw
  have hint : ∀ τ : Mem Tw i, MeasureTheory.IntegrableOn (fun u : AdelicUpperUnipotent k (2 * n + 1) =>
      fib φ gj τ (u.1 * 1 * t) * ((g.Z _).χ u.1)⁻¹) (g.Z _).DU (g.Z _).μU := by
    intro τ
    have e : (fun u : AdelicUpperUnipotent k (2 * n + 1) => fib φ gj τ (u.1 * 1 * t) * ((g.Z _).χ u.1)⁻¹) = fun u =>
        ∑ j ∈ Finset.univ.filter (fun j => gj j = τ), φ j (u.1 * 1 * t) * ((g.Z _).χ u.1)⁻¹ := by
      funext u; unfold fib; rw [Finset.sum_mul]
    rw [e]
    exact MeasureTheory.integrable_finsetSum _ fun j _ => intOn g (φ j) (hcusp j) t
  have hnz : ∀ τ : Mem Tw i, ∀ w b, sv Tw n τ.1 w b ≠ 0 := fun τ =>
    (spM_shape hMS hIn hSubgroupTreeOfCharts hSat hFC k k' L K hS T gc hB g n O hn Tw hN i τ).1
  refine ⟨J, φ, a, gj, ⟨hsum, hcusp, hsat, hdist⟩, fun j => rfl, fun x => ?_, fun μ hμ => ?_⟩
  · rw [finsum_eq_sum_of_fintype]
    have e := hdecF (x * t)
    rw [mul_inv_cancel_right] at e
    exact e
  · obtain ⟨J', c, l, hl, hid, hΦ⟩ := hrel i μ hμ
    rw [h3 κ hκ3 Tw hN S t ht i μ J' c l hl hΦ, finsum_eq_sum_of_fintype]
    have hhw : ∀ j y, hw (g.θ (S.Φ i 0)) t (l j) y =
        ∑ τ, ((l j).map fun p => sphericalHeckeEigenvalue₂ p.1 (sv Tw n τ.1 p.1) p.2).prod * fib φ gj τ (y * t) := by
      intro j y
      unfold hw
      have e1 : (fun x => g.θ (S.Φ i 0) (y * x * t⁻¹)) =
          fun x => ∑ τ ∈ Finset.univ, (fun τ x => fib φ gj τ (y * x)) τ x := by
        funext x
        rw [hdecF (y * x)]
      rw [e1, word_sum hkFin]
      refine Finset.sum_congr rfl fun τ _ => ?_
      rw [word_eig hkFin hSat (fib φ gj τ) (sv Tw n τ.1) Tw.S (hsatF τ) (hnz τ) (l j) (hl j) y]
    unfold comp
    unfold Fix.WhittakerCoefficientAt
    simp only [hhw, Finset.sum_mul]
    have hI : ∀ j (τ : Mem Tw i), MeasureTheory.Integrable (fun u : AdelicUpperUnipotent k (2 * n + 1) =>
        ((l j).map fun p => sphericalHeckeEigenvalue₂ p.1 (sv Tw n τ.1 p.1) p.2).prod * (fib φ gj τ (u.1 * 1 * t) * ((g.Z _).χ u.1)⁻¹))
        (((g.Z _).μU).restrict (g.Z _).DU) := fun j τ => (hint τ).const_mul _
    have e : ∀ j, ∫ u in (g.Z _).DU, ∑ τ : Mem Tw i, ((l j).map fun p => sphericalHeckeEigenvalue₂ p.1 (sv Tw n τ.1 p.1) p.2).prod *
        fib φ gj τ (u.1 * 1 * t) * ((g.Z _).χ u.1)⁻¹ ∂(g.Z _).μU =
        ∑ τ : Mem Tw i, ((l j).map fun p => sphericalHeckeEigenvalue₂ p.1 (sv Tw n τ.1 p.1) p.2).prod *
        ∫ u in (g.Z _).DU, fib φ gj τ (u.1 * 1 * t) * ((g.Z _).χ u.1)⁻¹ ∂(g.Z _).μU := by
      intro j
      rw [MeasureTheory.integral_finsetSum _ (fun τ _ => by simpa only [mul_assoc] using hI j τ)]
      refine Finset.sum_congr rfl fun τ _ => ?_
      rw [← MeasureTheory.integral_const_mul]
      congr 1
      funext u
      ring
    simp only [e, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun τ _ => ?_
    have hMM := spM_shape hMS hIn hSubgroupTreeOfCharts hSat hFC k k' L K hS T gc hB g n O hn Tw hN i τ
    rw [show (∑ j, c j * (((l j).map fun p => sphericalHeckeEigenvalue₂ p.1 (sv Tw n τ.1 p.1) p.2).prod *
        ∫ u in (g.Z _).DU, fib φ gj τ (u.1 * 1 * t) * ((g.Z _).χ u.1)⁻¹ ∂(g.Z _).μU)) =
        (∫ u in (g.Z _).DU, fib φ gj τ (u.1 * 1 * t) * ((g.Z _).χ u.1)⁻¹ ∂(g.Z _).μU) *
          ∑ j, c j * ((l j).map fun p => sphericalHeckeEigenvalue₂ p.1 (sv Tw n τ.1 p.1) p.2).prod by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => by ring]
    congr 1
    rw [hid (sv Tw n τ.1) (hnz τ)]
    unfold mon mono
    exact Finsupp.prod_congr fun p hp => congrArg (· ^ μ p) (hMM.2 p (hμ p hp))
end ArtinGaloisProofs.HeckeSpectralProjection
