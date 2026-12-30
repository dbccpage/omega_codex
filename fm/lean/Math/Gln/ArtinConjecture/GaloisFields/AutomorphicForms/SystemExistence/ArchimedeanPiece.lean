import Gln.ArtinConjecture.GaloisFields.Statements.TestFunctions.LocalTestFunctions
import Gln.ArtinConjecture.GaloisFields.RealGroups.SymmetricSpaceMinors.DeterminantBound
set_option autoImplicit false
set_option linter.unusedVariables false
open NumberField Matrix MeasureTheory Topology
open scoped ComplexConjugate
noncomputable section
namespace ArtinGaloisProofs.TestSystemExistence
open DworkFamily.St ArtinGalois.FieldTowers ArtinGalois.EllipticWhittakerLocal ArtinGalois.SliceCentralCharacter ArtinGalois.AutomorphicHeckeAnalysis ArtinGalois.AutomorphicHeckeAnalysis.Sx

theorem orthogonalGroup_compactSpace (N : ℕ) : CompactSpace (Matrix.orthogonalGroup (Fin N) ℝ) := by
  refine (isCompact_iff_compactSpace (s := ((Matrix.orthogonalGroup (Fin N) ℝ : Submonoid _) : Set (Matrix (Fin N) (Fin N) ℝ)))).mp ?_
  have hK : IsCompact (Set.univ.pi fun _ : Fin N => Set.univ.pi fun _ : Fin N => Set.Icc (-1 : ℝ) 1 :
      Set (Matrix (Fin N) (Fin N) ℝ)) :=
    isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_Icc
  refine hK.of_isClosed_subset ?_ ?_
  · have : (Matrix.orthogonalGroup (Fin N) ℝ : Set (Matrix (Fin N) (Fin N) ℝ)) = {A | A * star A = 1} := by
      ext A; exact Matrix.mem_orthogonalGroup_iff (Fin N) ℝ
    rw [this]
    exact isClosed_eq (by fun_prop) continuous_const
  · intro A hA
    simp only [Set.mem_pi, Set.mem_univ, true_implies, Set.mem_Icc]
    intro i j
    have hu : A ∈ Matrix.unitaryGroup (Fin N) ℝ := hA
    have := ArtinGaloisProofs.ka3.entry_le_one A hu i j
    rw [Real.norm_eq_abs] at this
    exact abs_le.mp this

theorem haar_prob (N : ℕ) : ∃ μ : Measure (Matrix.orthogonalGroup (Fin N) ℝ), IsProbabilityMeasure μ ∧ μ.IsMulRightInvariant := by
  have := orthogonalGroup_compactSpace N
  let ν : Measure (Matrix.orthogonalGroup (Fin N) ℝ) := Measure.haarMeasure ⊤
  refine ⟨ν.inv, ⟨?_⟩, inferInstance⟩
  rw [Measure.inv_apply, Set.inv_univ]
  have := Measure.haarMeasure_self (G := Matrix.orthogonalGroup (Fin N) ℝ) (K₀ := ⊤)
  simpa using this

theorem gapGe_mono {k : Fld} [NumberField k] {l : (k →+* ℂ) → Multiset ℤ} {g g' : ℕ} (h : GapGe l g) (hg : g' ≤ g) :
    GapGe l g' := fun τ a ha b hb hab => le_trans (by exact_mod_cast hg) (h τ a ha b hb hab)

theorem gapGe_of_le {k : Fld} [NumberField k] [IsCMField k] (Tw : Tower2 k) {κ : ℕ} (h1 : 1 ≤ κ) (h : κ ≤ Tw.Gap) :
    GapGe Tw.l κ := by
  have hG : Tw.Gap = sSup {g : ℕ | GapGe Tw.l g} := rfl
  by_cases hb : BddAbove {g : ℕ | GapGe Tw.l g}
  · have hm : GapGe Tw.l (sSup {g : ℕ | GapGe Tw.l g}) :=
      Nat.sSup_mem ⟨0, fun τ a _ b _ _ => by simp⟩ hb
    exact gapGe_mono hm (hG ▸ h)
  · rw [hG, Nat.sSup_of_not_bddAbove hb] at h; omega

theorem weights {k : Fld} [NumberField k] [IsCMField k] (Tw : Tower2 k) {N κ : ℕ} (hN : Tw.N = N) (h1 : 1 ≤ κ)
    (h : κ ≤ Tw.Gap) (τ : k →+* ℂ) : ∃ m : Fin N → ℤ, StrictMono m ∧ Finset.univ.val.map m = Tw.l τ ∧
      ∀ i j : Fin N, i < j → (κ : ℤ) ≤ m j - m i := by
  have hc : (Tw.l τ).toFinset.card = N := by
    rw [Multiset.toFinset_card_of_nodup (Tw.nodup τ), Tw.card τ, hN]
  let e := (Tw.l τ).toFinset.orderEmbOfFin hc
  refine ⟨e, e.strictMono, ?_, ?_⟩
  · have h2 : Finset.univ.map e.toEmbedding = (Tw.l τ).toFinset := by
      rw [← Finset.image_orderEmbOfFin_univ (Tw.l τ).toFinset hc, Finset.map_eq_image]; rfl
    have h3 := congrArg Finset.val h2
    rw [Finset.map_val, Multiset.toFinset_val, Multiset.dedup_eq_self.mpr (Tw.nodup τ)] at h3
    exact h3
  · intro i j hij
    have hG := gapGe_of_le Tw h1 h
    have hi : e i ∈ Tw.l τ := Multiset.mem_toFinset.mp (Finset.orderEmbOfFin_mem _ hc i)
    have hj : e j ∈ Tw.l τ := Multiset.mem_toFinset.mp (Finset.orderEmbOfFin_mem _ hc j)
    have hlt : e i < e j := e.strictMono hij
    have := hG τ (e j) hj (e i) hi (ne_of_gt hlt)
    rwa [abs_of_pos (sub_pos.mpr hlt)] at this

attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace

theorem testSystem_archimedean_piece : ArchimedeanProductTestFunction := by
  intro hL k _ _ g n hψ hn
  obtain ⟨κ₁, hκ₁⟩ := hL (2 * n + 1) (by omega)
  refine ⟨max κ₁ 1, fun κ Tw hN h0 hg => ?_⟩
  obtain ⟨μ, hμ1, hμ2⟩ := haar_prob (2 * n + 1)
  have key : ∀ w : InfinitePlace k, ∃ Φ v : Matrix (Fin (2 * n + 1)) (Fin (2 * n + 1)) ℂ → ℂ,
      ((∃ m : Fin (2 * n + 1) → ℤ, StrictMono m ∧ Finset.univ.val.map m = Tw.l w.embedding ∧ IsInPrincipalSeries m v) ∧ IsUnitaryGroupFinite v ∧
      ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) v {a | IsUnit a.det} ∧
      (∀ a : Matrix (Fin (2 * n + 1)) (Fin (2 * n + 1)) ℂ, IsUnit a.det →
        Φ (a⁻¹ * a.map star) = ∫ o, v ((o : Matrix (Fin (2 * n + 1)) (Fin (2 * n + 1)) ℝ).map (algebraMap ℝ ℂ) * a) ∂μ) ∧
      ∀ j : ℕ, ∃ C : ℝ, ∀ s : Matrix (Fin (2 * n + 1)) (Fin (2 * n + 1)) ℂ, s * s.map star = 1 →
        ‖iteratedFDeriv ℝ j (fun Y : Matrix (Fin (2 * n + 1)) (Fin (2 * n + 1)) ℂ => Φ ((1 + Y)⁻¹ * s * (1 + Y).map star)) 0‖ ≤
          C * ArtinGalois.KA.entrywiseNorm s ^ (-(κ : ℝ))) ∧ WPhiInf (complexPlaceAddChar g w) Φ = 1 := by
    intro w
    obtain ⟨m, hm, hmap, hgap⟩ := weights Tw hN (le_trans (le_max_right _ _) h0) hg w.embedding
    obtain ⟨Φ, v, hP, hU, hC, hI, hW, hD⟩ := hκ₁ m κ (le_trans (le_max_left _ _) h0)
      (le_trans (le_max_right _ _) h0) hgap μ hμ1 hμ2 (complexPlaceAddChar g w) (hψ w).1 (hψ w).2.1 (hψ w).2.2
    exact ⟨Φ, v, ⟨⟨m, hm, hmap, hP⟩, hU, hC, hI, hD⟩, hW⟩
  choose Φ v hv using key
  refine ⟨fun s => ∏ w, Φ w (cI w s), ⟨1, Φ, v, fun s => by simp, fun w => ?_⟩,
    ⟨1, Φ, one_ne_zero, fun s => by simp, fun w => (hv w).2⟩⟩
  obtain ⟨⟨hP, hU, hC, hI, hD⟩, _⟩ := hv w
  exact ⟨hP, hU, hC, ⟨μ, hμ1, hμ2, hI⟩, hD⟩

end ArtinGaloisProofs.TestSystemExistence
