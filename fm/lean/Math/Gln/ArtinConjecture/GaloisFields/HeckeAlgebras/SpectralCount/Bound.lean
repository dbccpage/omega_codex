import Gln.ArtinConjecture.GaloisFields.HeckeAlgebras.SpectralCount.CongruenceWitness
import Gln.ArtinConjecture.GaloisFields.HeckeAlgebras.SpectralCount.EigenvalueProjection
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
open scoped Matrix Classical
open NumberField
open AdelicSymplecticBasics (Pl Fv)
open AutomorphicComparison (Rp GLv)
open UnitaryBaseChange
open DefiniteUnitaryGroup (FiniteAdelicUnitaryGroup₄ LocalUnitarySubgroup₂ prG Datum Frame Hyp Comp HasNonzeroFixedVector act IsUnramifiedTwist splitPlaceProjection)
open AutomorphicRepresentationsGL (Cusp)
open UnitaryTraceFormula (PrincipalCongruenceSubgroup₆)
open AutomorphyLiftingStatement (Ql conjPlace)
open LocalLiftingRing (Cf OE)
open ArtinGalois.UnitaryFormCount ArtinGalois.DC
noncomputable section
namespace ArtinGaloisProofs.B3spec

set_option maxHeartbeats 800000 in
theorem main (k : CharactersWithLocalConditions.Fld) [NumberField k] [IsCMField k] (B : Type) [DivisionRing B] [Algebra k B]
    [StarRing B] [StarModule k B] [FiniteDimensional k B] (N : ℕ) (C : AutomorphyLiftingStatement.AdConj k) (S : Finset (Pl k))
    (A : UnitaryTraceComparison.Arch N (E := k) B) (F : Frame N B C S) (l : HighestWeightDatum A) (p bb κ f : ℕ) [Fact p.Prime] (ι : Ql p ≃+* ℂ)
    (w₀ w₁ : Pl k) (π₀ : Submodule ℂ (FiniteAdelicUnitaryGroup₄ B C → l.κ → ℂ)) (σ₀ : ∀ w : Pl k, Rp (GLv (Fin N) w)) (d : ℕ)
    (Λ : FiniteAdelicUnitaryGroup₄ B C →* WeilDeligneTheory.Mat d ℂ) (hH : HeckeP) (hSp : TypedFormsSpannedByConstituents)
    (hC : Ctx k B N C S A F l p bb κ f ι w₀ w₁ π₀ σ₀ d Λ) (h₁ : w₁ ∉ S) (m m' : ℕ) (θ : GLv (Fin N) w₁ → ℂ)
    (hθ : ∀ g ∈ PrincipalCongruenceSubgroup₆ w₁ N m, ∀ h ∈ PrincipalCongruenceSubgroup₆ w₁ N m, θ (g * h) = θ g * θ h) (hθ' : ∀ g ∈ PrincipalCongruenceSubgroup₆ w₁ N m', θ g = 1)
    (hfd : FiniteDimensional ℂ (Submodule.span ℂ (LevelEquivariantHom F l Λ h₁ m θ (AlgebraicAutomorphicForms C l)))) :
    ∃ I : Finset (Pl k × ℕ), (∀ b ∈ I, IsAdmissibleHeckeIndex (N := N) (S := S) p w₀ w₁ b) ∧
    ∃ (r : ℕ) (π : Fin r → Submodule ℂ (FiniteAdelicUnitaryGroup₄ B C → l.κ → ℂ)) (σ : Fin r → ∀ w : Pl k, Rp (GLv (Fin N) w)),
      iSupIndep π ∧
      (∀ y, Cst F l (π y) (σ y) ∧ (∀ w ∈ S, IsUnramifiedTwist (σ y w) (σ₀ w)) ∧
        (∀ w ∉ S, conjPlace k w ≠ w → w ≠ w₁ → w ≠ conjPlace k w₁ → (σ y w).Sph ∧ ((p : RingOfIntegers k) ∉ w.asIdeal →
          ∀ i, ‖ι.symm ((AutomorphicTensorProduct.sat (σ y w)).esymm i - (AutomorphicTensorProduct.sat (σ₀ w)).esymm i)‖ < 1)) ∧
        ∀ i ≤ N, ‖(p : Ql p) ^ (f * (κ * i * (N - i) / 2)) *
          ι.symm (((AutomorphicTensorProduct.sat (σ y w₀)).map (·⁻¹)).esymm i - ((AutomorphicTensorProduct.sat (σ₀ w₀)).map (·⁻¹)).esymm i)‖ < 1) ∧
      Module.finrank ℂ (Submodule.span ℂ (Eig F l p κ f ι w₀ w₁ h₁ σ₀ Λ m θ I)) ≤
        ∑ y, Module.finrank ℂ (Submodule.span ℂ (LevelEquivariantHom F l Λ h₁ m θ (π y))) := by
  obtain ⟨hU, hOdd, h1N, hD, hHy, hNb, hκ, hla, hpS, hp0, hp02, hq, hp1, h01, h01c, htor, hCst, hsph0, hΛ, hop,
    hfin, hφ₀, hty⟩ := hC
  have hθ1 : θ 1 = 1 := hθ' 1 (one_mem _)
  have HH := hH k B N C S A F l hU hOdd h1N hD hHy
  have SS := hSp k B N C S A F l hU hOdd h1N hD hHy d Λ hop w₁ h₁ m θ hθ ⟨m', hθ'⟩
  have := hfd
  have hV1 : Submodule.span ℂ (LevelEquivariantHom F l Λ h₁ m θ (AlgebraicAutomorphicForms C l)) ≤
      ⨆ π ∈ {π | ConstA l π}, Submodule.span ℂ (LevelEquivariantHom F l Λ h₁ m θ π) := by
    rw [Submodule.span_le, ← Submodule.span_iUnion₂]
    exact SS
  obtain ⟨P, hPs, hPV⟩ := fin_sub _ (fun π => Submodule.span ℂ (LevelEquivariantHom F l Λ h₁ m θ π)) _ hV1
  let P' := P.filter (fun π => ∃ φ ∈ LevelEquivariantHom F l Λ h₁ m θ π, φ ≠ 0)
  have hP'V : Submodule.span ℂ (LevelEquivariantHom F l Λ h₁ m θ (AlgebraicAutomorphicForms C l)) ≤
      ⨆ π ∈ P', Submodule.span ℂ (LevelEquivariantHom F l Λ h₁ m θ π) := by
    refine hPV.trans (iSup₂_le fun π hπ => ?_)
    by_cases hne : ∃ φ ∈ LevelEquivariantHom F l Λ h₁ m θ π, φ ≠ 0
    · exact le_iSup₂_of_le (f := fun π (_ : π ∈ P') => Submodule.span ℂ (LevelEquivariantHom F l Λ h₁ m θ π)) π
        (Finset.mem_filter.2 ⟨hπ, hne⟩) le_rfl
    · have : Submodule.span ℂ (LevelEquivariantHom F l Λ h₁ m θ π) = ⊥ := Submodule.span_eq_bot.2 (fun x hx => by
        by_contra h0; exact hne ⟨x, hx, h0⟩)
      rw [this]; exact bot_le
  have hP'C : ∀ π ∈ P', ConstA l π ∧ ∃ φ ∈ LevelEquivariantHom F l Λ h₁ m θ π, φ ≠ 0 := fun π hπ =>
    ⟨hPs (Finset.mem_filter.1 hπ).1, (Finset.mem_filter.1 hπ).2⟩
  have hpσ : ∀ π ∈ P', ∀ w, Pσ F l σ₀ π w (σf F l σ₀ π w) := fun π hπ =>
    σf_spec F l σ₀ Λ h₁ m θ hθ1 π (hP'C π hπ).1 (hP'C π hπ).2 hty
      (fun w hw hsp => (HH π (hP'C π hπ).1 w hw hsp).1)
  let Bd := P'.filter (fun π => ¬ Good (N := N) S p ι κ f w₀ w₁ σ₀ (σf F l σ₀ π))
  let WP : Submodule ℂ (FiniteAdelicUnitaryGroup₄ B C → l.κ → ℂ) → Pl k × ℕ → Prop := fun π bo =>
    IsAdmissibleHeckeIndex (N := N) (S := S) p w₀ w₁ bo ∧
      ¬ ‖nv (N := N) p ι κ f w₀ bo (ev0 w₀ (σf F l σ₀ π) bo) - nv (N := N) p ι κ f w₀ bo (ev0 w₀ σ₀ bo)‖ < 1
  let wit : Submodule ℂ (FiniteAdelicUnitaryGroup₄ B C → l.κ → ℂ) → Pl k × ℕ := fun π =>
    if h : ∃ bo, WP π bo then h.choose else (w₀, 0)
  have hwit : ∀ π ∈ Bd, WP π (wit π) := by
    intro π hπ
    have hπ' := Finset.mem_filter.1 hπ
    have hE : ∃ bo, WP π bo := witness_of_not_good p ι κ f w₀ w₁ σ₀ (σf F l σ₀ π) hOdd hq hκ hp0 (hpS w₀ hp0).2
      (hpS w₀ hp0).1 h01 h01c
      (fun w hw hsp h1 h1c => (sph_card hH F l hU hOdd h1N hD hHy σ₀ Λ h₁ m θ hθ1 hΛ π (hP'C π hπ'.1).1
        (hP'C π hπ'.1).2 (hpσ π hπ'.1) w hw hsp h1 h1c).2)
      (fun w hw hsp => card_satake_eq_of_split hH F l hU hOdd h1N hD hHy π₀ σ₀ Λ hΛ hCst hφ₀ w hw hsp) hπ'.2
    have : wit π = hE.choose := dif_pos hE
    rw [this]; exact hE.choose_spec
  let I := Bd.image wit
  have hI : ∀ bo ∈ I, IsAdmissibleHeckeIndex (N := N) (S := S) p w₀ w₁ bo := by
    intro bo hbo
    obtain ⟨π, hπ, rfl⟩ := Finset.mem_image.1 hbo
    exact (hwit π hπ).1
  have hstep : Eig F l p κ f ι w₀ w₁ h₁ σ₀ Λ m θ I ⊆
      ↑(⨆ π ∈ P' \ Bd, Submodule.span ℂ (LevelEquivariantHom F l Λ h₁ m θ π)) := by
    intro φ hφ
    have hφV : φ ∈ ⨆ π ∈ P', Submodule.span ℂ (LevelEquivariantHom F l Λ h₁ m θ π) := hP'V (Submodule.subset_span hφ.1)
    let c : Submodule ℂ (FiniteAdelicUnitaryGroup₄ B C → l.κ → ℂ) → ℂ := fun j =>
      if h : j ∈ Bd then (hφ.2 (wit j) (Finset.mem_image_of_mem wit h)).choose else 0
    refine filt (fun bo => HeckeOperatorLinearMap F w₀ bo) CoeFunLinearMap EL_injective₂ (fun π => Submodule.span ℂ (LevelEquivariantHom F l Λ h₁ m θ π))
      (fun π => ev0 w₀ (σf F l σ₀ π)) P' Bd wit ?_ φ c ?_ hφV
    · intro i hi j hj x hx
      exact top_eig hH F l hU hOdd h1N hD hHy p w₀ σ₀ Λ h₁ m θ hθ1 hΛ i (hP'C i hi).1 (hP'C i hi).2
        (hpσ i hi) (wit j) (hwit j hj).1 x hx
    · intro j hj
      have hs := (hφ.2 (wit j) (Finset.mem_image_of_mem wit hj)).choose_spec
      have hcj : c j = (hφ.2 (wit j) (Finset.mem_image_of_mem wit hj)).choose := dif_pos hj
      refine ⟨?_, ?_⟩
      · rw [hcj]; exact hs.1
      · intro he
        apply (hwit j hj).2
        rw [← he, hcj]; exact hs.2
  let Pg := P' \ Bd
  have hPgC : ∀ π ∈ Pg, π ∈ P' ∧ Good (N := N) S p ι κ f w₀ w₁ σ₀ (σf F l σ₀ π) := by
    intro π hπ
    obtain ⟨h1, h2⟩ := Finset.mem_sdiff.1 hπ
    refine ⟨h1, ?_⟩
    by_contra hg
    exact h2 (Finset.mem_filter.2 ⟨h1, hg⟩)
  let ρ : FiniteAdelicUnitaryGroup₄ B C → ((FiniteAdelicUnitaryGroup₄ B C → l.κ → ℂ) →ₗ[ℂ] (FiniteAdelicUnitaryGroup₄ B C → l.κ → ℂ)) := fun g => act t1 g
  obtain ⟨t, htP, hti, htsup⟩ := greedy ρ Pg (fun π hπ =>
    ⟨(hP'C π (hPgC π hπ).1).1.2.2.1, (hP'C π (hPgC π hπ).1).1.2.2.2⟩)
  let πf : Fin t.card → Submodule ℂ (FiniteAdelicUnitaryGroup₄ B C → l.κ → ℂ) := fun y => (t.equivFin.symm y : Submodule ℂ _)
  have hπt : ∀ y, πf y ∈ Pg := fun y => htP (t.equivFin.symm y).2
  have hind : iSupIndep πf := by
    have h1 := hti.independent
    exact h1.comp t.equivFin.symm.injective
  have hle : ∀ π ∈ Pg, π ≤ ⨆ y, πf y := by
    intro π hπ
    refine (Finset.le_sup (f := id) hπ).trans ?_
    rw [← htsup]
    refine Finset.sup_le fun x hx => le_iSup_of_le (t.equivFin ⟨x, hx⟩) ?_
    simp [πf]
  refine ⟨I, hI, t.card, πf, fun y => σf F l σ₀ (πf y), hind, fun y => ?_, ?_⟩
  ·
    obtain ⟨hyP', hgood⟩ := hPgC (πf y) (hπt y)
    obtain ⟨hπ, hne⟩ := hP'C (πf y) hyP'
    have hps := hpσ (πf y) hyP'
    have hconjNeOnePlace : conjPlace k w₁ ≠ w₁ := (hpS w₁ hp1).1
    refine ⟨⟨hπ, fun w hw => ?_, fun w hw hsp => (hps w).2 hw hsp, fun w hw => ((hps w).1 hw).1⟩,
      fun w hw => ((hps w).1 hw).2, fun w hw hsp h1 h1c => ⟨?_, fun hp => hgood.1 w hw hsp h1 h1c hp⟩, hgood.2⟩
    · have hwS : w ∉ S := fun h => (hD.spl w h).1 hw
      have h1 : w₁ ≠ w := fun e => hconjNeOnePlace (by rw [e]; exact hw)
      have h2 : w₁ ≠ conjPlace k w := by rw [hw]; exact h1
      obtain ⟨F₀, hF₀, hF0, hfix⟩ := exists_ne_zero_fixed_vector F l Λ h₁ m θ hθ1 hΛ hD.spl (πf y) hne hwS h1 h2
      exact ⟨F₀, hF₀, hF0, fun u hu => hfix u hu⟩
    · exact (sph_card hH F l hU hOdd h1N hD hHy σ₀ Λ h₁ m θ hθ1 hΛ (πf y) hπ hne hps w hw hsp h1 h1c).1
  ·
    have hEig : Submodule.span ℂ (Eig F l p κ f ι w₀ w₁ h₁ σ₀ Λ m θ I) ≤
        ⨆ π ∈ Pg, Submodule.span ℂ (LevelEquivariantHom F l Λ h₁ m θ π) := Submodule.span_le.2 hstep
    have hPg : (⨆ π ∈ Pg, Submodule.span ℂ (LevelEquivariantHom F l Λ h₁ m θ π)) ≤
        ⨆ y, Submodule.span ℂ (LevelEquivariantHom F l Λ h₁ m θ (πf y)) := by
      refine iSup₂_le fun π hπ => Submodule.span_le.2 fun φ hφ => ?_
      obtain ⟨φs, hvals, hsum, hequi⟩ := proj ρ πf hind
        (fun y => (hP'C (πf y) (hPgC (πf y) (hπt y)).1).1.2.2.1) φ (fun v => hle π hπ (hφ.1 v))
      rw [hsum]
      refine Submodule.sum_mem _ fun y _ => ?_
      have hy : φs y ∈ LevelEquivariantHom F l Λ h₁ m θ (πf y) := ⟨hvals y, fun u hu hk v =>
        hequi u _ (Matrix.mulVecLin (Λ u)) (fun v' => hφ.2 u hu hk v') y v⟩
      exact (le_iSup (fun y => Submodule.span ℂ (LevelEquivariantHom F l Λ h₁ m θ (πf y))) y) (Submodule.subset_span hy)
    have hVle : (⨆ y, Submodule.span ℂ (LevelEquivariantHom F l Λ h₁ m θ (πf y))) ≤
        Submodule.span ℂ (LevelEquivariantHom F l Λ h₁ m θ (AlgebraicAutomorphicForms C l)) := by
      refine iSup_le fun y => Submodule.span_mono fun φ hφ => ⟨fun v => ?_, hφ.2⟩
      exact (hP'C (πf y) (hPgC (πf y) (hπt y)).1).1.1 (hφ.1 v)
    have hfd2 : FiniteDimensional ℂ (⨆ y, Submodule.span ℂ (LevelEquivariantHom F l Λ h₁ m θ (πf y)) :
        Submodule ℂ ((Fin d → ℂ) →ₗ[ℂ] (FiniteAdelicUnitaryGroup₄ B C → l.κ → ℂ))) := Submodule.finiteDimensional_of_le hVle
    have h1 := Submodule.finrank_mono (hEig.trans hPg)
    have h2 := finrank_biSup_le_sum _ (fun y => Submodule.span ℂ (LevelEquivariantHom F l Λ h₁ m θ (πf y)))
      (fun y => (le_iSup (fun y => Submodule.span ℂ (LevelEquivariantHom F l Λ h₁ m θ (πf y))) y).trans hVle) Finset.univ
    have e : (⨆ y ∈ (Finset.univ : Finset (Fin t.card)), Submodule.span ℂ (LevelEquivariantHom F l Λ h₁ m θ (πf y))) =
        ⨆ y, Submodule.span ℂ (LevelEquivariantHom F l Λ h₁ m θ (πf y)) := iSup_congr fun y => iSup_pos (Finset.mem_univ y)
    rw [e] at h2
    exact h1.trans h2

end ArtinGaloisProofs.B3spec
