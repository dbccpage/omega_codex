import Gln.AutomorphicForms.GeneralLinear.ArchimedeanParameters.OpenCellSections
import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanParameters.LocalParameter.TwistInvariantFactor
import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanParameters.LocalParameter.TwistSmoothness
import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanParameters.LocalParameter.TwistCharacter
import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanModels.RealGroups.CapelliEigenvalues.PlaceEmbedding

open NumberField Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.DeterminantCharacterTwist
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanParameters

theorem det_cont {R : Type} [CommRing R] [TopologicalSpace R] [IsTopologicalRing R] {n : ℕ} :
    Continuous (GeneralLinearGroup.det : GL (Fin n) R → Rˣ) := by
  refine Units.continuous_iff.2 ⟨Units.continuous_val.matrix_det, ?_⟩
  have : (fun g : GL (Fin n) R => ((GeneralLinearGroup.det g)⁻¹ : Rˣ).val) = fun g => (g⁻¹).val.det := by
    funext g; rw [← map_inv]; rfl
  exact this ▸ (Units.continuous_val.comp continuous_inv).matrix_det

theorem rmap {𝕜 : Type} [RCLike 𝕜] (L : List CharacterEntry) (x : CharacterEntry) :
    ((L.map fun y => y + x : List CharacterEntry) : Multiset CharacterEntry).map (rA 𝕜) = ((L : Multiset CharacterEntry).map (rA 𝕜)).map (· + rA 𝕜 x) ∧
    ((L.map fun y => y + x : List CharacterEntry) : Multiset CharacterEntry).map (rB 𝕜) = ((L : Multiset CharacterEntry).map (rB 𝕜)).map (· + rB 𝕜 x) := by
  constructor
  · rw [← Multiset.map_coe, Multiset.map_map, Multiset.map_map]
    refine Multiset.map_congr rfl fun y _ => ?_
    simp only [Function.comp, rA, Prod.snd_add, Prod.fst_add]; push_cast; ring
  · rw [← Multiset.map_coe, Multiset.map_map, Multiset.map_map]
    refine Multiset.map_congr rfl fun y _ => ?_
    simp only [Function.comp, rB, Prod.snd_add, Prod.fst_add]; push_cast; ring

theorem main : ArchimedeanRankinSelberg.WeakEquationPermTranslateInvariance → AdelicAnalysis.St_char → AdelicAnalysis.CharacterWeakApproximation → SatakeUniqueness.SatakeParametersUnique₂ → NumberFieldPlaces.St_q1 → IwahoriForms.HeckeCharacterAlmostUnramified → IwahoriForms.TwistIsCuspForm → ArchimedeanModels.DetCharacterShiftsDiagonalOperators → ArchimedeanWhittakerIntegrals.ModulusCharacterKernelRules → RankOneListDeterminesCharacter → TwistShiftsInfinitesimalCharacter → ArchimedeanListsOfTwist := by
  intro hP hchar _ hsat hq hU htw hchd hch hil hcap k _ _ _ _ 𝕜 _ _ _ ι _ A μ f g χ L x hμ hf hχ hS
  by_cases hι : IsEmpty ι
  · exact ⟨fun i => (hι.false i).elim, fun v _ i => (hι.false i).elim⟩
  obtain ⟨i₀⟩ := not_isEmpty_iff.1 hι
  have hχn : χ.n = 1 := by simpa using (hχ.1 i₀).symm
  have := (hq k).2.1
  obtain ⟨u₀, a₀, e₀, s1, s2, s3⟩ := hS.exists
  have hn : g.n = f.n := by rw [← s3.1, Multiset.card_map, s1.1]
  obtain ⟨gn, gp, gφ, gh⟩ := g
  dsimp only at hn
  subst hn
  obtain ⟨η, hη, hηc, hηs⟩ := (hchar k).1 χ
  have hE : Eigen χ := hS.mono fun u ⟨a, e, _, h, _⟩ => ⟨_, h⟩
  have hrel := hil k 𝕜 ι A μ χ x hμ hχn hE hχ
  have hdet : ∀ i (y : GL (Fin f.n) 𝕜), η (GeneralLinearGroup.det (jA A i y : G k f.n)) = ch (x i) (dt y) :=
    fun i y => eta_rel A i χ.n hχn χ.φ χ.cusp.ne η hηc (x i) (hrel i) y
  have hη0 : ∀ z, η z ≠ 0 := fun z => norm_ne_zero_iff.1 (by rw [hη.abs]; exact one_ne_zero)
  let θ : (Ad k)ˣ →* ℂ := η.comp invMonoidHom
  have hθv : ∀ z, θ z = (η z)⁻¹ := fun z => eq_inv_of_mul_eq_one_left (by
    show η z⁻¹ * η z = 1
    rw [← map_mul, inv_mul_cancel, map_one])
  have hθ : IsChar θ := ⟨hη.cont.comp continuous_inv, fun z => by rw [hθv, norm_inv, hη.abs, inv_one],
    fun z => by rw [hθv, hη.triv, inv_one]⟩
  have hS' : ∀ᶠ u in cofinite, ∃ a e, Sat u f.φ a ∧ e ≠ 0 ∧ IsUnramifiedWithValueAt θ u e⁻¹ ∧ Sat u gφ (a.map (· * e)) := by
    refine hS.mono fun u ⟨a, e, h1, h2, h3⟩ => ⟨a, e, h1, ?_, ?_, h3⟩
    · have := (hηs u {e} h2).2
      rw [Multiset.prod_singleton] at this
      exact norm_ne_zero_iff.1 (by rw [this]; exact one_ne_zero)
    · have := (hηs u {e} h2).1
      rw [Multiset.prod_singleton] at this
      intro t j ht
      rw [hθv, this t j ht, _root_.inv_zpow]
  have chm : ∀ (z : CharacterEntry) (t u : 𝕜ˣ), ch z (t * u) = ch z t * ch z u := fun z t u => (((hch 𝕜).2.2.2.1 z).2.2 t u).1
  have chn : ∀ (z : CharacterEntry) (t : 𝕜ˣ), ch z t ≠ 0 := fun z t => (((hch 𝕜).2.2.2.1 z).2.2 t t).2.1
  have chi : ∀ (z : CharacterEntry) (t : 𝕜ˣ), ch (-z) t = (ch z t)⁻¹ := fun z t => (((hch 𝕜).2.2.2.1 z).2.2 t t).2.2.2.1
  refine ⟨fun i => by rw [List.length_map]; exact hf.1 i, fun v hv i => ?_⟩
  have hw := cls htw hU hsat f gφ gh θ hθ hS' v hv
  obtain ⟨hG, hI⟩ := hf.2 _ hw i
  let δ : G k f.n →* 𝕜ˣ := GeneralLinearGroup.det.comp (gA A i)
  have hδ : ∀ y, δ (jA A i y) = dt y := fun y => by
    show GeneralLinearGroup.det (gA A i (jA A i y)) = _
    rw [RealCapelliEigenvalues.archProjection_archEmbedding]; rfl
  let ρ : G k f.n → ℂ := fun g => η (GeneralLinearGroup.det g) * (ch (x i) (δ g))⁻¹
  have hρ : ∀ g y, ρ (g * jA A i y) = ρ g := fun g y => by
    show η (GeneralLinearGroup.det (g * jA A i y)) * (ch (x i) (δ (g * jA A i y)))⁻¹ = η (GeneralLinearGroup.det g) * (ch (x i) (δ g))⁻¹
    rw [map_mul, map_mul, map_mul, hdet, hδ, chm]
    have := chn (x i) (dt y)
    have := chn (x i) (δ g)
    field_simp
  have hve : (fun g => v g * θ (GeneralLinearGroup.det g) * ch (x i) (δ g) * ρ g) = v := by
    funext g
    show v g * θ (GeneralLinearGroup.det g) * ch (x i) (δ g) * (η (GeneralLinearGroup.det g) * (ch (x i) (δ g))⁻¹) = v g
    rw [hθv]
    have := chn (x i) (δ g)
    have := hη0 (GeneralLinearGroup.det g)
    field_simp
  refine ⟨?_, fun hsm => ?_⟩
  · have := GG_mul_of_invariant μ _ _ _ ρ hρ ((hP 𝕜 μ hμ _ _ (jA A i) (L i) _ hG).2.2.2 δ (x i) hδ)
    rwa [hve] at this
  · have hsw : IsSmoothAtInfinity₄ A fun g => v g * θ (GeneralLinearGroup.det g) :=
      smooth_mul_character A (c := fun g => θ (GeneralLinearGroup.det g)) (κ := fun p y => ch (-(x p)) (dt y)) (hθ.cont.comp det_cont) (fun g => (hθ.abs _).le) (fun p => (hchd 𝕜 f.n _).1)
        (fun p => by
          show ch (-(x p)) (dt (1 : GL (Fin f.n) 𝕜)) = 1
          have : dt (1 : GL (Fin f.n) 𝕜) = 1 := map_one GeneralLinearGroup.det
          rw [this]; exact ((hch 𝕜).2.2.2.1 _).2.1)
        (fun p g y => by
          show θ (GeneralLinearGroup.det (g * jA A p y)) = θ (GeneralLinearGroup.det g) * ch (-(x p)) (dt y)
          rw [map_mul, map_mul, hθv (GeneralLinearGroup.det (jA A p y : G k f.n)), hdet, chi]) hsm
    obtain ⟨hA, hB⟩ := hI hsw
    have c := hcap 𝕜 f.n _ (jA A i) δ (x i) (fun g => v g * θ (GeneralLinearGroup.det g))
    constructor
    · have := inf_rho (jA A i) hρ _ _ ((c _ hδ).1 hA)
      rw [hve] at this
      rwa [(rmap (L i) (x i)).1]
    · have h2 := (c _ hδ).2 hB
      unfold HasAntiholomorphicInfinitesimalCharacter at h2 ⊢
      have := inf_rho (jA A i) (ρ := fun g => conj (ρ g)) (fun g y => by rw [hρ]) _ _ h2
      have hve' : ∀ g, v g * θ (GeneralLinearGroup.det g) * ch (x i) (δ g) * ρ g = v g := fun g => congrFun hve g
      simp only [← map_mul, hve'] at this
      rwa [(rmap (L i) (x i)).2]

end GeneralLinearForms.Proofs₂.DeterminantCharacterTwist
