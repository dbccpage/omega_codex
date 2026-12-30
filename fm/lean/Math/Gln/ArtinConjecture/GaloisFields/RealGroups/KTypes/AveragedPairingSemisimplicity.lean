import Gln.ArtinConjecture.GaloisFields.Statements.KTypes.TorusCharacters
import Gln.Functoriality.SmallRank.AutomorphicForms.LocalComponents.AdelicTopology
set_option autoImplicit false
noncomputable section
set_option linter.style.haveILetI false
open MeasureTheory
open scoped ComplexConjugate
namespace ArtinGaloisProofs.InvariantComplement

open scoped Classical in
theorem pts {X : Type} (W : Submodule ℂ (X → ℂ)) [FiniteDimensional ℂ W] :
    ∃ s : Finset X, ∀ F ∈ W, (∀ g ∈ s, F g = 0) → F = 0 := by
  let U : Finset X → Submodule ℂ W := fun s =>
    ⨅ g ∈ s, LinearMap.ker ((LinearMap.proj g).comp W.subtype)
  have hU : ∀ (s : Finset X) (F : W), F ∈ U s ↔ ∀ g ∈ s, F.1 g = 0 := fun s F => by simp [U]
  obtain ⟨V, ⟨s, rfl⟩, m⟩ := (wellFounded_lt (α := Submodule ℂ W)).has_min (Set.range U) ⟨U ∅, ∅, rfl⟩
  refine ⟨s, fun F hF h => funext fun g => ?_⟩
  have hs : U (insert g s) ≤ U s := fun G hG =>
    (hU _ _).2 fun a ha => (hU _ _).1 hG a (Finset.mem_insert_of_mem ha)
  have he : U (insert g s) = U s := hs.lt_or_eq.resolve_left (m _ ⟨_, rfl⟩)
  have : (⟨F, hF⟩ : W) ∈ U (insert g s) := he ▸ (hU s ⟨F, hF⟩).2 h
  exact (hU _ _).1 this g (Finset.mem_insert_self g s)

section
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {H : Subgroup G} [CompactSpace H] [MeasurableSpace H] [BorelSpace H]

def ip (μ : Measure H) (s : Finset G) (A F : G → ℂ) : ℂ :=
  ∑ g ∈ s, ∫ t : H, conj (A (g * (t : G)⁻¹)) * F (g * (t : G)⁻¹) ∂μ

omit [CompactSpace H] [MeasurableSpace H] [BorelSpace H] in
theorem cont {F : G → ℂ} (hF : Continuous F) (g : G) : Continuous fun t : H => F (g * (t : G)⁻¹) :=
  hF.comp (continuous_const.mul continuous_subtype_val.inv)

theorem integ {μ : Measure H} [IsFiniteMeasureOnCompacts μ] {A F : G → ℂ} (hA : Continuous A) (hF : Continuous F)
    (g : G) : Integrable (fun t : H => conj (A (g * (t : G)⁻¹)) * F (g * (t : G)⁻¹)) μ :=
  ((Complex.continuous_conj.comp (cont hA g)).mul (cont hF g)).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

theorem averagedPairing_add_right {μ : Measure H} [IsFiniteMeasureOnCompacts μ] (s : Finset G) {A F F' : G → ℂ}
    (hA : Continuous A) (hF : Continuous F) (hF' : Continuous F') :
    ip μ s A (F + F') = ip μ s A F + ip μ s A F' := by
  unfold ip
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun g _ => ?_
  rw [← integral_add (integ hA hF g) (integ hA hF' g)]
  simp [mul_add]

omit [IsTopologicalGroup G] [CompactSpace H] [BorelSpace H] in
theorem averagedPairing_smul_right (μ : Measure H) (s : Finset G) (A F : G → ℂ) (c : ℂ) :
    ip μ s A (c • F) = c * ip μ s A F := by
  unfold ip
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun g _ => ?_
  rw [← integral_const_mul]
  simp [mul_left_comm]

omit [CompactSpace H] in
theorem averagedPairing_rightTranslate (μ : Measure H) [μ.IsMulLeftInvariant] (s : Finset G) (k : H) (A F : G → ℂ) :
    ip μ s (fun x => A (x * (k : G))) (fun x => F (x * (k : G))) = ip μ s A F := by
  unfold ip
  refine Finset.sum_congr rfl fun g _ => ?_
  rw [← integral_mul_left_eq_self (μ := μ) (fun t : H => conj (A (g * (t : G)⁻¹)) * F (g * (t : G)⁻¹)) k⁻¹]
  simp [mul_assoc]

theorem eq_zero_of_averagedPairing_self_eq_zero {μ : Measure H} [IsFiniteMeasureOnCompacts μ] [μ.IsOpenPosMeasure] {s : Finset G} {F : G → ℂ}
    (hF : Continuous F) (h : ip μ s F F = 0) : ∀ g ∈ s, F g = 0 := by
  intro g hg
  let f : G → H → ℝ := fun g t => ‖F (g * (t : G)⁻¹)‖ ^ 2
  have hc : ∀ g, Continuous (f g) := fun g => (cont hF g).norm.pow 2
  have e : ip μ s F F = ((∑ g ∈ s, ∫ t, f g t ∂μ : ℝ) : ℂ) := by
    rw [Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun g _ => ?_
    rw [← integral_complex_ofReal]
    simp only [f, Complex.conj_mul', Complex.ofReal_pow]
  rw [e, Complex.ofReal_eq_zero,
    Finset.sum_eq_zero_iff_of_nonneg fun g _ => integral_nonneg fun t => sq_nonneg _] at h
  have hi : Integrable (f g) μ :=
    (hc g).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have ha := (integral_eq_zero_iff_of_nonneg (fun t => sq_nonneg _) hi).1 (h g hg)
  have := congrFun (Continuous.ae_eq_iff_eq μ (hc g) continuous_const |>.1 ha) 1
  change ‖F (g * ((1 : H) : G)⁻¹)‖ ^ 2 = 0 at this
  simpa using this

theorem compl {W Z : Submodule ℂ (G → ℂ)} [FiniteDimensional ℂ W] (μ : Measure H) [μ.IsHaarMeasure]
    (hc : ∀ F ∈ W, Continuous F) (hW : ∀ t ∈ H, ∀ F ∈ W, (fun g => F (g * t)) ∈ W) (le : Z ≤ W)
    (hZ : ∀ t ∈ H, ∀ F ∈ Z, (fun g => F (g * t)) ∈ Z) :
    ∃ C ≤ W, (∀ t ∈ H, ∀ F ∈ C, (fun g => F (g * t)) ∈ C) ∧ Z ⊓ C = ⊥ ∧ Z ⊔ C = W := by
  obtain ⟨s, hs⟩ := pts W
  haveI : FiniteDimensional ℂ Z := Submodule.finiteDimensional_of_le le
  let C : Submodule ℂ (G → ℂ) :=
    { carrier := {F | F ∈ W ∧ ∀ A ∈ Z, ip μ s A F = 0}
      zero_mem' := ⟨W.zero_mem, fun A _ => by simp [ip]⟩
      add_mem' := fun {F F'} a b => ⟨W.add_mem a.1 b.1, fun A hA => by
        rw [averagedPairing_add_right s (hc A (le hA)) (hc F a.1) (hc F' b.1), a.2 A hA, b.2 A hA, add_zero]⟩
      smul_mem' := fun c F a => ⟨W.smul_mem c a.1, fun A hA => by rw [averagedPairing_smul_right, a.2 A hA, mul_zero]⟩ }
  have hCW : C ≤ W := fun F hF => hF.1
  haveI : FiniteDimensional ℂ C := Submodule.finiteDimensional_of_le hCW
  have hd : Z ⊓ C = ⊥ := by
    refine (Submodule.eq_bot_iff _).2 fun F hF => ?_
    exact hs F (le hF.1) (eq_zero_of_averagedPairing_self_eq_zero (hc F (le hF.1)) (hF.2.2 F hF.1))
  refine ⟨C, hCW, fun t ht F hF => ⟨hW t ht F hF.1, fun A hA => ?_⟩, hd, ?_⟩
  · have h1 := hF.2 _ (hZ t⁻¹ (inv_mem ht) A hA)
    rw [← averagedPairing_rightTranslate μ s ⟨t, ht⟩] at h1
    simpa [mul_assoc] using h1
  · let b := Module.finBasis ℂ Z
    let L : W →ₗ[ℂ] (Fin (Module.finrank ℂ Z) → ℂ) :=
      { toFun := fun F i => ip μ s (b i).1 F.1
        map_add' := fun F F' => funext fun i => averagedPairing_add_right s (hc _ (le (b i).2)) (hc _ F.2) (hc _ F'.2)
        map_smul' := fun c F => funext fun i => averagedPairing_smul_right μ s _ _ c }
    have hk : (LinearMap.ker L).map W.subtype ≤ C := by
      rintro _ ⟨F, hF, rfl⟩
      refine ⟨F.2, fun A hA => ?_⟩
      have hb : ∀ i, ip μ s (b i).1 F.1 = 0 := fun i => congrFun hF i
      have hcj : ∀ A ∈ Z, ip μ s A F.1 = conj (ip μ s F.1 A) := fun A _ => by
        simp only [ip, map_sum, ← integral_conj, map_mul, Complex.conj_conj, mul_comm]
      let M : Z →ₗ[ℂ] ℂ :=
        { toFun := fun A => ip μ s F.1 A.1
          map_add' := fun A A' => averagedPairing_add_right s (hc _ F.2) (hc _ (le A.2)) (hc _ (le A'.2))
          map_smul' := fun c A => averagedPairing_smul_right μ s _ _ c }
      have hM : M = 0 := b.ext fun i => by
        show ip μ s F.1 (b i).1 = 0
        simpa [hcj _ (b i).2] using hb i
      show ip μ s A F.1 = 0
      rw [hcj A hA, show ip μ s F.1 A = M ⟨A, hA⟩ from rfl, hM]
      simp
    have n1 := L.finrank_range_add_finrank_ker
    have n2 := Submodule.finrank_le (LinearMap.range L)
    have n3 := (Submodule.equivMapOfInjective W.subtype W.injective_subtype (LinearMap.ker L)).finrank_eq
    have n4 := Submodule.finrank_mono hk
    have n5 := Submodule.finrank_sup_add_finrank_inf_eq Z C
    rw [hd, finrank_bot] at n5
    simp only [Module.finrank_fin_fun] at n2
    exact Submodule.eq_of_le_of_finrank_le (sup_le le hCW) (by omega)

end

end ArtinGaloisProofs.InvariantComplement

theorem ArtinGalois.HarmonicFormComparison.kSemi_holds : ArtinGalois.HarmonicFormComparison.UnitaryGroupMaschke := by
  unfold ArtinGalois.HarmonicFormComparison.UnitaryGroupMaschke
  intro n W Z hfd hc hW le hZ
  haveI : CompactSpace (AutomorphicRepresentationsGL.UnitaryMaximalCompact ℂ (Fin n)) := isCompact_iff_compactSpace.1 AutomorphicRepresentationsGL.Loc.isCompact_unitaryMaximalCompact
  letI : MeasurableSpace (AutomorphicRepresentationsGL.UnitaryMaximalCompact ℂ (Fin n)) := borel _
  haveI : BorelSpace (AutomorphicRepresentationsGL.UnitaryMaximalCompact ℂ (Fin n)) := ⟨rfl⟩
  exact ArtinGaloisProofs.InvariantComplement.compl MeasureTheory.Measure.haar hc hW le hZ
