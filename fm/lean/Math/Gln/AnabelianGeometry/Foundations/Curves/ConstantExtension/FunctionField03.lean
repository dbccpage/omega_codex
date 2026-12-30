import Mathlib
import Gln.AnabelianGeometry.Foundations.FinitenessOfRationalPoints.MainTheorem.FunctionFieldStatement
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.CurveStatements.PicardTorsion

namespace PadicSections.G.ConstantExtensionFunctionField₂

open PadicSections.B IntermediateField

variable {κ F K L : Type} [Field κ] [Field F] [Field K] [Field L] [Algebra κ F] [Algebra κ K]
  [Algebra K L] [Algebra F L]

theorem linearIndependent_constantFieldExtension (hE : PadicSections.V.IsConstantFieldExtension κ F K L) {ι : Type} [Fintype ι] (v : ι → F)
    (hv : LinearIndependent κ v) : LinearIndependent K (fun i => algebraMap F L (v i)) := by
  classical
  set s : Finset F := Finset.univ.image v
  have hm : ∀ y : s, ∃ i, v i = y := fun y => by
    obtain ⟨i, _, hi⟩ := Finset.mem_image.mp y.2
    exact ⟨i, hi⟩
  let g : s → ι := fun y => (hm y).choose
  have hg : ∀ y, v (g y) = y := fun y => (hm y).choose_spec
  have hgi : Function.Injective g := fun y z h => Subtype.ext (by rw [← hg y, ← hg z, h])
  have h1 : LinearIndependent κ (fun y : s => (y : F)) := by
    have h0 := hv.comp g hgi
    have : (v ∘ g) = fun y : s => (y : F) := funext hg
    rwa [this] at h0
  have h2 := hE.2 s h1
  let e : ι → s := fun i => ⟨v i, Finset.mem_image_of_mem _ (Finset.mem_univ i)⟩
  have he : Function.Injective e := fun i j h => hv.injective (congrArg Subtype.val h)
  exact h2.comp e he

theorem linearIndependent_pow_of_transcendental₁₄ (x : F) (hx : Transcendental κ x) (N : ℕ) :
    LinearIndependent κ (fun i : Fin N => x ^ (i : ℕ)) := by
  classical
  rw [Fintype.linearIndependent_iff]
  intro g hg i
  have hp : Polynomial.aeval x (∑ j : Fin N, Polynomial.C (g j) * Polynomial.X ^ (j : ℕ)) = 0 := by
    simpa [map_sum, Algebra.smul_def] using hg
  have h0 := (transcendental_iff.mp hx) _ hp
  have := congrArg (fun q => Polynomial.coeff q (i : ℕ)) h0
  simp only [Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow, Polynomial.coeff_zero] at this
  rw [Finset.sum_eq_single i] at this
  · simpa using this
  · intro j _ hj
    have : (i : ℕ) ≠ (j : ℕ) := fun h => hj (Fin.ext h).symm
    simp [this]
  · simp

theorem trans_map (hE : PadicSections.V.IsConstantFieldExtension κ F K L) (x : F) (hx : Transcendental κ x) :
    Transcendental K (algebraMap F L x) := by
  classical
  rw [transcendental_iff]
  intro p hp
  set N := p.natDegree + 1
  have hli := linearIndependent_constantFieldExtension hE _ (linearIndependent_pow_of_transcendental₁₄ x hx N)
  simp only [map_pow] at hli
  rw [Polynomial.aeval_eq_sum_range] at hp
  rw [Fintype.linearIndependent_iff] at hli
  have hz := hli (fun i => p.coeff i) (by
    rw [← hp, Finset.sum_range])
  ext n
  by_cases hn : n < N
  · simpa using hz ⟨n, hn⟩
  · simp only [Polynomial.coeff_zero]
    apply Polynomial.coeff_eq_zero_of_natDegree_lt
    omega

theorem const [IsAlgClosed K] (a : L) (ha : IsAlgebraic K a) : a ∈ Set.range (algebraMap K L) := by
  have hirr := minpoly.irreducible ha.isIntegral
  have hdeg := IsAlgClosed.degree_eq_one_of_irreducible K hirr
  exact minpoly.mem_range_of_degree_eq_one _ _ hdeg

theorem isFunField_of_ext [IsAlgClosed K] (hF : IsFunField κ F) (hE : PadicSections.V.IsConstantFieldExtension κ F K L)
    (hc : ∀ c, algebraMap F L (algebraMap κ F c) = algebraMap K L (algebraMap κ K c)) :
    IsFunField K L := by
  classical
  let _ : Algebra κ L := ((algebraMap K L).comp (algebraMap κ K)).toAlgebra
  have : IsScalarTower κ K L := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  have : IsScalarTower κ F L := IsScalarTower.of_algebraMap_eq (fun c => (hc c).symm)
  let φ : F →ₐ[κ] L := IsScalarTower.toAlgHom κ F L
  have hmap : ∀ (S : Set F) (f : F), f ∈ IntermediateField.adjoin κ S →
      algebraMap F L f ∈ IntermediateField.adjoin K (algebraMap F L '' S) := by
    intro S f hf
    let P : IntermediateField κ F :=
      ((IntermediateField.adjoin K (algebraMap F L '' S)).restrictScalars κ).comap φ
    have hP : IntermediateField.adjoin κ S ≤ P := by
      rw [adjoin_le_iff]
      intro y hy
      exact subset_adjoin _ _ ⟨y, hy, rfl⟩
    exact hP hf
  refine ⟨?_, ?_, fun a ha => const a ha⟩
  · obtain ⟨t, ht⟩ := hF.1
    refine ⟨t.image (algebraMap F L), ?_⟩
    rw [eq_top_iff, ← hE.1, adjoin_le_iff]
    rintro _ ⟨f, rfl⟩
    have := hmap (t : Set F) f (by rw [ht]; trivial)
    simpa [Finset.coe_image] using this
  · obtain ⟨x, hxt, hxa⟩ := hF.2.1
    refine ⟨algebraMap F L x, trans_map hE x hxt, ?_⟩
    set E' := IntermediateField.adjoin K {algebraMap F L x}
    have hsub : ∀ e : IntermediateField.adjoin κ {x}, algebraMap F L (e : F) ∈ E' := by
      intro e
      have := hmap {x} e e.2
      simpa [E'] using this
    let j : IntermediateField.adjoin κ {x} →+* E' :=
      ((algebraMap F L).comp (algebraMap (IntermediateField.adjoin κ {x}) F)).codRestrict E' hsub
    have hj : (algebraMap E' L).comp j = (algebraMap F L).comp (algebraMap (IntermediateField.adjoin κ {x}) F) := by
      ext e; rfl
    have hall : ∀ f : F, IsAlgebraic E' (algebraMap F L f) := by
      intro f
      obtain ⟨p, hp0, hpf⟩ := hxa.isAlgebraic f
      refine ⟨p.map j, (Polynomial.map_ne_zero_iff j.injective).mpr hp0, ?_⟩
      rw [Polynomial.aeval_def, Polynomial.eval₂_map, hj, ← Polynomial.hom_eval₂, ← Polynomial.aeval_def, hpf,
        map_zero]
    have htop : (algebraicClosure E' L).restrictScalars K = ⊤ := by
      rw [eq_top_iff, ← hE.1, adjoin_le_iff]
      rintro _ ⟨f, rfl⟩
      exact mem_algebraicClosure_iff.mpr (hall f)
    refine ⟨fun y => ?_⟩
    have : y ∈ (algebraicClosure E' L).restrictScalars K := by rw [htop]; trivial
    exact mem_algebraicClosure_iff.mp this

end PadicSections.G.ConstantExtensionFunctionField₂
