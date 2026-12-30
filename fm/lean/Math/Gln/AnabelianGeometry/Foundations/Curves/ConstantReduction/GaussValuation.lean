import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.ConstantReduction.Statement02
import Gln.AnabelianGeometry.Foundations.Curves.ConstantReduction.ReductionMap02
import Gln.AnabelianGeometry.Foundations.Curves.ConstantReduction.ResidueField

noncomputable section

open Classical

namespace PadicSections.G.ThetaVarieties

theorem existsGaussReductionRing_holds : ExistsGaussReductionRing := by
  intro p K k Ω _ _ _ _ _ _ _ hp hU C hC s hs
  obtain ⟨-, -, -, hK0, htop0, hli0, -, -, -, -, -⟩ := hC
  have hsK : ∀ c : K, ∃ h : algebraMap K Ω c ∈ s.w, s.ρ ⟨_, h⟩ = algebraMap K Ω c :=
    fun c => hs _ (IntermediateField.algebraMap_mem (k0 K k Ω) c)
  have hliι : ∀ (ι : Type) (b : ι → C.F), (∀ i, b i ∈ C.F₀) → LinearIndependent K b →
      LinearIndependent Ω b := by
    intro ι b hb hbi
    rw [linearIndependent_iff_finset_linearIndependent]
    intro S
    let e := S.equivFin
    have h1 := hli0 S.card (fun j => b (e.symm j)) (fun j => hb _)
      (hbi.comp _ (Subtype.val_injective.comp e.symm.injective))
    have := h1.comp e e.injective
    simpa [Function.comp_def] using this
  have htop : ∀ x : C.F, x ∈ Subfield.closure ((C.F₀ : Set C.F) ∪ Set.range (algebraMap Ω C.F)) := by
    intro x
    have hx : x ∈ C.FunctionSubfieldOver ⊤ := by rw [htop0]; exact Subfield.mem_top x
    unfold Cv.FunctionSubfieldOver at hx
    simpa [Set.image_univ] using hx
  obtain ⟨M, red, hH⟩ := exists_gauss_reduction_sum_algebraMap_mul C.F₀ hK0 s hsK hliι
  have hH' : IsCoefficientwiseReduction C.F₀ s M red := hH
  letI : Algebra (IsLocalRing.ResidueField s.w) C.F :=
    ((algebraMap Ω C.F).comp (ResidueFieldEmbedding₂ s)).toAlgebra
  have hH1 : ∀ (a : Ω) (ha : a ∈ s.w) (f : C.F) (hf : f ∈ C.F₀),
      ∃ h : algebraMap Ω C.F a * f ∈ M, red ⟨_, h⟩ = algebraMap Ω C.F (s.ρ ⟨a, ha⟩) * f := by
    intro a ha f hf
    obtain ⟨h, e⟩ := hH 1 (fun _ => f) (fun _ => a) (fun _ => hf) (fun _ => ha)
    have hs1 : (∑ i : Fin 1, algebraMap Ω C.F ((fun _ => a) i) * (fun _ => f) i) =
        algebraMap Ω C.F a * f := by simp
    refine ⟨hs1 ▸ h, ?_⟩
    have : (⟨_, hs1 ▸ h⟩ : M) = ⟨_, h⟩ := Subtype.ext hs1.symm
    rw [this, e]; simp
  have hO : ConstantsReduceByResidue s.w M red := by
    intro o
    obtain ⟨h, e⟩ := hH1 o o.2 1 C.F₀.one_mem
    have hs1 : algebraMap Ω C.F (o : Ω) * 1 = algebraMap Ω C.F (o : Ω) := mul_one _
    refine ⟨hs1 ▸ h, ?_⟩
    have : (⟨_, hs1 ▸ h⟩ : M) = ⟨_, h⟩ := Subtype.ext hs1.symm
    rw [this, e, mul_one]
    change _ = algebraMap Ω C.F (ResidueFieldEmbedding₂ s (IsLocalRing.residue s.w o))
    rw [residueFieldEmbedding₂_res]
  have hP : IsConstantTimesUnitQuotient M red Ω := exists_mul_eq_algebraMap_mul_reduction_ne_zero hH' hK0 hli0 htop
  have hF0 : ∀ y ∈ C.F₀, ∃ h : y ∈ M, red ⟨y, h⟩ = y := by
    intro y hy
    obtain ⟨h, e⟩ := hH1 1 s.w.one_mem y hy
    have hs1 : algebraMap Ω C.F 1 * y = y := by simp
    refine ⟨hs1 ▸ h, ?_⟩
    have : (⟨_, hs1 ▸ h⟩ : M) = ⟨_, h⟩ := Subtype.ext hs1.symm
    rw [this, e]
    have h1 : (⟨1, s.w.one_mem⟩ : s.w) = 1 := rfl
    rw [h1, map_one, map_one, one_mul]
  set u := GaussValuationSubringOfReduction hO hP with hu_def
  set rd := GaussResidueHom hO hP with hrd_def
  have memM : ∀ x (hx : x ∈ M), x ∈ u := fun x hx => ⟨⟨x, hx⟩, 1, by simp, by simp⟩
  have rdM : ∀ x (hx : x ∈ M), rd ⟨x, memM x hx⟩ = red ⟨x, hx⟩ := by
    intro x hx
    rw [hrd_def, gaussResidueHom_eq hO hP _ (x := ⟨x, hx⟩) (n := 1) (by simp) (by simp)]
    simp
  refine ⟨u, rd, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · ext c
    rw [ValuationSubring.mem_comap]
    exact algebraMap_mem_gaussValuationSubring_iff hO hP c
  · exact ⟨fun f hf => (isUnit_iff_gaussResidueHom_ne_zero hO hP f).2 hf.ne_zero⟩
  · intro a h
    refine ⟨(algebraMap_mem_gaussValuationSubring_iff hO hP a).2 h, ?_⟩
    rw [hrd_def, gaussResidueHom_const hO hP ⟨a, h⟩]
    change algebraMap Ω C.F (ResidueFieldEmbedding₂ s _) = _
    rw [residueFieldEmbedding₂_res]
  · intro f hf
    have hf' : f ∈ Subfield.closure ((C.F₀ : Set C.F) ∪
        algebraMap Ω C.F '' ((k0 K k Ω : IntermediateField K Ω) : Set Ω)) := hf
    clear hf
    induction hf' using Subfield.closure_induction with
    | mem y hy =>
      rcases hy with hy | ⟨a, ha, rfl⟩
      · obtain ⟨h, e⟩ := hF0 y hy
        exact ⟨memM y h, by rw [rdM y h, e]⟩
      · obtain ⟨ha', e⟩ := hs a ha
        refine ⟨(algebraMap_mem_gaussValuationSubring_iff hO hP a).2 ha', ?_⟩
        rw [hrd_def, gaussResidueHom_const hO hP ⟨a, ha'⟩]
        change algebraMap Ω C.F (ResidueFieldEmbedding₂ s _) = _
        rw [residueFieldEmbedding₂_res, e]
    | one => exact ⟨u.one_mem, map_one rd⟩
    | add y z _ _ hy hz =>
      obtain ⟨hy, ey⟩ := hy
      obtain ⟨hz, ez⟩ := hz
      refine ⟨add_mem hy hz, ?_⟩
      rw [show (⟨y + z, add_mem hy hz⟩ : u) = ⟨y, hy⟩ + ⟨z, hz⟩ from rfl, map_add, ey, ez]
    | neg y _ hy =>
      obtain ⟨hy, ey⟩ := hy
      refine ⟨neg_mem hy, ?_⟩
      rw [show (⟨-y, neg_mem hy⟩ : u) = -⟨y, hy⟩ from rfl, map_neg, ey]
    | mul y z _ _ hy hz =>
      obtain ⟨hy, ey⟩ := hy
      obtain ⟨hz, ez⟩ := hz
      refine ⟨mul_mem hy hz, ?_⟩
      rw [show (⟨y * z, mul_mem hy hz⟩ : u) = ⟨y, hy⟩ * ⟨z, hz⟩ from rfl, map_mul, ey, ez]
    | inv y _ ih =>
      obtain ⟨hy, ey⟩ := ih
      by_cases h0 : y = 0
      · subst h0
        simp only [inv_zero]
        exact ⟨u.zero_mem, map_zero rd⟩
      · have hu : IsUnit (⟨y, hy⟩ : u) := (isUnit_iff_gaussResidueHom_ne_zero hO hP _).2 (by
          change rd _ ≠ 0; rw [ey]; exact h0)
        obtain ⟨v, hv⟩ := hu
        have h1 : ((v⁻¹ : uˣ) : u) * ⟨y, hy⟩ = 1 := by rw [← hv]; exact v.inv_mul
        have h2 : (((v⁻¹ : uˣ) : u) : C.F) = y⁻¹ := by
          have := congr_arg Subtype.val h1
          exact eq_inv_of_mul_eq_one_left this
        have h3 : rd ((v⁻¹ : uˣ) : u) = y⁻¹ := by
          have := congr_arg rd h1
          rw [map_mul, map_one, ey] at this
          exact eq_inv_of_mul_eq_one_left this
        have hmem : y⁻¹ ∈ u := by rw [← h2]; exact ((v⁻¹ : uˣ) : u).2
        refine ⟨hmem, ?_⟩
        have : (⟨y⁻¹, hmem⟩ : u) = ((v⁻¹ : uˣ) : u) := Subtype.ext h2.symm
        rw [this, h3]
  · exact exists_gauss_valuation_eq_algebraMap hO hP
  · intro n b c hb hbi
    refine ⟨⟨fun hmem => ?_, fun hc => ?_⟩, fun h hc => ?_⟩
    · by_cases hall : ∀ i, c i = 0
      · intro i; rw [hall i]; exact s.w.zero_mem
      push_neg at hall
      obtain ⟨a, m, hm, e, hd⟩ := exists_sum_eq_algebraMap_mul_integral_coeff hH' b c hb (hli0 n b hb hbi) hall
      have ha : a ∈ s.w := mem_of_algebraMap_mul_mem_gaussValuationSubring hO hP hm (by rw [← e]; exact hmem)
      intro i
      obtain ⟨d, hd', e'⟩ := hd i
      rw [e']; exact mul_mem ha hd'
    · obtain ⟨h, -⟩ := hH n b c hb hc; exact memM _ h
    · obtain ⟨hM, e⟩ := hH n b c hb hc
      rw [show (⟨_, h⟩ : u) = ⟨_, memM _ hM⟩ from rfl, rdM _ hM, e]

end PadicSections.G.ThetaVarieties
