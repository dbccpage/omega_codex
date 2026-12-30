import Gln.ArtinConjecture.AllFieldsProofs.PatchedComplexes.ArithmeticHomologyFiniteness.Shapiro.CoefficientsToInduced
set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
noncomputable section
open scoped Classical
open CategoryTheory Limits Topology

namespace ArtinAllFieldsProofs.NeatLevelResolution.ParabolicShapiro
open ArtinAllFields.EF.Sh ArtinAllFields.Cx ArtinAllFields.Ch ArtinAllFields.Cx.Lc

section Hom
variable {R G : Type} [CommRing R] [Group G]

theorem groupHomology_map_add {A B : Rep.{0} R G} (φ ψ : A ⟶ B) (n : ℕ) :
    groupHomology.map (MonoidHom.id G) (φ + ψ) n =
      groupHomology.map (MonoidHom.id G) φ n + groupHomology.map (MonoidHom.id G) ψ n := by
  have ch : groupHomology.chainsMap (MonoidHom.id G) (φ + ψ) =
      groupHomology.chainsMap (MonoidHom.id G) φ + groupHomology.chainsMap (MonoidHom.id G) ψ := by
    ext i : 1
    rw [HomologicalComplex.add_f_apply]
    apply ModuleCat.hom_ext
    rw [ModuleCat.hom_add, groupHomology.chainsMap_id_f_hom_eq_mapRange, groupHomology.chainsMap_id_f_hom_eq_mapRange,
      groupHomology.chainsMap_id_f_hom_eq_mapRange]
    ext x v : 2
    simp [Rep.add_hom, Finsupp.single_add]
  exact (congrArg (fun c => HomologicalComplex.homologyMap c n) ch).trans (HomologicalComplex.homologyMap_add _ _ n)

theorem groupHomology_map_sum {A B : Rep.{0} R G} {ι : Type} (s : Finset ι) (φ : ι → (A ⟶ B)) (n : ℕ) :
    groupHomology.map (MonoidHom.id G) (∑ i ∈ s, φ i) n = ∑ i ∈ s, groupHomology.map (MonoidHom.id G) (φ i) n := by
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty, groupHomology.map, groupHomology.chainsMap_zero]
    exact HomologicalComplex.homologyMap_zero _ _ _
  | insert i s hi ih => rw [Finset.sum_insert hi, Finset.sum_insert hi, groupHomology_map_add, ih]

end Hom

variable {p N : ℕ} [Fact p.Prime] {K : Type} [Field K] [NumberField K] (X : Side p K)
  {R : Type} [CommRing R] {S : Set (Pl K)} {J : Subgroup (GA K N)} (W : Rep.{0} R J) (H : Subgroup (GeneralLinearOver K N))

theorem orbit_term_apply_eq_ite (g : GA K N) (f : coef S (cong p K N) (typedJ S J W)) (x : H) (a : GA K N) :
    fv p S J W g ((f : GA K N → W) ((X.emb (x : GeneralLinearOver K N))⁻¹ * g)) (X.emb (x : GeneralLinearOver K N) * a) =
      if g⁻¹ * (X.emb (x : GeneralLinearOver K N) * a) ∈ LevelMulCongruenceOff p S J then (f : GA K N → W) a else 0 := by
  by_cases hx : g⁻¹ * (X.emb (x : GeneralLinearOver K N) * a) ∈ LevelMulCongruenceOff p S J
  · simp only [fv, dif_pos hx, if_pos hx]
    rw [← equiv_mem f.2 ((X.emb (x : GeneralLinearOver K N))⁻¹ * g) _ hx]
    group
  · simp [fv, hx]

variable (h : IsCompactOpenSubgroupAt S J)

theorem comp_term (g : GA K N) (f : coef S (cong p K N) (typedJ S J W)) (q) (a : GA K N) :
    ((Ψg X W H h g).hom (cosetInducedTerm X W H g f q) : GA K N → W) a =
      Quotient.lift (fun x : H => if g⁻¹ * (X.emb (x : GeneralLinearOver K N) * a) ∈ LevelMulCongruenceOff p S J then (f : GA K N → W) a else 0)
        (fun x y hxy => by
          have hm : y * x⁻¹ ∈ lvl X S J H g := QuotientGroup.rightRel_apply.1 hxy
          have hl := (mem_lvl X).1 hm
          have e : g⁻¹ * (X.emb (y : GeneralLinearOver K N) * a) = (g⁻¹ * X.emb ((y * x⁻¹ : H) : GeneralLinearOver K N) * g) * (g⁻¹ * (X.emb (x : GeneralLinearOver K N) * a)) := by
            simp only [Subgroup.coe_mul, Subgroup.coe_inv, map_mul, map_inv]; group
          simp only [e, mul_mem_cancel_left hl]) q := by
  induction q using Quotient.inductionOn with | h x => ?_
  simp only [cosetInducedTerm, Quotient.lift_mk]
  unfold tf
  rw [Ψg_mk]
  show fv p S J W g ((coefAct X S (typedJ S J W) H x f : GA K N → W) g) ((X.emb ((x⁻¹ : H) : GeneralLinearOver K N))⁻¹ * a) = _
  rw [Subgroup.coe_inv, map_inv, inv_inv, coefAct_apply]
  exact orbit_term_apply_eq_ite X W H g f x a

theorem comp_eval (g : GA K N) (f : coef S (cong p K N) (typedJ S J W)) (a : GA K N) :
    (((Θg X W H g h ≫ Ψg X W H h g).hom f : coef S (cong p K N) (typedJ S J W)) : GA K N → W) a =
      if ∃ x : H, g⁻¹ * (X.emb (x : GeneralLinearOver K N) * a) ∈ LevelMulCongruenceOff p S J then (f : GA K N → W) a else 0 := by
  have hfin := hasFiniteSupport_cosetInducedTerm X W H g h f
  show ((Ψg X W H h g).hom.toLinearMap (∑ᶠ q, cosetInducedTerm X W H g f q) : GA K N → W) a = _
  rw [map_finsum (Ψg X W H h g).hom.toLinearMap hfin]
  let E : coef S (cong p K N) (typedJ S J W) →+ W :=
    { toFun := fun F => (F : GA K N → W) a, map_zero' := rfl, map_add' := fun _ _ => rfl }
  have hfin2 : Function.HasFiniteSupport fun q => (Ψg X W H h g).hom.toLinearMap (cosetInducedTerm X W H g f q) := by
    refine hfin.subset fun q hq k => hq ?_
    simp only [k, map_zero]
  change E (∑ᶠ q, (Ψg X W H h g).hom.toLinearMap (cosetInducedTerm X W H g f q)) = _
  rw [map_finsum E hfin2]
  have et : ∀ q, E ((Ψg X W H h g).hom.toLinearMap (cosetInducedTerm X W H g f q)) = _ := fun q => comp_term X W H h g f q a
  simp only [et]
  by_cases hex : ∃ x : H, g⁻¹ * (X.emb (x : GeneralLinearOver K N) * a) ∈ LevelMulCongruenceOff p S J
  · obtain ⟨x₀, hx₀⟩ := hex
    rw [if_pos ⟨x₀, hx₀⟩, finsum_eq_single _ (Quotient.mk _ x₀)]
    · simp only [Quotient.lift_mk, if_pos hx₀]
    · intro q hq
      induction q using Quotient.inductionOn with | h x => ?_
      simp only [Quotient.lift_mk]
      rw [if_neg]
      intro hx
      apply hq
      apply Quotient.sound
      show QuotientGroup.rightRel (lvl X S J H g) x x₀
      rw [QuotientGroup.rightRel_apply, mem_lvl X]
      have e : g⁻¹ * X.emb ((x₀ * x⁻¹ : H) : GeneralLinearOver K N) * g =
          (g⁻¹ * (X.emb (x₀ : GeneralLinearOver K N) * a)) * (g⁻¹ * (X.emb (x : GeneralLinearOver K N) * a))⁻¹ := by
        simp only [Subgroup.coe_mul, Subgroup.coe_inv, map_mul, map_inv]; group
      rw [e]
      exact mul_mem hx₀ (inv_mem hx)
  · rw [if_neg hex]
    apply finsum_eq_zero_of_forall_eq_zero
    intro q
    induction q using Quotient.inductionOn with | h x => ?_
    simp only [Quotient.lift_mk]
    rw [if_neg (fun hx => hex ⟨x, hx⟩)]

variable (p S J) in
def orb : Setoid (GA K N) where
  r b a := ∃ x : H, b⁻¹ * (X.emb (x : GeneralLinearOver K N) * a) ∈ LevelMulCongruenceOff p S J
  iseqv := by
    refine ⟨fun a => ⟨1, by simp [one_mem]⟩, fun {b a} ⟨x, hx⟩ => ⟨x⁻¹, ?_⟩, fun {b a c} ⟨x, hx⟩ ⟨y, hy⟩ => ⟨x * y, ?_⟩⟩
    · have e : a⁻¹ * (X.emb ((x⁻¹ : H) : GeneralLinearOver K N) * b) = (b⁻¹ * (X.emb (x : GeneralLinearOver K N) * a))⁻¹ := by
        simp only [Subgroup.coe_inv, map_inv]; group
      rw [e]; exact inv_mem hx
    · have e : b⁻¹ * (X.emb ((x * y : H) : GeneralLinearOver K N) * c) = (b⁻¹ * (X.emb (x : GeneralLinearOver K N) * a)) * (a⁻¹ * (X.emb (y : GeneralLinearOver K N) * c)) := by
        simp only [Subgroup.coe_mul, map_mul]; group
      rw [e]; exact mul_mem hx hy

include h in
theorem main [IsNoetherianRing R] [Module.Finite R W] (T : Finset (GA K N))
    (cov : ∀ a : GA K N, ∃ g ∈ T, ∃ γ ∈ H, ∃ j ∈ J, ∃ u ∈ cong p K N, a = X.emb γ * g * j * part Sᶜ u)
    (fin : ∀ g ∈ T, FinHom R (lvl X S J H g)) (n : ℕ) :
    Module.Finite R (groupHomology (coefRep X S (typedJ S J W) H) n) := by
  let O := Quotient (orb p X S J H)
  have covr : ∀ a, ∃ g ∈ T, (orb p X S J H) g a := by
    intro a
    obtain ⟨g, hg, γ, hγ, j, hj, u, hu, e⟩ := cov a
    refine ⟨g, hg, ⟨γ, hγ⟩⁻¹, ?_⟩
    have e' : g⁻¹ * (X.emb (((⟨γ, hγ⟩ : H)⁻¹ : H) : GeneralLinearOver K N) * a) = j * part Sᶜ u := by
      rw [e]; simp only [Subgroup.coe_inv, map_inv]; group
    rw [e']
    exact mul_mem (mem_levelGroup_of_mem h.at_ hj) (part_compl_mem_Lg_of_mem_cong hu)
  let 𝒪 : Finset O := T.image (Quotient.mk _)
  let rep : O → GA K N := fun o => if ho : ∃ g ∈ T, Quotient.mk (orb p X S J H) g = o then ho.choose else 1
  have rep_spec : ∀ o ∈ 𝒪, rep o ∈ T ∧ Quotient.mk (orb p X S J H) (rep o) = o := by
    intro o ho
    have ho' : ∃ g ∈ T, Quotient.mk (orb p X S J H) g = o := by simpa [𝒪] using ho
    simp only [rep, dif_pos ho']
    exact ho'.choose_spec
  have key : 𝟙 (coefRep X S (typedJ S J W) H) = ∑ o ∈ 𝒪, Θg X W H (rep o) h ≫ Ψg X W H h (rep o) := by
    apply Rep.hom_ext
    rw [Rep.sum_hom]
    apply Representation.IntertwiningMap.ext
    ext f : 1
    apply Subtype.ext
    funext a
    rw [Representation.IntertwiningMap.toLinearMap_sum, LinearMap.sum_apply, Submodule.coe_sum, Finset.sum_apply]
    have ev : ∀ o ∈ 𝒪, (((Θg X W H (rep o) h ≫ Ψg X W H h (rep o)).hom.toLinearMap f : coef S (cong p K N) (typedJ S J W)) : GA K N → W) a =
        if ∃ x : H, (rep o)⁻¹ * (X.emb (x : GeneralLinearOver K N) * a) ∈ LevelMulCongruenceOff p S J then (f : GA K N → W) a else 0 :=
      fun o _ => comp_eval X W H h (rep o) f a
    rw [Finset.sum_congr rfl ev, Finset.sum_eq_single (Quotient.mk _ a)]
    · have ha : Quotient.mk (orb p X S J H) a ∈ 𝒪 := by
        obtain ⟨g, hg, hga⟩ := covr a
        exact Finset.mem_image.2 ⟨g, hg, Quotient.sound hga⟩
      have hx : ∃ x : H, (rep (Quotient.mk _ a))⁻¹ * (X.emb (x : GeneralLinearOver K N) * a) ∈ LevelMulCongruenceOff p S J := Quotient.exact (rep_spec _ ha).2
      rw [if_pos hx]
      rfl
    · intro o ho hne
      rw [if_neg]
      intro hx
      apply hne
      rw [← (rep_spec o ho).2]
      exact Quotient.sound hx
    · intro ha
      obtain ⟨g, hg, hga⟩ := covr a
      exact absurd (Finset.mem_image.2 ⟨g, hg, Quotient.sound hga⟩) ha
  have inst : ∀ o : 𝒪, Module.Finite R (groupHomology (Rep.ind (lvl X S J H (rep o)).subtype (LevelCoefficientRep₂ X W H (rep o))) n) := by
    intro o
    have hT := (rep_spec o.1 o.2).1
    have : Module.Finite R (groupHomology (LevelCoefficientRep₂ X W H (rep o)) n) := fin _ hT (LevelCoefficientRep₂ X W H (rep o)) inferInstance n
    exact Module.Finite.equiv (groupHomology.indIso (lvl X S J H (rep o)) (LevelCoefficientRep₂ X W H (rep o)) n).symm.toLinearEquiv
  let Φ : (∀ o : 𝒪, groupHomology (Rep.ind (lvl X S J H (rep o)).subtype (LevelCoefficientRep₂ X W H (rep o))) n) →ₗ[R]
      groupHomology (coefRep X S (typedJ S J W) H) n :=
    ∑ o : 𝒪, (groupHomology.map (MonoidHom.id H) (Ψg X W H h (rep o)) n).hom ∘ₗ LinearMap.proj o
  refine Module.Finite.of_surjective Φ fun z => ⟨fun o => (groupHomology.map (MonoidHom.id H) (Θg X W H (rep o) h) n).hom z, ?_⟩
  have hz : z = (groupHomology.map (MonoidHom.id H) (𝟙 (coefRep X S (typedJ S J W) H)) n).hom z := by
    rw [groupHomology.map_id]; rfl
  conv_rhs => rw [hz, key, groupHomology_map_sum]
  rw [ModuleCat.hom_sum, LinearMap.sum_apply, ← Finset.sum_coe_sort 𝒪]
  simp only [LinearMap.sum_apply, LinearMap.comp_apply, LinearMap.proj_apply, groupHomology.map_id_comp, ModuleCat.hom_comp,
    LinearMap.comp_apply]

end ArtinAllFieldsProofs.NeatLevelResolution.ParabolicShapiro
