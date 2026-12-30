import Gln.Functoriality.Statements.AutomorphicForms.Parameters.Exponents
import Gln.Functoriality.Statements.ArchimedeanWeilGroups.Traces
import Gln.Functoriality.Statements.ArchimedeanWeilGroups.Structure
import Gln.Functoriality.Statements.ArchimedeanParameters.Statement

set_option autoImplicit false
open NumberField Matrix
open scoped Classical DirectSum

noncomputable section
namespace ArtinGaloisProofs.InducedSatakeParameters

def Has {F : Type} [Field F] {τ : F →+* ℂ} {V : Type} [AddCommGroup V] [Module ℂ V]
    (ρ : Representation ℂ (ArchimedeanLanglandsParameter.W τ) V) (P : Multiset (ℤ × ℂ)) : Prop :=
  ∃ (ι : Type) (_ : Fintype ι) (b : Module.Basis ι ℂ V) (l : ι → ℤ) (u : ι → ℂ),
    (∀ (x : ArchimedeanLanglandsParameter.W τ) (z : ℂ) a, x.1.val = z → ρ x (b a) = ArchimedeanLanglandsParameter.complexQuasiCharacter (l a) (u a) z • b a) ∧
    P = Finset.univ.val.map fun a => (l a, u a)

def archimedeanWeights (P : Multiset (ℤ × ℂ)) : Multiset ℂ := P.map fun p => p.2 + (p.1 : ℂ) / 2

def cjP (P : Multiset (ℤ × ℂ)) : Multiset (ℤ × ℂ) := P.map fun p => (-p.1, p.2)

theorem map_univ_sum {ι α : Type} [Fintype ι] (f : ι → α) :
    (Finset.univ.val.map f) = ∑ a, ({f a} : Multiset α) := by
  rw [Finset.sum_eq_multiset_sum, ← Multiset.sum_map_singleton (Finset.univ.val.map f), Multiset.map_map]
  rfl

theorem archimedeanWeights_add (P Q : Multiset (ℤ × ℂ)) : archimedeanWeights (P + Q) = archimedeanWeights P + archimedeanWeights Q := Multiset.map_add _ _ _

theorem archimedeanWeights_sum {ι : Type} (s : Finset ι) (P : ι → Multiset (ℤ × ℂ)) : archimedeanWeights (∑ i ∈ s, P i) = ∑ i ∈ s, archimedeanWeights (P i) :=
  map_sum (Multiset.mapAddMonoidHom _) _ _

variable {F : Type} [Field F] {τ : F →+* ℂ} {V : Type} [AddCommGroup V] [Module ℂ V]

theorem has_of_wt {n : ℕ} {ρ : Representation ℂ (ArchimedeanLanglandsParameter.W τ) (Fin n → ℂ)} {b l u} (h : ArchimedeanLanglandsParameter.IsOrderedWeightBasis (n := n) ρ b l u) :
    Has ρ (Finset.univ.val.map fun a => (l a, u a)) := ⟨Fin n, inferInstance, b, l, u, h.1, rfl⟩

theorem has_unique {ρ : Representation ℂ (ArchimedeanLanglandsParameter.W τ) V} {P P' : Multiset (ℤ × ℂ)} (h : Has ρ P) (h' : Has ρ P') :
    P = P' := by
  obtain ⟨ι, fι, b, l, u, hb, rfl⟩ := h
  obtain ⟨ι', fι', b', l', u', hb', rfl⟩ := h'
  refine ArchimedeanWeilGroup.ParameterTraces.eq_of_complexTrace_eq _ _ fun x hx => ?_
  obtain ⟨z, e1, e2⟩ := ArchimedeanWeilGroup.WeilGroupStructure.exists_eq_complexUnitToQuat_of_inC hx
  have hv : x.val = ((z : ℂ) : Quaternion ℝ) := by rw [e1]; rfl
  have m := ArchimedeanWeilGroup.WeilGroupStructure.mem_weilGroup_of_inC τ hx
  have t : ∀ (κ : Type) [Fintype κ] (c : Module.Basis κ ℂ V) (k : κ → ℤ) (s : κ → ℂ),
      (∀ (x : ArchimedeanLanglandsParameter.W τ) (z : ℂ) a, x.1.val = z → ρ x (c a) = ArchimedeanLanglandsParameter.complexQuasiCharacter (k a) (s a) z • c a) →
      ArchimedeanWeilGroup.trC (Finset.univ.val.map fun a => (k a, s a)) x = LinearMap.trace ℂ V (ρ ⟨x, m⟩) := by
    intro κ _ c k s hc
    rw [LinearMap.trace_eq_matrix_trace ℂ c, Matrix.trace]
    simp only [ArchimedeanWeilGroup.trC, Multiset.map_map, Function.comp_def, ← e2]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Matrix.diag_apply, LinearMap.toMatrix_apply, hc ⟨x, m⟩ z a hv]
    simp
  rw [t _ b l u hb, t _ b' l' u' hb']

theorem has_equiv {U : Type} [AddCommGroup U] [Module ℂ U] {ρ : Representation ℂ (ArchimedeanLanglandsParameter.W τ) V}
    {σ : Representation ℂ (ArchimedeanLanglandsParameter.W τ) U} (e : ρ.Equiv σ) {P : Multiset (ℤ × ℂ)} (h : Has ρ P) : Has σ P := by
  obtain ⟨ι, fι, b, l, u, hb, rfl⟩ := h
  refine ⟨ι, fι, b.map e.toLinearEquiv, l, u, fun x z a hx => ?_, rfl⟩
  have h1 := Representation.IntertwiningMap.isIntertwining ρ σ e.toIntertwiningMap x (b a)
  rw [hb x z a hx] at h1
  simp only [Module.Basis.map_apply, Representation.Equiv.toLinearEquiv_apply]
  rw [← h1]
  exact map_smul e.toIntertwiningMap.toLinearMap _ _

theorem has_directSum {κ : Type} [Fintype κ] {U : κ → Type} [∀ i, AddCommGroup (U i)] [∀ i, Module ℂ (U i)]
    {ρ : ∀ i, Representation ℂ (ArchimedeanLanglandsParameter.W τ) (U i)} {P : κ → Multiset (ℤ × ℂ)} (h : ∀ i, Has (ρ i) (P i)) :
    Has (Representation.directSum ρ) (∑ i, P i) := by
  choose ι fι b l u hb hP using h
  refine ⟨Σ i, ι i, inferInstance, DFinsupp.basis b, fun a => l a.1 a.2, fun a => u a.1 a.2, fun x z a hx => ?_, ?_⟩
  · obtain ⟨i, a⟩ := a
    have e : DFinsupp.basis b ⟨i, a⟩ = DirectSum.lof ℂ κ U i (b i a) := by
      simp [DFinsupp.basis, DirectSum.lof]
      rfl
    rw [e, Representation.directSum_apply, DirectSum.lmap_lof, hb i x z a hx, map_smul]
  · simp only [map_univ_sum, hP]
    exact (Fintype.sum_sigma (f := fun a : Σ i, ι i => ({(l a.1 a.2, u a.1 a.2)} : Multiset (ℤ × ℂ)))).symm

section coind
variable {K : Type} [Field K] {t : K →+* ℂ} {ρ : Representation ℂ (ArchimedeanLanglandsParameter.W t) V} {P : Multiset (ℤ × ℂ)}

theorem conj_mem (x : ℂˣ) : ArchimedeanWeilGroup.WeilGroupStructure.quatJUnit * ArchimedeanWeilGroup.WeilGroupStructure.complexUnitToQuat x = ArchimedeanWeilGroup.WeilGroupStructure.complexUnitToQuat (star x) * ArchimedeanWeilGroup.WeilGroupStructure.quatJUnit := ArchimedeanWeilGroup.WeilGroupStructure.j_mul x

theorem has_coind_eq (hle : ArchimedeanLanglandsParameter.W t ≤ ArchimedeanLanglandsParameter.W τ) (hge : ArchimedeanLanglandsParameter.W τ ≤ ArchimedeanLanglandsParameter.W t) (h : Has ρ P) :
    Has (Representation.coind (Subgroup.inclusion hle) ρ) P := by
  obtain ⟨ι, fι, b, l, u, hb, rfl⟩ := h
  let L : Representation.coindV (Subgroup.inclusion hle) ρ ≃ₗ[ℂ] V :=
    { toFun := fun f => f.1 1
      invFun := fun v => ⟨fun x => ρ ⟨x.1, hge x.2⟩ v, fun g x => by
        rw [← Module.End.mul_apply, ← map_mul]; rfl⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      left_inv := fun f => by
        apply Subtype.ext; funext x
        have := f.2 ⟨x.1, hge x.2⟩ 1
        rw [mul_one] at this
        exact this.symm
      right_inv := fun v => by
        show ρ 1 v = v
        rw [map_one]; rfl }
  refine ⟨ι, fι, b.map L.symm, l, u, fun x z a hx => L.injective ?_, rfl⟩
  rw [map_smul, Module.Basis.map_apply, LinearEquiv.apply_symm_apply]
  show ρ ⟨(1 * x : ArchimedeanLanglandsParameter.W τ).1, hge (1 * x : ArchimedeanLanglandsParameter.W τ).2⟩ (b a) = _
  exact hb _ z a (by simp [hx])

theorem has_coind_two (hτ : ArchimedeanWeilGroup.IsRealEmbedding τ) (ht : ¬ ArchimedeanWeilGroup.IsRealEmbedding t) (hle : ArchimedeanLanglandsParameter.W t ≤ ArchimedeanLanglandsParameter.W τ) (h : Has ρ P) :
    Has (Representation.coind (Subgroup.inclusion hle) ρ) (P + cjP P) := by
  obtain ⟨ι, fι, b, l, u, hb, rfl⟩ := h
  let J : ArchimedeanLanglandsParameter.W τ := ⟨ArchimedeanWeilGroup.WeilGroupStructure.quatJUnit, ArchimedeanWeilGroup.WeilGroupStructure.j_mem τ hτ⟩
  have inT : ∀ {x : ArchimedeanLanglandsParameter.W τ}, ArchimedeanWeilGroup.InC x.1 → x.1 ∈ ArchimedeanLanglandsParameter.W t := fun h => ArchimedeanWeilGroup.WeilGroupStructure.mem_weilGroup_of_inC t h
  have off : ∀ {x : ArchimedeanLanglandsParameter.W τ}, ¬ ArchimedeanWeilGroup.InC x.1 → (x * J⁻¹).1 ∈ ArchimedeanLanglandsParameter.W t := fun {x} h => by
    obtain ⟨z, e⟩ := ArchimedeanWeilGroup.WeilGroupStructure.exists_eq_mul_quatJUnit_of_inJ ((ArchimedeanWeilGroup.WeilGroupStructure.cases τ x).resolve_left h)
    refine ArchimedeanWeilGroup.WeilGroupStructure.mem_weilGroup_of_inC t ?_
    show ArchimedeanWeilGroup.InC (x.1 * ArchimedeanWeilGroup.WeilGroupStructure.quatJUnit⁻¹)
    rw [e, mul_inv_cancel_right]
    exact ArchimedeanWeilGroup.WeilGroupStructure.inC_complexUnitToQuat z
  have iC : ∀ g : ArchimedeanLanglandsParameter.W t, ArchimedeanWeilGroup.InC g.1 := ArchimedeanWeilGroup.WeilGroupStructure.inC_of_not_isRealEmbedding ht
  have mulC : ∀ (g : ArchimedeanLanglandsParameter.W t) (x : ArchimedeanLanglandsParameter.W τ), ArchimedeanWeilGroup.InC (Subgroup.inclusion hle g * x).1 ↔ ArchimedeanWeilGroup.InC x.1 := fun g x => by
    constructor <;> intro h'
    · have h2 := mul_mem (inv_mem g.2) (ArchimedeanWeilGroup.WeilGroupStructure.mem_weilGroup_of_inC t h')
      rw [show g.1⁻¹ * (Subgroup.inclusion hle g * x).1 = x.1 from inv_mul_cancel_left g.1 x.1] at h2
      exact iC ⟨_, h2⟩
    · exact iC ⟨_, mul_mem g.2 (ArchimedeanWeilGroup.WeilGroupStructure.mem_weilGroup_of_inC t h')⟩
  let L : Representation.coindV (Subgroup.inclusion hle) ρ ≃ₗ[ℂ] V × V :=
    { toFun := fun f => (f.1 1, f.1 J)
      invFun := fun p => ⟨fun x => if h : ArchimedeanWeilGroup.InC x.1 then ρ ⟨x.1, inT h⟩ p.1 else ρ ⟨(x * J⁻¹).1, off h⟩ p.2,
        fun g x => by
          dsimp only
          by_cases h : ArchimedeanWeilGroup.InC x.1
          · rw [dif_pos ((mulC g x).2 h), dif_pos h, ← Module.End.mul_apply, ← map_mul]; rfl
          · rw [dif_neg (fun h' => h ((mulC g x).1 h')), dif_neg h, ← Module.End.mul_apply, ← map_mul]
            congr 2
            exact Subtype.ext (mul_assoc _ _ _)⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      left_inv := fun f => by
        apply Subtype.ext; funext x
        show (if h : ArchimedeanWeilGroup.InC x.1 then ρ ⟨x.1, inT h⟩ (f.1 1) else ρ ⟨(x * J⁻¹).1, off h⟩ (f.1 J)) = f.1 x
        split_ifs with h
        · have := f.2 ⟨x.1, inT h⟩ 1
          rw [mul_one] at this
          exact this.symm
        · have := f.2 ⟨(x * J⁻¹).1, off h⟩ J
          rw [show Subgroup.inclusion hle ⟨(x * J⁻¹).1, off h⟩ = x * J⁻¹ from rfl, inv_mul_cancel_right] at this
          exact this.symm
      right_inv := fun p => by
        have h1 : ArchimedeanWeilGroup.InC ((1 : ArchimedeanLanglandsParameter.W τ).1) := iC 1
        have h2 : ¬ ArchimedeanWeilGroup.InC J.1 := fun h => ArchimedeanWeilGroup.WeilGroupStructure.not_both h (by simpa [J] using ArchimedeanWeilGroup.WeilGroupStructure.inJ_complexUnitToQuat_mul_quatJUnit 1)
        refine Prod.ext ?_ ?_
        · show (if h : ArchimedeanWeilGroup.InC (1 : ArchimedeanLanglandsParameter.W τ).1 then ρ ⟨_, inT h⟩ p.1 else _) = p.1
          rw [dif_pos h1]
          show ρ 1 p.1 = p.1
          rw [map_one]; rfl
        · show (if h : ArchimedeanWeilGroup.InC J.1 then _ else ρ ⟨(J * J⁻¹).1, off h⟩ p.2) = p.2
          rw [dif_neg h2]
          have : (⟨(J * J⁻¹).1, off h2⟩ : ArchimedeanLanglandsParameter.W t) = 1 := Subtype.ext (by simp)
          rw [this, map_one]; rfl }
  refine ⟨ι ⊕ ι, inferInstance, (b.prod b).map L.symm, Sum.elim l (fun a => -l a), Sum.elim u u,
    fun x z a hx => L.injective ?_, ?_⟩
  · rw [map_smul, Module.Basis.map_apply, LinearEquiv.apply_symm_apply]
    have hxC : ArchimedeanWeilGroup.InC x.1 := (ArchimedeanWeilGroup.WeilGroupStructure.inC_iff_exists_eq_coe _).2 ⟨z, hx⟩
    obtain ⟨w, hw, -⟩ := ArchimedeanWeilGroup.WeilGroupStructure.exists_eq_complexUnitToQuat_of_inC hxC
    have hwz : (w : ℂ) = z := by
      have := (congrArg (fun q : (Quaternion ℝ)ˣ => q.val) hw).symm.trans hx
      exact Complex.ext (congrArg QuaternionAlgebra.re this) (congrArg QuaternionAlgebra.imI this)
    have hw0 : (w : ℂ) ≠ 0 := w.ne_zero
    have key : ∀ f : Representation.coindV (Subgroup.inclusion hle) ρ,
        L (Representation.coind (Subgroup.inclusion hle) ρ x f)
          = (ρ ⟨x.1, inT hxC⟩ (L f).1, ρ ⟨ArchimedeanWeilGroup.WeilGroupStructure.complexUnitToQuat (star w), ArchimedeanWeilGroup.WeilGroupStructure.complexUnitToQuat_mem_weilGroup t _⟩ (L f).2) := fun f => by
      refine Prod.ext ?_ ?_
      · show f.1 (1 * x) = ρ _ (f.1 1)
        rw [← f.2 ⟨x.1, inT hxC⟩ 1, one_mul, mul_one]; rfl
      · show f.1 (J * x) = ρ _ (f.1 J)
        rw [← f.2 ⟨ArchimedeanWeilGroup.WeilGroupStructure.complexUnitToQuat (star w), ArchimedeanWeilGroup.WeilGroupStructure.complexUnitToQuat_mem_weilGroup t _⟩ J]
        exact congrArg f.1 (Subtype.ext (by show ArchimedeanWeilGroup.WeilGroupStructure.quatJUnit * x.1 = _; rw [hw, conj_mem]; rfl))
    rw [key, LinearEquiv.apply_symm_apply]
    rcases a with a | a
    · simp [hb ⟨x.1, inT hxC⟩ z a hx]
    · have := hb ⟨ArchimedeanWeilGroup.WeilGroupStructure.complexUnitToQuat (star w), ArchimedeanWeilGroup.WeilGroupStructure.complexUnitToQuat_mem_weilGroup t _⟩ (starRingEnd ℂ w) a rfl
      have c := AutomorphicRepresentationsGL.Loc.chC_conj (l a) (u a) hw0
      simp only [← hwz]
      simp [this]
      exact congrArg (· • b a) c
  · rw [cjP, Multiset.map_map, map_univ_sum, map_univ_sum, map_univ_sum, Fintype.sum_sum_type]
    rfl

end coind
end ArtinGaloisProofs.InducedSatakeParameters
