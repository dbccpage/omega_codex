import Gln.AnabelianGeometry.ReciprocityLaw.LObject.ArtinComparison
import Gln.AnabelianGeometry.ReciprocityLaw.LObject.Determinant

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.LObject.Artin
open Matrix Function Polynomial
open scoped RightActions PowerSeries

variable {K k : Type} [Field K] {X : Extension K} [NormedField k] {d : ℕ}
  {η : X.E →* Matrix (Fin d) (Fin d) k} {e : X.E} {P R : k[X]}

theorem sub_mem_coboundaries : ∀ {i f g}, f ∈ X.coboundaries η i → g ∈ X.coboundaries η i →
    f - g ∈ X.coboundaries η i
  | 0, _, _, rfl, rfl => sub_self _
  | _ + 1, _, _, ⟨f, hf, rfl⟩, ⟨g, hg, rfl⟩ =>
    ⟨f - g, ⟨hf.1.sub hg.1, fun z y => by simp only [Pi.sub_apply, hf.2, hg.2, sub_vecMul]⟩,
      funext (differential_sub f g)⟩

theorem exists_cohomologyPolynomial {V : Type} [AddCommGroup V] [Module k V] {U W : Submodule k V}
    {F : V →ₗ[k] V} {i : ℕ} (Φ : V →ₗ[k] (Fin (i + 1) → X.Δ) → Fin d → k)
    (hU : HasDeterminant (U : Set V) F P) (hW : HasDeterminant (W : Set V) F R) (le : W ≤ U)
    (cocycle : ∀ u ∈ U, Φ u ∈ X.cocycles η i)
    (surjective : ∀ f ∈ X.cocycles η i, ∃ u ∈ U, f - Φ u ∈ X.coboundaries η i)
    (injective : ∀ u ∈ U, Φ u ∈ X.coboundaries η i ↔ u ∈ W)
    (action : ∀ u ∈ U, (fun z => Φ u (MulAut.conjNormal e ∘ z) ᵥ* η e) - Φ (F u) ∈ X.coboundaries η i) :
    ∃ Q, X.HasCohomologyPolynomial η i e Q ∧ P = R * Q := by
  obtain ⟨R', Q, hR, ⟨n, b, M, independent, span, hM, hQ⟩, rfl⟩ := hU.exists_ker_image F.isLinear
    (W.mapQ W F (hW.mapsTo F.isLinear)).isLinear W.mkQ.isLinear fun _ _ => rfl
  have ker : {u | u ∈ (U : Set V) ∧ W.mkQ u = 0} = W := by ext u; simpa using @le u
  obtain rfl := hW.unique (ker ▸ hR) F.isLinear
  choose w hw hb using fun j => span.ge (Submodule.subset_span (Set.mem_range_self j))
  have key {f u} (hu : u ∈ U) (h : f - Φ u ∈ X.coboundaries η i) (c : Fin n → k) :
      f - ∑ j, c j • Φ (w j) ∈ X.coboundaries η i ↔ ∑ j, c j • b j = W.mkQ u := by
    simp only [← hb, ← map_smul, ← map_sum]
    rw [W.mkQ_apply, W.mkQ_apply, Submodule.Quotient.eq,
      ← injective _ (U.sub_mem (U.sum_mem fun j _ => U.smul_mem _ (hw j)) hu)]
    constructor <;> exact fun h' => by simpa using sub_mem_coboundaries h h'
  refine ⟨Q, ⟨n, fun j => Φ (w j), M, fun j => cocycle _ (hw j), fun f hf => ?_, fun j => ?_, hQ⟩, rfl⟩
  · obtain ⟨u, hu, h⟩ := surjective f hf
    obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun k).1 (span.le ⟨u, hu, rfl⟩)
    simp only [key hu h]
    exact ⟨c, hc, fun c' hc' => independent.fintypeLinearCombination_injective (hc'.trans hc.symm)⟩
  · rw [key (hU.mapsTo F.isLinear (hw j)) (action _ (hw j)), ← hM, ← hb]
    rfl

theorem exists_ker_range {V V' : Type} [AddCommGroup V] [Module k V] [AddCommGroup V'] [Module k V']
    {F : V →ₗ[k] V} (h : HasDeterminant Set.univ F P) (φ : V →ₗ[k] V') (F' : V' →ₗ[k] V')
    (hc : ∀ v, φ (F v) = F' (φ v)) : ∃ Q Q' : k[X], HasDeterminant (φ.ker : Set V) F Q ∧
      HasDeterminant (φ.range : Set V') F' Q' ∧ P = Q * Q' := by
  have := h.exists_ker_image F.isLinear F'.isLinear φ.isLinear fun v _ => hc v
  simp only [Set.mem_univ, true_and, Set.image_univ] at this
  exact this

variable {A B ι Z : Type} [Ring A] [Ring B] [Fintype ι] (r : A →+* Matrix (Fin d) (Fin d) k)

def evaluate (φ : Z → A) : (Fin d → k) →ₗ[k] Z → Fin d → k :=
  LinearMap.pi fun z => (r (φ z)).vecMulLinear

@[simp] theorem evaluate_apply (φ : Z → A) (v z) : evaluate r φ v z = v ᵥ* r (φ z) := rfl

def evaluatePi (φ : Z → ι → A) : (ι → Fin d → k) →ₗ[k] Z → Fin d → k :=
  LinearMap.pi fun z => pairingLinear r (φ z)

@[simp] theorem evaluatePi_apply (φ : Z → ι → A) (m z) : evaluatePi r φ m z = pairing r m (φ z) := rfl

@[simp] theorem pairing_evaluate (x u : ι → A) (v) : pairing r (evaluate r x v) u = v ᵥ* r (x ⬝ᵥ u) :=
  pairing_row ..

@[simp] theorem pairing_evaluatePi (F : Matrix ι ι A) (m u) :
    pairing r (evaluatePi r F.col m) u = pairing r m (F *ᵥ u) := (pairing_mulVec ..).symm

theorem hasDeterminant_evaluatePi [DecidableEq ι] (F : Matrix ι ι A) :
    HasDeterminant Set.univ (evaluatePi r F.col) (Matrix.comp ι ι _ _ k (F.map r)).charpolyRev :=
  (HasDeterminant.vecMul _).map (φ := curry) ⟨fun _ _ => rfl, fun _ _ => rfl⟩
    (Equiv.curry ..).bijective.bijOn_univ fun m _ => by
      ext; simp [pairing, vecMul, dotProduct, Fintype.sum_prod_type]

theorem differential_evaluate {n : ℕ} (φ : (Fin n → Z) → A) (v z) :
    cochainDifferential (evaluate r φ v) z = v ᵥ* r (cochainDifferential φ z) :=
  differential_map (v ᵥ* r ·) (by simp [vecMul_add]) ..

variable {r} {γ : X.E →* A}

theorem mem_cochains {i f} :
    f ∈ X.cochains (r.toMonoidHom.comp γ) i ↔ IsCochain (r ∘ fun g : X.Δ => γ g) f :=
  ⟨fun h => ⟨h.1, h.2⟩, fun h => ⟨h.1, h.2⟩⟩

theorem exists_evaluate_eq {f} (hf : f ∈ X.cochains (r.toMonoidHom.comp γ) 0) :
    ∃ v, evaluate r (fun z : Fin 1 → X.Δ => γ (z 0)) v = f :=
  ⟨f 1, funext fun z => (hf.2 1 (z 0)).symm.trans (congrArg f (funext fun j => by
    simp [Fin.fin_one_eq_zero j]))⟩

variable [TopologicalSpace A] {π : A →+* B} {x D : ι → A} {C : Comparison (fun g : X.Δ => γ g) x D}

theorem IsCochain.evaluate_mem {i : ℕ} {φ : (Fin (i + 1) → X.Δ) → A}
    (h : IsCochain (fun g : X.Δ => γ g) φ) (hr : Continuous r) (v) :
    evaluate r φ v ∈ X.cochains (r.toMonoidHom.comp γ) i :=
  ⟨continuous_const.matrix_vecMul (hr.comp h.continuous), fun z g => by simp [h.equivariant]⟩

theorem isCochain_zero (hγ : Continuous γ) :
    IsCochain (fun g : X.Δ => γ g) fun z : Fin 1 → X.Δ => γ (z 0) := ⟨by fun_prop, by simp⟩

namespace Comparison

variable (C) in
theorem evaluatePi_mem (hr : Continuous r) (m) :
    evaluatePi r C.φ₁ m ∈ X.cochains (r.toMonoidHom.comp γ) 1 :=
  ⟨(continuous_pairing m hr).comp C.cochain₁.continuous, fun z g => by simp [C.cochain₁.equivariant]⟩

variable (C) in
theorem differential_zero (v) : cochainDifferential (evaluate r (fun z : Fin 1 → X.Δ => γ (z 0)) v) =
    evaluatePi r C.φ₁ (evaluate r x v) := funext fun z => by
  simp [differential_evaluate, differential_apply_zero fun g : X.Δ => γ g, C.comm₁]

variable (C) in
theorem differential_one (m) :
    cochainDifferential (evaluatePi r C.φ₁ m) = evaluate r C.φ₂ (pairingLinear r D m) :=
  funext fun z => (differential_map _ (pairing_add r m) ..).trans (by simp [C.comm₂])

namespace Computes
variable (hC : C.Computes r) (h : IsExact π x D) (hr : Continuous r)
include hC h hr

theorem degree_zero (hγ : Continuous γ)
    (hP : HasDeterminant ((evaluate r x).ker : Set _) (r (γ e)).vecMulLinear P) :
    X.HasCohomologyPolynomial (r.toMonoidHom.comp γ) 0 e P := by
  suffices ∃ Q, X.HasCohomologyPolynomial (r.toMonoidHom.comp γ) 0 e Q ∧ P = 1 * Q by simpa
  refine exists_cohomologyPolynomial (W := ⊥) (evaluate r fun z => γ (z 0)) hP (.zero _) bot_le
    (fun v hv => ⟨(isCochain_zero hγ).evaluate_mem hr v, ?_⟩) (fun f hf => ?_)
    (fun v _ => ⟨fun hv => by simpa using congrFun hv 1, fun hv => ?_⟩) fun v _ => funext fun z => ?_
  · rw [C.differential_zero, hv, map_zero]
  · obtain ⟨v, rfl⟩ := exists_evaluate_eq hf.1
    refine ⟨v, hC.injective _ 0 ?_ (congrFun (?_ : evaluatePi r C.φ₁ _ = evaluatePi r C.φ₁ _)), sub_self _⟩
    · rw [pairing_evaluate]
      simp [row_column h, pairing]
    · rw [← C.differential_zero, hf.2, map_zero]
  · obtain rfl : v = 0 := hv
    exact map_zero _
  · simp [-map_mul, ← map_mul]

variable [IsTopologicalRing A] [CompactSpace A] [T2Space A] (F : Lift x D (γ e))

omit hC hr in
variable (C) in
theorem exists_homotopy : ∃ t : (Fin 2 → X.Δ) → A, IsCochain (fun g : X.Δ => γ g) t ∧
    (∀ z, D <• t z = C.φ₁ (MulAut.conjNormal e ∘ z) <• γ e - F.F₁ *ᵥ C.φ₁ z) ∧
    ∀ z, cochainDifferential t z = C.φ₂ (MulAut.conjNormal e ∘ z) * γ e - F.F₂ * C.φ₂ z :=
  C.exists_homotopy h (MulAut.conjNormal e).toMonoidHom
    (((IsTopologicalGroup.continuous_conj e).comp continuous_subtype_val).subtype_mk _)
    (fun g => by simp [-map_mul, ← map_mul]) F

theorem degree_one (hγ : Continuous γ)
    (hP : HasDeterminant ((pairingLinear r D).ker : Set _) (evaluatePi r F.F₁.col) P)
    (hR : HasDeterminant ((evaluate r x).range : Set _) (evaluatePi r F.F₁.col) R) :
    ∃ Q, X.HasCohomologyPolynomial (r.toMonoidHom.comp γ) 1 e Q ∧ P = R * Q := by
  have complex (v) : pairing r (evaluate r x v) D = 0 := by simp [row_column h]
  have boundary (v) : evaluatePi r C.φ₁ (evaluate r x v) ∈ X.coboundaries (r.toMonoidHom.comp γ) 1 :=
    ⟨_, (isCochain_zero hγ).evaluate_mem hr v, C.differential_zero v⟩
  have zero {f} (hf : ∀ z, f z = 0) : f ∈ X.coboundaries (r.toMonoidHom.comp γ) 1 := by
    simpa [show f = 0 from funext hf] using boundary 0
  refine exists_cohomologyPolynomial (evaluatePi r C.φ₁) hP hR (fun _ ⟨v, hv⟩ => hv ▸ complex v)
    (fun m hm => ⟨C.evaluatePi_mem hr m, by rw [C.differential_one, hm, map_zero]⟩) (fun f hf => ?_)
    (fun m hm => ⟨fun ⟨f, hf, e⟩ => ?_, fun ⟨v, hv⟩ => hv ▸ boundary v⟩) fun m hm => zero fun z => ?_
  · obtain ⟨m, hm, e⟩ := hC.exists_one f 0 (mem_cochains.1 hf.1) (by simp [hf.2])
    exact ⟨m, hm, zero (by simp [e])⟩
  · obtain ⟨v, rfl⟩ := exists_evaluate_eq hf
    exact ⟨v, hC.injective _ _ ((complex v).trans hm.symm)
      (congrFun ((C.differential_zero v).symm.trans e))⟩
  · obtain ⟨t, -, ht, -⟩ := exists_homotopy C h F
    simpa [show pairing r m D = 0 from hm] using congrArg (pairing r m) (ht z).symm

theorem degree_two (hR : HasDeterminant ((pairingLinear r D).range : Set _) (r F.F₂).vecMulLinear R) :
    ∃ Q, X.HasCohomologyPolynomial (r.toMonoidHom.comp γ) 2 e Q ∧ (r F.F₂).charpolyRev = R * Q := by
  have cocycle (z) : cochainDifferential C.φ₂ z = 0 := column_injective h <| by
    beta_reduce
    rw [← differential_map (fun t : A => D <• t) (by simp [add_smul])]
    simp [← C.comm₂, differential_differential]
  refine exists_cohomologyPolynomial (U := ⊤) (F := (r F.F₂).vecMulLinear) (evaluate r C.φ₂)
    (HasDeterminant.vecMul _) hR le_top
    (fun v _ => ⟨C.cochain₂.evaluate_mem hr v, funext (by simp [differential_evaluate, cocycle])⟩)
    (fun f hf => ?_) (fun v _ => ⟨fun ⟨f, hf, e⟩ => ?_,
      fun ⟨m, hm⟩ => ⟨_, C.evaluatePi_mem hr m, hm ▸ C.differential_one m⟩⟩) fun v _ => ?_
  · obtain ⟨v, b, hb, e⟩ := hC.exists_two f (mem_cochains.1 hf.1) (congrFun hf.2)
    exact ⟨v, trivial, b, mem_cochains.2 hb, funext e⟩
  · exact (hC.exists_one f v (mem_cochains.1 hf) (congrFun e)).imp fun _ => And.left
  · obtain ⟨t, ht, -, e⟩ := exists_homotopy C h F
    exact ⟨_, ht.evaluate_mem hr v, funext (by simp [differential_evaluate, e, vecMul_sub])⟩

theorem value_eq (hγ : Continuous γ) : ∃ Q : Fin 3 → k[X],
    (∀ i : Fin 3, X.HasCohomologyPolynomial (r.toMonoidHom.comp γ) i e (Q i)) ∧
    F.value r = (Q 1 : k⟦X⟧) * ((Q 0 : k⟦X⟧) * (Q 2 : k⟦X⟧))⁻¹ := by
  classical
  obtain ⟨Q₀, B₁, hQ₀, hB₁, e₀⟩ := exists_ker_range (F := (r (γ e)).vecMulLinear)
    (HasDeterminant.vecMul _) (evaluate r x) (evaluatePi r F.F₁.col) fun v => funext fun i => by
      simp [show x ⬝ᵥ F.F₁.col i = γ e * x i from congrFun F.comm₁ i]
  obtain ⟨Z₁, B₂, hZ₁, hB₂, e₁⟩ := exists_ker_range (hasDeterminant_evaluatePi r F.F₁)
    (pairingLinear r D) (r F.F₂).vecMulLinear (by simp [show F.F₁ *ᵥ D = D <• F.F₂ from F.comm₂])
  obtain ⟨Q₁, hQ₁, rfl⟩ := hC.degree_one h hr F hγ hZ₁ hB₁
  obtain ⟨Q₂, hQ₂, e₂⟩ := hC.degree_two h hr F hB₂
  refine ⟨![Q₀, Q₁, Q₂], fun | 0 => hC.degree_zero h hr hγ hQ₀ | 1 => hQ₁ | 2 => hQ₂, ?_⟩
  have value : F.value r = ((Matrix.comp ι ι _ _ k (F.F₁.map r)).charpolyRev : k⟦X⟧) *
      (((r (γ e)).charpolyRev : k⟦X⟧) * ((r F.F₂).charpolyRev : k⟦X⟧))⁻¹ := by
    unfold Lift.value
    congr!
  have cancel := PowerSeries.mul_inv_cancel (B₁ * B₂ : k⟦X⟧) (by simp [hB₁.coeff_zero, hB₂.coeff_zero])
  simp only [value, e₀, e₁, e₂, Polynomial.coe_mul, PowerSeries.mul_inv_rev, cons_val] at cancel ⊢
  linear_combination (Q₁ : k⟦X⟧) * (Q₀ : k⟦X⟧)⁻¹ * (Q₂ : k⟦X⟧)⁻¹ * cancel

end Computes
end Comparison
end MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.LObject.Artin
