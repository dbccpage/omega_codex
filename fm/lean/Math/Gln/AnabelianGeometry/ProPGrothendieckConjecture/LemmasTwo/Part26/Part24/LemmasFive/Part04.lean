import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part26.Part24.LemmasFive.Part03

noncomputable section
namespace ProPGrothendieck.MotivicMarkedExtensions.T1.GoodReductionTowerFrames
open Multiplicative
section
variable {p : ℕ} [Fact p.Prime] {P : Type} [Group P] [TopologicalSpace P] [IsTopologicalGroup P] (V : Subgroup P) [nV : V.Normal]
def v1c (g : P) (d : V) : V := ⟨g⁻¹ * d * g, by simpa using nV.conj_mem d d.2 g⁻¹⟩
theorem v1_cc (g : P) : Continuous (v1c V g) := Continuous.subtype_mk (by fun_prop) _
omit [TopologicalSpace P] [IsTopologicalGroup P] in
theorem v1c_map_mul (g : P) (a b : V) : v1c V g (a * b) = v1c V g a * v1c V g b := Subtype.ext (by simp [v1c, mul_assoc])
def conjugationOnClasses : P →* Module.End ℤ_[p] (HomClassModule p (P := V)) where
  toFun g :=
    { toFun := fun E => ⟨E.1 ∘ v1c V g, mem_homClassModule_iff.2 ⟨(mem_homClassModule_iff.1 E.2).1.comp (v1_cc V g), fun a b => by simp only [Function.comp, v1c_map_mul, (mem_homClassModule_iff.1 E.2).2]⟩⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  map_one' := LinearMap.ext fun E => Subtype.ext (funext fun d => congrArg E.1 (Subtype.ext (by simp [v1c])))
  map_mul' g h := LinearMap.ext fun E => Subtype.ext (funext fun d => congrArg E.1 (Subtype.ext (by simp [v1c, mul_assoc])))
theorem homClassModule_action_lemma (g : P) (E : HomClassModule p (P := V)) (d : V) : (conjugationOnClasses V g E).1 d = E.1 (v1c V g d) := rfl
theorem conjugationOnClasses_of_mem {v : P} (hv : v ∈ V) : conjugationOnClasses (p := p) V v = 1 := LinearMap.ext fun E => Subtype.ext (funext fun d => by
  have a := (mem_homClassModule_iff.1 E.2).2
  rw [homClassModule_action_lemma, show v1c V v d = (⟨v, hv⟩ : V)⁻¹ * d * ⟨v, hv⟩ from rfl, a, a]
  have i := a (⟨v, hv⟩ : V)⁻¹ ⟨v, hv⟩
  have o := a 1 1
  rw [inv_mul_cancel] at i
  rw [mul_one] at o
  show _ = E.1 d
  linear_combination -i - o)
def quotientActionOnClasses : P ⧸ V →* Module.End ℤ_[p] (HomClassModule p (P := V)) := QuotientGroup.lift V (conjugationOnClasses V) fun _ hv => conjugationOnClasses_of_mem V hv
theorem quotientActionOnClasses_lemma (g : P) : quotientActionOnClasses (p := p) V (g : P ⧸ V) = conjugationOnClasses V g := rfl
variable {V}
theorem homClassModule_action_pair_lemma (g : P) {E E' : HomClassModule p (P := V)} (h : CupProductVanishes E.1 E'.1) : CupProductVanishes (conjugationOnClasses V g E).1 (conjugationOnClasses V g E').1 :=
  let ⟨f, c, e⟩ := h
  ⟨f ∘ v1c V g, c.comp (v1_cc V g), fun a b => by simp only [Function.comp, v1c_map_mul, e, homClassModule_action_lemma]⟩
def markingBilinForm {g : ℕ} (a b : Fin g → V) : LinearMap.BilinForm ℤ_[p] (HomClassModule p (P := V)) :=
  LinearMap.mk₂ ℤ_[p] (fun E E' => ∑ i, (E.1 (a i) * E'.1 (b i) - E.1 (b i) * E'.1 (a i)))
    (fun x y z => by simp only [Submodule.coe_add, Pi.add_apply, ← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun i _ => by ring)
    (fun t x y => by simp only [Submodule.coe_smul, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring)
    (fun x y z => by simp only [Submodule.coe_add, Pi.add_apply, ← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun i _ => by ring)
    (fun t x y => by simp only [Submodule.coe_smul, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring)
omit [IsTopologicalGroup P] nV in
theorem homClassModule_generators_pair_lemma {g : ℕ} (a b : Fin g → V) (E E' : HomClassModule p (P := V)) : markingBilinForm a b E E' = ∑ i, (E.1 (a i) * E'.1 (b i) - E.1 (b i) * E'.1 (a i)) := rfl
theorem v1_inv {g : ℕ} {a b : Fin g → V} (om : ∀ E ∈ HomClassModule p (P := V), ∀ E' ∈ HomClassModule p, CupProductVanishes E E' ↔ ∑ i, (E (a i) * E' (b i) - E (b i) * E' (a i)) = 0) (y : P) {x₀ y₀ : HomClassModule p (P := V)}
    (f1 : conjugationOnClasses V y x₀ = x₀) (f2 : conjugationOnClasses V y y₀ = y₀) (n : ¬ CupProductVanishes x₀.1 y₀.1) (E E' : HomClassModule p (P := V)) : markingBilinForm a b (conjugationOnClasses V y E) (conjugationOnClasses V y E') = markingBilinForm a b E E' := by
  have := nf_eq (markingBilinForm a b) ((markingBilinForm a b).compl₁₂ (conjugationOnClasses V y) (conjugationOnClasses V y)) (fun s t h => by
    rw [LinearMap.compl₁₂_apply]
    exact (om _ (conjugationOnClasses V y s).2 _ (conjugationOnClasses V y t).2).1 (homClassModule_action_pair_lemma y ((om _ s.2 _ t.2).2 h))) (x₀ := x₀) (y₀ := y₀) (fun h => n ((om _ x₀.2 _ y₀.2).2 h)) (by rw [LinearMap.compl₁₂_apply, f1, f2])
  rw [← LinearMap.compl₁₂_apply, this]
omit [IsTopologicalGroup P] nV in
theorem v1_sat {E : V → ℤ_[p]} (h : (p : ℤ_[p]) • E ∈ HomClassModule p) : E ∈ HomClassModule p := by
  obtain ⟨c, a⟩ := mem_homClassModule_iff.1 h
  have p0 : (p : ℤ_[p]) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  refine mem_homClassModule_iff.2 ⟨?_, fun x y => mul_left_cancel₀ p0 (by have := a x y; simp only [Pi.smul_apply, smul_eq_mul] at this; linear_combination this)⟩
  have em : Topology.IsClosedEmbedding fun z : ℤ_[p] => (p : ℤ_[p]) * z := (continuous_const.mul continuous_id).isClosedEmbedding fun _ _ e => mul_left_cancel₀ p0 e
  exact em.isInducing.continuous_iff.2 c
end
end ProPGrothendieck.MotivicMarkedExtensions.T1.GoodReductionTowerFrames
