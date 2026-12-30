import Gln.Functoriality.SmallRank.Curves.MoretBailly.LocalConstancy
import Gln.Functoriality.SmallRank.EllipticCurves.TwistedModularCurve.NodalReduction
import Gln.Functoriality.SmallRank.EllipticCurves.TwistedModularCurve.PolynomialSpecialisation
section
open Polynomial
open scoped Polynomial.Bivariate
noncomputable section
namespace MoretBaillyTheory
def EqI {F : Type} [Field F] {Fb : Type} [Field Fb] [Algebra F Fb] {X : Type} (act : ArithmeticGaloisGroup F Fb →* Equiv.Perm X)
    (y : X → AlgClosureRatFunc Fb) : Prop := (∀ g x, y (act g x) = g.1 (y x)) ∧ ∀ x, IsIntegral Fb[X] (y x)
namespace T
def EquivariantFibreSeparation : Prop := ∀ (F : Type) [Field F] [CharZero F] (Fb : Type) [Field Fb] [Algebra F Fb] [IsAlgClosure F Fb]
  (X : Type) [Finite X] (act : ArithmeticGaloisGroup F Fb →* Equiv.Perm X),
  (∃ T : Finset (AlgClosureRatFunc Fb), ∀ g : ArithmeticGaloisGroup F Fb, (∀ z ∈ T, g.1 z = z) → act g = 1) → (∀ x y, ∃ h : ArithmeticGaloisGroup F Fb, act h x = y) →
  ∀ (S : Type) [Finite S] (τ : S → Fb) (p : ∀ v, PlaceOverPoint₂ (τ v)),
  (∀ v (h : ArithmeticGaloisGroup F Fb), DecOn (p v) h.1 Set.univ id → act h = 1) →
  ∃ y : X → AlgClosureRatFunc Fb, EqI act y ∧ ∀ v, Function.Injective fun x => (p v).π (y x)
def PlaneModelEquation : Prop := ∀ (F : Type) [Field F] [CharZero F] (Fb : Type) [Field Fb] [Algebra F Fb] [IsAlgClosure F Fb]
  (X : Type) [Fintype X] (act : ArithmeticGaloisGroup F Fb →* Equiv.Perm X) (y : X → AlgClosureRatFunc Fb), EqI act y →
  (∀ (a : Fb) (p : PlaceOverPoint₂ a) (g : ArithmeticGaloisGroup F Fb), (∀ z, g.1 z ∈ p.O ↔ z ∈ p.O) → ∃ σ : Fb ≃ₐ[F] Fb,
    DecOn p g.1 Set.univ σ ∧ σ a = a ∧ ∀ z ∈ p.O, p.π (g.1 z) = σ (p.π z)) ∧
  (∀ (a : Fb) (p : PlaceOverPoint₂ a) (σ : Fb ≃ₐ[F] Fb), σ a = a → ∃ g : ArithmeticGaloisGroup F Fb, DecOn p g.1 Set.univ σ) ∧
  ∃ Φ : F[X][Y], Φ.Monic ∧
    (∀ (a : Fb) (p : PlaceOverPoint₂ a), (∀ x, y x ∈ p.O) ∧
      (Φ.map (mapRingHom (algebraMap F Fb))).map (evalRingHom a) = ∏ x, (Polynomial.X - C (p.π (y x)))) ∧
    (Nonempty X → Function.Injective y → (∀ x x', ∃ h : ArithmeticGaloisGroup F Fb, Geo h.1 ∧ act h x = x') →
      Irreducible (Φ.map (mapRingHom (algebraMap F Fb)))) ∧
    ∀ y₂ : X → AlgClosureRatFunc Fb, EqI act y₂ → ∃ R : F[X][Y], ∀ (a : Fb) (p : PlaceOverPoint₂ a) x,
      ev2 R a (p.π (y x)) = p.π (y₂ x) * ev2 (derivative Φ) a (p.π (y x))
end T
end MoretBaillyTheory
end
end
section
open Polynomial
noncomputable section
namespace MoretBaillyTheory.SimpleRootsOfFibre
section ind
variable {F Fb : Type} [Field F] [Field Fb] [Algebra F Fb]

def cH (Fb : Type) [Field Fb] : Fb →+* AlgClosureRatFunc Fb := (algebraMap Fb[X] (AlgClosureRatFunc Fb)).comp C

theorem constantHom_apply₂ (c : Fb) : cH Fb c = algebraMap Fb[X] (AlgClosureRatFunc Fb) (C c) := rfl

theorem cH_injective (c d : Fb) (h : cH Fb c = cH Fb d) : c = d := (cH Fb).injective h

theorem ar_apply_cH_algebraMap (g : ArithmeticGaloisGroup F Fb) (f : F) : g.1 (cH Fb (algebraMap F Fb f)) = cH Fb (algebraMap F Fb f) := by
  have := g.2 (C f)
  simpa [constantHom_apply₂] using this

theorem ar_apply_X (g : ArithmeticGaloisGroup F Fb) : g.1 (algebraMap Fb[X] (AlgClosureRatFunc Fb) X) = algebraMap Fb[X] (AlgClosureRatFunc Fb) X := by
  have := g.2 X
  simpa using this

variable [IsAlgClosure F Fb]

theorem ex_ind (g : ArithmeticGaloisGroup F Fb) (c : Fb) : ∃ d, g.1 (cH Fb c) = cH Fb d := by
  have hal : Algebra.IsAlgebraic F Fb := IsAlgClosure.isAlgebraic
  have : IsAlgClosed Fb := IsAlgClosure.isAlgClosed F
  let m := minpoly F c
  have hm : m ≠ 0 := minpoly.ne_zero (Algebra.IsIntegral.isIntegral c)
  let m' : Fb[X] := m.map (algebraMap F Fb)
  have hm' : m' ≠ 0 := (Polynomial.map_ne_zero_iff (algebraMap F Fb).injective).2 hm
  have h0 : eval₂ (algebraMap F Fb) c m = 0 := minpoly.aeval F c
  have h1 : eval₂ ((cH Fb).comp (algebraMap F Fb)) (g.1 (cH Fb c)) m = 0 := by
    have h2 : (g.1 : AlgClosureRatFunc Fb →+* AlgClosureRatFunc Fb).comp ((cH Fb).comp (algebraMap F Fb)) = (cH Fb).comp (algebraMap F Fb) :=
      RingHom.ext fun f => ar_apply_cH_algebraMap g f
    have h3 := hom_eval₂ m ((cH Fb).comp (algebraMap F Fb)) (g.1 : AlgClosureRatFunc Fb →+* AlgClosureRatFunc Fb) (cH Fb c)
    rw [h2] at h3
    have h4 : eval₂ ((cH Fb).comp (algebraMap F Fb)) (cH Fb c) m = 0 := by
      have h5 := hom_eval₂ m (algebraMap F Fb) (cH Fb) c
      rw [h0, map_zero] at h5
      exact h5.symm
    rw [h4, map_zero] at h3
    exact h3.symm
  have hs : m'.Splits := IsAlgClosed.splits m'
  have hr : (m'.map (cH Fb)).IsRoot (g.1 (cH Fb c)) := by
    rw [IsRoot.def, Polynomial.map_map, eval_map]
    exact h1
  have := hs.mem_range_of_isRoot hm' hr
  obtain ⟨d, hd⟩ := this
  exact ⟨d, hd.symm⟩

def inducedOnConstants (g : ArithmeticGaloisGroup F Fb) (c : Fb) : Fb := (ex_ind g c).choose

theorem inducedOnConstants_spec (g : ArithmeticGaloisGroup F Fb) (c : Fb) : g.1 (cH Fb c) = cH Fb (inducedOnConstants g c) := (ex_ind g c).choose_spec

def indA (g : ArithmeticGaloisGroup F Fb) : Fb →ₐ[F] Fb where
  toFun := inducedOnConstants g
  map_one' := cH_injective _ _ (by rw [← inducedOnConstants_spec, map_one, map_one])
  map_mul' a b := cH_injective _ _ (by rw [← inducedOnConstants_spec, map_mul, map_mul, map_mul, inducedOnConstants_spec, inducedOnConstants_spec])
  map_zero' := cH_injective _ _ (by rw [← inducedOnConstants_spec, map_zero, map_zero])
  map_add' a b := cH_injective _ _ (by rw [← inducedOnConstants_spec, map_add, map_add, map_add, inducedOnConstants_spec, inducedOnConstants_spec])
  commutes' f := cH_injective _ _ (by
    show cH Fb (inducedOnConstants g _) = _
    rw [← inducedOnConstants_spec, ar_apply_cH_algebraMap])

def inducedAlgEquivOnConstants (g : ArithmeticGaloisGroup F Fb) : Fb ≃ₐ[F] Fb :=
  have hal : Algebra.IsAlgebraic F Fb := IsAlgClosure.isAlgebraic
  AlgEquiv.ofBijective (indA g) (Algebra.IsAlgebraic.algHom_bijective _)

theorem inducedAlgEquivOnConstants_spec (g : ArithmeticGaloisGroup F Fb) (c : Fb) : g.1 (cH Fb c) = cH Fb (inducedAlgEquivOnConstants g c) := inducedOnConstants_spec g c

theorem inducedAlgEquivOnConstants_unique (g : ArithmeticGaloisGroup F Fb) (σ : Fb → Fb) (h : ∀ c, g.1 (cH Fb c) = cH Fb (σ c)) (c : Fb) : inducedAlgEquivOnConstants g c = σ c :=
  cH_injective _ _ (by rw [← inducedAlgEquivOnConstants_spec, h])

def ind : ArithmeticGaloisGroup F Fb →* (Fb ≃ₐ[F] Fb) := MonoidHom.mk' inducedAlgEquivOnConstants fun a b => by
  ext c
  apply cH_injective
  show cH Fb (inducedAlgEquivOnConstants (a * b) c) = cH Fb (inducedAlgEquivOnConstants a (inducedAlgEquivOnConstants b c))
  rw [← inducedAlgEquivOnConstants_spec, ← inducedAlgEquivOnConstants_spec, ← inducedAlgEquivOnConstants_spec]
  rfl

theorem ind_spec (g : ArithmeticGaloisGroup F Fb) (c : Fb) : g.1 (cH Fb c) = cH Fb (ind g c) := inducedAlgEquivOnConstants_spec g c

theorem ind_eq_of (g : ArithmeticGaloisGroup F Fb) (σ : Fb → Fb) (h : ∀ c, g.1 (cH Fb c) = cH Fb (σ c)) (c : Fb) : ind g c = σ c :=
  inducedAlgEquivOnConstants_unique g σ h c

theorem ar_apply_polynomial (g : ArithmeticGaloisGroup F Fb) (q : Fb[X]) :
    g.1 (algebraMap Fb[X] (AlgClosureRatFunc Fb) q) = algebraMap Fb[X] (AlgClosureRatFunc Fb) (q.map (ind g : Fb →+* Fb)) := by
  induction q using Polynomial.induction_on' with
  | add a b ha hb => simp only [map_add, Polynomial.map_add, ha, hb]
  | monomial n a =>
    rw [← C_mul_X_pow_eq_monomial, map_mul, map_mul, map_pow, map_pow, ar_apply_X, ← constantHom_apply₂, ind_spec]
    simp [constantHom_apply₂]

theorem geo_iff (g : ArithmeticGaloisGroup F Fb) : Geo g.1 ↔ ind g = 1 := by
  constructor
  · intro h
    ext c
    rw [ind_eq_of g id (fun c => h (C c))]
    rfl
  · intro h q
    rw [ar_apply_polynomial, h]
    congr 1
    exact Polynomial.map_id

theorem mem_ar_of_geo (h : AlgClosureRatFunc Fb ≃+* AlgClosureRatFunc Fb) (hg : Geo h) : h ∈ ArithmeticGaloisGroup F Fb := fun p => hg _

end ind

section sub
variable {F Fb : Type} [Field F] [Field Fb] [Algebra F Fb] [IsAlgClosure F Fb] (E : IntermediateField F Fb)

theorem alg_sub : IsAlgClosure E Fb :=
  have hal : Algebra.IsAlgebraic F Fb := IsAlgClosure.isAlgebraic
  { isAlgClosed := IsAlgClosure.isAlgClosed F, isAlgebraic := Algebra.IsAlgebraic.tower_top (K := F) E }

theorem ar_le_ar_base : ArithmeticGaloisGroup E Fb ≤ ArithmeticGaloisGroup F Fb := fun g hg p => by
  have := hg (p.map (algebraMap F E))
  rw [Polynomial.map_map, ← IsScalarTower.algebraMap_eq] at this
  exact this

def up : ArithmeticGaloisGroup E Fb →* ArithmeticGaloisGroup F Fb := Subgroup.inclusion (ar_le_ar_base E)

@[simp] theorem up_val (g : ArithmeticGaloisGroup E Fb) : (up E g).1 = g.1 := rfl

theorem mem_arithmeticGroup_of_fixes (g : ArithmeticGaloisGroup F Fb) (h : ∀ z ∈ E, ind g z = z) : g.1 ∈ ArithmeticGaloisGroup E Fb := fun p => by
  rw [ar_apply_polynomial g]
  congr 1
  rw [Polynomial.map_map]
  ext n
  simp only [coeff_map, RingHom.comp_apply]
  exact h _ (by simp)

theorem ind_up (g : ArithmeticGaloisGroup E Fb) (z : E) : ind (up E g) (z : Fb) = z := by
  apply cH_injective
  rw [← ind_spec, up_val]
  have := g.2 (C z)
  simpa [constantHom_apply₂] using this

end sub

section loc
variable {F Fb k Ω : Type} [Field F] [Field Fb] [Field k] [Field Ω] [Algebra F Fb] [Algebra F k] [Algebra k Ω]

def F1 (j : Fb →+* Ω) (hj : ∀ x, j (algebraMap F Fb x) = algebraMap k Ω (algebraMap F k x)) :
    IntermediateField F Fb :=
  ((algebraMap k Ω).fieldRange.comap j).toIntermediateField fun x => by
    show j _ ∈ (algebraMap k Ω).fieldRange
    rw [hj]
    exact ⟨_, rfl⟩

theorem mem_F1 (j : Fb →+* Ω) (hj : ∀ x, j (algebraMap F Fb x) = algebraMap k Ω (algebraMap F k x)) (z : Fb) :
    z ∈ F1 j hj ↔ j z ∈ Set.range (algebraMap k Ω) := Iff.rfl

theorem ex_e1 (j : Fb →+* Ω) (hj : ∀ x, j (algebraMap F Fb x) = algebraMap k Ω (algebraMap F k x)) (z : F1 j hj) :
    ∃ c : k, algebraMap k Ω c = j z := z.2

def e1 (j : Fb →+* Ω) (hj : ∀ x, j (algebraMap F Fb x) = algebraMap k Ω (algebraMap F k x)) : F1 j hj →+* k where
  toFun z := (ex_e1 j hj z).choose
  map_one' := (algebraMap k Ω).injective (by rw [(ex_e1 j hj 1).choose_spec]; simp)
  map_mul' a b := (algebraMap k Ω).injective (by
    rw [(ex_e1 j hj (a * b)).choose_spec, map_mul, (ex_e1 j hj a).choose_spec, (ex_e1 j hj b).choose_spec]; simp)
  map_zero' := (algebraMap k Ω).injective (by rw [(ex_e1 j hj 0).choose_spec]; simp)
  map_add' a b := (algebraMap k Ω).injective (by
    rw [(ex_e1 j hj (a + b)).choose_spec, map_add, (ex_e1 j hj a).choose_spec, (ex_e1 j hj b).choose_spec]; simp)

theorem e1_spec (j : Fb →+* Ω) (hj : ∀ x, j (algebraMap F Fb x) = algebraMap k Ω (algebraMap F k x)) (z : F1 j hj) :
    algebraMap k Ω (e1 j hj z) = j z := (ex_e1 j hj z).choose_spec

theorem mem_of_fix [CharZero F] [IsAlgClosure F Fb] (j : Fb →+* Ω)
    (hj : ∀ x, j (algebraMap F Fb x) = algebraMap k Ω (algebraMap F k x)) (z : Fb)
    (h : ∀ σ ∈ EmbeddingDecompositionGroup₂ F k j, σ z = z) : z ∈ F1 j hj := by
  have hal : Algebra.IsAlgebraic F Fb := IsAlgClosure.isAlgebraic
  have hn : Normal F Fb := IsAlgClosure.normal F Fb
  have hg : IsGalois F Fb := {}
  rw [← InfiniteGalois.fixedField_fixingSubgroup (F1 j hj), IntermediateField.mem_fixedField_iff]
  intro σ hσ
  exact h σ fun w hw => (IntermediateField.mem_fixingSubgroup_iff _ _).1 hσ w hw

theorem apply_eq_of_mem_dj (j : Fb →+* Ω) (hj : ∀ x, j (algebraMap F Fb x) = algebraMap k Ω (algebraMap F k x))
    (σ : Fb ≃ₐ[F] Fb) (h : σ ∈ EmbeddingDecompositionGroup₂ F k j) (z : Fb) (hz : z ∈ F1 j hj) : σ z = z := h z hz

theorem mem_embeddingDecompositionGroup_of_fixes (j : Fb →+* Ω) (hj : ∀ x, j (algebraMap F Fb x) = algebraMap k Ω (algebraMap F k x))
    (σ : Fb ≃ₐ[F] Fb) (h : ∀ z ∈ F1 j hj, σ z = z) : σ ∈ EmbeddingDecompositionGroup₂ F k j := fun z hz => h z hz

end loc
end MoretBaillyTheory.SimpleRootsOfFibre
end
end
section
open Polynomial
noncomputable section
namespace MoretBaillyTheory.SimpleRootsOfFibre
section res
variable {F Fb : Type} [Field F] [Field Fb] [Algebra F Fb] [IsAlgClosure F Fb]

theorem constant_mem_place_and_residue_eq {a : Fb} (p : PlaceOverPoint₂ a) (c : Fb) : cH Fb c ∈ p.O ∧ p.π (cH Fb c) = c := by
  have := p.pol (C c)
  simpa [constantHom_apply₂] using this

theorem pi_X {a : Fb} (p : PlaceOverPoint₂ a) : algebraMap Fb[X] (AlgClosureRatFunc Fb) X ∈ p.O ∧ p.π (algebraMap Fb[X] (AlgClosureRatFunc Fb) X) = a := by
  have := p.pol X
  simpa using this

theorem lt_iff {a : Fb} (p : PlaceOverPoint₂ a) (z : AlgClosureRatFunc Fb) (hz : z ∈ p.O) : p.π z = 0 ↔ p.O.valuation z < 1 :=
  p.rd.ker z ((ValuationSubring.valuation_le_one_iff _ _).2 hz)

theorem pi_add {a : Fb} (p : PlaceOverPoint₂ a) (x y : AlgClosureRatFunc Fb) (hx : x ∈ p.O) (hy : y ∈ p.O) : p.π (x + y) = p.π x + p.π y :=
  p.rd.add x y ((ValuationSubring.valuation_le_one_iff _ _).2 hx) ((ValuationSubring.valuation_le_one_iff _ _).2 hy)

theorem lt_move {a a' : Fb} (p : PlaceOverPoint₂ a) (p' : PlaceOverPoint₂ a') (g : AlgClosureRatFunc Fb ≃+* AlgClosureRatFunc Fb) (h : ∀ z, g z ∈ p'.O ↔ z ∈ p.O)
    (w : AlgClosureRatFunc Fb) (hw : w ∈ p.O) (hlt : p.O.valuation w < 1) : p'.O.valuation (g w) < 1 := by
  by_cases h0 : w = 0
  · rw [h0, map_zero, map_zero]; exact zero_lt_one
  have hgw : g w ∈ p'.O := (h w).2 hw
  have hg0 : g w ≠ 0 := by simpa using h0
  by_contra hc
  have h1 : p'.O.valuation (g w) = 1 :=
    le_antisymm ((ValuationSubring.valuation_le_one_iff _ _).2 hgw) (not_lt.1 hc)
  have h2 : g w⁻¹ ∈ p'.O := by
    rw [map_inv₀, ← ValuationSubring.valuation_le_one_iff, map_inv₀, h1, inv_one]
  have h3 : w⁻¹ ∈ p.O := (h _).1 h2
  rw [← ValuationSubring.valuation_le_one_iff, map_inv₀] at h3
  have h4 : p.O.valuation w ≠ 0 := by
    simpa using h0
  exact absurd ((inv_le_one₀ (zero_lt_iff.2 h4)).1 h3) (not_le.2 hlt)

theorem pi_move {a a' : Fb} (p : PlaceOverPoint₂ a) (p' : PlaceOverPoint₂ a') (g : ArithmeticGaloisGroup F Fb) (h : ∀ z, g.1 z ∈ p'.O ↔ z ∈ p.O)
    (z : AlgClosureRatFunc Fb) (hz : z ∈ p.O) : p'.π (g.1 z) = ind g (p.π z) := by
  have hc := constant_mem_place_and_residue_eq p (p.π z)
  have hw : z - cH Fb (p.π z) ∈ p.O := p.O.sub_mem hz hc.1
  have e1 : p.π z = p.π (z - cH Fb (p.π z)) + p.π z := by
    conv_lhs => rw [show z = (z - cH Fb (p.π z)) + cH Fb (p.π z) by ring]
    rw [pi_add p _ _ hw hc.1, hc.2]
  have e2 : p.π (z - cH Fb (p.π z)) = 0 := by
    have := e1
    exact (add_eq_right.1 this.symm)
  have e3 := lt_move p p' g.1 h _ hw ((lt_iff p _ hw).1 e2)
  have hgw : g.1 (z - cH Fb (p.π z)) ∈ p'.O := (h _).2 hw
  have e4 := (lt_iff p' _ hgw).2 e3
  have hc' := constant_mem_place_and_residue_eq p' (ind g (p.π z))
  have e5 : g.1 z = g.1 (z - cH Fb (p.π z)) + cH Fb (ind g (p.π z)) := by
    rw [← ind_spec, ← map_add]; congr 1; ring
  rw [e5, pi_add p' _ _ hgw hc'.1, e4, hc'.2, zero_add]

theorem a_move {a a' : Fb} (p : PlaceOverPoint₂ a) (p' : PlaceOverPoint₂ a') (g : ArithmeticGaloisGroup F Fb) (h : ∀ z, g.1 z ∈ p'.O ↔ z ∈ p.O) :
    ind g a = a' := by
  have := pi_move p p' g h _ (pi_X p).1
  rw [ar_apply_X, (pi_X p).2, (pi_X p').2] at this
  exact this.symm

theorem decOn_ind {a : Fb} (p : PlaceOverPoint₂ a) (g : ArithmeticGaloisGroup F Fb) (σ : Fb → Fb) (h : DecOn p g.1 Set.univ σ) (c : Fb) :
    ind g c = σ c := ind_eq_of g σ (fun c => h.2 c trivial) c

theorem decOn_mul {a : Fb} (p : PlaceOverPoint₂ a) (g g' : ArithmeticGaloisGroup F Fb) (σ σ' : Fb ≃ₐ[F] Fb) (h : DecOn p g.1 Set.univ σ)
    (h' : DecOn p g'.1 Set.univ σ') : DecOn p (g * g').1 Set.univ (σ * σ' : Fb ≃ₐ[F] Fb) := by
  refine ⟨fun z => ?_, fun c _ => ?_⟩
  · show g.1 (g'.1 z) ∈ p.O ↔ _
    rw [h.1, h'.1]
  · show g.1 (g'.1 _) = _
    rw [h'.2 c trivial, h.2 _ trivial]
    rfl

theorem decOn_inv {a : Fb} (p : PlaceOverPoint₂ a) (g : ArithmeticGaloisGroup F Fb) (σ : Fb ≃ₐ[F] Fb) (h : DecOn p g.1 Set.univ σ) :
    DecOn p (g⁻¹).1 Set.univ (σ⁻¹ : Fb ≃ₐ[F] Fb) := by
  refine ⟨fun z => ?_, fun c _ => ?_⟩
  · rw [← h.1 ((g⁻¹).1 z)]
    have : g.1 ((g⁻¹).1 z) = z := g.1.apply_symm_apply z
    rw [this]
  · have h1 := h.2 ((σ⁻¹ : Fb ≃ₐ[F] Fb) c) trivial
    have h2 : σ ((σ⁻¹ : Fb ≃ₐ[F] Fb) c) = c := σ.apply_symm_apply c
    rw [h2] at h1
    rw [← h1]
    exact g.1.symm_apply_apply _
end res

section tw
variable {F Fb : Type} [Field F] [Field Fb] [Algebra F Fb] [IsAlgClosure F Fb] {Γ : Type} [Group Γ]
  (φ : ArithmeticGaloisGroup F Fb →* Γ) {a : Fb} (p : PlaceOverPoint₂ a) (hl : ∀ σ : Fb ≃ₐ[F] Fb, ∃ g : ArithmeticGaloisGroup F Fb, DecOn p g.1 Set.univ σ)
  (hi : ∀ h : ArithmeticGaloisGroup F Fb, DecOn p h.1 Set.univ id → φ h = 1)

def rF (σ : Fb ≃ₐ[F] Fb) : Γ := φ (hl σ).choose

include hi in
theorem r_eq (g : ArithmeticGaloisGroup F Fb) (σ : Fb ≃ₐ[F] Fb) (h : DecOn p g.1 Set.univ σ) : φ g = rF φ p hl σ := by
  have h1 := decOn_mul p _ _ _ _ (decOn_inv p _ _ (hl σ).choose_spec) h
  rw [inv_mul_cancel σ] at h1
  have h2 : φ ((hl σ).choose⁻¹ * g) = 1 := hi _ h1
  rw [map_mul, map_inv, inv_mul_eq_one] at h2
  exact h2.symm

def specialisedGaloisHom : (Fb ≃ₐ[F] Fb) →* Γ := MonoidHom.mk' (rF φ p hl) fun σ σ' => by
  rw [← r_eq φ p hl hi _ σ (hl σ).choose_spec, ← r_eq φ p hl hi _ σ' (hl σ').choose_spec, ← map_mul]
  exact (r_eq φ p hl hi _ _ (decOn_mul p _ _ _ _ (hl σ).choose_spec (hl σ').choose_spec)).symm

theorem rH_eq_of_decOn (g : ArithmeticGaloisGroup F Fb) (σ : Fb ≃ₐ[F] Fb) (h : DecOn p g.1 Set.univ σ) : specialisedGaloisHom φ p hl hi σ = φ g :=
  (r_eq φ p hl hi g σ h).symm

def geoImg : Subgroup Γ := (ind (F := F) (Fb := Fb)).ker.map φ

theorem mem_geoImg (h : ArithmeticGaloisGroup F Fb) (hg : Geo h.1) : φ h ∈ geoImg φ :=
  ⟨h, (geo_iff h).1 hg, rfl⟩

theorem ex_geo (δ : Γ) (h : δ ∈ geoImg φ) : ∃ g : ArithmeticGaloisGroup F Fb, Geo g.1 ∧ φ g = δ := by
  obtain ⟨g, hg, rfl⟩ := h
  exact ⟨g, (geo_iff g).2 hg, rfl⟩

theorem mem1 (g : ArithmeticGaloisGroup F Fb) : φ g * (specialisedGaloisHom φ p hl hi (ind g))⁻¹ ∈ geoImg φ := by
  obtain ⟨g₂, h₂⟩ := hl (ind g)
  rw [rH_eq_of_decOn φ p hl hi g₂ _ h₂]
  refine ⟨g * g₂⁻¹, ?_, by simp⟩
  have e : ind g₂ = ind g := AlgEquiv.ext fun c => decOn_ind p g₂ _ h₂ c
  show ind (g * g₂⁻¹) = 1
  rw [map_mul, map_inv, e, mul_inv_cancel]

theorem mem2 (g : ArithmeticGaloisGroup F Fb) (δ : Γ) (hδ : δ ∈ geoImg φ) : φ g * δ * (specialisedGaloisHom φ p hl hi (ind g))⁻¹ ∈ geoImg φ := by
  have h1 : φ g * δ * (φ g)⁻¹ ∈ geoImg φ := by
    obtain ⟨h, hh, rfl⟩ := hδ
    refine ⟨g * h * g⁻¹, ?_, by simp⟩
    have hh' : ind h = 1 := hh
    show ind (g * h * g⁻¹) = 1
    rw [map_mul, map_mul, map_inv, hh']
    simp
  have := (geoImg φ).mul_mem h1 (mem1 φ p hl hi g)
  simpa [mul_assoc] using this

def twistedMulAction : MulAction (ArithmeticGaloisGroup F Fb) (geoImg φ) where
  smul g δ := ⟨φ g * δ * (specialisedGaloisHom φ p hl hi (ind g))⁻¹, mem2 φ p hl hi g δ δ.2⟩
  one_smul δ := Subtype.ext (by
    show φ 1 * (δ : Γ) * (specialisedGaloisHom φ p hl hi (ind 1))⁻¹ = δ
    simp)
  mul_smul g g' δ := Subtype.ext (by
    show φ (g * g') * (δ : Γ) * (specialisedGaloisHom φ p hl hi (ind (g * g')))⁻¹ =
      φ g * (φ g' * δ * (specialisedGaloisHom φ p hl hi (ind g'))⁻¹) * (specialisedGaloisHom φ p hl hi (ind g))⁻¹
    simp [mul_assoc])

def tw : ArithmeticGaloisGroup F Fb →* Equiv.Perm (geoImg φ) := @MulAction.toPermHom _ _ _ (twistedMulAction φ p hl hi)

theorem tw_val (g : ArithmeticGaloisGroup F Fb) (δ : geoImg φ) :
    ((tw φ p hl hi g δ : geoImg φ) : Γ) = φ g * δ * (specialisedGaloisHom φ p hl hi (ind g))⁻¹ := rfl

theorem tw_trans (δ δ' : geoImg φ) : ∃ h : ArithmeticGaloisGroup F Fb, Geo h.1 ∧ tw φ p hl hi h δ = δ' := by
  obtain ⟨h, hh, e⟩ := ex_geo φ ((δ' : Γ) * (δ : Γ)⁻¹) ((geoImg φ).mul_mem δ'.2 ((geoImg φ).inv_mem δ.2))
  refine ⟨h, hh, Subtype.ext ?_⟩
  rw [tw_val, (geo_iff h).1 hh, e]
  simp

theorem tw_one (g : ArithmeticGaloisGroup F Fb) (h1 : φ g = 1) (h2 : specialisedGaloisHom φ p hl hi (ind g) = 1) : tw φ p hl hi g = 1 := by
  ext δ
  rw [tw_val, h1, h2]
  simp

end tw
end MoretBaillyTheory.SimpleRootsOfFibre
end
end
section
open Polynomial
open scoped Classical
noncomputable section
namespace MoretBaillyTheory.EquivariantSeparatingFamily
variable {F Fb : Type} [Field F] [Field Fb] [Algebra F Fb]

abbrev ic (Fb : Type) [Field Fb] : Fb[X] →+* AlgClosureRatFunc Fb := algebraMap Fb[X] (AlgClosureRatFunc Fb)

abbrev ec (Fb : Type) [Field Fb] : Fb →+* AlgClosureRatFunc Fb := (ic Fb).comp C

lemma fix_const (g : ArithmeticGaloisGroup F Fb) (f : F) : g.1 (ec Fb (algebraMap F Fb f)) = ec Fb (algebraMap F Fb f) := by
  have := g.2 (C f)
  simpa [Polynomial.map_C] using this

lemma fix_X (g : ArithmeticGaloisGroup F Fb) : g.1 (ic Fb X) = ic Fb X := by
  have := g.2 X
  simpa using this

lemma const_map [IsAlgClosure F Fb] (g : ArithmeticGaloisGroup F Fb) (c : Fb) : ∃ c', ec Fb c' = g.1 (ec Fb c) := by
  have : IsAlgClosed Fb := IsAlgClosure.isAlgClosed F
  have hc : IsIntegral F c := Algebra.IsIntegral.isIntegral c
  have hP : (minpoly F c).map (algebraMap F Fb) ≠ 0 := ((minpoly.monic hc).map _).ne_zero
  have h0 : ((minpoly F c).map (algebraMap F Fb)).eval₂ (ec Fb) (g.1 (ec Fb c)) = 0 := by
    rw [eval₂_map]
    have e : (ec Fb).comp (algebraMap F Fb) =
        (g.1 : AlgClosureRatFunc Fb →+* AlgClosureRatFunc Fb).comp ((ec Fb).comp (algebraMap F Fb)) :=
      RingHom.ext fun f => (fix_const g f).symm
    have e2 : g.1 (ec Fb c) = (g.1 : AlgClosureRatFunc Fb →+* AlgClosureRatFunc Fb) (ec Fb c) := rfl
    rw [e, e2, ← hom_eval₂, ← hom_eval₂]
    have : eval₂ (algebraMap F Fb) c (minpoly F c) = 0 := minpoly.aeval F c
    rw [this, map_zero, map_zero]
  exact FunctionFieldPlaceExtension.rootRange (ec Fb) _ hP _ h0

lemma ec_injective : Function.Injective (ec Fb) := (ec Fb).injective

lemma exists_s [IsAlgClosure F Fb] (g : ArithmeticGaloisGroup F Fb) :
    ∃ s : Fb →+* Fb, ∀ q, g.1 (ic Fb q) = ic Fb (q.map s) := by
  choose f hf using const_map g
  let s : Fb →+* Fb :=
    { toFun := f
      map_one' := ec_injective (by rw [hf, map_one, map_one])
      map_mul' := fun a b => ec_injective (by rw [map_mul, hf, hf, hf, map_mul, map_mul])
      map_zero' := ec_injective (by rw [hf, map_zero, map_zero])
      map_add' := fun a b => ec_injective (by rw [map_add, hf, hf, hf, map_add, map_add]) }
  refine ⟨s, fun q => ?_⟩
  have : (g.1 : AlgClosureRatFunc Fb →+* AlgClosureRatFunc Fb).comp (ic Fb) = (ic Fb).comp (mapRingHom s) := by
    refine Polynomial.ringHom_ext (fun a => ?_) ?_
    · have := hf a
      simp only [RingHom.comp_apply, coe_mapRingHom, map_C]
      exact this.symm.trans rfl
    · simp only [RingHom.comp_apply, coe_mapRingHom, map_X]
      exact fix_X g
  exact RingHom.congr_fun this q

lemma int_map [IsAlgClosure F Fb] (g : ArithmeticGaloisGroup F Fb) {z : AlgClosureRatFunc Fb} (hz : IsIntegral Fb[X] z) :
    IsIntegral Fb[X] (g.1 z) := by
  obtain ⟨s, hs⟩ := exists_s g
  exact hz.map_of_comp_eq (mapRingHom s) (g.1 : AlgClosureRatFunc Fb →+* AlgClosureRatFunc Fb) (RingHom.ext fun q => (hs q).symm)

lemma lt_iff_pi {a : Fb} (p : PlaceOverPoint₂ a) {z : AlgClosureRatFunc Fb} (hz : z ∈ p.O) : p.O.valuation z < 1 ↔ p.π z = 0 :=
  (p.rd.ker z ((p.O.valuation_le_one_iff z).2 hz)).symm

lemma dec_of [IsAlgClosure F Fb] {a : Fb}
    (hI : ∀ z : AlgClosureRatFunc Fb, (∀ (a : Fb) (p : PlaceOverPoint₂ a), z ∈ p.O) → IsIntegral Fb[X] z) (p : PlaceOverPoint₂ a) (g : ArithmeticGaloisGroup F Fb)
    (h : ∀ z, IsIntegral Fb[X] z → p.π (g.1 z) = p.π z) : DecOn p g.1 Set.univ id := by
  have hc : ∀ c, g.1 (ec Fb c) = ec Fb c := by
    intro c
    obtain ⟨c', e⟩ := const_map g c
    have h1 := h (ec Fb c) isIntegral_algebraMap
    rw [← e] at h1
    have k1 := (p.pol (C c')).2
    have k2 := (p.pol (C c)).2
    simp only [eval_C] at k1 k2
    have : c' = c := by
      rw [← k1, ← k2]
      exact h1
    rw [← e, this]
  have hG : Geo g.1 := by
    intro q
    have : (g.1 : AlgClosureRatFunc Fb →+* AlgClosureRatFunc Fb).comp (ic Fb) = ic Fb := by
      refine Polynomial.ringHom_ext (fun c => hc c) (fix_X g)
    exact RingHom.congr_fun this q
  have hi : ∀ z, IsIntegral Fb[X] z → z ∈ p.O := fun z hz => ValuationIntegrality.int_mem p hz
  have h1 : ∀ z ∈ p.O, g.1 z ∈ p.O := fun z hz => ValuationIntegrality.transfer hI p p hG (fun r hr hl => by
    rw [lt_iff_pi p (hi _ (ValuationIntegrality.geo_int hG hr)), h r hr] at hl
    rwa [lt_iff_pi p (hi _ hr)]) hz
  have h2 : ∀ z ∈ p.O, g.1.symm z ∈ p.O := fun z hz => ValuationIntegrality.transfer hI p p (ValuationIntegrality.geo_symm hG) (fun r hr hl => by
    have hw := ValuationIntegrality.geo_int (ValuationIntegrality.geo_symm hG) hr
    rw [lt_iff_pi p (hi _ hw)] at hl
    have := h _ hw
    rw [RingEquiv.apply_symm_apply, hl] at this
    rwa [lt_iff_pi p (hi _ hr)]) hz
  refine ⟨fun z => ⟨fun hz => ?_, h1 z⟩, fun c _ => hc c⟩
  simpa using h2 _ hz
end MoretBaillyTheory.EquivariantSeparatingFamily
end
end
section
open Polynomial
open scoped Classical
noncomputable section
namespace MoretBaillyTheory.EquivariantSeparatingFamily
variable {F Fb : Type} [Field F] [Field Fb] [Algebra F Fb]

variable (F Fb) in
def K0 : Subfield (AlgClosureRatFunc Fb) := Subfield.closure (Set.range fun q : F[X] => ic Fb (q.map (algebraMap F Fb)))

lemma mem_K0 (q : F[X]) : ic Fb (q.map (algebraMap F Fb)) ∈ K0 F Fb := Subfield.subset_closure ⟨q, rfl⟩

lemma constEmbedding_algebraMap_mem (f : F) : ec Fb (algebraMap F Fb f) ∈ K0 F Fb := by
  have := mem_K0 (Fb := Fb) (C f)
  simpa [Polynomial.map_C] using this

lemma alg_K0 [IsAlgClosure F Fb] : Algebra.IsAlgebraic (K0 F Fb) (AlgClosureRatFunc Fb) := by
  let A : IntermediateField (K0 F Fb) (AlgClosureRatFunc Fb) := algebraicClosure (K0 F Fb) (AlgClosureRatFunc Fb)
  have hAc : IsAlgClosed A := IsAlgClosure.isAlgClosed (K0 F Fb)
  let r : F →+* K0 F Fb := ((ec Fb).comp (algebraMap F Fb)).codRestrict (K0 F Fb) fun f => constEmbedding_algebraMap_mem f
  have hc : ∀ c, ec Fb c ∈ A := by
    intro c
    have hi : IsIntegral F c := Algebra.IsIntegral.isIntegral c
    refine mem_algebraicClosure_iff.2 (IsIntegral.isAlgebraic ⟨(minpoly F c).map r, (minpoly.monic hi).map _, ?_⟩)
    rw [eval₂_map]
    have e : (algebraMap (K0 F Fb) (AlgClosureRatFunc Fb)).comp r = (ec Fb).comp (algebraMap F Fb) := rfl
    rw [e, ← hom_eval₂]
    have : eval₂ (algebraMap F Fb) c (minpoly F c) = 0 := minpoly.aeval F c
    rw [this, map_zero]
  have hX : ic Fb X ∈ A := by
    rw [← Polynomial.map_X (algebraMap F Fb)]
    exact A.algebraMap_mem ⟨_, mem_K0 (F := F) (Fb := Fb) X⟩
  have hq : ∀ q : Fb[X], ic Fb q ∈ A := by
    intro q
    induction q using Polynomial.induction_on with
    | C c => exact hc c
    | add p q hp hq =>
      rw [map_add]
      exact A.add_mem hp hq
    | monomial n c h =>
      rw [pow_succ, ← mul_assoc, map_mul]
      exact A.mul_mem h hX
  have hL : ∀ w : FractionRing Fb[X], algebraMap (FractionRing Fb[X]) (AlgClosureRatFunc Fb) w ∈ A := by
    intro w
    obtain ⟨u, v, -, rfl⟩ := IsFractionRing.div_surjective (A := Fb[X]) w
    have e : ∀ u, algebraMap (FractionRing Fb[X]) (AlgClosureRatFunc Fb) (algebraMap Fb[X] _ u) = ic Fb u := fun u =>
      (IsScalarTower.algebraMap_apply Fb[X] (FractionRing Fb[X]) (AlgClosureRatFunc Fb) u).symm
    rw [map_div₀, e, e]
    exact A.div_mem (hq u) (hq v)
  let s : FractionRing Fb[X] →+* A := (algebraMap (FractionRing Fb[X]) (AlgClosureRatFunc Fb)).codRestrict A hL
  refine ⟨fun z => ?_⟩
  obtain ⟨P, hP, hz⟩ : IsAlgebraic (FractionRing Fb[X]) z := Algebra.IsAlgebraic.isAlgebraic z
  have h0 : (P.map s).eval₂ (algebraMap A (AlgClosureRatFunc Fb)) z = 0 := by
    rw [eval₂_map]
    exact hz
  obtain ⟨a, ha⟩ := FunctionFieldPlaceExtension.rootRange (algebraMap A (AlgClosureRatFunc Fb)) (P.map s)
    ((Polynomial.map_ne_zero_iff s.injective).2 hP) z h0
  rw [← ha]
  exact mem_algebraicClosure_iff.1 a.2

lemma charZero_algClosureRatFunc [CharZero F] [IsAlgClosure F Fb] : CharZero (AlgClosureRatFunc Fb) := by
  have : CharZero Fb := charZero_of_injective_algebraMap (algebraMap F Fb).injective
  have : CharZero (FractionRing Fb[X]) :=
    charZero_of_injective_algebraMap (IsFractionRing.injective Fb[X] (FractionRing Fb[X]))
  exact charZero_of_injective_algebraMap (algebraMap (FractionRing Fb[X]) (AlgClosureRatFunc Fb)).injective

lemma gal_K0 [CharZero F] [IsAlgClosure F Fb] : IsGalois (K0 F Fb) (AlgClosureRatFunc Fb) := by
  have := alg_K0 (F := F) (Fb := Fb)
  have := charZero_algClosureRatFunc (F := F) (Fb := Fb)
  have : IsAlgClosure (K0 F Fb) (AlgClosureRatFunc Fb) := ⟨inferInstance, inferInstance⟩
  have : CharZero (K0 F Fb) := ⟨fun a b h => by
    have := congrArg Subtype.val h
    simpa using this⟩
  exact IsAlgClosure.isGalois _ _

variable (F Fb) in
abbrev GG : Type := AlgClosureRatFunc Fb ≃ₐ[K0 F Fb] AlgClosureRatFunc Fb

variable (F Fb) in
def toArithmeticGroup : GG F Fb →* ArithmeticGaloisGroup F Fb where
  toFun g := ⟨g.toRingEquiv, fun q => g.commutes ⟨_, mem_K0 q⟩⟩
  map_one' := rfl
  map_mul' _ _ := rfl

lemma toAr_coe_apply (g : GG F Fb) (z : AlgClosureRatFunc Fb) : (toArithmeticGroup F Fb g).1 z = g z := rfl

lemma toAr_surjective (g : ArithmeticGaloisGroup F Fb) : ∃ g' : GG F Fb, toArithmeticGroup F Fb g' = g := by
  have h : K0 F Fb ≤ (g.1 : AlgClosureRatFunc Fb →+* AlgClosureRatFunc Fb).eqLocusField (RingHom.id _) :=
    Subfield.closure_le.2 (by
      rintro _ ⟨q, rfl⟩
      exact g.2 q)
  exact ⟨AlgEquiv.ofRingEquiv (f := g.1) fun x => h x.2, Subtype.ext (RingEquiv.ext fun _ => rfl)⟩

lemma det_open [CharZero F] [IsAlgClosure F Fb] (z : AlgClosureRatFunc Fb) (P : AlgClosureRatFunc Fb → Prop) :
    IsOpen {g : GG F Fb | P (g z)} := by
  have := alg_K0 (F := F) (Fb := Fb)
  rw [isOpen_iff_mem_nhds]
  intro g hg
  have h1 : IsOpen ((fun h => g⁻¹ * h) ⁻¹' (MulAction.stabilizer (GG F Fb) z : Set (GG F Fb))) :=
    (stabilizer_isOpen_of_isIntegral z).preimage (continuous_const.mul continuous_id)
  refine Filter.mem_of_superset (h1.mem_nhds ?_) ?_
  · simp
  · intro h hh
    have e : (g⁻¹ * h) z = z := hh
    have e2 : h z = g z := by
      rw [AlgEquiv.mul_apply, AlgEquiv.aut_inv, AlgEquiv.symm_apply_eq] at e
      exact e
    show P (h z)
    rw [e2]
    exact hg

theorem exists_Z [CharZero F] [IsAlgClosure F Fb] {a : Fb}
    (hI : ∀ z : AlgClosureRatFunc Fb, (∀ (a : Fb) (p : PlaceOverPoint₂ a), z ∈ p.O) → IsIntegral Fb[X] z) {X : Type}
    (act : ArithmeticGaloisGroup F Fb →* Equiv.Perm X) (T : Finset (AlgClosureRatFunc Fb)) (hT : ∀ g : ArithmeticGaloisGroup F Fb, (∀ z ∈ T, g.1 z = z) → act g = 1)
    (p : PlaceOverPoint₂ a) (hD : ∀ h : ArithmeticGaloisGroup F Fb, DecOn p h.1 Set.univ id → act h = 1) :
    ∃ Z : Finset (AlgClosureRatFunc Fb), (∀ z ∈ Z, IsIntegral Fb[X] z) ∧
      ∀ g : ArithmeticGaloisGroup F Fb, (∀ z ∈ Z, p.π (g.1 z) = p.π z) → act g = 1 := by
  have := alg_K0 (F := F) (Fb := Fb)
  have := gal_K0 (F := F) (Fb := Fb)
  let e : GG F Fb →* Equiv.Perm X := act.comp (toArithmeticGroup F Fb)
  let E : IntermediateField (K0 F Fb) (AlgClosureRatFunc Fb) := IntermediateField.adjoin _ (T : Set (AlgClosureRatFunc Fb))
  have hE : FiniteDimensional (K0 F Fb) E :=
    IntermediateField.finiteDimensional_adjoin fun x _ => Algebra.IsIntegral.isIntegral x
  have ho : IsOpen (e.ker : Set (GG F Fb)) := by
    refine Subgroup.isOpen_mono (H₁ := E.fixingSubgroup) (fun g hg => ?_) E.fixingSubgroup_isOpen
    exact hT _ fun z hz => (IntermediateField.mem_fixingSubgroup_iff E g).1 hg z
      (IntermediateField.subset_adjoin _ _ hz)
  have hc : IsCompact (e.ker : Set (GG F Fb))ᶜ := ho.isClosed_compl.isCompact
  let t : {z : AlgClosureRatFunc Fb // IsIntegral Fb[X] z} → Set (GG F Fb) := fun i => {g | p.π (g i.1) = p.π i.1}
  have ht : ∀ i, IsClosed (t i) := fun i => by
    rw [← isOpen_compl_iff]
    exact det_open i.1 fun w => ¬ p.π w = p.π i.1
  obtain ⟨u, hu⟩ := hc.elim_finite_subfamily_closed t ht (by
    rw [Set.disjoint_iff_inter_eq_empty, Set.eq_empty_iff_forall_notMem]
    rintro g ⟨h1, h2⟩
    apply h1
    refine hD _ (dec_of hI p _ fun z hz => ?_)
    exact Set.mem_iInter.1 h2 ⟨z, hz⟩)
  refine ⟨u.image Subtype.val, fun z hz => ?_, fun g hg => ?_⟩
  · obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hz
    exact i.2
  · obtain ⟨g', rfl⟩ := toAr_surjective g
    by_contra hne
    have : g' ∈ ((e.ker : Set (GG F Fb))ᶜ ∩ ⋂ i ∈ u, t i) := by
      refine ⟨hne, Set.mem_iInter₂.2 fun i hi => ?_⟩
      exact hg i.1 (Finset.mem_image_of_mem _ hi)
    rw [hu.inter_eq] at this
    exact this
end MoretBaillyTheory.EquivariantSeparatingFamily
end
end
section
open Polynomial
open scoped Classical
noncomputable section
namespace MoretBaillyTheory.EquivariantSeparatingFamily
variable {F Fb : Type} [Field F] [Field Fb] [Algebra F Fb]

theorem sep_pair [CharZero F] [IsAlgClosure F Fb] {a : Fb}
    (hI : ∀ z : AlgClosureRatFunc Fb, (∀ (a : Fb) (p : PlaceOverPoint₂ a), z ∈ p.O) → IsIntegral Fb[X] z) {X : Type}
    (act : ArithmeticGaloisGroup F Fb →* Equiv.Perm X) (T : Finset (AlgClosureRatFunc Fb)) (hT : ∀ g : ArithmeticGaloisGroup F Fb, (∀ z ∈ T, g.1 z = z) → act g = 1)
    (p : PlaceOverPoint₂ a) (hD : ∀ h : ArithmeticGaloisGroup F Fb, DecOn p h.1 Set.univ id → act h = 1) (x x' : X) (hne : x ≠ x') :
    ∃ y : X → AlgClosureRatFunc Fb, EqI act y ∧ p.π (y x) ≠ p.π (y x') := by
  have : CharZero Fb := charZero_of_injective_algebraMap (algebraMap F Fb).injective
  have := alg_K0 (F := F) (Fb := Fb)
  have := gal_K0 (F := F) (Fb := Fb)
  obtain ⟨Z, hZi, hZ⟩ := exists_Z hI act T hT p hD
  let E : IntermediateField (K0 F Fb) (AlgClosureRatFunc Fb) := IntermediateField.adjoin _ ((Z ∪ T : Finset (AlgClosureRatFunc Fb)) : Set (AlgClosureRatFunc Fb))
  have hE : FiniteDimensional (K0 F Fb) E :=
    IntermediateField.finiteDimensional_adjoin fun x _ => Algebra.IsIntegral.isIntegral x
  let M : IntermediateField (K0 F Fb) (AlgClosureRatFunc Fb) := IntermediateField.normalClosure (K0 F Fb) E (AlgClosureRatFunc Fb)
  have hM : FiniteDimensional (K0 F Fb) M := inferInstance
  have hMn : Normal (K0 F Fb) M := inferInstance
  have hEM : ∀ z ∈ Z ∪ T, z ∈ M := fun z hz =>
    E.le_normalClosure (IntermediateField.subset_adjoin _ _ (by exact_mod_cast hz))
  let res : GG F Fb →* (M ≃ₐ[K0 F Fb] M) := AlgEquiv.restrictNormalHom M
  have hcomm : ∀ (σ : GG F Fb) (m : M), ((res σ m : M) : AlgClosureRatFunc Fb) = σ (m : AlgClosureRatFunc Fb) := fun σ m =>
    AlgEquiv.restrictNormal_commutes σ M m
  have hsurj : Function.Surjective res := AlgEquiv.restrictNormalHom_surjective (AlgClosureRatFunc Fb)
  choose lift hl using hsurj
  let e : GG F Fb →* Equiv.Perm X := act.comp (toArithmeticGroup F Fb)
  have hag : ∀ σ τ : GG F Fb, res σ = res τ → ∀ m ∈ M, σ m = τ m := by
    intro σ τ h m hm
    have e1 := hcomm σ ⟨m, hm⟩
    have e2 := hcomm τ ⟨m, hm⟩
    rw [h] at e1
    exact e1.symm.trans e2
  have hfac : ∀ σ τ : GG F Fb, res σ = res τ → e σ = e τ := by
    intro σ τ h
    have h1 : e (τ⁻¹ * σ) = 1 := hT _ fun z hz => by
      rw [toAr_coe_apply, AlgEquiv.mul_apply, AlgEquiv.aut_inv, AlgEquiv.symm_apply_eq]
      exact hag σ τ h z (hEM z (Finset.mem_union_right _ hz))
    rw [map_mul, map_inv, inv_mul_eq_one] at h1
    exact h1.symm
  letI : Fintype (M ≃ₐ[K0 F Fb] M) := Fintype.ofFinite _
  let Y : AlgClosureRatFunc Fb → X → AlgClosureRatFunc Fb := fun z w => ∑ γ, if e (lift γ) x = w then lift γ z else 0
  have hYe : ∀ z ∈ M, ∀ (g : ArithmeticGaloisGroup F Fb) w, Y z (act g w) = g.1 (Y z w) := by
    intro z hz g w
    obtain ⟨g', rfl⟩ := toAr_surjective g
    rw [toAr_coe_apply]
    simp only [Y]
    rw [map_sum]
    refine (Fintype.sum_equiv (Equiv.mulLeft (res g')) _ _ fun γ => ?_).symm
    have hr : res (lift (res g' * γ)) = res (g' * lift γ) := by rw [hl, map_mul, hl]
    have h1 : e (lift (res g' * γ)) = e g' * e (lift γ) := by rw [← map_mul]; exact hfac _ _ hr
    have h2 : lift (res g' * γ) z = g' (lift γ z) := hag _ _ hr z hz
    have h3 : (e (lift (res g' * γ)) x = act (toArithmeticGroup F Fb g') w) ↔ e (lift γ) x = w := by
      rw [h1, Equiv.Perm.mul_apply]
      exact (e g').injective.eq_iff
    change _ = if e (lift (res g' * γ)) x = act (toArithmeticGroup F Fb g') w then lift (res g' * γ) z else 0
    by_cases h : e (lift γ) x = w
    · rw [if_pos h, if_pos (h3.2 h), h2]
    · rw [if_neg h, if_neg (mt h3.1 h), map_zero]
  have hli : ∀ (γ : M ≃ₐ[K0 F Fb] M) {z : AlgClosureRatFunc Fb}, IsIntegral Fb[X] z → IsIntegral Fb[X] (lift γ z) :=
    fun γ _ hz => int_map (toArithmeticGroup F Fb (lift γ)) hz
  have hYi : ∀ z, IsIntegral Fb[X] z → ∀ w, IsIntegral Fb[X] (Y z w) := by
    intro z hz w
    refine IsIntegral.sum _ fun γ _ => ?_
    split_ifs
    · exact hli γ hz
    · exact isIntegral_zero
  let δ : (M ≃ₐ[K0 F Fb] M) → X → Fb := fun γ w => if e (lift γ) x = w then 1 else 0
  have hYπ : ∀ z, IsIntegral Fb[X] z → ∀ w, p.π (Y z w) = ∑ γ, δ γ w * p.π (lift γ z) := by
    intro z hz w
    have h := (TwistedCurvePlaneModel.pi_sum p (fun γ => δ γ w) (fun γ => lift γ z) fun γ => ValuationIntegrality.int_mem p (hli γ hz)).2
    rw [← h]
    congr 1
    refine Finset.sum_congr rfl fun γ _ => ?_
    simp only [δ]
    split_ifs <;> simp
  let R : Submonoid (AlgClosureRatFunc Fb) :=
    { carrier := {m | m ∈ M ∧ IsIntegral Fb[X] m}
      mul_mem' := fun ha hb => ⟨M.mul_mem ha.1 hb.1, ha.2.mul hb.2⟩
      one_mem' := ⟨M.one_mem, isIntegral_one⟩ }
  let χ : (M ≃ₐ[K0 F Fb] M) → (R →* Fb) := fun γ =>
    { toFun := fun r => p.π (lift γ r)
      map_one' := by
        simp only [OneMemClass.coe_one, map_one]
        exact p.rd.one
      map_mul' := fun r s => by
        simp only [MulMemClass.coe_mul, map_mul]
        exact p.rd.mul _ _ (TwistedCurvePlaneModel.vle p (ValuationIntegrality.int_mem p (hli γ r.2.2))) (TwistedCurvePlaneModel.vle p (ValuationIntegrality.int_mem p (hli γ s.2.2))) }
  have hχ : ∀ γ (r : R), χ γ r = p.π (lift γ r) := fun _ _ => rfl
  by_contra hcon
  have hall : ∀ r : R, p.π (Y r x) = p.π (Y r x') := by
    intro r
    by_contra h
    exact hcon ⟨Y r, ⟨fun g w => hYe r r.2.1 g w, hYi r r.2.2⟩, h⟩
  let ε : (M ≃ₐ[K0 F Fb] M) → Fb := fun γ => δ γ x - δ γ x'
  have hsum : ∀ r : R, ∑ γ, ε γ * χ γ r = 0 := by
    intro r
    have := hall r
    rw [hYπ _ r.2.2, hYπ _ r.2.2] at this
    simp only [ε, sub_mul, Finset.sum_sub_distrib, hχ]
    exact sub_eq_zero.2 this
  have li := linearIndependent_monoidHom R Fb
  have h0 := linearIndependent_iff'.1 li (Finset.univ.image χ)
    (fun f => ∑ γ ∈ Finset.univ.filter (fun γ => χ γ = f), ε γ) (by
      funext r
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, Finset.sum_mul]
      rw [← hsum r, ← Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.univ.image χ)
        (g := χ) (fun γ _ => Finset.mem_image_of_mem _ (Finset.mem_univ γ))]
      refine Finset.sum_congr rfl fun f _ => Finset.sum_congr rfl fun γ hγ => ?_
      rw [(Finset.mem_filter.1 hγ).2]) (χ 1) (Finset.mem_image_of_mem _ (Finset.mem_univ _))
  have hone : ∀ γ ∈ Finset.univ.filter (fun γ => χ γ = χ 1), ε γ = 1 := by
    intro γ hγ
    have hc := (Finset.mem_filter.1 hγ).2
    have h1 : act (toArithmeticGroup F Fb (lift γ)) = 1 := hZ _ fun z hz => by
      have hzM := hEM z (Finset.mem_union_left _ hz)
      have k := DFunLike.congr_fun hc (⟨z, hzM, hZi z hz⟩ : R)
      rw [hχ, hχ] at k
      refine k.trans ?_
      congr 1
      exact hag _ 1 (by rw [hl, map_one]) z hzM
    have h2 : e (lift γ) x = x := by
      change act (toArithmeticGroup F Fb (lift γ)) x = x
      rw [h1]
      rfl
    simp only [ε, δ]
    rw [if_pos h2, if_neg (by rw [h2]; exact hne), sub_zero]
  rw [Finset.sum_congr rfl hone] at h0
  simp only [Finset.sum_const, nsmul_eq_mul, mul_one, Nat.cast_eq_zero, Finset.card_eq_zero] at h0
  exact (Finset.eq_empty_iff_forall_notMem.1 h0 1) (Finset.mem_filter.2 ⟨Finset.mem_univ _, rfl⟩)
end MoretBaillyTheory.EquivariantSeparatingFamily
end
end
section
open Polynomial
open scoped Classical
noncomputable section
namespace MoretBaillyTheory

theorem eqv (placeExtension_holds : MoretBaillyTheory.T.PlacesDetectIntegrality) (dec : MoretBaillyTheory.T.DecompositionGroupsLarge) : MoretBaillyTheory.T.EquivariantFibreSeparation := by
  intro F _ _ Fb _ _ _ X _ act hT _ S _ τ p hD
  obtain ⟨T, hT⟩ := hT
  have : IsAlgClosed Fb := IsAlgClosure.isAlgClosed F
  have : CharZero Fb := charZero_of_injective_algebraMap (algebraMap F Fb).injective
  have hI := (placeExtension_holds Fb).2.1
  let J : Type := Σ _ : S, {q : X × X // q.1 ≠ q.2}
  have : Finite J := inferInstance
  letI : Fintype J := Fintype.ofFinite J
  choose w hw hs using fun j : J => EquivariantSeparatingFamily.sep_pair hI act T hT (p j.1) (hD j.1) j.2.1.1 j.2.1.2 j.2.2
  let d : J → J → Fb := fun j i => (p j.1).π (w i j.2.1.1) - (p j.1).π (w i j.2.1.2)
  let L : J → ((J → F) →ₗ[F] Fb) := fun j =>
    { toFun := fun c => ∑ i, c i • d j i
      map_add' := fun a b => by simp [add_smul, Finset.sum_add_distrib]
      map_smul' := fun r a => by simp [Finset.smul_sum, mul_smul] }
  have hne : ∀ j, LinearMap.ker (L j) ≠ ⊤ := by
    intro j hj
    have h1 : L j (Pi.single j 1) = 0 := LinearMap.mem_ker.1 (hj ▸ Submodule.mem_top)
    have h2 : L j (Pi.single j 1) = d j j := by
      change ∑ i, (Pi.single j (1 : F) : J → F) i • d j i = _
      rw [Finset.sum_eq_single j]
      · simp
      · intro i _ hi
        simp [Pi.single_eq_of_ne hi]
      · simp
    rw [h2] at h1
    exact hs j (sub_eq_zero.1 h1)
  have key := Subspace.biUnion_ne_univ_of_top_notMem (k := F) (E := J → F)
    (s := Finset.univ.image fun j => LinearMap.ker (L j)) (by
      simp only [Finset.mem_image, Finset.mem_univ, true_and, not_exists]
      exact hne)
  obtain ⟨c, hc⟩ : ∃ c : J → F, c ∉ ⋃ P ∈ Finset.univ.image (fun j => LinearMap.ker (L j)), (P : Set (J → F)) := by
    by_contra h
    push Not at h
    exact key (Set.eq_univ_of_forall h)
  have hc' : ∀ j, L j c ≠ 0 := fun j h => hc (by
    simp only [Set.mem_iUnion]
    exact ⟨LinearMap.ker (L j), Finset.mem_image_of_mem _ (Finset.mem_univ j), LinearMap.mem_ker.2 h⟩)
  let y : X → AlgClosureRatFunc Fb := fun x => ∑ i, algebraMap Fb[X] (AlgClosureRatFunc Fb) (C (algebraMap F Fb (c i))) * w i x
  have hπ : ∀ v x, (p v).π (y x) = ∑ i, algebraMap F Fb (c i) * (p v).π (w i x) := fun v x =>
    (TwistedCurvePlaneModel.pi_sum (p v) (fun i => algebraMap F Fb (c i)) (fun i => w i x)
      fun i => ValuationIntegrality.int_mem (p v) ((hw i).2 x)).2
  refine ⟨y, ⟨fun g x => ?_, fun x => ?_⟩, fun v x x' h => ?_⟩
  · simp only [y]
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_mul, (hw i).1 g x]
    congr 1
    exact (EquivariantSeparatingFamily.fix_const g (c i)).symm
  · exact IsIntegral.sum _ fun i _ => isIntegral_algebraMap.mul ((hw i).2 x)
  · by_contra hx
    apply hc' ⟨v, ⟨(x, x'), hx⟩⟩
    change ∑ i, c i • d ⟨v, ⟨(x, x'), hx⟩⟩ i = 0
    have h' : (p v).π (y x) = (p v).π (y x') := h
    rw [hπ, hπ] at h'
    simp only [d, Algebra.smul_def, mul_sub, Finset.sum_sub_distrib]
    exact sub_eq_zero.2 h'

end MoretBaillyTheory
end
end
section
open Polynomial
open scoped Polynomial.Bivariate Classical
noncomputable section
namespace MoretBaillyTheory.PlaneModelOfCover
open TwistedCurvePlaneModel

variable {F Fb : Type} [Field F] [Field Fb] [Algebra F Fb]

lemma mem_arithmeticGroup_of_map_polynomial {g : AlgClosureRatFunc Fb ≃+* AlgClosureRatFunc Fb} (σ : Fb ≃ₐ[F] Fb)
    (hg : ∀ q, g (algebraMap Fb[X] (AlgClosureRatFunc Fb) q) = algebraMap Fb[X] (AlgClosureRatFunc Fb) (q.map (σ : Fb →+* Fb))) :
    g ∈ ArithmeticGaloisGroup F Fb := by
  change ∀ p : F[X], _
  intro p
  rw [hg, Polynomial.map_map,
    show (σ : Fb →+* Fb).comp (algebraMap F Fb) = algebraMap F Fb from RingHom.ext fun c => σ.commutes c]

lemma ar_apply_C_algebraMap (g : ArithmeticGaloisGroup F Fb) (f : F) : g.1 (algebraMap Fb[X] (AlgClosureRatFunc Fb) (C (algebraMap F Fb f))) =
    algebraMap Fb[X] (AlgClosureRatFunc Fb) (C (algebraMap F Fb f)) := by
  have := g.2 (C f)
  rw [map_C] at this
  exact this

lemma const_root [IsAlgClosure F Fb] (g : ArithmeticGaloisGroup F Fb) (c : Fb) :
    ∃ d : Fb, g.1 (algebraMap Fb[X] (AlgClosureRatFunc Fb) (C c)) = algebraMap Fb[X] (AlgClosureRatFunc Fb) (C d) := by
  have : IsAlgClosed Fb := IsAlgClosure.isAlgClosed F
  let ι : Fb →+* AlgClosureRatFunc Fb := (algebraMap Fb[X] (AlgClosureRatFunc Fb)).comp C
  have hc : IsIntegral F c := Algebra.IsIntegral.isIntegral c
  let m : Fb[X] := (minpoly F c).map (algebraMap F Fb)
  have hm : m.Monic := (minpoly.monic hc).map _
  have h1 : (g.1 : AlgClosureRatFunc Fb →+* AlgClosureRatFunc Fb).comp (ι.comp (algebraMap F Fb)) = ι.comp (algebraMap F Fb) :=
    RingHom.ext fun f => ar_apply_C_algebraMap g f
  have h2 : (minpoly F c).eval₂ (ι.comp (algebraMap F Fb)) (g.1 (ι c)) = 0 := by
    have e1 := hom_eval₂ (minpoly F c) (ι.comp (algebraMap F Fb)) (g.1 : AlgClosureRatFunc Fb →+* AlgClosureRatFunc Fb) (ι c)
    rw [h1] at e1
    have e2 := hom_eval₂ (minpoly F c) (algebraMap F Fb) ι c
    rw [show (minpoly F c).eval₂ (algebraMap F Fb) c = 0 from minpoly.aeval F c, map_zero] at e2
    rw [← e2, map_zero] at e1
    exact e1.symm
  have h3 : (m.map ι).eval (g.1 (ι c)) = 0 := by
    rw [Polynomial.map_map, eval_map]
    exact h2
  have h4 := prod_multiset_X_sub_C_of_monic_of_roots_card_eq hm IsAlgClosed.card_roots_eq_natDegree
  rw [← h4, Polynomial.map_multiset_prod, eval_multiset_prod, Multiset.prod_eq_zero_iff] at h3
  simp only [Multiset.map_map, Multiset.mem_map] at h3
  obtain ⟨r, -, hr⟩ := h3
  refine ⟨r, ?_⟩
  simp only [Function.comp, Polynomial.map_sub, map_X, map_C, eval_sub, eval_X, eval_C] at hr
  exact sub_eq_zero.1 hr

lemma const_aut [IsAlgClosure F Fb] (g : ArithmeticGaloisGroup F Fb) : ∃ σ : Fb ≃ₐ[F] Fb, ∀ c,
    g.1 (algebraMap Fb[X] (AlgClosureRatFunc Fb) (C c)) = algebraMap Fb[X] (AlgClosureRatFunc Fb) (C (σ c)) := by
  choose s hs using const_root (F := F) g
  have hι : Function.Injective ((algebraMap Fb[X] (AlgClosureRatFunc Fb)).comp (C : Fb →+* Fb[X])) :=
    RingHom.injective _
  have hι' : ∀ c d : Fb, algebraMap Fb[X] (AlgClosureRatFunc Fb) (C c) = algebraMap Fb[X] (AlgClosureRatFunc Fb) (C d) → c = d :=
    fun c d h => hι h
  let f : Fb →ₐ[F] Fb :=
    { toFun := s
      map_one' := hι' _ _ (by rw [← hs]; simp)
      map_zero' := hι' _ _ (by rw [← hs]; simp)
      map_mul' := fun x y => hι' _ _ (by simp only [← hs, map_mul])
      map_add' := fun x y => hι' _ _ (by simp only [← hs, map_add])
      commutes' := fun x => hι' _ _ (by rw [← hs]; exact ar_apply_C_algebraMap g x) }
  exact ⟨AlgEquiv.ofBijective f (Algebra.IsAlgebraic.algHom_bijective f), hs⟩

section place
variable {a : Fb} (p : PlaceOverPoint₂ a)

lemma pi_sub {x y : AlgClosureRatFunc Fb} (hx : x ∈ p.O) (hy : y ∈ p.O) : p.π (x - y) = p.π x - p.π y :=
  map_sub (ph p) ⟨x, hx⟩ ⟨y, hy⟩

lemma pi_C (c : Fb) : p.π (algebraMap Fb[X] (AlgClosureRatFunc Fb) (C c)) = c := by
  rw [(p.pol (C c)).2, eval_C]

lemma lt_aut {g : AlgClosureRatFunc Fb ≃+* AlgClosureRatFunc Fb} (hg : ∀ z, g z ∈ p.O ↔ z ∈ p.O) {w : AlgClosureRatFunc Fb}
    (hw : p.O.valuation w < 1) : p.O.valuation (g w) < 1 := by
  by_contra h
  push Not at h
  have hw0 : g w ≠ 0 := by
    intro e
    rw [e, map_zero] at h
    simp at h
  have h0 : w ≠ 0 := fun e => hw0 (by rw [e, map_zero])
  have h1 : (g w)⁻¹ ∈ p.O := by
    rw [← ValuationSubring.valuation_le_one_iff, map_inv₀]
    exact inv_le_one_of_one_le₀ h
  rw [← map_inv₀, hg, ← ValuationSubring.valuation_le_one_iff, map_inv₀] at h1
  have h2 : 0 < p.O.valuation w := zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 h0)
  exact absurd ((inv_le_one₀ h2).1 h1) (not_le.2 hw)

lemma dec_of_pres [IsAlgClosure F Fb] (g : ArithmeticGaloisGroup F Fb) (hg : ∀ z, g.1 z ∈ p.O ↔ z ∈ p.O) :
    ∃ σ : Fb ≃ₐ[F] Fb, DecOn p g.1 Set.univ σ ∧ σ a = a ∧ ∀ z ∈ p.O, p.π (g.1 z) = σ (p.π z) := by
  obtain ⟨σ, hσ⟩ := const_aut g
  have key : ∀ z ∈ p.O, p.π (g.1 z) = σ (p.π z) := by
    intro z hz
    have hC : ∀ c : Fb, algebraMap Fb[X] (AlgClosureRatFunc Fb) (C c) ∈ p.O := fun c => (p.pol (C c)).1
    have hw : z - algebraMap Fb[X] (AlgClosureRatFunc Fb) (C (p.π z)) ∈ p.O := sub_mem hz (hC _)
    have h0 : p.π (z - algebraMap Fb[X] (AlgClosureRatFunc Fb) (C (p.π z))) = 0 := by
      rw [pi_sub p hz (hC _), pi_C, sub_self]
    have h1 := (p.rd.ker _ (vle p hw)).1 h0
    have h2 := lt_aut p hg h1
    have h3 := (p.rd.ker _ (vle p ((hg _).2 hw))).2 h2
    rw [map_sub, hσ, pi_sub p ((hg _).2 hz) (hC _), pi_C, sub_eq_zero] at h3
    exact h3
  refine ⟨σ, ⟨hg, fun c _ => hσ c⟩, ?_, key⟩
  have h := key _ (p.pol X).1
  have hX : g.1 (algebraMap Fb[X] (AlgClosureRatFunc Fb) X) = algebraMap Fb[X] (AlgClosureRatFunc Fb) X := by
    have := g.2 X
    rw [map_X] at this
    exact this
  rw [hX, (p.pol X).2, eval_X] at h
  exact h.symm

lemma dec_exists [CharZero F] [IsAlgClosure F Fb] (dec : T.DecompositionGroupsLarge) (σ : Fb ≃ₐ[F] Fb) (ha : σ a = a) :
    ∃ g : ArithmeticGaloisGroup F Fb, DecOn p g.1 Set.univ σ := by
  have : IsAlgClosed Fb := IsAlgClosure.isAlgClosed F
  have : CharZero Fb := charZero_of_injective_algebraMap (algebraMap F Fb).injective
  have ha' : (σ : Fb →+* Fb) a = a := ha
  obtain ⟨g, g1, g2, -⟩ := dec Fb a p (σ : Fb ≃+* Fb) (Polynomial.mapEquiv (σ : Fb ≃+* Fb)) (fun q => by
    have := hom_eval₂ q (RingHom.id Fb) (σ : Fb →+* Fb) a
    rw [RingHom.comp_id, ha', eval₂_id, ← eval_map] at this
    exact this.symm)
  have g1' : ∀ q, g (algebraMap Fb[X] (AlgClosureRatFunc Fb) q) = algebraMap Fb[X] (AlgClosureRatFunc Fb) (q.map (σ : Fb →+* Fb)) := g1
  refine ⟨⟨g, mem_arithmeticGroup_of_map_polynomial σ g1'⟩, g2, fun c _ => ?_⟩
  have := g1' (C c)
  rw [map_C] at this
  exact this
end place
end MoretBaillyTheory.PlaneModelOfCover
end
end
section
open Polynomial
open scoped Polynomial.Bivariate Classical
noncomputable section
namespace MoretBaillyTheory.PlaneModelOfCover
open TwistedCurvePlaneModel

section gen
variable {R S T : Type} [CommRing R] [CommRing S] [Fintype T]

def ProdXSubC₃ (y : T → R) : R[X] := ∏ x, (X - C (y x))

def InterpolationNumerator (y y₂ : T → R) : R[X] := ∑ x, C (y₂ x) * ∏ x' ∈ Finset.univ.erase x, (X - C (y x'))

lemma prodXSubC_map (f : R →+* S) (y : T → R) : (ProdXSubC₃ y).map f = ProdXSubC₃ fun x => f (y x) := by
  simp [ProdXSubC₃, Polynomial.map_prod]

lemma interpolationNumerator_map (f : R →+* S) (y y₂ : T → R) :
    (InterpolationNumerator y y₂).map f = InterpolationNumerator (fun x => f (y x)) (fun x => f (y₂ x)) := by
  simp [InterpolationNumerator, Polynomial.map_sum, Polynomial.map_mul, Polynomial.map_prod]

lemma pr_comp_perm (e : Equiv.Perm T) (y : T → R) : ProdXSubC₃ (fun x => y (e x)) = ProdXSubC₃ y :=
  Fintype.prod_equiv e _ _ fun _ => rfl

lemma interpolationNumerator_perm (e : Equiv.Perm T) (y y₂ : T → R) :
    InterpolationNumerator (fun x => y (e x)) (fun x => y₂ (e x)) = InterpolationNumerator y y₂ := by
  refine Fintype.sum_equiv e _ _ fun x => ?_
  congr 1
  exact Finset.prod_equiv e (fun i => by simp) (fun _ _ => rfl)

lemma monic_pr (y : T → R) : (ProdXSubC₃ y).Monic := monic_prod_of_monic _ _ fun _ _ => monic_X_sub_C _
end gen

lemma eval_sm_eq_mul_eval_derivative {K T : Type} [Field K] [Fintype T] (w c : T → K) (x : T) :
    (InterpolationNumerator w c).eval (w x) = c x * (derivative (∏ t, (X - C (w t)))).eval (w x) := by
  have hz : ∀ s, s ≠ x → ∏ t ∈ Finset.univ.erase s, (w x - w t) = 0 := fun s hs =>
    Finset.prod_eq_zero (i := x) (by simp [Ne.symm hs]) (by simp)
  have e1 : (InterpolationNumerator w c).eval (w x) = ∑ s, c s * ∏ t ∈ Finset.univ.erase s, (w x - w t) := by
    simp [InterpolationNumerator, eval_finsetSum, eval_prod]
  rw [e1, der_eval, Finset.sum_eq_single x (fun s _ hs => by rw [hz s hs, mul_zero]) (by simp),
    Finset.sum_eq_single x (fun s _ hs => hz s hs) (by simp)]

variable {F Fb : Type} [Field F] [Field Fb] [Algebra F Fb]

lemma alg_inj : Function.Injective (algebraMap Fb[X] (AlgClosureRatFunc Fb)) := by
  rw [IsScalarTower.algebraMap_eq Fb[X] (FractionRing Fb[X]) (AlgClosureRatFunc Fb)]
  exact (algebraMap (FractionRing Fb[X]) (AlgClosureRatFunc Fb)).injective.comp (IsFractionRing.injective _ _)

lemma mem_arithmeticGroup_of_geometric {h : AlgClosureRatFunc Fb ≃+* AlgClosureRatFunc Fb} (hh : Geo h) : h ∈ ArithmeticGaloisGroup F Fb := by
  change ∀ p : F[X], _
  exact fun p => hh _

section int
variable {T : Type} [Fintype T] {y y₂ : T → AlgClosureRatFunc Fb}

lemma isIntegral_coeff_pr (h : ∀ x, IsIntegral Fb[X] (y x)) (n : ℕ) : IsIntegral Fb[X] ((ProdXSubC₃ y).coeff n) := by
  have : ProdXSubC₃ y = (ProdXSubC₃ fun x => (⟨y x, h x⟩ : integralClosure Fb[X] (AlgClosureRatFunc Fb))).map
      (integralClosure Fb[X] (AlgClosureRatFunc Fb)).val.toRingHom := by
    rw [prodXSubC_map]; rfl
  rw [this, coeff_map]
  exact Subtype.property _

lemma isIntegral_coeff_sm (h : ∀ x, IsIntegral Fb[X] (y x)) (h₂ : ∀ x, IsIntegral Fb[X] (y₂ x)) (n : ℕ) :
    IsIntegral Fb[X] ((InterpolationNumerator y y₂).coeff n) := by
  have : InterpolationNumerator y y₂ = (InterpolationNumerator (fun x => (⟨y x, h x⟩ : integralClosure Fb[X] (AlgClosureRatFunc Fb)))
      (fun x => (⟨y₂ x, h₂ x⟩ : integralClosure Fb[X] (AlgClosureRatFunc Fb)))).map
      (integralClosure Fb[X] (AlgClosureRatFunc Fb)).val.toRingHom := by
    rw [interpolationNumerator_map]; rfl
  rw [this, coeff_map]
  exact Subtype.property _

lemma map_pr_eq_of_equivariant (act : ArithmeticGaloisGroup F Fb →* Equiv.Perm T) (hy : ∀ g x, y (act g x) = g.1 (y x)) (g : ArithmeticGaloisGroup F Fb) :
    (ProdXSubC₃ y).map (g.1 : AlgClosureRatFunc Fb →+* AlgClosureRatFunc Fb) = ProdXSubC₃ y := by
  rw [prodXSubC_map, show (fun x => (g.1 : AlgClosureRatFunc Fb →+* AlgClosureRatFunc Fb) (y x)) = fun x => y (act g x) from
    funext fun x => (hy g x).symm]
  exact pr_comp_perm (act g) y

lemma map_sm_eq_of_equivariant (act : ArithmeticGaloisGroup F Fb →* Equiv.Perm T) (hy : ∀ g x, y (act g x) = g.1 (y x))
    (hy₂ : ∀ g x, y₂ (act g x) = g.1 (y₂ x)) (g : ArithmeticGaloisGroup F Fb) :
    (InterpolationNumerator y y₂).map (g.1 : AlgClosureRatFunc Fb →+* AlgClosureRatFunc Fb) = InterpolationNumerator y y₂ := by
  rw [interpolationNumerator_map, show (fun x => (g.1 : AlgClosureRatFunc Fb →+* AlgClosureRatFunc Fb) (y x)) = fun x => y (act g x) from
    funext fun x => (hy g x).symm, show (fun x => (g.1 : AlgClosureRatFunc Fb →+* AlgClosureRatFunc Fb) (y₂ x)) = fun x => y₂ (act g x) from
    funext fun x => (hy₂ g x).symm]
  exact interpolationNumerator_perm (act g) y y₂
end int

lemma desc [CharZero F] [IsAlgClosure F Fb] (placeExtension_holds : T.PlacesDetectIntegrality) (A : (AlgClosureRatFunc Fb)[X])
    (hI : ∀ n, IsIntegral Fb[X] (A.coeff n))
    (hfix : ∀ g : ArithmeticGaloisGroup F Fb, A.map (g.1 : AlgClosureRatFunc Fb →+* AlgClosureRatFunc Fb) = A) :
    ∃ Q : F[X][Y], (Q.map (mapRingHom (algebraMap F Fb))).map (algebraMap Fb[X] (AlgClosureRatFunc Fb)) = A := by
  have : IsAlgClosed Fb := IsAlgClosure.isAlgClosed F
  have : CharZero Fb := charZero_of_injective_algebraMap (algebraMap F Fb).injective
  obtain ⟨-, -, hinv, hlift⟩ := placeExtension_holds Fb
  obtain ⟨P, hP⟩ : ∃ P : Fb[X][Y], P.map (algebraMap Fb[X] (AlgClosureRatFunc Fb)) = A := by
    have : A ∈ lifts (algebraMap Fb[X] (AlgClosureRatFunc Fb)) := by
      rw [lifts_iff_coeff_lifts]
      intro n
      apply hinv _ (hI n)
      intro h hh
      have := congrArg (fun Q => coeff Q n) (hfix ⟨h, mem_arithmeticGroup_of_geometric hh⟩)
      simp only [coeff_map] at this
      exact this
    exact (mem_lifts _).1 this
  obtain ⟨Q, hQ⟩ := descent (F := F) P (by
    intro σ
    obtain ⟨g, hg⟩ := hlift (Polynomial.mapEquiv (σ : Fb ≃+* Fb))
    have hg' : ∀ q, g (algebraMap Fb[X] (AlgClosureRatFunc Fb) q) =
      algebraMap Fb[X] (AlgClosureRatFunc Fb) (q.map (σ : Fb →+* Fb)) := hg
    apply map_injective _ alg_inj
    rw [map_map, show (algebraMap Fb[X] (AlgClosureRatFunc Fb)).comp (mapRingHom (σ : Fb →+* Fb)) =
      (g : AlgClosureRatFunc Fb →+* AlgClosureRatFunc Fb).comp (algebraMap Fb[X] (AlgClosureRatFunc Fb)) from RingHom.ext fun q => (hg' q).symm,
      ← map_map, hP]
    exact hfix ⟨g, mem_arithmeticGroup_of_map_polynomial σ hg'⟩)
  exact ⟨Q, by rw [hQ, hP]⟩

section place
variable {a : Fb} (p : PlaceOverPoint₂ a)

lemma int_mem {z : AlgClosureRatFunc Fb} (hz : IsIntegral Fb[X] z) : z ∈ p.O := by
  obtain ⟨P, hm, h⟩ := hz
  have e : (algebraMap p.O (AlgClosureRatFunc Fb)).comp (pin p) = algebraMap Fb[X] (AlgClosureRatFunc Fb) := sub_pin p
  have h1 : IsIntegral p.O z := ⟨P.map (pin p), hm.map _, by rw [eval₂_map, e]; exact h⟩
  obtain ⟨w, hw⟩ := IsIntegrallyClosed.isIntegral_iff.1 h1
  exact hw ▸ w.2

lemma spec {A : Fb[X][Y]} (S : p.O[X]) (h : A.map (algebraMap Fb[X] (AlgClosureRatFunc Fb)) = S.map p.O.subtype) :
    A.map (evalRingHom a) = S.map (ph p) := by
  have h1 : A.map (pin p) = S :=
    map_injective p.O.subtype Subtype.val_injective (by rw [map_map, sub_pin, h])
  rw [← ph_comp_pin_eq_evalRingHom p, ← map_map, h1]

lemma specialize_interpolationNumerator {T : Type} [Fintype T] {y y₂ : T → AlgClosureRatFunc Fb} (hy : ∀ x, y x ∈ p.O) (hy₂ : ∀ x, y₂ x ∈ p.O)
    {A : Fb[X][Y]} (h : A.map (algebraMap Fb[X] (AlgClosureRatFunc Fb)) = InterpolationNumerator y y₂) :
    A.map (evalRingHom a) = InterpolationNumerator (fun x => p.π (y x)) (fun x => p.π (y₂ x)) := by
  have := spec p (InterpolationNumerator (fun x => (⟨y x, hy x⟩ : p.O)) (fun x => (⟨y₂ x, hy₂ x⟩ : p.O))) (by
    rw [h, interpolationNumerator_map]; rfl)
  rw [this, interpolationNumerator_map]
  rfl
end place

lemma irr {T : Type} [Fintype T] [Nonempty T] {y : T → AlgClosureRatFunc Fb} (hi : Function.Injective y)
    (hint : ∀ x, IsIntegral Fb[X] (y x)) (htr : ∀ x x', ∃ h, Geo h ∧ y x' = h (y x))
    {P : Fb[X][Y]} (hP : P.map (algebraMap Fb[X] (AlgClosureRatFunc Fb)) = ProdXSubC₃ y) : Irreducible P := by
  have hι : Function.Injective (algebraMap Fb[X] (AlgClosureRatFunc Fb)) := alg_inj
  have : Module.IsTorsionFree Fb[X] (AlgClosureRatFunc Fb) := Module.isTorsionFree_iff_algebraMap_injective.2 hι
  obtain ⟨x₀⟩ := ‹Nonempty T›
  have hm := minpoly.monic (hint x₀)
  have hPm : P.Monic := monic_of_injective hι (hP ▸ monic_pr y)
  have hd : minpoly Fb[X] (y x₀) ∣ P := by
    apply minpoly.isIntegrallyClosed_dvd (hint x₀)
    rw [aeval_def, ← eval_map, hP, ProdXSubC₃, eval_prod]
    exact Finset.prod_eq_zero (Finset.mem_univ x₀) (by simp)
  have hroot : ∀ x, y x ∈ ((minpoly Fb[X] (y x₀)).map (algebraMap Fb[X] (AlgClosureRatFunc Fb))).roots := by
    intro x
    obtain ⟨h, hh, e⟩ := htr x₀ x
    rw [mem_roots (hm.map _).ne_zero, IsRoot.def, eval_map, e]
    have := hom_eval₂ (minpoly Fb[X] (y x₀)) (algebraMap Fb[X] (AlgClosureRatFunc Fb)) (h : AlgClosureRatFunc Fb →+* AlgClosureRatFunc Fb) (y x₀)
    rw [show (h : AlgClosureRatFunc Fb →+* AlgClosureRatFunc Fb).comp (algebraMap Fb[X] (AlgClosureRatFunc Fb)) = algebraMap Fb[X] (AlgClosureRatFunc Fb) from
      RingHom.ext hh, ← aeval_def, minpoly.aeval, map_zero] at this
    exact this.symm
  have hdeg : P.natDegree ≤ (minpoly Fb[X] (y x₀)).natDegree := by
    have e1 : P.natDegree = Fintype.card T := by
      rw [← natDegree_map_eq_of_injective hι, hP, ProdXSubC₃, natDegree_prod_of_monic _ _ fun _ _ => monic_X_sub_C _]
      simp
    have e2 : Fintype.card T ≤ ((minpoly Fb[X] (y x₀)).map (algebraMap Fb[X] (AlgClosureRatFunc Fb))).roots.card := by
      rw [← Finset.card_univ, ← Finset.card_image_of_injective _ hi]
      refine le_trans (Finset.card_le_card ?_) (Multiset.toFinset_card_le _)
      intro z hz
      obtain ⟨x, -, rfl⟩ := Finset.mem_image.1 hz
      exact Multiset.mem_toFinset.2 (hroot x)
    rw [e1]
    exact (e2.trans (card_roots' _)).trans (natDegree_map_le)
  rw [eq_of_monic_of_dvd_of_natDegree_le hm hPm hd hdeg]
  exact minpoly.irreducible (hint x₀)
end MoretBaillyTheory.PlaneModelOfCover
end
end
section
open Polynomial
open scoped Polynomial.Bivariate Classical
noncomputable section
namespace MoretBaillyTheory
open TwistedCurvePlaneModel PlaneModelOfCover

theorem planeModelEquation_of_statements (placeExtension_holds : MoretBaillyTheory.T.PlacesDetectIntegrality) (dec : MoretBaillyTheory.T.DecompositionGroupsLarge) : MoretBaillyTheory.T.PlaneModelEquation := by
  intro F _ _ Fb _ _ _ S _ act y hy
  obtain ⟨he, hint⟩ := hy
  have hO : ∀ (a : Fb) (p : PlaceOverPoint₂ a) x, y x ∈ p.O := fun a p x => int_mem p (hint x)
  refine ⟨fun a p g hg => dec_of_pres p g hg, fun a p σ ha => dec_exists p dec σ ha, ?_⟩
  obtain ⟨Φ, hΦ⟩ := desc (F := F) placeExtension_holds (ProdXSubC₃ y) (isIntegral_coeff_pr hint) (map_pr_eq_of_equivariant act he)
  have hj : Function.Injective (mapRingHom (algebraMap F Fb)) :=
    map_injective _ (algebraMap F Fb).injective
  have hPm : (Φ.map (mapRingHom (algebraMap F Fb))).Monic :=
    monic_of_injective alg_inj (hΦ ▸ monic_pr y)
  have hΦm : Φ.Monic := monic_of_injective hj hPm
  have hs : ∀ (a : Fb) (p : PlaceOverPoint₂ a), (Φ.map (mapRingHom (algebraMap F Fb))).map (evalRingHom a) =
      ∏ x, (Polynomial.X - C (p.π (y x))) := fun a p => spec_prod p y (hO a p) _ hΦ
  refine ⟨Φ, hΦm, fun a p => ⟨hO a p, hs a p⟩, fun hne hi htr => ?_, fun y₂ hy₂ => ?_⟩
  · refine irr hi hint (fun x x' => ?_) hΦ
    obtain ⟨h, hh, e⟩ := htr x x'
    exact ⟨h.1, hh, by rw [← e, he]⟩
  · obtain ⟨R, hR⟩ := desc (F := F) placeExtension_holds (InterpolationNumerator y y₂) (isIntegral_coeff_sm hint hy₂.2) (map_sm_eq_of_equivariant act he hy₂.1)
    refine ⟨R, fun a p x => ?_⟩
    rw [bivariateEval_eq_eval_map_evalRingHom, specialize_interpolationNumerator p (hO a p) (fun x => int_mem p (hy₂.2 x)) hR, bivariateEval_eq_eval_map_evalRingHom,
      ← derivative_map, ← derivative_map, hs a p]
    exact eval_sm_eq_mul_eval_derivative (fun x => p.π (y x)) (fun x => p.π (y₂ x)) x
end MoretBaillyTheory
end
end
