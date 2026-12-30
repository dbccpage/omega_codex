import Gln.AnabelianGeometry.Foundations.EtaleCohomology.TestFunctions.InertiaClusterPoint
import Gln.AnabelianGeometry.Foundations.EtaleCohomology.TestFunctions.WittCharacterOrthogonality
noncomputable section
open Classical MvPolynomial Filter Topology
namespace PadicSections.G.FunctionFieldLanglands.TestFunctionLocalConstancy
open HE TestFunctionExceptionalSet IsCompactTestForm TestFunctionFixedPoints TestFunctionOrthogonality WittVector
variable {l : ℕ} [Fact l.Prime] {ka K : Type} [Field ka] [Field K] [Algebra ka K] {C : CoordinateChart K} [hp : Fact C.p.Prime] {S : ValuationSubringSet K} (h : IsAdmissibleCurveCoordinates C ka S)

def one (S' : ValuationSubringSet K) (θ : GK K →* PadicAlgCl l) (hc : Continuous θ) (h4 : ∀ g, θ g ^ 4 = 1)
    (hu : ∀ s : ValuationSubring (Cl K), s ≠ ⊤ → below s ∉ S' → ∀ g, InertAt g s → θ g = 1) : Sys C l S' where
  c := 1
  d := 1
  hc := le_rfl
  ρ := (((Matrix.scalar (Fin 1)).toMonoidHom.comp θ).comp (ConstantExtensionFixingSubgroup C 1).subtype).toHomUnits
  cont i j := by rw [Subsingleton.elim i j]; simpa [Function.comp_def] using hc.comp continuous_subtype_val
  fin := by
    have : Finite {x : PadicAlgCl l | x ^ 4 = 1} := Set.Finite.to_subtype (by
      simpa [Polynomial.IsRoot, sub_eq_zero] using Polynomial.finite_setOfPred_isRoot (Polynomial.X_pow_sub_C_ne_zero (by norm_num : 0 < 4) (1 : PadicAlgCl l)))
    refine ⟨IntermediateField.adjoin _ {x | x ^ 4 = 1}, IntermediateField.finiteDimensional_adjoin fun x _ => Algebra.IsIntegral.isIntegral x, fun g i j => ?_⟩
    rw [Subsingleton.elim i j]
    exact IntermediateField.subset_adjoin _ _ (by simpa using h4 g)
  unr s hs hb g hg := Units.ext (by simp [hu s hs hb g hg])

include h
omit hp in
theorem gc_one (g : GK K) : g ∈ ConstantExtensionFixingSubgroup C 1 := by
  have := h.2.2.1
  have := Fintype.ofFinite ka
  rw [ConstantExtensionFixingSubgroup, mem_fixingSubgroup_iff]
  intro x hx
  have hq : Fintype.card ka = C.p ^ (C.f * 1) := by rw [← Nat.card_eq_fintype_card, h.2.1, mul_one]
  have hne := FiniteField.X_pow_card_sub_X_ne_zero ka (Fintype.one_lt_card (α := ka))
  have hs : (Polynomial.X ^ Fintype.card ka - Polynomial.X : Polynomial ka).Splits := by
    rw [Polynomial.splits_iff_card_roots, FiniteField.roots_X_pow_card_sub_X, FiniteField.X_pow_card_sub_X_natDegree_eq ka Fintype.one_lt_card]; rfl
  obtain ⟨c, rfl⟩ := hs.mem_range_of_isRoot hne (i := algebraMap ka (Cl K)) (x := x) (by
    simpa [Polynomial.IsRoot, hq, sub_eq_zero, Fx] using hx)
  exact g.commutes (algebraMap ka K c)

variable {F : Type} [Field F] {χ : AddChar (WittVector C.p (Cl K)) F} (hχ : ∀ w ∈ J C.p (Cl K), χ w = 1) {f : K} {a b : Cl K}
  (h0 : a ^ C.p - a = algebraMap K _ f) (h1 : b ^ C.p - b = - cc C.p a (algebraMap K _ f))
include h0 h1
theorem fix (g : GK K) : ∀ i < 2, (Y C.p (g a) (g b) - Y C.p a b).coeff i ^ C.p = (Y C.p (g a) (g b) - Y C.p a b).coeff i := by
  have := cK h
  have := cp (p := C.p) (K := K)
  refine fixed h0 h1 (by rw [← map_pow, ← map_sub, h0, g.commutes]) ?_
  rw [← map_pow, ← map_sub, h1, map_neg]
  simpa using map_cc (p := C.p) (g : Cl K →+* Cl K) a (algebraMap K _ f)
include hχ
def th : GK K →* F where
  toFun g := χ (-(Y C.p (g a) (g b) - Y C.p a b))
  map_one' := by simp
  map_mul' g g' := by
    rw [← AddChar.map_add_eq_mul]
    refine congr hχ ?_
    have : WittVector.map (g : Cl K →+* Cl K) (Y C.p (g' a) (g' b) - Y C.p a b) - (Y C.p (g' a) (g' b) - Y C.p a b) ∈ J C.p (Cl K) :=
      TestFunctionOrthogonality.sub_mem.2 fun i hi => fix_fp h g (fix h h0 h1 g' i hi)
    rw [map_sub, map_Y, map_Y] at this
    convert (J C.p (Cl K)).neg_mem this using 1
    simp only [AlgEquiv.mul_apply, RingHom.coe_coe]; ring
theorem th_inv (g : GK K) : th h hχ h0 h1 g⁻¹ = χ (Y C.p (g a) (g b) - Y C.p a b) := by
  rw [map_inv]
  show (χ (-_))⁻¹ = _
  rw [AddChar.map_neg_eq_inv, inv_inv]
theorem th_lc : IsLocallyConstant (th h hχ h0 h1) :=
  (IsLocallyConstant.prodMk (f := fun g : GK K => g a) (f' := fun g : GK K => g b) (fun t => InertiaClosedness.isOpen_eval a (· ∈ t)) (fun t => InertiaClosedness.isOpen_eval b (· ∈ t))).comp
    fun x => χ (-(Y C.p x.1 x.2 - Y C.p a b))
theorem loc {s : ValuationSubring (Cl K)} (r : s →+* Cl K) (hr : ∀ (x : s) c, c ∈ kSet (K := K) C.p → (r x = c ↔ s.valuation (x - c) < 1))
    (hf : algebraMap K (Cl K) f ∈ s) {g : GK K} {N : ℕ} (hg : FrobeniusElementsAtPlace.FrP C.p g s N) :
    th h hχ h0 h1 g⁻¹ = χ (∑ i ∈ Finset.range N, teichmuller C.p (r ⟨_, hf⟩ ^ C.p ^ i)) := by
  have := cK h
  have := cp (p := C.p) (K := K)
  let f' : s := ⟨_, hf⟩
  let a' : s := ⟨a, mem_of_as (p := C.p) s (h0 ▸ hf)⟩
  have hc : (cc C.p a' f').1 = cc C.p a (algebraMap K _ f) := map_cc s.subtype a' f'
  let b' : s := ⟨b, mem_of_as (p := C.p) s (by rw [h1, ← hc]; exact neg_mem (cc C.p a' f').2)⟩
  have e0 : a' ^ C.p - a' = f' := Subtype.ext h0
  have e1 : b' ^ C.p - b' = - cc C.p a' f' := Subtype.ext (h1.trans (congrArg Neg.neg hc.symm))
  have hrg : ∀ x : s, r ⟨g x, (hg.1 _).2 x.2⟩ = r x ^ C.p ^ N := fun x => by
    rw [← sub_eq_zero, ← map_pow, ← map_sub, hr _ _ k_zero]; simpa using hg.2 x x.2
  let D := Y C.p (⟨g a', (hg.1 _).2 a'.2⟩ : s) ⟨g b', (hg.1 _).2 b'.2⟩ - Y C.p a' b'
  have d1 : WittVector.map s.subtype D = Y C.p (g a) (g b) - Y C.p a b := by rw [map_sub, map_Y, map_Y]; rfl
  have d2 : WittVector.map r D = Y C.p (r a' ^ C.p ^ N) (r b' ^ C.p ^ N) - Y C.p (r a') (r b') := by rw [map_sub, map_Y, map_Y, hrg, hrg]
  rw [th_inv, ← congr hχ (teichmuller_telescoping_mem (a := r a') (b := r b') (by rw [← map_pow, ← map_sub, e0]) (by rw [← map_pow, ← map_sub, e1, map_neg, map_cc]) N), ← d2]
  refine congr hχ (TestFunctionOrthogonality.sub_mem.2 fun i hi => ?_)
  refine ((hr (D.coeff i) _ ⟨1, le_rfl, by rw [pow_one]; exact fix h h0 h1 g i hi⟩).2 ?_).symm
  rw [← d1]; simp [-map_sub]
end PadicSections.G.FunctionFieldLanglands.TestFunctionLocalConstancy
