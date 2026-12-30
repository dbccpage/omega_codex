import Mathlib
import Gln.AnabelianGeometry.Foundations.Statements.CurveModels.Part08
noncomputable section
open Classical
namespace PadicSections.G
open PadicSections.B

section Tr
variable {k L L' : Type} [Field k] [Field L] [Field L'] [Algebra k L] [Algebra k L']

theorem LtL_Tr_le (φ : L ≃+* L') (W : ValuationSubring L) (W' : ValuationSubring L')
    (h : ∀ z, z ∈ W' ↔ φ.symm z ∈ W) (a b : L') :
    W'.valuation a ≤ W'.valuation b ↔ W.valuation (φ.symm a) ≤ W.valuation (φ.symm b) := by
  have e : (W'.valuation).IsEquiv (W.valuation.comap φ.symm.toRingHom) := by
    rw [Valuation.isEquiv_iff_val_le_one]
    intro x
    rw [ValuationSubring.valuation_le_one_iff, Valuation.comap_apply,
      ValuationSubring.valuation_le_one_iff]
    exact h x
  simpa using e a b

theorem LtL_Tr_lt (φ : L ≃+* L') (W : ValuationSubring L) (W' : ValuationSubring L')
    (h : ∀ z, z ∈ W' ↔ φ.symm z ∈ W) (a b : L') :
    W'.valuation a < W'.valuation b ↔ W.valuation (φ.symm a) < W.valuation (φ.symm b) := by
  rw [← not_le, ← not_le, LtL_Tr_le φ W W' h]

theorem LtL_Tr_val (φ : L ≃+* L') (W : ValuationSubring L) (W' : ValuationSubring L')
    (h : ∀ z, z ∈ W' ↔ φ.symm z ∈ W) {K : Type} [Field K] [Algebra K L] [Algebra K L'] (x : L) (y y' : K)
    (hy : φ (algebraMap K L y) = algebraMap K L' y')
    (hv : W.valuation (x - algebraMap K L y) < 1) : W'.valuation (φ x - algebraMap K L' y') < 1 := by
  have hs : φ.symm (algebraMap K L' y') = algebraMap K L y := by rw [← hy]; simp
  have := (LtL_Tr_lt φ W W' h (φ x - algebraMap K L' y') 1).2 (by simpa [hs] using hv)
  simpa using this

theorem LtL_Tr_unif (φ : L ≃+* L') (W : ValuationSubring L) (W' : ValuationSubring L')
    (h : ∀ z, z ∈ W' ↔ φ.symm z ∈ W) (t : L)
    (ht : W.valuation t < 1 ∧ ∀ a, W.valuation a < 1 → W.valuation a ≤ W.valuation t) :
    W'.valuation (φ t) < 1 ∧ ∀ a, W'.valuation a < 1 → W'.valuation a ≤ W'.valuation (φ t) := by
  refine ⟨?_, fun a ha => ?_⟩
  · have := (LtL_Tr_lt φ W W' h (φ t) 1).2 (by simpa using ht.1)
    simpa using this
  · have ha' := (LtL_Tr_lt φ W W' h a 1).1 (by simpa using ha)
    exact (LtL_Tr_le φ W W' h a (φ t)).2 (by simpa using ht.2 _ (by simpa using ha'))

theorem LtL_Tr_ker {A : ValuationSubring L} {K : Type} [Field K] (f : A →+* K)
    (hf : Function.Surjective f) : RingHom.ker f = IsLocalRing.maximalIdeal A :=
  IsLocalRing.eq_maximalIdeal (RingHom.ker_isMaximal_of_surjective f hf)

def ValuationSubringMapOfEquiv (e : L ≃+* L') (V : ValuationSubring L) (V' : ValuationSubring L')
    (h : ∀ z, z ∈ V' ↔ e.symm z ∈ V) : V →+* V' where
  toFun x := ⟨e x, (h _).2 (by simpa using x.2)⟩
  map_one' := Subtype.ext (by simp)
  map_mul' x y := Subtype.ext (by simp)
  map_zero' := Subtype.ext (by simp)
  map_add' x y := Subtype.ext (by simp)

theorem LtL_Tr_surj (e : L ≃+* L') (V : ValuationSubring L) (V' : ValuationSubring L')
    (h : ∀ z, z ∈ V' ↔ e.symm z ∈ V) {K' : Type} [Field K'] (R' : V' →+* K')
    (hR' : Function.Surjective R') : Function.Surjective (R'.comp (ValuationSubringMapOfEquiv e V V' h)) := by
  intro y
  obtain ⟨x', rfl⟩ := hR' y
  refine ⟨⟨e.symm x', (h _).1 x'.2⟩, ?_⟩
  change R' (ValuationSubringMapOfEquiv e V V' h _) = R' x'
  congr 1
  exact Subtype.ext (by simp [ValuationSubringMapOfEquiv])

def ResidueFieldEquivOfEquiv (e : L ≃+* L') (V : ValuationSubring L) (V' : ValuationSubring L')
    (h : ∀ z, z ∈ V' ↔ e.symm z ∈ V) {K K' : Type} [Field K] [Field K'] (R : V →+* K) (R' : V' →+* K')
    (hR : Function.Surjective R) (hR' : Function.Surjective R') : K ≃+* K' :=
  (RingHom.quotientKerEquivOfSurjective hR).symm.trans ((Ideal.quotEquivOfEq
    ((LtL_Tr_ker R hR).trans (LtL_Tr_ker _ (LtL_Tr_surj e V V' h R' hR')).symm)).trans
    (RingHom.quotientKerEquivOfSurjective (LtL_Tr_surj e V V' h R' hR')))

theorem residueFieldEquivOfEquiv_apply (e : L ≃+* L') (V : ValuationSubring L) (V' : ValuationSubring L')
    (h : ∀ z, z ∈ V' ↔ e.symm z ∈ V) {K K' : Type} [Field K] [Field K'] (R : V →+* K) (R' : V' →+* K')
    (hR : Function.Surjective R) (hR' : Function.Surjective R') (x : L) (hx : x ∈ V) :
    ResidueFieldEquivOfEquiv e V V' h R R' hR hR' (R ⟨x, hx⟩) = R' ⟨e x, (h _).2 (by simpa using hx)⟩ := by
  have h1 : (RingHom.quotientKerEquivOfSurjective hR).symm (R ⟨x, hx⟩) = Ideal.Quotient.mk _ ⟨x, hx⟩ := by
    rw [RingEquiv.symm_apply_eq]; rfl
  simp only [ResidueFieldEquivOfEquiv, RingEquiv.trans_apply, h1, Ideal.quotEquivOfEq_mk]
  rfl

def PlaceTransport (φ : L ≃+* L') (hk : ∀ c : k, ∃ c' : k, φ.symm (algebraMap k L' c) = algebraMap k L c')
    (W : HPlace k L) : HPlace k L' :=
  ⟨W.1.comap φ.symm.toRingHom, fun c => by
      obtain ⟨c', hc⟩ := hk c
      rw [ValuationSubring.mem_comap]
      change φ.symm (algebraMap k L' c) ∈ W.1
      rw [hc]; exact W.2.1 c',
    fun h => W.2.2 (eq_top_iff.2 fun y _ => by
      have h1 : φ y ∈ W.1.comap φ.symm.toRingHom := by
        rw [h]; exact ValuationSubring.mem_top _
      rw [ValuationSubring.mem_comap] at h1
      simpa using h1)⟩

theorem placeTransport_mem (φ : L ≃+* L') (hk : ∀ c : k, ∃ c' : k, φ.symm (algebraMap k L' c) = algebraMap k L c')
    (W : HPlace k L) (z : L') : z ∈ (PlaceTransport φ hk W).1 ↔ φ.symm z ∈ W.1 := Iff.rfl

end Tr
end PadicSections.G
