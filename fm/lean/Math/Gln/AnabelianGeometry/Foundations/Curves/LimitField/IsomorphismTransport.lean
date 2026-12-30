import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.FixedFieldModel.InvariantSpan
import Gln.AnabelianGeometry.Foundations.Curves.PlaceTransport.Divisors

noncomputable section

namespace PadicSections
namespace G
namespace MarkedCurveModel
namespace PlaceTransportAlgEquiv

open B

variable {k N N' : Type} [Field k] [Field N] [Algebra k N] [Field N'] [Algebra k N'] (e : N ≃ₐ[k] N')

theorem hth (c : k) : e.toRingEquiv (algebraMap k N c) = algebraMap k N' ((RingEquiv.refl k) c) := by
  simp

def placeMapAlgEquiv₂ (V : HPlace k N) : HPlace k N' := semilinearPlaceMap (RingEquiv.refl k) e.toRingEquiv (hth e) V

theorem mem_placeMapAlgEquiv_iff₂ (V : HPlace k N) (y : N') : y ∈ (placeMapAlgEquiv₂ e V).1 ↔ e.symm y ∈ V.1 :=
  semilinearPlaceMap_mem (hth e) V y

theorem trPl_injective : Function.Injective (placeMapAlgEquiv₂ e) := semilinearPlaceMap_inj (hth e)

theorem exists_trPl_eq (W : HPlace k N') : ∃ V, placeMapAlgEquiv₂ e V = W := semilinearPlaceMap_surj (hth e) W

theorem trPl_valuation_lt_iff (V : HPlace k N) (a b : N) :
    (placeMapAlgEquiv₂ e V).1.valuation (e a) < (placeMapAlgEquiv₂ e V).1.valuation (e b) ↔ V.1.valuation a < V.1.valuation b := by
  have := semilinearPlaceMap_lt_iff (hth e) V (e a) (e b)
  unfold placeMapAlgEquiv₂; simpa using this

theorem trPl_valuation_le_iff (V : HPlace k N) (a b : N) :
    (placeMapAlgEquiv₂ e V).1.valuation (e a) ≤ (placeMapAlgEquiv₂ e V).1.valuation (e b) ↔ V.1.valuation a ≤ V.1.valuation b := by
  have := semilinearPlaceMap_le_iff (hth e) V (e a) (e b)
  unfold placeMapAlgEquiv₂; simpa using this

theorem trPl_valuation_lt_one_iff (V : HPlace k N) (a : N) :
    (placeMapAlgEquiv₂ e V).1.valuation (e a) < 1 ↔ V.1.valuation a < 1 := by
  have := trPl_valuation_lt_iff e V a 1
  simpa using this

theorem val_uniq (V : HPlace k N) (f : N) (a b : k) (ha : V.1.valuation (f - algebraMap k N a) < 1)
    (hb : V.1.valuation (f - algebraMap k N b) < 1) : a = b := by
  by_contra hab
  have h1 : V.1.valuation (algebraMap k N (a - b)) < 1 := by
    have : algebraMap k N (a - b) = (f - algebraMap k N b) - (f - algebraMap k N a) := by
      rw [map_sub]; ring
    rw [this]
    exact lt_of_le_of_lt (Valuation.map_sub _ _ _) (max_lt hb ha)
  have hne : algebraMap k N (a - b) ≠ 0 := by
    rw [Ne, map_eq_zero_iff _ (algebraMap k N).injective]; exact sub_ne_zero.2 hab
  have h2 : V.1.valuation (algebraMap k N (a - b))⁻¹ ≤ 1 := by
    rw [← map_inv₀]
    exact (V.1.valuation_le_one_iff _).2 (V.2.1 _)
  rw [map_inv₀] at h2
  have hp : 0 < V.1.valuation (algebraMap k N (a - b)) := by
    rw [zero_lt_iff]; exact (Valuation.ne_zero_iff _).2 hne
  have := (inv_le_one₀ hp).1 h2
  exact absurd h1 (not_lt.2 this)

theorem val_spec (V : HPlace k N) (f : N) (h : ∃ a : k, V.1.valuation (f - algebraMap k N a) < 1) :
    V.1.valuation (f - algebraMap k N (valueAtPlace V f)) < 1 := by
  unfold valueAtPlace; rw [dif_pos h]; exact h.choose_spec

theorem val_eq (V : HPlace k N) (f : N) (a : k) (h : V.1.valuation (f - algebraMap k N a) < 1) :
    valueAtPlace V f = a :=
  val_uniq V f _ _ (val_spec V f ⟨a, h⟩) h

theorem val_tr (V : HPlace k N) (f : N) : valueAtPlace (placeMapAlgEquiv₂ e V) (e f) = valueAtPlace V f := by
  by_cases h : ∃ a : k, V.1.valuation (f - algebraMap k N a) < 1
  · apply val_eq
    have := val_spec V f h
    rw [← trPl_valuation_lt_one_iff e V] at this
    simpa using this
  · have h' : ¬ ∃ a : k, (placeMapAlgEquiv₂ e V).1.valuation (e f - algebraMap k N' a) < 1 := by
      rintro ⟨a, ha⟩
      apply h
      refine ⟨a, ?_⟩
      rw [← trPl_valuation_lt_one_iff e V]
      simpa using ha
    unfold valueAtPlace; rw [dif_neg h, dif_neg h']


def divisorMapAlgEquiv : HDiv k N →+ HDiv k N' := semilinearDivisorMap (hth e)

theorem divisorMapAlgEquiv_apply (D : HDiv k N) (V : HPlace k N) : divisorMapAlgEquiv e D (placeMapAlgEquiv₂ e V) = D V :=
  semilinearDivisorMap_apply (hth e) D V

theorem divisorMapAlgEquiv_single (V : HPlace k N) (n : ℤ) : divisorMapAlgEquiv e (Finsupp.single V n) = Finsupp.single (placeMapAlgEquiv₂ e V) n :=
  semilinearDivisorMap_single (hth e) V n

theorem inL_divisorMapAlgEquiv_iff (D : HDiv k N) (f : N) : InL (divisorMapAlgEquiv e D) (e f) ↔ InL D f := by
  constructor
  · intro h
    have := semilinearDivisorMap_inL (hth e) h
    simpa using this
  · intro h W t ht
    obtain ⟨V, rfl⟩ := exists_trPl_eq e W
    have h1 := h V (e.symm t) (semilinearPlaceMap_unif_of (hth e) V ht)
    rw [divisorMapAlgEquiv_apply]
    have h2 : (placeMapAlgEquiv₂ e V).1.valuation (e f) ≤ (placeMapAlgEquiv₂ e V).1.valuation (e ((e.symm t) ^ (-(D V)))) :=
      (trPl_valuation_le_iff e V _ _).2 (by rw [map_zpow₀] at *; simpa using h1)
    simpa [map_zpow₀] using h2

theorem LSp_divisorMapAlgEquiv (D : HDiv k N) : LSp (divisorMapAlgEquiv e D) = (LSp D).map e.toLinearMap := by
  unfold LSp
  rw [Submodule.map_span]
  congr 1
  ext g
  constructor
  · intro hg
    refine ⟨e.symm g, ?_, by simp⟩
    have : InL (divisorMapAlgEquiv e D) (e (e.symm g)) := by simpa using hg
    exact (inL_divisorMapAlgEquiv_iff e D _).1 this
  · rintro ⟨f, hf, rfl⟩
    exact (inL_divisorMapAlgEquiv_iff e D f).2 hf

theorem mem_LSp_divisorMapAlgEquiv_iff (D : HDiv k N) (f : N) : e f ∈ LSp (divisorMapAlgEquiv e D) ↔ f ∈ LSp D := by
  rw [LSp_divisorMapAlgEquiv, Submodule.mem_map]
  constructor
  · rintro ⟨y, hy, hye⟩
    have : y = f := e.injective hye
    exact this ▸ hy
  · intro hf; exact ⟨f, hf, rfl⟩

def trFs (Cu : Finset (HPlace k N)) : Finset (HPlace k N') := Cu.map ⟨placeMapAlgEquiv₂ e, trPl_injective e⟩

theorem mem_trFs (Cu : Finset (HPlace k N)) (V : HPlace k N) : placeMapAlgEquiv₂ e V ∈ trFs e Cu ↔ V ∈ Cu := by
  unfold trFs; simp

theorem card_trFs (Cu : Finset (HPlace k N)) : (trFs e Cu).card = Cu.card := by
  unfold trFs; simp

theorem cuspDivisor_tr (Cu : Finset (HPlace k N)) (r : ℕ) : cuspDivisor (trFs e Cu) r = divisorMapAlgEquiv e (cuspDivisor Cu r) := by
  unfold cuspDivisor trFs
  rw [Finset.sum_map, map_sum]
  simp [divisorMapAlgEquiv_single]

theorem mem_cuspRiemannRochSpace_tr (Cu : Finset (HPlace k N)) (r : ℕ) (f : N) :
    e f ∈ cuspRiemannRochSpace (trFs e Cu) r ↔ f ∈ cuspRiemannRochSpace Cu r := by
  unfold cuspRiemannRochSpace; rw [cuspDivisor_tr]; exact mem_LSp_divisorMapAlgEquiv_iff e _ f

end PlaceTransportAlgEquiv
end MarkedCurveModel
end G
end PadicSections
