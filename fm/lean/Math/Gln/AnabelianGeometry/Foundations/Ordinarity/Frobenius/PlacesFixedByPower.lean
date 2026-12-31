import Mathlib
import Gln.ForMathlib.Compatibility.MemLp
import Gln.AnabelianGeometry.Foundations.Ordinarity.Frobenius.ModelStatements
import Gln.AnabelianGeometry.Foundations.Ordinarity.Frobenius.FunctionsFixedByPower

universe u

namespace PadicSections
namespace O
open PadicSections.B

def NonzeroFunctionZerosFinite : Prop :=
  ∀ (k F : Type u) [Field k] [IsAlgClosed k] [Field F] [Algebra k F], IsFunField k F →
    ∀ f : F, f ≠ 0 → {V : HPlace k F | V.1.valuation f < 1}.Finite

section
variable {k F : Type u} [Field k] [Field F] [Algebra k F]

theorem pow_apply_algebraMap_eq_frobenius {q s : ℕ} (pi : ConstantPreservingAut₃ k F)
    (hc : ∀ c : k, pi.σ (algebraMap k F c) = algebraMap k F (c ^ (q ^ s))) (n : ℕ) (c : k) :
    (ConstantPreservingAutPowers.pow pi n).σ (algebraMap k F c) = algebraMap k F (c ^ (q ^ (s * n))) := by
  induction n with
  | zero => simp [ConstantPreservingAutPowers.pow_zero_apply]
  | succ n ih =>
    rw [ConstantPreservingAutPowers.pow_succ_apply, ih, hc, ← pow_mul, ← pow_add, Nat.mul_succ]

def AutPeriodicSubfield (pi : ConstantPreservingAut₃ k F) : Subfield F where
  carrier := {x | ∃ n : ℕ, 0 < n ∧ (ConstantPreservingAutPowers.pow pi n).σ x = x}
  mul_mem' := by
    rintro x y ⟨a, ha, hx⟩ ⟨b, hb, hy⟩
    refine ⟨a * b, Nat.mul_pos ha hb, ?_⟩
    rw [map_mul, autPow_mul_apply_eq_self _ a x hx, mul_comm a b, autPow_mul_apply_eq_self _ b y hy]
  one_mem' := ⟨1, one_pos, map_one _⟩
  add_mem' := by
    rintro x y ⟨a, ha, hx⟩ ⟨b, hb, hy⟩
    refine ⟨a * b, Nat.mul_pos ha hb, ?_⟩
    rw [map_add, autPow_mul_apply_eq_self _ a x hx, mul_comm a b, autPow_mul_apply_eq_self _ b y hy]
  zero_mem' := ⟨1, one_pos, map_zero _⟩
  neg_mem' := by
    rintro x ⟨a, ha, hx⟩
    exact ⟨a, ha, by rw [map_neg, hx]⟩
  inv_mem' := by
    rintro x ⟨a, ha, hx⟩
    exact ⟨a, ha, by rw [map_inv₀, hx]⟩

theorem exists_pos_pow_apply_eq_self₂ {q s : ℕ} (pi : ConstantPreservingAut₃ k F)
    (hk : ∀ x : k, ∃ n : ℕ, 0 < n ∧ x ^ (q ^ n) = x)
    (hc : ∀ c : k, pi.σ (algebraMap k F c) = algebraMap k F (c ^ (q ^ s)))
    (hgen : IntermediateField.adjoin k {x : F | pi.σ x = x} = ⊤) (x : F) :
    ∃ n : ℕ, 0 < n ∧ (ConstantPreservingAutPowers.pow pi n).σ x = x := by
  let K0 : IntermediateField k F := (AutPeriodicSubfield pi).toIntermediateField fun c => by
    obtain ⟨n, hn, hcn⟩ := hk c
    refine ⟨n, hn, ?_⟩
    rw [pow_apply_algebraMap_eq_frobenius pi hc, pow_mul', pow_pow_eq_self_of_pow_eq_self₁₁ c (q ^ n) hcn]
  have hS : {y : F | pi.σ y = y} ⊆ (K0 : Set F) := fun y hy => ⟨1, one_pos, by
    rw [ConstantPreservingAutPowers.pow_succ_apply, ConstantPreservingAutPowers.pow_zero_apply]; exact hy⟩
  have htop : K0 = ⊤ := by
    rw [eq_top_iff, ← hgen]
    exact IntermediateField.adjoin_le_iff.2 hS
  have hx : x ∈ K0 := by rw [htop]; exact IntermediateField.mem_top
  exact hx

theorem place_push_pow_eq_iterate₅ (pi : ConstantPreservingAut₃ k F) (n : ℕ) (V : HPlace k F) :
    HPlace.push (ConstantPreservingAutPowers.pow pi n) V = (HPlace.push pi)^[n] V := by
  induction n with
  | zero => exact ConstantPreservingAutPowers.push_one V
  | succ n ih =>
    rw [Function.iterate_succ_apply', ← ih]
    exact ConstantPreservingAutPowers.push_mul pi (ConstantPreservingAutPowers.pow pi n) V

end

theorem placeFixedByFrobeniusPow_of_zerosFinite (q : ℕ) (hZ : NonzeroFunctionZerosFinite.{u}) : PlaceFixedByFrobeniusPow.{u} q := by
  intro k F _ _ _ _ _ _ hk hF s pi _ hc hgen V
  obtain ⟨a, ha⟩ : ∃ a : F, a ∉ V.1 := by
    by_contra h
    exact V.2.2 (eq_top_iff.2 fun x _ => not_not.1 fun hx => h ⟨x, hx⟩)
  have ha0 : a ≠ 0 := fun h => ha (h ▸ V.1.zero_mem)
  have h1 : 1 < V.1.valuation a := by
    rw [← not_le, V.1.valuation_le_one_iff]; exact ha
  have hf : V.1.valuation a⁻¹ < 1 := by
    rw [map_inv₀]; exact inv_lt_one_of_one_lt₀ h1
  obtain ⟨N, hN, hfix⟩ := exists_pos_pow_apply_eq_self₂ pi hk hc hgen a⁻¹
  let g := (HPlace.push pi)^[N]
  have hg : ∀ W : HPlace k F, g W = HPlace.push (ConstantPreservingAutPowers.pow pi N) W := fun W =>
    (place_push_pow_eq_iterate₅ pi N W).symm
  have hsymm : (ConstantPreservingAutPowers.pow pi N).σ.symm a⁻¹ = a⁻¹ := by
    rw [RingEquiv.symm_apply_eq]; exact hfix.symm
  have hstep : ∀ W : HPlace k F, W.1.valuation a⁻¹ < 1 → (g W).1.valuation a⁻¹ < 1 := by
    intro W hW
    rw [hg, ← map_one (HPlace.push (ConstantPreservingAutPowers.pow pi N) W).1.valuation, HPlace.push_lt_iff, hsymm,
      map_one, map_one]
    exact hW
  have hmem : ∀ m : ℕ, g^[m] V ∈ {W : HPlace k F | W.1.valuation a⁻¹ < 1} := by
    intro m
    induction m with
    | zero => exact hf
    | succ m ih =>
      rw [Function.iterate_succ_apply']
      exact hstep _ ih
  obtain ⟨i, j, hij, heq⟩ :=
    Set.Finite.exists_lt_map_eq_of_forall_mem hmem (hZ k F hF a⁻¹ (inv_ne_zero ha0))
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_lt hij
  have hinj : Function.Injective g^[i] := ((HPlace.push_injective pi).iterate N).iterate i
  have hd : g^[d + 1] V = V := by
    apply hinj
    rw [← Function.iterate_add_apply]
    convert heq.symm using 2
  refine ⟨N * (d + 1), Nat.mul_pos hN (Nat.succ_pos d), ?_⟩
  rw [place_push_pow_eq_iterate₅, Function.iterate_mul]
  exact hd

end O
end PadicSections
