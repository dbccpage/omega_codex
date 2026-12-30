import Gln.AutomorphicForms.GeneralLinear.ProductsFromTransfers.FiniteFibres
import Gln.AutomorphicForms.GeneralLinear.WeakTransferTowers.EulerProducts

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Set
open scoped Classical

noncomputable section
namespace GeneralLinearForms.Proofs₂.TransferAdjunction
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.IsobaricUniqueness GeneralLinearForms.WhittakerExponentBound GeneralLinearForms.ProductsFromTransfers

theorem enum {α : Type*} (m : Multiset α) : ∃ (n : ℕ) (c : Fin n → α), m = Finset.univ.val.map c := by
  refine ⟨m.toList.length, m.toList.get, ?_⟩
  rw [Fin.univ_val_map, List.ofFn_get, Multiset.coe_toList]

theorem bind_enum {α : Type*} {n : ℕ} (c : Fin n → α) (f : α → Multiset ℂ) :
    (Finset.univ.val.map c).bind f = ∑ j, f (c j) := by
  rw [Multiset.bind, Multiset.map_map]; rfl

theorem sum_hom {n : ℕ} (F : Multiset ℂ → Multiset ℂ) (h0 : F 0 = 0) (ha : ∀ a b, F (a + b) = F a + F b)
    (A : Fin n → Multiset ℂ) : F (∑ j, A j) = ∑ j, F (A j) :=
  map_sum (⟨⟨F, h0⟩, ha⟩ : Multiset ℂ →+ Multiset ℂ) A Finset.univ

theorem multisetTensor_sum_left {n : ℕ} (A : Fin n → Multiset ℂ) (X : Multiset ℂ) : ten (∑ j, A j) X = ∑ j, ten (A j) X :=
  sum_hom (fun a => ten a X) (by simp [ten]) (by intro a b; simp [ten, Multiset.add_bind]) A

theorem multisetTensor_sum_right₂ {n : ℕ} (A : Fin n → Multiset ℂ) (X : Multiset ℂ) : ten X (∑ j, A j) = ∑ j, ten X (A j) :=
  sum_hom (fun a => ten X a) (by simp [ten]) (by intro a b; simp [ten, Multiset.bind_add]) A

theorem map_sum' {n : ℕ} (A : Fin n → Multiset ℂ) (g : ℂ → ℂ) : (∑ j, A j).map g = ∑ j, (A j).map g :=
  sum_hom (fun a => a.map g) (by simp) (by intro a b; simp) A

theorem multisetTensor_map_mul_right (a b : Multiset ℂ) (t : ℂ) : ten a (b.map (· * t)) = (ten a b).map (· * t) := by
  simp [ten, Multiset.map_bind, Multiset.map_map, mul_assoc]

theorem unshifted_family_eq_multisetTensor_eval {K : Type} [Field K] [NumberField K] {n : ℕ} (c : Fin n → ℝ × Sys K) (h0 : ∀ j, (c j).1 = 0) (w : Pl K) (X : Multiset ℂ) :
    ∑ j, (ten ((c j).2 w) X).map (· * ((q w ^ (0 : ℝ) : ℝ) : ℂ)) = ten (ev (Finset.univ.val.map c) w) X := by
  rw [ev, bind_enum, multisetTensor_sum_left]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp [h0 j]

theorem tensor_inv_shifted_family_eq {k : Type} [Field k] [NumberField k] {n : ℕ} (c : Fin n → ℝ × Sys k) (v : Pl k) (hq : 0 ≤ q v) (X : Multiset ℂ) :
    ∑ j, (ten X (((c j).2 v).map (·⁻¹))).map (· * ((q v ^ (-(c j).1) : ℝ) : ℂ)) = ten X ((ev (Finset.univ.val.map c) v).map (·⁻¹)) := by
  rw [ev, bind_enum, map_sum', multisetTensor_sum_right₂]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← multisetTensor_map_mul_right, Multiset.map_map, Multiset.map_map]
  congr 1
  refine Multiset.map_congr rfl fun z _ => ?_
  simp [Real.rpow_neg hq, mul_comm]

end GeneralLinearForms.Proofs₂.TransferAdjunction
