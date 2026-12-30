import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.TorsionFaithful.Statement
import Gln.AnabelianGeometry.Foundations.Curves.TorsionFaithful.CommutingAutomorphisms
import Gln.AnabelianGeometry.Foundations.Curves.TorsionFaithful.FrobeniusPowerCommutes
import Gln.AnabelianGeometry.Foundations.Curves.TorsionFaithful.FrobeniusFixedFinite
import Gln.AnabelianGeometry.Foundations.Curves.Curves.PicardTorsionFiniteField.Model
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.Curves.BasicProperties
import Gln.AnabelianGeometry.Foundations.Ordinarity.Frobenius.PlacesFixedByPower
import Gln.AnabelianGeometry.Foundations.Ordinarity.Torsion.DegreeZeroClassesTorsion

namespace PadicSections
namespace G

open PadicSections.B PadicSections.O

section
variable {k F : Type} [Field k] [Field F] [Algebra k F]

theorem constantPreservingAut_pow_mul_apply (r : ConstantPreservingAut₃ k F) (a n : ℕ) (y : F) :
    (ConstantPreservingAutPowers.pow r (a * n)).σ y = (ConstantPreservingAutPowers.pow (ConstantPreservingAutPowers.pow r a) n).σ y := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Nat.mul_succ, Nat.add_comm, autPow_add_apply, ih, ConstantPreservingAutPowers.pow_succ_apply]

theorem exists_place_push_pow_eq_self (s ρ : ConstantPreservingAut₃ k F) (hc : ∀ y, ρ.σ (s.σ y) = s.σ (ρ.σ y))
    (hS : {V : HPlace k F | HPlace.push ρ V = V}.Finite) (V : HPlace k F)
    (hV : HPlace.push ρ V = V) : ∃ e : ℕ, 0 < e ∧ HPlace.push (ConstantPreservingAutPowers.pow s e) V = V := by
  let f : ℕ → HPlace k F := fun j => HPlace.push (ConstantPreservingAutPowers.pow s j) V
  have hmem : ∀ j, f j ∈ {V : HPlace k F | HPlace.push ρ V = V} := by
    intro j
    induction j with
    | zero =>
      show HPlace.push ρ (HPlace.push ConstantPreservingAutPowers.one V) = HPlace.push ConstantPreservingAutPowers.one V
      rw [ConstantPreservingAutPowers.push_one]; exact hV
    | succ j ih =>
      simp only [Set.mem_ofPred_eq] at ih ⊢
      change HPlace.push ρ (HPlace.push (ConstantPreservingAutPowers.mul s (ConstantPreservingAutPowers.pow s j)) V) =
        HPlace.push (ConstantPreservingAutPowers.mul s (ConstantPreservingAutPowers.pow s j)) V
      rw [ConstantPreservingAutPowers.push_mul, place_push_comm_of_comm s ρ hc]
      exact congrArg (HPlace.push s) ih
  obtain ⟨i, j, hij, he⟩ := hS.exists_lt_map_eq_of_forall_mem hmem
  refine ⟨j - i, Nat.sub_pos_of_lt hij, ?_⟩
  apply place_push_injective (ConstantPreservingAutPowers.pow s i)
  rw [← place_push_pow_add, Nat.add_sub_cancel' hij.le]
  exact he.symm

end

theorem autPowerFixesManyPlaces_holds : AutPowerFixesManyPlaces := by
  intro k F _ _ _ _ g hk hF _ s hs
  classical
  obtain ⟨p, hp, hc, ⟨m⟩⟩ := PadicSections.K.existsFiniteFieldModel_holds k F hk hF
  have := hc
  have : Fact p.Prime := ⟨hp⟩
  have hkx := PadicSections.K.exists_pow_prime_pow_eq_self_of_isIntegral₂ p k hk
  obtain ⟨t, ht, hcomm⟩ := exists_frobenius_pow_comm_aut hp hkx hF m s hs
  have : Infinite (HPlace k F) := (PadicSections.V.CBaseT_base k F hF).2.2.2.2.1
  obtain ⟨P, hPc⟩ := Infinite.exists_subset_card_eq (HPlace k F) (2 * g + 3).toNat
  have hfix : ∀ V : HPlace k F, ∃ n : ℕ, 0 < n ∧ HPlace.push (ConstantPreservingAutPowers.pow m.pi n) V = V :=
    placeFixedByFrobeniusPow_of_zerosFinite p nonzeroFunctionZerosFinite_holds k F hp hkx hF m.s m.pi m.s_pos m.const m.gen
  choose nV hnV hV using hfix
  set N : ℕ := ∏ V ∈ P, nV V with hN
  have hNpos : 0 < N := Finset.prod_pos fun V _ => hnV V
  have hM : 0 < t * N := Nat.mul_pos ht hNpos
  have hρP : ∀ V ∈ P, HPlace.push (ConstantPreservingAutPowers.pow m.pi (t * N)) V = V := by
    intro V hVP
    obtain ⟨c, hc'⟩ := Finset.dvd_prod_of_mem nV hVP
    rw [← hN] at hc'
    have e : t * N = nV V * (t * c) := by rw [hc']; ring
    rw [e]
    exact place_push_pow_mul_eq_self m.pi (nV V) V (hV V) (t * c)
  have hρc : ∀ y, (ConstantPreservingAutPowers.pow m.pi (t * N)).σ (s.σ y) = s.σ ((ConstantPreservingAutPowers.pow m.pi (t * N)).σ y) := by
    intro y
    rw [constantPreservingAut_pow_mul_apply, constantPreservingAut_pow_mul_apply]
    exact aut_pow_comm_of_comm s (ConstantPreservingAutPowers.pow m.pi t) hcomm N y
  have hS : {V : HPlace k F | HPlace.push (ConstantPreservingAutPowers.pow m.pi (t * N)) V = V}.Finite :=
    finite_frobenius_fixed_places hp hF (m.pow (t * N) hM)
  have horb : ∀ V : HPlace k F, HPlace.push (ConstantPreservingAutPowers.pow m.pi (t * N)) V = V →
      ∃ e : ℕ, 0 < e ∧ HPlace.push (ConstantPreservingAutPowers.pow s e) V = V :=
    exists_place_push_pow_eq_self s _ hρc hS
  choose! eV heV hVe using horb
  refine ⟨∏ V ∈ P, eV V, Finset.prod_pos fun V hVP => heV V (hρP V hVP), P, ?_, ?_⟩
  · rw [hPc]; exact Int.self_le_toNat _
  · intro V hVP
    rw [aut_pow_eq_constantPreservingAut_pow]
    obtain ⟨c, hc'⟩ := Finset.dvd_prod_of_mem eV hVP
    rw [hc']
    exact place_push_pow_mul_eq_self s (eV V) V (hVe V (hρP V hVP)) c

end G
end PadicSections
