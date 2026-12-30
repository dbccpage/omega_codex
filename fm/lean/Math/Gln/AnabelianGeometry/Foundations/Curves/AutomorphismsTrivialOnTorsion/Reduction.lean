import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.TowerRigidity.LayerReduction
import Gln.AnabelianGeometry.Foundations.Ordinarity.Frobenius.ModelPowers

noncomputable section

namespace PadicSections.G

open B

def GenRigOneHyp (K F : Type) [Field K] [Field F] [Algebra K F] (p l : ℕ) (g : ℤ)
    (s : ConstantPreservingAut₃ K F) : Prop :=
  IsAlgClosed K ∧ B.IsFunField K F ∧ p.Prime ∧ CharP K p ∧ l.Prime ∧ l ≠ p ∧ UltralimitFunctionField.PicAll ∧
    2 ≤ g ∧ IsGenus K F g ∧ (∀ c : K, s.σ (algebraMap K F c) = algebraMap K F c) ∧
    GenRigPicTriv K F l s

def AutPreservesCanonicalClass : Prop :=
  ∀ (K F : Type) [Field K] [Field F] [Algebra K F] (p l : ℕ) (g : ℤ) (s : ConstantPreservingAut₃ K F),
    GenRigOneHyp K F p l g s →
    ∃ W : HDiv K F,
      (∀ D : HDiv K F,
        (Module.finrank K (LSp D) : ℤ) - Module.finrank K (LSp (W - D)) = HDiv.deg D + 1 - g) ∧
      HDiv.push s W - W ∈ Prin K F

def AutFiniteOrderOfCanonicalClass : Prop :=
  ∀ (K F : Type) [Field K] [Field F] [Algebra K F] (p l : ℕ) (g : ℤ) (s : ConstantPreservingAut₃ K F),
    GenRigOneHyp K F p l g s →
    (∃ W : HDiv K F,
      (∀ D : HDiv K F,
        (Module.finrank K (LSp D) : ℤ) - Module.finrank K (LSp (W - D)) = HDiv.deg D + 1 - g) ∧
      HDiv.push s W - W ∈ Prin K F) →
    ∃ n : ℕ, 0 < n ∧ ∀ x : F, (O.ConstantPreservingAutPowers.pow s n).σ x = x

def TorsionTrivialPrimeOrderAutIsOne : Prop :=
  ∀ (K F : Type) [Field K] [Field F] [Algebra K F] (p l : ℕ) (g : ℤ) (s : ConstantPreservingAut₃ K F),
    GenRigOneHyp K F p l g s →
    ∀ r : ℕ, r.Prime → (∀ x : F, (O.ConstantPreservingAutPowers.pow s r).σ x = x) → ∀ x : F, s.σ x = x

theorem genRigOneGlue_pow_apply {K F : Type} [Field K] [Field F] [Algebra K F] (s : ConstantPreservingAut₃ K F)
    (n : ℕ) (x : F) : (O.ConstantPreservingAutPowers.pow s n).σ x = (s.σ)^[n] x := by
  induction n with
  | zero => rfl
  | succ n ih => rw [O.ConstantPreservingAutPowers.pow_succ_apply, ih, Function.iterate_succ_apply']

theorem genRigOneGlue_pushPlace_pow {K F : Type} [Field K] [Field F] [Algebra K F]
    (s : ConstantPreservingAut₃ K F) (n : ℕ) (V : HPlace K F) :
    HPlace.push (O.ConstantPreservingAutPowers.pow s n) V = (HPlace.push s)^[n] V := by
  induction n with
  | zero => exact O.ConstantPreservingAutPowers.push_one V
  | succ n ih =>
    change HPlace.push (O.ConstantPreservingAutPowers.mul s (O.ConstantPreservingAutPowers.pow s n)) V = _
    rw [O.ConstantPreservingAutPowers.push_mul, ih, Function.iterate_succ_apply']

theorem genRigOneGlue_push_pow {K F : Type} [Field K] [Field F] [Algebra K F]
    (s : ConstantPreservingAut₃ K F) (n : ℕ) (D : HDiv K F) :
    HDiv.push (O.ConstantPreservingAutPowers.pow s n) D = (HDiv.push s)^[n] D := by
  induction n generalizing D with
  | zero =>
    simp only [HDiv.push, Finsupp.mapDomain.addMonoidHom_apply, Function.iterate_zero, id]
    have : HPlace.push (O.ConstantPreservingAutPowers.pow s 0) = id := funext fun V => O.ConstantPreservingAutPowers.push_one V
    rw [this, Finsupp.mapDomain_id]
  | succ n ih =>
    rw [Function.iterate_succ_apply', ← ih]
    simp only [HDiv.push, Finsupp.mapDomain.addMonoidHom_apply]
    rw [← Finsupp.mapDomain_comp]
    congr 1

theorem push_iterate_sub_mem_prin {K F : Type} [Field K] [Field F] [Algebra K F]
    (s : ConstantPreservingAut₃ K F) (D : HDiv K F) (hD : HDiv.push s D - D ∈ Prin K F) (n : ℕ) :
    (HDiv.push s)^[n] D - D ∈ Prin K F := by
  induction n with
  | zero => simp
  | succ n ih =>
    have e : (HDiv.push s)^[n + 1] D - D =
        (HDiv.push s)^[n] (HDiv.push s D - D) + ((HDiv.push s)^[n] D - D) := by
      rw [Function.iterate_succ_apply]
      have : (HDiv.push s)^[n] (HDiv.push s D - D) =
          (HDiv.push s)^[n] (HDiv.push s D) - (HDiv.push s)^[n] D := by
        rw [← genRigOneGlue_push_pow, ← genRigOneGlue_push_pow, ← genRigOneGlue_push_pow,
          map_sub]
      rw [this]; abel
    rw [e]
    refine (Prin K F).add_mem ?_ ih
    rw [← genRigOneGlue_push_pow]
    exact push_mem_Prin _ hD

theorem genRigOneGlue_hyp_pow {K F : Type} [Field K] [Field F] [Algebra K F] {p l : ℕ} {g : ℤ}
    {s : ConstantPreservingAut₃ K F} (h : GenRigOneHyp K F p l g s) (m : ℕ) :
    GenRigOneHyp K F p l g (O.ConstantPreservingAutPowers.pow s m) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩ := h
  refine ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, fun c => O.ConstantPreservingAutPowers.pow_fix s _ (h10 c) m, ?_⟩
  intro n D hD0 hD
  rw [genRigOneGlue_push_pow]
  exact push_iterate_sub_mem_prin s D (h11 n D hD0 hD) m

theorem genRigOneGlue_ord (h3 : TorsionTrivialPrimeOrderAutIsOne) :
    ∀ (n : ℕ) (K F : Type) [Field K] [Field F] [Algebra K F] (p l : ℕ) (g : ℤ) (s : ConstantPreservingAut₃ K F),
      GenRigOneHyp K F p l g s → 0 < n → (∀ x : F, (O.ConstantPreservingAutPowers.pow s n).σ x = x) →
      ∀ x : F, s.σ x = x := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro K F _ _ _ p l g s hs hn hpow
    by_cases h1 : n = 1
    · subst h1
      intro x
      have := hpow x
      rwa [genRigOneGlue_pow_apply, Function.iterate_one] at this
    · obtain ⟨r, hr, hrn⟩ := Nat.exists_prime_and_dvd h1
      obtain ⟨m, rfl⟩ := hrn
      have hm : 0 < m := Nat.pos_of_ne_zero (by rintro rfl; simp at hn)
      have e : ⇑(O.ConstantPreservingAutPowers.pow s m).σ = (⇑s.σ)^[m] := funext (genRigOneGlue_pow_apply s m)
      have ht := h3 K F p l g (O.ConstantPreservingAutPowers.pow s m) (genRigOneGlue_hyp_pow hs m) r hr (by
        intro x
        rw [genRigOneGlue_pow_apply, e, ← Function.iterate_mul, mul_comm]
        have := hpow x
        rwa [genRigOneGlue_pow_apply] at this)
      have hm' : m < r * m := by nlinarith [hr.two_le]
      exact ih m hm' K F p l g s hs hm (fun x => ht x)

theorem genRigOne_of (h1 : AutPreservesCanonicalClass) (h2 : AutFiniteOrderOfCanonicalClass) (h3 : TorsionTrivialPrimeOrderAutIsOne) :
    AutTrivialOnTorsionIsOne := by
  intro K F _ _ _ hK hF p l hp hc hl hlp hPic g hg hgen s hs hT
  have hs' : GenRigOneHyp K F p l g s := ⟨hK, hF, hp, hc, hl, hlp, hPic, hg, hgen, hs, hT⟩
  obtain ⟨n, hn, hpow⟩ := h2 K F p l g s hs' (h1 K F p l g s hs')
  exact genRigOneGlue_ord h3 n K F p l g s hs' hn hpow

end PadicSections.G
