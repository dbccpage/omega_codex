import Gln.AnabelianGeometry.TeichmullerForms.Siegel.Basic
import Gln.AnabelianGeometry.TeichmullerForms.Siegel.Theta.SymplecticForm

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.Forms.Siegel
open Matrix Filter Topology Siegel.Theta

variable {p : ℕ} [Fact p.Prime] {n : Type} [Fintype n] [DecidableEq n]

namespace Approximation
variable {R : Type*} [CommRing R]

section
omit [DecidableEq n]

theorem pairing_smul_left (c : R) (y z : n ⊕ n → R) : pairing (c • y) z = c * pairing y z := by
  simp only [pairing, Finset.mul_sum, Pi.smul_apply, smul_eq_mul]
  exact Finset.sum_congr rfl fun _ _ => by ring

theorem pairing_smul_right (c : R) (y z : n ⊕ n → R) : pairing y (c • z) = c * pairing y z := by
  simp only [pairing_swap y, pairing_smul_left, mul_neg]

theorem pairing_sub_right (x y z : n ⊕ n → R) : pairing x (y - z) = pairing x y - pairing x z := by
  classical
  rw [eq_sub_iff_add_eq, ← pairing_add_right, sub_add_cancel]

theorem two_dvd_splitForm_sub (y z : n ⊕ n → R) : 2 ∣ splitForm (y + (2 : R) • z) - splitForm y := by
  simp only [splitForm, ← Finset.sum_sub_distrib, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  exact Finset.dvd_sum fun i _ =>
    ⟨y (.inl i) * z (.inr i) + z (.inl i) * (y (.inr i) + 2 * z (.inr i)), by ring⟩

theorem two_dvd_of_congr {u : Matrix (n ⊕ n) (n ⊕ n) R} (hu : IsSimilitude 1 u)
    (X : Matrix (n ⊕ n) (n ⊕ n) R) (y : n ⊕ n → R) :
    2 ∣ splitForm ((u + (2 : R) • X) *ᵥ y) - splitForm y := by
  simpa [add_mulVec, smul_mulVec] using (two_dvd_splitForm_sub (u *ᵥ y) (X *ᵥ y)).add (hu.two_dvd y)

end

def transvection (c : R) (v : n ⊕ n → R) : Matrix (n ⊕ n) (n ⊕ n) R :=
  1 + c • vecMulVec v (Sum.elim (fun i => v (.inr i)) fun i => -v (.inl i))

theorem transvection_mulVec (c : R) (v y : n ⊕ n → R) :
    transvection c v *ᵥ y = y + (c * pairing y v) • v := by
  have : Sum.elim (fun i => v (.inr i)) (fun i => -v (.inl i)) ⬝ᵥ y = pairing y v := by
    simp [dotProduct, pairing, mul_comm, ← sub_eq_add_neg]
  simp [transvection, add_mulVec, smul_mulVec, vecMulVec_mulVec, this, mul_smul]

variable (n R) in
def isometries : Submonoid (Matrix (n ⊕ n) (n ⊕ n) R) where
  carrier := {u | ∀ y z, pairing (u *ᵥ y) (u *ᵥ z) = pairing y z}
  one_mem' y z := by simp
  mul_mem' hu hv y z := by rw [← mulVec_mulVec, ← mulVec_mulVec, hu, hv]

theorem transvection_mem (c : R) (v : n ⊕ n → R) : transvection c v ∈ isometries n R := fun y z => by
  simp only [transvection_mulVec, pairing_add_left, pairing_add_right, pairing_smul_left,
    pairing_smul_right, pairing_self, pairing_swap v z]
  ring

variable {H : Submonoid (Matrix (n ⊕ n) (n ⊕ n) R)}

theorem exists_mulVec_eq_of_isUnit (hH : ∀ c v, transvection c v ∈ H) {v w : n ⊕ n → R}
    (h : IsUnit (pairing v w)) :
    ∃ g ∈ H, g *ᵥ v = w ∧ ∀ z, pairing z v = pairing z w → g *ᵥ z = z := by
  obtain ⟨c, hc⟩ := h.exists_left_inv
  refine ⟨_, hH c (w - v), ?_, fun z hz => ?_⟩
  · simp [transvection_mulVec, pairing_sub_right, pairing_self, hc]
  · simp [transvection_mulVec, pairing_sub_right, hz]

theorem exists_mulVec_eq [IsLocalRing R] (hH : ∀ c v, transvection c v ∈ H) {v w s t : n ⊕ n → R}
    (hs : IsUnit (pairing v s)) (ht : IsUnit (pairing w t)) : ∃ g ∈ H, g *ᵥ v = w ∧
      ∀ z, pairing z v = pairing z w → pairing z s = 0 → pairing z t = 0 → g *ᵥ z = z := by
  have add {a b : R} (ha : ¬IsUnit a) (hb : IsUnit b) : IsUnit (a + b) :=
    (IsLocalRing.isUnit_or_isUnit_of_isUnit_add (a := -a) (by simpa using hb)).resolve_left
      (by simpa using ha)
  by_cases h : IsUnit (pairing v w)
  · obtain ⟨g, hg, h₁, h₂⟩ := exists_mulVec_eq_of_isUnit hH h
    exact ⟨g, hg, h₁, fun z hz _ _ => h₂ z hz⟩
  obtain ⟨x, hv, hw, hx⟩ : ∃ x, IsUnit (pairing v x) ∧ IsUnit (pairing w x) ∧
      ∀ z, pairing z s = 0 → pairing z t = 0 → pairing z x = 0 := by
    by_cases h₁ : IsUnit (pairing w s)
    · exact ⟨s, hs, h₁, fun _ h _ => h⟩
    by_cases h₂ : IsUnit (pairing v t)
    · exact ⟨t, h₂, ht, fun _ _ h => h⟩
    refine ⟨s + t, ?_, ?_, fun z h h' => ?_⟩ <;> rw [pairing_add_right]
    exacts [add_comm (pairing v t) _ ▸ add h₂ hs, add h₁ ht, by rw [h, h', add_zero]]
  obtain ⟨g, hg, h₁, h₂⟩ := exists_mulVec_eq_of_isUnit hH (v := v) (w := w + x)
    (by rw [pairing_add_right]; exact add h hv)
  obtain ⟨g', hg', h₃, h₄⟩ := exists_mulVec_eq_of_isUnit hH (v := w + x) (w := w)
    (by simpa [pairing_add_left, pairing_self, pairing_swap x] using hw)
  refine ⟨g' * g, mul_mem hg' hg, by rw [← mulVec_mulVec, h₁, h₃], fun z hz hzs hzt => ?_⟩
  rw [← mulVec_mulVec, h₂, h₄] <;> simp [pairing_add_right, hz, hx z hzs hzt]

theorem isometries_le [IsLocalRing R] (hH : ∀ c v, transvection c v ∈ H) : isometries n R ≤ H := by
  intro u hu
  suffices ∀ S : Finset (n ⊕ n), ∃ g ∈ H ⊓ isometries n R,
      ∀ k ∈ S, g *ᵥ Pi.single k 1 = u *ᵥ Pi.single k 1 by
    obtain ⟨g, hg, h⟩ := this .univ
    exact ext_of_mulVec_single (fun k => h k (Finset.mem_univ k)) ▸ hg.1
  intro S
  induction S using Finset.induction_on with
  | empty => exact ⟨1, one_mem _, by simp⟩
  | insert k S hk ih =>
    obtain ⟨g, hg, h⟩ := ih
    obtain ⟨d, hd⟩ : ∃ d : n ⊕ n → R, ∀ y, pairing y d = y k := by
      rcases k with k | k
      · exact ⟨Pi.single (.inr k) 1, fun y => by simp [pairing, Pi.single_apply]⟩
      · exact ⟨Pi.single (.inl k) (-1), fun y => by simp [pairing, Pi.single_apply]⟩
    obtain ⟨g', hg', h₁, h₂⟩ := exists_mulVec_eq (H := H ⊓ isometries n R)
      (fun c v => ⟨hH c v, transvection_mem c v⟩) (v := g *ᵥ Pi.single k 1)
      (w := u *ᵥ Pi.single k 1) (s := g *ᵥ d) (t := u *ᵥ d) (by rw [hg.2, hd]; simp)
      (by rw [hu, hd]; simp)
    refine ⟨g' * g, mul_mem hg' hg, (Finset.forall_mem_insert ..).2
      ⟨by rw [← mulVec_mulVec, h₁], fun l hl => ?_⟩⟩
    have h0 : pairing (Pi.single l 1) d = 0 := by
      rw [hd, Pi.single_eq_of_ne' (ne_of_mem_of_not_mem hl hk)]
    rw [← mulVec_mulVec, h₂, h l hl]
    · rw [hg.2, h l hl, hu]
    · rw [hg.2, h0]
    · rw [h l hl, hu, h0]

theorem mem_closure_of_transvection_mem {Γ : Submonoid (Matrix (n ⊕ n) (n ⊕ n) ℤ)} {d : ℤ}
    (hd : IsUnit (d : ℤ_[p])) (hΓ : ∀ c v, transvection (d * c) v ∈ Γ)
    {u : Matrix (n ⊕ n) (n ⊕ n) ℤ_[p]} (hu : u ∈ isometries n ℤ_[p]) :
    u ∈ closure ((fun γ : Matrix _ _ ℤ => γ.map (Int.cast : ℤ → ℤ_[p])) '' Γ) := by
  refine isometries_le (H := (Γ.map (Int.castRingHom ℤ_[p]).mapMatrix).topologicalClosure)
    (fun c v => ?_) hu
  obtain ⟨c, rfl⟩ := hd.dvd (a := c)
  have hc : Continuous fun x : ℤ_[p] × (n ⊕ n → ℤ_[p]) => transvection (d * x.1) x.2 := by
    refine continuous_matrix fun i j => ?_
    cases j <;> simp only [transvection, Matrix.add_apply, Matrix.smul_apply, vecMulVec_apply,
      Sum.elim_inl, Sum.elim_inr] <;> fun_prop
  refine map_mem_closure (x := (c, v)) hc (PadicInt.denseRange_intCast.prodMap
    (DenseRange.piMap fun _ => PadicInt.denseRange_intCast) _) ?_
  rintro _ ⟨⟨c, v⟩, rfl⟩
  refine ⟨_, hΓ c v, ?_⟩
  ext i j
  rw [RingHom.mapMatrix_apply, map_apply]
  cases j <;> simp only [transvection, Matrix.add_apply, Matrix.smul_apply] <;>
    simp [vecMulVec_apply, Matrix.one_apply]

omit [DecidableEq n] in
theorem eventually_congr {c : ℤ_[p]} (hc : c ≠ 0) (u : Matrix n n ℤ_[p]) :
    ∀ᶠ u' in 𝓝 u, ∃ X : Matrix n n ℤ_[p], u' = u + c • X := by
  have h (i j : n) : ∀ᶠ u' : Matrix n n ℤ_[p] in 𝓝 u, c ∣ u' i j - u i j := by
    filter_upwards [((continuous_id.matrix_elem i j).tendsto u).eventually
      (eventually_norm_sub_lt _ (norm_pos_iff.2 hc))] with u' h
    refine ⟨⟨((u' i j - u i j : ℤ_[p]) : ℚ_[p]) / c, ?_⟩, Subtype.ext ?_⟩
    · rw [norm_div]
      exact div_le_one_of_le₀ h.le (norm_nonneg _)
    · exact (mul_div_cancel₀ _ (PadicInt.coe_ne_zero.2 hc)).symm
  filter_upwards [eventually_all.2 fun i => eventually_all.2 (h i)] with u' h
  choose X hX using h
  exact ⟨of X, Matrix.ext fun i j => eq_add_of_sub_eq' (hX i j)⟩

end Approximation

open Approximation in
theorem IsSimilitude.exists_int_near {u : Matrix (n ⊕ n) (n ⊕ n) ℤ_[p]} (hu : IsSimilitude 1 u)
    {U : Set (Matrix (n ⊕ n) (n ⊕ n) ℤ_[p])} (hU : U ∈ 𝓝 u) :
    ∃ γ : Matrix (n ⊕ n) (n ⊕ n) ℤ, IsSimilitude 1 γ ∧ γ.map (Int.cast : ℤ → ℤ_[p]) ∈ U := by
  have hu' : u ∈ isometries n ℤ_[p] := fun y z => by simpa using hu.pairing_eq y z
  by_cases h2 : IsUnit ((2 : ℤ) : ℤ_[p])
  · let Γ : Submonoid (Matrix (n ⊕ n) (n ⊕ n) ℤ) :=
      { carrier := {γ | IsSimilitude 1 γ}
        one_mem' := IsSimilitude.one
        mul_mem' := fun h h' => by simpa using IsSimilitude.mul h h' }
    have hΓ (c : ℤ) (v : n ⊕ n → ℤ) : Approximation.transvection (2 * c) v ∈ Γ := by
      refine ⟨fun y z => by simpa using transvection_mem (2 * c) v y z, fun y => ?_⟩
      rw [transvection_mulVec, mul_assoc, mul_smul, Units.val_one, one_mul]
      exact two_dvd_splitForm_sub _ _
    obtain ⟨_, h, γ, hγ, rfl⟩ := mem_closure_iff_nhds.1 (mem_closure_of_transvection_mem h2 hΓ hu') U hU
    exact ⟨γ, hγ, h⟩
  obtain rfl : p = 2 := by
    rw [PadicInt.not_isUnit_iff, PadicInt.norm_int_lt_one_iff_dvd] at h2
    exact (Nat.prime_dvd_prime_iff_eq Fact.out Nat.prime_two).1 (mod_cast h2)
  obtain ⟨_, ⟨h, X, hX⟩, γ, hγ, rfl⟩ := mem_closure_iff_nhds.1
    (mem_closure_of_transvection_mem (d := 1) (by simp) (fun _ v => transvection_mem _ v) hu') _
    (inter_mem hU (Approximation.eventually_congr two_ne_zero u))
  refine ⟨γ, ⟨fun y z => by simpa using hγ y z, fun y => ?_⟩, h⟩
  have := two_dvd_of_congr hu X fun i => y i
  rw [← hX] at this
  refine (PadicInt.pow_p_dvd_int_iff (p := 2) 1 _).1 ?_
  simpa [splitForm, mulVec, dotProduct] using this

end MainClauses.AnabelianReciprocity.Forms.Siegel
