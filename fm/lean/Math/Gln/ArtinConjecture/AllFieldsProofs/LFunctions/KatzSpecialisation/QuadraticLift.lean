import Gln.ArtinConjecture.AllFieldsProofs.LFunctions.KatzSpecialisation.Statement
set_option autoImplicit false

noncomputable section
namespace ArtinAllFieldsLemmas.QuadraticCharacterLift
open ArtinSoluble ArtinSoluble.Z Filter IsLocalRing

variable {p : ℕ} [Fact p.Prime]

theorem eq_one_or_neg_one {u : ℤ_[p]ˣ} (h : u ^ 2 = 1) : u = 1 ∨ u = -1 := by
  have h' : (u : ℤ_[p]) ^ 2 = 1 := by rw [← Units.val_pow_eq_pow_val, h, Units.val_one]
  rcases sq_eq_one_iff.mp h' with h1 | h1
  · exact Or.inl (Units.ext (by simpa using h1))
  · exact Or.inr (Units.ext (by simpa using h1))

variable {W R : Type} [CommRing W] [Algebra ℤ_[p] W] [CommRing R] [IsLocalRing R] [Algebra W R]

theorem two_notMem (hp : p ≠ 2) (hm : (p : R) ∈ maximalIdeal R) : (2 : R) ∉ maximalIdeal R := by
  intro h2
  obtain ⟨k, hk⟩ := (Fact.out : p.Prime).odd_of_ne_two hp
  have e : (1 : R) = (p : R) - (k : R) * 2 := by
    rw [hk]; push_cast; ring
  exact (maximalIdeal R).ne_top_iff_one.mp (maximalIdeal.isMaximal R).ne_top
    (e ▸ sub_mem hm (Ideal.mul_mem_left _ _ h2))

variable (W R) in
def iu (u : ℤ_[p]ˣ) : R := algebraMap W R (algebraMap ℤ_[p] W u)

theorem eq_of_sub_mem (h2 : (2 : R) ∉ maximalIdeal R) {u v : ℤ_[p]ˣ} (hu : u ^ 2 = 1) (hv : v ^ 2 = 1)
    (h : iu W R u - iu W R v ∈ maximalIdeal R) : u = v := by
  rcases eq_one_or_neg_one hu with rfl | rfl <;> rcases eq_one_or_neg_one hv with rfl | rfl
  · rfl
  · refine absurd ?_ h2
    convert h using 1
    simp only [iu, Units.val_neg, Units.val_one, map_neg, map_one]
    ring
  · refine absurd ?_ h2
    convert neg_mem h using 1
    simp only [iu, Units.val_neg, Units.val_one, map_neg, map_one]
    ring
  · rfl

theorem exists_sign (c : R) (h : c ^ 2 - 1 ∈ maximalIdeal R) :
    ∃ u : ℤ_[p]ˣ, u ^ 2 = 1 ∧ c - iu W R u ∈ maximalIdeal R := by
  have e : c ^ 2 - 1 = (c - 1) * (c - -1) := by ring
  rw [e] at h
  rcases (maximalIdeal.isMaximal R).isPrime.mem_or_mem h with h1 | h1
  · exact ⟨1, by simp, by simpa [iu] using h1⟩
  · exact ⟨-1, by simp, by simpa [iu] using h1⟩

theorem eq_of_near (h2 : (2 : R) ∉ maximalIdeal R) {c d : R} {u v : ℤ_[p]ˣ} (hu : u ^ 2 = 1) (hv : v ^ 2 = 1)
    (hc : c - iu W R u ∈ maximalIdeal R) (hd : d - iu W R v ∈ maximalIdeal R) (hcd : c - d ∈ maximalIdeal R) :
    u = v := by
  apply eq_of_sub_mem (W := W) h2 hu hv
  have e : iu W R u - iu W R v = (c - d) - (c - iu W R u) + (d - iu W R v) := by ring
  rw [e]
  exact add_mem (sub_mem hcd hc) hd

theorem eventually_sub_mem {T : Type} [TopologicalSpace T] {h : T → R} (hc : IsCont R h) (t : T) :
    ∀ᶠ t' in nhds t, h t' - h t ∈ maximalIdeal R := by
  obtain ⟨N, -, -, c⟩ := hc
  filter_upwards [c 1 t] with s hs
  rw [pow_one, IsLocalRing.ringJacobson_eq_maximalIdeal] at hs
  exact (Submodule.smul_le.mpr fun r hr x _ => Ideal.mul_mem_right x _ hr :
    maximalIdeal R • N ≤ maximalIdeal R) hs

theorem exists_lift (h2 : (2 : R) ∉ maximalIdeal R) {G : Type} [Group G] [TopologicalSpace G] (χ : G →* Rˣ)
    (hc : IsCont R fun g => (χ g : R)) (hq : ∀ g, (χ g : R) ^ 2 - 1 ∈ maximalIdeal R) :
    ∃ ω : G →ₜ* ℤ_[p]ˣ, (∀ g, ω g ^ 2 = 1) ∧ ∀ g, (χ g : R) - iu W R (ω g) ∈ maximalIdeal R := by
  choose s hs hm using fun g => exists_sign (p := p) (W := W) (χ g : R) (hq g)
  have h1 : s 1 = 1 := by
    apply eq_of_near (W := W) h2 (hs 1) (one_pow 2) (hm 1) (d := 1)
    · simp [iu]
    · simp
  have hmul : ∀ a b, s (a * b) = s a * s b := by
    intro a b
    apply eq_of_near (W := W) h2 (hs (a * b)) (by rw [mul_pow, hs, hs, one_mul]) (hm (a * b))
      (d := (χ (a * b) : R))
    · have e : (χ (a * b) : R) - iu W R (s a * s b) =
          ((χ a : R) - iu W R (s a)) * (χ b : R) + iu W R (s a) * ((χ b : R) - iu W R (s b)) := by
        simp only [iu, map_mul, Units.val_mul]; ring
      rw [e]
      exact add_mem (Ideal.mul_mem_right _ _ (hm a)) (Ideal.mul_mem_left _ _ (hm b))
    · simp
  have hloc : IsLocallyConstant s := by
    rw [IsLocallyConstant.iff_eventually_eq]
    intro t
    filter_upwards [eventually_sub_mem hc t] with t' ht
    exact eq_of_near (W := W) h2 (hs t') (hs t) (hm t') (hm t) ht
  exact ⟨⟨⟨⟨s, h1⟩, hmul⟩, hloc.continuous⟩, hs, hm⟩

end ArtinAllFieldsLemmas.QuadraticCharacterLift

namespace ArtinAllFieldsProofs.C.Spec
open ArtinSoluble ArtinSoluble.Z ArtinAllFieldsLemmas.QuadraticCharacterLift IsLocalRing

theorem omega_holds : ArtinAllFieldsProofs.C.Spec.Omega := by
  unfold ArtinAllFieldsProofs.C.Spec.Omega
  intro p _ hp K S W R _ _ _ _ _ χ hρ hq
  have hm : (p : R) ∈ maximalIdeal R := hρ.p_mem
  have h2 := two_notMem hp hm
  have hc : IsCont R fun g => (χ g : R) := by simpa using hρ.cont () ()
  refine ⟨exists_lift (W := W) h2 χ hc hq, ?_⟩
  intro ω ω' hω hωm hω' hωm'
  refine ⟨?_, DFunLike.ext _ _ fun g => ?_⟩
  · intro w hw g hg
    have e : (χ g : R) = 1 := by
      have := congrFun (congrFun (hρ.unr g ⟨w, hw, hg⟩) ()) ()
      simpa using this
    exact eq_of_near (W := W) h2 (hω g) (one_pow 2) (c := (χ g : R)) (d := 1) (hωm g) (by simp [iu]) (by simp [e])
  · exact eq_of_near (W := W) h2 (hω g) (hω' g) (c := (χ g : R)) (d := (χ g : R)) (hωm g) (hωm' g) (by simp)

end ArtinAllFieldsProofs.C.Spec
