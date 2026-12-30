import Mathlib

noncomputable section
open Classical

namespace PadicSections.G.FunctionFieldLanglands.LocalGeneratorPullback

theorem pullback {A : Type} [CommRing A] [IsDomain A] [IsNoetherianRing A] (m : Ideal A) [hm : m.IsPrime]
    (P : Ideal A) [hP : P.IsPrime] (hPm : P ≤ m) (b : Localization.AtPrime m)
    (hb : P.map (algebraMap A (Localization.AtPrime m)) = Ideal.span {b}) :
    ∃ b0 ∈ P, ∃ s ∉ m, ∀ y ∈ P, b0 ∣ s * y := by
  let T := Localization.AtPrime m
  have hdisj : Disjoint (m.primeCompl : Set A) (P : Set A) := by
    rw [Set.disjoint_left]
    intro a ha haP
    exact ha (hPm haP)
  have hbmem : b ∈ P.map (algebraMap A T) := by rw [hb]; exact Ideal.subset_span rfl
  obtain ⟨b0, u0, hbe⟩ := IsLocalization.exists_mk'_eq m.primeCompl b
  subst hbe
  have hb0 : b0 ∈ P := by
    rw [IsLocalization.mk'_mem_iff] at hbmem
    rw [← IsLocalization.under_map_of_isPrime_disjoint m.primeCompl T hP hdisj]
    exact hbmem
  have key : ∀ y ∈ P, ∃ s ∉ m, b0 ∣ s * y := by
    intro y hy
    have hy' : algebraMap A T y ∈ Ideal.span {IsLocalization.mk' T b0 u0} := by
      rw [← hb]; exact Ideal.mem_map_of_mem _ hy
    obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.1 hy'
    obtain ⟨a, v, hce⟩ := IsLocalization.exists_mk'_eq m.primeCompl c
    subst hce
    rw [← IsLocalization.mk'_mul, IsLocalization.mk'_eq_iff_eq_mul, ← map_mul] at hc
    obtain ⟨w, hw⟩ := (IsLocalization.eq_iff_exists m.primeCompl T).1 hc
    have hw0 : (w : A) ≠ 0 := fun h => w.2 (h ▸ m.zero_mem)
    have h1 : (v * u0 : A) * y = a * b0 := by
      have := mul_left_cancel₀ hw0 hw
      simp only [Submonoid.coe_mul] at this
      linear_combination -this
    refine ⟨(v : A) * u0, ?_, ⟨a, by rw [h1, mul_comm]⟩⟩
    exact (Submonoid.mul_mem _ v.2 u0.2)
  choose sf hsf hdiv using key
  obtain ⟨S, hS⟩ := (IsNoetherian.noetherian P : P.FG)
  have hSP : ∀ p ∈ S, p ∈ P := fun p hp => by rw [← hS]; exact Submodule.subset_span hp
  let s : A := ∏ p ∈ S.attach, sf p.1 (hSP p.1 p.2)
  have hs : s ∉ m := by
    have : s ∈ m.primeCompl := Submonoid.prod_mem _ (fun p _ => hsf _ _)
    exact this
  refine ⟨b0, hb0, s, hs, fun y hy => ?_⟩
  rw [← hS] at hy
  induction hy using Submodule.span_induction with
  | mem p hp =>
    have hpP : p ∈ P := hSP p hp
    have : s = sf p hpP * ∏ q ∈ S.attach.erase ⟨p, hp⟩, sf q.1 (hSP q.1 q.2) :=
      (Finset.mul_prod_erase S.attach (fun q : S => sf q.1 (hSP q.1 q.2)) (Finset.mem_attach _ ⟨p, hp⟩)).symm
    rw [this, mul_comm (sf p hpP), mul_assoc]
    exact Dvd.dvd.mul_left (hdiv p hpP) _
  | zero => rw [mul_zero]; exact dvd_zero _
  | add x y _ _ hx hy => rw [mul_add]; exact dvd_add hx hy
  | smul r x _ hx =>
    rw [smul_eq_mul, mul_left_comm]; exact Dvd.dvd.mul_left hx _

end PadicSections.G.FunctionFieldLanglands.LocalGeneratorPullback
