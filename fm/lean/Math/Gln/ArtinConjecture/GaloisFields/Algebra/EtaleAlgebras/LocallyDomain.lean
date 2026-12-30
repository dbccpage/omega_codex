import Gln.ArtinConjecture.GaloisFields.Statements.FamilyThroughBasePoint.RankComparison
import Mathlib.RingTheory.Smooth.IntegralClosure
import Mathlib.RingTheory.Etale.Field

set_option autoImplicit false

open TensorProduct

namespace ArtinGaloisProofs.f6_63uni

theorem exists_away_isDomain {A' : Type*} [CommRing A'] {I : Type*} [Finite I] {F : I → Type*}
    [∀ i, Field (F i)] (f : A' →+* Π i, F i) (hf : Function.Injective f)
    (hint : ∀ x : Π i, F i, x * x = x → ∃ a, f a = x) (p : Ideal A') [p.IsPrime] :
    ∃ h : A', h ∉ p ∧ IsDomain (Localization.Away h) := by
  classical
  cases nonempty_fintype I
  have hid : ∀ i, ∃ a, f a = Pi.single i 1 := fun i => hint _ (by
    rw [← Pi.single_mul, one_mul])
  choose a ha using hid
  have hsum : ∑ i, a i = 1 := hf (by
    rw [map_sum, map_one]
    simp only [ha]
    exact Finset.univ_sum_single (1 : Π i, F i))
  obtain ⟨m, hm⟩ : ∃ m, a m ∉ p := by
    by_contra hc
    push Not at hc
    exact Ideal.IsPrime.one_notMem ‹_› (hsum ▸ p.sum_mem fun i _ => hc i)
  have hidem : IsIdempotentElem (a m) := hf (by
    rw [map_mul, ha, ← Pi.single_mul, one_mul])
  have key : ∀ x : A', f x m = 0 → a m * x = 0 := fun x hx => hf (by
    rw [map_mul, ha, map_zero]
    funext i
    by_cases hi : i = m
    · subst hi; simp [hx]
    · simp [hi])
  have hzero : ∀ x : A', algebraMap A' (Localization.Away (a m)) x = 0 → f x m = 0 := by
    intro x hx
    obtain ⟨⟨c, n, rfl⟩, hc⟩ := (IsLocalization.map_eq_zero_iff (Submonoid.powers (a m)) _ _).mp hx
    simpa [ha] using congrArg (fun z => f z m) hc
  have hzero' : ∀ x : A', f x m = 0 → algebraMap A' (Localization.Away (a m)) x = 0 := fun x hx =>
    (IsLocalization.map_eq_zero_iff (Submonoid.powers (a m)) _ _).mpr
      ⟨⟨a m, Submonoid.mem_powers _⟩, key x hx⟩
  have : Nontrivial (Localization.Away (a m)) := ⟨1, 0, fun h10 => by
    have := hzero 1 (by rw [map_one, h10])
    simp at this⟩
  refine ⟨a m, hm, ?_⟩
  have : NoZeroDivisors (Localization.Away (a m)) := ⟨fun {u v} huv => by
    obtain ⟨⟨x, s⟩, hx⟩ := IsLocalization.surj (Submonoid.powers (a m)) u
    obtain ⟨⟨y, t⟩, hy⟩ := IsLocalization.surj (Submonoid.powers (a m)) v
    simp only at hx hy
    have hxy : algebraMap A' (Localization.Away (a m)) (x * y) = 0 := by
      rw [map_mul, ← hx, ← hy, mul_mul_mul_comm, huv, zero_mul]
    have := hzero _ hxy
    rw [map_mul, Pi.mul_apply, mul_eq_zero] at this
    rcases this with h0 | h0
    · left
      exact (IsLocalization.map_units _ s).mul_left_eq_zero.mp (hx.trans (hzero' x h0))
    · right
      exact (IsLocalization.map_units _ t).mul_left_eq_zero.mp (hy.trans (hzero' y h0))⟩
  exact NoZeroDivisors.to_isDomain _

end ArtinGaloisProofs.f6_63uni

theorem ArtinGalois.Fam.etaleOverNormalUnibranch_holds : ArtinGalois.Fam.EtaleOverNormalUnibranch := by
  unfold ArtinGalois.Fam.EtaleOverNormalUnibranch
  intro A A' _ _ _ _ _ _ _ p _
  let K := FractionRing A
  let L := A' ⊗[A] K
  have : Algebra.Etale K (K ⊗[A] A') := inferInstance
  obtain ⟨I, _, F, hF, hKF, e, -⟩ := (Algebra.Etale.iff_exists_algEquiv_prod K (K ⊗[A] A')).mp this
  let c : L ≃+* Π i, F i :=
    (Algebra.TensorProduct.comm A A' K).toRingEquiv.trans e.toRingEquiv
  let ι : A' →+* L := algebraMap A' L
  have hinj : Function.Injective ι :=
    Algebra.TensorProduct.includeLeft_injective (R := A) (S := A) (A := A') (B := K)
      (IsFractionRing.injective A K)
  refine ArtinGaloisProofs.f6_63uni.exists_away_isDomain (c.toRingHom.comp ι) (c.injective.comp hinj) ?_ p
  intro x hx
  obtain ⟨y, rfl⟩ := c.surjective x
  have hy : y * y = y := c.injective (by rw [map_mul, hx])
  have : Nontrivial A' := ⟨1, 0, fun h => Ideal.IsPrime.one_notMem ‹p.IsPrime› (h ▸ p.zero_mem)⟩
  have hyint : IsIntegral A' y := by
    refine ⟨Polynomial.X * Polynomial.X - Polynomial.X, ?_, ?_⟩
    · rw [← sq]
      exact (Polynomial.monic_X_pow 2).sub_of_left (by rw [Polynomial.degree_X, Polynomial.degree_X_pow]; norm_num)
    · simp [hy]
  obtain ⟨z, hz⟩ := (TensorProduct.toIntegralClosure_bijective_of_smooth (R := A) (S := A')
    (B := K)).2 ⟨y, hyint⟩
  have hz' : Algebra.TensorProduct.map (AlgHom.id A' A') (integralClosure A K).val z = y :=
    congrArg Subtype.val hz
  suffices ∃ b, ι b = y by
    obtain ⟨b, hb⟩ := this
    exact ⟨b, by simp [hb]⟩
  subst hz'
  clear hz hyint hy hx
  induction z with
  | zero => exact ⟨0, by simp⟩
  | add u v hu hv =>
    obtain ⟨b, hb⟩ := hu
    obtain ⟨b', hb'⟩ := hv
    exact ⟨b + b', by rw [map_add, map_add, hb, hb']⟩
  | tmul u v =>
    obtain ⟨r, hr⟩ := IsIntegrallyClosed.isIntegral_iff.mp v.2
    refine ⟨r • u, ?_⟩
    show (r • u) ⊗ₜ[A] (1 : K) = u ⊗ₜ[A] (v : K)
    rw [smul_tmul, ← Algebra.algebraMap_eq_smul_one, hr]
