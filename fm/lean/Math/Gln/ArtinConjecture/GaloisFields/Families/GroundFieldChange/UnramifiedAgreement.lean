import Mathlib
set_option autoImplicit false
noncomputable section
namespace ArtinGaloisProofs.FamilyBaseChangeExistence

theorem agree_mod {S A T K : Type} [CommRing S] [CommRing A] [CommRing T] [Field K] [Algebra S A]
    (a : A) [Algebra.FormallyUnramified S (Localization.Away a)] (f g : A →+* T)
    (hS : ∀ s, f (algebraMap S A s) = g (algebraMap S A s)) (x : T →+* K) (hx : ∀ b, x (f b) = x (g b))
    (ha : x (f a) ≠ 0) (n : ℕ) (b : A) :
    letI := RingHom.ker_isPrime x
    algebraMap T (Localization.AtPrime (RingHom.ker x)) (f b) -
      algebraMap T (Localization.AtPrime (RingHom.ker x)) (g b) ∈
      IsLocalRing.maximalIdeal (Localization.AtPrime (RingHom.ker x)) ^ n := by
  have := RingHom.ker_isPrime x
  set P := RingHom.ker x
  set Tp := Localization.AtPrime P
  set ι := algebraMap T Tp
  set m := IsLocalRing.maximalIdeal Tp
  set π := Ideal.Quotient.mk (m ^ n)
  letI : Algebra S (Tp ⧸ m ^ n) := ((π.comp ι).comp (g.comp (algebraMap S A))).toAlgebra
  have unit : ∀ h : A →+* T, x (h a) ≠ 0 → IsUnit ((π.comp ι).comp h a) := by
    intro h hh
    have : h a ∈ P.primeCompl := fun hm => hh (RingHom.mem_ker.1 hm)
    exact (IsLocalization.map_units Tp (⟨h a, this⟩ : P.primeCompl)).map π
  have hga : x (g a) ≠ 0 := by rw [← hx]; exact ha
  let F : Localization.Away a →ₐ[S] Tp ⧸ m ^ n :=
    { IsLocalization.Away.lift a (unit f ha) with
      commutes' := fun s => by
        show IsLocalization.Away.lift a (unit f ha) (algebraMap S (Localization.Away a) s) = _
        rw [IsScalarTower.algebraMap_apply S A (Localization.Away a), IsLocalization.Away.lift_eq]
        show π (ι (f (algebraMap S A s))) = π (ι (g (algebraMap S A s)))
        rw [hS] }
  let G : Localization.Away a →ₐ[S] Tp ⧸ m ^ n :=
    { IsLocalization.Away.lift a (unit g hga) with
      commutes' := fun s => by
        show IsLocalization.Away.lift a (unit g hga) (algebraMap S (Localization.Away a) s) = _
        rw [IsScalarTower.algebraMap_apply S A (Localization.Away a), IsLocalization.Away.lift_eq]
        rfl }
  set I := m.map π
  have hI : IsNilpotent I := ⟨n, by rw [Ideal.zero_eq_bot, ← Ideal.map_pow, Ideal.map_quotient_self]⟩
  have hFG : F = G := by
    refine Algebra.FormallyUnramified.ext I hI fun z => ?_
    have e : (Ideal.Quotient.mk I).comp (F : Localization.Away a →+* Tp ⧸ m ^ n) =
        (Ideal.Quotient.mk I).comp (G : Localization.Away a →+* Tp ⧸ m ^ n) := by
      refine IsLocalization.ringHom_ext (Submonoid.powers a) (RingHom.ext fun y => ?_)
      simp only [RingHom.comp_apply]
      show Ideal.Quotient.mk I (IsLocalization.Away.lift a (unit f ha) (algebraMap A _ y)) =
        Ideal.Quotient.mk I (IsLocalization.Away.lift a (unit g hga) (algebraMap A _ y))
      rw [IsLocalization.Away.lift_eq, IsLocalization.Away.lift_eq, Ideal.Quotient.eq]
      simp only [RingHom.comp_apply, ← map_sub]
      refine Ideal.mem_map_of_mem _ ?_
      show algebraMap T Tp (f y - g y) ∈ IsLocalRing.maximalIdeal Tp
      rw [IsLocalization.AtPrime.to_map_mem_maximal_iff Tp P, RingHom.mem_ker, map_sub, hx, sub_self]
    exact RingHom.congr_fun e z
  have := congrArg (fun F : Localization.Away a →ₐ[S] Tp ⧸ m ^ n => F (algebraMap A _ b)) hFG
  simp only [F, G] at this
  change IsLocalization.Away.lift a (unit f ha) (algebraMap A _ b) =
    IsLocalization.Away.lift a (unit g hga) (algebraMap A _ b) at this
  rw [IsLocalization.Away.lift_eq, IsLocalization.Away.lift_eq] at this
  exact Ideal.Quotient.eq.1 this

theorem agree {S A T K : Type} [CommRing S] [CommRing A] [CommRing T] [IsDomain T] [IsNoetherianRing T] [Field K]
    [Algebra S A] (a : A) [Algebra.FormallyUnramified S (Localization.Away a)] (f g : A →+* T)
    (hS : ∀ s, f (algebraMap S A s) = g (algebraMap S A s)) (x : T →+* K) (hx : ∀ b, x (f b) = x (g b))
    (ha : x (f a) ≠ 0) : f = g := by
  have := RingHom.ker_isPrime x
  set P := RingHom.ker x
  set Tp := Localization.AtPrime P
  have : IsNoetherianRing Tp := IsLocalization.isNoetherianRing P.primeCompl Tp inferInstance
  refine RingHom.ext fun b => IsLocalization.injective Tp P.primeCompl_le_nonZeroDivisors ?_
  rw [← sub_eq_zero]
  have h := Ideal.iInf_pow_eq_bot_of_isLocalRing (IsLocalRing.maximalIdeal Tp) Ideal.IsPrime.ne_top'
  have : _ ∈ ⨅ i, IsLocalRing.maximalIdeal Tp ^ i := Ideal.mem_iInf.2 fun n => agree_mod a f g hS x hx ha n b
  rw [h] at this
  exact this

end ArtinGaloisProofs.FamilyBaseChangeExistence
