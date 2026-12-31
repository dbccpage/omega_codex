import Mathlib
set_option autoImplicit false
noncomputable section
namespace ArtinGaloisProofs.rk_l4

theorem agree_mod_at {S A T K : Type} [CommRing S] [CommRing A] [CommRing T] [Field K] [Algebra S A]
    (Q : Ideal A) [Q.IsPrime] [Algebra.FormallyUnramified S (Localization.AtPrime Q)] (f g : A →+* T)
    (hS : ∀ s, f (algebraMap S A s) = g (algebraMap S A s)) (x : T →+* K) (hx : ∀ b, x (f b) = x (g b))
    (hQ : ∀ b, b ∉ Q → x (f b) ≠ 0) (n : ℕ) (b : A) :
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
  have unit : ∀ h : A →+* T, (∀ b, b ∉ Q → x (h b) ≠ 0) → ∀ y : Q.primeCompl, IsUnit ((π.comp ι).comp h y) := by
    intro h hh y
    have : h y ∈ P.primeCompl := fun hm => hh y y.2 (RingHom.mem_ker.1 hm)
    exact (IsLocalization.map_units Tp (⟨h y, this⟩ : P.primeCompl)).map π
  have hQg : ∀ b, b ∉ Q → x (g b) ≠ 0 := fun b hb => by rw [← hx]; exact hQ b hb
  let F : Localization.AtPrime Q →ₐ[S] Tp ⧸ m ^ n :=
    { IsLocalization.lift (M := Q.primeCompl) (S := Localization.AtPrime Q) (unit f hQ) with
      commutes' := fun s => by
        show IsLocalization.lift (M := Q.primeCompl) (unit f hQ) (algebraMap S (Localization.AtPrime Q) s) = _
        rw [IsScalarTower.algebraMap_apply S A (Localization.AtPrime Q), IsLocalization.lift_eq]
        show π (ι (f (algebraMap S A s))) = π (ι (g (algebraMap S A s)))
        rw [hS] }
  let G : Localization.AtPrime Q →ₐ[S] Tp ⧸ m ^ n :=
    { IsLocalization.lift (M := Q.primeCompl) (S := Localization.AtPrime Q) (unit g hQg) with
      commutes' := fun s => by
        show IsLocalization.lift (M := Q.primeCompl) (unit g hQg) (algebraMap S (Localization.AtPrime Q) s) = _
        rw [IsScalarTower.algebraMap_apply S A (Localization.AtPrime Q), IsLocalization.lift_eq]
        rfl }
  set I := m.map π
  have hI : IsNilpotent I := ⟨n, by rw [Ideal.zero_eq_bot, ← Ideal.map_pow, Ideal.map_quotient_self]⟩
  have hFG : F = G := by
    refine Algebra.FormallyUnramified.ext I hI fun z => ?_
    have e : (Ideal.Quotient.mk I).comp (F : Localization.AtPrime Q →+* Tp ⧸ m ^ n) =
        (Ideal.Quotient.mk I).comp (G : Localization.AtPrime Q →+* Tp ⧸ m ^ n) := by
      refine IsLocalization.ringHom_ext Q.primeCompl (RingHom.ext fun y => ?_)
      simp only [RingHom.comp_apply]
      show Ideal.Quotient.mk I (IsLocalization.lift (M := Q.primeCompl) (unit f hQ) (algebraMap A _ y)) =
        Ideal.Quotient.mk I (IsLocalization.lift (M := Q.primeCompl) (unit g hQg) (algebraMap A _ y))
      rw [IsLocalization.lift_eq, IsLocalization.lift_eq, Ideal.Quotient.eq]
      simp only [RingHom.comp_apply, ← map_sub]
      refine Ideal.mem_map_of_mem _ ?_
      show algebraMap T Tp (f y - g y) ∈ IsLocalRing.maximalIdeal Tp
      rw [IsLocalization.AtPrime.to_map_mem_maximal_iff Tp P, RingHom.mem_ker, map_sub, hx, sub_self]
    exact RingHom.congr_fun e z
  have := congrArg (fun F : Localization.AtPrime Q →ₐ[S] Tp ⧸ m ^ n => F (algebraMap A _ b)) hFG
  simp only [F, G] at this
  change IsLocalization.lift (M := Q.primeCompl) (unit f hQ) (algebraMap A _ b) =
    IsLocalization.lift (M := Q.primeCompl) (unit g hQg) (algebraMap A _ b) at this
  rw [IsLocalization.lift_eq, IsLocalization.lift_eq] at this
  exact Ideal.Quotient.eq.1 this

theorem agree_at {S A T K : Type} [CommRing S] [CommRing A] [CommRing T] [IsDomain T] [IsNoetherianRing T] [Field K]
    [Algebra S A] (Q : Ideal A) [Q.IsPrime] [Algebra.FormallyUnramified S (Localization.AtPrime Q)] (f g : A →+* T)
    (hS : ∀ s, f (algebraMap S A s) = g (algebraMap S A s)) (x : T →+* K) (hx : ∀ b, x (f b) = x (g b))
    (hQ : ∀ b, b ∉ Q → x (f b) ≠ 0) : f = g := by
  have := RingHom.ker_isPrime x
  set P := RingHom.ker x
  set Tp := Localization.AtPrime P
  have : IsNoetherianRing Tp := IsLocalization.isNoetherianRing P.primeCompl Tp inferInstance
  refine RingHom.ext fun b => IsLocalization.injective Tp P.primeCompl_le_nonZeroDivisors ?_
  rw [← sub_eq_zero]
  have h := Ideal.iInf_pow_eq_bot_of_isLocalRing (IsLocalRing.maximalIdeal Tp) Ideal.IsPrime.ne_top'
  have : _ ∈ ⨅ i, IsLocalRing.maximalIdeal Tp ^ i := Ideal.mem_iInf.2 fun n => agree_mod_at Q f g hS x hx hQ n b
  rw [h] at this
  exact this

theorem inj_of_finite {R T T' : Type} [CommRing R] [CommRing T] [CommRing T'] [IsDomain T] [Algebra R T]
    [Module.Finite R T] (f : T →+* T') (h : Function.Injective (f.comp (algebraMap R T))) : Function.Injective f := by
  have : Nontrivial R := by
    refine ⟨⟨0, 1, fun h01 => ?_⟩⟩
    have : (algebraMap R T) 0 = (algebraMap R T) 1 := by rw [h01]
    rw [map_zero, map_one] at this
    exact zero_ne_one this
  have hk : (RingHom.ker f).comap (algebraMap R T) = ⊥ := by
    refine eq_bot_iff.2 fun r hr => ?_
    rw [Ideal.mem_comap, RingHom.mem_ker] at hr
    exact (Ideal.mem_bot).2 (h (by simpa using hr))
  have hb := Ideal.eq_bot_of_comap_eq_bot hk
  rw [injective_iff_map_eq_zero]
  intro a ha
  have : a ∈ RingHom.ker f := ha
  rw [hb] at this
  exact (Ideal.mem_bot).1 this

end ArtinGaloisProofs.rk_l4
