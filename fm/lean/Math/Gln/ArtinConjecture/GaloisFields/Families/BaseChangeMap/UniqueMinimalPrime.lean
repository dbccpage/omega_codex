import Gln.ArtinConjecture.GaloisFields.Families.BaseChangeMap.Statement
import Gln.ArtinConjecture.GaloisFields.Algebra.EtaleAlgebras.LocallyDomain
set_option autoImplicit false
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.CyclicDescentHeckeAlgebra

theorem lift_prime {R T : Type} [CommRing R] [CommRing T] [Algebra R T] (I : Ideal R) (a : T) (Q : Ideal T) [Q.IsPrime]
    (hIQ : I.map (algebraMap R T) ≤ Q) (haQ : a ∉ Q) :
    let J : Ideal (Localization.Away a) := I.map (algebraMap R (Localization.Away a))
    ((Q.map (algebraMap T (Localization.Away a))).map (Ideal.Quotient.mk J)).IsPrime ∧
    ((Q.map (algebraMap T (Localization.Away a))).map (Ideal.Quotient.mk J)).comap
      ((Ideal.Quotient.mk J).comp (algebraMap T (Localization.Away a))) = Q := by
  intro J
  have hdis : Disjoint ((Submonoid.powers a : Submonoid T) : Set T) (Q : Set T) := by
    rw [Set.disjoint_left]
    rintro x ⟨n, rfl⟩ hx
    exact haQ (‹Q.IsPrime›.mem_of_pow_mem n hx)
  have hP1 : (Q.map (algebraMap T (Localization.Away a))).IsPrime :=
    IsLocalization.isPrime_of_isPrime_disjoint (Submonoid.powers a) _ Q ‹_› hdis
  have hC1 : (Q.map (algebraMap T (Localization.Away a))).comap (algebraMap T (Localization.Away a)) = Q :=
    IsLocalization.under_map_of_isPrime_disjoint (Submonoid.powers a) _ ‹_› hdis
  have hJ : J ≤ Q.map (algebraMap T (Localization.Away a)) := by
    show I.map (algebraMap R (Localization.Away a)) ≤ _
    rw [IsScalarTower.algebraMap_eq R T (Localization.Away a), ← Ideal.map_map]
    exact Ideal.map_mono hIQ
  have hker : RingHom.ker (Ideal.Quotient.mk J) ≤ Q.map (algebraMap T (Localization.Away a)) := by
    rw [Ideal.mk_ker]; exact hJ
  refine ⟨Ideal.map_isPrime_of_surjective Ideal.Quotient.mk_surjective hker, ?_⟩
  rw [← Ideal.comap_comap, Ideal.comap_map_of_surjective' _ Ideal.Quotient.mk_surjective, Ideal.mk_ker,
    sup_eq_left.mpr hJ, hC1]

theorem uniq_min {R T : Type} [CommRing R] [CommRing T] [Algebra R T] (I : Ideal R)
    [IsNoetherianRing (R ⧸ I)] [IsDomain (R ⧸ I)] [IsIntegrallyClosed (R ⧸ I)]
    (a : T) [Algebra.Etale R (Localization.Away a)] (P : Ideal T) [P.IsPrime] (haP : a ∉ P)
    (Q1 Q2 : Ideal T) (h1 : Q1 ∈ (I.map (algebraMap R T)).minimalPrimes)
    (h2 : Q2 ∈ (I.map (algebraMap R T)).minimalPrimes) (h1P : Q1 ≤ P) (h2P : Q2 ≤ P) : Q1 = Q2 := by
  set M := Localization.Away a
  set J : Ideal M := I.map (algebraMap R M) with hJdef
  have : Algebra.Etale (R ⧸ I) (M ⧸ J) :=
    Algebra.Etale.of_equiv (Algebra.TensorProduct.quotIdealMapEquivQuotTensor M I).symm
  set ψ : T →+* M ⧸ J := (Ideal.Quotient.mk J).comp (algebraMap T M) with hψ
  have hIP : I.map (algebraMap R T) ≤ P := h1.1.2.trans h1P
  obtain ⟨hPp, hPc⟩ := lift_prime I a P hIP haP
  obtain ⟨h, hh, hdom⟩ := ArtinGalois.Fam.etaleOverNormalUnibranch_holds (R ⧸ I) (M ⧸ J)
    ((P.map (algebraMap T M)).map (Ideal.Quotient.mk J))
  set K0 := RingHom.ker (algebraMap (M ⧸ J) (Localization.Away h))
  have : K0.IsPrime := RingHom.ker_isPrime _
  have key : ∀ Q : Ideal T, Q ∈ (I.map (algebraMap R T)).minimalPrimes → Q ≤ P → Q = K0.comap ψ := by
    intro Q hQm hQP
    have : Q.IsPrime := hQm.1.1
    have haQ : a ∉ Q := fun ha => haP (hQP ha)
    obtain ⟨hQp, hQc⟩ := lift_prime I a Q hQm.1.2 haQ
    have hle : (Q.map (algebraMap T M)).map (Ideal.Quotient.mk J) ≤
        (P.map (algebraMap T M)).map (Ideal.Quotient.mk J) := Ideal.map_mono (Ideal.map_mono hQP)
    have hK : K0 ≤ (Q.map (algebraMap T M)).map (Ideal.Quotient.mk J) := by
      intro x hx
      rw [RingHom.mem_ker, IsLocalization.map_eq_zero_iff (Submonoid.powers h)] at hx
      obtain ⟨⟨m, ⟨n, rfl⟩⟩, hm⟩ := hx
      have hn : h ^ n ∉ (Q.map (algebraMap T M)).map (Ideal.Quotient.mk J) :=
        fun hn' => hh (hle (hQp.mem_of_pow_mem n hn'))
      exact (hQp.mem_or_mem (show h ^ n * x ∈ _ by simp only at hm; rw [hm]; exact Ideal.zero_mem _)).resolve_left hn
    have hKQ : K0.comap ψ ≤ Q := by rw [← hQc]; exact Ideal.comap_mono hK
    have hIK : I.map (algebraMap R T) ≤ K0.comap ψ := by
      intro x hx
      have : ψ x = 0 := by
        rw [hψ, RingHom.comp_apply, Ideal.Quotient.eq_zero_iff_mem, hJdef,
          IsScalarTower.algebraMap_eq R T M, ← Ideal.map_map]
        exact Ideal.mem_map_of_mem _ hx
      simp [Ideal.mem_comap, this]
    exact le_antisymm (hQm.2 ⟨Ideal.comap_isPrime _ _, hIK⟩ hKQ) hKQ
  rw [key Q1 h1 h1P, key Q2 h2 h2P]

end ArtinGaloisProofs.CyclicDescentHeckeAlgebra
