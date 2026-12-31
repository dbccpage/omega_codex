import Gln.ArtinConjecture.GaloisFields.Families.SystemOverGroundFields.TransportStatement
import Gln.ArtinConjecture.GaloisFields.Families.DatumTransport.LocalNormContinuity
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
open NumberField IsDedekindDomain
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.rks_nu
open ArtinGalois.Fam (Base Datum WeightGroup Dg atv EOv PlaceLiesAbove)
open LocalCorrespondence (lf)

section uniq
variable {A A' : DworkFamily.St.Fld} [NumberField A] [NumberField A'] (h : A ≤ A')

theorem nm_eq_nm_of_eOv {v : RamanujanSelberg.Pl A} {w : RamanujanSelberg.Pl A'} (e1 e2 : LocalCorrespondence.Ext (lf v) (lf w)) (h1 : EOv h e1) (h2 : EOv h e2) :
    e1.nm = e2.nm := by
  letI : Algebra A A' := (IntermediateField.inclusion h).toRingHom.toAlgebra
  have h1' : e1.Over := h1
  have h2' : e2.Over := h2
  have hf : e1.f = e2.f := by
    have := (HeightOneSpectrum.denseRange_algebraMap (K := A) v).equalizer e1.cont e2.cont
      (funext fun a => (h1' a).trans (h2' a).symm)
    exact RingHom.ext (congrFun this)
  obtain ⟨f1, c1, b1, m1⟩ := e1
  obtain ⟨f2, c2, b2, m2⟩ := e2
  cases hf
  rfl

theorem place_unique {v1 v2 : RamanujanSelberg.Pl A} {w : RamanujanSelberg.Pl A'} (e1 : LocalCorrespondence.Ext (lf v1) (lf w)) (e2 : LocalCorrespondence.Ext (lf v2) (lf w))
    (h1 : EOv h e1) (h2 : EOv h e2) : v1 = v2 := by
  letI : Algebra A A' := (IntermediateField.inclusion h).toRingHom.toAlgebra
  have h1' : e1.Over := h1
  have h2' : e2.Over := h2
  by_contra hne
  have hle : ¬ v1.asIdeal ≤ v2.asIdeal := by
    intro hle
    exact hne (HeightOneSpectrum.ext (v1.isMaximal.eq_of_le v2.isPrime.ne_top hle))
  obtain ⟨a, ha1, ha2⟩ := SetLike.not_le_iff_exists.1 hle
  have n1 : ‖FinitePlace.embedding v1 (algebraMap (𝓞 A) A a)‖ < 1 :=
    (FinitePlace.norm_lt_one_iff_mem A v1 a).2 ha1
  have n2 : ‖FinitePlace.embedding v2 (algebraMap (𝓞 A) A a)‖ = 1 :=
    (FinitePlace.norm_eq_one_iff_notMem A v2 a).2 ha2
  obtain ⟨t, ht0, ht1⟩ := exists_small v2
  have m1 := ArtinGaloisProofs.LocalNormPrimesOver.lt_one_of_lt_one e1.f e1.cont n1
  have m2 := ArtinGaloisProofs.LocalNormPrimesOver.norm_map_eq_one e2.f e2.cont ht0 ht1 n2
  have q1 : e1.f (FinitePlace.embedding v1 (algebraMap (𝓞 A) A a)) = _ := h1' _
  have q2 : e2.f (FinitePlace.embedding v2 (algebraMap (𝓞 A) A a)) = _ := h2' _
  rw [q1] at m1
  rw [q2] at m2
  rw [m2] at m1
  exact lt_irrefl _ m1
end uniq

section fin
variable {B : Base}

theorem p_mem_of_P (D : Datum B) (v : RamanujanSelberg.Pl D.F) (hv : v ∈ D.P) : (B.p : 𝓞 D.F) ∈ v.asIdeal := by
  unfold Datum.P at hv
  split_ifs at hv with hu
  · obtain ⟨w, ⟨P, -, hPw, hPv⟩, -, ⟨P', -, hP'w, hP'vv⟩⟩ := hv
    have hp1 : (B.p : DworkFamily.St.Zb) ∈ P' := by
      have := D.hvv
      rw [← hP'vv] at this
      simpa [Ideal.under, Ideal.mem_comap] using this
    have hp2 : (B.p : 𝓞 D.kF) ∈ w.asIdeal := by
      rw [← hP'w]; simpa [Ideal.under, Ideal.mem_comap] using hp1
    have hp3 : (B.p : DworkFamily.St.Zb) ∈ P := by
      rw [← hPw] at hp2; simpa [Ideal.under, Ideal.mem_comap] using hp2
    rw [← hPv]; simpa [Ideal.under, Ideal.mem_comap] using hp3
  · exact absurd hv (Set.notMem_empty _)

theorem P_finite (D : Datum B) : D.P.Finite := by
  have hp0 : (B.p : 𝓞 D.F) ≠ 0 := by
    have : (B.p : 𝓞 D.F) = algebraMap ℤ (𝓞 D.F) (B.p : ℤ) := by simp
    rw [this]
    exact (map_ne_zero_iff _ (FaithfulSMul.algebraMap_injective ℤ (𝓞 D.F))).2
      (by exact_mod_cast (Fact.out : B.p.Prime).ne_zero)
  have hI : Ideal.span {(B.p : 𝓞 D.F)} ≠ 0 := by
    rw [Ne, Ideal.zero_eq_bot, Ideal.span_singleton_eq_bot]; exact hp0
  refine (Ideal.finite_factors hI).subset fun v hv => ?_
  simp only [Set.mem_ofPred_eq, Ideal.dvd_iff_le, Ideal.span_singleton_le_iff_mem]
  exact p_mem_of_P D v hv

noncomputable instance fintypeP (D : Datum B) : Fintype D.P := (P_finite D).fintype
end fin
end ArtinGaloisProofs.rks_nu
