import Gln.ArtinConjecture.AllFields.RigidSpaces.Defs
import Gln.ArtinConjecture.SolubleLayers.Algebra.IwasawaAlgebra.Main
import Gln.ArtinConjecture.SolubleLayers.SelmerGroups.Ultrapowers.FaithfulFlatness
import Gln.ArtinConjecture.AllFieldsProofs.RigidSpaces.RegularSequences.Basic
import Gln.ArtinConjecture.AllFieldsProofs.RigidSpaces.CohenMacaulayRings.DimensionFormula
import Gln.ArtinConjecture.AllFieldsProofs.RigidSpaces.CohenMacaulayRings.SerreCriterion
import Gln.ArtinConjecture.AllFieldsProofs.RigidSpaces.CohenMacaulayRings.Polynomial
import Gln.ArtinConjecture.AllFieldsProofs.RigidSpaces.CohenMacaulayFlatness.PowerSeriesCompletions
namespace ArtinAllFields.IsCM
open IsLocalRing RingTheory.Sequence ArtinSoluble

variable {A B : Type} [CommRing A] [CommRing B]

theorem of_equiv [IsCM A] (e : A ≃+* B) : IsCM B := ArtinAllFieldsProofs.RCm1.of_equiv e

instance (priority := 100) of_artinian [IsArtinianRing A] : IsCM A := ArtinAllFieldsProofs.RCm1.of_artinian

variable [IsNoetherianRing A]

theorem of_regular [IsLocalRing A] {l : List A} (h : IsRegular A l) (d : ringKrullDim A ≤ l.length) : IsCM A := by
  have hm : Ideal.ofList l ≤ maximalIdeal A :=
    le_maximalIdeal fun e => h.top_ne_smul (by rw [ArtinAllFieldsProofs.RCm1.smul_top_self]; exact e.symm)
  rw [← IsLocalRing.maximalIdeal_height_eq_ringKrullDim] at d
  exact ArtinAllFieldsProofs.RCm1.of_regular (ArtinAllFieldsProofs.RCm1.ofList_le.1 hm) h.1 (by exact_mod_cast d)

theorem of_isLocalization [IsCM A] [Algebra A B] (M : Submonoid A) [IsLocalization M B] : IsCM B :=
  ArtinAllFieldsProofs.RCm1.of_isLocalization (A := A) M

instance localization [IsCM A] (M : Submonoid A) : IsCM (Localization M) := of_isLocalization M

theorem of_maximal (h : ∀ (P : Ideal A) [P.IsMaximal], IsCM (Localization.AtPrime P)) : IsCM A :=
  ArtinAllFieldsProofs.RCm1.of_maximal h

theorem length_le_height {l : List A} (h : IsWeaklyRegular A l) : l.length ≤ (Ideal.ofList l).height :=
  ArtinAllFieldsProofs.RCm1.length_le_height h

theorem quotient [IsCM A] {ι : Type} [Fintype ι] (x : ι → A) (h : Fintype.card ι ≤ (Ideal.span (Set.range x)).height) :
    IsCM (A ⧸ Ideal.span (Set.range x)) := ArtinAllFieldsProofs.RCm1.quotient x h

theorem quotient_regular [IsCM A] {l : List A} (h : IsWeaklyRegular A l) : IsCM (A ⧸ Ideal.ofList l) :=
  ArtinAllFieldsProofs.RCm1.quotient_regular h

theorem of_quotient [IsLocalRing A] {l : List A} (h : IsRegular A l) [IsCM (A ⧸ Ideal.ofList l)] : IsCM A :=
  ArtinAllFieldsProofs.RCm1.of_quotient h

theorem isRegular [IsCM A] [IsLocalRing A] {l : List A} (m : ∀ a ∈ l, a ∈ maximalIdeal A)
    (h : l.length ≤ (Ideal.ofList l).height) : IsRegular A l :=
  ArtinAllFieldsProofs.RCm2.isRegular (fun _ hl => quotient_regular hl) (fun _ hl => length_le_height hl) m h

theorem exists_regular [IsCM A] (I : Ideal A) {n : ℕ} (h : n ≤ I.height) :
    ∃ l : List A, (∀ a ∈ l, a ∈ I) ∧ IsWeaklyRegular A l ∧ l.length = n :=
  ArtinAllFieldsProofs.RCm2.exists_regular (fun _ hl => quotient_regular hl) I h

theorem associatedPrimes_eq [IsCM A] : associatedPrimes A A = minimalPrimes A := ArtinAllFieldsProofs.RCm2.associatedPrimes_eq_minimalPrimes A

theorem mem_nonZeroDivisors [IsCM A] {a : A} (h : ∀ P ∈ minimalPrimes A, a ∉ P) : a ∈ nonZeroDivisors A := ArtinAllFieldsProofs.RCm2.mem_nonZeroDivisors h

theorem mem_of_minimalPrimes (I : Ideal A) [IsCM (A ⧸ I)] {a : A} (h : ∀ P ∈ I.minimalPrimes, ∃ s ∉ P, s * a ∈ I) : a ∈ I := ArtinAllFieldsProofs.RCm2.mem_of_minimalPrimes I h

theorem height_add_dim [IsCM A] [IsLocalRing A] {I : Ideal A} (h : I ≠ ⊤) :
    I.height + ringKrullDim (A ⧸ I) = ringKrullDim A :=
  ArtinAllFieldsProofs.RCm2.height_add_dim (fun _ hl => quotient_regular hl) (fun _ hl => length_le_height hl) h

theorem height_add_height [IsCM A] {P Q : Ideal A} [P.IsPrime] [Q.IsPrime] (h : P ≤ Q) :
    P.height + (Q.map (Ideal.Quotient.mk P)).height = Q.height :=
  haveI : IsCM (Localization.AtPrime Q) := of_isLocalization Q.primeCompl
  ArtinAllFieldsProofs.RCm2.height_add_height h <|
    ArtinAllFieldsProofs.RCm2.height_add_dim (fun _ hl => quotient_regular hl) (fun _ hl => length_le_height hl) <|
      ne_top_of_le_ne_top (IsLocalRing.maximalIdeal.isMaximal (Localization.AtPrime Q)).ne_top
        ((Ideal.map_mono h).trans_eq (IsLocalization.AtPrime.map_eq_maximalIdeal Q _))

theorem normal [IsCM A] [IsLocalRing A]
    (h : ∀ (P : Ideal A) [P.IsPrime], P.height ≤ 1 → IsRegularLocalRing (Localization.AtPrime P)) :
    IsDomain A ∧ IsIntegrallyClosed A :=
  ArtinAllFieldsProofs.RCm2.normal (fun _ hl => quotient_regular hl) h

instance mvPolynomial {A : Type} [CommRing A] [IsNoetherianRing A] [IsCM A] (σ : Type) [Finite σ] : IsCM (MvPolynomial σ A) := by
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin σ
  suffices H : ∀ k : ℕ, IsCM (MvPolynomial (Fin k) A) by
    haveI := H n
    exact of_equiv (MvPolynomial.renameEquiv A e).symm.toRingEquiv
  intro k
  induction k with
  | zero => exact of_equiv (MvPolynomial.isEmptyAlgEquiv A (Fin 0)).symm.toRingEquiv
  | succ k ih =>
    haveI := ArtinAllFieldsProofs.RCm2.polynomial (MvPolynomial (Fin k) A) fun _ hl => quotient_regular hl
    exact of_equiv (MvPolynomial.finSuccEquiv A k).symm.toRingEquiv

section flat
variable [IsLocalRing A] [IsNoetherianRing B] [IsLocalRing B] [Algebra A B] [IsLocalHom (algebraMap A B)] [Module.Flat A B]

variable (A B) in
theorem iff_flat : IsCM B ↔ IsCM A ∧ IsCM (B ⧸ (maximalIdeal A).map (algebraMap A B)) := by
  let m := (maximalIdeal A).map (algebraMap A B)
  have hm : m ≤ maximalIdeal B := map_maximalIdeal_le _
  have hB : m ≤ Ideal.jacobson ⊥ := hm.trans (maximalIdeal_le_jacobson ⊥)
  have hF : m ≠ ⊤ := ne_top_of_le_ne_top (maximalIdeal.isMaximal B).ne_top hm
  have : Nontrivial (B ⧸ m) := Ideal.Quotient.nontrivial_iff.2 hF
  have hs := Ideal.Quotient.mk_surjective (I := m)
  have : IsLocalRing (B ⧸ m) := .of_surjective' _ hs
  have hc := eq_maximalIdeal (Ideal.comap_isMaximal_of_surjective _ hs (K := maximalIdeal (B ⧸ m)))
  constructor
  · intro hCM
    obtain ⟨lF, hlF, hregF, v, hv, hvm⟩ := ArtinAllFieldsProofs.RCm3.exists_maximal m hm
    obtain ⟨lA, hlA, hregA, u, hu, hum⟩ := ArtinAllFieldsProofs.RCm3.exists_maximal (⊥ : Ideal A) bot_le
    rw [bot_sup_eq] at hu hum
    replace hregA : IsWeaklyRegular A lA := by
      rw [ArtinAllFieldsProofs.RCm3.weakly_iff]
      simpa using (ArtinAllFieldsProofs.RCm3.weakly_quot_iff _ _).1 hregA
    obtain ⟨hregB, hflat⟩ := ArtinAllFieldsProofs.RCm3.seq_flat hB hregF
    have hL := ArtinAllFieldsProofs.RCm3.weakly_append hregB (ArtinAllFieldsProofs.RCm3.weakly_map (A := A) (K := Ideal.ofList lF) hregA)
    have hK : Ideal.ofList lF ≤ maximalIdeal B := ArtinAllFieldsProofs.RCm3.ofList_le hlF
    have eL : Ideal.ofList (lF ++ lA.map (algebraMap A B)) = (Ideal.ofList lA).map (algebraMap A B) ⊔ Ideal.ofList lF := by
      rw [Ideal.ofList_append, Ideal.map_ofList, sup_comm]
    have hcolon : ∀ r, u * r ∈ Ideal.ofList lA ↔ r ∈ maximalIdeal A := fun r =>
      ⟨fun h hr => hu ((Ideal.mul_unit_mem_iff_mem _ hr).1 h), fun h => mul_comm r u ▸ hum r h⟩
    have hmin : maximalIdeal B ≤ (Ideal.ofList (lF ++ lA.map (algebraMap A B))).radical := by
      by_contra hn
      have := quotient_regular hL
      refine hv (ArtinAllFieldsProofs.RCm3.mem_colon hcolon (b := v) ?_)
      rw [← eL]
      refine mem_of_minimalPrimes _ fun P hP => ?_
      obtain ⟨s, hs, hsP⟩ : ∃ s ∈ maximalIdeal B, s ∉ P := SetLike.not_le_iff_exists.1 fun hle => hn (by
        rw [Ideal.radical_eq_sInf]
        exact le_sInf fun Q hQ => hle.trans (hP.2 ⟨hQ.2, hQ.1⟩ ((le_maximalIdeal hQ.2.ne_top).trans hle)))
      refine ⟨s, hsP, ?_⟩
      rw [eL, mul_left_comm]
      obtain ⟨x, hx, y, hy, e⟩ := Submodule.mem_sup.1 (hvm s hs)
      rw [← e, mul_add]
      refine Submodule.add_mem_sup ?_ (Ideal.mul_mem_left _ _ hy)
      have := Ideal.mul_mem_mul (Ideal.mem_map_of_mem (algebraMap A B) (Ideal.mem_span_singleton_self u)) hx
      rw [← Ideal.map_mul] at this
      exact Ideal.map_mono (Ideal.span_singleton_mul_le_iff.2 fun r hr => (hcolon r).2 hr) this
    constructor
    · refine of_regular (ArtinAllFieldsProofs.RCm3.isRegular_of_mem hregA hlA) (ArtinAllFieldsProofs.RCm3.dim_le_length hlA fun a ha => ?_)
      obtain ⟨k, hk⟩ := hmin (hm (Ideal.mem_map_of_mem _ ha))
      rw [eL, ← map_pow, ← mul_one (algebraMap A B (a ^ k))] at hk
      refine ⟨k, by_contra fun hn => ?_⟩
      have h1 := ArtinAllFieldsProofs.RCm3.mem_colon (J := Ideal.ofList lA) (I := Submodule.comap (LinearMap.mulLeft A (a ^ k)) (Ideal.ofList lA))
        (K := Ideal.ofList lF) (fun r => Iff.rfl) hk
      have h2 : Submodule.comap (LinearMap.mulLeft A (a ^ k)) (Ideal.ofList lA) ≤ maximalIdeal A :=
        le_maximalIdeal fun e => hn (by simpa using e.ge (Submodule.mem_top (x := (1 : A))))
      exact (maximalIdeal.isMaximal B).ne_top
        ((Ideal.eq_top_iff_one _).2 (sup_le ((Ideal.map_mono h2).trans hm) hK h1))
    · refine of_regular (l := lF.map (Ideal.Quotient.mk m)) (ArtinAllFieldsProofs.RCm3.isRegular_of_mem
        ((isWeaklyRegular_map_algebraMap_iff (B ⧸ m) (B ⧸ m) lF).2 hregF) ?_) ?_
      · simp only [List.mem_map, forall_exists_index, and_imp]
        rintro _ a ha rfl
        exact Ideal.mem_comap.1 (hc.ge (hlF a ha))
      · rw [List.length_map]
        refine ArtinAllFieldsProofs.RCm3.dim_quot_le_length hlF (hmin.trans (Ideal.radical_mono ?_))
        rw [eL]
        exact sup_le_sup_right (Ideal.map_mono (ArtinAllFieldsProofs.RCm3.ofList_le hlA)) _
  · rintro ⟨hA, hF'⟩
    obtain ⟨lA, hlA, hregA, hA'⟩ := hA.out (maximalIdeal A) inferInstance
    obtain ⟨lF', hlF', hregF, hdF⟩ := hF'.out (maximalIdeal (B ⧸ m)) inferInstance
    obtain ⟨lF, rfl⟩ : ∃ lF : List B, lF.map (Ideal.Quotient.mk m) = lF' := by
      refine ⟨lF'.map (Function.surjInv hs), ?_⟩
      rw [List.map_map, (Function.rightInverse_surjInv hs).comp_eq_id, List.map_id]
    have hlF : ∀ a ∈ lF, a ∈ maximalIdeal B := fun a ha => hc.le (hlF' _ (List.mem_map_of_mem ha))
    obtain ⟨hregB, hflat⟩ := ArtinAllFieldsProofs.RCm3.seq_flat hB ((isWeaklyRegular_map_algebraMap_iff (B ⧸ m) (B ⧸ m) lF).1 hregF)
    have hL := ArtinAllFieldsProofs.RCm3.weakly_append hregB (ArtinAllFieldsProofs.RCm3.weakly_map (A := A) (K := Ideal.ofList lF) hregA)
    refine of_regular (ArtinAllFieldsProofs.RCm3.isRegular_of_mem hL ?_) ?_
    · simp only [List.mem_append, List.mem_map]
      rintro _ (h | ⟨a, ha, rfl⟩)
      exacts [hlF _ h, hm (Ideal.mem_map_of_mem _ (hlA a ha))]
    obtain ⟨n, y, hn, hy, hy'⟩ := ArtinSoluble.CA.exists_system_of_parameters (R := A) (I := ⊥) bot_le
    obtain ⟨n', z, hn', hz, hz'⟩ := ArtinSoluble.CA.exists_system_of_parameters (R := B) hm
    have hdim : ringKrullDim B ≤ (n + n' : ℕ) := by
      have := ArtinSoluble.CA.dim_le_card (R := B) (y := Sum.elim (fun i => algebraMap A B (y i)) z)
        (by rintro (i | i); exacts [hm (Ideal.mem_map_of_mem _ (hy i)), hz i]) (hz'.trans ?_)
      · simpa using this
      rw [Ideal.radical_le_radical_iff, Set.Sum.elim_range, Ideal.span_union]
      refine sup_le (((Ideal.map_mono hy').trans (Ideal.map_radical_le _)).trans (Ideal.radical_mono ?_))
        (le_sup_right.trans Ideal.le_radical)
      rw [bot_sup_eq, ArtinSoluble.CA.map_span_range]
      exact le_sup_left
    rw [(RingEquiv.quotientBot A).ringKrullDim, ← maximalIdeal_height_eq_ringKrullDim] at hn
    rw [← maximalIdeal_height_eq_ringKrullDim] at hn'
    have a : n ≤ lA.length := Nat.cast_le.1 ((WithBot.coe_inj.1 hn) ▸ hA')
    have b : n' ≤ (lF.map (Ideal.Quotient.mk m)).length := Nat.cast_le.1 ((WithBot.coe_inj.1 hn') ▸ hdF)
    refine hdim.trans (Nat.cast_le.2 ?_)
    simp only [List.length_append, List.length_map] at b ⊢
    omega

theorem flat_quotient {l : List B} (h : IsWeaklyRegular (B ⧸ (maximalIdeal A).map (algebraMap A B)) l) :
    IsWeaklyRegular B l ∧ Module.Flat A (B ⧸ Ideal.ofList l) :=
  ArtinAllFieldsProofs.RCm3.seq_flat ((map_maximalIdeal_le _).trans (maximalIdeal_le_jacobson ⊥)) h

theorem eq_zero_of_fibre [IsCM (B ⧸ (maximalIdeal A).map (algebraMap A B))] {b : B}
    (h : ∀ P ∈ ((maximalIdeal A).map (algebraMap A B)).minimalPrimes, ∃ s ∉ P, s * b = 0) : b = 0 :=
  ArtinAllFieldsProofs.RCm3.eq_zero_of_colon ((map_maximalIdeal_le (algebraMap A B)).trans (maximalIdeal_le_jacobson ⊥)) fun _ hz =>
    mem_of_minimalPrimes _ fun P hP => (h P hP).imp fun s hs => ⟨hs.1, hz s hs.2⟩

end flat

instance mvPowerSeries {A : Type} [CommRing A] [IsNoetherianRing A] [IsLocalRing A] [IsCM A]
    (σ : Type) [Finite σ] : IsCM (MvPowerSeries σ A) := by
  have := Fintype.ofFinite σ
  obtain ⟨l, hm, hl, hd⟩ := IsCM.out (maximalIdeal A) inferInstance
  obtain ⟨L, hm', hL, e⟩ := ArtinAllFieldsProofs.RCm3.mvPowerSeries_seq σ hm hl
  refine of_regular (ArtinAllFieldsProofs.RCm3.isRegular_of_mem hL hm') ?_
  rw [ArtinSoluble.CA.ringKrullDim_mvPowerSeries, e, ← maximalIdeal_height_eq_ringKrullDim, Nat.add_comm, Nat.cast_add]
  exact add_le_add (WithBot.coe_le_coe.2 hd) le_rfl

instance adicCompletion {A : Type} [CommRing A] [IsNoetherianRing A] [IsLocalRing A] [IsCM A]
    (I : Ideal A) : IsCM (AdicCompletion I A) := by
  by_cases hI : I = ⊤
  · have : Subsingleton (AdicCompletion I A) := by
      subst hI
      exact ⟨fun a b => AdicCompletion.ext fun n => (Submodule.Quotient.subsingleton_iff.2
        (by simp [Ideal.top_pow])).elim _ _⟩
    exact ⟨fun P hP => (hP.ne_top (Subsingleton.elim _ _)).elim⟩
  obtain ⟨_, he, _⟩ := ArtinAllFieldsProofs.RCm3.completion_local hI
  have : ((maximalIdeal A).map (algebraMap A (AdicCompletion I A))).IsMaximal := he ▸ maximalIdeal.isMaximal _
  let := Ideal.Quotient.field ((maximalIdeal A).map (algebraMap A (AdicCompletion I A)))
  exact (iff_flat A (AdicCompletion I A)).2 ⟨‹_›, of_artinian⟩

instance ultraRing {A : Type} [CommRing A] [IsNoetherianRing A] [IsLocalRing A] [IsCM A]
    : IsCM (UltraRing A) := by
  have : ((maximalIdeal A).map (algebraMap A (UltraRing A))).IsMaximal :=
    UltraRing.maximalIdeal_eq (A := A) ▸ maximalIdeal.isMaximal _
  let := Ideal.Quotient.field ((maximalIdeal A).map (algebraMap A (UltraRing A)))
  exact (iff_flat A (UltraRing A)).2 ⟨‹_›, of_artinian⟩

instance iwasawa {A : Type} [CommRing A] [IsNoetherianRing A] [IsLocalRing A] [IsCM A]
    {p : ℕ} (Γ : Type) [CommGroup Γ] [TopologicalSpace Γ] [IsFiniteZpModule p Γ] [PComplete p A] : IsCM (Iwasawa A Γ) := by
  have : Fact p.Prime := ⟨IsFiniteZpModule.prime Γ⟩
  obtain ⟨n, e, -⟩ := IsFiniteZpModule.exists_equiv (p := p) Γ
  have : IsFiniteZpModule p (CommGroup.torsion Γ) := IsFiniteZpModule.subgroup _ IsFiniteZpModule.isClosed_torsion
  have := IsFiniteZpModule.finite_torsion (p := p) (G := Γ)
  have : DiscreteTopology (CommGroup.torsion Γ) := inferInstance
  have := ArtinAllFieldsProofs.RCm3.iwasawa_finite_fibre (A := A) (p := p) (CommGroup.torsion Γ)
  have : IsCM (Iwasawa A (CommGroup.torsion Γ)) := (iff_flat A _).2 ⟨‹_›, of_artinian⟩
  let c := (ArtinSoluble.Iwasawa.pushEquiv A e).toRingEquiv.trans
    ((ArtinSoluble.Iwasawa.prodEquiv A (CommGroup.torsion Γ) (Multiplicative (Fin n → ℤ_[p]))).toRingEquiv.trans
      (ArtinSoluble.Iwasawa.coords (Iwasawa A (CommGroup.torsion Γ)) (.refl (Multiplicative (Fin n → ℤ_[p])))).toRingEquiv)
  exact of_equiv c.symm

end ArtinAllFields.IsCM
