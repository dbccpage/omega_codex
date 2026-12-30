import Gln.ArtinConjecture.AllFields.RigidSpaces.Etale.FrobeniusGenerators
import Gln.ArtinConjecture.AllFields.RigidSpaces.Defs
import Gln.ArtinConjecture.SolubleLayers.Algebra.IwasawaAlgebra.Main
import Gln.ArtinConjecture.SolubleLayers.SelmerGroups.Ultrapowers.FaithfulFlatness
namespace ArtinAllFields.FFinite
open IsLocalRing ArtinSoluble

variable {p : ℕ} [Fact p.Prime] {A B : Type} [CommRing A] [CommRing B]

theorem iff_frobenius [CharP A p] : FFinite p A ↔ (frobenius A p).Finite := by
  have key {B : Type} [CommRing B] (F : A →+* B) :
      F.Finite ↔ ∃ (n : ℕ) (s : Fin n → B), ∀ b, ∃ c : Fin n → A, ∑ i, F (c i) * s i = b := by
    let _ := F.toAlgebra
    simp only [RingHom.Finite, Module.finite_def, Submodule.fg_iff_exists_fin_generating_family, Submodule.eq_top_iff',
      Submodule.mem_span_range_iff_exists_fun]
    rfl
  refine Iff.trans ⟨fun _ => RelPerf.exists_gens p A, fun ⟨_, _, h⟩ => h.fFinite⟩ ?_
  simp [key, RelPerf.Gens, RelPerf.Comb, frobenius_def, eq_comm]

theorem of_surjective [FFinite p A] (f : A →+* B) (h : Function.Surjective f) : FFinite p B :=
  let ⟨_, _, hs⟩ := RelPerf.exists_gens p A
  (hs.map f h).fFinite

variable (A) in
theorem of_essFiniteType [FFinite p A] [Algebra A B] [Algebra.EssFiniteType A B] : FFinite p B := by
  obtain ⟨n, s, hs⟩ := RelPerf.exists_gens p A
  obtain ⟨t, ht⟩ := (Algebra.essFiniteType_iff A B).1 ‹_›
  refine RelPerf.fFinite_of_subring (t.finite_toSet.union (Set.finite_range (algebraMap A B ∘ s))) fun S h0 h1 h2 b => ?_
  have le (x) (hx : x ∈ Algebra.adjoin A (t : Set B)) : x ∈ S := by
    induction hx using Algebra.adjoin_induction with
    | mem x hx => exact h0 (.inl hx)
    | algebraMap a => exact ((hs a).map (algebraMap A B)).mem (fun i => h0 (.inr ⟨i, rfl⟩)) h1 h2
    | add _ _ _ _ a b => exact add_mem a b
    | mul _ _ _ _ a b => exact mul_mem a b
  obtain ⟨_, hu, ⟨u, rfl⟩, hb⟩ := ht b
  have := mul_mem (mul_mem (le _ hb) (pow_mem (le _ hu) (p - 1))) (h1 u⁻¹.1)
  rwa [mul_assoc b, mul_pow_sub_one (NeZero.ne p), mul_assoc, ← mul_pow, u.mul_inv, one_pow, mul_one] at this

instance quotient [FFinite p A] (I : Ideal A) : FFinite p (A ⧸ I) := of_surjective _ Ideal.Quotient.mk_surjective

instance residueField [IsLocalRing A] [FFinite p A] : FFinite p (ResidueField A) := of_surjective _ residue_surjective

instance localization [FFinite p A] (M : Submonoid A) : FFinite p (Localization M) := of_essFiniteType A

instance mvPolynomial [FFinite p A] (σ : Type) [Finite σ] : FFinite p (MvPolynomial σ A) := of_essFiniteType A

instance (priority := 100) of_perfect (K : Type) [Field K] [PerfectField K] : FFinite p K := by
  refine (RelPerf.gens_one fun a => ?_).fFinite
  by_cases h : (p : K) = 0
  · have : CharP K p := (CharP.charP_iff_prime_eq_zero Fact.out).2 h
    exact (surjective_frobenius K p a).imp fun b e => by simp [← e, frobenius_def]
  · exact ⟨0, (Ne.isUnit h).dvd⟩

instance padicInt : FFinite p ℤ_[p] := (RelPerf.gens_one RelPerf.Perf.padicInt.surj).fFinite

instance wittVector [CharP A p] [PerfectRing A p] : FFinite p (WittVector p A) := (RelPerf.gens_one RelPerf.Perf.wittVector.surj).fFinite

instance pi [FFinite p A] (I : Type) : FFinite p (I → A) :=
  let ⟨_, _, hs⟩ := RelPerf.exists_gens p A
  (hs.pi I).fFinite

instance ultraRing [IsLocalRing A] [FFinite p A] : FFinite p (UltraRing A) := of_surjective _ UltraRing.mk_surjective

instance mvPowerSeries [FFinite p A] (σ : Type) [Finite σ] : FFinite p (MvPowerSeries σ A) :=
  RelPerf.fFinite_of_complete MvPowerSeries.constantCoeff CA.constantCoeff_surj (.span (.range MvPowerSeries.X))
    (Submodule.fg_span (Set.finite_range _)) CA.ker_constantCoeff.le

instance iwasawa [FFinite p A] (Γ : Type) [CommGroup Γ] [TopologicalSpace Γ] [IsFiniteZpModule p Γ] [PComplete p A] :
    FFinite p (Iwasawa A Γ) :=
  RelPerf.fFinite_of_complete (Iwasawa.aug A Γ).toRingHom (fun a => ⟨_, (Iwasawa.aug A Γ).commutes a⟩) (Iwasawa.pIdeal p A Γ)
    (Submodule.FG.sup (Ideal.FG.map (Submodule.fg_span_singleton _) _) (Iwasawa.augIdeal_fg _)) (le_sup_of_le_right Iwasawa.ker_aug.le)

theorem finite_kaehler [FFinite p A] (h : IsNilpotent (p : A)) : Module.Finite A (Ω[A⁄ℤ]) := by
  obtain ⟨n, s, hs⟩ := RelPerf.exists_gens p A
  let N := Submodule.span A (.range fun i => KaehlerDifferential.D ℤ A (s i))
  have one : ⊤ ≤ N ⊔ Ideal.span {(p : A)} • ⊤ := by
    refine (KaehlerDifferential.span_range_derivation ℤ A).ge.trans (Submodule.span_le.2 ?_)
    rintro _ ⟨a, rfl⟩
    obtain ⟨c, d, rfl⟩ := hs a
    have (w : Ω[A⁄ℤ]) : (p : A) • w ∈ N ⊔ Ideal.span {(p : A)} • ⊤ :=
      Submodule.mem_sup_right (Submodule.smul_mem_smul (Ideal.subset_span rfl) trivial)
    simp only [map_add, map_sum, Derivation.leibniz, Derivation.leibniz_pow, Derivation.map_natCast, smul_zero, add_zero,
      ← Nat.cast_smul_eq_nsmul A]
    exact add_mem (sum_mem fun i _ => add_mem (Submodule.mem_sup_left (N.smul_mem _ (Submodule.subset_span ⟨i, rfl⟩)))
      (Submodule.smul_mem _ _ (this _))) (this _)
  have (k : ℕ) : ⊤ ≤ N ⊔ Ideal.span {(p : A)} ^ k • ⊤ := by
    induction k with
    | zero => simp
    | succ k ih =>
      refine ih.trans (sup_le le_sup_left ((Submodule.smul_mono le_rfl one).trans ?_))
      rw [Submodule.smul_sup, pow_succ, mul_smul]
      exact sup_le_sup_right Submodule.smul_le_right _
  obtain ⟨k, hk⟩ := h
  have e : N = ⊤ := by simpa [Ideal.span_singleton_pow, hk] using this k
  exact ⟨e ▸ Submodule.fg_span (Set.finite_range _)⟩

variable [IsNoetherianRing A]

theorem of_complete (I : Ideal A) [IsAdicComplete I A] (h : FFinite p (A ⧸ I)) : FFinite p A :=
  RelPerf.fFinite_of_complete (Ideal.Quotient.mk I) Ideal.Quotient.mk_surjective I (IsNoetherian.noetherian I) Ideal.mk_ker.le

variable (p A) in
theorem of_completeNoetherianLocal [IsLocalRing A] [IsAdicComplete (maximalIdeal A) A] [PerfectField (ResidueField A)] : FFinite p A :=
  of_complete (maximalIdeal A) (of_perfect (ResidueField A))

instance adicCompletion [FFinite p A] (I : Ideal A) : FFinite p (AdicCompletion I A) := by
  obtain ⟨_, s, hs⟩ := RelPerf.exists_gens p A
  have fg : I.FG := IsNoetherian.noetherian I
  have : IsAdicComplete (I.map (algebraMap A (AdicCompletion I A))) (AdicCompletion I A) := by
    rw [IsAdicComplete.map_algebraMap_iff]; exact AdicCompletion.isAdicComplete fg
  refine (RelPerf.gens_of_dense (s := algebraMap A _ ∘ s) _ (fg.map (algebraMap A (AdicCompletion I A))) fun n z => ?_).fFinite
  obtain ⟨a, ha⟩ := CA.completion_approx fg n z
  exact ⟨_, (hs a).map _, ha⟩

end ArtinAllFields.FFinite
