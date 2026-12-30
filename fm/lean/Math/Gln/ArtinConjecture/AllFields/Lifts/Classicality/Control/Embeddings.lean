import Gln.ArtinConjecture.AllFields.Lifts.Classicality.AutomorphicDefs
import Gln.ArtinConjecture.AllFieldsProofs.GaloisRepresentations.LocalConditions.PlaceUniqueness
import Gln.ArtinConjecture.GaloisFields.Families.EigenvalueIntegrality.EmbeddingsAbovePlace
import Gln.Functoriality.SmallRank.PadicHodgeTheory.PeriodRings.FrobeniusMaxToCrystalline
import Gln.Functoriality.SmallRank.PadicHodgeTheory.FontaineLaffaille.CrystallineLattices
noncomputable section
open CategoryTheory NumberField Filter Topology ArtinAllFieldsProofs.Top
open scoped Classical Pointwise
open AdelicSymplecticBasics (Pl Fv)
open ArithmeticGroupCohomology (GLa GLq rationalToAdelicGL₅ localToAdelicGL localComponentGL)
namespace ArtinAllFields.GaloisLifts.Classicality₂.ClassicalControl
open DworkFamily.St (Ql)
variable {p : ℕ} [Fact p.Prime] {K : DworkFamily.St.Fld} [NumberField K] {O : Type} [CommRing O] [Algebra ℤ_[p] O] [Module.Finite ℤ_[p] O]

open ArtinGaloisProofs.EigenvalueIntegrality in
theorem exists_ext (τ : K →+* Ql p) : ∃ e : Σ w : Pl K, Fv K w →+* Ql p, (p : 𝓞 K) ∈ e.1.asIdeal ∧ Continuous e.2 ∧ e.2.comp (algebraMap K _) = τ := by
  obtain ⟨σ, h⟩ := emb_ext (w := ⟨EmbeddingPrime₂ τ, embeddingPrime_isPrime τ, (Submodule.ne_bot_iff _).2 ⟨_, natCast_mem_embeddingPrime τ, Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero⟩⟩) τ fun _ => mem_embeddingPrime
  exact ⟨⟨_, σ⟩, natCast_mem_embeddingPrime τ, h⟩

def extend (τ : K →+* Ql p) : Σ w : Pl K, Fv K w →+* Ql p := (exists_ext τ).choose

theorem extend_spec (τ : K →+* Ql p) : (p : 𝓞 K) ∈ (extend τ).1.asIdeal ∧ Continuous (extend τ).2 ∧ (extend τ).2.comp (algebraMap K _) = τ := (exists_ext τ).choose_spec

theorem extend_comp {v : Pl K} {σ : Fv K v →+* Ql p} (h : Continuous σ) : extend (σ.comp (algebraMap K _)) = ⟨v, σ⟩ := by
  have s := (extend_spec (σ.comp (algebraMap K _))).2
  generalize extend (σ.comp (algebraMap K _)) = e at s
  obtain ⟨w, e⟩ := e
  obtain rfl : w = v := ArtinAllFieldsLemmas.ContinuousExtensionPlaceUniqueness.place_eq_of_continuous_extension ⟨e, s⟩ ⟨σ, h, rfl⟩
  exact congrArg _ (DFunLike.coe_injective ((w.denseRange_algebraMap K).equalizer s.1 h (congrArg DFunLike.coe s.2)))

theorem wtChar_eq (v : Pl K) (k : (K →+* Ql p) → ℤ) (u : ∀ v : Pl K, (Fv K v)ˣ) :
    wtChar v k (u v) = ∏ τ : K →+* Ql p with (extend τ).1 = v, (extend τ).2 (u _).1 ^ k τ := by
  change ∏ᶠ σ : {σ : Fv K v →+* Ql p // Continuous σ}, (Units.map σ.1.toMonoidHom (u v) ^ k (σ.1.comp (algebraMap K _))).1 = _
  rw [← finprod_mem_coe_finset, ← finprod_mem_univ]
  refine finprod_mem_eq_of_bijOn (fun σ => σ.1.comp (algebraMap K _)) ⟨fun σ _ => by simp [extend_comp σ.2], fun σ _ σ' _ e => ?_, fun τ m => ?_⟩ fun σ _ => ?_
  · exact Subtype.ext (by simpa [extend_comp σ.2, extend_comp σ'.2] using congrArg extend e)
  · obtain ⟨-, rfl⟩ := Finset.mem_filter.1 m
    exact ⟨⟨_, (extend_spec τ).2.1⟩, trivial, (extend_spec τ).2.2⟩
  · rw [extend_comp σ.2, Units.val_zpow_eq_zpow_val]; rfl

omit [Module.Finite ℤ_[p] O] in
theorem prod_chr {N} {j : O →ₐ[ℤ_[p]] Ql p} {k} {c : ArtinAllFields.Top.Chr K N O} (alg : IsAlg j k c) (t : ∀ v : Pl K, Fin N → (Fv K v)ˣ) (h : ∀ v ∈ c.S, ∀ i, t v i ∈ c.A v) :
    ∏ v ∈ c.S, ∏ i, j (c.χ v i (t v i)) = ∏ τ, ∏ i : Fin N, (extend τ).2 (t _ i.rev).1 ^ (k τ i + i) := by
  rw [← Finset.prod_fiberwise_of_maps_to (s := .univ) fun τ _ => alg.mem _ (extend_spec τ).1]
  refine Finset.prod_congr rfl fun v m => ?_
  rw [Finset.prod_comm]
  refine Fintype.prod_equiv Fin.revPerm _ _ fun i => ?_
  rw [Fin.revPerm_apply, Fin.rev_rev]
  by_cases w : (p : 𝓞 K) ∈ v.asIdeal
  · exact (alg.wild v w _ (h v m i) i).trans (wtChar_eq v _ (t · i))
  · rw [alg.tame v m w _ (h v m i) i, map_one]
    exact (Finset.prod_eq_one fun τ m => by
      obtain ⟨-, rfl⟩ := Finset.mem_filter.1 m; exact (w (extend_spec τ).1).elim).symm

theorem finite_mod : Finite (O ⧸ Ideal.span {(p : O)}) := by
  have : Finite (ℤ_[p] ⧸ Ideal.span {(p : ℤ_[p])}) := by rw [← PadicInt.maximalIdeal_eq_span_p]; exact .of_equiv _ PadicInt.residueField.symm.toEquiv
  simpa [Ideal.map_span] using (Module.finite_of_finite (ℤ_[p] ⧸ Ideal.span {(p : ℤ_[p])}) : Finite (O ⧸ (Ideal.span {(p : ℤ_[p])}).map (algebraMap _ O)))

theorem norm_le_one {y : Ql p} {C : ℝ} (h : ∀ n : ℕ, ‖y ^ n‖ ≤ C) : ‖y‖ ≤ 1 :=
  not_lt.1 fun lt => let ⟨n, k⟩ := pow_unbounded_of_one_lt C lt; k.not_ge (norm_pow y n ▸ h n)

variable (K) in
theorem exists_ring (j : O →ₐ[ℤ_[p]] Ql p) : ∃ (R : Type) (_ : CommRing R) (_ : IsDomain R) (_ : IsDiscreteValuationRing R) (_ : Algebra ℤ_[p] R)
    (_ : Module.Finite ℤ_[p] R) (a : O →ₐ[ℤ_[p]] R) (i : R →+* Ql p), Function.Injective i ∧ (∀ x, i (a x) = j x) ∧ ¬ IsUnit (p : R) ∧
    ∀ τ : K →+* Ql p, ∀ y ∈ (extend τ).1.adicCompletionIntegers K, ∃ o, i o = (extend τ).2 y := by
  obtain ⟨n, s, hs⟩ := Module.Finite.exists_fin (R := ℤ_[p]) (M := O)
  have e := Module.finBasis ℚ K
  obtain ⟨E, _, m1, m2⟩ : ∃ E : IntermediateField ℚ_[p] (Ql p), FiniteDimensional ℚ_[p] E ∧ (∀ i, j (s i) ∈ E) ∧ ∀ (τ : K →+* Ql p) i, τ (e i) ∈ E :=
    ⟨.adjoin _ (.range (j ∘ s) ∪ .range fun x : (K →+* Ql p) × _ => x.1 (e x.2)), IntermediateField.finiteDimensional_adjoin fun x _ => Algebra.IsIntegral.isIntegral x,
      fun i => IntermediateField.subset_adjoin _ _ (.inl ⟨i, rfl⟩), fun τ i => IntermediateField.subset_adjoin _ _ (.inr ⟨(τ, i), rfl⟩)⟩
  have bd (x) : j x ∈ E ∧ ‖j x‖ ≤ ∑ i, ‖j (s i)‖ := by
    obtain ⟨c, rfl⟩ := (Submodule.top_le_span_range_iff_forall_exists_fun _).1 hs.ge x
    simp only [map_sum, map_smul, ← algebraMap_smul ℚ_[p] (c _) (j _)]
    exact ⟨sum_mem fun i _ => E.smul_mem (m1 i), norm_sum_le_of_le _ fun i _ => (norm_smul_le ..).trans (mul_le_of_le_one_left (norm_nonneg _) (c i).2)⟩
  refine ⟨PadicHodge.OE E, _, inferInstance, TameTaylorWilesSystems.FB.isDiscreteValuationRing_integers₄ E, _, PadicHodge.W.fin_OE E, j.codRestrict _ fun x => ⟨(bd x).1, norm_le_one fun n => map_pow j x n ▸ (bd _).2⟩,
    (PadicHodge.OE E).val, Subtype.val_injective, fun _ => rfl, fun u => ?_, fun τ y m => ?_⟩
  · obtain ⟨x, h⟩ := u.exists_right_inv
    exact (mul_lt_one_of_nonneg_of_lt_one_left (norm_nonneg _) (ArtinGaloisProofs.EigenvalueIntegrality.norm_p_lt (p := p)) x.2.2).ne (by simpa using congrArg (‖·.1‖) h)
  obtain ⟨-, ct, h⟩ := extend_spec τ
  generalize extend τ = σ at *
  refine ⟨⟨σ.2 y, ?_, not_lt.1 fun lt => ?_⟩, rfl⟩
  · refine (σ.1.denseRange_algebraMap K).induction_on y (p := (σ.2 · ∈ E)) (IsClosed.preimage ct (t := E) ?_) fun x => ?_
    · have : FiniteDimensional ℚ_[p] E.toSubmodule := ‹FiniteDimensional ℚ_[p] E›
      exact E.toSubmodule.closed_of_finiteDimensional
    rw [← RingHom.comp_apply, h, ← e.sum_repr x, map_sum]
    exact sum_mem fun i _ => by rw [map_rat_smul]; exact SubfieldClass.qsmul_mem _ _ (m2 τ i)
  obtain ⟨δ, pos, H⟩ := NormedAddGroup.tendsto_nhds_nhds.1 (ct.tendsto 0) 1 one_pos
  obtain ⟨z, z0, z1⟩ := NormedField.exists_norm_lt (Fv K σ.1) pos
  refine lt.not_ge (norm_le_one (C := 1 / ‖σ.2 z‖) fun n => (le_div_iff₀ (by simpa using z0)).2 (le_of_lt ?_))
  simpa using H (y ^ n * z) (by
    simpa using (mul_le_of_le_one_left z0.le (pow_le_one₀ (n := n) (norm_nonneg y) (Valued.toNormedField.norm_le_one_iff.2 m))).trans_lt z1)

end ArtinAllFields.GaloisLifts.Classicality₂.ClassicalControl
