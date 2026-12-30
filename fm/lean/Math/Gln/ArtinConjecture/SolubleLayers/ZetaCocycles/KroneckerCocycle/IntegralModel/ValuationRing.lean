import Gln.ArtinConjecture.SolubleLayers.ZetaCocycles.KroneckerCocycle.ThetaFunctionsDefs
noncomputable section
open Filter Topology IsLocalRing
namespace ArtinSoluble.Z.K.Model
variable {p : ℕ} [hp : Fact p.Prime] {ι : ℂ →+* ℂ_[p]}

theorem mem_valuationRing_iff_norm_le_one₂ {a : ℂ} : a ∈ complexPadicIntegers ι ↔ ‖ι a‖ ≤ 1 := Iff.rfl
theorem norm_p : ‖ι p‖ < 1 := by
  rw [map_natCast, ← map_natCast (algebraMap ℚ_[p] ℂ_[p]), norm_algebraMap']; exact Padic.norm_p_lt_one

variable (ι) in
def valSubring : ValuationSubring ℂ := ⟨complexPadicIntegers ι, fun a => (le_total ‖ι a‖ 1).imp id fun h =>
  mem_valuationRing_iff_norm_le_one₂.2 (by simpa using inv_le_one_of_one_le₀ h)⟩

variable (ι) in
theorem valuationRing : ValuationRing (complexPadicIntegers ι) := inferInstanceAs (ValuationRing (valSubring ι))
instance : IsLocalRing (complexPadicIntegers ι) := inferInstanceAs (IsLocalRing (valSubring ι))
instance : IsFractionRing (complexPadicIntegers ι) ℂ := inferInstanceAs (IsFractionRing (valSubring ι) ℂ)
instance : IsIntegrallyClosed (complexPadicIntegers ι) := inferInstanceAs (IsIntegrallyClosed (valSubring ι))

theorem dvd_iff {a b : complexPadicIntegers ι} : a ∣ b ↔ ‖ι b‖ ≤ ‖ι a‖ := by
  refine ⟨?_, fun h => ⟨⟨b / a, mem_valuationRing_iff_norm_le_one₂.2 ?_⟩, Subtype.ext (mul_div_cancel_of_imp' fun k => ?_).symm⟩⟩
  · rintro ⟨c, rfl⟩; simpa using mul_le_of_le_one_right (norm_nonneg (ι a)) c.2
  · simpa using div_le_one_of_le₀ h (norm_nonneg _)
  · rw [k] at h; simpa using h

theorem mem_max {a : complexPadicIntegers ι} : a ∈ maximalIdeal (complexPadicIntegers ι) ↔ ‖ι a‖ < 1 := by
  simp [isUnit_iff_dvd_one, dvd_iff]

variable (ι) in
def Res : Type := ResidueField (complexPadicIntegers ι)
instance : Field (Res ι) := inferInstanceAs (Field (ResidueField (complexPadicIntegers ι)))
instance : Algebra (complexPadicIntegers ι) (Res ι) := RingHom.toAlgebra (S := Res ι) (residue (complexPadicIntegers ι))
theorem res_surj : Function.Surjective (algebraMap (complexPadicIntegers ι) (Res ι)) := residue_surjective
theorem res_eq_zero {a : complexPadicIntegers ι} : algebraMap _ (Res ι) a = 0 ↔ ‖ι a‖ < 1 := (residue_eq_zero_iff a).trans mem_max
theorem res_ne_zero {a : complexPadicIntegers ι} : algebraMap _ (Res ι) a ≠ 0 ↔ ‖ι a‖ = 1 := by
  rw [Ne, res_eq_zero, not_lt]; exact ⟨le_antisymm a.2, Eq.ge⟩

instance : CharP (Res ι) p := (CharP.charP_iff_prime_eq_zero hp.out).2 (by
  rw [← map_natCast (algebraMap (complexPadicIntegers ι) _), res_eq_zero]; exact norm_p)

open Polynomial in
instance : IsAlgClosed (Res ι) := by
  refine .of_exists_root _ fun f hf hi => ?_
  obtain ⟨g, rfl, hd, hg⟩ := lifts_and_degree_eq_and_monic (mem_lifts_of_surjective res_surj f) hf
  obtain ⟨z, hz⟩ := IsAlgClosed.exists_aeval_eq_zero ℂ g (hd ▸ (degree_pos_of_irreducible hi).ne')
  obtain ⟨a, rfl⟩ := IsIntegrallyClosed.isIntegral_iff.1 (⟨g, hg, hz⟩ : IsIntegral (complexPadicIntegers ι) z)
  rw [aeval_algebraMap_apply, FaithfulSMul.algebraMap_eq_zero_iff] at hz
  exact ⟨algebraMap _ _ a, by rw [eval_map_algebraMap, aeval_algebraMap_apply, hz, map_zero]⟩

theorem exists_hom_aux {O K B : Type} [CommRing O] [Field K] [IsAlgClosed K] [CommRing B] [Algebra O K] [Algebra O B]
    [Algebra.FiniteType O B] (hs : Function.Surjective (algebraMap O K)) (P : Ideal B) [P.IsMaximal]
    (h : ∀ a, algebraMap O K a = 0 → algebraMap O B a ∈ P) : ∃ φ : B →ₐ[O] K, ∀ g, g ∈ P ↔ φ g = 0 := by
  let := Ideal.Quotient.field P
  let e := (algebraMap O K).liftOfSurjective hs ⟨algebraMap O (B ⧸ P), fun a ha => Ideal.Quotient.eq_zero_iff_mem.2 (h a ha)⟩
  let := e.toAlgebra
  have : IsScalarTower O K (B ⧸ P) := .of_algebraMap_eq fun a => by
    show _ = e _; symm; exact RingHom.liftOfRightInverse_comp_apply _ _ _ _ _
  have := Algebra.FiniteType.of_restrictScalars_finiteType O K (B ⧸ P)
  have := finite_of_finite_type_of_isJacobsonRing K (B ⧸ P)
  exact ⟨((IsAlgClosed.lift : B ⧸ P →ₐ[K] K).restrictScalars O).comp (Ideal.Quotient.mkₐ O P), fun g => by
    simp [Ideal.Quotient.eq_zero_iff_mem]⟩

theorem exists_hom {B : Type} [CommRing B] [Algebra (complexPadicIntegers ι) B] [Algebra.FiniteType (complexPadicIntegers ι) B] (P : Ideal B)
    [hP : P.IsMaximal] (h : (p : B) ∈ P) : ∃ φ : B →ₐ[complexPadicIntegers ι] Res ι, ∀ g, g ∈ P ↔ φ g = 0 := by
  refine exists_hom_aux res_surj P fun a ha => ?_
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (x := ‖ι p‖) (by simp [hp.out.ne_zero]) (res_eq_zero.1 ha)
  obtain ⟨c, hc⟩ : (p : complexPadicIntegers ι) ∣ a ^ n := dvd_iff.2 (by simpa using hn.le)
  refine hP.isPrime.mem_of_pow_mem n ?_
  rw [← map_pow, hc, map_mul, map_natCast]; exact P.mul_mem_right _ h

variable (ι) in
def ResAlg : Prop := ∀ x : Res ι, ∃ a b : ℕ, a < b ∧ x ^ b = x ^ a

open IntermediateField in
theorem resAlg (j : ℂ →+* PadicAlgCl p) : ResAlg ((algebraMap (PadicAlgCl p) ℂ_[p]).comp j) := by
  intro x
  obtain ⟨x, rfl⟩ := res_surj x
  have e z : ‖(algebraMap (PadicAlgCl p) ℂ_[p]).comp j z‖ = ‖j z‖ := UniformSpace.Completion.norm_coe (j z)
  let E := (Algebra.adjoin ℚ_[p] {j x}).toSubmodule
  have : FiniteDimensional ℚ_[p] E := Module.Finite.iff_fg.2 (Algebra.IsIntegral.isIntegral _).fg_adjoin_singleton
  have := FiniteDimensional.proper ℚ_[p] E
  let u (n : ℕ) : E := ⟨j x ^ n, Subalgebra.pow_mem _ (Algebra.self_mem_adjoin_singleton _ _) n⟩
  obtain ⟨l, -, φ, hφ, h⟩ := (isCompact_closedBall (0 : E) 1).tendsto_subseq (x := u) fun n => by
    simpa [u] using pow_le_one₀ (n := n) (norm_nonneg _) ((e x).ge.trans x.2)
  obtain ⟨N, hN⟩ := Metric.cauchySeq_iff'.1 h.cauchySeq 1 one_pos
  refine ⟨φ N, φ (N + 1), hφ N.lt_succ_self, ?_⟩
  rw [← sub_eq_zero, ← map_pow, ← map_pow, ← map_sub, res_eq_zero, e]
  simpa [u, dist_eq_norm] using hN _ N.le_succ

theorem ResAlg.orbit (h : ResAlg ι) {σ : Type} [Finite σ] (Φ : σ → MvPolynomial σ (Res ι)) (x : ℕ → σ → Res ι)
    (hx : ∀ n i, x (n + 1) i = (Φ i).eval (x n)) : ∃ a b, a < b ∧ x a = x b := by
  let := ZMod.algebra (Res ι) p
  let S := Algebra.adjoin (ZMod p) (Set.range (x 0) ∪ ⋃ i, ((Φ i).coeffs : Set (Res ι)))
  have : Module.Finite (ZMod p) S := Algebra.finite_adjoin_of_finite_of_isIntegral (Set.toFinite _) fun y _ => by
    obtain ⟨a, b, k, e⟩ := h y
    exact ⟨.X ^ b - .X ^ a, Polynomial.monic_X_pow_sub (by simpa), by simp [e]⟩
  have := Module.finite_of_finite (ZMod p) (M := S)
  have m n : ∀ i, x n i ∈ S := by
    induction n with
    | zero => exact fun i => Algebra.subset_adjoin (.inl ⟨i, rfl⟩)
    | succ n ih =>
      intro i; rw [hx]
      exact MvPolynomial.eval_mem (fun d hd => Algebra.subset_adjoin (.inr (Set.mem_iUnion.2
        ⟨i, MvPolynomial.coeff_mem_coeffs _ (MvPolynomial.mem_support_iff.1 hd)⟩))) ih
  exact Set.Finite.exists_lt_map_eq_of_forall_mem (t := {y : σ → Res ι | ∀ i, y i ∈ (S : Set (Res ι))}) m
    (Set.Finite.pi' fun _ => this)

theorem avoid {V Q : Type} [AddCommGroup V] [Module ℂ V] [Fintype Q] (W : V → Prop) (l : Q → V → Res ι) (h0 : W 0)
    (h : ∀ f g (a : complexPadicIntegers ι), W f → W g → W (f + a.1 • g) ∧ ∀ q, l q (f + a.1 • g) = l q f + algebraMap _ _ a * l q g)
    (hl : ∀ q, ∃ f, W f ∧ l q f ≠ 0) : ∃ f, W f ∧ ∀ q, l q f ≠ 0 := by
  classical
  suffices ∀ s : Finset Q, ∃ f, W f ∧ ∀ q ∈ s, l q f ≠ 0 by simpa using this .univ
  intro s
  induction s using Finset.induction_on with
  | empty => exact ⟨0, h0, by simp⟩
  | insert i s _ ih =>
    obtain ⟨f, hf, ef⟩ := ih
    obtain ⟨g, hg, eg⟩ := hl i
    obtain ⟨a, ha⟩ := (Set.finite_range fun q => -l q f / l q g).exists_notMem
    obtain ⟨a, rfl⟩ := res_surj a
    refine ⟨_, (h f g a hf hg).1, fun q hq e => ?_⟩
    rw [(h f g a hf hg).2] at e
    by_cases k : l q g = 0
    · obtain rfl | hq := Finset.mem_insert.1 hq
      exacts [eg k, ef q hq (by simpa [k] using e)]
    · exact ha ⟨q, (div_eq_iff k).2 (neg_eq_of_add_eq_zero_right e)⟩

end ArtinSoluble.Z.K.Model
