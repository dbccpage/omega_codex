import Gln.ArtinConjecture.AllFields.RigidSpaces.Defs
import Gln.ArtinConjecture.SolubleLayers.Algebra.CompleteLocalRings.CohenCoefficientRings
import Gln.ArtinConjecture.SolubleLayers.Algebra.Normality.LocalCompletion
import Gln.ArtinConjecture.SolubleLayers.Algebra.IwasawaAlgebra.AdicCompleteness
namespace ArtinAllFields.Stalk
open IsLocalRing ArtinSoluble

variable (p : ℕ) [hp : Fact p.Prime] {k : Type} [Field k]

open Polynomial in
theorem indep_pow [CharP k p] {E : Type} [Field E] [Algebra E k] {y : k} {c : E} (hc : algebraMap E k c = y ^ p)
    (hy : ∀ b, algebraMap E k b ≠ y) : LinearIndependent E fun i : Fin p => y ^ i.1 := by
  have irr : Irreducible (X ^ p - C c) := X_pow_sub_C_irreducible_of_prime hp.1 fun b e =>
    hy b (frobenius_inj k p (by rw [frobenius_def, frobenius_def, ← map_pow, e, hc]))
  have := linearIndependent_pow (K := E) y
  rwa [← minpoly.eq_of_irreducible_of_monic irr (x := y) (by simp [hc]) (monic_X_pow_sub_C _ hp.1.ne_zero),
    natDegree_X_pow_sub_C] at this

theorem exists_indep [CharP k p] {F : Type} [Field F] [Algebra F k] (hF : ∀ y : k, ∃ c, algebraMap F k c = y ^ p) (s : Finset k) :
    ∃ (n : ℕ) (t : Fin n → k), (LinearIndependent F fun e : Fin n → Fin p => ∏ i, t i ^ (e i).1) ∧
      ∀ y ∈ s, y ∈ IntermediateField.adjoin F (Set.range t) := by
  classical
  induction s using Finset.induction with
  | empty => exact ⟨0, ![], linearIndependent_unique_iff.2 (by simp), by simp⟩
  | insert y s _ ih =>
    obtain ⟨n, t, li, h⟩ := ih
    simp only [Finset.forall_mem_insert]
    by_cases hy : y ∈ IntermediateField.adjoin F (Set.range t)
    · exact ⟨n, t, li, hy, h⟩
    refine ⟨n + 1, Fin.cons y t, ?_, IntermediateField.subset_adjoin _ _ ⟨0, rfl⟩, fun z m =>
      IntermediateField.adjoin.mono _ _ _ (by simp) (h z m)⟩
    have m (i) : t i ∈ IntermediateField.adjoin F (Set.range t) := IntermediateField.subset_adjoin _ _ ⟨i, rfl⟩
    generalize IntermediateField.adjoin F (Set.range t) = E at hy m
    obtain ⟨c, hc⟩ := hF y
    have a := indep_pow p (c := algebraMap F E c) hc fun b e => hy (e ▸ b.2)
    have b : LinearIndependent F fun e : Fin n → Fin p => (⟨∏ i, t i ^ (e i).1, prod_mem fun i _ => pow_mem (m i) _⟩ : E) :=
      .of_comp E.val.toLinearMap li
    simp only [Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ, mul_comm (y ^ _)]
    exact (linearIndependent_smul b a).comp (fun e : Fin (n + 1) → Fin p => (Fin.tail e, e 0))
      ((Fin.consEquiv fun _ => Fin p).symm.trans (Equiv.prodComm _ _)).injective

variable (k) in
theorem exists_pBasis [CharP k p] [h : FFinite p k] : ∃ (n : ℕ) (t : Fin n → k),
    (∀ c : (Fin n → Fin p) → k, ∑ e, c e ^ p * ∏ i, t i ^ (e i).1 = 0 → ∀ e, c e = 0) ∧
      ∀ a, ∃ c : (Fin n → Fin p) → k, ∑ e, c e ^ p * ∏ i, t i ^ (e i).1 = a := by
  obtain ⟨F, _, _, hF, hF'⟩ : ∃ (F : Type) (_ : Field F) (_ : Algebra F k), (∀ y : k, ∃ c, algebraMap F k c = y ^ p) ∧
      ∀ c, ∃ y : k, algebraMap F k c = y ^ p := ⟨k, _, (frobenius k p).toAlgebra, fun y => ⟨y, rfl⟩, fun y => ⟨y, rfl⟩⟩
  obtain ⟨s, hs⟩ := h.out
  obtain ⟨n, t, li, m⟩ := exists_indep p hF s
  choose u hu using hF
  choose v hv using hF'
  refine ⟨n, t, fun c z e => ?_, fun a => ?_⟩
  · have := Fintype.linearIndependent_iff.1 li (fun e => u (c e)) (by simpa only [Algebra.smul_def, hu]) e
    exact (pow_eq_zero_iff hp.1.ne_zero).1 (by rw [← hu, this, map_zero])
  have : a ∈ (IntermediateField.adjoin F (Set.range t)).toSubalgebra.toSubring := by
    refine Subring.closure_le.2 ?_ (hs.ge (Subring.mem_top a))
    rintro y (h | ⟨b, c, rfl⟩)
    · exact m y h
    · simp [← hu]
  rw [IntermediateField.adjoin_toSubalgebra_of_isAlgebraic fun y _ => .of_pow hp.1.pos (hu y ▸ isAlgebraic_algebraMap _),
    Algebra.adjoin_range_eq_range_aeval] at this
  obtain ⟨P, rfl⟩ : ∃ P : MvPolynomial (Fin n) F, MvPolynomial.aeval t P = a := this
  have : MvPolynomial.aeval t P ∈ Submodule.span F (Set.range fun e : Fin n → Fin p => ∏ i, t i ^ (e i).1) := by
    rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq']
    refine sum_mem fun d _ => ?_
    have : ∏ i, t i ^ d i = (∏ i, u (t i) ^ (d i / p)) • ∏ i, t i ^ (d i % p) := by
      simp only [Algebra.smul_def, map_prod, map_pow, hu, ← Finset.prod_mul_distrib, ← pow_mul, ← pow_add, Nat.div_add_mod]
    rw [← Algebra.smul_def, this]
    exact Submodule.smul_mem _ _ (Submodule.smul_mem _ _ (Submodule.subset_span ⟨fun i => ⟨d i % p, Nat.mod_lt _ hp.1.pos⟩, rfl⟩))
  obtain ⟨c, e⟩ := (Submodule.mem_span_range_iff_exists_fun _).1 this
  exact ⟨fun e => v (c e), by simpa only [Algebra.smul_def, hv] using e⟩

theorem exists_reduction {W K : Type} [CommRing W] [IsDomain W] [Field K] [IsAdicComplete (Ideal.span {(p : W)}) W]
    (p0 : (p : W) ≠ 0) (ρ : W →+* K) (su : Function.Surjective ρ) (ker : ∀ w, ρ w = 0 ↔ (p : W) ∣ w) (x : k →+* K) :
    ∃ (V : Type) (_ : CommRing V) (r : Reduction V k), r.u = p := by
  obtain ⟨R, _, j, π, inj, sπ, kπ, rg⟩ : ∃ (R : Type) (_ : CommRing R) (j : R →+* W) (π : R →+* k), Function.Injective j ∧
      Function.Surjective π ∧ (∀ r, π r = 0 ↔ (p : W) ∣ j r) ∧ ∀ w r, (p : W) ∣ w - j r → ∃ s, j s = w := by
    let R := (ρ.comp (.fst W k)).eqLocus (x.comp (.snd W k))
    have e (r : R) : ρ r.1.1 = x r.1.2 := r.2
    refine ⟨R, inferInstance, (RingHom.fst W k).comp R.subtype, (RingHom.snd W k).comp R.subtype, fun a b h => ?_, fun a => ?_,
      fun r => ?_, fun w r h => ⟨⟨(w, r.1.2), ?_⟩, rfl⟩⟩
    · exact Subtype.ext (Prod.ext h (x.injective ((e a).symm.trans ((congrArg ρ h).trans (e b)))))
    · obtain ⟨w, h⟩ := su (x a)
      exact ⟨⟨(w, a), h⟩, rfl⟩
    · simp [← ker, e]
    · rw [← ker, map_sub, sub_eq_zero] at h
      exact h.trans (e r)
  have E (n) (w : W) : w ∈ Ideal.span {(p : W)} ^ n ↔ (p : W) ^ n ∣ w := by rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton]
  have pm : (p : R) ∈ RingHom.ker π := (kπ _).2 (by simp)
  have pw (n) (r : R) : r ∈ RingHom.ker π ^ n ↔ (p : W) ^ n ∣ j r := by
    refine ⟨fun h => (E _ _).1 ?_, ?_⟩
    · exact Ideal.le_comap_pow j n (Ideal.pow_right_mono (fun r h => Ideal.mem_comap.2 (Ideal.mem_span_singleton.2 ((kπ r).1 h))) n h)
    rintro ⟨w, h⟩
    rcases n with _ | n
    · simp
    obtain ⟨s, hs⟩ := rg (p * w) 0 (by simp)
    rw [show r = p ^ n * s from inj (by simp [h, hs]; ring), pow_succ]
    exact Ideal.mul_mem_mul (Ideal.pow_mem_pow pm n) ((kπ _).2 ⟨w, hs⟩)
  have co : IsAdicComplete (RingHom.ker π) R := by
    refine Iwasawa.Adic.isAdicComplete_of (fun r h => (map_eq_zero_iff j inj).1
      (Iwasawa.Adic.eq_zero (Ideal.span {(p : W)}) (by simpa only [E, pw] using h))) fun f h => ?_
    obtain ⟨L, hL⟩ := Iwasawa.Adic.exists_lim (Ideal.span {(p : W)}) (fun n => j (f n)) (by simpa only [E, pw, map_sub] using h)
    simp only [E] at hL
    obtain ⟨s, rfl⟩ := rg L (f 1) (dvd_sub_comm.1 (by simpa using hL 1))
    exact ⟨s, by simpa only [pw, map_sub]⟩
  have mx := RingHom.ker_isMaximal_of_surjective π sπ
  have := isLocalRing_of_isAdicComplete_maximal (RingHom.ker π)
  have res (r) : residue R r = 0 ↔ π r = 0 := by rw [residue_eq_zero_iff, ← eq_maximalIdeal mx]; rfl
  rw [eq_maximalIdeal mx] at co pm pw
  obtain ⟨V, cl, sV, kV⟩ := CA.CohenRing.exists_closed p pm
  refine ⟨V, inferInstance, ⟨p, π.comp V.subtype, fun a => ?_, fun v => ⟨fun h => ?_, fun h => (kπ _).2 ?_⟩, fun v h => ?_⟩, rfl⟩
  · obtain ⟨r, rfl⟩ := sπ a
    exact (sV (residue R r)).imp fun v h => by rwa [← sub_eq_zero, ← map_sub, res, map_sub, sub_eq_zero] at h
  · obtain ⟨w, hw⟩ := (kπ v).1 h
    have ap (n) : ∃ u : V, (p : W) ^ n ∣ w - j u := (kV v ((res _).2 h) (n + 1)).imp fun u h => by
      rwa [pw, map_sub, map_mul, map_natCast, hw, ← mul_sub, pow_succ', mul_dvd_mul_iff_left p0] at h
    obtain ⟨u, hu⟩ := ap 1
    obtain ⟨s, rfl⟩ := rg w u (by simpa using hu)
    exact ⟨⟨s, cl s (by simpa only [pw, map_sub])⟩, Subtype.ext (inj (by simpa using hw))⟩
  · simpa using map_dvd (j.comp V.subtype) h
  · exact Subtype.ext (inj (by simpa [p0] using congrArg (j.comp V.subtype) h))

theorem witt_ker {K : Type} [Field K] [CharP K p] [PerfectRing K p] (w : WittVector p K) :
    WittVector.constantCoeff w = 0 ↔ (p : WittVector p K) ∣ w := by
  rw [← RingHom.mem_ker, WittVector.ker_constantCoeff, Ideal.mem_span_singleton]

variable (k) in
theorem exists_cohen [CharP k p] : ∃ (V : Type) (_ : CommRing V) (_ : IsDomain V) (_ : IsDiscreteValuationRing V)
    (_ : IsAdicComplete (Ideal.span {(p : V)}) V) (π : V →+* k), Function.Surjective π ∧ (p : V) ≠ 0 ∧ ∀ v, π v = 0 ↔ (p : V) ∣ v := by
  obtain ⟨V, _, r, h⟩ := exists_reduction p (WittVector.p_nonzero p (AlgebraicClosure k)) WittVector.constantCoeff
    (WittVector.constantCoeff_surjective p) (witt_ker p) (algebraMap k _)
  have u : r.uO ⊥ = p := by rw [Reduction.uO, h, map_natCast]
  let e : k ≃ₐ[k] Localization.AtPrime (⊥ : PrimeSpectrum k).asIdeal :=
    IsLocalization.atUnits k (⊥ : PrimeSpectrum k).asIdeal.primeCompl fun a h => IsUnit.mk0 a h
  refine ⟨r.O ⊥, inferInstance, inferInstance, inferInstance, by rw [← u]; infer_instance, e.symm.toRingHom.comp (r.red ⊥),
    e.symm.surjective.comp (r.red_surjective ⊥), u ▸ r.localCompletion_uO_ne_zero ⊥, fun v => ?_⟩
  rw [← u, ← r.red_eq_zero_iff]
  exact map_eq_zero_iff e.symm e.symm.injective

end ArtinAllFields.Stalk
