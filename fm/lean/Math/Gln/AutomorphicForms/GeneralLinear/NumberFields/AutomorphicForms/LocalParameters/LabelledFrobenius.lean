import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.LocalParameters.StepStatements
import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.CompactGroupLifts.SlicesOverRationals
import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.CompactGroupLifts.SlicesOverNumberField
import Gln.GaussianModel.FiniteCovers.Assembly.Defs

open NumberField Filter Complex RamanujanSelberg
open GaussianFoundations GaussianFoundations.Integers GaussianFoundations.Zeros QuaternionForms LanglandsGroupTheory Automorphic Automorphic.Curve
open GaussianFoundations.Motives (Qbar GalQ)

noncomputable section
namespace GeneralLinearForms.Local
open GeneralLinearForms.SatakeSystemBackground
namespace Mod
variable {L : Lin} [World L] [Large L] {Z : Flow} {K : Type} [Field K] [NumberField K]

theorem isLogDerivTerms_and_eventually_eq_frobenius {Θ : Theta L} {N : Cover Θ Z} {ι : QuaternionForms.WeilReal →ₜ* Z} {j : ∀ p : Nat.Primes, LG p →ₜ* Z} (pos_j_eq_deg_mul_log : ∀ p g, Z.pos (j p g) = WeilGroup.deg g.1 * Real.log p)
    (jfr : ∀ (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G] (f : Z →ₜ* G), Galois.NoSmallSubgroups G → ∀ᶠ p : Nat.Primes in cofinite,
      (∀ g, WeilGroup.deg g.1 = 0 → f (j p g) = 1) ∧ ∀ g, WeilGroup.deg g.1 = 1 → IsConj (f (frob N p)) (f (j p g)))
    (eqn : ∀ (ρ : URep Z) (gamma : ℂ → ℂ) (M : Nat.Primes → ℂ → ℂ), FactorOf QuaternionForms.WeilReal.Basic (fun x => ρ.char (ι x)) gamma →
      (∀ p : Nat.Primes, FactorOf (WeilGroup.Basic p) (fun x => ρ.char (j p x)) (M p)) → ∃ r, HasEquation gamma M r)
    {X : ∀ p, Slices (LG p)} (XT : ∀ p (k : ℕ+), (X p).T k = {g | WeilGroup.deg g.1 = (k : ℕ)}) (X1 : ∀ p k, (X p).E k 1 = 1)
    (XF : ∀ (p : Nat.Primes) (χ : C(LG p, ℂ)) (M : ℂ → ℂ), FactorOf (WeilGroup.Basic p) χ M → ∃ A B : Multiset ℂ, (∀ z ∈ A + B, z ≠ 0 ∧ ‖z‖ ≤ 1) ∧
      (∀ s : ℂ, 0 < s.re → M s = eulerFactorPolynomial B (((p : ℕ) : ℂ) ^ (-s)) / eulerFactorPolynomial A (((p : ℕ) : ℂ) ^ (-s))) ∧ ∀ k : ℕ+, (X p).E k χ = LanglandsGroupStatements.FunctorialLifts₂.ps k A - LanglandsGroupStatements.FunctorialLifts₂.ps k B)
    {φ : C(Z, ℂ)} {d} (hφ : IsChar d φ) :
    IsLogDerivTerms (fun p k => ((X p).map (j p)).E k φ) ∧ ∀ᶠ p in cofinite, ∀ k : ℕ+, ((X p).map (j p)).E k φ = φ (frob N p ^ (k : ℕ)) := by
  choose θ hθ using fun p : Nat.Primes => @Local.deg_surjective p ⟨p.2⟩ 1
  obtain ⟨π, cπ, eπ⟩ := Automorphic.isChar_iff.1 hφ
  constructor
  · have key := FiniteCoverTheory.Completion.induct_twists (P := fun f => ∃ ψ : C(Z, ℂ), ⇑ψ = f ∧ IsLogDerivTerms fun p k => ((X p).map (j p)).E k ψ) ⟨π, cπ⟩
      ⟨0, rfl, by simp only [map_zero]; exact IsLogDerivTerms.zero⟩ ?_ fun ρ β => ?_
    · obtain ⟨ψ, e, h⟩ := key
      rwa [show φ = ψ from ContinuousMap.ext fun z => by rw [e, ← eπ]; rfl]
    · rintro _ _ ⟨f, rfl, hf⟩ ⟨g, rfl, hg⟩
      exact ⟨f + g, rfl, by simp only [map_add]; exact hf.add hg⟩
    · let := ρ.fintype; let := ρ.dec
      let χ : C(Z, ℂ) := ⟨ρ.char, ρ.continuous_char⟩
      obtain ⟨μ, hμ⟩ := FiniteCoverTheory.exists_hasShifts (ContinuousMonoidHom.comp ⟨ρ.hom.codRestrict _ ρ.mem_unitary, ρ.continuous.subtype_mk _⟩ ι)
      choose M hM using fun p => FiniteCoverTheory.Infinity.exists_factor ρ (j p) (hθ p)
      obtain ⟨r, hr⟩ := eqn ρ _ M hμ.factorOf hM
      choose A B h1 h2 h3 using fun p => XF p (χ.comp (j p)) (M p) (hM p)
      have := Z.continuous_pos
      refine ⟨⟨fun z => exp (β * Z.pos z * I), by fun_prop⟩ * χ, rfl, ?_⟩
      convert (IsLogDerivTerms.equation hμ.re_nonneg hr h1 h2).twist β using 3 with p k
      rw [← h3]
      refine (X p).smul fun g hg => congrArg (· * χ (j p g)) ?_
      rw [XT] at hg
      show exp (β * Z.pos (j p g) * I) = _
      rw [pos_j_eq_deg_mul_log, hg, cpow_def_of_ne_zero (by exact_mod_cast p.2.ne_zero), ← exp_nat_mul]
      congr 1; push_cast; ring
  · filter_upwards [jfr _ ⟨π, cπ⟩ (FiniteCoverTheory.Join.lie_unitary d)] with p ⟨h0, h1⟩ k
    rw [← mul_one (φ _), ← X1 p k]
    refine (X p).smul fun g hg => ?_
    rw [XT] at hg
    have e := h0 (((θ p, 1) ^ (k : ℕ))⁻¹ * g) (by simp [Local.Fields.deg_mul, Local.Fields.deg_inv, Local.Fields.deg_pow, hθ, show _ = _ from hg])
    obtain ⟨c, hc⟩ := isConj_iff.1 ((h1 (θ p, 1) (hθ p)).pow k)
    simp only [map_mul, map_inv, map_pow, inv_mul_eq_one] at e
    rw [e, ← map_pow] at hc
    show φ (j p g) = _ * 1
    rw [mul_one, ← eπ, ← eπ]
    refine (congrArg (fun x => x.val.trace) hc).symm.trans ?_
    simp only [Submonoid.coe_mul]
    rw [Matrix.trace_mul_cycle, ← Submonoid.coe_mul, inv_mul_cancel, OneMemClass.coe_one, one_mul]; rfl

theorem induce {Θ : Theta L} {N : Cover Θ Z} (Λ : Labels N K) {φ γ} (h : TraceMatchesFrobenius Λ.IsFrob φ γ) :
    ∃ ψ : C(Z, ℂ), ⇑ψ = ind φ ∧ (∃ n, IsChar n ψ) ∧ ∀ᶠ p in cofinite, ∀ k : ℕ+, ψ (frob N p ^ (k : ℕ)) = sm γ p k := by
  obtain ⟨⟨d, hd⟩, hγ⟩ := h
  have o : IsOpen (Λ.group : Set Z) := Λ.2
  have := finite_cosets o
  have := Subgroup.finiteIndex_of_finite_quotient (H := Λ.group)
  let := Fintype.ofFinite (Z ⧸ Λ.group)
  obtain ⟨e, he, h⟩ := Forms.exists_split o hd
  obtain ⟨n, f, hf, h'⟩ := he.isSpectrum
  obtain rfl : f = inducedContinuousMap o φ := funext fun z => pow_one z ▸ (h' z 1).trans (h z 1).symm
  refine ⟨_, rfl, ⟨n, hf⟩, ?_⟩
  filter_upwards [Λ.cycles, Maass.Legs.eventually_primesAbove.2 hγ] with p hc hγ k
  obtain ⟨g, hg, hu⟩ := hc _ (isFrobenius_frob N p)
  choose u hu cu using hu
  have pw (v) : ((g v)⁻¹ * frob N p * g v) ^ primeDegree v.1 = u v := by rw [hu]; simpa using conj_pow (a := (g v)⁻¹)
  refine (Tower.Cycles.ind_eq (π := .id Z) ⟨g, fun _ => rfl, hg⟩ Function.surjective_id (fun v => primeDegree_pos v.1) pw
    (by rintro w _ rfl; exact ⟨w.2, rfl⟩) hd.map_conj (IsConj.refl _)).trans ?_
  rw [sm, show {v : RamanujanSelberg.Pl K | ((p : ℕ) : 𝓞 K) ∈ v.asIdeal} = ↑(Maass.Legs.primesAbove K p) from Set.ext fun _ => Maass.Legs.mem_primesAbove.symm, finsum_mem_coe_finset,
    ← Finset.sum_coe_sort (Maass.Legs.primesAbove K p)]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [← hγ v v.2 (u v) ⟨cu v, p, _, v.2, by simpa using (isFrobenius_frob N p).conj (g v)⁻¹, (pw v).symm⟩]
  rfl

open scoped Classical in
theorem ps_inj {a b : Multiset ℂ} (h : ∀ j, LanglandsGroupStatements.FunctorialLifts₂.ps j a = LanglandsGroupStatements.FunctorialLifts₂.ps j b) : a = b := by
  have f : ∀ (c : Multiset ℂ) j, 0 < j → LanglandsGroupStatements.FunctorialLifts₂.ps j (c.filter (· ≠ 0)) = LanglandsGroupStatements.FunctorialLifts₂.ps j c := fun c j hj => by
    induction c using Multiset.induction_on with
    | empty => rfl
    | cons z c ih => by_cases z = 0 <;> simp_all [LanglandsGroupStatements.FunctorialLifts₂.ps, hj.ne']
  have e : a.filter (· ≠ 0) = b.filter (· ≠ 0) := Main.Top.vandermonde_moment_uniqueness.2 _ _ (by simp) fun j hj => (f a j hj).trans ((h j).trans (f b j hj).symm)
  have s : ∀ c : Multiset ℂ, c = c.filter (· ≠ 0) + .replicate (c.count 0) 0 := fun c => by
    rw [← Multiset.filter_eq', add_comm, Multiset.filter_add_not]
  have c : a.card = b.card := by simpa [LanglandsGroupStatements.FunctorialLifts₂.ps] using h 0
  rw [s a, s b, e] at c ⊢
  simp only [Multiset.card_add, Multiset.card_replicate, add_right_inj] at c
  rw [c]

theorem sm_eq_ps_of_mem_asIdeal (γ : Sys ℚ) {p : Nat.Primes} {w : Pl ℚ} (h : ((p : ℕ) : 𝓞 ℚ) ∈ w.asIdeal) (j : ℕ) : sm γ p j = LanglandsGroupStatements.FunctorialLifts₂.ps j (γ w) := by
  obtain ⟨e, he⟩ := Main.Top.rational_places_aux_one
  have : {v : Pl ℚ | ((p : ℕ) : 𝓞 ℚ) ∈ v.asIdeal} = {e p} := Set.ext <| e.surjective.forall.2 fun l => by
    rw [Set.mem_ofPred, ((he l).2 p).1, Nat.prime_dvd_prime_iff_eq l.2 p.2, Set.mem_singleton_iff, e.apply_eq_iff_eq, Nat.Primes.coe_nat_inj]
  obtain rfl : w = e p := this.subset h
  rw [sm, this, finsum_mem_singleton]
  simp [LanglandsGroupStatements.primeDegreeK, (he p).1, ArithmeticFunction.cardFactors_apply_prime p.2]

theorem frobenius [Sheaves L] [Places L] {S : FiniteCoverTheory.Stage L Z} {k : IntermediateField ℚ Qbar} [NumberField k] {e : k ≃+* K} {Λ : Labels S.E.toCover K} (h : S.FrobeniusCompatibleLabels e Λ)
    (A : Finset Qbar) : ∀ᶠ v in cofinite, ∀ u, Λ.IsFrob v u → ∃ (σ : GalQ) (P : Ideal (𝓞 Qbar)), (∀ a ∈ A, S.T.galois u a = σ a) ∧ P.IsPrime ∧
      P.comap (RingOfIntegers.mapRingHom ((algebraMap k Qbar).comp e.symm.toRingHom)) = v.asIdeal ∧ ∀ x : 𝓞 Qbar, σ • x - x ^ Ideal.absNorm v.asIdeal ∈ P := by
  let E := (FiniteGaloisIntermediateField.adjoin ℚ (A : Set Qbar)).toIntermediateField
  have := QuotientGroup.discreteTopology E.fixingSubgroup_isOpen
  let f : Λ.group →ₜ* GalQ ⧸ E.fixingSubgroup :=
    (ContinuousMonoidHom.comp ⟨QuotientGroup.mk' _, QuotientGroup.continuous_mk⟩ S.T.galois).comp ⟨Λ.group.subtype, continuous_subtype_val⟩
  have hI := Motives.eventually_inertia_le E
  rw [← Nat.cofinite_eq_atTop] at hI
  have h2 : ∀ᶠ v in cofinite, ∃ u 𝔭 σ, Λ.IsFrob v u ∧ 𝔭.asIdeal = v.asIdeal.comap (RingOfIntegers.mapRingEquiv e) ∧ SlidingFunctions.IsFrobAt (k := k) 𝔭 σ ∧ σ.1 = f u :=
    Maass.Legs.eventually_primesAbove.1 <| (h.2.and (Nat.Primes.coe_nat_injective.tendsto_cofinite.eventually hI)).mono fun p ⟨a, b⟩ v hv =>
      let ⟨_, u, 𝔭, σ, _, _, c, d, e, f⟩ := a v hv; ⟨u, 𝔭, σ, c, d, e, QuotientGroup.eq.2 (b p.2 f)⟩
  filter_upwards [h2, Λ.eventually_conj f Motives.Local.noSmall_discrete] with v ⟨u₀, 𝔭, σ, h0, h𝔭, ⟨P, pP, ov, fr⟩, hσ⟩ hc u hu
  obtain ⟨g, hg⟩ := hc _ _ h0 hu
  let γ : GalQ := S.T.galois g
  rw [map_mul, map_mul, map_inv, ← hσ] at hg
  have hg : (S.T.galois u)⁻¹ * (γ * σ * γ⁻¹) ∈ E.fixingSubgroup := QuotientGroup.eq.1 hg
  refine ⟨γ * σ * γ⁻¹, P.comap (MulSemiringAction.toRingHom _ _ γ⁻¹), fun a ha => ?_, inferInstance, Ideal.ext fun a => ?_, fun x => ?_⟩
  · exact (inv_smul_eq_iff.1 ((mul_smul ..).symm.trans (hg ⟨a, FiniteGaloisIntermediateField.subset_adjoin ℚ _ ha⟩))).symm
  · obtain ⟨a, rfl⟩ := (RingOfIntegers.mapRingEquiv e).surjective a
    rw [← Ideal.mem_comap (K := v.asIdeal), ← h𝔭, ov.over, Ideal.mem_comap, Ideal.mem_comap, Ideal.mem_comap]
    refine Iff.of_eq (congrArg (· ∈ P) (Subtype.ext ?_))
    show γ⁻¹ (e.symm (e a) : k) = (a : k)
    rw [e.symm_apply_apply]
    exact inv_mem ((h.1 g).1 g.2) a
  · have n : SlidingFunctions.normOf 𝔭 = Ideal.absNorm v.asIdeal :=
      Nat.card_congr (Ideal.quotientEquiv _ _ (RingOfIntegers.mapRingEquiv e) (by rw [h𝔭]; exact (Ideal.map_comap_of_surjective _ (RingOfIntegers.mapRingEquiv e).surjective _).symm)).toEquiv
    simpa [mul_smul, smul_sub, n] using fr (γ⁻¹ • x)
end Mod
end GeneralLinearForms.Local
