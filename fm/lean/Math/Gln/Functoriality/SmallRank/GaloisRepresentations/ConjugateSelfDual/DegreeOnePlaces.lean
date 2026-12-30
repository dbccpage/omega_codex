import Gln.Functoriality.SmallRank.AutomorphicForms.WeightCongruences.NewtonIdentities
import Gln.ForMathlib.Compatibility.MemLp
import Gln.Functoriality.SmallRank.GaloisRepresentations.ConjugateSelfDual.UnramifiedCMExtension
import Gln.Functoriality.SmallRank.ClassFieldTheory.CyclicExtensions.GrunwaldPrimeDegree
open NumberField IsDedekindDomain Polynomial
open scoped Classical Pointwise
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitaryTraceFormula.GaloisLimitDegreeOne
open CharactersWithLocalConditions AutomorphyLiftingStatement WeilDeligneTheory AutomorphicRepresentationsGL UnitarySimilitudeShimura UnitarySimilitudeShimura.Cg UnitarySimilitudeShimura.FromSplitPrimes
variable {N l : ℕ} [Fact l.Prime]

theorem lim2 {k : Fld} [NumberField k] (ι : Ql l ≃+* ℂ) (hN : 0 < N)
    (Good : Pl k → Ideal Zb → Prop) (α : Pl k × ℕ → Ol l) (J : ℕ → Type) [∀ m, Fintype (J m)]
    (b : ∀ m, J m → Pl k × ℕ → Ol l) (r : ∀ m, J m → Rep N (Ol l))
    (hd : (Gal k : Set G) ⊆ closure {g | ∃ (w : Pl k) (v : Over k w) (φ : G), Good w v.P ∧ IsFrob k v.P φ ∧
      g = φ⁻¹})
    (hr : ∀ m j, IsRep (Gal k) (r m j))
    (hf : ∀ m j (w : Pl k) (v : Over k w), Good w v.P →
      HasFrobeniusCharpoly ι k v.P (r m j) (hpoly N (qw w) fun i => ι (b m j (w, i))))
    (hc : ∀ m Q, (∀ j, MvPolynomial.eval (b m j) Q = 0) → (l : Ol l) ^ m ∣ MvPolynomial.eval α Q)
    (E' : IntermediateField ℚ_[l] (Ql l)) (fE : FiniteDimensional ℚ_[l] E')
    (hE : ∀ (w : Pl k) (v : Over k w), Good w v.P → ((α (w, 1) : Ol l) : Ql l) ∈ E') :
    ∃ R : Rep N (Ol l), IsRep (Gal k) R ∧ IsSemisimpleOn₂ (Gal k) (gen R) ∧
      (∀ Q : MvPolynomial ((Pl k × ℕ) ⊕ Gal k) (Ql l),
        (∀ m j, MvPolynomial.eval (fun i => ((Sum.elim (b m j) fun g : Gal k => (r m j g).val.trace) i : Ql l)) Q
          = 0) →
        MvPolynomial.eval (fun i => ((Sum.elim α fun g : Gal k => (R g).val.trace) i : Ql l)) Q = 0) ∧
      (∀ (w : Pl k) (v : Over k w), Good w v.P → HasFrobeniusCharpoly ι k v.P R (hpoly N (qw w) fun i => ι (α (w, i)))) ∧
      ∀ σ ∈ Gal k, (∀ m j, r m j σ = 1) → R σ = 1 := by
  set D : Set G := {g | ∃ (w : Pl k) (v : Over k w) (φ : G), Good w v.P ∧ IsFrob k v.P φ ∧ g = φ⁻¹} with hDdef
  let P : G → MvPolynomial (Pl k × ℕ) (Ol l) := fun g =>
    if h : g ∈ D then MvPolynomial.X (h.choose, 1) else 0
  have sub : D ⊆ Gal k := by
    rintro g ⟨w, v, φ, -, hφ, rfl⟩; exact inv_mem hφ.1
  have htr : ∀ d ∈ D, ∀ m j, (r m j d).val.trace = MvPolynomial.eval (b m j) (P d) := by
    intro d hdD m j
    simp only [P, dif_pos hdD, MvPolynomial.eval_X]
    obtain ⟨v, φ, g1, g2, e⟩ := hdD.choose_spec
    subst e; exact frob_tr hN (hf m j _ v g1) g2
  have hE' : ∀ d ∈ D, ((MvPolynomial.eval α (P d) : Ol l) : Ql l) ∈ E' := by
    intro d hdD
    simp only [P, dif_pos hdD, MvPolynomial.eval_X]
    obtain ⟨v, φ, g1, -, -⟩ := hdD.choose_spec
    exact hE _ v g1
  obtain ⟨R, h1, h2, h3, h4⟩ := UnitarySimilitudeShimura.lim l N k (Pl k × ℕ) α J r b D P sub hd hr hc htr ⟨E', fE, hE'⟩
  have h3' : ∀ Q : MvPolynomial ((Pl k × ℕ) ⊕ Gal k) (Ol l), (∀ mj : Σ m, J m,
      MvPolynomial.eval (Sum.elim (b mj.1 mj.2) fun g : Gal k => (r mj.1 mj.2 g).val.trace) Q = 0) →
      MvPolynomial.eval (Sum.elim α fun g : Gal k => (R g).val.trace) Q = 0 :=
    fun Q hQ => h3 Q fun m j => hQ ⟨m, j⟩
  have pq : ∀ Q : MvPolynomial ((Pl k × ℕ) ⊕ Gal k) (Ql l),
      (∀ m j, MvPolynomial.eval (fun i => ((Sum.elim (b m j) fun g : Gal k => (r m j g).val.trace) i : Ql l)) Q
        = 0) →
      MvPolynomial.eval (fun i => ((Sum.elim α fun g : Gal k => (R g).val.trace) i : Ql l)) Q = 0 :=
    fun Q hQ => mvPolynomial_eval_eq_zero_of_limit h3' Q fun mj => hQ mj.1 mj.2
  refine ⟨R, h1, h2, pq, fun w v good => ⟨fun g hg => h4 g hg.2 fun m j => (hf m j w v good).1 g hg,
    fun φ hφ => ?_⟩, h4⟩
  have gφ : φ⁻¹ ∈ Gal k := inv_mem hφ.1
  let φ' : Gal k := ⟨φ⁻¹, gφ⟩
  have key : (gen R φ⁻¹).val.charpoly = hpoly N (qw w) (fun i => (α (w, i) : Ql l)) := by
    rw [charpoly_eq_heckePolynomial_iff]
    intro n hn
    let Q : MvPolynomial ((Pl k × ℕ) ⊕ Gal k) (Ql l) :=
      MvPolynomial.rename (fun i => Sum.inr (φ' ^ i)) (UnitarySimilitudeShimura.IdempotentLifting₂.E (Ql l) n) -
        MvPolynomial.C ((qw w : Ql l) ^ (n * (n - 1) / 2)) * MvPolynomial.X (Sum.inl (w, n))
    have hQ := pq Q fun m j => by
      have c := (charpoly_eq_heckePolynomial_iff _ _ _).1 (charpoly_eq_heckePolynomial_of_map (t := fun i => (b m j (w, i) : Ql l)) ((hf m j w v good).2 φ hφ)) n hn
      rw [eval_E (hr m j).1 gφ] at c
      simp only [Q, map_sub, map_mul, MvPolynomial.eval_rename, MvPolynomial.eval_C, MvPolynomial.eval_X,
        Function.comp_def, Sum.elim_inl, Sum.elim_inr, φ', Subgroup.coe_pow]
      rw [sub_eq_zero, ← c]
    simp only [Q, map_sub, map_mul, MvPolynomial.eval_rename, MvPolynomial.eval_C, MvPolynomial.eval_X,
      sub_eq_zero, Function.comp_def, Sum.elim_inl, Sum.elim_inr, φ', Subgroup.coe_pow] at hQ
    rw [eval_E h1.1 gφ]
    exact hQ
  rw [key, hpoly_map]
  rfl

theorem not_inert {k : Fld} [NumberField k] [IsCMField k] {P : Ideal Zb} (hP : P.IsMaximal) (hD : Dec P ≤ Gal k) :
    ∀ w : Pl k, w = (pk k P hP).v → conjPlace k w ≠ w := by
  intro w hw e
  obtain ⟨c, hcn, hck⟩ := AutomorphicTensorProduct.exists_cc k
  have e' := congrArg HeightOneSpectrum.asIdeal e
  rw [← UnitarySimilitudeShimura.ImaginaryQuadraticFields₂.cv_eq_cPl_apply, AutomorphicTensorProduct.conjPlace_asIdeal_eq_comap] at e'
  have hund : P.under (𝓞 k) = (c⁻¹ • P).under (𝓞 k) := by
    ext x
    change algebraMap (𝓞 k) Zb x ∈ P ↔ algebraMap (𝓞 k) Zb x ∈ c⁻¹ • P
    rw [Ideal.mem_pointwise_smul_iff_inv_smul_mem, inv_inv]
    have e2 : c • algebraMap (𝓞 k) Zb x = algebraMap (𝓞 k) Zb
        (RingOfIntegers.mapRingHom (IsCMField.complexConj k).toRingEquiv.toRingHom x) :=
      RingOfIntegers.ext (hck (x : k))
    rw [e2]
    have e3 := (Ideal.ext_iff.1 e' x).symm
    subst hw
    exact e3
  obtain ⟨g, hg, e2⟩ := CharactersWithLocalConditions.trans_primes k P (c⁻¹ • P) hund
  have hd : g⁻¹ * c⁻¹ ∈ Dec P := by rw [CharactersWithLocalConditions.mem_Dec, mul_smul, e2, inv_smul_smul]
  have : c⁻¹ ∈ Gal k := by
    have := mul_mem hg (hD hd)
    rwa [mul_inv_cancel_left] at this
  exact hcn (by simpa using inv_mem this)

theorem exists_place_above_prime₂ (k : Fld) [NumberField k] (p : ℕ) [hp : Fact p.Prime] : ∃ w : Pl k, (p : 𝓞 k) ∈ w.asIdeal := by
  have hm : (Ideal.span {(p : ℤ)}).IsMaximal :=
    Int.ideal_span_isMaximal_of_prime p
  have hk : RingHom.ker (algebraMap ℤ (𝓞 k)) ≤ Ideal.span {(p : ℤ)} := by
    rw [(RingHom.injective_iff_ker_eq_bot _).1 (FaithfulSMul.algebraMap_injective ℤ (𝓞 k))]
    exact bot_le
  obtain ⟨Q, hQ, e⟩ := CompatibilityTheory.Ideal.exists_ideal_over_maximal_of_isIntegral (S := 𝓞 k) (Ideal.span {(p : ℤ)}) hk
  have hpm : (p : 𝓞 k) ∈ Q := by
    have : (p : ℤ) ∈ Q.comap (algebraMap ℤ (𝓞 k)) := by rw [e]; exact Ideal.mem_span_singleton_self _
    simpa using this
  have hne : Q ≠ ⊥ := fun h => by
    rw [h, Ideal.mem_bot] at hpm
    exact hp.out.ne_zero (by exact_mod_cast hpm)
  exact ⟨⟨Q, hQ.isPrime, hne⟩, hpm⟩
end UnitaryTraceFormula.GaloisLimitDegreeOne
