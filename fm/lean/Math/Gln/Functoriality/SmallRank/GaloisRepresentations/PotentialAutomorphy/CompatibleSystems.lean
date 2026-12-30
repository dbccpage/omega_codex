import Gln.Functoriality.SmallRank.Statements.AutomorphicRepresentations.CompatibleSystems
import Gln.Functoriality.SmallRank.GaloisRepresentations.Automorphy.SolubleDescent
import Gln.Functoriality.SmallRank.GaloisRepresentations.Automorphy.QuadraticDescent
import Gln.Functoriality.SmallRank.GaloisRepresentations.Basics.FrobeniusEigenvalues
import Gln.Functoriality.SmallRank.ClassFieldTheory.AlgebraicCharacters.HodgeTateCharacters
import Gln.Functoriality.SmallRank.PadicHodgeTheory.AdmissibleRepresentations.OrdinaryLifts
open NumberField IsDedekindDomain Matrix Filter Polynomial
open scoped Pointwise Classical
set_option linter.unusedSectionVars false
noncomputable section
namespace AutomorphicRepresentationsGL.LB
open CharactersWithLocalConditions AutomorphyLiftingStatement WeilDeligneTheory
variable {n : ℕ}
theorem ex_emb {M : Type} [Field M] [NumberField M] (l : ℕ) [Fact l.Prime] (lam : HeightOneSpectrum (𝓞 M))
    (h : (l : 𝓞 M) ∈ lam.asIdeal) : ∃ e : M →+* Ql l, ∀ a : 𝓞 M, a ∈ lam.asIdeal ↔ ‖e a‖ < 1 := by
  let u : M →+* Qb := (IsAlgClosed.lift (R := ℚ) (S := M) (M := Qb)).toRingHom
  let _ : Algebra (𝓞 M) Zb := (RingOfIntegers.mapRingHom u).toAlgebra
  have : Algebra.IsIntegral (𝓞 M) Zb := ⟨fun x => (Algebra.IsIntegral.isIntegral (R := ℤ) x).tower_top⟩
  have := lam.isMaximal
  obtain ⟨P, hP, ho⟩ := Ideal.exists_ideal_over_maximal_of_isIntegral (S := Zb) lam.asIdeal (fun a ha => by
    have : u a = 0 := congrArg Subtype.val (RingHom.mem_ker.1 ha)
    rw [show a = 0 from Subtype.ext ((map_eq_zero u).1 this)]; exact zero_mem _)
  obtain ⟨j, hj⟩ := (PadicHodge.trans l).ex P hP (by
    rw [← ho, Ideal.mem_comap, map_natCast] at h; exact h)
  exact ⟨j.comp u, fun a => by rw [← ho, Ideal.mem_comap]; exact hj _⟩
theorem ex_iota {A : Type} [Field A] [CharZero A] [Algebra.IsAlgebraic ℚ A] (l : ℕ) [Fact l.Prime]
    (e : A →+* Ql l) (i : A →+* ℂ) : ∃ ι : Ql l ≃+* ℂ, ι.symm.toRingHom.comp i = e := by
  obtain ⟨ι⟩ := CellEstimates.HeckeCongruences.exists_iota l
  obtain ⟨σ, h⟩ := aut_ext (ι.toRingHom.comp e) i
  exact ⟨ι.trans σ, RingHom.ext fun a => (ι.trans σ).symm_apply_eq.2 (h a).symm⟩
theorem dens_inter {L L' : Set ℕ} (h : HasDirichletDensityOne L) (h' : HasDirichletDensityOne L') : HasDirichletDensityOne (L ∩ L') := by
  have z := den_zero_of_le h one_pos (den_compl h) (den_compl h')
  have := (tendsto_const_nhds (x := (1 : ℝ))).sub z
  rw [sub_zero] at this
  refine this.congr' ?_
  filter_upwards [ev_sum h one_pos] with s hs
  rw [primeIdealZetaSum_univ₂, primeIdealZetaSum_eq_tsum_indicator₂, primeIdealZetaSum_eq_tsum_indicator₂, eq_div_iff hs.2.ne', sub_mul, div_mul_cancel₀ _ hs.2.ne', one_mul,
    ← hs.1.tsum_sub (hs.1.indicator _)]
  congr 1; funext v
  by_cases h1 : Ideal.absNorm v.asIdeal ∈ L <;> by_cases h2 : Ideal.absNorm v.asIdeal ∈ L' <;> simp [h1, h2]
theorem dens_all {I : Type} [Finite I] [Nonempty I] {L : I → Set ℕ} (h : ∀ i, HasDirichletDensityOne (L i)) :
    ∃ L', HasDirichletDensityOne L' ∧ ∀ i, L' ⊆ L i := by
  have := Fintype.ofFinite I
  suffices ∀ s : Finset I, ∃ L', HasDirichletDensityOne L' ∧ ∀ i ∈ s, L' ⊆ L i from
    (this Finset.univ).imp fun _ h => ⟨h.1, fun i => h.2 i (Finset.mem_univ _)⟩
  intro s
  induction s using Finset.induction_on with
  | empty => exact ⟨_, h (Classical.arbitrary I), by simp⟩
  | insert a s _ ih =>
    obtain ⟨L', d, e⟩ := ih
    refine ⟨_, dens_inter (h a) d, fun i hi => ?_⟩
    rcases Finset.mem_insert.1 hi with rfl | hi
    exacts [Set.inter_subset_left, Set.inter_subset_right.trans (e i hi)]
variable {k : Fld} [NumberField k]
theorem natCast_mem_iff_of_under {v : HeightOneSpectrum (𝓞 k)} {P : Ideal Zb} (ho : P.under (𝓞 k) = v.asIdeal) {p : ℕ} :
    (p : Zb) ∈ P ↔ (p : 𝓞 k) ∈ v.asIdeal := by
  rw [← ho, Ideal.under_def, Ideal.mem_comap, map_natCast]
abbrev pv (k : Fld) [NumberField k] (P : Ideal Zb) (hP : P.IsMaximal) : HeightOneSpectrum (𝓞 k) := (ptk k P hP).v
theorem mem_pt {P hP} {p : ℕ} : (p : 𝓞 k) ∈ (pv k P hP).asIdeal ↔ (p : Zb) ∈ P :=
  (natCast_mem_iff_of_under (ptk k P hP).ov).symm
theorem natCast_mem_point_iff {v : HeightOneSpectrum (𝓞 k)} {p : ℕ} : (p : Zb) ∈ (ptV k v).P ↔ (p : 𝓞 k) ∈ v.asIdeal :=
  natCast_mem_iff_of_under (ptV k v).ov
def PrimesOverFinset₂ (k : Fld) [NumberField k] (B : Finset ℕ) : Finset (HeightOneSpectrum (𝓞 k)) :=
  Set.Finite.toFinset (s := {v | ∃ p ∈ B, p.Prime ∧ (p : 𝓞 k) ∈ v.asIdeal})
    (((B.filter Nat.Prime).finite_toSet.biUnion (t := fun p : ℕ =>
      {v : HeightOneSpectrum (𝓞 k) | v.asIdeal ∣ Ideal.span {(p : 𝓞 k)}})
      fun p hp => Ideal.finite_factors (I := Ideal.span {(p : 𝓞 k)}) (by
        rw [Ne, Ideal.zero_eq_bot, Ideal.span_singleton_eq_bot, Nat.cast_eq_zero]
        exact (Finset.mem_filter.1 hp).2.ne_zero)).subset fun v ⟨p, a, b, c⟩ =>
      Set.mem_biUnion (Finset.mem_filter.2 ⟨a, b⟩) (Ideal.dvd_span_singleton.2 c))
theorem off_pt {B P hP} : pv k P hP ∉ PrimesOverFinset₂ k B ↔ Off B P := by
  simp [PrimesOverFinset₂, Off, mem_pt]
theorem not_mem_badPlaces_iff {B v} : v ∉ PrimesOverFinset₂ k B ↔ Off B (ptV k v).P := by
  simp [PrimesOverFinset₂, Off, natCast_mem_point_iff]
theorem ex_l (P : Ideal Zb) (hP : P.IsMaximal) : ∃ l : ℕ, l.Prime ∧ (l : Zb) ∉ P := by
  by_contra! h
  have := sub_mem (h 3 Nat.prime_three) (h 2 Nat.prime_two)
  norm_num at this
  exact hP.ne_top ((Ideal.eq_top_iff_one P).2 this)
instance instNumberFieldSubtypeComplexMemIntermediateFieldRatOfFiniteDimensional (M : IntermediateField ℚ ℂ) [FiniteDimensional ℚ M] : NumberField M :=
  { to_finiteDimensional := inferInstance }
def Body (k : Fld) (R : ∀ (l : ℕ) [Fact l.Prime], (Ql l ≃+* ℂ) → Rep n (Ol l))
    (H : (k →+* ℂ) → Multiset ℤ) (B : Finset ℕ) (Q : Ideal Zb → ℂ[X]) : Prop :=
  ∀ (l : ℕ) [Fact l.Prime] ι, IsRep (Gal k) (R l ι) ∧
      IsSemisimpleOn₂ (Gal k) (gen (R l ι)) ∧ ∀ P : Ideal Zb, P.IsMaximal →
        ((l : Zb) ∉ P → Off B P → Unram k P (gen (R l ι)) ∧ ∀ φ, IsFrob k P φ →
          (gen (R l ι) φ⁻¹).val.charpoly.map ι.toRingHom = Q P) ∧
        ((l : Zb) ∈ P → PadicHodge.deRhamWithHodgeTateWeights n l k P (R l ι)
            (fun j => H (ι.toRingHom.comp (j.comp (algebraMap k Qb)))) ∧
          (Off B P → PadicHodge.cris n l k P (R l ι)))
variable {R : ∀ (l : ℕ) [Fact l.Prime], (Ql l ≃+* ℂ) → Rep n (Ol l)} {H : (k →+* ℂ) → Multiset ℤ}
  {B : Finset ℕ} {q : Ideal Zb → ℂ[X]} (h : Body k R H B q)
include h
theorem Body.charpoly_frobenius_inv_eq₂ {l : ℕ} [Fact l.Prime] (ι) {P} (hP) (o : Off B P) (nl : (l : Zb) ∉ P) {φ} (hφ : IsFrob k P φ) :
    (gen (R l ι) φ⁻¹).val.charpoly.map ι.toRingHom = q (ptV k (pv k P hP)).P := by
  let x := ptV k (pv k P hP)
  obtain ⟨s, s1, s2⟩ : ∃ s ∈ Gal k, P = s • x.P := ⟨_, weil.mv x (ptk k P hP) le_rfl (ptk k P hP).ov⟩
  have t : GaloisRepresentationBasics.Tr s k k := fun g => by
    rw [mul_mem_cancel_right (inv_mem s1), mul_mem_cancel_left s1]
  have := x.max
  have f : IsFrob k x.P (s⁻¹ * φ * s) := t.frob.1 (by rw [← s2]; exact hφ)
  have r := (isRep_genericFibre (h l ι).1).1
  rw [← (((h l ι).2.2 _ x.max).1 (fun c => nl (mem_pt.1 (natCast_mem_point_iff.1 c))) (not_mem_badPlaces_iff.1 (off_pt.2 o))).2 _ f,
    show (s⁻¹ * φ * s)⁻¹ = s⁻¹ * φ⁻¹ * s by group, r _ (mul_mem (inv_mem s1) (inv_mem hφ.1)) _ s1,
    r _ (inv_mem s1) _ (inv_mem hφ.1), r.inv s1, Units.val_mul, Units.val_mul, coe_units_inv,
    charpoly_units_conj']
theorem Body.fr {l : ℕ} [Fact l.Prime] (ι) : HasFr k ι (gen (R l ι)) fun P => (q P).roots :=
  (ForAlmostAllPrimes₂.and ⟨B, fun _ _ o => o⟩ (ae_off l Fact.out)).mono fun P hP o => by
    obtain ⟨u, c⟩ := ((h l ι).2.2 P hP).1 o.2 o.1
    refine ⟨u, fun φ hφ => ?_⟩
    beta_reduce
    rw [← c φ hφ]
    exact (prod_multiset_X_sub_C_of_monic_of_roots_card_eq ((charpoly_monic _).map _)
      IsAlgClosed.card_roots_eq_natDegree).symm
variable {M : IntermediateField ℚ ℂ} [FiniteDimensional ℚ M] (hq : ∀ P i, (q P).coeff i ∈ M) (K : GaloisRepresentationFacts) (Q : PadicHodgeFacts)
include hq K
theorem Body.iso {l : ℕ} [Fact l.Prime] {ι ι' : Ql l ≃+* ℂ} (e : ∀ a ∈ M, ι.symm a = ι'.symm a) :
    Iso (Gal k) (gen (R l ι)) (gen (R l ι')) := by
  have := (K.fr n l k ι _ _ inferInstance (isRep_genericFibre (h l ι).1) (h.fr ι)).2.2.2.2.2.2.2 (ι.symm.trans ι')
  rw [show ι.trans (ι.symm.trans ι') = ι' by ext; simp] at this
  refine K.bn n l k ι' _ _ _ inferInstance (isRep_genericFibre (h l ι).1) (isRep_genericFibre (h l ι').1) (h l ι).2.1 (h l ι').2.1 ?_ (h.fr ι')
  rwa [show (fun P => (q P).roots.map (ι.symm.trans ι')) = fun P => (q P).roots from
    funext fun P => roots_fix fun i => by simp [e _ (hq _ i)]] at this
include Q
omit hq K in
theorem Body.ht {l : ℕ} [Fact l.Prime] (ι) {r} (e : Iso (Gal k) (gen (R l ι)) r) (τ) :
    PadicHodge.ht k r τ = H (ι.toRingHom.comp τ) :=
  (Q.ht n l k _ r (fun τ => H (ι.toRingHom.comp τ)) e fun P hP hl => (((h l ι).2.2 P hP).2 hl).1).2 τ
theorem Body.inv {σ : ℂ ≃+* ℂ} (e : ∀ a ∈ M, σ a = a) (τ) : H (σ.toRingHom.comp τ) = H τ := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨ι⟩ := CellEstimates.HeckeCongruences.exists_iota 2
  have i := h.iso hq K (ι := ι) (ι' := ι.trans σ) fun a ha => by simp [σ.symm_apply_eq.2 (e a ha).symm]
  have := (h.ht Q _ (.refl _ _) (ι.symm.toRingHom.comp τ)).symm.trans (h.ht Q ι i (ι.symm.toRingHom.comp τ))
  convert this using 2 <;> ext <;> simp
omit h hq K Q in
def uM (M : IntermediateField ℚ ℂ) : AlgebraicClosure M →ₐ[M] ℂ := IsAlgClosed.lift
theorem Body.sys (c : ∀ τ, (H τ).card = n) (ι : ∀ (l : ℕ) [Fact l.Prime], HeightOneSpectrum (𝓞 M) → Ql l ≃+* ℂ)
    (E : Emb M) (hE : ∀ (l : ℕ) [Fact l.Prime] lam, (ι l lam).symm.toRingHom.comp M.val.toRingHom = E.e l lam) :
    ∃ Qv : HeightOneSpectrum (𝓞 k) → M[X], (∀ v, (Qv v).map M.val.toRingHom = q (ptV k v).P) ∧
      Sys.IsWeaklyCompatibleSystem E ⟨PrimesOverFinset₂ k B, Qv, fun l _ lam => R l (ι l lam), fun τ => H ((uM M).toRingHom.comp τ)⟩ := by
  choose Qv hQ using fun v : HeightOneSpectrum (𝓞 k) => (mem_lifts (f := M.val.toRingHom) (q (ptV k v).P)).1
    ((lifts_iff_coeff_lifts _).2 fun i => ⟨⟨_, hq _ i⟩, rfl⟩)
  refine ⟨Qv, hQ, fun v hv => ?_, fun l _ lam _ => ⟨(h l _).1, (h l _).2.1⟩, fun l _ lam _ P hP o nl => ?_,
    fun l _ lam _ P hP hl => ⟨⟨_, (((h l _).2.2 P hP).2 hl).1⟩,
      fun o => (((h l _).2.2 P hP).2 hl).2 (off_pt.1 o)⟩, fun τ => c _, fun l _ lam _ j hj τ => ?_⟩
  · obtain ⟨l, hl, nl⟩ := ex_l _ (ptV k v).max
    have : Fact l.Prime := ⟨hl⟩
    have := (ptV k v).max
    obtain ⟨φ, hφ⟩ := ex_frob k (ptV k v).P
    obtain ⟨ι₀⟩ := CellEstimates.HeckeCongruences.exists_iota l
    have e := ((((h l ι₀).2.2 _ this).1 nl (not_mem_badPlaces_iff.1 hv)).2 φ hφ).trans (hQ v).symm
    have m : ((Qv v).map M.val.toRingHom).Monic := e ▸ (charpoly_monic _).map _
    refine ⟨monic_of_injective M.val.toRingHom.injective m, ?_⟩
    rw [← natDegree_map_eq_of_injective M.val.toRingHom.injective, ← e,
      natDegree_map_eq_of_injective ι₀.toRingHom.injective, charpoly_natDegree_eq_dim, Fintype.card_fin]
  · refine ⟨(((h l _).2.2 P hP).1 nl (off_pt.1 o)).1, fun φ hφ => ?_⟩
    have := congrArg (Polynomial.map (ι l lam).symm.toRingHom) ((h.charpoly_frobenius_inv_eq₂ (ι l lam) hP (off_pt.1 o) nl hφ).trans (hQ _).symm)
    rw [Polynomial.map_map, Polynomial.map_map, hE] at this
    simpa using this
  · have := Algebra.IsAlgebraic.trans ℚ M (AlgebraicClosure M)
    obtain ⟨σ, hσ⟩ := aut_ext (uM M).toRingHom ((ι l lam).toRingHom.comp j)
    refine (h.ht Q _ (.refl _ _) _).trans (Eq.trans ?_ (h.inv hq K Q (σ := σ) (fun a ha => ?_) _))
    · congr 1; ext a; simpa using (hσ (τ a)).symm
    · have := hσ (algebraMap M _ ⟨a, ha⟩)
      have e := DFunLike.congr_fun (hj.trans (hE l lam).symm) ⟨a, ha⟩
      simp at this e
      rw [this, e]; simp
end AutomorphicRepresentationsGL.LB
