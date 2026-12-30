import Gln.Functoriality.SmallRank.AutomorphicForms.BrauerDescent.Statement
import Gln.Functoriality.SmallRank.Statements.CMFields.TensorSymmetricPowers
import Gln.Functoriality.SmallRank.GaloisRepresentations.SingleFactorLifting.LocalExactness
import Gln.Functoriality.SmallRank.AutomorphicForms.CyclicBaseChange.DegreeOnePlaces
import Gln.Functoriality.SmallRank.AutomorphicForms.UnitarityOfLifts.GaloisActionOnPlaces
import Gln.Functoriality.SmallRank.GaloisRepresentations.FontaineMazurPrimeRank.DescentStatement
import Gln.Functoriality.SmallRank.NumberFields.Towers.CMFields
section
open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial Filter
open AutomorphicRepresentationsGL (Cusp)
set_option linter.unusedSectionVars false
noncomputable section
namespace DworkFamily.BrauerFrobeniusData
open PolarisedDeformation

theorem exN (B : Finset ℕ) : ∃ N : ℕ, N ≠ 0 ∧ ∀ P : Ideal Zb, (N : Zb) ∉ P → Off B P := by
  refine ⟨∏ p ∈ B.filter Nat.Prime, p, Finset.prod_ne_zero_iff.2 fun p hp =>
    (Finset.mem_filter.1 hp).2.ne_zero, fun P h p hp pp c => h ?_⟩
  obtain ⟨m, hm⟩ := Finset.dvd_prod_of_mem (fun p => p) (Finset.mem_filter.2 ⟨hp, pp⟩)
  rw [hm, Nat.cast_mul]
  exact P.mul_mem_right _ c

theorem off_N {N : ℕ} (h0 : N ≠ 0) {P : Ideal Zb} (hP : P.IsPrime) (o : Off N.primeFactors P) : (N : Zb) ∉ P := by
  have key : ∀ m : ℕ, m ≠ 0 → (m : Zb) ∈ P → ∃ p, p.Prime ∧ p ∣ m ∧ (p : Zb) ∈ P := by
    intro m
    induction m using induction_on_primes with
    | zero => exact fun h => absurd rfl h
    | one => exact fun _ h => absurd (by simpa using h) (fun h' : (1 : Zb) ∈ P => hP.ne_top ((Ideal.eq_top_iff_one _).2 h'))
    | prime_mul p a pp ih =>
      intro h0 h
      rw [Nat.cast_mul] at h
      rcases hP.mem_or_mem h with h | h
      · exact ⟨p, pp, dvd_mul_right _ _, h⟩
      · obtain ⟨q, qp, qd, qm⟩ := ih (right_ne_zero_of_mul h0) h
        exact ⟨q, qp, qd.mul_left _, qm⟩
  intro c
  obtain ⟨p, pp, pd, pm⟩ := key N h0 c
  exact o p (Nat.mem_primeFactors.2 ⟨pp, pd, h0⟩) pp pm

theorem ae_N (k : Fld) [NumberField k] {N : ℕ} (h0 : N ≠ 0) : ∀ᶠ v : AutomorphicTensorProduct.Pl k in cofinite,
    ∀ P : Ideal Zb, P.under (𝓞 k) = v.asIdeal → (N : Zb) ∉ P := by
  refine eventually_cofinite.2 ((Ideal.finite_factors (I := Ideal.span {(N : 𝓞 k)}) (by simpa using h0)).subset
    fun v hv => ?_)
  by_contra hn
  exact hv fun P hP a => hn (by
    rw [Set.mem_ofPred, Ideal.dvd_span_singleton, ← hP]; exact (nat_mem_under k P N).2 a)

theorem N_same {k : Fld} {P P' : Ideal Zb} (e : P.under (𝓞 k) = P'.under (𝓞 k)) {N : ℕ} (h : (N : Zb) ∉ P) :
    (N : Zb) ∉ P' := fun c => h ((nat_mem_under k P N).1 (e ▸ (nat_mem_under k P' N).2 c))

section
variable {l n : ℕ} [Fact l.Prime] {F : Fld} [NumberField F] {ι : Ql l ≃+* ℂ} {r : Rep n (Ol l)}

theorem gen_conj (hr : IsHom (Gal F) (gen r)) {g φ : G} (hg : g ∈ Gal F) (hφ : φ ∈ Gal F) :
    (gen r (g⁻¹ * φ * g)⁻¹).val.charpoly = (gen r φ⁻¹).val.charpoly := by
  have e : (g⁻¹ * φ * g)⁻¹ = g⁻¹ * φ⁻¹ * g := by group
  rw [e, hr _ (mul_mem (inv_mem hg) (inv_mem hφ)) _ hg, hr _ (inv_mem hg) _ (inv_mem hφ), hr.inv hg]
  have : ((gen r g)⁻¹ * gen r φ⁻¹ * gen r g).val = (gen r g)⁻¹.val * (gen r φ⁻¹).val * (gen r g).val := by simp
  rw [this, mul_assoc, Matrix.charpoly_mul_comm, mul_assoc, Units.mul_inv, mul_one]

theorem ex_pol (A : Matrix (Fin n) (Fin n) ℂ) : ∃ M, A.charpoly = AutomorphicRepresentationsGL.GaloisRepresentationBasics.pol M :=
  ⟨A.charpoly.roots, by
    have := (IsAlgClosed.splits A.charpoly).eq_prod_roots
    rw [Matrix.charpoly_monic A |>.leadingCoeff, C_1, one_mul] at this
    simpa [AutomorphicRepresentationsGL.GaloisRepresentationBasics.pol] using this⟩

theorem ex_M (hr : IsHom (Gal F) (gen r)) {v : AutomorphicTensorProduct.Pl F}
    (hu : ∀ P : Ideal Zb, P.IsMaximal → P.under (𝓞 F) = v.asIdeal → Unram F P r) :
    ∃ M, ∀ P : Ideal Zb, P.IsMaximal → P.under (𝓞 F) = v.asIdeal → UnramifiedWithFrobeniusCharpoly ι F P r (AutomorphicRepresentationsGL.GaloisRepresentationBasics.pol M) := by
  obtain ⟨P₀, h₀, o₀⟩ := WeilDeligneTheory.exists_over F v
  have := h₀
  obtain ⟨ψ, hψ⟩ := exists_frob F P₀
  obtain ⟨M, hM⟩ := ex_pol (ι.toRingHom.mapMatrix (gen r ψ⁻¹).val)
  refine ⟨M, fun P hP o => ⟨hu P hP o, fun φ hφ => ?_⟩⟩
  have := hP
  obtain ⟨g, hg, rfl⟩ := trans_primes F P₀ P (o₀.trans o.symm)
  have h1 : IsFrob F P₀ (g⁻¹ * φ * g) := by simpa using ClassFieldsTheory.A.frob_conj hφ hg
  have h2 := ClassFieldsTheory.A.frob_eq hψ h1
  have h3 : ψ⁻¹ * (g⁻¹ * φ * g) ∈ Ine P₀ ⊓ Gal F := Subgroup.mem_inf.2 ⟨h2, Subgroup.mul_mem _ (Subgroup.inv_mem _ hψ.1) h1.1⟩
  have h4 : gen r (ψ⁻¹ * (g⁻¹ * φ * g)) = 1 := by
    have := hu P₀ h₀ o₀ _ h3
    simp [gen, this]
  have h5 : gen r (g⁻¹ * φ * g) = gen r ψ := by
    have := hr _ (inv_mem hψ.1) _ h1.1
    rw [h4, hr.inv hψ.1] at this
    exact (inv_mul_eq_one.1 this.symm).symm
  have h6 : gen r (g⁻¹ * φ * g)⁻¹ = gen r ψ⁻¹ := by rw [hr.inv h1.1, hr.inv hψ.1, h5]
  rw [← gen_conj hr hg hφ.1, h6, ← Matrix.charpoly_map]
  exact hM

def FrobeniusMultisetAtPlace (ι : Ql l ≃+* ℂ) (F : Fld) [NumberField F] (r : Rep n (Ol l)) (v : AutomorphicTensorProduct.Pl F) : Multiset ℂ :=
  Classical.epsilon fun M => ∀ P : Ideal Zb, P.IsMaximal → P.under (𝓞 F) = v.asIdeal → UnramifiedWithFrobeniusCharpoly ι F P r (AutomorphicRepresentationsGL.GaloisRepresentationBasics.pol M)

def tv (ι : Ql l ≃+* ℂ) (F : Fld) [NumberField F] (r : Rep n (Ol l)) (e : ℤ) (v : AutomorphicTensorProduct.Pl F) : Multiset ℂ :=
  (FrobeniusMultisetAtPlace ι F r v).map fun a => (GaloisComparison.qq F (WeilDeligneTheory.ptV F v).P : ℂ) ^ (-e) * a

theorem Mv_spec (hr : IsHom (Gal F) (gen r)) {v : AutomorphicTensorProduct.Pl F}
    (hu : ∀ P : Ideal Zb, P.IsMaximal → P.under (𝓞 F) = v.asIdeal → Unram F P r) {P : Ideal Zb} (hP : P.IsMaximal)
    (o : P.under (𝓞 F) = v.asIdeal) : UnramifiedWithFrobeniusCharpoly ι F P r (AutomorphicRepresentationsGL.GaloisRepresentationBasics.pol (FrobeniusMultisetAtPlace ι F r v)) :=
  Classical.epsilon_spec (p := fun M => ∀ P : Ideal Zb, P.IsMaximal → P.under (𝓞 F) = v.asIdeal →
    UnramifiedWithFrobeniusCharpoly ι F P r (AutomorphicRepresentationsGL.GaloisRepresentationBasics.pol M)) (ex_M hr hu) P hP o

theorem unr_down {k : Fld} [NumberField k] (h : F ≤ k) {π : Cusp k (Fin n)} {e : ℤ} (a : IsAttachedIntegerExponent π ι e r) :
    ∃ N : ℕ, N ≠ 0 ∧ ∀ P : Ideal Zb, P.IsMaximal → (N : Zb) ∉ P → Unram F P r := by
  obtain ⟨B, hB⟩ := a.2
  obtain ⟨N₁, h₁, o₁⟩ := exN B
  obtain ⟨N₂, h₂, o₂⟩ := ram_finite k
  refine ⟨N₁ * N₂, mul_ne_zero h₁ h₂, fun P hP c g hg => ?_⟩
  rw [Nat.cast_mul] at c
  have c₁ : (N₁ : Zb) ∉ P := fun d => c (P.mul_mem_right _ d)
  have c₂ : (N₂ : Zb) ∉ P := fun d => c (P.mul_mem_left _ d)
  exact (hB P hP (o₁ P c₁)).2.1 g ⟨hg.1, o₂ P c₂ hg.1⟩

theorem ae_sat {k : Fld} [NumberField k] (h : F ≤ k) (hr : IsHom (Gal F) (gen r)) {π : Cusp k (Fin n)} {e : ℤ}
    (a : IsAttachedIntegerExponent π ι e r) : ∀ᶠ x in cofinite, AutomorphicTensorProduct.sat (π.loc x) = (tv ι F r e (AutomorphicTensorProduct.und h x)).map (· ^ AutomorphicTensorProduct.fd h x) := by
  obtain ⟨N, h0, hN⟩ := unr_down (F := F) h a
  obtain ⟨B, hB⟩ := a.2
  obtain ⟨N₁, h₁, o₁⟩ := exN B
  filter_upwards [ae_N k (mul_ne_zero h0 h₁)] with x hx
  obtain ⟨P, hP, ox⟩ := WeilDeligneTheory.exists_over k x
  obtain rfl : (pt k P hP).v = x := IsDedekindDomain.HeightOneSpectrum.ext ox
  have := hP
  have c := hx P ox
  rw [Nat.cast_mul] at c
  have c₀ : (N : Zb) ∉ P := fun d => c (P.mul_mem_right _ d)
  have c₁ : (N₁ : Zb) ∉ P := fun d => c (P.mul_mem_left _ d)
  have eu : AutomorphicTensorProduct.und h (pt k P hP).v = (pt F P hP).v := ke.under_place_point_of_le F k P hP h
  rw [eu]
  set v := (pt F P hP).v with hv
  have ov : P.under (𝓞 F) = v.asIdeal := rfl
  have hu : ∀ P' : Ideal Zb, P'.IsMaximal → P'.under (𝓞 F) = v.asIdeal → Unram F P' r := fun P' hP' o =>
    hN P' hP' (N_same (ov.trans o.symm) c₀)
  have fr := Mv_spec (ι := ι) hr hu hP ov
  have hq := b6b.residueCard_eq_pow_fd h hP
  set f := AutomorphicTensorProduct.fd h (pt k P hP).v with hf
  obtain ⟨φ, hφ⟩ := exists_frob k P
  have e1 := b6b.charpoly_frobenius_extension_eq_pow h hr fr hq hφ
  have e2 := (hB P hP (o₁ P c₁)).2.2 φ hφ
  rw [b6b.hp_pol] at e2
  have e3 := AutomorphicRepresentationsGL.GaloisRepresentationBasics.pol_inj (e2.symm.trans e1)
  have q0 : (GaloisComparison.qq k P : ℂ) ≠ 0 := by
    have := WeilDeligneTheory.one_lt_residueCard₁₃ k P
    exact_mod_cast (by omega : GaloisComparison.qq k P ≠ 0)
  have eq : GaloisComparison.qq F (WeilDeligneTheory.ptV F v).P = GaloisComparison.qq F P := by
    have e0 : (WeilDeligneTheory.ptV F v).P.under (𝓞 F) = P.under (𝓞 F) := (WeilDeligneTheory.ptV F v).ov.trans ov.symm
    unfold GaloisComparison.qq; rw [e0]
  have e4 : AutomorphicTensorProduct.sat (π.loc (pt k P hP).v) = (FrobeniusMultisetAtPlace ι F r v).map (fun a => (GaloisComparison.qq k P : ℂ) ^ (-e) * a ^ f) := by
    have := congrArg (Multiset.map fun a => (GaloisComparison.qq k P : ℂ) ^ (-e) * a) e3
    rw [Multiset.map_map, Multiset.map_map] at this
    have e5 : ∀ α : ℂ, (GaloisComparison.qq k P : ℂ) ^ (-e) * ((GaloisComparison.qq k P : ℂ) ^ e * α) = α := fun α => by
      rw [← mul_assoc, ← zpow_add₀ q0]; simp
    simp only [Function.comp_def, e5, Multiset.map_id'] at this
    exact this
  have e6 : tv ι F r e v = (FrobeniusMultisetAtPlace ι F r v).map fun a => (GaloisComparison.qq F (WeilDeligneTheory.ptV F v).P : ℂ) ^ (-e) * a := rfl
  rw [e4, e6, Multiset.map_map, eq]
  refine Multiset.map_congr rfl fun a _ => ?_
  simp only [Function.comp_apply, mul_pow, hq, Nat.cast_pow]
  congr 1
  rw [← zpow_natCast, ← zpow_mul, ← zpow_natCast, ← zpow_mul, mul_comm]
end
end DworkFamily.BrauerFrobeniusData
end
end
section
open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial Filter
open AutomorphicRepresentationsGL (Cusp)
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace DworkFamily.BrauerFrobeniusData
open PolarisedDeformation AutomorphicTensorProduct
open LocalHarmonicAnalysis.LinkedSegments (supp)

section
variable {F K : Fld} [NumberField F] [NumberField K]

theorem exists_weakBaseChange_lift (bcw : TotallyRealFunctoriality.WeakBaseChangeRealOrCM) (wops : BaseChangeAndInduction.WeakLiftFormalProperties) (tF : TotallyRealFunctoriality.IsTotallyRealOrCM₂ F) (tK : TotallyRealFunctoriality.IsTotallyRealOrCM₂ K) (h : F ≤ K) :
    ∀ U : Isob F, AutomorphicTensorProduct.Unit U → ∃ A : Isob K, AutomorphicTensorProduct.Unit A ∧ WBC h U A ∧ U.card ≤ A.card := by
  intro U
  induction U using Multiset.induction_on with
  | empty => exact fun _ => ⟨0, fun _ m => absurd m (by simp), by simp [WBC, satI], by simp⟩
  | cons a U ih =>
    intro u
    obtain ⟨A, uA, wA, cA⟩ := ih fun x m => u x (Multiset.mem_cons_of_mem m)
    have ua : AutomorphicTensorProduct.Unit ({a} : Isob F) := fun x m => u x (by
      rw [Multiset.mem_singleton.1 m]; exact Multiset.mem_cons_self _ _)
    obtain ⟨A₁, u₁, w₁⟩ := bcw F K h tF tK {a} ua
    have W := (wops F K h {a} U A₁ A).2 w₁
    have c₁ : 1 ≤ A₁.card := by
      refine Multiset.card_pos.2 fun e => ?_
      have := W.2.1
      rw [e] at this
      have a0 : 0 < a.rk := a.2
      simp only [AutomorphicTensorProduct.rank, Multiset.map_zero, Multiset.sum_zero, Multiset.map_singleton, Multiset.sum_singleton] at this
      omega
    refine ⟨A₁ + A, fun x m => ?_, ?_, ?_⟩
    · rcases Multiset.mem_add.1 m with m | m
      exacts [u₁ x m, uA x m]
    · have := W.1 wA
      rwa [Multiset.singleton_add] at this
    · rw [Multiset.card_cons, Multiset.card_add]; omega

theorem single (bcw : TotallyRealFunctoriality.WeakBaseChangeRealOrCM) (wops : BaseChangeAndInduction.WeakLiftFormalProperties) (smo : BaseChangeAndInduction.UnitaryIsobaricStrongMultiplicityOne) (tF : TotallyRealFunctoriality.IsTotallyRealOrCM₂ F) (tK : TotallyRealFunctoriality.IsTotallyRealOrCM₂ K) (h : F ≤ K)
    {U : Isob F} (u : AutomorphicTensorProduct.Unit U) {π : CF K} (uπ : π.f.Unitary) (hw : WBC h U {π}) : ∃ a, U = {a} := by
  obtain ⟨A, uA, wA, cA⟩ := exists_weakBaseChange_lift bcw wops tF tK h U u
  have up : AutomorphicTensorProduct.Unit ({π} : Isob K) := fun x m => Multiset.mem_singleton.1 m ▸ uπ
  have e : A = {π} := smo K A {π} uA up (by filter_upwards [wA, hw] with x a b; rw [a, b])
  rw [e, Multiset.card_singleton] at cA
  have rk := ((wops F K h U U {π} {π}).2 hw).2.1
  have u0 : U ≠ 0 := fun e => by
    rw [e] at rk
    have a0 : 0 < π.rk := π.2
    simp only [AutomorphicTensorProduct.rank, Multiset.map_zero, Multiset.sum_zero, Multiset.map_singleton, Multiset.sum_singleton] at rk
    omega
  have := Multiset.card_pos.2 u0
  exact Multiset.card_eq_one.1 (by omega)

theorem lift_emb (h : F ≤ K) (τ : F →+* ℂ) : ∃ φ : K →+* ℂ, φ.comp (AutomorphicRepresentationsGL.incl h) = τ := by
  let _ := τ.toAlgebra
  have : Algebra.IsAlgebraic F Qb := Algebra.IsAlgebraic.tower_top (K := ℚ) F
  have : Module.IsTorsionFree F ℂ := DivisionSemiring.to_moduleIsTorsionFree
  let f : Qb →ₐ[F] ℂ := IsAlgClosed.lift
  refine ⟨(f : Qb →+* ℂ).comp (algebraMap K Qb), RingHom.ext fun a => ?_⟩
  exact f.commutes a

variable (pl : AutomorphicTensorProduct.Places) (sf : AutomorphicTensorProduct.SplitF)

theorem conjPlace_conjPlace_of_isCMField [IsCMField K] (sf : AutomorphicTensorProduct.SplitF) (v : AutomorphicTensorProduct.Pl K) : cv (cv v) = v :=
  ((sf K K K le_rfl le_rfl).2.2.2.2.1 v).1

end

section
variable {F : Fld} [NumberField F] {n : ℕ}

theorem spl_data (pl : AutomorphicTensorProduct.Places) (sf : AutomorphicTensorProduct.SplitF) (Q : TotallyRealFunctoriality.QuadraticTowerSquare F) {v : AutomorphicTensorProduct.Pl F} (h1 : SplitIn Q.C₁.le v)
    (h2 : ∀ w, und Q.C₁.le w = v → SplitIn Q.C₂.le w) {x : AutomorphicTensorProduct.Pl Q.k} (hx : und Q.le x = v) :
    fd Q.le x = 1 ∧ ∃ e, BaseChangeAndInduction.IsSplitCompletionIso (AutomorphicRepresentationsGL.incl Q.le) v x e := by
  obtain ⟨e1, e2⟩ := (sf F Q.E Q.k Q.C₁.le Q.C₂.le).1 x
  have hy : und Q.C₁.le (und Q.C₂.le x) = v := e1.symm.trans hx
  have p1 := ((pl F Q.E 2 _ _ _ Q.C₁ Nat.prime_two v).2.2.2.2.2.1 _ hy).2.2.2 h1
  have p2 := ((pl Q.E Q.k 2 _ _ _ Q.C₂ Nat.prime_two _).2.2.2.2.2.1 x rfl).2.2.2 (h2 _ hy)
  obtain ⟨f1, a, ha⟩ := p1
  obtain ⟨f2, b, hb⟩ := p2
  refine ⟨?_, a.trans b, ?_⟩
  · have : fd Q.le x = fd Q.C₁.le (und Q.C₂.le x) * fd Q.C₂.le x := e2
    rw [this, f1, f2, one_mul]
  · exact WeilDeligneTheory.F.Ex.comp hb ha

theorem exact (pl : AutomorphicTensorProduct.Places) (sf : AutomorphicTensorProduct.SplitF) (gl : BaseChangeAndInduction.Glob) (ex : BaseChangeAndInduction.LocalExponentBounds) (Q : TotallyRealFunctoriality.QuadraticTowerSquare F) (hn : 0 < n)
    {ρ : Cusp F (Fin n)} (uρ : ρ.Unitary) {π : Cusp Q.k (Fin n)} (uπ : π.Unitary)
    (he : BaseChangeAndInduction.IsExactAtSplitPlaces Q.le {cf ρ hn} {cf π hn}) {v : AutomorphicTensorProduct.Pl F} (h1 : SplitIn Q.C₁.le v)
    (h2 : ∀ w, und Q.C₁.le w = v → SplitIn Q.C₂.le w) (hs : (ρ.loc v).Sph) {x : AutomorphicTensorProduct.Pl Q.k} (hx : und Q.le x = v) :
    (π.loc x).Sph ∧ sat (π.loc x) = sat (ρ.loc v) := by
  obtain ⟨f1, e, hE⟩ := spl_data pl sf Q h1 h2 hx
  obtain ⟨Z, a1, a2, a3⟩ := BaseChangeAndInduction.UnitarityOfLifts.exists_satake_exponents_lt_half gl ex ρ hn uρ v hs
  have s1 : isobaricSupport ({cf π hn} : Isob Q.k) x = Z.map fun z => BaseChangeAndInduction.ch (BaseChangeAndInduction.nu _ z) := by
    rw [he v x e hE]
    simp only [isobaricSupport, Multiset.singleton_bind]
    rw [a2, Multiset.map_map]
    exact Multiset.map_congr rfl fun z _ => BaseChangeAndInduction.SplitPlaceTransport.pull_nu hE z
  have u1 : AutomorphicTensorProduct.Unit ({cf π hn} : Isob Q.k) := fun y m => Multiset.mem_singleton.1 m ▸ uπ
  have s2 := BaseChangeAndInduction.SplitPlaceTransport.sat_of_sup gl ex u1 a3 s1
  have s3 := BaseChangeAndInduction.SplitPlaceTransport.mem_sph gl a3 s1 _ (Multiset.mem_singleton_self _)
  refine ⟨s3, ?_⟩
  have q : SymplecticTransfer.qv x = SymplecticTransfer.qv v := by
    have := b6b.qv_eq_qv_und_pow_fd Q.le x
    rwa [f1, pow_one, hx] at this
  simp only [satI, Multiset.singleton_bind] at s2
  rw [s2, a1, q]

theorem sat_inv [IsCMField F] (pl : AutomorphicTensorProduct.Places) (sf : AutomorphicTensorProduct.SplitF) (gl : BaseChangeAndInduction.Glob) (ex : BaseChangeAndInduction.LocalExponentBounds) (Q : TotallyRealFunctoriality.QuadraticTowerSquare F) (hn : 0 < n)
    {ρ : Cusp F (Fin n)} (uρ : ρ.Unitary) {π : Cusp Q.k (Fin n)} (cs : IsUnitaryConjSelfDual π)
    (he : BaseChangeAndInduction.IsExactAtSplitPlaces Q.le {cf ρ hn} {cf π hn}) {v : AutomorphicTensorProduct.Pl F} (hsp : Q.Spl {v, cv v}) (hs : (ρ.loc v).Sph)
    (hs' : (ρ.loc (cv v)).Sph) : sat (ρ.loc (cv v)) = (sat (ρ.loc v)).map (·⁻¹) := by
  obtain ⟨uπ, _, hc⟩ := cs
  obtain ⟨x, hx⟩ := ((sf F Q.k Q.k Q.le le_rfl).2.1 v).2.1
  have hx' : und Q.le (cv x) = cv v := by rw [AutomorphicTensorProduct.placeBelow_conjPlace, hx]
  have m1 := hsp v (by simp)
  have m2 := hsp (cv v) (by simp)
  obtain ⟨b1, b2⟩ := exact pl sf gl ex Q hn uρ uπ he m1.1 m1.2.1 hs hx
  obtain ⟨c1, c2⟩ := exact pl sf gl ex Q hn uρ uπ he m2.1 m2.2.1 hs' hx'
  have d1 := (BaseChangeAndInduction.UnitarityOfLifts.sat_dual gl ex π hn uπ x b1).2
  have d2 := (BaseChangeAndInduction.UnitarityOfLifts.spherical_and_satake_conj_below gl ex π hn uπ (IsCMField.complexConj Q.k).toRingEquiv (cv x) c1).2
  have e0 : below (IsCMField.complexConj Q.k).toRingEquiv.toRingHom (cv x) = x := conjPlace_conjPlace_of_isCMField sf x
  rw [e0, hc, d1, b2, c2] at d2
  exact d2.symm

theorem satake_complexConj_eq_satake_dual [IsCMField F] (sf : AutomorphicTensorProduct.SplitF) (gl : BaseChangeAndInduction.Glob) (ex : BaseChangeAndInduction.LocalExponentBounds) (hn : 0 < n) {ρ : Cusp F (Fin n)} (uρ : ρ.Unitary)
    {v : AutomorphicTensorProduct.Pl F} (hs : (ρ.loc v).Sph) (hs' : (ρ.loc (cv v)).Sph)
    (e : sat (ρ.loc (cv v)) = (sat (ρ.loc v)).map (·⁻¹)) :
    sat ((ρ.cj (IsCMField.complexConj F).toRingEquiv).loc v) = sat (ρ.dual.loc v) := by
  have d1 := (BaseChangeAndInduction.UnitarityOfLifts.sat_dual gl ex ρ hn uρ v hs).2
  have d2 := (BaseChangeAndInduction.UnitarityOfLifts.spherical_and_satake_conj_below gl ex ρ hn uρ (IsCMField.complexConj F).toRingEquiv (cv v) hs').2
  have e0 : below (IsCMField.complexConj F).toRingEquiv.toRingHom (cv v) = v := conjPlace_conjPlace_of_isCMField sf v
  rw [e0] at d2
  rw [d1, d2, e]

theorem wt0 [IsCMField F] (bcw : TotallyRealFunctoriality.WeakBaseChangeRealOrCM) (wops : BaseChangeAndInduction.WeakLiftFormalProperties) (smo : BaseChangeAndInduction.UnitaryIsobaricStrongMultiplicityOne) (ibc : BaseChangeAndInduction.InfinitesimalCharacterOfLifts) (Q : TotallyRealFunctoriality.QuadraticTowerSquare F) (hn : 0 < n)
    {ρ : Cusp F (Fin n)} (uρ : ρ.Unitary) {π : Cusp Q.k (Fin n)} (uπ : π.Unitary)
    (wb : WBC Q.le {cf ρ hn} {cf π hn}) (w : π.Wt 0) : ρ.Wt 0 := by
  intro τ
  refine ⟨fun _ _ _ => le_rfl, ?_⟩
  have uA : AutomorphicTensorProduct.Unit ({cf ρ hn} : Isob F) := fun y m => Multiset.mem_singleton.1 m ▸ uρ
  have uB : AutomorphicTensorProduct.Unit ({cf π hn} : Isob Q.k) := fun y m => Multiset.mem_singleton.1 m ▸ uπ
  obtain ⟨A₁, u₁, w₁⟩ := bcw F Q.E Q.C₁.le (Or.inr inferInstance) (Or.inr inferInstance) _ uA
  obtain ⟨A₂, u₂, w₂⟩ := bcw Q.E Q.k Q.C₂.le (Or.inr inferInstance) (Or.inr inferInstance) _ u₁
  have w₃ : WBC Q.le {cf ρ hn} A₂ := ((wops _ _ Q.C₁.le {cf ρ hn} {cf ρ hn} A₁ A₁).2 w₁).2.2.2.2.2 _ Q.C₂.le _ w₂
  have e : A₂ = {cf π hn} := smo _ _ _ u₂ uB (by filter_upwards [w₃, wb] with x a b; rw [a, b])
  subst e
  obtain ⟨φ, hφ⟩ := lift_emb Q.le τ
  have i₂ := (ibc _ _ 2 _ _ _ Q.C₂ Nat.prime_two inferInstance _ _ u₁ u₂).1 w₂ φ
  have i₁ := (ibc _ _ 2 _ _ _ Q.C₁ Nat.prime_two inferInstance _ _ uA u₁).1 w₁ (φ.comp (AutomorphicRepresentationsGL.incl Q.C₂.le))
  have i := i₂.trans i₁
  have e2 : (φ.comp (AutomorphicRepresentationsGL.incl Q.C₂.le)).comp (AutomorphicRepresentationsGL.incl Q.C₁.le) = τ := hφ
  rw [e2] at i
  simp only [BaseChangeAndInduction.isobaricInfinitesimalCharacter, Multiset.singleton_bind] at i
  rw [← i]
  exact (w φ).2
end
end DworkFamily.BrauerFrobeniusData
end
end
section
open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial Filter
open AutomorphicRepresentationsGL (Cusp)
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace DworkFamily
open PolarisedDeformation AutomorphicTensorProduct

def BrauerFrobeniusData.BrauerDescentRelation (l n : ℕ) [Fact l.Prime] {F : Fld} [NumberField F] (ι : Ql l ≃+* ℂ) (r : Rep n (Ol l)) (D : Set (Ideal Zb))
    (Q : TotallyRealFunctoriality.QuadraticTowerSquare F) (A : Isob Q.k) : Prop :=
  ∃ (π : Cusp Q.k (Fin n)) (hn : 0 < n), A = {cf π hn} ∧ IsSplitPlaceSetAwayFromEll l Q.k D ∧ Two D ∅ ∧ Irr (Gal Q.k) (gen r) ∧
    UnramifiedAtNonsplitPlaces Q.k l r ∧ AutOver l n Q.k ι r D π

theorem BrauerFrobeniusData.rk1 {K : Fld} [NumberField K] (a : CF K) : AutomorphicTensorProduct.rank ({a} : Isob K) = a.rk := by simp [AutomorphicTensorProduct.rank]

theorem descF (dn : TotallyRealFunctoriality.Down) (at' : PolarisedDeformation.K.At) (smo : BaseChangeAndInduction.UnitaryIsobaricStrongMultiplicityOne) (wops : BaseChangeAndInduction.WeakLiftFormalProperties) (bcw : TotallyRealFunctoriality.WeakBaseChangeRealOrCM) (gl : BaseChangeAndInduction.Glob)
    (ex : BaseChangeAndInduction.LocalExponentBounds) (ibc : BaseChangeAndInduction.InfinitesimalCharacterOfLifts) (pl : AutomorphicTensorProduct.Places) (sf : AutomorphicTensorProduct.SplitF) : DescentFromBiquadraticCM := by
  intro l n _ F _ _ ι r D B₀ ho h1 rep pol fin fam
  have hn : 0 < n := by omega
  have hr : IsHom (Gal F) (gen r) := hu.hom_gen rep.1
  have tF : TotallyRealFunctoriality.IsTotallyRealOrCM₂ F := Or.inr inferInstance
  have hyp : ∀ Q : TotallyRealFunctoriality.QuadraticTowerSquare F, Q.Spl B₀ → ∃ A, BrauerFrobeniusData.BrauerDescentRelation l n ι r D Q A ∧
      ∀ᶠ x in cofinite, satI A x = (BrauerFrobeniusData.tv ι F r (hf n) (und Q.le x)).map (· ^ fd Q.le x) := by
    intro Q hQ
    obtain ⟨π, a, b, c, d, e⟩ := fam Q hQ
    refine ⟨{cf π hn}, ⟨π, hn, rfl, a, b, c, d, e⟩, ?_⟩
    filter_upwards [BrauerFrobeniusData.ae_sat Q.le hr e.att] with x hx
    simpa only [satI, Multiset.singleton_bind] using hx
  obtain ⟨U, hU⟩ := dn F (BrauerFrobeniusData.tv ι F r (hf n)) (BrauerFrobeniusData.BrauerDescentRelation l n ι r D) B₀ tF hyp
  obtain ⟨Q₀, A₀, s₀, ⟨π₀, _, rfl, _, _, _, _, a₀⟩, rk₀, w₀, _, un₀, _⟩ := hU ∅
  have uπ₀ : π₀.Unitary := a₀.w0.1.1
  have uU : AutomorphicTensorProduct.Unit U := un₀ (kb2.unitary_isobaric_singleton₂ hn uπ₀)
  obtain ⟨a, rfl⟩ := BrauerFrobeniusData.single bcw wops smo tF (Or.inr inferInstance) Q₀.le uU (π := cf π₀ hn) uπ₀ w₀
  have ra : a.rk = n := by
    rw [BrauerFrobeniusData.rk1, BrauerFrobeniusData.rk1] at rk₀
    exact rk₀
  obtain ⟨⟨m, ρ⟩, hm⟩ := a
  obtain rfl : m = n := ra
  have uρ : ρ.Unitary := uU _ (Multiset.mem_singleton_self _)
  have wt := BrauerFrobeniusData.wt0 bcw wops smo ibc Q₀ hn uρ uπ₀ w₀ a₀.w0.2
  have key : ∀ B : Finset (AutomorphicTensorProduct.Pl F), ∃ (Q : TotallyRealFunctoriality.QuadraticTowerSquare F) (π : Cusp Q.k (Fin m)), Q.Spl (B₀ ∪ B) ∧ IsSplitPlaceSetAwayFromEll l Q.k D ∧ Two D ∅ ∧
      Irr (Gal Q.k) (gen r) ∧ AutOver l m Q.k ι r D π ∧ BaseChangeAndInduction.IsExactAtSplitPlaces Q.le {cf ρ hn} {cf π hn} ∧
      ∀ v ∈ B, (∀ x, und Q.le x = v → (π.loc x).Sph) → (ρ.loc v).Sph := by
    intro B
    obtain ⟨Q, A, s, ⟨π, _, rfl, b1, b2, b3, _, b5⟩, -, -, e, -, sp⟩ := hU B
    refine ⟨Q, π, s, b1, b2, b3, b5, e, fun v hv g => ?_⟩
    exact sp v hv (fun x hx y hy => (Multiset.mem_singleton.1 hy) ▸ g x hx) _ (Multiset.mem_singleton_self _)
  refine ⟨ρ, ⟨⟨uρ, inferInstance, ?_⟩, wt⟩, rep, ?_⟩
  · have u1 : AutomorphicTensorProduct.Unit ({cf (ρ.cj (IsCMField.complexConj F).toRingEquiv) hn} : Isob F) :=
      kb2.unitary_isobaric_singleton₂ hn (AutomorphicRepresentationsGL.ArthurClozelStrongLifting.unitary_cj_of_unitary uρ _)
    have u2 : AutomorphicTensorProduct.Unit ({cf ρ.dual hn} : Isob F) := kb2.unitary_isobaric_singleton₂ hn uρ.dual
    refine kb2.cusp_injective_isobaric_singleton (smo F _ _ u1 u2 ?_)
    obtain ⟨P, hP⟩ := Ideal.exists_maximal Zb
    have hs : ∀ᶠ u in cofinite, (ρ.loc u).Sph := (gl F m ρ (pt F P hP).v hn).2.2.2.2.2.2.2.2.2.2.2.2
    have inj : Function.Injective (cv : AutomorphicTensorProduct.Pl F → AutomorphicTensorProduct.Pl F) := fun a b e => by
      rw [← BrauerFrobeniusData.conjPlace_conjPlace_of_isCMField sf a, ← BrauerFrobeniusData.conjPlace_conjPlace_of_isCMField sf b, e]
    filter_upwards [hs, inj.tendsto_cofinite.eventually hs] with u a b
    obtain ⟨Q, π, s, -, -, -, aut, e, -⟩ := key {u, cv u}
    have hsp : Q.Spl {u, cv u} := fun v hv => s v (Finset.mem_union_right _ hv)
    have := BrauerFrobeniusData.satake_complexConj_eq_satake_dual sf gl ex hn uρ a b (BrauerFrobeniusData.sat_inv pl sf gl ex Q hn uρ aut.w0.1 e hsp a b)
    simpa only [satI, Multiset.singleton_bind] using this
  · obtain ⟨Nr, nr0, hNr⟩ := BrauerFrobeniusData.unr_down (F := F) Q₀.le a₀.att
    obtain ⟨BD, hBD⟩ := fin
    obtain ⟨Nd, nd0, hNd⟩ := BrauerFrobeniusData.exN BD
    have l0 : l ≠ 0 := (Fact.out : l.Prime).ne_zero
    have hN0 : Nr * (l * Nd) ≠ 0 := mul_ne_zero nr0 (mul_ne_zero l0 nd0)
    refine ⟨(Nr * (l * Nd)).primeFactors, fun P hP o => ?_⟩
    have c := BrauerFrobeniusData.off_N hN0 hP.isPrime o
    have gd : ∀ P' : Ideal Zb, P'.IsMaximal → P'.under (𝓞 F) = P.under (𝓞 F) →
        Unram F P' r ∧ (l : Zb) ∉ P' ∧ P' ∉ D := fun P' hP' e => by
      have c' := BrauerFrobeniusData.N_same e.symm c
      rw [Nat.cast_mul, Nat.cast_mul] at c'
      refine ⟨hNr P' hP' fun d => c' (P'.mul_mem_right _ d), fun d => c' (P'.mul_mem_left _ (P'.mul_mem_right _ d)),
        fun d => hBD P' d (hNd P' fun d' => c' (P'.mul_mem_left _ (P'.mul_mem_left _ d')))⟩
    obtain ⟨Q, π, s, dv, two, irr, aut, e, sp⟩ := key {(pt F P hP).v}
    have m₀ := s (pt F P hP).v (Finset.mem_union_right _ (Finset.mem_singleton_self _))
    have uπ : π.Unitary := aut.w0.1.1
    have sph : (ρ.loc (pt F P hP).v).Sph := sp _ (Finset.mem_singleton_self _) fun x hx => by
      obtain ⟨P', hP', ox⟩ := WeilDeligneTheory.exists_over Q.k x
      obtain rfl : (pt Q.k P' hP').v = x := IsDedekindDomain.HeightOneSpectrum.ext ox
      have eu := ke.under_place_point_of_le F Q.k P' hP' Q.le
      have eP : P'.under (𝓞 F) = P.under (𝓞 F) := congrArg (·.asIdeal) (eu.symm.trans hx)
      obtain ⟨u', l', d'⟩ := gd P' hP' eP
      obtain ⟨_, hs⟩ := aut.su P' hP' d' l' fun g hg => u' g ⟨hg.1, Gal_anti Q.le hg.2⟩
      exact hs
    refine ⟨⟨hP, sph⟩, (gd P hP rfl).1, fun φ hφ => ?_⟩
    have := hP
    have hx : und Q.le (pt Q.k P hP).v = (pt F P hP).v := ke.under_place_point_of_le F Q.k P hP Q.le
    obtain ⟨b1, b2⟩ := BrauerFrobeniusData.exact pl sf gl ex Q hn uρ uπ e m₀.1 m₀.2.1 sph hx
    obtain ⟨f1, _⟩ := BrauerFrobeniusData.spl_data pl sf Q m₀.1 m₀.2.1 hx
    have hq : GaloisComparison.qq Q.k P = GaloisComparison.qq F P := by
      have := b6b.residueCard_eq_pow_fd Q.le hP
      rwa [f1, pow_one] at this
    obtain ⟨P₁, m₁, -, far⟩ := mh1.two_far two hP
    have cmp := (at' l m Q.k ι π (hf m) r hn uπ aut.att).2.2.2.2.2.2.2 P₁ aut.rg (Or.inl aut.w0.2) rfl
      (dv.spl _ m₁) (aut.sc _ m₁) (dv.ne _ m₁) (hu.semisimple_of_irreducible₁₀ irr)
    have fr := ((cmp.2 P hP ⟨P₁, dv.spl _ m₁, aut.sc _ m₁, dv.ne _ m₁, far⟩).1 (gd P hP rfl).2.1).1 ⟨hP, b1⟩
    obtain ⟨ψ, hψ⟩ := exists_frob Q.k P
    have hψF : IsFrob F P ψ := ⟨Gal_anti Q.le hψ.1, fun z => by
      have := hψ.2 z
      rwa [show Nat.card (𝓞 Q.k ⧸ P.under (𝓞 Q.k)) = Nat.card (𝓞 F ⧸ P.under (𝓞 F)) from hq] at this⟩
    have h3 : φ⁻¹ * ψ ∈ Ine P ⊓ Gal F :=
      Subgroup.mem_inf.2 ⟨ClassFieldsTheory.A.frob_eq hφ hψF, Subgroup.mul_mem _ (Subgroup.inv_mem _ hφ.1) hψF.1⟩
    have h4 : gen r (φ⁻¹ * ψ) = 1 := by
      have := (gd P hP rfl).1 _ h3
      simp [gen, this]
    have h5 : gen r ψ = gen r φ := by
      have := hr _ (inv_mem hφ.1) _ hψF.1
      rw [h4, hr.inv hφ.1] at this
      exact (inv_mul_eq_one.1 this.symm).symm
    have h6 : gen r φ⁻¹ = gen r ψ⁻¹ := by rw [hr.inv hφ.1, hr.inv hψF.1, h5]
    rw [h6, fr.2 ψ hψ]
    simp only [hp, b2, hq]
end DworkFamily
end
end
section
open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial Filter
open AutomorphicRepresentationsGL (Cusp)
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace DworkFamily.F
open PolarisedDeformation AutomorphicTensorProduct

namespace FrobeniusDataRankOne
theorem exN_ae {F : Fld} [NumberField F] {p : AutomorphicTensorProduct.Pl F → Prop} (h : ∀ᶠ v in cofinite, p v) :
    ∃ N : ℕ, N ≠ 0 ∧ ∀ (P : Ideal Zb) (hP : P.IsMaximal), (N : Zb) ∉ P → p (pt F P hP).v := by
  have fin : {v | ¬ p v}.Finite := eventually_cofinite.1 h
  refine ⟨∏ v ∈ fin.toFinset, Ideal.absNorm v.asIdeal, Finset.prod_ne_zero_iff.2 fun v _ => ?_, fun P hP c => ?_⟩
  · exact fun e => v.ne_bot (Ideal.absNorm_eq_zero_iff.1 e)
  · by_contra hn
    refine c ?_
    have m : (pt F P hP).v ∈ fin.toFinset := fin.mem_toFinset.2 hn
    obtain ⟨t, ht⟩ := Finset.dvd_prod_of_mem (fun v : AutomorphicTensorProduct.Pl F => Ideal.absNorm v.asIdeal) m
    rw [ht, Nat.cast_mul]
    refine P.mul_mem_right _ ((nat_mem_under F P _).1 ?_)
    exact Ideal.absNorm_mem (pt F P hP).v.asIdeal
end FrobeniusDataRankOne

theorem FrobeniusDataRankOne.rk1 {K : Fld} [NumberField K] (a : CF K) : AutomorphicTensorProduct.rank ({a} : Isob K) = a.rk := by simp [AutomorphicTensorProduct.rank]

def FrobeniusDataRankOne.IrreducibleBrauerDescentRelation (l n : ℕ) [Fact l.Prime] {F : Fld} [NumberField F] (ι : Ql l ≃+* ℂ) (r : Rep n (Ol l))
    (Q : TotallyRealFunctoriality.QuadraticTowerSquare F) (A : Isob Q.k) : Prop :=
  ∃ (π : Cusp Q.k (Fin n)) (hn : 0 < n), A = {cf π hn} ∧ Irr (Gal Q.k) (gen r) ∧ IsAutomorphicWithoutDivisionPlaces l n Q.k ι r π

theorem biquadraticCMDescent_of_inputs (dn : TotallyRealFunctoriality.Down) (ga : AutomorphyLifting.GaloisRepresentationExistsOddRank) (smo : BaseChangeAndInduction.UnitaryIsobaricStrongMultiplicityOne) (wops : BaseChangeAndInduction.WeakLiftFormalProperties) (bcw : TotallyRealFunctoriality.WeakBaseChangeRealOrCM) (gl : BaseChangeAndInduction.Glob)
    (ex : BaseChangeAndInduction.LocalExponentBounds) (ibc : BaseChangeAndInduction.InfinitesimalCharacterOfLifts) (pl : AutomorphicTensorProduct.Places) (sf : AutomorphicTensorProduct.SplitF) : BiquadraticCMDescent := by
  intro l n _ F _ _ ι r B₀ ho h1 rep pol fam
  have hn : 0 < n := by omega
  have hr : IsHom (Gal F) (gen r) := hu.hom_gen rep.1
  have tF : TotallyRealFunctoriality.IsTotallyRealOrCM₂ F := Or.inr inferInstance
  have hyp : ∀ Q : TotallyRealFunctoriality.QuadraticTowerSquare F, Q.Spl B₀ → ∃ A, FrobeniusDataRankOne.IrreducibleBrauerDescentRelation l n ι r Q A ∧
      ∀ᶠ x in cofinite, satI A x = (BrauerFrobeniusData.tv ι F r (hf n) (und Q.le x)).map (· ^ fd Q.le x) := by
    intro Q hQ
    obtain ⟨π, c, e⟩ := fam Q hQ
    refine ⟨{cf π hn}, ⟨π, hn, rfl, c, e⟩, ?_⟩
    filter_upwards [BrauerFrobeniusData.ae_sat Q.le hr e.att] with x hx
    simpa only [satI, Multiset.singleton_bind] using hx
  obtain ⟨U, hU⟩ := dn F (BrauerFrobeniusData.tv ι F r (hf n)) (FrobeniusDataRankOne.IrreducibleBrauerDescentRelation l n ι r) B₀ tF hyp
  obtain ⟨Q₀, A₀, s₀, ⟨π₀, _, rfl, _, a₀⟩, rk₀, w₀, _, un₀, _⟩ := hU ∅
  have uπ₀ : π₀.Unitary := a₀.w0.1.1
  have uU : AutomorphicTensorProduct.Unit U := un₀ (kb2.unitary_isobaric_singleton₂ hn uπ₀)
  obtain ⟨a, rfl⟩ := BrauerFrobeniusData.single bcw wops smo tF (Or.inr inferInstance) Q₀.le uU (π := cf π₀ hn) uπ₀ w₀
  have ra : a.rk = n := by
    rw [FrobeniusDataRankOne.rk1, FrobeniusDataRankOne.rk1] at rk₀
    exact rk₀
  obtain ⟨⟨m, ρ⟩, hm⟩ := a
  obtain rfl : m = n := ra
  have uρ : ρ.Unitary := uU _ (Multiset.mem_singleton_self _)
  have wt := BrauerFrobeniusData.wt0 bcw wops smo ibc Q₀ hn uρ uπ₀ w₀ a₀.w0.2
  have key : ∀ B : Finset (AutomorphicTensorProduct.Pl F), ∃ (Q : TotallyRealFunctoriality.QuadraticTowerSquare F) (π : Cusp Q.k (Fin m)), Q.Spl (B₀ ∪ B) ∧
      Irr (Gal Q.k) (gen r) ∧ IsAutomorphicWithoutDivisionPlaces l m Q.k ι r π ∧ BaseChangeAndInduction.IsExactAtSplitPlaces Q.le {cf ρ hn} {cf π hn} := by
    intro B
    obtain ⟨Q, A, s, ⟨π, _, rfl, b3, b5⟩, -, -, e, -, -⟩ := hU B
    exact ⟨Q, π, s, b3, b5, e⟩
  obtain ⟨P₀, hP₀⟩ := Ideal.exists_maximal Zb
  have hs : ∀ᶠ u in cofinite, (ρ.loc u).Sph := (gl F m ρ (pt F P₀ hP₀).v hn).2.2.2.2.2.2.2.2.2.2.2.2
  refine ⟨ρ, ⟨⟨uρ, inferInstance, ?_⟩, wt⟩, rep, ?_⟩
  · have u1 : AutomorphicTensorProduct.Unit ({cf (ρ.cj (IsCMField.complexConj F).toRingEquiv) hn} : Isob F) :=
      kb2.unitary_isobaric_singleton₂ hn (AutomorphicRepresentationsGL.ArthurClozelStrongLifting.unitary_cj_of_unitary uρ _)
    have u2 : AutomorphicTensorProduct.Unit ({cf ρ.dual hn} : Isob F) := kb2.unitary_isobaric_singleton₂ hn uρ.dual
    refine kb2.cusp_injective_isobaric_singleton (smo F _ _ u1 u2 ?_)
    have inj : Function.Injective (cv : AutomorphicTensorProduct.Pl F → AutomorphicTensorProduct.Pl F) := fun a b e => by
      rw [← BrauerFrobeniusData.conjPlace_conjPlace_of_isCMField sf a, ← BrauerFrobeniusData.conjPlace_conjPlace_of_isCMField sf b, e]
    filter_upwards [hs, inj.tendsto_cofinite.eventually hs] with u a b
    obtain ⟨Q, π, s, -, aut, e⟩ := key {u, cv u}
    have hsp : Q.Spl {u, cv u} := fun v hv => s v (Finset.mem_union_right _ hv)
    have := BrauerFrobeniusData.satake_complexConj_eq_satake_dual sf gl ex hn uρ a b (BrauerFrobeniusData.sat_inv pl sf gl ex Q hn uρ aut.w0.1 e hsp a b)
    simpa only [satI, Multiset.singleton_bind] using this
  · obtain ⟨Nr, nr0, hNr⟩ := BrauerFrobeniusData.unr_down (F := F) Q₀.le a₀.att
    obtain ⟨Ns, ns0, hNs⟩ := FrobeniusDataRankOne.exN_ae hs
    have l0 : l ≠ 0 := (Fact.out : l.Prime).ne_zero
    have hN0 : Nr * (l * Ns) ≠ 0 := mul_ne_zero nr0 (mul_ne_zero l0 ns0)
    refine ⟨(Nr * (l * Ns)).primeFactors, fun P hP o => ?_⟩
    have c := BrauerFrobeniusData.off_N hN0 hP.isPrime o
    rw [Nat.cast_mul, Nat.cast_mul] at c
    have un : Unram F P r := hNr P hP fun d => c (P.mul_mem_right _ d)
    have nl : (l : Zb) ∉ P := fun d => c (P.mul_mem_left _ (P.mul_mem_right _ d))
    have sph : (ρ.loc (pt F P hP).v).Sph := hNs P hP fun d => c (P.mul_mem_left _ (P.mul_mem_left _ d))
    obtain ⟨Q, π, s, irr, aut, e⟩ := key {(pt F P hP).v}
    have m₀ := s (pt F P hP).v (Finset.mem_union_right _ (Finset.mem_singleton_self _))
    have uπ : π.Unitary := aut.w0.1.1
    refine ⟨⟨hP, sph⟩, un, fun φ hφ => ?_⟩
    have := hP
    have hx : und Q.le (pt Q.k P hP).v = (pt F P hP).v := ke.under_place_point_of_le F Q.k P hP Q.le
    obtain ⟨b1, b2⟩ := BrauerFrobeniusData.exact pl sf gl ex Q hn uρ uπ e m₀.1 m₀.2.1 sph hx
    obtain ⟨f1, _⟩ := BrauerFrobeniusData.spl_data pl sf Q m₀.1 m₀.2.1 hx
    have hq : GaloisComparison.qq Q.k P = GaloisComparison.qq F P := by
      have := b6b.residueCard_eq_pow_fd Q.le hP
      rwa [f1, pow_one] at this
    have cmp := (ga l m Q.k ι π ho (ke.isUnramifiedCMField_of_base Q.k Q.base) aut.conjSelfDual₂ aut.ra).2 r aut.att (hu.semisimple_of_irreducible₁₀ irr)
    have fr := ((cmp.2 P hP nl).1 ⟨hP, b1⟩)
    obtain ⟨ψ, hψ⟩ := exists_frob Q.k P
    have hψF : IsFrob F P ψ := ⟨Gal_anti Q.le hψ.1, fun z => by
      have := hψ.2 z
      rwa [show Nat.card (𝓞 Q.k ⧸ P.under (𝓞 Q.k)) = Nat.card (𝓞 F ⧸ P.under (𝓞 F)) from hq] at this⟩
    have h3 : φ⁻¹ * ψ ∈ Ine P ⊓ Gal F :=
      Subgroup.mem_inf.2 ⟨ClassFieldsTheory.A.frob_eq hφ hψF, Subgroup.mul_mem _ (Subgroup.inv_mem _ hφ.1) hψF.1⟩
    have h4 : gen r (φ⁻¹ * ψ) = 1 := by
      have := un _ h3
      simp [gen, this]
    have h5 : gen r ψ = gen r φ := by
      have := hr _ (inv_mem hφ.1) _ hψF.1
      rw [h4, hr.inv hφ.1] at this
      exact (inv_mul_eq_one.1 this.symm).symm
    have h6 : gen r φ⁻¹ = gen r ψ⁻¹ := by rw [hr.inv hφ.1, hr.inv hψF.1, h5]
    rw [h6, fr.2 ψ hψ]
    simp only [hp, b2, hq]
end DworkFamily.F
end
end
