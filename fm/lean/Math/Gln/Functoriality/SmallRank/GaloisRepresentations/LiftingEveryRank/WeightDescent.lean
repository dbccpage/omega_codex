import Gln.Functoriality.SmallRank.GaloisRepresentations.LiftingEveryRank.CMFieldStatement
import Gln.Functoriality.SmallRank.AutomorphicForms.BrauerDescent.FrobeniusData
section
open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial Filter
open AutomorphicRepresentationsGL (Cusp)
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace AutomorphyLifting.E
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res HarrisFields Fil
namespace HalfExponentDescent

theorem natCast_pow_cpow₃ (q f : ℕ) (s : ℂ) : (((q ^ f : ℕ) : ℂ)) ^ s = ((q : ℂ) ^ s) ^ f := by
  induction f with
  | zero => simp
  | succ f ih => rw [pow_succ, Nat.cast_mul, Complex.natCast_mul_natCast_cpow, ih, pow_succ]

theorem hp_pol {k : Fld} [NumberField k] {n : ℕ} (π : Cusp k (Fin n)) (e : ℤ) {P : Ideal Zb} (hP : P.IsMaximal) :
    hp π e P hP = AutomorphicRepresentationsGL.GaloisRepresentationBasics.pol ((AutomorphicTensorProduct.sat (π.loc (pt k P hP).v)).map fun α => (GaloisComparison.qq k P : ℂ) ^ ((e : ℂ) / 2) * α) := by
  simp [hp, AutomorphicRepresentationsGL.GaloisRepresentationBasics.pol, Multiset.map_map]

variable {l n : ℕ} [Fact l.Prime] {F : Fld} [NumberField F] {ι : Ql l ≃+* ℂ} {r : Rep n (Ol l)}

def tv (ι : Ql l ≃+* ℂ) (F : Fld) [NumberField F] (r : Rep n (Ol l)) (e : ℤ) (v : AutomorphicTensorProduct.Pl F) : Multiset ℂ :=
  (DworkFamily.BrauerFrobeniusData.FrobeniusMultisetAtPlace ι F r v).map fun a => (GaloisComparison.qq F (WeilDeligneTheory.ptV F v).P : ℂ) ^ (-((e : ℂ) / 2)) * a

theorem unr_down {k : Fld} [NumberField k] (h : F ≤ k) {π : Cusp k (Fin n)} {e : ℤ} (a : IsAttachedHalfExponent π ι e r) :
    ∃ N : ℕ, N ≠ 0 ∧ ∀ P : Ideal Zb, P.IsMaximal → (N : Zb) ∉ P → Unram F P r := by
  obtain ⟨B, hB⟩ := a.2
  obtain ⟨N₁, h₁, o₁⟩ := DworkFamily.BrauerFrobeniusData.exN B
  obtain ⟨N₂, h₂, o₂⟩ := ram_finite k
  refine ⟨N₁ * N₂, mul_ne_zero h₁ h₂, fun P hP c g hg => ?_⟩
  rw [Nat.cast_mul] at c
  have c₁ : (N₁ : Zb) ∉ P := fun d => c (P.mul_mem_right _ d)
  have c₂ : (N₂ : Zb) ∉ P := fun d => c (P.mul_mem_left _ d)
  exact (hB P hP (o₁ P c₁)).2.1 g ⟨hg.1, o₂ P c₂ hg.1⟩

theorem ae_sat {k : Fld} [NumberField k] (h : F ≤ k) (hr : IsHom (Gal F) (gen r)) {π : Cusp k (Fin n)} {e : ℤ}
    (a : IsAttachedHalfExponent π ι e r) : ∀ᶠ x in cofinite, AutomorphicTensorProduct.sat (π.loc x) = (tv ι F r e (AutomorphicTensorProduct.und h x)).map (· ^ AutomorphicTensorProduct.fd h x) := by
  obtain ⟨N, h0, hN⟩ := unr_down (F := F) h a
  obtain ⟨B, hB⟩ := a.2
  obtain ⟨N₁, h₁, o₁⟩ := DworkFamily.BrauerFrobeniusData.exN B
  filter_upwards [DworkFamily.BrauerFrobeniusData.ae_N k (mul_ne_zero h0 h₁)] with x hx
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
    hN P' hP' (DworkFamily.BrauerFrobeniusData.N_same (ov.trans o.symm) c₀)
  have fr := DworkFamily.BrauerFrobeniusData.Mv_spec (ι := ι) hr hu hP ov
  have hq := b6b.residueCard_eq_pow_fd h hP
  set f := AutomorphicTensorProduct.fd h (pt k P hP).v with hf'
  obtain ⟨φ, hφ⟩ := exists_frob k P
  have e1 := b6b.charpoly_frobenius_extension_eq_pow h hr fr hq hφ
  have e2 := (hB P hP (o₁ P c₁)).2.2 φ hφ
  rw [hp_pol] at e2
  have e3 := AutomorphicRepresentationsGL.GaloisRepresentationBasics.pol_inj (e2.symm.trans e1)
  have q0 : (GaloisComparison.qq k P : ℂ) ≠ 0 := by
    have := WeilDeligneTheory.one_lt_residueCard₁₃ k P
    exact_mod_cast (by omega : GaloisComparison.qq k P ≠ 0)
  have eq : GaloisComparison.qq F (WeilDeligneTheory.ptV F v).P = GaloisComparison.qq F P := by
    have e0 : (WeilDeligneTheory.ptV F v).P.under (𝓞 F) = P.under (𝓞 F) := (WeilDeligneTheory.ptV F v).ov.trans ov.symm
    unfold GaloisComparison.qq; rw [e0]
  have e4 : AutomorphicTensorProduct.sat (π.loc (pt k P hP).v) =
      (DworkFamily.BrauerFrobeniusData.FrobeniusMultisetAtPlace ι F r v).map (fun a => (GaloisComparison.qq k P : ℂ) ^ (-((e : ℂ) / 2)) * a ^ f) := by
    have := congrArg (Multiset.map fun a => (GaloisComparison.qq k P : ℂ) ^ (-((e : ℂ) / 2)) * a) e3
    rw [Multiset.map_map, Multiset.map_map] at this
    have e5 : ∀ α : ℂ, (GaloisComparison.qq k P : ℂ) ^ (-((e : ℂ) / 2)) * ((GaloisComparison.qq k P : ℂ) ^ ((e : ℂ) / 2) * α) = α := fun α => by
      rw [← mul_assoc, ← Complex.cpow_add _ _ q0]; simp
    simp only [Function.comp_def, e5, Multiset.map_id'] at this
    exact this
  have e6 : tv ι F r e v = (DworkFamily.BrauerFrobeniusData.FrobeniusMultisetAtPlace ι F r v).map fun a => (GaloisComparison.qq F (WeilDeligneTheory.ptV F v).P : ℂ) ^ (-((e : ℂ) / 2)) * a := rfl
  rw [e4, e6, Multiset.map_map, eq]
  refine Multiset.map_congr rfl fun a _ => ?_
  simp only [Function.comp_apply, mul_pow, hq]
  rw [natCast_pow_cpow₃]

theorem ap_down [IsCMField F] (bcw : TotallyRealFunctoriality.WeakBaseChangeRealOrCM) (wops : BaseChangeAndInduction.WeakLiftFormalProperties) (smo : BaseChangeAndInduction.UnitaryIsobaricStrongMultiplicityOne) (ibc : BaseChangeAndInduction.InfinitesimalCharacterOfLifts) (Q : TotallyRealFunctoriality.QuadraticTowerSquare F) (hn : 0 < n)
    {ρ : Cusp F (Fin n)} (uρ : ρ.Unitary) {π : Cusp Q.k (Fin n)} (uπ : π.Unitary)
    (wb : AutomorphicTensorProduct.WBC Q.le {AutomorphicTensorProduct.cf ρ hn} {AutomorphicTensorProduct.cf π hn}) {u : ℕ} (w : HasArithmeticProgressionWeights π u) : HasArithmeticProgressionWeights ρ u := by
  intro τ
  have uA : AutomorphicTensorProduct.Unit ({AutomorphicTensorProduct.cf ρ hn} : AutomorphicTensorProduct.Isob F) := fun y m => Multiset.mem_singleton.1 m ▸ uρ
  have uB : AutomorphicTensorProduct.Unit ({AutomorphicTensorProduct.cf π hn} : AutomorphicTensorProduct.Isob Q.k) := fun y m => Multiset.mem_singleton.1 m ▸ uπ
  obtain ⟨A₁, u₁, w₁⟩ := bcw F Q.E Q.C₁.le (Or.inr inferInstance) (Or.inr inferInstance) _ uA
  obtain ⟨A₂, u₂, w₂⟩ := bcw Q.E Q.k Q.C₂.le (Or.inr inferInstance) (Or.inr inferInstance) _ u₁
  have w₃ : AutomorphicTensorProduct.WBC Q.le {AutomorphicTensorProduct.cf ρ hn} A₂ := ((wops _ _ Q.C₁.le {AutomorphicTensorProduct.cf ρ hn} {AutomorphicTensorProduct.cf ρ hn} A₁ A₁).2 w₁).2.2.2.2.2 _ Q.C₂.le _ w₂
  have e : A₂ = {AutomorphicTensorProduct.cf π hn} := smo _ _ _ u₂ uB (by filter_upwards [w₃, wb] with x a b; rw [a, b])
  subst e
  obtain ⟨φ, hφ⟩ := DworkFamily.BrauerFrobeniusData.lift_emb Q.le τ
  have i₂ := (ibc _ _ 2 _ _ _ Q.C₂ Nat.prime_two inferInstance _ _ u₁ u₂).1 w₂ φ
  have i₁ := (ibc _ _ 2 _ _ _ Q.C₁ Nat.prime_two inferInstance _ _ uA u₁).1 w₁ (φ.comp (AutomorphicRepresentationsGL.incl Q.C₂.le))
  have i := i₂.trans i₁
  have e2 : (φ.comp (AutomorphicRepresentationsGL.incl Q.C₂.le)).comp (AutomorphicRepresentationsGL.incl Q.C₁.le) = τ := hφ
  rw [e2] at i
  simp only [BaseChangeAndInduction.isobaricInfinitesimalCharacter, Multiset.singleton_bind] at i
  rw [← i]
  exact w φ
end HalfExponentDescent
end AutomorphyLifting.E
end
end
section
open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial Filter
open AutomorphicRepresentationsGL (Cusp)
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace AutomorphyLifting.E
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res HarrisFields Fil
open AutomorphicTensorProduct

def HalfExponentDescent.WeightDescentRelation (l n u : ℕ) [Fact l.Prime] {F : Fld} [NumberField F] (ι : Ql l ≃+* ℂ) (r : Rep n (Ol l))
    (Q : TotallyRealFunctoriality.QuadraticTowerSquare F) (A : Isob Q.k) : Prop :=
  ∃ (π : Cusp Q.k (Fin n)) (hn : 0 < n), A = {cf π hn} ∧ Irr (Gal Q.k) (gen r) ∧ IsUnitaryConjSelfDual π ∧ π.IsRegularAlgebraic ∧ HasArithmeticProgressionWeights π u ∧
    IsAttachedHalfExponent π ι (hf n) r

theorem T.biquadraticDescent_of_weakBaseChange (dn : TotallyRealFunctoriality.Down) (ga : GaloisRepresentationExistsEveryRank) (hAt : At) (smo : BaseChangeAndInduction.UnitaryIsobaricStrongMultiplicityOne) (wops : BaseChangeAndInduction.WeakLiftFormalProperties) (bcw : TotallyRealFunctoriality.WeakBaseChangeRealOrCM) (gl : BaseChangeAndInduction.Glob)
    (ex : BaseChangeAndInduction.LocalExponentBounds) (ibc : BaseChangeAndInduction.InfinitesimalCharacterOfLifts) (pl : AutomorphicTensorProduct.Places) (sf : AutomorphicTensorProduct.SplitF) : T.BiquadraticDescent := by
  intro l n u _ F _ _ ι r B₀ h1 rep pol fam
  have hn : 0 < n := by omega
  have hr : IsHom (Gal F) (gen r) := hu.hom_gen rep.1
  have tF : TotallyRealFunctoriality.IsTotallyRealOrCM₂ F := Or.inr inferInstance
  have hyp : ∀ Q : TotallyRealFunctoriality.QuadraticTowerSquare F, Q.Spl B₀ → ∃ A, HalfExponentDescent.WeightDescentRelation l n u ι r Q A ∧
      ∀ᶠ x in cofinite, satI A x = (HalfExponentDescent.tv ι F r (hf n) (und Q.le x)).map (· ^ fd Q.le x) := by
    intro Q hQ
    obtain ⟨π, c, cs, ra, ap, e⟩ := fam Q hQ
    refine ⟨{cf π hn}, ⟨π, hn, rfl, c, cs, ra, ap, e⟩, ?_⟩
    filter_upwards [HalfExponentDescent.ae_sat Q.le hr e] with x hx
    simpa only [satI, Multiset.singleton_bind] using hx
  obtain ⟨U, hU⟩ := dn F (HalfExponentDescent.tv ι F r (hf n)) (HalfExponentDescent.WeightDescentRelation l n u ι r) B₀ tF hyp
  obtain ⟨Q₀, A₀, s₀, ⟨π₀, _, rfl, _, cs₀, _, ap₀, a₀⟩, rk₀, w₀, _, un₀, _⟩ := hU ∅
  have uπ₀ : π₀.Unitary := cs₀.1
  have uU : AutomorphicTensorProduct.Unit U := un₀ (kb2.unitary_isobaric_singleton₂ hn uπ₀)
  obtain ⟨a, rfl⟩ := DworkFamily.BrauerFrobeniusData.single bcw wops smo tF (Or.inr inferInstance) Q₀.le uU (π := cf π₀ hn) uπ₀ w₀
  have ra : a.rk = n := by
    rw [DworkFamily.F.FrobeniusDataRankOne.rk1, DworkFamily.F.FrobeniusDataRankOne.rk1] at rk₀
    exact rk₀
  obtain ⟨⟨m, ρ⟩, hm⟩ := a
  obtain rfl : m = n := ra
  have uρ : ρ.Unitary := uU _ (Multiset.mem_singleton_self _)
  have wt : HasArithmeticProgressionWeights ρ u := HalfExponentDescent.ap_down bcw wops smo ibc Q₀ hn uρ uπ₀ w₀ ap₀
  have key : ∀ B : Finset (AutomorphicTensorProduct.Pl F), ∃ (Q : TotallyRealFunctoriality.QuadraticTowerSquare F) (π : Cusp Q.k (Fin m)), Q.Spl (B₀ ∪ B) ∧
      Irr (Gal Q.k) (gen r) ∧ IsUnitaryConjSelfDual π ∧ π.IsRegularAlgebraic ∧ IsAttachedHalfExponent π ι (hf m) r ∧ BaseChangeAndInduction.IsExactAtSplitPlaces Q.le {cf ρ hn} {cf π hn} := by
    intro B
    obtain ⟨Q, A, s, ⟨π, _, rfl, b3, b4, b5, _, b6⟩, -, -, e, -, -⟩ := hU B
    exact ⟨Q, π, s, b3, b4, b5, b6, e⟩
  obtain ⟨P₀, hP₀⟩ := Ideal.exists_maximal Zb
  have hs : ∀ᶠ u in cofinite, (ρ.loc u).Sph := (gl F m ρ (pt F P₀ hP₀).v hn).2.2.2.2.2.2.2.2.2.2.2.2
  refine ⟨ρ, ⟨uρ, inferInstance, ?_⟩, wt, rep, ?_⟩
  · have u1 : AutomorphicTensorProduct.Unit ({cf (ρ.cj (IsCMField.complexConj F).toRingEquiv) hn} : Isob F) :=
      kb2.unitary_isobaric_singleton₂ hn (AutomorphicRepresentationsGL.ArthurClozelStrongLifting.unitary_cj_of_unitary uρ _)
    have u2 : AutomorphicTensorProduct.Unit ({cf ρ.dual hn} : Isob F) := kb2.unitary_isobaric_singleton₂ hn uρ.dual
    refine kb2.cusp_injective_isobaric_singleton (smo F _ _ u1 u2 ?_)
    have inj : Function.Injective (cv : AutomorphicTensorProduct.Pl F → AutomorphicTensorProduct.Pl F) := fun a b e => by
      rw [← DworkFamily.BrauerFrobeniusData.conjPlace_conjPlace_of_isCMField sf a, ← DworkFamily.BrauerFrobeniusData.conjPlace_conjPlace_of_isCMField sf b, e]
    filter_upwards [hs, inj.tendsto_cofinite.eventually hs] with u a b
    obtain ⟨Q, π, s, -, cs, -, -, e⟩ := key {u, cv u}
    have hsp : Q.Spl {u, cv u} := fun v hv => s v (Finset.mem_union_right _ hv)
    have := DworkFamily.BrauerFrobeniusData.satake_complexConj_eq_satake_dual sf gl ex hn uρ a b (DworkFamily.BrauerFrobeniusData.sat_inv pl sf gl ex Q hn uρ cs e hsp a b)
    simpa only [satI, Multiset.singleton_bind] using this
  · obtain ⟨Nr, nr0, hNr⟩ := HalfExponentDescent.unr_down (F := F) Q₀.le a₀
    obtain ⟨Ns, ns0, hNs⟩ := DworkFamily.F.FrobeniusDataRankOne.exN_ae hs
    have l0 : l ≠ 0 := (Fact.out : l.Prime).ne_zero
    have hN0 : Nr * (l * Ns) ≠ 0 := mul_ne_zero nr0 (mul_ne_zero l0 ns0)
    refine ⟨(Nr * (l * Ns)).primeFactors, fun P hP o => ?_⟩
    have c := DworkFamily.BrauerFrobeniusData.off_N hN0 hP.isPrime o
    rw [Nat.cast_mul, Nat.cast_mul] at c
    have un : Unram F P r := hNr P hP fun d => c (P.mul_mem_right _ d)
    have nl : (l : Zb) ∉ P := fun d => c (P.mul_mem_left _ (P.mul_mem_right _ d))
    have sph : (ρ.loc (pt F P hP).v).Sph := hNs P hP fun d => c (P.mul_mem_left _ (P.mul_mem_left _ d))
    obtain ⟨Q, π, s, irr, cs, raπ, att, e⟩ := key {(pt F P hP).v}
    have m₀ := s (pt F P hP).v (Finset.mem_union_right _ (Finset.mem_singleton_self _))
    have uπ : π.Unitary := cs.1
    refine ⟨⟨hP, sph⟩, un, fun φ hφ => ?_⟩
    have := hP
    have hx : und Q.le (pt Q.k P hP).v = (pt F P hP).v := ke.under_place_point_of_le F Q.k P hP Q.le
    obtain ⟨b1, b2⟩ := DworkFamily.BrauerFrobeniusData.exact pl sf gl ex Q hn uρ uπ e m₀.1 m₀.2.1 sph hx
    obtain ⟨f1, _⟩ := DworkFamily.BrauerFrobeniusData.spl_data pl sf Q m₀.1 m₀.2.1 hx
    have hq : GaloisComparison.qq Q.k P = GaloisComparison.qq F P := by
      have := b6b.residueCard_eq_pow_fd Q.le hP
      rwa [f1, pow_one] at this
    have cmp := (ga l m Q.k ι π hn (ke.isUnramifiedCMField_of_base Q.k Q.base) cs raπ).2 r att (hu.semisimple_of_irreducible₁₀ irr)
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
end AutomorphyLifting.E
end
end
