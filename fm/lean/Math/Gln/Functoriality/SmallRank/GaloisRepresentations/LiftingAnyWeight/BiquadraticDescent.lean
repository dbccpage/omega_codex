import Gln.Functoriality.SmallRank.GaloisRepresentations.LiftingAnyWeight.Statement
import Gln.Functoriality.SmallRank.GaloisRepresentations.LiftingEveryRank.WeightDescent
import Gln.Functoriality.SmallRank.GaloisRepresentations.LiftingEveryRank.BiquadraticBaseChange

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial Filter
open AutomorphicRepresentationsGL (Cusp)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace AutomorphyLifting.X
namespace WeightSpreadDescent
open AutomorphyLifting.E
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res HarrisFields Fil
open AutomorphicTensorProduct

lemma relIndex_eq {H K' K : Subgroup G} (le : K' ≤ K) (hs : ∀ g ∈ K, ∃ h ∈ K', h⁻¹ * g ∈ H) :
    H.relIndex K' = H.relIndex K := by
  let f : (K' ⧸ H.subgroupOf K') → (K ⧸ H.subgroupOf K) := Quotient.map' (Subgroup.inclusion le) (fun a b hab => by
    rw [QuotientGroup.leftRel_apply, Subgroup.mem_subgroupOf] at hab ⊢
    simpa using hab)
  refine Nat.card_eq_of_bijective f ⟨fun x y => ?_, fun y => ?_⟩
  · induction x using QuotientGroup.induction_on with | H a => ?_
    induction y using QuotientGroup.induction_on with | H b => ?_
    intro e
    have e' := QuotientGroup.eq.1 (show ((Subgroup.inclusion le a : K) : K ⧸ H.subgroupOf K) = (Subgroup.inclusion le b : K) from e)
    refine QuotientGroup.eq.2 ?_
    rw [Subgroup.mem_subgroupOf] at e' ⊢
    simpa using e'
  · induction y using QuotientGroup.induction_on with | H g => ?_
    obtain ⟨h, hh, hx⟩ := hs g g.2
    refine ⟨((⟨h, hh⟩ : K') : K' ⧸ H.subgroupOf K'), QuotientGroup.eq.2 ?_⟩
    rw [Subgroup.mem_subgroupOf]
    simpa using hx

variable {l n : ℕ} [Fact l.Prime]

theorem idx_up {F : Fld} [NumberField F] : ∃ B : Finset (AutomorphicTensorProduct.Pl F), ∀ k : Fld, F ≤ k →
    (∀ P hP, (pt F P hP).v ∈ B → loc F P ≤ Gal k) → (Gal (cyc l)).relIndex (Gal k) = (Gal (cyc l)).relIndex (Gal F) := by
  have := fd_cyc (n := l) (Fact.out : l.Prime).pos
  have f1 : FiniteDimensional ℚ ↥(F ⊔ cyc l) := IntermediateField.finiteDimensional_sup _ _
  obtain ⟨X, fX, le, nml, -⟩ := exists_normal' f1
  obtain ⟨B, hB⟩ := GaloisAscentSplitSquares.cover (F := F) fX ⟨le_sup_left.trans le, fun g _ h hh => nml g h hh⟩
  refine ⟨B, fun k hk hs => relIndex_eq (Gal_anti hk) fun g hg => ?_⟩
  obtain ⟨h, hh, hx⟩ := hB k hs g hg
  exact ⟨h, hh, Gal_anti (le_sup_right.trans le) hx⟩

variable {F : Fld} [NumberField F] {ι : Ql l ≃+* ℂ} {r : Rep n (Ol l)}

theorem inf_down [IsCMField F] (bcw : TotallyRealFunctoriality.WeakBaseChangeRealOrCM) (wops : BaseChangeAndInduction.WeakLiftFormalProperties) (smo : BaseChangeAndInduction.UnitaryIsobaricStrongMultiplicityOne) (ibc : BaseChangeAndInduction.InfinitesimalCharacterOfLifts) (Q : TotallyRealFunctoriality.QuadraticTowerSquare F) (hn : 0 < n)
    {ρ : Cusp F (Fin n)} (uρ : ρ.Unitary) {π : Cusp Q.k (Fin n)} (uπ : π.Unitary)
    (wb : AutomorphicTensorProduct.WBC Q.le {AutomorphicTensorProduct.cf ρ hn} {AutomorphicTensorProduct.cf π hn}) (φ : Q.k →+* ℂ) : π.inf φ = ρ.inf (φ.comp (AutomorphicRepresentationsGL.incl Q.le)) := by
  have uA : AutomorphicTensorProduct.Unit ({AutomorphicTensorProduct.cf ρ hn} : AutomorphicTensorProduct.Isob F) := fun y m => Multiset.mem_singleton.1 m ▸ uρ
  have uB : AutomorphicTensorProduct.Unit ({AutomorphicTensorProduct.cf π hn} : AutomorphicTensorProduct.Isob Q.k) := fun y m => Multiset.mem_singleton.1 m ▸ uπ
  obtain ⟨A₁, u₁, w₁⟩ := bcw F Q.E Q.C₁.le (Or.inr inferInstance) (Or.inr inferInstance) _ uA
  obtain ⟨A₂, u₂, w₂⟩ := bcw Q.E Q.k Q.C₂.le (Or.inr inferInstance) (Or.inr inferInstance) _ u₁
  have w₃ : AutomorphicTensorProduct.WBC Q.le {AutomorphicTensorProduct.cf ρ hn} A₂ := ((wops _ _ Q.C₁.le {AutomorphicTensorProduct.cf ρ hn} {AutomorphicTensorProduct.cf ρ hn} A₁ A₁).2 w₁).2.2.2.2.2 _ Q.C₂.le _ w₂
  have e : A₂ = {AutomorphicTensorProduct.cf π hn} := smo _ _ _ u₂ uB (by filter_upwards [w₃, wb] with x a b; rw [a, b])
  subst e
  have i₂ := (ibc _ _ 2 _ _ _ Q.C₂ Nat.prime_two inferInstance _ _ u₁ u₂).1 w₂ φ
  have i₁ := (ibc _ _ 2 _ _ _ Q.C₁ Nat.prime_two inferInstance _ _ uA u₁).1 w₁ (φ.comp (AutomorphicRepresentationsGL.incl Q.C₂.le))
  have i := i₂.trans i₁
  simp only [BaseChangeAndInduction.isobaricInfinitesimalCharacter, Multiset.singleton_bind] at i
  exact i

theorem infinityType_descend [IsCMField F] {k : Fld} [NumberField k] (le : F ≤ k) {ρ : Cusp F (Fin n)} {π : Cusp k (Fin n)}
    (i : ∀ φ : k →+* ℂ, π.inf φ = ρ.inf (φ.comp (AutomorphicRepresentationsGL.incl le))) {h : HodgeTateWeightFamily l} (w : InfinityTypeMatchesHodgeTate ι π h) : InfinityTypeMatchesHodgeTate ι ρ h := fun ψ =>
  (i (rsC k ψ)).symm.trans (w ψ)

theorem regularAlgebraic_descend {k : Fld} [NumberField k] (le : F ≤ k) {ρ : Cusp F (Fin n)} {π : Cusp k (Fin n)}
    (i : ∀ φ : k →+* ℂ, π.inf φ = ρ.inf (φ.comp (AutomorphicRepresentationsGL.incl le))) (w : π.IsRegularAlgebraic) : ρ.IsRegularAlgebraic := by
  obtain ⟨a, ha⟩ := w
  choose φ hφ using DworkFamily.BrauerFrobeniusData.lift_emb le
  refine ⟨fun τ => a (φ τ), fun τ => ⟨(ha _).1, ?_⟩⟩
  have := i (φ τ)
  rw [hφ τ] at this
  exact this.symm.trans (ha _).2

def BiquadraticDescentRelation (l n : ℕ) [Fact l.Prime] {F : Fld} [NumberField F] (ι : Ql l ≃+* ℂ) (r : Rep n (Ol l)) (h : HodgeTateWeightFamily l)
    (Q : TotallyRealFunctoriality.QuadraticTowerSquare F) (A : Isob Q.k) : Prop :=
  ∃ (π : Cusp Q.k (Fin n)) (hn : 0 < n), A = {cf π hn} ∧ Irr (Gal Q.k) (gen r) ∧ IsUnitaryConjSelfDual π ∧ π.IsRegularAlgebraic ∧ InfinityTypeMatchesHodgeTate ι π h ∧
    IsAttachedHalfExponent π ι (hf n) r

theorem exists_conjSelfDual_descent_infinityType (dn : TotallyRealFunctoriality.Down) (ga : E.GaloisRepresentationExistsEveryRank) (hAt : E.At) (smo : BaseChangeAndInduction.UnitaryIsobaricStrongMultiplicityOne) (wops : BaseChangeAndInduction.WeakLiftFormalProperties) (bcw : TotallyRealFunctoriality.WeakBaseChangeRealOrCM) (gl : BaseChangeAndInduction.Glob)
    (ex : BaseChangeAndInduction.LocalExponentBounds) (ibc : BaseChangeAndInduction.InfinitesimalCharacterOfLifts) (pl : AutomorphicTensorProduct.Places) (sf : AutomorphicTensorProduct.SplitF) (l n : ℕ) [Fact l.Prime] (F : Fld) [NumberField F]
    [IsCMField F] (ι : Ql l ≃+* ℂ) (r : Rep n (Ol l)) (h : HodgeTateWeightFamily l) (B₀ : Finset (AutomorphicTensorProduct.Pl F)) (h1 : 1 < n)
    (rep : IsRep (Gal F) r) (pol : Pol (kp F) F (eps l) (gen r))
    (fam : ∀ Q : TotallyRealFunctoriality.QuadraticTowerSquare F, Q.Spl B₀ → ∃ π : Cusp Q.k (Fin n), Irr (Gal Q.k) (gen r) ∧ IsUnitaryConjSelfDual π ∧ π.IsRegularAlgebraic ∧ InfinityTypeMatchesHodgeTate ι π h ∧
      IsAttachedHalfExponent π ι (hf n) r) : ∃ π : Cusp F (Fin n), IsUnitaryConjSelfDual π ∧ π.IsRegularAlgebraic ∧ InfinityTypeMatchesHodgeTate ι π h ∧ IsAttachedHalfExponent π ι (hf n) r := by
  have hn : 0 < n := by omega
  have hr : IsHom (Gal F) (gen r) := hu.hom_gen rep.1
  have tF : TotallyRealFunctoriality.IsTotallyRealOrCM₂ F := Or.inr inferInstance
  have hyp : ∀ Q : TotallyRealFunctoriality.QuadraticTowerSquare F, Q.Spl B₀ → ∃ A, BiquadraticDescentRelation l n ι r h Q A ∧
      ∀ᶠ x in cofinite, satI A x = (HalfExponentDescent.tv ι F r (hf n) (und Q.le x)).map (· ^ fd Q.le x) := by
    intro Q hQ
    obtain ⟨π, c, cs, ra, ap, e⟩ := fam Q hQ
    refine ⟨{cf π hn}, ⟨π, hn, rfl, c, cs, ra, ap, e⟩, ?_⟩
    filter_upwards [HalfExponentDescent.ae_sat Q.le hr e] with x hx
    simpa only [satI, Multiset.singleton_bind] using hx
  obtain ⟨U, hU⟩ := dn F (HalfExponentDescent.tv ι F r (hf n)) (BiquadraticDescentRelation l n ι r h) B₀ tF hyp
  obtain ⟨Q₀, A₀, s₀, ⟨π₀, _, rfl, _, cs₀, ra₀, ap₀, a₀⟩, rk₀, w₀, _, un₀, _⟩ := hU ∅
  have uπ₀ : π₀.Unitary := cs₀.1
  have uU : AutomorphicTensorProduct.Unit U := un₀ (kb2.unitary_isobaric_singleton₂ hn uπ₀)
  obtain ⟨a, rfl⟩ := DworkFamily.BrauerFrobeniusData.single bcw wops smo tF (Or.inr inferInstance) Q₀.le uU (π := cf π₀ hn) uπ₀ w₀
  have ra : a.rk = n := by
    rw [DworkFamily.F.FrobeniusDataRankOne.rk1, DworkFamily.F.FrobeniusDataRankOne.rk1] at rk₀
    exact rk₀
  obtain ⟨⟨m, ρ⟩, hm⟩ := a
  obtain rfl : m = n := ra
  have uρ : ρ.Unitary := uU _ (Multiset.mem_singleton_self _)
  have i₀ := inf_down bcw wops smo ibc Q₀ hn uρ uπ₀ w₀
  have wt : InfinityTypeMatchesHodgeTate ι ρ h := infinityType_descend Q₀.le i₀ ap₀
  have raρ : ρ.IsRegularAlgebraic := regularAlgebraic_descend Q₀.le i₀ ra₀
  have key : ∀ B : Finset (AutomorphicTensorProduct.Pl F), ∃ (Q : TotallyRealFunctoriality.QuadraticTowerSquare F) (π : Cusp Q.k (Fin m)), Q.Spl (B₀ ∪ B) ∧
      Irr (Gal Q.k) (gen r) ∧ IsUnitaryConjSelfDual π ∧ π.IsRegularAlgebraic ∧ IsAttachedHalfExponent π ι (hf m) r ∧ BaseChangeAndInduction.IsExactAtSplitPlaces Q.le {cf ρ hn} {cf π hn} := by
    intro B
    obtain ⟨Q, A, s, ⟨π, _, rfl, b3, b4, b5, _, b6⟩, -, -, e, -, -⟩ := hU B
    exact ⟨Q, π, s, b3, b4, b5, b6, e⟩
  obtain ⟨P₀, hP₀⟩ := Ideal.exists_maximal Zb
  have hs : ∀ᶠ u in cofinite, (ρ.loc u).Sph := (gl F m ρ (pt F P₀ hP₀).v hn).2.2.2.2.2.2.2.2.2.2.2.2
  refine ⟨ρ, ⟨uρ, inferInstance, ?_⟩, raρ, wt, rep, ?_⟩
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
end WeightSpreadDescent
end AutomorphyLifting.X
