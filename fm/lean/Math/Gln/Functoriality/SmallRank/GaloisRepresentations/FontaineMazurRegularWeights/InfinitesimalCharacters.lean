import Gln.Functoriality.SmallRank.GaloisRepresentations.FontaineMazurRegularWeights.Hypotheses
import Gln.Functoriality.SmallRank.AutomorphicForms.BrauerDescent.FrobeniusData
open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial Filter
open AutomorphicRepresentationsGL (Cusp)
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace DworkFamily.X
open PolarisedDeformation AutomorphicTensorProduct DworkFamily DworkFamily.F

namespace BiquadraticInfinitesimalCharacter
def CuspidalDescentRelation₂ (l n : ℕ) [Fact l.Prime] {F : Fld} [NumberField F] (ι : Ql l ≃+* ℂ) (r : Rep n (Ol l)) (μ : HodgeTateWeightFamily l)
    (Q : TotallyRealFunctoriality.QuadraticTowerSquare F) (A : Isob Q.k) : Prop :=
  ∃ (π : Cusp Q.k (Fin n)) (hn : 0 < n), A = {cf π hn} ∧ Irr (Gal Q.k) (gen r) ∧ IsAutomorphicOfWeight l n Q.k ι r μ π

theorem inf_sq {F : Fld} [NumberField F] [IsCMField F] {n : ℕ} (bcw : TotallyRealFunctoriality.WeakBaseChangeRealOrCM) (wops : BaseChangeAndInduction.WeakLiftFormalProperties) (smo : BaseChangeAndInduction.UnitaryIsobaricStrongMultiplicityOne)
    (ibc : BaseChangeAndInduction.InfinitesimalCharacterOfLifts) (Q : TotallyRealFunctoriality.QuadraticTowerSquare F) (hn : 0 < n) {ρ : Cusp F (Fin n)} (uρ : ρ.Unitary) {π : Cusp Q.k (Fin n)}
    (uπ : π.Unitary) (wb : WBC Q.le {cf ρ hn} {cf π hn}) (φ : Q.k →+* ℂ) :
    ρ.inf (φ.comp (AutomorphicRepresentationsGL.incl Q.le)) = π.inf φ := by
  have uA : AutomorphicTensorProduct.Unit ({cf ρ hn} : Isob F) := fun y m => Multiset.mem_singleton.1 m ▸ uρ
  have uB : AutomorphicTensorProduct.Unit ({cf π hn} : Isob Q.k) := fun y m => Multiset.mem_singleton.1 m ▸ uπ
  obtain ⟨A₁, u₁, w₁⟩ := bcw F Q.E Q.C₁.le (Or.inr inferInstance) (Or.inr inferInstance) _ uA
  obtain ⟨A₂, u₂, w₂⟩ := bcw Q.E Q.k Q.C₂.le (Or.inr inferInstance) (Or.inr inferInstance) _ u₁
  have w₃ : WBC Q.le {cf ρ hn} A₂ := ((wops _ _ Q.C₁.le {cf ρ hn} {cf ρ hn} A₁ A₁).2 w₁).2.2.2.2.2 _ Q.C₂.le _ w₂
  have e : A₂ = {cf π hn} := smo _ _ _ u₂ uB (by filter_upwards [w₃, wb] with x a b; rw [a, b])
  subst e
  have i₂ := (ibc _ _ 2 _ _ _ Q.C₂ Nat.prime_two inferInstance _ _ u₁ u₂).1 w₂ φ
  have i₁ := (ibc _ _ 2 _ _ _ Q.C₁ Nat.prime_two inferInstance _ _ uA u₁).1 w₁ (φ.comp (AutomorphicRepresentationsGL.incl Q.C₂.le))
  have i := i₂.trans i₁
  have e2 : (φ.comp (AutomorphicRepresentationsGL.incl Q.C₂.le)).comp (AutomorphicRepresentationsGL.incl Q.C₁.le) = φ.comp (AutomorphicRepresentationsGL.incl Q.le) := rfl
  rw [e2] at i
  simp only [BaseChangeAndInduction.isobaricInfinitesimalCharacter, Multiset.singleton_bind] at i
  exact i.symm

theorem regularAlgebraic_of_weakBaseChange_square {F : Fld} [NumberField F] [IsCMField F] {n : ℕ} (bcw : TotallyRealFunctoriality.WeakBaseChangeRealOrCM) (wops : BaseChangeAndInduction.WeakLiftFormalProperties) (smo : BaseChangeAndInduction.UnitaryIsobaricStrongMultiplicityOne)
    (ibc : BaseChangeAndInduction.InfinitesimalCharacterOfLifts) (Q : TotallyRealFunctoriality.QuadraticTowerSquare F) (hn : 0 < n) {ρ : Cusp F (Fin n)} (uρ : ρ.Unitary) {π : Cusp Q.k (Fin n)}
    (uπ : π.Unitary) (wb : WBC Q.le {cf ρ hn} {cf π hn}) (ra : π.IsRegularAlgebraic) : ρ.IsRegularAlgebraic := by
  obtain ⟨a, ha⟩ := ra
  choose L hL using fun τ : F →+* ℂ => BrauerFrobeniusData.lift_emb Q.le τ
  refine ⟨fun τ => a (L τ), fun τ => ⟨(ha (L τ)).1, ?_⟩⟩
  have i := inf_sq bcw wops smo ibc Q hn uρ uπ wb (L τ)
  rw [hL τ] at i
  rw [i]
  exact (ha (L τ)).2

theorem mu_sq {l : ℕ} [Fact l.Prime] {F : Fld} [NumberField F] [IsCMField F] {n : ℕ} (bcw : TotallyRealFunctoriality.WeakBaseChangeRealOrCM) (wops : BaseChangeAndInduction.WeakLiftFormalProperties)
    (smo : BaseChangeAndInduction.UnitaryIsobaricStrongMultiplicityOne) (ibc : BaseChangeAndInduction.InfinitesimalCharacterOfLifts) (Q : TotallyRealFunctoriality.QuadraticTowerSquare F) (hn : 0 < n) {ρ : Cusp F (Fin n)} (uρ : ρ.Unitary)
    {π : Cusp Q.k (Fin n)} (uπ : π.Unitary) (wb : WBC Q.le {cf ρ hn} {cf π hn}) {ι : Ql l ≃+* ℂ} {μ : HodgeTateWeightFamily l}
    (h : InfMu ι μ π) : InfMu ι μ ρ := by
  intro j
  have i := inf_sq bcw wops smo ibc Q hn uρ uπ wb (rsC Q.k (ι.toRingHom.comp j))
  have e : (rsC Q.k (ι.toRingHom.comp j)).comp (AutomorphicRepresentationsGL.incl Q.le) = rsC F (ι.toRingHom.comp j) := rfl
  rw [e] at i
  rw [i]
  exact h j
end BiquadraticInfinitesimalCharacter

theorem automorphyBiquadraticDescentRegular_of_weakBaseChange (dn : TotallyRealFunctoriality.Down) (ga : AutomorphyLifting.GaloisRepresentationExistsOddRank) (smo : BaseChangeAndInduction.UnitaryIsobaricStrongMultiplicityOne) (wops : BaseChangeAndInduction.WeakLiftFormalProperties) (bcw : TotallyRealFunctoriality.WeakBaseChangeRealOrCM) (gl : BaseChangeAndInduction.Glob)
    (ex : BaseChangeAndInduction.LocalExponentBounds) (ibc : BaseChangeAndInduction.InfinitesimalCharacterOfLifts) (pl : AutomorphicTensorProduct.Places) (sf : AutomorphicTensorProduct.SplitF) : AutomorphyBiquadraticDescentRegular := by
  intro l n _ F _ _ ι r μ B₀ ho h1 rep pol fam
  have hn : 0 < n := by omega
  have hr : IsHom (Gal F) (gen r) := hu.hom_gen rep.1
  have tF : TotallyRealFunctoriality.IsTotallyRealOrCM₂ F := Or.inr inferInstance
  have hyp : ∀ Q : TotallyRealFunctoriality.QuadraticTowerSquare F, Q.Spl B₀ → ∃ A, BiquadraticInfinitesimalCharacter.CuspidalDescentRelation₂ l n ι r μ Q A ∧
      ∀ᶠ x in cofinite, satI A x = (BrauerFrobeniusData.tv ι F r (hf n) (und Q.le x)).map (· ^ fd Q.le x) := by
    intro Q hQ
    obtain ⟨π, c, e⟩ := fam Q hQ
    refine ⟨{cf π hn}, ⟨π, hn, rfl, c, e⟩, ?_⟩
    filter_upwards [BrauerFrobeniusData.ae_sat Q.le hr e.att] with x hx
    simpa only [satI, Multiset.singleton_bind] using hx
  obtain ⟨U, hU⟩ := dn F (BrauerFrobeniusData.tv ι F r (hf n)) (BiquadraticInfinitesimalCharacter.CuspidalDescentRelation₂ l n ι r μ) B₀ tF hyp
  obtain ⟨Q₀, A₀, s₀, ⟨π₀, _, rfl, _, a₀⟩, rk₀, w₀, _, un₀, _⟩ := hU ∅
  have uπ₀ : π₀.Unitary := a₀.conjSelfDual₂.1
  have uU : AutomorphicTensorProduct.Unit U := un₀ (kb2.unitary_isobaric_singleton₂ hn uπ₀)
  obtain ⟨a, rfl⟩ := BrauerFrobeniusData.single bcw wops smo tF (Or.inr inferInstance) Q₀.le uU (π := cf π₀ hn) uπ₀ w₀
  have ra : a.rk = n := by
    rw [DworkFamily.F.FrobeniusDataRankOne.rk1, DworkFamily.F.FrobeniusDataRankOne.rk1] at rk₀
    exact rk₀
  obtain ⟨⟨m, ρ⟩, hm⟩ := a
  obtain rfl : m = n := ra
  have uρ : ρ.Unitary := uU _ (Multiset.mem_singleton_self _)
  have raρ : ρ.IsRegularAlgebraic := BiquadraticInfinitesimalCharacter.regularAlgebraic_of_weakBaseChange_square bcw wops smo ibc Q₀ hn uρ uπ₀ w₀ a₀.ra
  have muρ : InfMu ι μ ρ := BiquadraticInfinitesimalCharacter.mu_sq bcw wops smo ibc Q₀ hn uρ uπ₀ w₀ a₀.inf
  have key : ∀ B : Finset (AutomorphicTensorProduct.Pl F), ∃ (Q : TotallyRealFunctoriality.QuadraticTowerSquare F) (π : Cusp Q.k (Fin m)), Q.Spl (B₀ ∪ B) ∧
      Irr (Gal Q.k) (gen r) ∧ IsAutomorphicOfWeight l m Q.k ι r μ π ∧ BaseChangeAndInduction.IsExactAtSplitPlaces Q.le {cf ρ hn} {cf π hn} := by
    intro B
    obtain ⟨Q, A, s, ⟨π, _, rfl, b3, b5⟩, -, -, e, -, -⟩ := hU B
    exact ⟨Q, π, s, b3, b5, e⟩
  obtain ⟨P₀, hP₀⟩ := Ideal.exists_maximal Zb
  have hs : ∀ᶠ u in cofinite, (ρ.loc u).Sph := (gl F m ρ (pt F P₀ hP₀).v hn).2.2.2.2.2.2.2.2.2.2.2.2
  refine ⟨ρ, ⟨uρ, inferInstance, ?_⟩, raρ, muρ, rep, ?_⟩
  · have u1 : AutomorphicTensorProduct.Unit ({cf (ρ.cj (IsCMField.complexConj F).toRingEquiv) hn} : Isob F) :=
      kb2.unitary_isobaric_singleton₂ hn (AutomorphicRepresentationsGL.ArthurClozelStrongLifting.unitary_cj_of_unitary uρ _)
    have u2 : AutomorphicTensorProduct.Unit ({cf ρ.dual hn} : Isob F) := kb2.unitary_isobaric_singleton₂ hn uρ.dual
    refine kb2.cusp_injective_isobaric_singleton (smo F _ _ u1 u2 ?_)
    have inj : Function.Injective (cv : AutomorphicTensorProduct.Pl F → AutomorphicTensorProduct.Pl F) := fun a b e => by
      rw [← BrauerFrobeniusData.conjPlace_conjPlace_of_isCMField sf a, ← BrauerFrobeniusData.conjPlace_conjPlace_of_isCMField sf b, e]
    filter_upwards [hs, inj.tendsto_cofinite.eventually hs] with u a b
    obtain ⟨Q, π, s, -, aut, e⟩ := key {u, cv u}
    have hsp : Q.Spl {u, cv u} := fun v hv => s v (Finset.mem_union_right _ hv)
    have := BrauerFrobeniusData.satake_complexConj_eq_satake_dual sf gl ex hn uρ a b (BrauerFrobeniusData.sat_inv pl sf gl ex Q hn uρ aut.conjSelfDual₂ e hsp a b)
    simpa only [satI, Multiset.singleton_bind] using this
  · obtain ⟨Nr, nr0, hNr⟩ := BrauerFrobeniusData.unr_down (F := F) Q₀.le a₀.att
    obtain ⟨Ns, ns0, hNs⟩ := DworkFamily.F.FrobeniusDataRankOne.exN_ae hs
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
    have uπ : π.Unitary := aut.conjSelfDual₂.1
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
end DworkFamily.X
