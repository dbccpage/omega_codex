import Gln.Functoriality.SmallRank.GaloisRepresentations.LiftingTotallyReal.DihedralCosetSpan
import Gln.Functoriality.SmallRank.GaloisRepresentations.LiftingAnyWeight.BiquadraticDescent
import Gln.Functoriality.SmallRank.GaloisRepresentations.Polarisable.Twists
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial Filter
open AutomorphicRepresentationsGL (Cusp)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace AutomorphyLifting.Y
namespace SelfDualFormInfinityType
open AutomorphyLifting.E AutomorphyLifting.X
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res HarrisFields Fil HasCongruentHeckePolynomials GaloisPatchingTheorem
open AutomorphicTensorProduct

variable {l n : ℕ} [Fact l.Prime] {F : Fld} [NumberField F] {ι : Ql l ≃+* ℂ} {r : Rep n (Ol l)}

lemma gen_pow (hr : IsHom (Gal F) (gen r)) {g : G} (hg : g ∈ Gal F) (k : ℕ) : gen r (g ^ k) = gen r g ^ k := by
  induction k with
  | zero =>
    have := hr 1 (one_mem _) 1 (one_mem _)
    simpa using this
  | succ k ih => rw [pow_succ, hr _ (pow_mem hg k) _ hg, ih, pow_succ]

lemma eps_pow (g : G) (k : ℕ) : eps l (g ^ k) = eps l g ^ k := by
  induction k with
  | zero => simpa using GaloisComparison.eps_one l
  | succ k ih => rw [pow_succ, GaloisComparison.eps_mul, ih, pow_succ]

lemma tr_map (X : Matrix (Fin n) (Fin n) (Ql l)) : (ι.toRingHom.mapMatrix X).trace = ι X.trace := by
  simp [Matrix.trace, map_sum]

theorem ev_stable (hr : IsHom (Gal F) (gen r))
    (pol : ∀ g ∈ Gal F, eps l g ^ (n - 1) * (gen r g).val.trace = (gen r g⁻¹).val.trace)
    {P : Ideal Zb} (hP : P.IsMaximal) (hl : (l : Zb) ∉ P) {φ : G} (hφ : IsFrob F P φ) {M : Multiset ℂ}
    (hc : (gen r φ⁻¹).val.charpoly.map ι.toRingHom = AutomorphicRepresentationsGL.GaloisRepresentationBasics.pol M) :
    M.map (fun m => (GaloisComparison.qq F P : ℂ) ^ (n - 1) * m⁻¹) = M := by
  set A := ι.toRingHom.mapMatrix (gen r φ⁻¹).val with hA
  set B := ι.toRingHom.mapMatrix (gen r φ).val with hB
  have cA : A.charpoly = AutomorphicRepresentationsGL.GaloisRepresentationBasics.pol M := by rw [hA, RingHom.mapMatrix_apply, Matrix.charpoly_map, hc]
  have AB : A * B = 1 := by
    rw [hA, hB, ← map_mul, hr.inv hφ.1, ← Units.val_mul, inv_mul_cancel, Units.val_one, map_one]
  have cB := AutomorphicRepresentationsGL.GaloisRepresentationBasics.charpoly_inv₂ cA AB
  have rt : ∀ N : Multiset ℂ, (AutomorphicRepresentationsGL.GaloisRepresentationBasics.pol N).roots = N := fun N => by
    rw [AutomorphicRepresentationsGL.GaloisRepresentationBasics.pol, Polynomial.roots_multiset_prod_X_sub_C]
  refine AutomorphicRepresentationsGL.psum_inj fun k => ?_
  have tA := AutomorphicRepresentationsGL.tr_pow A k
  have tB := AutomorphicRepresentationsGL.tr_pow B k
  rw [cA, rt] at tA
  rw [cB, rt] at tB
  have e := pol (φ ^ k) (pow_mem hφ.1 k)
  have e1 : gen r (φ ^ k)⁻¹ = gen r φ⁻¹ ^ k := by
    rw [← inv_pow, gen_pow hr (inv_mem hφ.1)]
  rw [e1, gen_pow hr hφ.1, eps_pow, LocalLiftingRing.B.eps_frob hP hl hφ] at e
  have e2 := congrArg ι e
  have a1 : ι ((gen r φ ^ k).val.trace) = (B ^ k).trace := by
    rw [← tr_map, Units.val_pow_eq_pow_val, map_pow]
  have a2 : ι ((gen r φ⁻¹ ^ k).val.trace) = (A ^ k).trace := by
    rw [← tr_map, Units.val_pow_eq_pow_val, map_pow]
  rw [map_mul, a1, a2, tA, tB, map_pow, map_pow, map_natCast] at e2
  rw [← e2, Multiset.map_map, Multiset.map_map, ← Multiset.sum_map_mul_left]
  refine congrArg _ (Multiset.map_congr rfl fun m _ => ?_)
  simp only [Function.comp_apply, mul_pow, ← pow_mul]
  rw [mul_comm k]

theorem dual_eq (gl : BaseChangeAndInduction.Glob) (ex : BaseChangeAndInduction.LocalExponentBounds) (smo : BaseChangeAndInduction.UnitaryIsobaricStrongMultiplicityOne) (hn : 0 < n) {ρ : Cusp F (Fin n)} (uρ : ρ.Unitary)
    (hr : IsHom (Gal F) (gen r))
    (pol : ∀ g ∈ Gal F, eps l g ^ (n - 1) * (gen r g).val.trace = (gen r g⁻¹).val.trace)
    (a : IsAttachedHalfExponent ρ ι (hf n) r) : ρ.dual = ρ := by
  obtain ⟨-, B, hB⟩ := a
  obtain ⟨N₁, h₁, o₁⟩ := DworkFamily.BrauerFrobeniusData.exN B
  have l0 : l ≠ 0 := (Fact.out : l.Prime).ne_zero
  refine kb2.cusp_injective_isobaric_singleton (hn := hn) (hn' := hn) (smo F _ _ (kb2.unitary_isobaric_singleton₂ hn uρ.dual) (kb2.unitary_isobaric_singleton₂ hn uρ) ?_)
  filter_upwards [DworkFamily.BrauerFrobeniusData.ae_N F (mul_ne_zero h₁ l0)] with x hx
  obtain ⟨P, hP, ox⟩ := WeilDeligneTheory.exists_over F x
  obtain rfl : (pt F P hP).v = x := IsDedekindDomain.HeightOneSpectrum.ext ox
  have c := hx P ox
  rw [Nat.cast_mul] at c
  have c₁ : (N₁ : Zb) ∉ P := fun d => c (P.mul_mem_right _ d)
  have nl : (l : Zb) ∉ P := fun d => c (P.mul_mem_left _ d)
  obtain ⟨⟨_, sph⟩, fr⟩ := hB P hP (o₁ P c₁)
  obtain ⟨φ, hφ⟩ := exists_frob F P
  have e := fr.2 φ hφ
  rw [HalfExponentDescent.hp_pol] at e
  have ev := ev_stable hr pol hP nl hφ e
  have q0 : (GaloisComparison.qq F P : ℂ) ≠ 0 := by
    have := WeilDeligneTheory.one_lt_residueCard₁₃ F P
    exact_mod_cast (by omega : GaloisComparison.qq F P ≠ 0)
  set S := sat (ρ.loc (pt F P hP).v) with hS
  set c' : ℂ := (GaloisComparison.qq F P : ℂ) ^ (((hf n : ℤ) : ℂ) / 2) with hc'
  have c0 : c' ≠ 0 := by
    rw [hc', Ne, Complex.cpow_eq_zero_iff]
    exact fun h => q0 h.1
  have cc : (GaloisComparison.qq F P : ℂ) ^ (n - 1) = c' * c' := by
    rw [hc', ← Complex.cpow_add _ _ q0, add_halves, ← Complex.cpow_natCast]
    simp [hf]
  have inv : S.map (·⁻¹) = S := by
    refine Multiset.map_injective (mul_right_injective₀ c0) ?_
    rw [Multiset.map_map] at ev
    refine Eq.trans ?_ ev
    rw [Multiset.map_map]
    refine Multiset.map_congr rfl fun α _ => ?_
    simp only [Function.comp_apply, mul_inv, cc]
    field_simp
  simp only [satI, Multiset.singleton_bind]
  rw [(BaseChangeAndInduction.UnitarityOfLifts.sat_dual gl ex ρ hn uρ _ sph).2]
  exact inv

theorem inf_down [IsTotallyReal F] (bcw : TotallyRealFunctoriality.WeakBaseChangeRealOrCM) (wops : BaseChangeAndInduction.WeakLiftFormalProperties) (smo : BaseChangeAndInduction.UnitaryIsobaricStrongMultiplicityOne) (ibc : BaseChangeAndInduction.InfinitesimalCharacterOfLifts) (rr : TotallyRealFunctoriality.ReRes)
    (Q : TotallyRealFunctoriality.QuadraticTowerSquare F) (hn : 0 < n) {ρ : Cusp F (Fin n)} (uρ : ρ.Unitary) {π : Cusp Q.k (Fin n)} (uπ : π.Unitary)
    (wb : AutomorphicTensorProduct.WBC Q.le {AutomorphicTensorProduct.cf ρ hn} {AutomorphicTensorProduct.cf π hn}) (φ : Q.k →+* ℂ) : π.inf φ = ρ.inf (φ.comp (AutomorphicRepresentationsGL.incl Q.le)) := by
  have uA : AutomorphicTensorProduct.Unit ({AutomorphicTensorProduct.cf ρ hn} : AutomorphicTensorProduct.Isob F) := fun y m => Multiset.mem_singleton.1 m ▸ uρ
  have uB : AutomorphicTensorProduct.Unit ({AutomorphicTensorProduct.cf π hn} : AutomorphicTensorProduct.Isob Q.k) := fun y m => Multiset.mem_singleton.1 m ▸ uπ
  obtain ⟨A₁, u₁, w₁⟩ := bcw F Q.E Q.C₁.le (Or.inl inferInstance) (Or.inr inferInstance) _ uA
  obtain ⟨A₂, u₂, w₂⟩ := bcw Q.E Q.k Q.C₂.le (Or.inr inferInstance) (Or.inr inferInstance) _ u₁
  have w₃ : AutomorphicTensorProduct.WBC Q.le {AutomorphicTensorProduct.cf ρ hn} A₂ := ((wops _ _ Q.C₁.le {AutomorphicTensorProduct.cf ρ hn} {AutomorphicTensorProduct.cf ρ hn} A₁ A₁).2 w₁).2.2.2.2.2 _ Q.C₂.le _ w₂
  have e : A₂ = {AutomorphicTensorProduct.cf π hn} := smo _ _ _ u₂ uB (by filter_upwards [w₃, wb] with x a b; rw [a, b])
  subst e
  obtain ⟨a, rfl⟩ := DworkFamily.BrauerFrobeniusData.single bcw wops smo (Or.inr inferInstance) (Or.inr inferInstance) Q.C₂.le u₁ (π := cf π hn) uπ w₂
  have rk := ((wops _ _ Q.C₁.le {AutomorphicTensorProduct.cf ρ hn} {AutomorphicTensorProduct.cf ρ hn} {a} {a}).2 w₁).2.1
  rw [DworkFamily.F.FrobeniusDataRankOne.rk1, DworkFamily.F.FrobeniusDataRankOne.rk1] at rk
  obtain ⟨⟨m, τ⟩, hm⟩ := a
  obtain rfl : m = n := rk
  have uτ : τ.Unitary := u₁ _ (Multiset.mem_singleton_self _)
  have i₂ := (ibc _ _ 2 _ _ _ Q.C₂ Nat.prime_two inferInstance _ _ u₁ u₂).1 w₂ φ
  simp only [BaseChangeAndInduction.isobaricInfinitesimalCharacter, Multiset.singleton_bind] at i₂
  exact i₂.trans (UnitaryTraceFormula.PolarisableRepresentation.inf_lift rr Q.C₁.le hn uρ uτ w₁ (φ.comp (AutomorphicRepresentationsGL.incl Q.C₂.le)))

theorem infinityType_of_comp_inclusion {k : Fld} [NumberField k] (le : F ≤ k) {ρ : Cusp F (Fin n)} {π : Cusp k (Fin n)}
    (i : ∀ φ : k →+* ℂ, π.inf φ = ρ.inf (φ.comp (AutomorphicRepresentationsGL.incl le))) {h : HodgeTateWeightFamily l} (w : InfinityTypeMatchesHodgeTate ι π h) : InfinityTypeMatchesHodgeTate ι ρ h := fun ψ =>
  (i (rsC k ψ)).symm.trans (w ψ)
end SelfDualFormInfinityType
end AutomorphyLifting.Y
end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial Filter
open AutomorphicRepresentationsGL (Cusp)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace AutomorphyLifting.Y
open AutomorphyLifting.E AutomorphyLifting.X
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res HarrisFields Fil HasCongruentHeckePolynomials GaloisPatchingTheorem
open AutomorphicTensorProduct SelfDualFormInfinityType

theorem totallyRealDescent_of_baseChange (dn : TotallyRealFunctoriality.Down) (ga : E.GaloisRepresentationExistsEveryRank) (hAt : E.At) (smo : BaseChangeAndInduction.UnitaryIsobaricStrongMultiplicityOne) (wops : BaseChangeAndInduction.WeakLiftFormalProperties) (bcw : TotallyRealFunctoriality.WeakBaseChangeRealOrCM) (gl : BaseChangeAndInduction.Glob)
    (ex : BaseChangeAndInduction.LocalExponentBounds) (ibc : BaseChangeAndInduction.InfinitesimalCharacterOfLifts) (rr : TotallyRealFunctoriality.ReRes) (pl : AutomorphicTensorProduct.Places) (sf : AutomorphicTensorProduct.SplitF) : TotallyRealDescent := by
  intro l n _ F _ _ ι r h B₀ h1 rep pol fam
  have hn : 0 < n := by omega
  have hr : IsHom (Gal F) (gen r) := hu.hom_gen rep.1
  have tF : TotallyRealFunctoriality.IsTotallyRealOrCM₂ F := Or.inl inferInstance
  have hyp : ∀ Q : TotallyRealFunctoriality.QuadraticTowerSquare F, Q.Spl B₀ → ∃ A, WeightSpreadDescent.BiquadraticDescentRelation l n ι r h Q A ∧
      ∀ᶠ x in cofinite, satI A x = (HalfExponentDescent.tv ι F r (hf n) (und Q.le x)).map (· ^ fd Q.le x) := by
    intro Q hQ
    obtain ⟨π, c, cs, ra, ap, e⟩ := fam Q hQ
    refine ⟨{cf π hn}, ⟨π, hn, rfl, c, cs, ra, ap, e⟩, ?_⟩
    filter_upwards [HalfExponentDescent.ae_sat Q.le hr e] with x hx
    simpa only [satI, Multiset.singleton_bind] using hx
  obtain ⟨U, hU⟩ := dn F (HalfExponentDescent.tv ι F r (hf n)) (WeightSpreadDescent.BiquadraticDescentRelation l n ι r h) B₀ tF hyp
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
  have i₀ := inf_down bcw wops smo ibc rr Q₀ hn uρ uπ₀ w₀
  have wt : InfinityTypeMatchesHodgeTate ι ρ h := infinityType_of_comp_inclusion Q₀.le i₀ ap₀
  have raρ : ρ.IsRegularAlgebraic := WeightSpreadDescent.regularAlgebraic_descend Q₀.le i₀ ra₀
  have key : ∀ B : Finset (AutomorphicTensorProduct.Pl F), ∃ (Q : TotallyRealFunctoriality.QuadraticTowerSquare F) (π : Cusp Q.k (Fin m)), Q.Spl (B₀ ∪ B) ∧
      Irr (Gal Q.k) (gen r) ∧ IsUnitaryConjSelfDual π ∧ π.IsRegularAlgebraic ∧ IsAttachedHalfExponent π ι (hf m) r ∧ BaseChangeAndInduction.IsExactAtSplitPlaces Q.le {cf ρ hn} {cf π hn} := by
    intro B
    obtain ⟨Q, A, s, ⟨π, _, rfl, b3, b4, b5, _, b6⟩, -, -, e, -, -⟩ := hU B
    exact ⟨Q, π, s, b3, b4, b5, b6, e⟩
  obtain ⟨P₀, hP₀⟩ := Ideal.exists_maximal Zb
  have hs : ∀ᶠ u in cofinite, (ρ.loc u).Sph := (gl F m ρ (pt F P₀ hP₀).v hn).2.2.2.2.2.2.2.2.2.2.2.2
  have att : IsAttachedHalfExponent ρ ι (hf m) r := by
    refine ⟨rep, ?_⟩
    obtain ⟨Nr, nr0, hNr⟩ := HalfExponentDescent.unr_down (F := F) Q₀.le a₀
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
  exact ⟨ρ, uρ, dual_eq gl ex smo hn uρ hr pol att, raρ, wt, att⟩
end AutomorphyLifting.Y
end
end
