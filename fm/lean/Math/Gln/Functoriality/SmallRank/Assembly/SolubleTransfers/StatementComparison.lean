import Gln.Functoriality.SmallRank.GaloisRepresentations.SolubleArtin.StrongArtin
import Gln.ForMathlib.Compatibility.MemLp
import Gln.Functoriality.SmallRank.Statements.SolubleTransfers.Statement
import Gln.Functoriality.SmallRank.AutomorphicForms.Temperedness.CommutingEndomorphismGrowth
import Gln.Functoriality.SmallRank.LFunctions.ArtinConjecture.FiniteGroupAveraging
import Gln.Functoriality.SmallRank.GaloisRepresentations.Automorphy.SolubleDescent
import Gln.Functoriality.SmallRank.ClassFieldTheory.ArtinMap.ReciprocityStatements
import Gln.Functoriality.SmallRank.LFunctions.ArtinConjecture.IntermediateStatements
import Gln.Functoriality.SmallRank.AutomorphicForms.FieldTransport.NumberFieldModels
import Gln.Functoriality.SmallRank.ClassFieldTheory.CyclicExtensions.LocalComponents
import Gln.Functoriality.SmallRank.AutomorphicForms.HilbertModularForms.FourierCoefficients
import Gln.Functoriality.SmallRank.AutomorphicForms.CuspFormVectors.NumberTheoreticLemmas
section
open NumberField Filter Matrix
open scoped Classical Pointwise
set_option linter.unusedVariables false
noncomputable section
namespace SolubleTowers
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement AutomorphicTensorProduct BaseChangeAndInduction
structure AutomorphicTransferInputs : Prop where
  dn : RamanujanSelberg.DnF
  up : RamanujanSelberg.Up
  isobaricSumRealization₂ : RamanujanSelberg.IsobaricSumRealization
  rkl : RamanujanSelberg.RkL
  rks : RamanujanSelberg.Rks
  e2 : RamanujanSelberg.RepresentationToFormClauses
  tr : RamanujanSelberg.Tr
  t16 : RamanujanSelberg.FieldTowerTransport
  transportAlongFieldIso₂ : RamanujanSelberg.TransportAlongFieldIso
def AIt : Prop := ∀ (n : ℕ) (k K : Fld) [NumberField k] [NumberField K] (h : k ≤ K), Adm k → PrimeCyclicTowerLe n k K → ∀ B : Isob K, AutomorphicTensorProduct.Unit B →
  ∃ A : Isob k, AutomorphicTensorProduct.Unit A ∧ IsWeakAutomorphicInduction h B A ∧
    ∀ φ, isobaricInfinitesimalCharacter A φ = ∑ φ' ∈ Finset.univ.filter (fun φ' : K →+* ℂ => φ'.comp (incl h) = φ), isobaricInfinitesimalCharacter B φ'
def ModelsInAlgClosure : Prop := ∀ (K K' : Type) [Field K] [NumberField K] [Field K'] [NumberField K'] [Algebra K K'],
  ∃ (k k' : Fld) (_ : NumberField k) (_ : NumberField k') (_ : Algebra k k') (s : k ≃+* K) (σ : k' ≃+* K'), k ≤ k' ∧ RamanujanSelberg.Inc k k' ∧
    (∀ x, σ (algebraMap k k' x) = algebraMap K K' (s x)) ∧ (IsTotallyReal K → IsTotallyReal k) ∧ (Admissible K → Adm k) ∧
    (IsTower K K' → ∃ n, PrimeCyclicTowerLe n k k') ∧ (IsGalois K K' → (Module.finrank K K').Prime → ∃ t τ η, CycExt k k' (Module.finrank K K') t τ η)
def PlaceDictionary₃ : Prop := ∀ (k K : Fld) [NumberField k] [NumberField K] [Algebra k K] (h : k ≤ K), RamanujanSelberg.Inc k K →
  (∀ w : AutomorphicTensorProduct.Pl K, und h w = w.under (𝓞 k) ∧ fd h w = w.asIdeal.inertiaDeg (𝓞 k)) ∧ incl h = algebraMap k K ∧
  (∀ v : AutomorphicTensorProduct.Pl k, (∀ w : AutomorphicTensorProduct.Pl K, w.under (𝓞 k) = v → w.asIdeal.ramificationIdx (𝓞 k) = 1) →
    UnrIn h v ∧ ∀ P hP, (PolarisedDeformation.pt k P hP).v = v → Ine P ⊓ Gal k ≤ Gal K) ∧
  (∀ (a : Multiset ℂ) (b : AutomorphicTensorProduct.Pl K → Multiset ℂ) (v : AutomorphicTensorProduct.Pl k), 0 ∉ a → (∀ w, und h w = v → 0 ∉ b w) →
    (eulerPolynomial₂ a = ∏ w ∈ ov h v, Polynomial.expand ℂ (fd h w) (eulerPolynomial₂ (b w)) ↔
      a = ∑ᶠ w ∈ {w : AutomorphicTensorProduct.Pl K | w.under (𝓞 k) = v}, (b w).bind (Polynomial.nthRoots (w.asIdeal.inertiaDeg (𝓞 k))))) ∧
  ∀ A : Isob k, ∃ S : RamanujanSelberg.IsobaricMultiset k, RamanujanSelberg.rkS S = rank A ∧ (AutomorphicTensorProduct.Unit A → RamanujanSelberg.IsUnitaryIsobaric S ∧ ∀ τ, RamanujanSelberg.isobaricInfChar S τ = isobaricInfinitesimalCharacter A τ) ∧
    ∀ v, SphI A v → RamanujanSelberg.HasIsobaricSatake S v (satI A v)
def StrongArtinUnder (k : Fld) [NumberField k] (H : ∀ n, (Gal k →* Mat n ℂ) → Prop) : Prop := ∀ (n : ℕ) (ρ : Gal k →* Mat n ℂ), HasFiniteLevel₅ ρ → Irred ρ → H n ρ →
  ∃ π : CF k, MatchesAlmostEverywhere₂ {π} (WeilDeligneTheory.ch ρ) ∧ ∀ φ, isobaricInfinitesimalCharacter {π} φ = Multiset.replicate n 0
def ContragredientTransport : Prop := ∀ (K : Type) [Field K] [NumberField K] (k : Fld) [NumberField k] (s : k ≃+* K)
  (H : ∀ n, (Gal k →* Mat n ℂ) → Prop) (H' : ∀ N, (Gal(AlgebraicClosure K/K) →* GL (Fin N) ℂ) → Prop),
  (∀ (N : ℕ) (ρ : Gal(AlgebraicClosure K/K) →* GL (Fin N) ℂ) (θ : AlgebraicClosure K ≃+* Qb) (Φ : Gal k ≃* Gal(AlgebraicClosure K/K))
    (r : Gal k →* Mat N ℂ), (∀ (g : Gal k) z, θ (Φ g z) = (g : G) (θ z)) → (∀ g, r g = ((ρ (Φ g))⁻¹).valᵀ) → H' N ρ → H N r) →
  StrongArtinUnder k H → ArtinIf K H'
def E1 : Prop := ∀ (K K' : Type) [Field K] [NumberField K] [Field K'] [NumberField K'] [Algebra K K'], Admissible K →
  IsTower K K' → RamanujanSelberg.C1 K K' ∧ RamanujanSelberg.BaseChangeExists K K'
def E2 : Prop := ∀ (K K' : Type) [Field K] [NumberField K] [Field K'] [NumberField K'] [Algebra K K'], Admissible K →
  IsGalois K K' → (Module.finrank K K').Prime → Criteria K K'
def ForallTotallyRealTowers (P : ∀ (F K : Type) [Field F] [NumberField F] [Field K] [NumberField K] [Algebra F K], Prop) : Prop :=
  ∀ (F K : Type) [Field F] [NumberField F] [IsTotallyReal F] [Field K] [NumberField K] [Algebra F K], IsTower F K → P F K
def E3 : Prop := ForallTotallyRealTowers fun F K _ _ _ _ _ => Tensor F K
def E4 : Prop := ForallTotallyRealTowers fun F K _ _ _ _ _ => RamanujanSelberg.SymmetricPowerLifts K
def E5 : Prop := ForallTotallyRealTowers fun F K _ _ _ _ _ => ArtinIf K fun _ ρ => Group.IsSolvable ρ.range
end SolubleTowers
end
end
section
open NumberField Matrix IsDedekindDomain
open scoped Classical Pointwise
set_option linter.unusedVariables false
noncomputable section
namespace SolubleTowers.E5
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement AutomorphicTensorProduct BaseChangeAndInduction
variable {k : Fld} [NumberField k] {N : ℕ}

theorem sat_of (hU : ExU) (hE : MtE) (r : Gal k →* Mat N ℂ) (hf : HasFiniteLevel₅ r) (π : CF k) (hm : MatchesAlmostEverywhere₂ {π} (WeilDeligneTheory.ch r))
    (Q : Ideal Zb) (hQ : Q.IsMaximal) (g : Gal k) (hg : IsFrob k Q g.1) (hI : ∀ i : Gal k, i.1 ∈ Ine Q → r i = 1) :
    SphI {π} (PolarisedDeformation.pt k Q hQ).v ∧ satI {π} (PolarisedDeformation.pt k Q hQ).v = (r g⁻¹).charpoly.roots := by
  have hc : Chf k (WeilDeligneTheory.ch r) := ⟨N, r, hf, fun g => subgroupExtendByZero_of_mem₂ _ g.2⟩
  obtain ⟨t, m⟩ := hU k {π} (WeilDeligneTheory.ch r) Q hQ hc hm (fun i hi => by
    rw [show WeilDeligneTheory.ch r i = (r ⟨i, hi.2⟩).trace from subgroupExtendByZero_of_mem₂ _ hi.2, hI ⟨i, hi.2⟩ hi.1,
      show WeilDeligneTheory.ch r 1 = (r 1).trace from subgroupExtendByZero_of_mem₂ _ (one_mem _), map_one])
  refine ⟨t.1, ?_⟩
  obtain ⟨-, -, -, h4⟩ := hE k
  have hW : (g : G) ∈ WW k Q := mem_weilGroup_of_isFrob hg
  have hd : deg k Q (g : G)⁻¹ = -1 := by
    have := deg_zpow hW (-1)
    rw [_root_.zpow_neg_one, deg_frob hg] at this
    simpa using this
  let w : PrimeWithFrobenius k := ⟨Q, hQ, g⁻¹, inv_mem hW, hd⟩
  have e := (h4 {π} (fun x => (r x).trace) hc).1 w m
  refine AutomorphicRepresentationsGL.psum_inj fun j => ?_
  refine (e j).trans ?_
  show (r (g⁻¹ ^ j)).trace = _
  rw [map_pow]
  exact AutomorphicRepresentationsGL.tr_pow _ j

theorem hasFiniteLevel_dual (hK : ArtinSatoTate.OpenKer) (ρ : Gal(Qb/k) →* GL (Fin N) ℂ) (hc : Continuous ρ) : HasFiniteLevel₅ (ArtinSatoTate.dualI ρ) := by
  have := ArtinSatoTate.DualRepresentation₂.galois_k (k := k)
  obtain ⟨M, hM, h1⟩ := ((hK k Qb N ρ).1).1 hc
  have : FiniteDimensional ℚ M := Module.Finite.trans k M
  let e : M ≃ₗ[ℚ] (M.restrictScalars ℚ : Fld) :=
    { toFun := fun x => ⟨x.1, x.2⟩
      invFun := fun x => ⟨x.1, x.2⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  refine ⟨M.restrictScalars ℚ, Module.Finite.equiv e, fun u hu => ?_⟩
  have h2 : IntermediateField.fixingSubgroupEquiv k u ∈ M.fixingSubgroup := by
    rw [IntermediateField.mem_fixingSubgroup_iff]
    intro x hx
    exact (IntermediateField.mem_fixingSubgroup_iff _ _).1 hu x hx
  rw [ArtinSatoTate.DualRepresentation₂.contragredientGalois_apply, h1 _ h2]
  simp

theorem entire (hF : LFactorsAtAllFinitePlaces) (hL : ArtinSatoTate.GodementJacquetLFunction₂) (hD : ArtinSatoTate.FrobeniusContragredientCompat) (hN : ArtinSatoTate.NonTriv) (hK : ArtinSatoTate.OpenKer) (hR : ArtinSatoTate.Roots)
    (hH : ArtinSatoTate.Hol) (hI : ArtinSatoTate.Indep) (ρ : Gal(Qb/k) →* GL (Fin N) ℂ) (hc : Continuous ρ) (h1 : ρ ≠ 1) (π : CF k)
    (hm : MatchesAlmostEverywhere₂ {π} (WeilDeligneTheory.ch (ArtinSatoTate.dualI ρ))) : ∃ Λ : ℂ → ℂ, Differentiable ℂ Λ ∧ ArtinSatoTate.IsArtinLFunction ρ Λ := by
  have : IsGalois k Qb := ⟨⟩
  have fin : Finite ρ.range := (hK k Qb N ρ).2 ((hK k Qb N ρ).1.1 hc)
  have hfl := hasFiniteLevel_dual hK ρ hc
  obtain ⟨L, fd, t⟩ := hfl
  let πu : UC k := ⟨π.1, π.2, hm.1 π (Multiset.mem_singleton_self _)⟩
  have : ∀ v : ArtinSatoTate.Pl k, ∃ Φ : ArtinSatoTate.FrobAt Qb v, ∀ s, SymmetricPowerDeduction.Loc.ParameterLFactorInv ((TotallyRealAndCMFunctoriality.cuspidalLocalParameters πu).fin v) s =
      Φ.euler ρ ((Ideal.absNorm v.asIdeal : ℂ) ^ (-s)) := fun v => by
    have le : WW k (ptV k v).P ≤ Gal k := fun g hg => ((weil.le (ptV k v)).2 hg).2
    let V : WeilDeligneRep₂ k (ptV k v).P ℂ N := ⟨(ArtinSatoTate.dualI ρ).comp (Subgroup.inclusion le), 0,
      ⟨L, fd, fun g _ hg => t ⟨g, le g.2⟩ hg⟩, IsNilpotent.zero, fun _ => by simp⟩
    have e : ∀ w (g : Gal k), (g : G) = w.1 → V.ρ w = ArtinSatoTate.dualI ρ g := fun w g hg =>
      congrArg (ArtinSatoTate.dualI ρ) (Subtype.ext hg.symm)
    obtain ⟨Φ, h⟩ := hD k N ρ fin v V rfl e
    exact ⟨Φ, fun s => (hF k N (ArtinSatoTate.dualI ρ) π ⟨L, fd, t⟩ hm v V rfl e s).trans (h s)⟩
  choose Φ hΦ using this
  obtain ⟨f, x₀, df, hp⟩ := hL k πu fun ⟨t, ht⟩ => h1 (hN k N ρ hc Φ t fun v s => (hΦ v s).symm.trans (ht v s))
  choose A hA using fun v => hR k Qb N ρ fin v (Φ v)
  refine ⟨f, df, fun Ψ s h => ?_⟩
  have := hH k N A f x₀ (fun v => ⟨(hA v).1, fun a m => ((hA v).2.1 a m).le⟩) df
    (fun s h => by simpa only [hΦ, (hA _).2.2] using hp s h) s h
  simpa only [← (hA _).2.2, ArtinSatoTate.FrobAt.euler_eq, hI k Qb _ _ _ (Φ _) (Ψ _)] using this
end SolubleTowers.E5
end
end
section
open NumberField Matrix IsDedekindDomain
open scoped Classical Pointwise
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace SolubleTowers.E5
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement AutomorphicTensorProduct BaseChangeAndInduction

theorem tr_L {F L F' L' : Type} [Field F] [NumberField F] [Field L] [Algebra F L] [Field F'] [NumberField F'] [Field L']
    [Algebra F' L'] [IsGalois F L] (e : F ≃+* F') (E : L ≃+* L') (h : ∀ a, E (algebraMap F L a) = algebraMap F' L' (e a))
    {N : ℕ} (ρ : Gal(L/F) →* GL (Fin N) ℂ) (Λ : ℂ → ℂ)
    (hL : ArtinSatoTate.IsArtinLFunction (ρ.comp (ArtinSatoTate.Tr.cjM e E h).symm.toMonoidHom) Λ) : ArtinSatoTate.IsArtinLFunction ρ Λ := fun Φ s hs => by
  let ev := ArtinSatoTate.Tr.plE (RingOfIntegers.mapRingEquiv e)
  have hv : ∀ v', v' = ev (ev.symm v') := fun v' => (ev.apply_symm_apply v').symm
  have key := hL (fun v' => ArtinSatoTate.Tr.trFrob e E h (Φ (ev.symm v')) v' (hv v')) s hs
  refine (Equiv.hasProd_iff ev.symm).1 ?_
  convert key using 2 with v'
  simp only [Function.comp]
  rw [ArtinSatoTate.Tr.euler_tr, ArtinSatoTate.Tr.norm_tr e (hv v')]

variable {K : Type} [Field K] [NumberField K] {k : Fld} [NumberField k] {N : ℕ}

theorem ex_E (s : k ≃+* K) : ∃ E : AlgebraicClosure K ≃+* Qb, ∀ a, E (algebraMap K _ a) = algebraMap k Qb (s.symm a) := by
  have : IsAlgClosure k Qb := ⟨inferInstance, Algebra.IsAlgebraic.tower_top (K := ℚ) k⟩
  exact ⟨IsAlgClosure.equivOfEquiv (AlgebraicClosure K) Qb s.symm, fun a => IsAlgClosure.equivOfEquiv_algebraMap _ _ _ a⟩

theorem auto_of (T : AutomorphicTransferInputs) (hU : ExU) (hE : MtE) (hA : MtA) (s : k ≃+* K) (E : AlgebraicClosure K ≃+* Qb)
    (h : ∀ a, E (algebraMap K _ a) = algebraMap k Qb (s.symm a)) (Φ : Gal k ≃* Gal(AlgebraicClosure K/K))
    (hΦ : ∀ (g : Gal k) z, E (Φ g z) = (g : G) (E z)) (ρ : Gal(AlgebraicClosure K/K) →* GL (Fin N) ℂ)
    (r : Gal k →* Mat N ℂ) (hr : ∀ g, r g = ((ρ (Φ g))⁻¹).valᵀ) (hfl : HasFiniteLevel₅ r) (π : CF k) (hm : MatchesAlmostEverywhere₂ {π} (WeilDeligneTheory.ch r))
    (hinf : ∀ φ, isobaricInfinitesimalCharacter {π} φ = Multiset.replicate N 0) : Automorphic ρ := by
  obtain ⟨pl, hpl, htr⟩ := T.tr K k s.symm
  let πu : UC k := ⟨π.1, π.2, hm.1 π (Multiset.mem_singleton_self _)⟩
  obtain ⟨π', hn', hi', hv'⟩ := htr πu
  obtain ⟨f, hn, hv, hinf'⟩ := T.up K π'
  have hrank : π.rk = N := by
    have e1 := (hA k {π} {π} (WeilDeligneTheory.ch r) (WeilDeligneTheory.ch r) hm).2.1
    have e2 : WeilDeligneTheory.ch r 1 = (N : ℂ) := by
      rw [show WeilDeligneTheory.ch r 1 = (r 1).trace from subgroupExtendByZero_of_mem₂ _ (one_mem _), map_one]
      simp
    rw [e2] at e1
    simpa [AutomorphicTensorProduct.rank] using e1
  let T' : 𝓞 (AlgebraicClosure K) ≃+* Zb := RingOfIntegers.mapRingEquiv E
  have hTs : ∀ (g : Gal k) (x : 𝓞 (AlgebraicClosure K)), T' (Φ g • x) = (g : G) • T' x := fun g x => Subtype.ext (hΦ g x)
  have hTa : ∀ x : 𝓞 K, T' (algebraMap (𝓞 K) _ x) = algebraMap (𝓞 k) Zb (RingOfIntegers.mapRingHom (s.symm : K →+* k) x) :=
    fun x => Subtype.ext (h x)
  refine ⟨f, hn.trans (hn'.trans hrank), ?_, fun τ => ?_⟩
  · intro v P σ hP hu hI hF
    obtain ⟨w, rfl⟩ := pl.surjective v
    obtain ⟨g, rfl⟩ := Φ.surjective σ
    let Q : Ideal Zb := P.comap T'.symm.toRingHom
    have hQ : ∀ x, T' x ∈ Q ↔ x ∈ P := fun x => by simp [Q, Ideal.mem_comap]
    have hQu : Q.under (𝓞 k) = w.asIdeal := by
      ext x
      obtain ⟨y, rfl⟩ := (RingOfIntegers.mapRingEquiv s.symm).surjective x
      change algebraMap _ Zb (RingOfIntegers.mapRingHom (s.symm : K →+* k) y) ∈ Q ↔
        RingOfIntegers.mapRingHom (s.symm : K →+* k) y ∈ _
      rw [← hTa, hQ, ← hpl, ← hu]; rfl
    have : Q.IsPrime := Ideal.comap_isPrime _ _
    have hmQ : Q.IsMaximal := by
      refine CompatibilityTheory.Ideal.isMaximal_of_isIntegral_of_isMaximal_comap (R := 𝓞 k) Q ?_
      change (Q.under (𝓞 k)).IsMaximal
      rw [hQu]; exact w.isMaximal
    have hcard : Nat.card (𝓞 k ⧸ Q.under (𝓞 k)) = Ideal.absNorm (pl w).asIdeal := by
      rw [hQu, Ideal.absNorm_apply, Submodule.cardQuot_apply]
      refine (Nat.card_congr (Ideal.quotientEquiv _ _ (RingOfIntegers.mapRingEquiv s.symm) ?_).toEquiv).symm
      have : (pl w).asIdeal = w.asIdeal.comap (RingOfIntegers.mapRingEquiv s.symm : 𝓞 K →+* 𝓞 k) := Ideal.ext (hpl w)
      rw [this]
      exact (Ideal.map_comap_of_surjective (RingOfIntegers.mapRingEquiv s.symm : 𝓞 K →+* 𝓞 k)
        (RingOfIntegers.mapRingEquiv s.symm).surjective _).symm
    obtain ⟨h1, h2⟩ := sat_of hU hE r hfl π hm Q hmQ g ⟨g.2, fun x => by
      obtain ⟨y, rfl⟩ := T'.surjective x
      rw [hcard, ← hTs, ← map_pow, ← map_sub, hQ]; exact hF y⟩ (fun i hi => by
      have e := hI (Φ i) fun x => by
        rw [← hQ, map_sub, hTs]; exact hi (T' x)
      rw [hr, e]; simp)
    have hwv : (PolarisedDeformation.pt k Q hmQ).v = w := HeightOneSpectrum.ext ((PolarisedDeformation.pt k Q hmQ).ov.symm.trans hQu)
    rw [hwv] at h1 h2
    have sp : RamanujanSelberg.sph πu w := h1 π (Multiset.mem_singleton_self _)
    have e : RamanujanSelberg.sat πu w = (ρ (Φ g)).val.charpoly.roots := by
      have e1 : RamanujanSelberg.sat πu w = satI {π} w := by simp [satI]; rfl
      rw [e1, h2, hr, map_inv, map_inv, inv_inv, charpoly_transpose]
    have := hv (pl w) ((hv' w).1.2 sp)
    have e3 : RamanujanSelberg.satR π'.1.2 (pl w) = RamanujanSelberg.sat πu w := (hv' w).2.1 sp
    rwa [e3, e] at this
  · have e1 := hi' (τ.comp (s : k →+* K))
    have e2 : RamanujanSelberg.inf πu (τ.comp (s : k →+* K)) = Multiset.replicate N 0 := by
      have := hinf (τ.comp (s : k →+* K))
      simpa [isobaricInfinitesimalCharacter] using this
    rw [e2, RingHom.comp_assoc] at e1
    have e3 : ((s : k →+* K).comp (s.symm : K →+* k)) = RingHom.id K := by ext; simp
    rw [e3, RingHom.comp_id] at e1
    have := hinf' τ
    rwa [show π'.1.2.inf τ = _ from e1] at this
end SolubleTowers.E5
end
end
section
open NumberField Matrix IsDedekindDomain
open scoped Classical Pointwise
set_option linter.unusedVariables false
noncomputable section
namespace SolubleTowers
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement AutomorphicTensorProduct BaseChangeAndInduction

namespace E5
theorem ker_iff {Γ Δ : Type} [Group Γ] [Group Δ] {N : ℕ} (ρ : Δ →* GL (Fin N) ℂ) (Φ : Γ ≃* Δ) (r : Γ →* Mat N ℂ)
    (hr : ∀ g, r g = ((ρ (Φ g))⁻¹).valᵀ) (g : Γ) : r g = 1 ↔ ρ (Φ g) = 1 := by
  rw [hr]
  constructor
  · intro h
    have h2 : ((ρ (Φ g))⁻¹).val = 1 := by simpa using congrArg transpose h
    exact inv_eq_one.1 (Units.ext h2)
  · intro h
    rw [h]; simp
theorem sol_quot {Γ T : Type} [Group Γ] [Group T] (R : Subgroup Γ) [R.Normal] (f : Γ →* T) (hf : ∀ g, g ∈ R ↔ f g = 1)
    [Group.IsSolvable T] : Group.IsSolvable (Γ ⧸ R) := by
  have e : f.ker = R := by ext g; rw [MonoidHom.mem_ker, hf]
  have : Group.IsSolvable (Γ ⧸ f.ker) := Group.isSolvable_of_isSolvable_injective (QuotientGroup.kerLift_injective f)
  exact Group.isSolvable_of_surjective (f := (QuotientGroup.quotientMulEquivOfEq e).toMonoidHom) (MulEquiv.surjective _)
theorem rad_grp {Γ Δ T : Type} [Group Γ] [Group Δ] [Group T] (Φ : Γ ≃* Δ) (ρ : Δ →* T) (M : Subgroup Δ) [M.Normal]
    (R : Subgroup Γ) [R.Normal] (hR : ∀ g, g ∈ R ↔ ρ (Φ g) = 1) [Group.IsSolvable (M.map ρ)] :
    ∃ Nn : Subgroup Γ, Nn.Normal ∧ R ≤ Nn ∧ (∀ g, Φ g ∈ M → g ∈ Nn) ∧ Group.IsSolvable (Nn ⧸ R.subgroupOf Nn) := by
  have hmem : ∀ n ∈ (M ⊔ ρ.ker).comap Φ.toMonoidHom, ρ (Φ n) ∈ M.map ρ := fun n hn => by
    have h1 : Φ n ∈ ((M ⊔ ρ.ker : Subgroup Δ) : Set Δ) := Subgroup.mem_comap.1 hn
    rw [Subgroup.mul_normal] at h1
    obtain ⟨a, ha, b, hb, e⟩ := Set.mem_mul.1 h1
    refine ⟨a, ha, ?_⟩
    have e2 : ρ (Φ n) = ρ a * ρ b := by
      rw [← map_mul]; exact congrArg ρ e.symm
    rw [e2, MonoidHom.mem_ker.1 hb, mul_one]
  refine ⟨(M ⊔ ρ.ker).comap Φ.toMonoidHom, inferInstance, fun g hg => ?_, fun g hg => ?_, ?_⟩
  · exact Subgroup.mem_comap.2 (Subgroup.mem_sup_right (MonoidHom.mem_ker.2 ((hR g).1 hg)))
  · exact Subgroup.mem_comap.2 (Subgroup.mem_sup_left hg)
  · refine sol_quot _ ((ρ.comp (Φ.toMonoidHom.comp (Subgroup.subtype _))).codRestrict (M.map ρ)
      fun n => hmem n.1 n.2) fun g => ?_
    rw [Subgroup.mem_subgroupOf, hR]
    exact ⟨fun h => Subtype.ext h, fun h => congrArg Subtype.val h⟩
end E5

theorem contragredientTransport_of_hypotheses (T : AutomorphicTransferInputs) (hU : ExU) (hF : LFactorsAtAllFinitePlaces) (hA : MtA) (hE : MtE) (hL : ArtinSatoTate.GodementJacquetLFunction₂) (hD : ArtinSatoTate.FrobeniusContragredientCompat) (hN : ArtinSatoTate.NonTriv)
    (hK : ArtinSatoTate.OpenKer) (hR : ArtinSatoTate.Roots) (hH : ArtinSatoTate.Hol) (hI : ArtinSatoTate.Indep) : ContragredientTransport := by
  intro K _ _ k _ s H H' hH' hQ N ρ hc hi hρ
  obtain ⟨E, h⟩ := E5.ex_E s
  have : IsGalois k Qb := ⟨⟩
  have hsym := ArtinSatoTate.Tr.symm_algebraMap_of_compatible s.symm E h
  have hc' : Continuous (ρ.comp (ArtinSatoTate.Tr.cjM s.symm E h).symm.toMonoidHom) :=
    hc.comp (ArtinSatoTate.Tr.continuous_galConjHom s.symm.symm E.symm hsym)
  have hi' : (ArtinSatoTate.rep (ρ.comp (ArtinSatoTate.Tr.cjM s.symm E h).symm.toMonoidHom)).IsIrreducible :=
    (OrderIso.isSimpleOrder_iff (ArtinSatoTate.Tr.subIso (ArtinSatoTate.rep ρ) (ArtinSatoTate.Tr.cjM s.symm E h).symm)).1 hi
  let Φ : Gal k ≃* Gal(AlgebraicClosure K/K) :=
    (IntermediateField.fixingSubgroupEquiv k).trans (ArtinSatoTate.Tr.cjM s.symm E h).symm
  have hΦ : ∀ (g : Gal k) z, E (Φ g z) = (g : G) (E z) := fun g z => by
    show E (E.symm ((g : G) (E.symm.symm z))) = _
    simp
  have hr : ∀ g, ArtinSatoTate.dualI (ρ.comp (ArtinSatoTate.Tr.cjM s.symm E h).symm.toMonoidHom) g = ((ρ (Φ g))⁻¹).valᵀ := fun g => rfl
  have hfl := E5.hasFiniteLevel_dual hK _ hc'
  obtain ⟨π, hm, hinf⟩ := hQ N _ hfl (ArtinSatoTate.DualRepresentation₂.irr_dual _ hi') (hH' N ρ E Φ _ hΦ hr hρ)
  refine ⟨E5.auto_of T hU hE hA s E h Φ hΦ ρ _ hr hfl π hm hinf, fun h1 => ?_⟩
  obtain ⟨Λ, hΛ, hL'⟩ := E5.entire hF hL hD hN hK hR hH hI _ hc' (fun H => h1 (MonoidHom.ext fun g => by
    have := DFunLike.congr_fun H (ArtinSatoTate.Tr.cjM s.symm E h g)
    simpa using this)) π hm
  exact ⟨Λ, hΛ, E5.tr_L s.symm E h ρ Λ hL'⟩

theorem e5 (hB : ContragredientTransport) (hM : ModelsInAlgClosure) (hT : StrongArtinTower) (hV : VirtualIrreducibleCuspidal) (hG : VAg) (h0 : ArtinInfinityTypeOfMatching) (hW : TwF) : E5 := by
  intro F K _ _ _ _ _ _ ht
  obtain ⟨k, k', _, _, _, s, σ, -, -, -, hre, -, htw, -⟩ := hM F K
  obtain ⟨n, hn⟩ := htw ht
  have hTow : Tow k' := ⟨k, inferInstance, n, hre inferInstance, hn⟩
  refine hB K k' σ (fun n r => Sol r) _ (fun N ρ θ Φ r hΦ hr hs => ?_) (fun n r hf hi hs => ?_)
  · have : Group.IsSolvable ρ.range := hs
    exact E5.sol_quot r.ker (ρ.rangeRestrict.comp Φ.toMonoidHom) fun g => by
      rw [MonoidHom.mem_ker, E5.ker_iff ρ Φ r hr g]
      exact ⟨fun h => Subtype.ext h, fun h => congrArg Subtype.val h⟩
  · obtain ⟨A, hA⟩ := hT k' n r hTow hf hs
    have hc : Chf k' (WeilDeligneTheory.ch r) := ⟨n, r, hf, fun g => subgroupExtendByZero_of_mem₂ _ g.2⟩
    obtain ⟨π, hπ⟩ := hV k' _ ⟨n, r, hf, hi, fun g => subgroupExtendByZero_of_mem₂ _ g.2⟩ ((hG k').2.2.1 A _ hc hA)
    exact ⟨π, hπ, h0 k' n r _ hf hπ (.inl ⟨(hW.2.2.2.2.2.1 k').2.1 (.inl hTow), hs⟩)⟩

theorem radical (hB : ContragredientTransport) (hM : ModelsInAlgClosure) (hR : StrongArtinSolubleTotallyReal) (h0 : ArtinInfinityTypeOfMatching) : Radical := by
  intro F _ _ _
  obtain ⟨k, k', _, _, _, s, σ, -, -, -, hre, -⟩ := hM F F
  have : IsTotallyReal k := hre inferInstance
  refine hB F k s (fun n r => Rad r) _ (fun N ρ θ Φ r hΦ hr hs => ?_) (fun n r hf hi hs => ?_)
  · have hs' : Group.IsSolvable ((Subgroup.normalClosure {c : Gal(AlgebraicClosure F/F) |
        ∃ φ : AlgebraicClosure F →+* ℂ, ComplexEmbedding.IsConj φ c}).map ρ) := hs
    obtain ⟨Nn, a, b, c, d⟩ := E5.rad_grp Φ ρ (Subgroup.normalClosure {c : Gal(AlgebraicClosure F/F) |
        ∃ φ : AlgebraicClosure F →+* ℂ, ComplexEmbedding.IsConj φ c}) r.ker fun g => MonoidHom.mem_ker.trans (E5.ker_iff ρ Φ r hr g)
    refine ⟨Nn, a, b, d, ?_⟩
    rintro v g ⟨φ, -, hφ⟩
    refine c _ (Subgroup.subset_normalClosure ⟨φ.comp θ.toRingHom, ?_⟩)
    ext1 z
    simp only [ComplexEmbedding.conjugate_coe_eq, RingHom.comp_apply]
    exact ((congrArg φ (hΦ g z)).trans (hφ _)).symm
  · obtain ⟨π, hπ⟩ := hR k n r inferInstance hf hi hs
    exact ⟨π, hπ, h0 k n r _ hf hπ (.inr ⟨inferInstance, hs⟩)⟩
end SolubleTowers
end
end
section
open NumberField IntermediateField
open scoped Classical
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
noncomputable section
namespace SolubleTowers
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement AutomorphicTensorProduct BaseChangeAndInduction
namespace InductionAlongTowers
section gp
variable {Γ Γ' : Type} [Group Γ] [Group Γ']
def dS (X : Subgroup Γ) : ℕ → Subgroup Γ
  | 0 => X
  | n + 1 => ⁅dS X n, dS X n⁆
theorem derivedSeriesOf_succ_le (X : Subgroup Γ) (n : ℕ) : dS X (n + 1) ≤ dS X n :=
  Subgroup.commutator_le.2 fun a ha b hb => by
    rw [commutatorElement_def]
    exact mul_mem (mul_mem (mul_mem ha hb) (inv_mem ha)) (inv_mem hb)
theorem antitone_derivedSeriesOf (X : Subgroup Γ) : Antitone (dS X) := antitone_nat_of_succ_le (derivedSeriesOf_succ_le X)
theorem derivedSeries_subgroup_map (f : Γ →* Γ') (X : Subgroup Γ) (n : ℕ) : (dS X n).map f = dS (X.map f) n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [dS, Subgroup.map_commutator, ih]
theorem dS_eq_map_derivedSeries (X : Subgroup Γ) (n : ℕ) : dS X n = (derivedSeries X n).map X.subtype := by
  induction n with
  | zero => ext x; simp [dS]
  | succ n ih => simp only [dS, derivedSeries_succ, Subgroup.map_commutator, ← ih]
theorem exists_dS_le_of_isSolvable_quotient (A N : Subgroup Γ) [hn : (N.subgroupOf A).Normal] (hs : Group.IsSolvable (A ⧸ N.subgroupOf A)) :
    ∃ m, dS A m ≤ N := by
  obtain ⟨m, hm⟩ := (Group.isSolvable_def _).1 hs
  have h1 : (derivedSeries A m).map (QuotientGroup.mk' (N.subgroupOf A)) = ⊥ := by
    rw [map_derivedSeries_eq (QuotientGroup.mk'_surjective _) m]
    exact hm
  rw [Subgroup.map_eq_bot_iff, QuotientGroup.ker_mk'] at h1
  refine ⟨m, ?_⟩
  rw [dS_eq_map_derivedSeries]
  rintro _ ⟨x, hx, rfl⟩
  exact Subgroup.mem_subgroupOf.1 (h1 hx)
theorem gp [Finite Γ] (A N : Subgroup Γ) (f : Γ →* Γ) (hf : Function.Injective f) (m : ℕ) (hm : dS A m ≤ N)
    (hN : N ≤ A.map f) : ∃ n, dS (A.map f) n ≤ N := by
  obtain ⟨n₀, h₀⟩ : ∃ n₀, ∀ n, n₀ ≤ n → dS A n₀ = dS A n := by
    have : WellFoundedGT (Subgroup Γ)ᵒᵈ := inferInstance
    obtain ⟨n₀, h⟩ := WellFoundedGT.monotone_chain_condition
      (⟨fun n => OrderDual.toDual (dS A n), fun a b hab => antitone_derivedSeriesOf A hab⟩ : ℕ →o (Subgroup Γ)ᵒᵈ)
    exact ⟨n₀, fun n hn => h n hn⟩
  let n₁ := max n₀ m
  have hp : ⁅dS A n₁, dS A n₁⁆ = dS A n₁ :=
    (h₀ (n₁ + 1) (by omega)).symm.trans (h₀ n₁ (by omega))
  have hPN : dS A n₁ ≤ N := (antitone_derivedSeriesOf A (le_max_right n₀ m)).trans hm
  have key : ∀ i, dS A n₁ ≤ dS (A.map f) i := fun i => by
    induction i with
    | zero => exact hPN.trans hN
    | succ i ih =>
      rw [← hp]
      exact Subgroup.commutator_mono ih ih
  have e : dS A n₁ = dS (A.map f) n₁ := by
    refine Subgroup.eq_of_le_of_card_ge (key n₁) ?_
    rw [← derivedSeries_subgroup_map, Subgroup.card_map_of_injective hf]
  exact ⟨n₁, e ▸ hPN⟩
end gp
theorem ext_aut {F : Type} [Field F] [NumberField F] (α β : F →ₐ[ℚ] Qb) : ∃ s : G, ∀ x, s (α x) = β x := by
  let e : F ≃ₐ[ℚ] α.fieldRange := AlgEquiv.ofInjectiveField α
  obtain ⟨φ, hφ⟩ := IntermediateField.exists_algHom_of_splits (L := α.fieldRange) (K := Qb)
    (fun s => ⟨Algebra.IsIntegral.isIntegral s, Normal.splits inferInstance s⟩) (β.comp e.symm.toAlgHom)
  refine ⟨AlgEquiv.ofBijective φ (φ.normal_bijective ℚ Qb Qb), fun a => ?_⟩
  exact (DFunLike.congr_fun hφ (e a)).trans (congrArg β (e.symm_apply_apply a))
theorem lift_sol (a b l : Fld) (s : G) (hc : Gal b = (Gal a).map (MulAut.conj s).toMonoidHom) (hs : SolStep a l) (hbl : b ≤ l) :
    ∃ l' : Fld, SolStep b l' ∧ l ≤ l' := by
  obtain ⟨hal, fl, hn, hsol⟩ := hs
  obtain ⟨m, hm⟩ := exists_dS_le_of_isSolvable_quotient (Gal a) (Gal l) hsol
  let Lc : Fld := IntermediateField.normalClosure ℚ l Qb
  have fc : FiniteDimensional ℚ Lc := normalClosure.is_finiteDimensional ℚ l Qb
  have gc : IsGalois ℚ Lc := { to_isSeparable := Algebra.IsAlgebraic.isSeparable_of_perfectField, to_normal := normalClosure.normal ℚ l Qb }
  have nN : (Gal Lc).Normal := IsGalois.fixingSubgroup_normal_of_isGalois (E := Lc)
  have ho : IsOpen ((Gal Lc : Subgroup G) : Set G) := IntermediateField.fixingSubgroup_isOpen Lc
  have fq : Finite (G ⧸ Gal Lc) := Subgroup.quotient_finite_of_isOpen _ ho
  have hlc : l ≤ Lc := IntermediateField.le_normalClosure l
  let π : G →* G ⧸ Gal Lc := QuotientGroup.mk' (Gal Lc)
  have hbc : b ≤ Lc := hbl.trans hlc
  let c : (G ⧸ Gal Lc) →* (G ⧸ Gal Lc) := (MulAut.conj (π s)).toMonoidHom
  have hB : (Gal b).map π = ((Gal a).map π).map c := by
    rw [hc, Subgroup.map_map, Subgroup.map_map]
    congr 1
  have hm' : dS ((Gal a).map π) m ≤ (Gal l).map π := by
    rw [← derivedSeries_subgroup_map]
    exact Subgroup.map_mono hm
  have hN' : (Gal l).map π ≤ ((Gal a).map π).map c := by
    rw [← hB]
    exact Subgroup.map_mono (Gal_anti hbl)
  obtain ⟨n, hn'⟩ := gp _ _ c (MulAut.conj (π s)).injective m hm' hN'
  rw [← hB] at hn'
  have hD : ∀ {x : G}, x ∈ (dS ((Gal b).map π) n).comap π ↔ π x ∈ dS ((Gal b).map π) n := Iff.rfl
  have hN0 : Gal Lc ≤ (dS ((Gal b).map π) n).comap π := fun x hx => by
    show π x ∈ dS ((Gal b).map π) n
    have e : π x = 1 := (QuotientGroup.eq_one_iff x).2 hx
    rw [e]
    exact one_mem _
  have hkle : ∀ {E : Fld}, E ≤ Lc → π.ker ≤ Gal E := fun h x hx => Gal_anti h ((QuotientGroup.eq_one_iff x).1 hx)
  have hDo := Subgroup.isOpen_mono hN0 ho
  have hGl : Gal (IntermediateField.fixedField ((dS ((Gal b).map π) n).comap π)) = (dS ((Gal b).map π) n).comap π :=
    InfiniteGalois.fixingSubgroup_fixedField ⟨_, Subgroup.isClosed_of_isOpen _ hDo⟩
  have hDN : (dS ((Gal b).map π) n).comap π ≤ Gal l := by
    have := Subgroup.comap_mono (f := π) hn'
    rwa [Subgroup.comap_map_eq_self (hkle hlc)] at this
  have hDB : (dS ((Gal b).map π) n).comap π ≤ Gal b := by
    have := Subgroup.comap_mono (f := π) (antitone_derivedSeriesOf ((Gal b).map π) (Nat.zero_le n))
    rwa [show dS ((Gal b).map π) 0 = (Gal b).map π from rfl, Subgroup.comap_map_eq_self (hkle hbc)] at this
  have fix_le : ∀ {E : Fld}, (dS ((Gal b).map π) n).comap π ≤ Gal E → E ≤ IntermediateField.fixedField ((dS ((Gal b).map π) n).comap π) :=
    fun {E} h x hx => (IntermediateField.mem_fixedField_iff _ _).2 fun g hg => mem_Gal.1 (h hg) x hx
  have hle : IntermediateField.fixedField ((dS ((Gal b).map π) n).comap π) ≤ Lc := by
    intro x hx
    rw [← InfiniteGalois.fixedField_fixingSubgroup Lc]
    exact (IntermediateField.mem_fixedField_iff _ _).2 fun g hg => (IntermediateField.mem_fixedField_iff _ _).1 hx g (hN0 hg)
  refine ⟨IntermediateField.fixedField ((dS ((Gal b).map π) n).comap π), ⟨fix_le hDB,
    Module.Finite.of_injective (IntermediateField.inclusion hle).toLinearMap (IntermediateField.inclusion hle).injective, ?_⟩, fix_le hDN⟩
  let Y : Subgroup (G ⧸ Gal Lc) := (Gal b).map π
  have sol : Group.IsSolvable (Y ⧸ derivedSeries Y n) := (Group.isSolvable_def _).2 ⟨n, by
    rw [← map_derivedSeries_eq (QuotientGroup.mk'_surjective (derivedSeries Y n)) n, Subgroup.map_eq_bot_iff, QuotientGroup.ker_mk']⟩
  refine RamanujanSelberg.ClauseTransportFieldIso.sol_of sol ((QuotientGroup.mk' (derivedSeries Y n)).comp (π.subgroupMap (Gal b))) _ ?_
  ext x
  rw [Subgroup.mem_subgroupOf, hGl, hD, dS_eq_map_derivedSeries, MonoidHom.mem_ker, MonoidHom.comp_apply]
  change _ ↔ ((π.subgroupMap (Gal b) x : Y) : Y ⧸ derivedSeries Y n) = 1
  rw [QuotientGroup.eq_one_iff]
  constructor
  · rintro ⟨y, hy, e⟩
    have : π.subgroupMap (Gal b) x = y := Subtype.ext e.symm
    rwa [this]
  · intro h
    exact ⟨_, h, rfl⟩
theorem adm_of {K : Type} [Field K] [NumberField K] (g : K →ₐ[ℚ] Qb) (H : Admissible K) : Adm g.fieldRange := by
  obtain ⟨F, L, _, _, _, ht, hg, hs⟩ := H
  letI : Algebra K Qb := g.toRingHom.toAlgebra
  have : Algebra.IsAlgebraic K L := Algebra.IsAlgebraic.tower_top (K := ℚ) K
  let h' : L →ₐ[K] Qb := IsAlgClosed.lift
  let h : L →ₐ[ℚ] Qb := h'.restrictScalars ℚ
  have fF : Module.Finite ℚ F := Module.Finite.of_injective ((algebraMap F K).toRatAlgHom.toLinearMap) (algebraMap F K).injective
  have nF : NumberField F := ⟨⟩
  let α : F →ₐ[ℚ] Qb := h.comp (algebraMap F L).toRatAlgHom
  let β : F →ₐ[ℚ] Qb := g.comp (algebraMap F K).toRatAlgHom
  obtain ⟨s, hs'⟩ := ext_aut α β
  have hbk : β.fieldRange ≤ g.fieldRange := by
    rintro _ ⟨x, rfl⟩
    exact ⟨algebraMap F K x, rfl⟩
  have hkl : g.fieldRange ≤ h.fieldRange := by
    rintro _ ⟨x, rfl⟩
    exact ⟨algebraMap K L x, h'.commutes x⟩
  have hs2 : ∀ x, s⁻¹ (β x) = α x := fun x => by
    rw [← hs' x]
    exact s.symm_apply_apply _
  have hc : Gal β.fieldRange = (Gal α.fieldRange).map (MulAut.conj s).toMonoidHom := by
    ext x
    constructor
    · intro hx
      refine ⟨s⁻¹ * x * s, mem_Gal.2 ?_, by simp [MulAut.conj_apply, mul_assoc]⟩
      rintro _ ⟨y, rfl⟩
      show s⁻¹ (x (s (α y))) = α y
      have e1 : x (β y) = β y := mem_Gal.1 hx _ ⟨y, rfl⟩
      rw [hs' y, e1, hs2]
    · rintro ⟨y, hy, rfl⟩
      refine mem_Gal.2 ?_
      rintro _ ⟨z, rfl⟩
      show s (y (s⁻¹ (β z))) = β z
      have e1 : y (α z) = α z := mem_Gal.1 hy _ ⟨z, rfl⟩
      rw [hs2, e1, hs']
  obtain ⟨l', st', hl⟩ := lift_sol _ _ _ s hc (RamanujanSelberg.ClauseTransportFieldIso.solStep hs h) (hbk.trans hkl)
  let s' : F ≃+* β.fieldRange := (AlgEquiv.ofInjectiveField β).toRingEquiv
  exact ⟨β.fieldRange, l', NumberField.of_ringEquiv F _ s', .ofRingEquiv s', hbk, hkl.trans hl, st'⟩
end InductionAlongTowers
end SolubleTowers
end
end
section
open NumberField IntermediateField
open scoped Classical
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace SolubleTowers
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement AutomorphicTensorProduct BaseChangeAndInduction
namespace InductionAlongTowers
theorem cyc_of (F : TwF) {k k' : Fld} [NumberField k] [NumberField k'] (hs : SolStep k k') (hp : (k.relfinrank k').Prime) :
    ∃ t τ η, CycExt k k' (k.relfinrank k') t τ η := by
  have hne : k ≠ k' := by
    rintro rfl
    rw [IntermediateField.relfinrank_self] at hp
    exact Nat.not_prime_one hp
  obtain ⟨k₁, _, d, s, σ, η, hd, C, hs1, hlt⟩ := F.2.2.1 k k' hs hne
  have hle := hs1.1
  have e := IntermediateField.relfinrank_mul_relfinrank C.le hle
  rw [relfinrank_cyc C hd] at e
  have d1 : d = k.relfinrank k' := by
    rcases hp.eq_one_or_self_of_dvd d ⟨_, e.symm⟩ with h | h
    · exact absurd h hd.one_lt.ne'
    · exact h
  have m1 : k₁.relfinrank k' = 1 := by
    have := hd.pos
    rw [← d1] at e
    exact Nat.eq_of_mul_eq_mul_left this (by rw [e, mul_one])
  have : k₁ = k' := le_antisymm hle (IntermediateField.relfinrank_eq_one_iff.1 m1)
  subst this
  rw [← d1]
  exact ⟨s, σ, η, C⟩
theorem sol_prime {F L : Type} [Field F] [Field L] [Algebra F L] [FiniteDimensional F L] [IsGalois F L] (hp : (Module.finrank F L).Prime) :
    Group.IsSolvable (L ≃ₐ[F] L) := by
  have : Fact (Module.finrank F L).Prime := ⟨hp⟩
  have : IsCyclic (L ≃ₐ[F] L) := isCyclic_of_prime_card (IsGalois.card_aut_eq_finrank F L)
  let := IsCyclic.commGroup (α := L ≃ₐ[F] L)
  infer_instance
section
variable {K K' : Type} [Field K] [NumberField K] [Field K'] [NumberField K'] [Algebra K K']
def IntermediateFieldImage₂ (i : K' →ₐ[ℚ] Qb) (E : IntermediateField K K') : Fld := (i.comp ((E.val).restrictScalars ℚ)).fieldRange
theorem fin_range (i : K' →ₐ[ℚ] Qb) : FiniteDimensional ℚ i.fieldRange :=
  (AlgEquiv.ofInjectiveField i).toLinearEquiv.finiteDimensional
theorem image_intermediateField_le_fieldRange (i : K' →ₐ[ℚ] Qb) (E : IntermediateField K K') : IntermediateFieldImage₂ i E ≤ i.fieldRange := by
  rintro _ ⟨x, rfl⟩
  exact ⟨x, rfl⟩
theorem finiteDimensional_Ph (i : K' →ₐ[ℚ] Qb) (E : IntermediateField K K') : FiniteDimensional ℚ (IntermediateFieldImage₂ i E) :=
  have := fin_range i
  Module.Finite.of_injective (IntermediateField.inclusion (image_intermediateField_le_fieldRange i E)).toLinearMap (IntermediateField.inclusion (image_intermediateField_le_fieldRange i E)).injective
theorem step_of (i : K' →ₐ[ℚ] Qb) {E E' : IntermediateField K K'} (h : E ≤ E') (g : IsGalois E (extendScalars h))
    (p : (Module.finrank E (extendScalars h)).Prime) : SolStep (IntermediateFieldImage₂ i E) (IntermediateFieldImage₂ i E') := by
  have : Module.Finite K K' := Module.Finite.of_restrictScalars_finite ℚ K K'
  have : NumberField E := NumberField.of_module_finite K E
  have : NumberField (extendScalars h) := NumberField.of_module_finite E _
  let j : (extendScalars h) →ₐ[ℚ] Qb := i.comp (((extendScalars h).val).restrictScalars ℚ)
  have r := RamanujanSelberg.ClauseTransportFieldIso.solStep (sol_prime p) j
  have e1 : (j.comp (algebraMap E (extendScalars h)).toRatAlgHom).fieldRange = IntermediateFieldImage₂ i E := by
    ext x; constructor
    · rintro ⟨y, rfl⟩; exact ⟨y, rfl⟩
    · rintro ⟨y, rfl⟩; exact ⟨y, rfl⟩
  have e2 : j.fieldRange = IntermediateFieldImage₂ i E' := by
    ext x; constructor
    · rintro ⟨⟨y, hy⟩, rfl⟩; exact ⟨⟨y, hy⟩, rfl⟩
    · rintro ⟨⟨y, hy⟩, rfl⟩; exact ⟨⟨y, hy⟩, rfl⟩
  rwa [e1, e2] at r
theorem tower_of (F : TwF) (i : K' →ₐ[ℚ] Qb) (H : IsTower K K') : ∃ n, PrimeCyclicTowerLe n (IntermediateFieldImage₂ (K := K) i ⊥) (IntermediateFieldImage₂ (K := K) i ⊤) := by
  have key : ∀ E, Relation.ReflTransGen (fun E E' : IntermediateField K K' => ∃ h : E ≤ E',
      IsGalois E (extendScalars h) ∧ (Module.finrank E (extendScalars h)).Prime) ⊥ E → ∃ n, PrimeCyclicTowerLe n (IntermediateFieldImage₂ (K := K) i ⊥) (IntermediateFieldImage₂ i E) := fun E hE => by
    induction hE with
    | refl => exact ⟨0, .refl 0 _⟩
    | tail _ hs ih =>
      obtain ⟨n, t⟩ := ih
      obtain ⟨h, g, p⟩ := hs
      obtain ⟨m, t'⟩ := F.2.1 _ _ (finiteDimensional_Ph i _) (step_of i h g p)
      exact ⟨n + m, (F.1 n _ _ t).2.2.2.1 m _ t'⟩
  exact key _ H
end
end InductionAlongTowers
theorem InductionAlongTowers.modelsInAlgClosure_of_admissible (F : TwF) (AD : ∀ {K : Type} [Field K] [NumberField K] (g : K →ₐ[ℚ] Qb), Admissible K → Adm g.fieldRange) : ModelsInAlgClosure := by
  intro K K' _ _ _ _ _
  let i : K' →ₐ[ℚ] Qb := IsAlgClosed.lift
  let g : K →ₐ[ℚ] Qb := i.comp (algebraMap K K').toRatAlgHom
  have hle : g.fieldRange ≤ i.fieldRange := by
    rintro _ ⟨x, rfl⟩
    exact ⟨algebraMap K K' x, rfl⟩
  let s' : K ≃+* g.fieldRange := (AlgEquiv.ofInjectiveField g).toRingEquiv
  let σ' : K' ≃+* i.fieldRange := (AlgEquiv.ofInjectiveField i).toRingEquiv
  have n1 : NumberField g.fieldRange := NumberField.of_ringEquiv K _ s'
  have n2 : NumberField i.fieldRange := NumberField.of_ringEquiv K' _ σ'
  let alg : Algebra g.fieldRange i.fieldRange := (IntermediateField.inclusion hle).toRingHom.toAlgebra
  have comm : ∀ x, σ'.symm (algebraMap g.fieldRange i.fieldRange x) = algebraMap K K' (s'.symm x) := fun x => by
    obtain ⟨y, rfl⟩ := s'.surjective x
    rw [s'.symm_apply_apply]
    apply σ'.injective
    rw [σ'.apply_symm_apply]
    rfl
  have e1 : InductionAlongTowers.IntermediateFieldImage₂ (K := K) i ⊥ = g.fieldRange := by
    ext x; constructor
    · rintro ⟨⟨y, hy⟩, rfl⟩
      obtain ⟨z, rfl⟩ := IntermediateField.mem_bot.1 hy
      exact ⟨z, rfl⟩
    · rintro ⟨y, rfl⟩
      exact ⟨⟨algebraMap K K' y, IntermediateField.algebraMap_mem _ y⟩, rfl⟩
  have e2 : InductionAlongTowers.IntermediateFieldImage₂ (K := K) i ⊤ = i.fieldRange := by
    ext x; constructor
    · rintro ⟨⟨y, hy⟩, rfl⟩; exact ⟨y, rfl⟩
    · rintro ⟨y, rfl⟩; exact ⟨⟨y, trivial⟩, rfl⟩
  refine ⟨g.fieldRange, i.fieldRange, n1, n2, alg, s'.symm, σ'.symm, hle, fun x => rfl, comm, fun t => .ofRingEquiv s',
    AD g, fun H => ?_, fun G p => ?_⟩
  · have := InductionAlongTowers.tower_of (K := K) F i H
    rwa [e1, e2] at this
  · have ef : g.fieldRange.relfinrank i.fieldRange = Module.finrank K K' := by
      rw [IntermediateField.relfinrank_eq_finrank_of_le hle]
      exact (Algebra.finrank_eq_of_equiv_equiv s' σ' (RingHom.ext fun x => rfl)).symm
    have : Module.Finite K K' := Module.Finite.of_restrictScalars_finite ℚ K K'
    have := InductionAlongTowers.cyc_of F (RamanujanSelberg.ClauseTransportFieldIso.solStep (InductionAlongTowers.sol_prime p) i) (by rw [ef]; exact p)
    rwa [ef] at this
end SolubleTowers
end
end
section
open NumberField IsDedekindDomain Matrix Complex Filter
open scoped Classical
set_option linter.unusedVariables false
noncomputable section
namespace SolubleTowers.H
namespace SolubleStatementLemmas
theorem irr {F L : Type} [Field F] [Field L] [Algebra F L] (ρ : Gal(L/F) →* GL (Fin 2) ℂ)
    (h : ∀ W : Submodule ℂ (Fin 2 → ℂ), (∀ σ, ∀ y ∈ W, (ρ σ).val *ᵥ y ∈ W) → W = ⊥ ∨ W = ⊤) :
    (ArtinSatoTate.rep ρ).IsIrreducible := by
  refine { exists_pair_ne := ⟨⊥, ⊤, fun e => ?_⟩, eq_bot_or_eq_top := fun W => ?_ }
  · have e' : (⊥ : Submodule ℂ (Fin 2 → ℂ)) = ⊤ := congrArg Subrepresentation.toSubmodule e
    exact bot_ne_top e'
  · rcases h W.toSubmodule (fun σ y hy => W.apply_mem_toSubmodule σ hy) with e | e
    · exact Or.inl (Subrepresentation.toSubmodule_injective e)
    · exact Or.inr (Subrepresentation.toSubmodule_injective e)
theorem cont {F L : Type} [Field F] [Field L] [Algebra F L] (ρ : Gal(L/F) →* GL (Fin 2) ℂ)
    (hk : IsOpen (ρ.ker : Set Gal(L/F))) : Continuous ρ :=
  continuous_of_continuousAt_one ρ (by
    intro U hU
    rw [map_one] at hU
    refine Filter.mem_map.2 (Filter.mem_of_superset (hk.mem_nhds (one_mem _)) fun g hg => ?_)
    show ρ g ∈ U
    rw [MonoidHom.mem_ker.1 hg]
    exact mem_of_mem_nhds hU)
theorem root_pow {A : Matrix (Fin 2) (Fin 2) ℂ} {m : ℕ} (hA : A ^ m = 1) {z : ℂ} (hz : z ∈ A.charpoly.roots) : z ^ m = 1 := by
  have h1 : z ∈ spectrum ℂ A := Matrix.mem_spectrum_iff_isRoot_charpoly.2 (Polynomial.isRoot_of_mem_roots hz)
  have h2 := spectrum.pow_mem_pow A m h1
  rw [hA, spectrum.one_eq] at h2
  exact h2
theorem mem_of_dvd {F : Type} [Field F] [NumberField F] (v : RamanujanSelberg.Pl F) {p : ℕ} [Fact p.Prime]
    (hd : p ∣ Ideal.absNorm v.asIdeal) : (p : 𝓞 F) ∈ v.asIdeal := by
  by_contra hp
  let _ := Ideal.Quotient.field v.asIdeal
  have hd' : p ∣ Nat.card (𝓞 F ⧸ v.asIdeal) := by
    rwa [Ideal.absNorm_apply, Submodule.cardQuot_apply] at hd
  have fin : Finite (𝓞 F ⧸ v.asIdeal) := by
    refine Nat.finite_of_card_ne_zero fun h0 => ?_
    have := Ideal.absNorm_eq_zero_iff.1 (show Ideal.absNorm v.asIdeal = 0 by
      rwa [Ideal.absNorm_apply, Submodule.cardQuot_apply])
    exact v.ne_bot this
  obtain ⟨x, hx⟩ := exists_prime_addOrderOf_dvd_card' p hd'
  have hx0 : x ≠ 0 := fun e => by
    rw [e, addOrderOf_zero] at hx
    exact (Fact.out : p.Prime).one_lt.ne hx
  have h1 : (p : 𝓞 F ⧸ v.asIdeal) * x = 0 := by
    rw [← nsmul_eq_mul, ← hx, addOrderOf_nsmul_eq_zero]
  have h2 : (p : 𝓞 F ⧸ v.asIdeal) ≠ 0 := fun e => hp (by
    rw [← Ideal.Quotient.eq_zero_iff_mem, map_natCast]; exact e)
  exact (mul_ne_zero h2 hx0) h1
theorem eventually_not_dvd_absNorm (F : Type) [Field F] [NumberField F] (p : ℕ) [Fact p.Prime] :
    ∀ᶠ v : RamanujanSelberg.Pl F in cofinite, ¬ p ∣ Ideal.absNorm v.asIdeal := by
  have h0 : Ideal.span {(p : 𝓞 F)} ≠ ⊥ := by
    rw [Ne, Ideal.span_singleton_eq_bot]
    exact Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  filter_upwards [(Ideal.finite_factors h0).compl_mem_cofinite] with v hv hd
  exact hv (Ideal.dvd_iff_le.2 ((Ideal.span_singleton_le_iff_mem _).2 (mem_of_dvd v hd)))
theorem pow_one {k : Type} [Field k] {p : ℕ} [Fact p.Prime] [CharP k p] (N : ℕ) (h : ¬ p ∣ N) : (N : k) ^ (p - 1) = 1 := by
  have h1 := ZMod.pow_card_sub_one_eq_one (p := p) (a := (N : ZMod p)) (by rwa [Ne, ZMod.natCast_eq_zero_iff])
  have h2 := congrArg (ZMod.castHom (dvd_refl p) k) h1
  simpa using h2
theorem reduction_of_isIntegral₂ {k : Type} [Field k] (red : ComplexAlgebraicIntegers →+* k) {x : ℂ} (h : IsIntegral ℤ x) : rd red x = red ⟨x, h⟩ := dif_pos h
theorem tower (F : Type) [Field F] : SolubleTowers.IsTower F F := by
  have : (⊥ : IntermediateField F F) = ⊤ := by
    ext x
    simp only [IntermediateField.mem_top, iff_true]
    exact IntermediateField.mem_bot.2 ⟨x, rfl⟩
  unfold SolubleTowers.IsTower
  rw [this]
end SolubleStatementLemmas
open SolubleStatementLemmas in
theorem serre (T : SolubleTowers.AutomorphicTransferInputs) (h : SolubleTowers.Towers) (hL : LiftG) (hO : CentralCharacterAtRealPlaces) (hR : Raise) : SolubleTowers.SerreSoluble := by
  intro F _ _ _ p _ k _ _ _ red r hk hW hS hC
  have pp : p.Prime := Fact.out
  obtain ⟨ρ, hok, hsol, hirr, hodd, hlift⟩ := hL F p k red r pp hk hW hS hC
  have hc := cont ρ hok
  obtain ⟨⟨f, hfn, hfs, hfi⟩, -⟩ := (h F F (tower F)).2.2 2 ρ hc (irr ρ hirr) hsol
  obtain ⟨⟨⟨n, π⟩, pos, hU⟩, hn, hds, hdi, -, -⟩ := T.dn F f
  have n2 : n = 2 := hn.trans hfn
  subst n2
  have hfin : Finite ρ.range := by
    have : Finite (Gal(AlgebraicClosure F/F) ⧸ ρ.ker) := Subgroup.quotient_finite_of_isOpen _ hok
    exact Finite.of_equiv _ (QuotientGroup.quotientKerEquivRange ρ).toEquiv
  have hsat : ∀ᶠ v : RamanujanSelberg.Pl F in cofinite, ∀ (P : Ideal (𝓞 (AlgebraicClosure F))) (σ : Gal(AlgebraicClosure F/F)), P.IsPrime →
      P.under (𝓞 F) = v.asIdeal → (∀ x : 𝓞 (AlgebraicClosure F), σ • x - x ^ Ideal.absNorm v.asIdeal ∈ P) →
      RamanujanSelberg.satR π v = (ρ σ).val.charpoly.roots := by
    filter_upwards [RamanujanSelberg.CuspFormVectorClauses.unr_ae ρ hc] with v hv P σ hP hPv hF
    exact (hds v _ (hfs v P σ hP hPv (hv P hPv) hF)).2
  set m := Nat.card ρ.range with hm
  have mpos : 0 < m := Nat.card_pos
  have hpow : ∀ σ, (ρ σ).val ^ m = 1 := fun σ => by
    have h1 := pow_card_eq_one' (x := (⟨ρ σ, ⟨σ, rfl⟩⟩ : ρ.range))
    have h2 : ρ σ ^ m = 1 := congrArg Subtype.val h1
    rw [← Units.val_pow_eq_pow_val, h2, Units.val_one]
  let χ : Gal(AlgebraicClosure F/F) →* ℂˣ := GeneralLinearGroup.det.comp ρ
  have hχ : ∀ σ, (χ σ : ℂ) = (ρ σ).val.det := fun σ => rfl
  have hinf : ∀ τ, π.inf τ = {0, 0} := fun τ => hdi τ _ (hfi τ)
  have hoddπ := hO F π χ hU (Subgroup.isOpen_mono (fun g hg => by
      show χ g = 1
      simp [χ, MonoidHom.mem_ker.1 hg]) hok)
    (fun φ c hc' => Units.ext (by rw [hχ, hodd φ c hc']; simp)) (by
      filter_upwards [hsat] with v hv P σ hP hPv hF
      rw [hv P σ hP hPv hF, hχ, ← Matrix.det_eq_prod_roots_charpoly])
  have hroots : ∀ᶠ v in cofinite, ∀ z ∈ RamanujanSelberg.satR π v, z ^ m = 1 := by
    filter_upwards [hsat] with v hv z hz
    obtain ⟨Φ⟩ := ArtinSatoTate.sanFrob F (AlgebraicClosure F) v
    rw [hv Φ.P Φ.σ Φ.prime Φ.lies.over.symm Φ.frob] at hz
    exact root_pow (hpow _) hz
  obtain ⟨f', hn', hinf', hev⟩ := hR F π m p k red hU hinf hoddπ mpos hroots pp
  refine ⟨f', 1 + 4 * (p - 1), hn', ?_, hinf', ?_⟩
  · have := pp.two_le
    omega
  filter_upwards [hev, hsat, eventually_not_dvd_absNorm F p] with v ⟨α, β, l, hs, hab, hl, hred⟩ hv hnp
  obtain ⟨Φ⟩ := ArtinSatoTate.sanFrob F (AlgebraicClosure F) v
  have e0 := hv Φ.P Φ.σ Φ.prime Φ.lies.over.symm Φ.frob
  have hd : IsIntegral ℤ (RamanujanSelberg.satR π v).prod := by
    have h1 : (RamanujanSelberg.satR π v).prod = (ρ Φ.σ).val.det := by
      rw [e0, ← Matrix.det_eq_prod_roots_charpoly]
    refine IsIntegral.of_pow mpos ?_
    rw [h1, ← Matrix.det_pow, hpow, Matrix.det_one]
    exact isIntegral_one
  refine ⟨α, β, l, (Ideal.absNorm v.asIdeal : ComplexAlgebraicIntegers) ^ (4 * (p - 1)) * ⟨_, hd⟩, hs, ?_, ?_, ?_⟩
  · rw [Nat.add_sub_cancel_left]
    exact hl
  · rw [Nat.add_sub_cancel_left, hab]
    simp [RamanujanSelberg.q]
  intro P σ hP hPv hF
  have e := hv P σ hP hPv hF
  constructor
  · rw [hred, e, ← Matrix.trace_eq_sum_roots_charpoly]
    exact (hlift σ).1.symm
  · have hdet : (ρ σ).val.det = (RamanujanSelberg.satR π v).prod := by
      rw [e, ← Matrix.det_eq_prod_roots_charpoly]
    have h1 : ((Ideal.absNorm v.asIdeal : ℕ) : k) ^ (4 * (p - 1)) = 1 := by
      rw [mul_comm, pow_mul, pow_one (k := k) _ hnp, one_pow]
    rw [map_mul, map_pow, map_natCast, h1, one_mul, ← reduction_of_isIntegral₂ red hd, ← hdet]
    exact (hlift σ).2.symm
end SolubleTowers.H
end
end
