import Gln.Functoriality.SmallRank.Assembly.EndTheorems.Part03
import Gln.Functoriality.SmallRank.Assembly.ClosedImplications.Part23
import Gln.Functoriality.SmallRank.Assembly.ClosedImplications.Part36
set_option linter.unusedSectionVars false
section
variable (hGA1 : _root_.UnitarySimilitudeShimura.GaloisRepWeightZeroUnitary) (hCoh : _root_.UnitarySimilitudeShimura.HasCoh) (hSBg : _root_.HilbertGaloisRepresentation.A.GaloisRepSupercuspidalPlace ∧ _root_.HilbertGaloisRepresentation.A.GaloisRepSteinbergPlace) (hCRe : _root_.Crystallinity.GaloisRepAtSplitPlaces) (htwistedSpectral : _root_.TwistedTraceFormula.TwistedTraceIdentityCMField)
open scoped Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement NumberField Filter
open NonSolubleDescent AutomorphicTensorProduct
open AutomorphicRepresentationsGL (Cusp)
noncomputable section
namespace DworkFamily.X.QuadraticBaseChangeFibre
variable {n : ℕ} {F F' : Fld} [NumberField F] [NumberField F']
include hGA1 in
theorem _root_.FurtherClosedImplications.DworkFamilyAutomorphy.X.QuadraticBaseChangeFibre.fibre [IsCMField F'] (hn : 0 < n) (gal : GalOver F F') {c : G} (hc : c ∈ Gal F) (hcn : c ∉ Gal F')
    (hcc : c * c = 1) (hprod : ∀ g ∈ Gal F, ∀ h ∈ Gal F, g ∉ Gal F' → h ∉ Gal F' → g * h ∈ Gal F')
    (π' : Cusp F' (Fin n)) (u' : π'.Unitary) (χ : Gal F' →* ℂˣ) (π₀ : Cusp F (Fin n)) (fl : SolubleTowers.HasFiniteLevel₅ χ) (iv : IsConjInvariantGaloisChar F χ)
    (u0 : π₀.Unitary) (ae0 : AgreeAtAlmostAllPrimes F (inF F' * tf F {cf π₀ hn}) (exF (fun g => (χ g : ℂ)) * tf F' {cf π' hn}))
    (σ : CF F) (uσ : σ.f.Unitary) (aeσ : AgreeAtAlmostAllPrimes F (inF F' * tf F {σ}) (tf F' {cf π' hn})) :
    ∃ θ : Gal F →* ℂˣ, SolubleTowers.HasFiniteLevel₅ θ ∧ (∀ (x : Gal F') (y : Gal F), (y : G) = x → θ y = (χ x)⁻¹) ∧
      AgreeAtAlmostAllPrimes F (tf F {σ}) (exF (fun g => (θ g : ℂ)) * tf F {cf π₀ hn}) := by
  have fb := ((ClosedImplications.AuxiliaryAutomorphy.B.fib hGA1) F F F' (cf π' hn) (cf π₀ hn) χ le_rfl gal.1 gal (Or.inr inferInstance) u' u0
    (fun s hs _ => hs) fl iv ae0).2 σ 0 uσ (fun _ h => absurd h (Multiset.notMem_zero _)) (by simpa using aeσ)
  obtain ⟨m, θm, flm, irr, sc, aeL⟩ := fb
  obtain rfl : m = 1 := dim_one θm irr χ sc hc hcn hprod hcc
  let θ : Gal F →* ℂˣ := (Matrix.detMonoidHom.comp θm).toHomUnits
  have tr : ∀ g, (θm g).trace = (θ g : ℂ) := fun g => by
    simp [θ, Matrix.trace_fin_one, Matrix.det_fin_one]
  refine ⟨θ, ?_, fun x y e => ?_, ?_⟩
  · obtain ⟨N, fdN, hN⟩ := flm
    exact ⟨N, fdN, fun g hg => Units.ext (by simp [θ, hN g hg])⟩
  · apply Units.ext
    rw [← tr, sc x y e]
    simp [Matrix.trace_fin_one]
  · have e1 : lift F (cf π₀ hn) θm = exF (fun g => (θm g).trace) * tf F {cf π₀ hn} := by
      unfold lift
      refine ind_self _ fun s hs => ?_
      rw [GaloisInvariantCharacters.conjFn_mul_distrib, trace_function_conj_invariant θm s hs]
      exact congrArg _ (TraceFunctionAlmostEqual.conjFn_multisetTrace fsA le_rfl (satI {cf π₀ hn}) s hs)
    rw [e1] at aeL
    convert aeL using 3
    funext g
    exact (tr g).symm
end DworkFamily.X.QuadraticBaseChangeFibre
end
end
section
variable (hGA1 : _root_.UnitarySimilitudeShimura.GaloisRepWeightZeroUnitary) (hCoh : _root_.UnitarySimilitudeShimura.HasCoh) (hSBg : _root_.HilbertGaloisRepresentation.A.GaloisRepSupercuspidalPlace ∧ _root_.HilbertGaloisRepresentation.A.GaloisRepSteinbergPlace) (hCRe : _root_.Crystallinity.GaloisRepAtSplitPlaces) (htwistedSpectral : _root_.TwistedTraceFormula.TwistedTraceIdentityCMField)
open scoped Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement NumberField Filter
open NonSolubleDescent AutomorphicTensorProduct
open AutomorphicRepresentationsGL (Cusp)
noncomputable section
namespace DworkFamily.X.QuadraticBaseChangeDual
variable {n : ℕ} {F F' : Fld} [NumberField F] [NumberField F']
include hGA1 in
theorem _root_.FurtherClosedImplications.DworkFamilyAutomorphy.X.QuadraticBaseChangeDual.dual_st (hn : 0 < n) (π : Cusp F (Fin n)) : AgreeAtAlmostAllPrimes F (tf F {cf π.dual hn}) (stF (tf F {cf π hn})) := by
  refine TraceFunctionModel.ae_trans (TraceFunctionAlmostEqual.traceFunction_ae_eq_of_eventually_eq fsA le_rfl _ (fun v => (satI {cf π hn} v).map (·⁻¹)) ?_)
    ((fsA F F le_rfl).2.2.2.2.2 _ 0).2.2.1
  have := (((ClosedImplications.AuxiliaryAutomorphy.B.au hGA1) F).1 {cf π hn}).2.2.1
  filter_upwards [this] with v hv
  rw [← hv]
  simp [AutomorphicTensorProduct.dualI]
include hGA1 in
theorem _root_.FurtherClosedImplications.DworkFamilyAutomorphy.X.QuadraticBaseChangeDual.dual_baseChange_ae_eq (hn : 0 < n) (π : Cusp F (Fin n)) (π' : Cusp F' (Fin n))
    (ae : AgreeAtAlmostAllPrimes F (inF F' * tf F {cf π hn}) (tf F' {cf π' hn}))
    (st : AgreeAtAlmostAllPrimes F (stF (tf F' {cf π' hn})) (tf F' {cf π' hn})) :
    AgreeAtAlmostAllPrimes F (inF F' * tf F {cf π.dual hn}) (tf F' {cf π' hn}) := by
  have e1 := TraceFunctionModel.ae_mul (TraceFunctionModel.ae_refl (inF F')) ((FurtherClosedImplications.DworkFamilyAutomorphy.X.QuadraticBaseChangeDual.dual_st hGA1) hn π)
  rw [in_st] at e1
  exact TraceFunctionModel.ae_trans e1 (TraceFunctionModel.ae_trans ((fsA F F le_rfl).2.2.2.1 _ _ ae) st)
end DworkFamily.X.QuadraticBaseChangeDual
end
end
section
variable (hGA1 : _root_.UnitarySimilitudeShimura.GaloisRepWeightZeroUnitary) (hCoh : _root_.UnitarySimilitudeShimura.HasCoh) (hSBg : _root_.HilbertGaloisRepresentation.A.GaloisRepSupercuspidalPlace ∧ _root_.HilbertGaloisRepresentation.A.GaloisRepSteinbergPlace) (hCRe : _root_.Crystallinity.GaloisRepAtSplitPlaces) (htwistedSpectral : _root_.TwistedTraceFormula.TwistedTraceIdentityCMField)
open scoped Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement NumberField Filter
open NonSolubleDescent AutomorphicTensorProduct
open AutomorphicRepresentationsGL (Cusp)
noncomputable section
namespace DworkFamily.X.QuadraticDescentSelfDual
variable {n : ℕ} {F : Fld} [NumberField F]
include hGA1 in
theorem _root_.FurtherClosedImplications.DworkFamilyAutomorphy.X.QuadraticDescentSelfDual.self_dual (hn : 0 < n) (od : Odd n) {c : G} (hc : c ∈ Gal F) (hcc : c * c = 1) {F' : Fld}
    (hcn : c ∉ Gal F') (hprod : ∀ g ∈ Gal F, ∀ h ∈ Gal F, g ∉ Gal F' → h ∉ Gal F' → g * h ∈ Gal F')
    (π : Cusp F (Fin n)) (u : π.Unitary) (ε : Gal F →* ℂˣ) (flε : SolubleTowers.HasFiniteLevel₅ ε)
    (triv : ∀ y : Gal F, (y : G) ∈ Gal F' → ε y = 1)
    (ae : AgreeAtAlmostAllPrimes F (tf F {cf π.dual hn}) (exF (fun g => (ε g : ℂ)) * tf F {cf π hn})) : π.dual = π := by
  let c' : Gal F := ⟨c, hc⟩
  have cc : c' * c' = 1 := Subtype.ext hcc
  have esq : ∀ g : Gal F, ε g * ε g = 1 := fun g => by
    rw [← map_mul]
    by_cases h : (g : G) ∈ Gal F'
    · exact triv _ (mul_mem h h)
    · exact triv _ (hprod g g.2 g g.2 h h)
  obtain ⟨k, hk⟩ := od
  obtain ⟨z, hz, -⟩ := (NonSolubleDescent.fsC NonSolubleDescent.fl) F F le_rfl ε flε
  have z2 : ∀ᶠ v in cofinite, (z v : ℂ) * z v = 1 := by
    refine single_ae _ (fun _ => 1) (fun v => by simp) (fun _ => one_ne_zero) ?_
    rw [← multisetTrace_singleton_mul]
    refine TraceFunctionModel.ae_trans (TraceFunctionModel.ae_mul hz hz) ?_
    rw [ex_mul]
    refine TraceFunctionModel.ae_trans ?_ (TraceFunctionModel.ae_symm (TraceFunctionAlmostEqual.t_one fsA le_rfl))
    rw [← ex_one]
    simp only [← Units.val_mul, esq, Units.val_one]
    exact TraceFunctionModel.ae_refl _
  have s1 : ∀ᶠ v in cofinite, satI {cf π.dual hn} v = (satI {cf π hn} v).map ((z v : ℂ) * ·) := by
    have e : AgreeAtAlmostAllPrimes F (tf F {cf π.dual hn}) (multisetTrace F fun v => (satI {cf π hn} v).map ((z v : ℂ) * ·)) := by
      refine TraceFunctionModel.ae_trans ae ?_
      have := TraceFunctionModel.ae_mul (TraceFunctionModel.ae_symm hz) (TraceFunctionModel.ae_refl (multisetTrace F (satI {cf π hn})))
      rw [← TraceFunctionAlmostEqual.multisetTrace_tens fsA le_rfl] at this
      simp only [TraceFunctionAlmostEqual.tens_s] at this
      exact this
    refine TraceFunctionAlmostEqual.t_inj fsA le_rfl _ _ (TraceFunctionAlmostEqual.nz (ClosedImplications.AuxiliaryAutomorphy.B.au hGA1) _) ?_ e
    filter_upwards [TraceFunctionAlmostEqual.nz (ClosedImplications.AuxiliaryAutomorphy.B.au hGA1) ({cf π hn} : Isob F)] with v hv m
    obtain ⟨a, ha, h0⟩ := Multiset.mem_map.1 m
    exact hv ((mul_eq_zero.1 h0).resolve_left (Units.ne_zero _) ▸ ha)
  have s2 := (((ClosedImplications.AuxiliaryAutomorphy.B.au hGA1) F).1 {cf π hn}).2.2.1
  have s3 := (((ClosedImplications.AuxiliaryAutomorphy.B.au hGA1) F).1 {cf π hn}).2.1
  obtain ⟨ω, -, hω⟩ := (((ClosedImplications.AuxiliaryAutomorphy.B.au hGA1) F).2.2.2.1 (cf π hn) u).2.2.2
  have w2 : ∀ᶠ v in cofinite, NonSolubleDescent.val ω v ^ 2 * z v = 1 := by
    filter_upwards [s1, s2, s3, hω, z2] with v h1 h2 h3 h4 h5
    have hd : dualI ({cf π hn} : Isob F) = {cf π.dual hn} := by simp [AutomorphicTensorProduct.dualI]
    rw [hd, h1] at h2
    have e := congrArg Multiset.prod h2
    rw [prod_inv, prod_smul, h3, ← h4] at e
    have r : (AutomorphicTensorProduct.rank ({cf π hn} : Isob F)) = n := by simp [AutomorphicTensorProduct.rank]
    rw [r, hk, pow_succ, pow_mul, pow_two, h5, one_pow, one_mul] at e
    calc NonSolubleDescent.val ω v ^ 2 * z v = NonSolubleDescent.val ω v * (z v * NonSolubleDescent.val ω v) := by ring
      _ = NonSolubleDescent.val ω v * (NonSolubleDescent.val ω v)⁻¹ := by rw [← e]
      _ = 1 := mul_inv_cancel₀ (TraceFunctionAlmostEqual.val_ne ω v)
  have w4 : ∀ᶠ v in cofinite, NonSolubleDescent.val (ω.pow 4) v = NonSolubleDescent.val (AutomorphicRepresentationsGL.Hecke.one F) v := by
    filter_upwards [w2, z2] with v h1 h2
    have : NonSolubleDescent.val ω v ^ 4 = 1 := by
      calc NonSolubleDescent.val ω v ^ 4 = (NonSolubleDescent.val ω v ^ 2 * z v) ^ 2 * ((z v : ℂ) * z v)⁻¹ := by
            rw [h2, inv_one, mul_one]; ring_nf; rw [show (z v : ℂ) ^ 2 = z v * z v by ring, h2, mul_one]
        _ = 1 := by rw [h1, h2]; simp
    simpa [NonSolubleDescent.val, AutomorphicRepresentationsGL.Hecke.pow, AutomorphicRepresentationsGL.Hecke.one] using this
  have heq := (((ClosedImplications.AuxiliaryAutomorphy.B.au hGA1) F).2.1 (ω.pow 4)).2.2 (AutomorphicRepresentationsGL.Hecke.one F) w4
  have fin : IsOfFinOrder ω.χ := isOfFinOrder_iff_pow_eq_one.2 ⟨4, by norm_num, by
    have h4 : ω.χ ^ (4 : ℤ) = 1 := by simpa [AutomorphicRepresentationsGL.Hecke.pow, AutomorphicRepresentationsGL.Hecke.one] using congrArg AutomorphicRepresentationsGL.Hecke.χ heq
    rw [← zpow_natCast]
    exact h4⟩
  obtain ⟨ψ, flψ, aψ⟩ := (NonSolubleDescent.B.ag F F le_rfl).2.1 ω fin
  obtain ⟨z', hz', -⟩ := (NonSolubleDescent.fsC NonSolubleDescent.fl) F F le_rfl ψ flψ
  have wz : ∀ᶠ v in cofinite, NonSolubleDescent.val ω v = z' v :=
    single_ae _ _ (TraceFunctionAlmostEqual.val_ne ω) (fun v => Units.ne_zero _) (TraceFunctionModel.ae_trans
      (TraceFunctionModel.ae_symm (TraceFunctionAlmostEqual.sing fsA (ClosedImplications.AuxiliaryAutomorphy.B.au hGA1) le_rfl ω)) (TraceFunctionModel.ae_trans aψ (TraceFunctionModel.ae_symm hz')))
  have eA : AgreeAtAlmostAllPrimes F (exF fun g => (ψ g : ℂ) * ψ g * ε g) (inF F) := by
    rw [← ex_mul, ← ex_mul]
    refine TraceFunctionModel.ae_trans (TraceFunctionModel.ae_mul (TraceFunctionModel.ae_mul (TraceFunctionModel.ae_symm hz') (TraceFunctionModel.ae_symm hz')) (TraceFunctionModel.ae_symm hz)) ?_
    rw [multisetTrace_singleton_mul, multisetTrace_singleton_mul]
    refine TraceFunctionModel.ae_trans (TraceFunctionAlmostEqual.traceFunction_ae_eq_of_eventually_eq fsA le_rfl _ (fun _ => {1}) ?_) (TraceFunctionAlmostEqual.t_one fsA le_rfl)
    filter_upwards [w2, wz] with v h1 h2
    rw [← h2, ← h1]; ring_nf
  let f : Gal F → ℂ := fun g => (ψ g : ℂ) * ψ g * ε g - 1
  have hf : exF f = (exF fun g => (ψ g : ℂ) * ψ g * ε g) - inF F := by
    funext P x
    simp only [Pi.sub_apply, NonSolubleDescent.exF, WeilDeligneTheory.subgroupExtendByZero₃, NonSolubleDescent.inF, f]
    split_ifs <;> simp
  have ae0 : AgreeAtAlmostAllPrimes F (exF f) 0 := by
    obtain ⟨B, h⟩ := eA
    exact ⟨B, fun P hP hO g hg => by rw [hf]; simp [h P hP hO g hg]⟩
  obtain ⟨Nψ, fψ, kψ⟩ := flψ
  obtain ⟨Nε, fε, kε⟩ := flε
  have := fψ
  have := fε
  obtain ⟨M, _, galM, hXM⟩ := NonSolubleDescent.fl.2.2.2.1 F (Nψ ⊔ Nε) inferInstance
  have f0 := (NonSolubleDescent.B.ag F F le_rfl).2.2 M f inferInstance galM (fun g h hh => by
    have h1 := QuadraticConjugationData.gal_le hXM hh
    simp only [f, map_mul, kψ h (QuadraticConjugationData.gal_le le_sup_left h1), kε h (QuadraticConjugationData.gal_le le_sup_right h1), mul_one]) ae0
  have fc := congrFun f0 c'
  have ψc : (ψ c' : ℂ) * ψ c' = 1 := by rw [← Units.val_mul, ← map_mul, cc, map_one, Units.val_one]
  simp only [f, ψc, one_mul, Pi.zero_apply, sub_eq_zero] at fc
  have εc : ε c' = 1 := Units.ext fc
  have ε1 : ∀ g : Gal F, ε g = 1 := fun g => by
    by_cases h : (g : G) ∈ Gal F'
    · exact triv g h
    · have := triv (c' * g) (hprod c hc g g.2 hcn h)
      rwa [map_mul, εc, one_mul] at this
  have exε : exF (fun g => (ε g : ℂ)) = inF F := by
    rw [← ex_one]; congr 1; funext g; rw [ε1]; rfl
  have inv : inF F * tf F {cf π hn} = tf F {cf π hn} := ((fsA F F le_rfl).2.2.2.2.2 (satI {cf π hn}) 0).2.2.2.1
  rw [exε, inv] at ae
  have ud : π.dual.Unitary := (((ClosedImplications.AuxiliaryAutomorphy.B.au hGA1) F).2.2.2.1 (cf π hn) u).1
  have sm := (ClosedImplications.AuxiliaryAutomorphy.B.I hGA1).smo F {cf π.dual hn} {cf π hn} (TraceFunctionAlmostEqual.unit_s ud) (TraceFunctionAlmostEqual.unit_s u)
    (TraceFunctionAlmostEqual.t_inj fsA le_rfl _ _ (TraceFunctionAlmostEqual.nz (ClosedImplications.AuxiliaryAutomorphy.B.au hGA1) _) (TraceFunctionAlmostEqual.nz (ClosedImplications.AuxiliaryAutomorphy.B.au hGA1) _) ae)
  have e1 := congrArg (fun x : CF F => x.1) (Multiset.singleton_inj.1 sm)
  exact eq_of_heq (Sigma.mk.inj_iff.1 e1).2
end DworkFamily.X.QuadraticDescentSelfDual
end
end
section
variable (hGA1 : _root_.UnitarySimilitudeShimura.GaloisRepWeightZeroUnitary) (hCoh : _root_.UnitarySimilitudeShimura.HasCoh) (hSBg : _root_.HilbertGaloisRepresentation.A.GaloisRepSupercuspidalPlace ∧ _root_.HilbertGaloisRepresentation.A.GaloisRepSteinbergPlace) (hCRe : _root_.Crystallinity.GaloisRepAtSplitPlaces) (htwistedSpectral : _root_.TwistedTraceFormula.TwistedTraceIdentityCMField)
open scoped Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement NumberField Filter
open NonSolubleDescent AutomorphicTensorProduct
open AutomorphicRepresentationsGL (Cusp)
noncomputable section
namespace DworkFamily.X.RegularAlgebraicDescent
variable {n : ℕ} {F F' : Fld} [NumberField F] [NumberField F']
include hGA1 in
theorem _root_.FurtherClosedImplications.DworkFamilyAutomorphy.X.RegularAlgebraicDescent.regularAlgebraic_of_baseChange₄ [IsTotallyReal F] (tK : TotallyRealFunctoriality.IsTotallyRealOrCM₂ F') (π : Cusp F (Fin n)) (π' : Cusp F' (Fin n)) (u : π.Unitary)
    (u' : π'.Unitary) (bc : PolarisedDeformation.IsWeakBaseChangeOf π π') (ra : π'.IsRegularAlgebraic) : π.IsRegularAlgebraic := by
  obtain ⟨h, hn, w⟩ := bc
  have inf : ∀ φ : F' →+* ℂ, π'.inf φ = π.inf (φ.comp (AutomorphicRepresentationsGL.incl h)) := fun φ => by
    have := TotallyRealModularity.BaseChangeInfinitesimalCharacter.inf_tr (ClosedImplications.AutomorphicImplications.T.reRes hGA1) h tK (TraceFunctionAlmostEqual.unit_s (π := cf π hn) u) (TraceFunctionAlmostEqual.unit_s (π := cf π' hn) u') w φ
    simpa [BaseChangeAndInduction.isobaricInfinitesimalCharacter] using this
  obtain ⟨a', ha'⟩ := ra
  choose e he using ext_emb h
  refine ⟨fun τ => a' (e τ), fun τ => ⟨(ha' (e τ)).1, ?_⟩⟩
  rw [← (ha' (e τ)).2, inf, he]
end DworkFamily.X.RegularAlgebraicDescent
end
end
section
variable (hGA1 : _root_.UnitarySimilitudeShimura.GaloisRepWeightZeroUnitary) (hCoh : _root_.UnitarySimilitudeShimura.HasCoh) (hSBg : _root_.HilbertGaloisRepresentation.A.GaloisRepSupercuspidalPlace ∧ _root_.HilbertGaloisRepresentation.A.GaloisRepSteinbergPlace) (hCRe : _root_.Crystallinity.GaloisRepAtSplitPlaces) (htwistedSpectral : _root_.TwistedTraceFormula.TwistedTraceIdentityCMField)
namespace DworkFamily.X.T
open CharactersWithLocalConditions AutomorphyLiftingStatement NumberField
include hGA1 in
theorem _root_.FurtherClosedImplications.DworkFamilyAutomorphy.X.T.quadDescent : QuadDescent := by
  intro n hn hn2 p _ F F' _ _ _ ι r π' hTR hle hkp hr conjSelfDual₂ hra hatt
  have : IsTotallyReal F := hTR.2
  have hn0 : 0 < n := hn.pos
  have od : Odd n := hn.odd_of_ne_two hn2
  obtain ⟨c, hc, hcn, hcc, hca⟩ := DworkFamily.X.QuadraticConjugationData.conj_data hTR hkp
  obtain ⟨hprod, -⟩ := DworkFamily.X.T.RegularAlgebraicTwist₂.idx_two hkp
  have gal := DworkFamily.X.QuadraticConjugationData.gal_over hle hkp
  have u' : π'.Unitary := conjSelfDual₂.1
  have hI := DworkFamily.X.QuadraticBaseChangeTrace.inv_ae hn0 od gal hr hatt
  have st := (FurtherClosedImplications.DworkFamilyAutomorphy.X.QuadraticBaseChangeTrace.st_ae hGA1) hn0 od gal hr hatt conjSelfDual₂ hc hcc hca
  have cop : n.Coprime (F.relfinrank F') := by
    rw [DworkFamily.X.QuadraticConjugationData.rank_two hle hkp]
    exact (Nat.coprime_primes hn Nat.prime_two).2 hn2
  obtain ⟨χ, π₀, fl, iv, u0, ae0⟩ := (FurtherClosedImplications.DworkFamilyAutomorphy.X.QuadraticDescentTwist.descent hGA1) hn0 gal cop π' u' hI
  obtain ⟨π, u, ae⟩ := (FurtherClosedImplications.DworkFamilyAutomorphy.X.QuadraticDescentTwist.twist hGA1) hn0 gal hc hcn hcc hprod π' χ π₀ fl iv u0 ae0
  have aeD := (FurtherClosedImplications.DworkFamilyAutomorphy.X.QuadraticBaseChangeDual.dual_baseChange_ae_eq hGA1) hn0 π π' ae st
  have ud : π.dual.Unitary := (((ClosedImplications.AuxiliaryAutomorphy.B.au hGA1) F).2.2.2.1 (AutomorphicTensorProduct.cf π hn0) u).1
  obtain ⟨θ₁, f₁, h₁, a₁⟩ :=
    (FurtherClosedImplications.DworkFamilyAutomorphy.X.QuadraticBaseChangeFibre.fibre hGA1) hn0 gal hc hcn hcc hprod π' u' χ π₀ fl iv u0 ae0 (AutomorphicTensorProduct.cf π hn0) u ae
  obtain ⟨θ₂, f₂, h₂, a₂⟩ :=
    (FurtherClosedImplications.DworkFamilyAutomorphy.X.QuadraticBaseChangeFibre.fibre hGA1) hn0 gal hc hcn hcc hprod π' u' χ π₀ fl iv u0 ae0 (AutomorphicTensorProduct.cf π.dual hn0) ud aeD
  obtain ⟨ε, fε, tε, aε⟩ := DworkFamily.X.QuadraticBaseChangeDual.eps_ex χ _ _ _ θ₁ θ₂ f₁ f₂ h₁ h₂ a₁ a₂
  have sd := (FurtherClosedImplications.DworkFamilyAutomorphy.X.QuadraticDescentSelfDual.self_dual hGA1) hn0 od hc hcc hcn hprod π u ε fε tε aε
  have bc := (FurtherClosedImplications.DworkFamilyAutomorphy.X.QuadraticDescentTwist.baseChange_of_ae_eq hGA1) hn0 hle π π' ae
  exact ⟨π, u, (FurtherClosedImplications.DworkFamilyAutomorphy.X.RegularAlgebraicDescent.regularAlgebraic_of_baseChange₄ hGA1) (Or.inr inferInstance) π π' u u' bc hra, sd, bc⟩
end DworkFamily.X.T
end
section
variable (hGA1 : _root_.UnitarySimilitudeShimura.GaloisRepWeightZeroUnitary) (hCoh : _root_.UnitarySimilitudeShimura.HasCoh) (hSBg : _root_.HilbertGaloisRepresentation.A.GaloisRepSupercuspidalPlace ∧ _root_.HilbertGaloisRepresentation.A.GaloisRepSteinbergPlace) (hCRe : _root_.Crystallinity.GaloisRepAtSplitPlaces) (htwistedSpectral : _root_.TwistedTraceFormula.TwistedTraceIdentityCMField)
namespace DworkFamily.X.T
include hGA1 hCoh hCRe htwistedSpectral in
theorem _root_.FurtherClosedImplications.DworkFamilyAutomorphy.X.T.fontaineMazurTotallyRealCyclotomic_holds : DworkFamily.FontaineMazurTotallyRealCyclotomic :=
  DworkFamily.fontaineMazurTotallyRealCyclotomic_of_cm (FurtherClosedImplications.DworkFamilyAutomorphy.fontaineMazurRegular_holds hGA1 hCoh hCRe htwistedSpectral) cmQuad ((FurtherClosedImplications.DworkFamilyAutomorphy.X.T.quadDesc hGA1 htwistedSpectral) (FurtherClosedImplications.DworkFamilyAutomorphy.X.T.quadDescent hGA1) quadSign)
end DworkFamily.X.T
end
