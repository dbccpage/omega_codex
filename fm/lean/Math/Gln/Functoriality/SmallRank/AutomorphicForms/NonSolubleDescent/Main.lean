import Gln.Functoriality.SmallRank.AutomorphicForms.NonSolubleDescent.LocalDivisionAlgebra
import Gln.Functoriality.SmallRank.AutomorphicForms.NonSolubleDescent.SupercuspidalComponents
import Gln.Functoriality.SmallRank.AutomorphicForms.NonSolubleDescent.CentraliserElement
import Gln.Functoriality.SmallRank.AutomorphicForms.QuadraticInduction.Quartering
import Gln.Functoriality.SmallRank.AutomorphicForms.WeakLifts.SatakeParameters
import Gln.Functoriality.SmallRank.AutomorphicForms.TowerBaseChange.Composition
import Gln.Functoriality.SmallRank.AutomorphicForms.NonSolubleDescent.ProductFunctionOperator
import Gln.Functoriality.SmallRank.LFunctions.EpsilonFactors.MackeyDecomposition
import Gln.Functoriality.SmallRank.ClassFieldTheory.ArtinMap.ReciprocityStatements
import Gln.Functoriality.SmallRank.GaloisRepresentations.Automorphy.SolubleDescent
import Gln.Functoriality.SmallRank.PadicGroups.LocalLanglands.SatakeFrobeniusTraces
import Gln.Functoriality.SmallRank.AutomorphicForms.NonSolubleDescent.GeometricSideVanishing
import Gln.Functoriality.SmallRank.Assembly.SimpleTraceFormula.BaseChangeIdentity
import Gln.Functoriality.SmallRank.AutomorphicForms.NonSolubleDescent.TraceFunctionsOnWeilElements
import Gln.Functoriality.SmallRank.TraceFormula.SpectralSeparation.LocalComponents
import Gln.Functoriality.SmallRank.TraceFormula.JacquetLanglands.NormCharacters
import Gln.Functoriality.SmallRank.AutomorphicForms.NonSolubleDescent.NonvanishingTestFunction
import Gln.Functoriality.SmallRank.TraceFormula.SpectralComparison.TraceOnCuspForm
import Gln.Functoriality.SmallRank.TraceFormula.SpectralComparison.ProductTestFunctions
import Gln.Functoriality.SmallRank.TraceFormula.SpectralComparison.LocalLemmas
import Gln.Functoriality.SmallRank.AutomorphicForms.NonSolubleDescent.AbstractDescent
import Gln.Functoriality.SmallRank.AutomorphicForms.NonSolubleDescent.FiniteFieldGeneratorConjugates
section
open NumberField Filter
open scoped Classical Pointwise
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace NonSolubleDescent
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory hiding Mat
open CharactersWithLocalConditions AutomorphyLiftingStatement AutomorphicTensorProduct BaseChangeAndInduction
namespace BaseChangeTraceArithmetic
variable {F k k' : Fld} [NumberField F] [NumberField k] [NumberField k']

theorem ae_mul (c : Fn) {a b : Fn} (h : AgreeAtAlmostAllPrimes F a b) : AgreeAtAlmostAllPrimes F (c * a) (c * b) := by
  obtain ⟨B, hB⟩ := h
  exact ⟨B, fun P hP o g hg => by simp only [Pi.mul_apply, hB P hP o g hg]⟩
theorem ae_smul (c : ℂ) {a b : Fn} (h : AgreeAtAlmostAllPrimes F a b) : AgreeAtAlmostAllPrimes F (c • a) (c • b) := by
  obtain ⟨B, hB⟩ := h
  exact ⟨B, fun P hP o g hg => by simp only [Pi.smul_apply, hB P hP o g hg]⟩
theorem ae_sum {ι : Type} [Fintype ι] (a b : ι → Fn) (h : ∀ i, AgreeAtAlmostAllPrimes F (a i) (b i)) : AgreeAtAlmostAllPrimes F (∑ i, a i) (∑ i, b i) := by
  choose B hB using h
  refine ⟨Finset.univ.biUnion B, fun P hP o g hg => ?_⟩
  simp only [Finset.sum_apply]
  exact Finset.sum_congr rfl fun i _ => hB i P hP (fun p m => o p (Finset.mem_biUnion.2 ⟨i, Finset.mem_univ _, m⟩)) g hg
theorem multisetTrace_nsmul (m : ℕ) (a : AutomorphicTensorProduct.Pl k → Multiset ℂ) : multisetTrace k (fun v => m • a v) = (m : ℂ) • multisetTrace k a := by
  funext P g
  simp only [multisetTrace, Pi.smul_apply]
  split_ifs
  · simp [Multiset.map_nsmul, Multiset.sum_nsmul]
  · simp
theorem indicator_mul_conjFn {s : G} (gal : GalOver F k) (hs : s ∈ Gal F) (X : Fn) : inF k * cjF s X = cjF s (inF k * X) := by
  funext P g
  have e : g ∈ Gal k ↔ s⁻¹ * g * s ∈ Gal k := ⟨fun m => by
    simpa using gal.2 s⁻¹ (inv_mem hs) g m, fun m => by
    simpa [mul_assoc] using gal.2 s hs _ m⟩
  simp only [Pi.mul_apply, cjF, inF, e]
theorem in_idem (X : Fn) : inF k * (inF k * X) = inF k * X := by
  funext P g
  simp only [Pi.mul_apply, inF]
  split_ifs <;> simp
theorem conjFn_extend_trace {K : Fld} {n : ℕ} (θ : Gal K →* Mat n) {s : G} (hs : s ∈ Gal K) :
    cjF s (exF fun g => (θ g).trace) = exF fun g => (θ g).trace := by
  funext P g
  simp only [cjF, exF]
  by_cases gk : g ∈ Gal K
  · have m : s⁻¹ * g * s ∈ Gal K := mul_mem (mul_mem (inv_mem hs) gk) hs
    rw [subgroupExtendByZero_of_mem₂ _ gk, subgroupExtendByZero_of_mem₂ _ m]
    have e : (⟨s⁻¹ * g * s, m⟩ : Gal K) = (⟨s, hs⟩ : Gal K)⁻¹ * ⟨g, gk⟩ * ⟨s, hs⟩ := rfl
    rw [e, map_mul, map_mul, Matrix.trace_mul_comm, ← mul_assoc, ← map_mul, ← map_mul]
    simp
  · have m : s⁻¹ * g * s ∉ Gal K := fun m => gk (by
      simpa [mul_assoc] using mul_mem (mul_mem hs m) (inv_mem hs))
    rw [subgroupExtendByZero_of_not_mem _ gk, subgroupExtendByZero_of_not_mem _ m]
theorem root_rep {f : ℕ} (f0 : 0 < f) (a : ℂ) : (Polynomial.nthRoots f a).map (· ^ f) = Multiset.replicate f a :=
  Multiset.eq_replicate.2 ⟨by rw [Multiset.card_map, BaseChangeAndInduction.card_nthRoots' f0], fun b hb => by
    obtain ⟨c, hc, rfl⟩ := Multiset.mem_map.1 hb
    exact (Polynomial.mem_nthRoots f0).1 hc⟩
theorem bind_root {f : ℕ} (f0 : 0 < f) (s : Multiset ℂ) : (s.bind (Polynomial.nthRoots f)).map (· ^ f) = f • s := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    rw [Multiset.cons_bind, Multiset.map_add, ih, root_rep f0 a, ← Multiset.singleton_add, smul_add, Multiset.nsmul_singleton]
theorem eventually_cofinite_under₃ (h : k ≤ k') {Q : AutomorphicTensorProduct.Pl k → Prop} (H : ∀ᶠ v in cofinite, Q v) : ∀ᶠ w in cofinite, Q (und h w) := by
  have hf := Filter.eventually_cofinite.1 H
  filter_upwards [(AutomorphicTensorProduct.ovF h hf.toFinset).finite_toSet.compl_mem_cofinite] with w hw
  by_contra c
  exact hw (AutomorphicTensorProduct.mem_placesOver_finset_iff.2 (hf.mem_toFinset.2 c))
theorem fd_same (h : k ≤ k') (g : GalOver k k') {w w' : AutomorphicTensorProduct.Pl k'} (e : und h w = und h w') : fd h w = fd h w' := by
  obtain ⟨σ, hσ, rfl⟩ := TotallyRealFunctoriality.orb_gal h g w w' e
  exact (TotallyRealFunctoriality.residueDegree_conjPlace hσ w).symm
theorem finsum_places_over_eq_sum (h : k ≤ k') (f : AutomorphicTensorProduct.Pl k' → Multiset ℂ) (v : AutomorphicTensorProduct.Pl k) :
    ∑ᶠ w ∈ {w | und h w = v}, f w = ∑ w ∈ ov h v, f w := by
  simp only [← AutomorphicTensorProduct.mem_placesOver₅, Set.mem_ofPred_eq, finsum_mem_finset_eq_sum]
theorem map_T (h : k ≤ k') (g : GalOver k k') (t' : AutomorphicTensorProduct.Pl k' → Multiset ℂ) (w : AutomorphicTensorProduct.Pl k') :
    (∑ᶠ x ∈ {x | und h x = und h w}, (t' x).bind (Polynomial.nthRoots (fd h x))).map (· ^ fd h w) =
      fd h w • ∑ᶠ x ∈ {x | und h x = und h w}, t' x := by
  rw [finsum_places_over_eq_sum, finsum_places_over_eq_sum, Finset.smul_sum]
  refine (map_sum (Multiset.mapAddMonoidHom (· ^ fd h w)) _ _).trans (Finset.sum_congr rfl fun x hx => ?_)
  have e : fd h x = fd h w := fd_same h g (AutomorphicTensorProduct.mem_placesOver₅.1 hx)
  show ((t' x).bind (Polynomial.nthRoots (fd h x))).map (· ^ fd h w) = _
  rw [e]
  exact bind_root (AutomorphicTensorProduct.fd_pos h w) _
theorem nz_pow (h : k ≤ k') {t : AutomorphicTensorProduct.Pl k → Multiset ℂ} (n : EventuallyNonzeroParameters t) (m : ℕ) :
    EventuallyNonzeroParameters fun w => m • (t (und h w)).map (· ^ fd h w) := by
  filter_upwards [eventually_cofinite_under₃ h n] with w hw c
  obtain ⟨a, ma, e⟩ := Multiset.mem_map.1 (Multiset.mem_of_mem_nsmul c)
  exact hw ((pow_eq_zero_iff (AutomorphicTensorProduct.fd_pos h w).ne').1 e ▸ ma)
end BaseChangeTraceArithmetic
end NonSolubleDescent
end
end
section
open NumberField Filter
open scoped Classical Pointwise
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace NonSolubleDescent
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory hiding Mat
open CharactersWithLocalConditions AutomorphyLiftingStatement AutomorphicTensorProduct BaseChangeAndInduction
namespace BaseChangeTraceArithmetic
variable {k : Fld} [NumberField k]

theorem apply_frobenius_eq_of_inertia_le {A : Type} [Group A] {N : Fld} (θ : Gal k →* A) (hθ : ∀ g : Gal k, (g : G) ∈ Gal N → θ g = 1)
    {P : Ideal Zb} (hP : P.IsMaximal) (hI : Ine P ≤ Gal N) {a b : Gal k} (ha : IsFrob k P a) (hb : IsFrob k P b) : θ a = θ b := by
  have := hP
  have d : IsDeg k P ((a : G)⁻¹ * b) 0 := by
    have := ((frob_iff.1 ha).inv).mul (frob_iff.1 hb)
    simpa using this
  have m := isDeg_zero.1 d
  have e : θ (a⁻¹ * b) = 1 := hθ _ (hI m.1)
  rw [map_mul, map_inv, inv_mul_eq_one] at e
  exact e

theorem frob_zpow {A : Type} [Group A] {N : Fld} (θ : Gal k →* A) (hθ : ∀ g : Gal k, (g : G) ∈ Gal N → θ g = 1)
    {P : Ideal Zb} (hP : P.IsMaximal) (hI : Ine P ≤ Gal N) {φ g : Gal k} (hφ : IsFrob k P φ) (hg : (g : G) ∈ WW k P) :
    θ g = θ φ ^ deg k P g := by
  have := hP
  have hw := mem_weilGroup_of_isFrob hφ
  have d1 : deg k P ((φ : G) ^ deg k P g) = deg k P g := by
    rw [SolubleTowers.InductionMatching.deg_zpow P hP hw, deg_frob hφ, mul_one]
  have hd : IsDeg k P (((φ : G) ^ deg k P g)⁻¹ * g) 0 := by
    have h1 := isDeg_deg (zpow_mem hw (deg k P g))
    rw [d1] at h1
    have := h1.inv.mul (isDeg_deg hg)
    simpa using this
  have m := isDeg_zero.1 hd
  have e : θ ((φ ^ deg k P g)⁻¹ * g) = 1 := hθ _ (hI (by simpa using m.1))
  rw [map_mul, map_inv, map_zpow, inv_mul_eq_one] at e
  exact e.symm

theorem apply_frobenius_conj_of_inertia_le {A : Type} [Group A] {N : Fld} (θ : Gal k →* A) (hθ : ∀ g : Gal k, (g : G) ∈ Gal N → θ g = 1)
    {P Q : Ideal Zb} (hP : P.IsMaximal) (hQ : Q.IsMaximal) (e : P.under (𝓞 k) = Q.under (𝓞 k)) (hI : Ine Q ≤ Gal N)
    {a b : Gal k} (ha : IsFrob k P a) (hb : IsFrob k Q b) : ∃ s : Gal k, θ b = θ s * θ a * (θ s)⁻¹ := by
  have := hP.isPrime
  have := hQ.isPrime
  obtain ⟨s, hs, rfl⟩ := trans_primes k P Q e
  have c : IsFrob k (s • P) ((⟨s, hs⟩ * a * (⟨s, hs⟩ : Gal k)⁻¹ : Gal k) : G) := WeilDeligneTheory.IsFrob.conj ha hs
  refine ⟨⟨s, hs⟩, ?_⟩
  rw [← map_inv, ← map_mul, ← map_mul]
  exact apply_frobenius_eq_of_inertia_le θ hθ hQ hI hb c

theorem root_pow {n m : ℕ} {M : Mat n} (hm : M ^ m = 1) {r : ℂ} (hr : r ∈ M.charpoly.roots) : r ^ m = 1 := by
  have h1 : r ∈ spectrum ℂ M := Matrix.mem_spectrum_iff_isRoot_charpoly.2
    ((Polynomial.mem_roots (Matrix.charpoly_monic M).ne_zero).1 hr)
  have h2 := spectrum.pow_mem_pow M m h1
  rw [hm, spectrum.mem_iff] at h2
  by_contra ne
  refine h2 ?_
  have := (IsUnit.mk0 _ (sub_ne_zero.2 ne)).map (algebraMap ℂ (Mat n))
  rwa [map_sub, map_one] at this

theorem tr_zpow {n m : ℕ} (u : (Mat n)ˣ) (m0 : 0 < m) (hm : u ^ m = 1) (d : ℤ) :
    (((u ^ d : (Mat n)ˣ)) : Mat n).trace = ((u : Mat n).charpoly.roots.map (· ^ d)).sum := by
  have hm' : (u : Mat n) ^ m = 1 := by rw [← Units.val_pow_eq_pow_val, hm, Units.val_one]
  have mz : (m : ℤ) ≠ 0 := by exact_mod_cast m0.ne'
  have hd : d = (m : ℤ) * (d / m) + ((d % m).toNat : ℤ) := by
    rw [Int.toNat_of_nonneg (Int.emod_nonneg _ mz), Int.mul_ediv_add_emod]
  have e1 : u ^ d = u ^ (d % m).toNat := by
    conv_lhs => rw [hd, zpow_add, zpow_mul, zpow_natCast, hm, one_zpow, one_mul, zpow_natCast]
  rw [e1, Units.val_pow_eq_pow_val, AutomorphicRepresentationsGL.tr_pow]
  refine congrArg _ (Multiset.map_congr rfl fun r hr => ?_)
  have rm := root_pow hm' hr
  have r0 : r ≠ 0 := fun e => by
    rw [e, zero_pow m0.ne'] at rm
    exact zero_ne_one rm
  show r ^ (d % m).toNat = r ^ d
  conv_rhs => rw [hd, zpow_add₀ r0, zpow_mul, zpow_natCast, rm, one_zpow, one_mul, zpow_natCast]

theorem zero_not {n m : ℕ} {M : Mat n} (m0 : 0 < m) (hm : M ^ m = 1) : (0 : ℂ) ∉ M.charpoly.roots := fun h => by
  have := root_pow hm h
  rw [zero_pow m0.ne'] at this
  exact zero_ne_one this

theorem fin_lvl (hF : Fl) {A : Type} [Group A] (θ : Gal k →* A) (hf : SolubleTowers.HasFiniteLevel₅ θ) :
    ∃ (N : Fld) (m : ℕ), FiniteDimensional ℚ N ∧ (∀ g : Gal k, (g : G) ∈ Gal N → θ g = 1) ∧ 0 < m ∧ ∀ a, θ a ^ m = 1 := by
  obtain ⟨N, fN, h⟩ := hf
  obtain ⟨M, nM, gM, NM⟩ := hF.2.2.2.1 k N fN
  obtain ⟨Γ, _, _, ⟨Q⟩⟩ := hF.2.2.1 k M gM
  refine ⟨N, Fintype.card Γ, fN, h, Fintype.card_pos_iff.2 ⟨1⟩, fun a => ?_⟩
  rw [← map_pow]
  refine h _ ((hF.1 N M).1 NM ((Q.ker _).1 ?_))
  rw [map_pow, pow_card_eq_one]

theorem ae_of {F : Fld} [NumberField F] (l : F ≤ k) {n : ℕ} (θ : Gal k →* Mat n) {N : Fld} {m : ℕ} (fN : FiniteDimensional ℚ N)
    (hN : ∀ g : Gal k, (g : G) ∈ Gal N → θ.toHomUnits g = 1) (m0 : 0 < m) (hm : ∀ a, θ.toHomUnits a ^ m = 1)
    (t : AutomorphicTensorProduct.Pl k → Multiset ℂ)
    (H : ∀ᶠ v in cofinite, ∀ P hP (φ : Gal k), (PolarisedDeformation.pt k P hP).v = v → IsFrob k P φ → (θ φ).charpoly.roots = t v) :
    AgreeAtAlmostAllPrimes F (multisetTrace k t) (exF fun g => (θ g).trace) := by
  obtain ⟨S, hS⟩ := ClassFieldsTheory.D.ae_unr k N
  obtain ⟨B, hB⟩ := LocalLanglandsCorrespondence.pg.off_of_ev (H.and S.finite_toSet.compl_mem_cofinite)
  refine ⟨B, fun P hP o g hg => ?_⟩
  by_cases gk : g ∈ Gal k
  · have hw : g ∈ WW k P := (TraceFunctionValues.mem_WW_iff_mem_gal l hP hg).2 gk
    obtain ⟨a, b⟩ := hB P hP o
    have := hP
    obtain ⟨φ, hφ⟩ := exists_frob k P
    have I : Ine P ≤ Gal N := hS _ b P (PolarisedDeformation.pt k P hP).ov
    have e := frob_zpow θ.toHomUnits hN hP I (φ := ⟨φ, hφ.1⟩) (g := ⟨g, gk⟩) hφ hw
    have r := a P hP ⟨φ, hφ.1⟩ rfl hφ
    rw [TraceFunctionValues.multisetTrace_eq_sum_pow_deg t hP hw, ← r]
    show _ = subgroupExtendByZero₃ _ g
    rw [subgroupExtendByZero_of_mem₂ _ gk]
    have := tr_zpow (θ.toHomUnits ⟨φ, hφ.1⟩) m0 (hm _) (deg k P g)
    rw [← e] at this
    exact this.symm
  · have hw : g ∉ WW k P := fun m => gk (SolubleTowers.InductionMatching.W_le P hP m)
    rw [TraceFunctionValues.multisetTrace_eq_zero_of_notMem t hw]
    show _ = subgroupExtendByZero₃ _ g
    rw [subgroupExtendByZero_of_not_mem _ gk]
theorem roots_one (c : ℂ) : (Matrix.scalar (Fin 1) c).charpoly.roots = {c} := by
  have c1 : (Matrix.scalar (Fin 1) c).charpoly = Polynomial.X - Polynomial.C c := by
    rw [Matrix.charpoly, Matrix.det_unique]
    simp [Matrix.charmatrix, Matrix.scalar_apply]
  rw [c1, Polynomial.roots_X_sub_C]
end BaseChangeTraceArithmetic
end NonSolubleDescent
end
end
section
open NumberField Filter
open scoped Classical Pointwise
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace NonSolubleDescent
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory hiding Mat
open CharactersWithLocalConditions AutomorphyLiftingStatement AutomorphicTensorProduct BaseChangeAndInduction
open BaseChangeTraceArithmetic


theorem fsT (hF : Fl) : FsT := by
  intro F k _ _ l n θ hf
  obtain ⟨N, m, fN, hN, m0, hm⟩ := fin_lvl hF θ.toHomUnits (by
    obtain ⟨N, fN, h⟩ := hf
    exact ⟨N, fN, fun g hg => Units.ext (h g hg)⟩)
  have hm' : ∀ a, (θ a) ^ m = 1 := fun a => by
    have := congrArg Units.val (hm a)
    simpa using this
  obtain ⟨S, hS⟩ := ClassFieldsTheory.D.ae_unr k N
  let R : AutomorphicTensorProduct.Pl k → Multiset ℂ → Prop := fun v a =>
    ∃ P hP, ∃ φ : Gal k, (PolarisedDeformation.pt k P hP).v = v ∧ IsFrob k P φ ∧ (θ φ).charpoly.roots = a
  let t : AutomorphicTensorProduct.Pl k → Multiset ℂ := fun v => if h : ∃ a, R v a then h.choose else 0
  have H : ∀ᶠ v in cofinite, ∀ P hP (φ : Gal k), (PolarisedDeformation.pt k P hP).v = v → IsFrob k P φ → (θ φ).charpoly.roots = t v := by
    filter_upwards [S.finite_toSet.compl_mem_cofinite] with v hv P hP φ e hφ
    have ex : ∃ a, R v a := ⟨_, P, hP, φ, e, hφ, rfl⟩
    show _ = dite _ _ _
    rw [dif_pos ex]
    obtain ⟨P', hP', φ', e', hφ', r⟩ := ex.choose_spec
    rw [← r]
    have u1 : P.under (𝓞 k) = v.asIdeal := e ▸ (PolarisedDeformation.pt k P hP).ov
    have u2 : P'.under (𝓞 k) = v.asIdeal := e' ▸ (PolarisedDeformation.pt k P' hP').ov
    obtain ⟨s, hs⟩ := apply_frobenius_conj_of_inertia_le θ.toHomUnits hN hP' hP (u2.trans u1.symm) (hS v hv P u1) hφ' hφ
    have := congrArg Units.val hs
    have c : θ φ = (θ.toHomUnits s : Mat n) * θ φ' * ((θ.toHomUnits s)⁻¹ : (Mat n)ˣ) := by simpa using this
    rw [c, Matrix.coe_units_inv, Matrix.charpoly_units_conj]
  refine ⟨t, Eventually.of_forall fun v => ?_, ae_of l θ fN hN m0 hm t H, H⟩
  show (0 : ℂ) ∉ dite _ _ _
  by_cases ex : ∃ a, R v a
  · rw [dif_pos ex]
    obtain ⟨P', hP', φ', e', hφ', r⟩ := ex.choose_spec
    rw [← r]
    exact zero_not m0 (hm' _)
  · rw [dif_neg ex]
    simp

theorem fsC (hF : Fl) : FsC := by
  intro F k _ _ l χ hf
  obtain ⟨N, m, fN, hN, m0, hm⟩ := fin_lvl hF χ hf
  let θ : Gal k →* Mat 1 := (Matrix.scalar (Fin 1)).toMonoidHom.comp ((Units.coeHom ℂ).comp χ)
  have hθ : ∀ g, θ g = Matrix.scalar (Fin 1) (χ g : ℂ) := fun g => rfl
  have hu : ∀ g, ((θ.toHomUnits g : (Mat 1)ˣ) : Mat 1) = Matrix.scalar (Fin 1) (χ g : ℂ) := fun g => rfl
  have hN' : ∀ g : Gal k, (g : G) ∈ Gal N → θ.toHomUnits g = 1 := fun g hg => Units.ext (by
    rw [hu, hN g hg]; simp)
  have hm' : ∀ a, θ.toHomUnits a ^ m = 1 := fun a => Units.ext (by
    rw [Units.val_pow_eq_pow_val, hu, ← map_pow, ← Units.val_pow_eq_pow_val, hm a]; simp)
  obtain ⟨S, hS⟩ := ClassFieldsTheory.D.ae_unr k N
  let R : AutomorphicTensorProduct.Pl k → ℂˣ → Prop := fun v a =>
    ∃ P hP, ∃ φ : Gal k, (PolarisedDeformation.pt k P hP).v = v ∧ IsFrob k P φ ∧ χ φ = a
  let z : AutomorphicTensorProduct.Pl k → ℂˣ := fun v => if h : ∃ a, R v a then h.choose else 1
  have H : ∀ᶠ v in cofinite, ∀ P hP (φ : Gal k), (PolarisedDeformation.pt k P hP).v = v → IsFrob k P φ → χ φ = z v := by
    filter_upwards [S.finite_toSet.compl_mem_cofinite] with v hv P hP φ e hφ
    have ex : ∃ a, R v a := ⟨_, P, hP, φ, e, hφ, rfl⟩
    show _ = dite _ _ _
    rw [dif_pos ex]
    obtain ⟨P', hP', φ', e', hφ', r⟩ := ex.choose_spec
    rw [← r]
    have u1 : P.under (𝓞 k) = v.asIdeal := e ▸ (PolarisedDeformation.pt k P hP).ov
    have u2 : P'.under (𝓞 k) = v.asIdeal := e' ▸ (PolarisedDeformation.pt k P' hP').ov
    obtain ⟨s, hs⟩ := apply_frobenius_conj_of_inertia_le χ hN hP' hP (u2.trans u1.symm) (hS v hv P u1) hφ' hφ
    rw [hs, mul_comm (χ s), mul_inv_cancel_right]
  refine ⟨z, ?_, H⟩
  have a := ae_of l θ fN hN' m0 hm' (fun v => {(z v : ℂ)}) (H.mono fun v hv P hP φ e hφ => by
    rw [hθ, ← hv P hP φ e hφ]
    exact roots_one _)
  have e : (fun g => (θ g).trace) = fun g => (χ g : ℂ) := funext fun g => by
    rw [hθ]
    simp [Matrix.trace]
  rwa [e] at a

theorem fsN (hI : FsI) : FsN := by
  intro F k k' _ _ _ h l t' n
  have e : (fun v => ∑ᶠ w ∈ {w | und h w = v}, (t' w).bind (Polynomial.nthRoots (fd h w))) = AveragedTracePoleCriterion.tt h t' := by
    funext v
    rw [finsum_places_over_eq_sum]
    rfl
  rw [e]
  have nz := AveragedTracePoleCriterion.tt_nz h n
  exact ⟨nz, hI F k k' h l _ t' nz n (Eventually.of_forall (AveragedTracePoleCriterion.tt_fin h t'))⟩

theorem fibB (hA : FsA) (hR : FsR) (hF : Fl) (hU : AuA) : BaseChangeOfLift := by
  intro F K F' _ _ _ π' π₀ χ FK KF' gal A n θ sc h t nz lt
  have eqv := (hA F F le_rfl).1
  have cjA := (hA F F le_rfl).2.2.1
  have hN := fsN (fsI hA)
  let Φ : Fn := multisetTrace F' (satI {π'})
  let Θ : Fn := exF (fun g => (θ g).trace) * tf K {π₀}
  have c1 : AgreeAtAlmostAllPrimes F (inF F' * Θ) ((n : ℂ) • Φ) := by
    obtain ⟨B, hB⟩ := A
    refine ⟨B, fun P hP o g hg => ?_⟩
    have b := hB P hP o g hg
    show inF F' P g * (exF (fun g => (θ g).trace) P g * tf K {π₀} P g) = (n : ℂ) * Φ P g
    simp only [Pi.mul_apply] at b
    by_cases gF : g ∈ Gal F'
    · have gK : g ∈ Gal K := Gal_anti KF' gF
      have e1 : inF F' P g = 1 := if_pos gF
      have e2 : exF (fun g => ((χ g : ℂˣ) : ℂ)) P g = χ ⟨g, gF⟩ := subgroupExtendByZero_of_mem₂ _ gF
      have e3 : exF (fun g => (θ g).trace) P g = (n : ℂ) * ((χ ⟨g, gF⟩ : ℂˣ) : ℂ)⁻¹ := by
        show subgroupExtendByZero₃ _ g = _
        rw [subgroupExtendByZero_of_mem₂ _ gK, sc ⟨g, gF⟩ ⟨g, gK⟩ rfl, Matrix.trace_smul, Matrix.trace_one]
        simp [mul_comm]
      have b' : tf K {π₀} P g = ((χ ⟨g, gF⟩ : ℂˣ) : ℂ) * Φ P g := by
        rw [e1, e2, one_mul] at b
        exact b
      have u := (χ ⟨g, gF⟩).ne_zero
      rw [e1, e3, b', one_mul]
      field_simp
    · have e1 : inF F' P g = 0 := if_neg gF
      have e2 : Φ P g = 0 := TraceFunctionValues.multisetTrace_eq_zero_of_notMem _ fun m => gF (SolubleTowers.InductionMatching.W_le P hP m)
      rw [e1, e2]
      simp
  obtain ⟨Γ, _, _, ⟨Q⟩⟩ := hF.2.2.1 F F' gal
  obtain ⟨-, -, iT, iB, -, ex, all⟩ := hF.2.2.2.2 F F' Γ Q
  obtain ⟨HK, iK⟩ := ex K FK KF'
  obtain ⟨-, -, -, -, -, -, -, last⟩ := all ⊤ F iT
  obtain ⟨-, -, -, -, rel, -⟩ := all HK K iK
  have hc : (Nat.card HK : ℂ) = (K.relfinrank F' : ℂ) := by
    have := (rel ⊥ F' iB).2 bot_le
    rw [Subgroup.relIndex_bot_left, (hF.2.1 K F' KF').2] at this
    exact_mod_cast this
  have R0 : (K.relfinrank F' : ℂ) ≠ 0 := by
    rw [← hc]
    exact_mod_cast Nat.card_pos.ne'
  choose r hr using fun x : (⊤ : Subgroup Γ) => Q.surj x.1
  have invΘ : ∀ s ∈ Gal K, cjF s Θ = Θ := fun s hs => by
    have e : cjF s Θ = cjF s (exF fun g => (θ g).trace) * cjF s (tf K {π₀}) := rfl
    have e' : cjF s (tf K {π₀}) = tf K {π₀} := ((hA F K FK).2.2.2.2.2 (satI {π₀}) (satI {π₀})).2.2.2.2.2.1 s hs
    rw [e, conjFn_extend_trace θ hs, e']
  have invΦ : ∀ s ∈ Gal F', cjF s Φ = Φ := fun s hs =>
    ((hA F F' h).2.2.2.2.2 (satI {π'}) (satI {π'})).2.2.2.2.2.1 s hs
  have e1 := last HK K Θ le_top iK invΘ r hr
  have e2 := last ⊥ F' Φ bot_le iB invΦ r hr
  have c2 : AgreeAtAlmostAllPrimes F (inF F' * ((K.relfinrank F' : ℂ) • lift F π₀ θ)) ((n : ℂ) • inducedWeilFunction F F' Φ) := by
    have e1' : (K.relfinrank F' : ℂ) • inducedWeilFunction F K Θ = ∑ x, cjF (r x) Θ := by
      rw [← e1, smul_smul, hc, mul_inv_cancel₀ R0, one_smul]
    have e2' : inducedWeilFunction F F' Φ = ∑ x, cjF (r x) Φ := by
      rw [← e2]
      simp [Subgroup.card_bot]
    have e3 : lift F π₀ θ = inducedWeilFunction F K Θ := rfl
    rw [e3, e1', e2', Finset.mul_sum, Finset.smul_sum]
    refine ae_sum _ _ fun x => ?_
    rw [indicator_mul_conjFn gal (r x).2]
    have e4 : (n : ℂ) • cjF (r x) Φ = cjF (r x) ((n : ℂ) • Φ) := rfl
    rw [e4]
    exact cjA _ (r x).2 _ _ c1
  let f : AutomorphicTensorProduct.Pl F' → Multiset ℂ := fun w => (t (und h w)).map (· ^ fd h w)
  let T : AutomorphicTensorProduct.Pl F → Multiset ℂ := fun v => ∑ᶠ w ∈ {w | und h w = v}, (satI {π'} w).bind (Polynomial.nthRoots (fd h w))
  have nU : EventuallyNonzeroParameters (satI {π'}) := ((hU F').1 {π'}).1
  have nT : EventuallyNonzeroParameters T := (hN F F F' h le_rfl (satI {π'}) nU).1
  have aT : AgreeAtAlmostAllPrimes F (multisetTrace F T) (inducedWeilFunction F F' Φ) := (hN F F F' h le_rfl (satI {π'}) nU).2
  let g : AutomorphicTensorProduct.Pl F' → Multiset ℂ := fun w => (T (und h w)).map (· ^ fd h w)
  have m : ∀ w, g w = fd h w • ∑ᶠ x ∈ {x | und h x = und h w}, satI {π'} x := fun w => map_T h gal _ w
  have a1 : AgreeAtAlmostAllPrimes F ((K.relfinrank F' : ℂ) • multisetTrace F' f) ((K.relfinrank F' : ℂ) • (inF F' * multisetTrace F t)) :=
    ae_smul _ ((hR F F F' le_rfl t).1 h)
  have a2 : AgreeAtAlmostAllPrimes F (inF F' * ((K.relfinrank F' : ℂ) • multisetTrace F t)) (inF F' * ((K.relfinrank F' : ℂ) • lift F π₀ θ)) :=
    ae_mul _ (ae_smul _ lt)
  have a3 := ae_mul (inF F') c2
  rw [in_idem] at a3
  have a4 : AgreeAtAlmostAllPrimes F (inF F' * ((n : ℂ) • inducedWeilFunction F F' Φ)) (inF F' * ((n : ℂ) • multisetTrace F T)) := ae_mul _ (ae_smul _ (eqv.symm aT))
  have a5 : AgreeAtAlmostAllPrimes F ((n : ℂ) • (inF F' * multisetTrace F T)) ((n : ℂ) • multisetTrace F' g) := ae_smul _ (eqv.symm ((hR F F F' le_rfl T).1 h))
  have sw : ∀ (c : ℂ) (X : Fn), c • (inF F' * X) = inF F' * (c • X) := fun c X => by
    funext P g
    simp only [Pi.mul_apply, Pi.smul_apply, smul_eq_mul]
    ring
  rw [sw] at a1 a5
  have hfin := eqv.trans a1 (eqv.trans a2 (eqv.trans a3 (eqv.trans a4 a5)))
  rw [← multisetTrace_nsmul, ← multisetTrace_nsmul] at hfin
  have key := ((hA F F' h).2.2.2.2.2 (fun w => K.relfinrank F' • f w) (fun w => n • g w)).2.2.2.2.2.2.2.2
    (nz_pow h nz _) (nz_pow h nT _) hfin
  filter_upwards [key] with w hw
  rw [mul_smul]
  exact hw.trans (congrArg (n • ·) (m w))
end NonSolubleDescent
end
end
section
namespace NonSolubleDescent
theorem gA1 : AdelicTestFunctionStatement := ConjugationDeterminantMultiplier.ga1 SimpleTraceFormula.AP_holds
theorem determinantMultiplierProperties_holds : DeterminantMultiplierProperties := ConjugationDeterminantMultiplier.mk
end NonSolubleDescent
end
section
open scoped NumberField Topology ENNReal ComplexConjugate Classical InnerProductSpace
open MeasureTheory Filter Matrix NumberField
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace NonSolubleDescent.SeparationAwayFromPlaces
open SimpleTraceFormula SimpleTraceFormula.SpectralComparison LocalHarmonicAnalysis SymplecticTransfer EisensteinContinuation.N TensorTestFunction SimpleTraceFormula.Sep JacquetLanglandsIdentity ApproxIdentitySeparation
open AutomorphicComparison (GLv)
open AdelicSymplecticBasics (Pl Fv)
open AutomorphicRepresentationsGL (GA finitePlaceEmbeddingGL Cusp cjE Hecke adelicDet)
section gen
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
theorem tr0 : HasTr (0 : E →L[ℂ] E) 0 :=
  ⟨fun _ => 0, fun _ => 0, by simp [summable_zero], by simp [summable_zero], fun v => by simp [hasSum_zero],
    by simp [hasSum_zero]⟩
theorem sp_eq {A B : Submodule ℂ E} [A.HasOrthogonalProjection] [B.HasOrthogonalProjection] (h : A = B) :
    A.starProjection = B.starProjection := by
  subst h; rfl
theorem clo {W : Submodule ℂ E} (A : E →L[ℂ] E) (h : ∀ x ∈ W, A x ∈ W.topologicalClosure) :
    ∀ x ∈ W.topologicalClosure, A x ∈ W.topologicalClosure :=
  Submodule.topologicalClosure_minimal (t := W.topologicalClosure.comap A.toLinearMap) _ h
    ((Submodule.isClosed_topologicalClosure _).preimage A.continuous)
theorem comm_of (J : E ≃ₗᵢ[ℂ] E) (Z : Submodule ℂ E) [Z.HasOrthogonalProjection] (h1 : ∀ x ∈ Z, J x ∈ Z)
    (h2 : ∀ x ∈ Z, J.symm x ∈ Z) : Commute (cl J) Z.starProjection := by
  refine ContinuousLinearMap.ext fun x => ?_
  show J (Z.starProjection x) = Z.starProjection (J x)
  symm
  refine Submodule.eq_starProjection_of_mem_of_inner_eq_zero (h1 _ (Z.starProjection_apply_mem x)) fun z hz => ?_
  have o := Z.sub_starProjection_mem_orthogonal x
  have := Submodule.inner_right_of_mem_orthogonal (h2 z hz) o
  rw [← J.inner_map_map, J.apply_symm_apply, map_sub] at this
  rw [← inner_conj_symm, this, map_zero]
end gen
variable {K : Type} [Field K] [NumberField K] {n : ℕ} {c : ℝ}
theorem separationAwayFromFinitePlaces_of_strongMultOne (smo : AutomorphicRepresentationsGL.StrongMultiplicityOne₃) : NonSolubleDescent.SeparationAwayFromFinitePlaces := by
  intro K _ _ n c s hn hc S T τ t h
  obtain ⟨e, he⟩ := GlobalJacquetLanglandsLemmas.adelicSplittingAtS_holds soft K n S
  have lS := (soft K n).lgS S
  have hZ := irr s hn hc t
  have ca := compactApproximateIdentity₂ s hn hc
  have dc := ca.disc
  have b := cuspidalSpectrumComparison_of_adelicGroupProperties soft (smoothedCuspFormsBounded_of_adelicGroupProperties soft) K n c s.μ s.D s.hD hn hc
  obtain ⟨X, hX⟩ := exX (j := j1 e) (j' := j2 e) ⟨generates_factorInclusions e, lGrp_pi_of_lGrp fun _ => lGrp_GLv, fun J o =>
    Filter.mem_of_superset ((o.preimage e.continuous.snd).mem_nhds (by simp)) fun x hx =>
      ⟨(e x).1, (e x).2, hx, by rw [j_mul]; simp⟩⟩ s.π hZ s.μ (CuspidalSpectrum.compactApproximateIdentity_sub ca hZ.1)
  have le1 : s.Z τ ≤ Iso X (s.π.comp (j1 e) (j1_cont e)) := (res _ _ _ _ _ (generates_factorInclusions e) s.π dc _ hZ X).1 hX
  have le2 : Iso X (s.π.comp (j1 e) (j1_cont e)) ≤ s.Z τ := iso_le X hZ.1.1 fun T u =>
    iso_le' e X dc hZ.1 (fun Z hz a => by
      obtain ⟨τ', t', rfl⟩ := (b.2.2.1 _).1 hz
      rw [cuspidal_eq_of_common_component (soft K n) (smoothedCuspFormsBounded_of_adelicGroupProperties soft) hn hc s.hD he smo (cuspidalSpectrumComparison_of_adelicGroupProperties soft (smoothedCuspFormsBounded_of_adelicGroupProperties soft)) X t' t a hX]) T.1 T.2 u
  have := hZ.1.hop
  have := (Res.iso_ci (generates_factorInclusions e) s.π X).hop
  have pe : IsotypicProjection₂ X (s.π.comp (j1 e) (j1_cont e)) = s.p τ := sp_eq (le_antisymm le2 le1)
  obtain ⟨a, a1, a2⟩ := exists_common_trace_isotypicProj_mul X (s.π.comp (j1 e) (j1_cont e)) (s.π.comp (j1 e) (j1_cont e)) T 0 (fun _ => 0) fun g =>
    ⟨h (j1 e g) fun w hw => by
      have := (he (j1 e g)).2.2 ⟨w, hw⟩
      rw [e_j1] at this
      exact this.symm, by rw [mul_zero]; exact tr0⟩
  rw [mul_zero] at a2
  rw [pe] at a1
  rwa [← SimpleTraceFormula.Sep.uniq tr0 a2] at a1
end NonSolubleDescent.SeparationAwayFromPlaces
namespace NonSolubleDescent
open SimpleTraceFormula SimpleTraceFormula.SpectralComparison LocalHarmonicAnalysis SymplecticTransfer EisensteinContinuation.N
open AutomorphicRepresentationsGL (GA cjE Cusp adelicDet)
theorem separationAwayFromFinitePlaces_of_smo (smo : AutomorphicRepresentationsGL.StrongMultiplicityOne₃) : SeparationAwayFromFinitePlaces := SeparationAwayFromPlaces.separationAwayFromFinitePlaces_of_strongMultOne smo
theorem intertwinerPreservesCuspSpace_of_determinantMultiplier (hM : DeterminantMultiplierProperties) : IntertwinerPreservesCuspSpace := by
  intro K L _ _ p sg σ κ cy uh nm n c s τ J hn hc t e hJ
  obtain ⟨-, h⟩ := hM K L p sg σ κ cy uh nm
  obtain ⟨mv, -⟩ := h n c hn hc
  have b := cuspidalSpectrumComparison_of_adelicGroupProperties soft (smoothedCuspFormsBounded_of_adelicGroupProperties soft) L n c s.μ s.D s.hD hn hc
  have cr : CuspRep (Gam L n c) (AdelicUnipotentRadicals L n) s.μ s.D τ.1 := (b.1 _).2 ⟨τ, rfl, t⟩
  have ev : τ.1.map (LinearMap.funLeft ℂ ℂ (cjE σ : GA L (Fin n) ≃ₜ* GA L (Fin n))) =
      τ.1.map (AutomorphicRepresentationsGL.mulFn fun g => κ.χ (adelicDet g)) := by
    have := congrArg Subtype.val e
    rw [τ.tw_val κ, (AutomorphicRepresentationsGL.isConj_iff σ).1 (τ.isConj_cusp_conj σ)] at this
    exact this
  have uk : ∀ x, mK n κ x * (κ.χ (adelicDet x) : ℂ) = 1 := fun x => by
    rw [mv x, ← Units.val_mul, inv_mul_cancel, Units.val_one]
  have A : ∀ f ∈ τ.1, (fun x => mK n κ x * f (cjE σ x)) ∈ τ.1 := fun f hf => by
    obtain ⟨g, hg, eg⟩ : LinearMap.funLeft ℂ ℂ (cjE σ : GA L (Fin n) ≃ₜ* GA L (Fin n)) f ∈
        τ.1.map (AutomorphicRepresentationsGL.mulFn fun g => κ.χ (adelicDet g)) := ev ▸ Submodule.mem_map_of_mem hf
    refine (congrArg (· ∈ τ.1) (funext fun x => ?_)).mpr hg
    have := congrFun eg x
    simp only [LinearMap.funLeft_apply, AutomorphicRepresentationsGL.mulFn, LinearMap.coe_mk, AddHom.coe_mk] at this
    rw [← this, ← mul_assoc, uk, one_mul]
  have B : ∀ g ∈ τ.1, ∃ f ∈ τ.1, g = fun x => mK n κ x * f (cjE σ x) := fun g hg => by
    obtain ⟨f, hf, ef⟩ : AutomorphicRepresentationsGL.mulFn (fun g => (κ.χ (adelicDet g) : ℂ)) g ∈
        τ.1.map (LinearMap.funLeft ℂ ℂ (cjE σ : GA L (Fin n) ≃ₜ* GA L (Fin n))) := ev ▸ Submodule.mem_map_of_mem hg
    refine ⟨f, hf, funext fun x => ?_⟩
    have := congrFun ef x
    simp only [LinearMap.funLeft_apply, AutomorphicRepresentationsGL.mulFn, LinearMap.coe_mk, AddHom.coe_mk] at this
    rw [this, ← mul_assoc, uk, one_mul]
  have : (s.Z τ).HasOrthogonalProjection := (ApproxIdentitySeparation.irr s hn hc t).1.hop
  refine SeparationAwayFromPlaces.comm_of J (s.Z τ) (SeparationAwayFromPlaces.clo (cl J) ?_) (SeparationAwayFromPlaces.clo (cl J.symm) ?_)
  · rintro _ ⟨φ, hφ, rfl⟩
    obtain ⟨f', e1, e2⟩ := hJ.ex φ
    refine Submodule.le_topologicalClosure _ ⟨f', ?_, e2.symm⟩
    show f'.1 ∈ τ.1
    rw [e1]; exact A _ hφ
  · rintro _ ⟨φ, hφ, rfl⟩
    obtain ⟨f, hf, ef⟩ := B _ hφ
    obtain ⟨f', e1, e2⟩ := hJ.ex ⟨f, cr.1.1 hf⟩
    have : f' = φ := Subtype.ext (e1.trans ef.symm)
    subst this
    refine Submodule.le_topologicalClosure _ ⟨⟨f, cr.1.1 hf⟩, hf, ?_⟩
    exact (J.symm_apply_eq.2 e2.symm).symm
end NonSolubleDescent
end
end
section
open scoped NumberField Topology ENNReal ComplexConjugate Classical InnerProductSpace
open MeasureTheory Filter Matrix NumberField
open AutomorphicComparison (Rp GLv)
open AdelicSymplecticBasics (Pl Fv)
open AutomorphicRepresentationsGL (GA finitePlaceEmbeddingGL Cusp Fixes)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace NonSolubleDescent.ProductTestFunction
open SimpleTraceFormula SimpleTraceFormula.SpectralComparison SimpleTraceFormula.SpectralComparison.UpperFieldFiniteness SimpleTraceFormula.Side LocalHarmonicAnalysis SymplecticTransfer SimpleTraceFormulaKernel TensorTestFunction Soft
theorem update_apply_self {X : Type} {β : X → Type} (f : ∀ x, β x) (a : X) (v : β a) : Function.update f a v a = v :=
  Function.update_self ..
theorem update_apply_of_ne {X : Type} {β : X → Type} (f : ∀ x, β x) {a b : X} (v : β a) (h : b ≠ a) : Function.update f a v b = f b :=
  Function.update_of_ne h ..
theorem update_eq_self_apply {X : Type} {β : X → Type} (f : ∀ x, β x) (a : X) : Function.update f a (f a) = f :=
  Function.update_eq_self ..
set_option synthInstance.maxHeartbeats 200000 in
set_option maxHeartbeats 800000 in
theorem nz : NonvanishingTestFunctionExists := by
  intro K _ _ n c s hn hc τ ι _ w w₀ t hw h0 sc
  have sf := soft K n
  have bg := cuspidalSpectrumComparison_of_adelicGroupProperties soft (smoothedCuspFormsBounded_of_adelicGroupProperties soft)
  have sm := smoothedCuspFormsBounded_of_adelicGroupProperties soft
  have bb := bg K n c s.μ s.D s.hD hn hc
  obtain ⟨a, lam, sa, l0, v₀, vZ, v0, ev⟩ := ex_eig sf sm bg hn hc s t
  let A : ArchimedeanGL₄ K n → ℂ := cv (mI K n) (adj (cv (mI K n) a a)) (cv (mI K n) a a)
  have hT : T4 (mI K n) A := T4.ex sf (mI K n) sa
  have cT := hT.cc sf
  have iT := cT.1.integrable_of_hasCompactSupport (μ := mI K n) cT.2
  have gd : ∀ u, (τ.loc u).Good := fun u => loc_good hn hc s τ t u
  have ny : ∀ u, ∃ y : (τ.loc u).Y, y ≠ 0 := fun u => by
    obtain ⟨il, φ, φ0, -⟩ := bb.2.2.2.2.2.2.1 τ t u
    by_contra! h
    exact φ0 (LinearMap.ext fun y => by rw [h y, map_zero]; rfl)
  choose yy yy0 using ny
  have exJ : ∀ u (y : (τ.loc u).Y), ∃ J : Subgroup (GLv (Fin n) u), IsCompactOpenSubgroup₄ J ∧ ∀ k ∈ J, (τ.loc u).π k y = y := fun u y => by
    have o := (gd u).1 y
    obtain ⟨J, jo, jc, js⟩ := lGrp_GLv _ (o.mem_nhds (by simp))
    exact ⟨J, ⟨jo, jc⟩, fun k hk => js hk⟩
  obtain ⟨-, ⟨l, y₀, sl, ly⟩, -, -, e, e0, h⟩ := (supercuspidalCoefficients_holds K w₀ n (mv n w₀) hn).2 _ (⟨hn, gd w₀, sc⟩ : AutomorphicRepresentationsGL.SC (τ.loc w₀))
  obtain ⟨f₀l, f₀c, f₀o, -⟩ := h l y₀ sl
  have y00 : y₀ ≠ 0 := fun q => by simp [q] at ly
  let yx : ∀ u, (τ.loc u).Y := Function.update yy w₀ y₀
  have yw : yx w₀ = y₀ := Function.update_self ..
  have yx0 : ∀ u, yx u ≠ 0 := fun u => by
    by_cases q : u = w₀
    · rw [q, yw]; exact y00
    · rw [show yx u = yy u from Function.update_of_ne q ..]; exact yy0 u
  choose J Jc Jf using fun u => exJ u (yx u)
  have Jw : ∀ k ∈ J w₀, (τ.loc w₀).π k y₀ = y₀ := fun k hk => by
    have := Jf w₀ k hk
    rwa [yw] at this
  have ns : {u | ¬ (τ.loc u).Sph}.Finite := Filter.eventually_cofinite.1
    ((LocalHarmonicAnalysis.flathAll K n τ).unr.mono fun u h => h _ (bb.2.2.2.2.2.2.1 τ t u).1)
  let T : Finset (Pl K) := (insert w₀ ns.toFinset).filter (· ∉ Set.range w)
  have w0T : w₀ ∈ T := Finset.mem_filter.2 ⟨Finset.mem_insert_self _ _, h0⟩
  let i₀ : T := ⟨w₀, w0T⟩
  let W : ι ⊕ T → Pl K := Sum.elim w Subtype.val
  have hW : Function.Injective W := by
    rintro (a | a) (b | b) h
    · exact congrArg _ (hw h)
    · exact ((Finset.mem_filter.1 b.2).2 ⟨a, h⟩).elim
    · exact ((Finset.mem_filter.1 a.2).2 ⟨b, h.symm⟩).elim
    · exact congrArg _ (Subtype.ext h)
  let f' : ∀ i : T, GLv (Fin n) i.1 → ℂ := Function.update (fun i => doubleCosetIndicator₄ (J i.1) 1) i₀ (fW (τ.loc w₀) l y₀)
  have f'0 : f' i₀ = fW (τ.loc w₀) l y₀ := Function.update_self ..
  have f'1 : ∀ i, i ≠ i₀ → f' i = doubleCosetIndicator₄ (J i.1) 1 := fun i q => Function.update_of_ne q ..
  have lJ : ∀ u, IsLocallyConstantCompactSupport₂ (doubleCosetIndicator₄ (J u) 1) := fun u => SmoothConvolutionOperator.doubleCoset_locConstCompact (Jc u).1 (Jc u).2
  have lf' : ∀ i, IsLocallyConstantCompactSupport₂ (f' i) := fun i => by
    by_cases q : i = i₀
    · rw [q, f'0]; exact f₀l
    · rw [f'1 i q]; exact lJ _
  refine ⟨T, inferInstance, Subtype.val, _, f', fun i => (J (w i) : Set _), hW, hT, lf', ⟨i₀, ?_⟩,
    fun i => (Jc _).1.mem_nhds (one_mem _), fun U hU => ?_⟩
  · rw [f'0]; exact f₀c
  let Ui : ∀ i : ι ⊕ T, Subgroup (GLv (Fin n) (W i)) := fun i => match i with
    | .inl i => U i
    | .inr i => J i.1
  obtain ⟨Ua, hUa⟩ := ex_ext hW (P := fun u => Subgroup (GLv (Fin n) u)) Ui J
  let fd : ∀ i, GLv (Fin n) (W i) → ℂ := fun i => doubleCosetIndicator₄ (Ui i) 1
  have cUi : ∀ i, IsCompactOpenSubgroup₄ (Ui i) := by
    rintro (i | i)
    · exact (hU i).1
    · exact Jc i.1
  have lfd : ∀ i, IsLocallyConstantCompactSupport₂ (fd i) := fun i => SmoothConvolutionOperator.doubleCoset_locConstCompact (cUi i).1 (cUi i).2
  let S : Finset (Pl K) := Finset.univ.image W
  have mS : ∀ i, W i ∈ S := fun i => Finset.mem_image_of_mem W (Finset.mem_univ i)
  have hy : ∀ u ∈ S, ∃ y : (τ.loc u).Y, y ≠ 0 ∧ ∀ a ∈ Ua u, (τ.loc u).π a y = y := fun u hu => by
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hu
    refine ⟨yx _, yx0 _, fun a ha => ?_⟩
    rw [hUa i] at ha
    rcases i with i | i
    · exact Jf _ a ((hU i).2 ha)
    · exact Jf _ a ha
  have sph : ∀ x, x ∉ S → (τ.loc x).Sph := fun x hx => by
    by_contra q
    have m1 : x ∉ Set.range w := fun ⟨i, hi⟩ => hx (hi ▸ mS (.inl i))
    have m2 : x ∈ T := Finset.mem_filter.2 ⟨Finset.mem_insert_of_mem (ns.mem_toFinset.2 q), m1⟩
    exact hx (mS (.inr ⟨x, m2⟩))
  have Uw : Ua w₀ = J w₀ := hUa (.inr i₀)
  have wS : w₀ ∈ S := mS (.inr i₀)
  obtain ⟨y, yZ, y0, e1, e2, e3⟩ := core2 sf bg hn hc s iT t ⟨v₀, vZ, v0, ev⟩ S Ua hy sph w₀ wS f₀l (e := e) y₀ y00
    (fun a ha => Jw a (Uw ▸ ha)) (by rw [f₀o, ly, mul_one])
  obtain ⟨m₀, _⟩ : ∃ m₀ : Measure (GF K n), IsTwoSidedHaarMeasure m₀ := ⟨Measure.haar, sf.uhF _ inferInstance⟩
  let e' := eA (K := K) (n := n)
  obtain ⟨r, r0, hm⟩ := ex_prod e' s.μ (mI K n) m₀
  have : NeZero r := ⟨r0⟩
  have lΦ := lcc_Ff sf hW lfd
  have ch : Chr (FiniteProductTestFunction W fd) _ (OpenCompactProductSubgroup W Ua) := character_finiteProductTestFunction (χ := fun _ _ => 1) fun i => by
    show Chr (doubleCosetIndicator₄ (Ui i) 1) _ (Ua (W i))
    rw [hUa i]
    exact chr_dcf_one _
  have iΦ := lΦ.1.continuous.integrable_of_hasCompactSupport (μ := r • m₀) lΦ.2
  have c0 := cst_pos (m := r • m₀) lΦ.1.continuous lΦ.2 (f := FiniteProductTestFunction W fd) (by
    rw [ch.pos 1 (OpenCompactProductSubgroup W Ua).one_mem]; simp)
  have tt := integratedOperator_tensorTestFunction e' hm s.π iT iΦ
  have v := ch.val (s.π.comp (j2 e') (j2_cont e')) iΦ (y := y) fun g hg => by
    have := e3 g (fun u hu => by
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hu
      exact hg.1 i) fun x hx => hg.2 x (by
      rintro ⟨i, rfl⟩
      exact hx (mS i))
    exact this.trans (by simp)
  have R1 : s.R (ProductTestFunction₃ W A fd) y = ((cst (r • m₀) (FiniteProductTestFunction W fd) : ℂ) * lam) • y := by
    have := congrArg (fun T : s.π.E →L[ℂ] s.π.E => T y) tt
    refine this.trans ?_
    have scF : SecondCountableTopology (GF K n) := by first | exact SymplecticTransfer.glSecondCountable | infer_instance
    show Op (s.π.comp (j1 e') (j1_cont e')) (mI K n) A (Op (s.π.comp (j2 e') (j2_cont e')) (r • m₀) (FiniteProductTestFunction W fd) y) = _
    rw [v, map_smul, show Op (s.π.comp (j1 e') (j1_cont e')) (mI K n) A y = lam • y from e1, smul_smul]
  obtain ⟨Ψ, h1, -⟩ := key sf s hW (hT.cc sf) (.inr i₀) fd lfd
  have e4 : s.R (ProductTestFunction₃ W A fd) = Ψ * s.Ov w₀ (doubleCosetIndicator₄ (J w₀) 1) := by
    have := h1 _ (lfd (.inr i₀))
    rwa [update_eq_self_apply] at this
  have e5 := h1 (fW (τ.loc w₀) l y₀) f₀l
  have cm : ∀ g ∈ J w₀, ∀ u, u ∈ S → cp u (finitePlaceEmbeddingGL w₀ g).2 ∈ Ua u := fun g hg u hu => by
    by_cases q : u = w₀
    · rw [q, Glob.cp_jF_self₂, Uw]; exact hg
    · rw [Glob.cp_jF_of_ne q]; exact one_mem _
  have cm' : ∀ (g : GLv (Fin n) w₀) x, x ∉ S → cp x (finitePlaceEmbeddingGL w₀ g).2 ∈ IntegralGLSubgroup x (Fin n) := fun g x hx => by
    rw [Glob.cp_jF_of_ne fun q : x = w₀ => hx (by rw [q]; exact wS)]; exact one_mem _
  have iJ : Integrable (doubleCosetIndicator₄ (J w₀) 1) (mv n w₀) := SmoothConvolutionOperator.IsLocallyConstantCompactSupport.int (lJ w₀)
  have cc0 := (chr_dcf_one (J w₀)).val (s.π.comp (finitePlaceEmbeddingGL w₀) (LocalHarmonicAnalysis.NumberFieldFlath.continuous_finitePlaceEmbedding w₀)) iJ (y := y) fun g hg => by
    show s.π.ρ (finitePlaceEmbeddingGL w₀ g) y = (1 : ℂ) • y
    rw [one_smul]
    have := e3 (finitePlaceEmbeddingGL w₀ g).2 (cm g hg) (cm' g)
    rwa [show ((1, (finitePlaceEmbeddingGL w₀ g).2) : GA K (Fin n)) = finitePlaceEmbeddingGL w₀ g from Prod.ext (by simp [AutomorphicRepresentationsGL.Loc.finiteEmbedding_fst]) rfl] at this
  have Ψy : Ψ y ≠ 0 := fun z => by
    have q : s.R (ProductTestFunction₃ W A fd) y = 0 := by
      rw [e4]
      show Ψ (s.Ov w₀ (doubleCosetIndicator₄ (J w₀) 1) y) = 0
      rw [cc0, map_smul, z, smul_zero]
    rw [R1] at q
    have cne : (cst (r • m₀) (FiniteProductTestFunction W fd) : ℂ) ≠ 0 := by exact_mod_cast c0.ne'
    exact (smul_ne_zero (mul_ne_zero cne l0) y0) q
  refine ⟨y, yZ, ?_⟩
  have ef : fS (fun i => doubleCosetIndicator₄ (U i) 1) f' = @Function.update _ _ (fun a b => Classical.propDecidable _) fd (.inr i₀)
      (fW (τ.loc w₀) l y₀) := by
    funext i
    rcases i with i | i
    · exact (update_apply_of_ne fd (a := .inr i₀) (b := .inl i) _ Sum.inl_ne_inr).symm
    · by_cases q : i = i₀
      · rw [q]
        show f' i₀ = _
        rw [f'0]
        exact (update_apply_self fd (.inr i₀) (fW (τ.loc w₀) l y₀)).symm
      · refine Eq.trans ?_ (update_apply_of_ne fd _ fun h => q (Sum.inr_injective h)).symm
        exact f'1 i q
  have e7 : s.R (ProductTestFunction₃ W A (fS (fun i => doubleCosetIndicator₄ (U i) 1) f')) y = e • Ψ y := by
    rw [ef, e5]
    exact (congrArg Ψ e2).trans (map_smul Ψ e y)
  intro z
  exact smul_ne_zero e0 Ψy (e7.symm.trans z)
end NonSolubleDescent.ProductTestFunction
namespace NonSolubleDescent
theorem nZ : NonvanishingTestFunctionExists := ProductTestFunction.nz
theorem fact_holds : ProductFunctionOperator := ProductTestFunction.fact
end NonSolubleDescent
end
end
section
open scoped NumberField Topology Classical
open MeasureTheory Filter Matrix NumberField
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace NonSolubleDescent.TwistedOperatorSubspace
open SimpleTraceFormula SimpleTraceFormula.SpectralComparison LocalHarmonicAnalysis SymplecticTransfer EisensteinContinuation.N
open AutomorphicComparison (GLv)
open AdelicSymplecticBasics (Pl Fv)
open AutomorphicRepresentationsGL (GA finitePlaceEmbeddingGL Cusp cjE)
variable {L : Type} [Field L] [NumberField L] {n m : ℕ}
def H1 (n : ℕ) (w : Fin m → Pl L) : Subgroup (GA L (Fin n)) := ⨅ k, ((cp (w k)).comp (MonoidHom.snd _ _)).ker
theorem mem_H1 {w : Fin m → Pl L} {x : GA L (Fin n)} : x ∈ H1 n w ↔ ∀ k, cp (w k) x.2 = 1 := Subgroup.mem_iInf
theorem dec {w : Fin m → Pl L} (hw : Function.Injective w) (y : GA L (Fin n)) :
    ∃ x ∈ H1 n w, y = x * (List.ofFn fun k => finitePlaceEmbeddingGL (w k) (cp (w k) y.2)).prod := by
  refine ⟨y * ((List.ofFn fun k => finitePlaceEmbeddingGL (w k) (cp (w k) y.2)).prod)⁻¹, Subgroup.mem_iInf.2 fun k => MonoidHom.mem_ker.2 ?_,
    (inv_mul_cancel_right _ _).symm⟩
  rw [map_mul, map_inv, map_list_prod, List.map_ofFn, prod_single _ k fun i hi => by exact Soft.component_localInclusion_of_ne (hw.ne hi.symm) _]
  exact mul_inv_eq_one.2 (Soft.component_localEmbedding₂ _ _).symm
theorem factor_ne_zero_of_Tf_ne_zero {ι ι' : Type} [Fintype ι] [Fintype ι'] {w : ι → Pl L} {w' : ι' → Pl L} {A} {f : ∀ i, GLv (Fin n) (w i) → ℂ}
    {f' : ∀ i, GLv (Fin n) (w' i) → ℂ} {y} (h : ProductTestFunction₃ (Sum.elim w w') A (fS f f') y ≠ 0) (k) : f k (cp (w k) y.2) ≠ 0 :=
  Finset.prod_ne_zero_iff.1 (left_ne_zero_of_mul (right_ne_zero_of_mul h)) (.inl k) (Finset.mem_univ _)
theorem ex_s (hn : 0 < n) {c : ℝ} (hc : 0 < c) : Nonempty (L2Setting L n c) := by
  have so := soft L n
  have := so.uhA Measure.haar inferInstance
  obtain ⟨D, hD⟩ := (so.fd hn c hc Measure.haar inferInstance).1
  exact ⟨{ μ := Measure.haar, D := D, hD := hD }⟩
theorem transl (h2 : AdmissibleLeftTranslate) (h6 : SeparationAwayFromFinitePlaces) {c : ℝ} (s : L2Setting L n c) (hn : 0 < n) (hc : 0 < c) (τ : Cusp L (Fin n)) (t : Triv c τ)
    (w : Fin m → Pl L) (J : s.π.E →L[ℂ] s.π.E) (P : GA L (Fin n) → Prop)
    (geo : ∀ φ, Adm (AdelicUnipotentRadicals L n) s.hD φ → HasCompactSupport φ → (∀ y, φ y ≠ 0 → P y) → HasTr (s.R φ * J) 0)
    {φ} (a : Adm (AdelicUnipotentRadicals L n) s.hD φ) (cs : HasCompactSupport φ) (h : ∀ x ∈ H1 n w, ∀ y, φ (x * y) ≠ 0 → P y) {x} (hx : x ∈ H1 n w) :
    HasTr (s.p τ * (s.π.L x * (s.R φ * J))) 0 := by
  have so := soft L n
  refine h6 L n c s hn hc (Finset.univ.image w) _ τ t fun y hy => ?_
  have hz : y * x ∈ H1 n w := mul_mem (mem_H1.2 fun k => hy _ (Finset.mem_image_of_mem w (Finset.mem_univ k))) hx
  obtain ⟨a1, a2⟩ := h2 (GA L (Fin n)) (Gam L n c) s.μ s.D (AdelicUnipotentRadicals L n) s.hD ((so.fd hn c hc s.μ inferInstance).2 _ s.hD)
    (so.disc hn c hc) φ a cs (y * x)
  have := geo _ a1 (cs.comp_homeomorph (Homeomorph.mulLeft (y * x)⁻¹)) (h _ (inv_mem hz))
  have a3 : s.R (fun z => φ ((y * x)⁻¹ * z)) = s.π.L (y * x) * s.R φ := a2
  rwa [a3, Th.L_mul, mul_assoc, mul_assoc] at this
theorem core (h2 : AdmissibleLeftTranslate) (h6 : SeparationAwayFromFinitePlaces) (h7 : TwistedTraceAtSplitPlace) (h8 : EllipticFunctionNonzeroTrace) (h9 : NonvanishingTestFunctionExists) (h10 : ProductFunctionOperator) {c : ℝ} (s : L2Setting L n c) (hn : 0 < n) (hc : 0 < c)
    (τ : Cusp L (Fin n)) (t : Triv c τ) (w : Fin (m + 1) → Pl L) (e : ∀ k, GLv (Fin n) (w 0) ≃ₜ* GLv (Fin n) (w k))
    (hw : Function.Injective w) (e0 : ∀ a, e 0 a = a) (w₀ : Pl L) (h0 : w₀ ∉ Set.range w) (sc : AutomorphicRepresentationsGL.SCusp (τ.loc (w 0)))
    (sc' : AutomorphicRepresentationsGL.SCusp (τ.loc w₀)) (J : s.π.E ≃ₗᵢ[ℂ] s.π.E) (Jp : Commute (cl J) (s.p τ))
    (C : Fin (m + 1) → GLv (Fin n) (w 0) →* ℂ) (C0 : C 0 = 1) (cC : ∀ k, Continuous (C k))
    (CJ : ∀ k a, C (k + 1) a • (cl J * s.π.L (finitePlaceEmbeddingGL (w (k + 1)) (e (k + 1) a))) = C k a • (s.π.L (finitePlaceEmbeddingGL (w k) (e k a)) * cl J))
    (tr : ∀ φ, Adm (AdelicUnipotentRadicals L n) s.hD φ → ∃ x, HasTr (s.R φ * cl J) x)
    (geo : ∀ φ, Adm (AdelicUnipotentRadicals L n) s.hD φ → HasCompactSupport φ → (∀ y, φ y ≠ 0 →
      Ell ((List.ofFn fun k : Fin m => (e k.succ).symm (cp (w k.succ) y.2)).prod * cp (w 0) y.2)) → HasTr (s.R φ * cl J) 0) :
    False := by
  have so := soft L n
  have bg := cuspidalSpectrumComparison_of_adelicGroupProperties soft (smoothedCuspFormsBounded_of_adelicGroupProperties soft)
  have gd := Side.loc_good hn hc s τ t (w 0)
  obtain ⟨-, φ, φ0, φZ, φi⟩ := (bg L n c s.μ s.D s.hD hn hc).2.2.2.2.2.2.1 τ t (w 0)
  obtain ⟨ι', _, w', A, f', V, hW, t4, lf', ⟨i₀, cu⟩, hV, nz⟩ := h9 L n c s hn hc τ _ w w₀ t hw h0 sc'
  obtain ⟨U, f, hU, UV, lf, bf, tf, el⟩ := h8 L (w 0) n (mv n (w 0)) hn (τ.loc (w 0)) ⟨hn, gd, sc⟩
    {a | ∀ k, e k a ∈ V k ∧ C k a = 1} (Filter.eventually_all.2 fun k =>
      Filter.Eventually.and ((e k).continuous.continuousAt.preimage_mem_nhds ((map_one (e k)).symm ▸ hV k : V k ∈ 𝓝 (e k 1))) (c_one _ (cC k)))
  have CU : ∀ k, ∀ u ∈ U, C k u = 1 := fun k u hu => (UV hu k).2
  have ld : IsLocallyConstantCompactSupport₂ (doubleCosetIndicator₄ U 1) := SmoothConvolutionOperator.doubleCoset_locConstCompact hU.1 hU.2
  obtain ⟨B, B1, B2, B3⟩ := h10 L n c s hn hc (m + 1) ι' w w' A f' hW t4 lf'
  choose r hr using fun k => op_e (e k) (mv n (w 0)) (mv n (w k)) s.π (finitePlaceEmbeddingGL (w k)) (LocalHarmonicAnalysis.NumberFieldFlath.continuous_finitePlaceEmbedding (w k))
  let j : Fin (m + 1) → GLv (Fin n) (w 0) →* GA L (Fin n) := fun k => (finitePlaceEmbeddingGL (w k)).comp (e k : _ →* _)
  have hj : ∀ k, Continuous (j k) := fun k => (LocalHarmonicAnalysis.NumberFieldFlath.continuous_finitePlaceEmbedding (w k)).comp (e k).continuous
  let g : (GLv (Fin n) (w 0) → ℂ) → Fin (m + 1) → GLv (Fin n) (w 0) → ℂ := fun h => Fin.cons h fun _ => doubleCosetIndicator₄ U 1
  have lg : ∀ h, IsLocallyConstantCompactSupport₂ h → ∀ k, IsLocallyConstantCompactSupport₂ (g h k) := fun h hh k => Fin.cases hh (fun _ => ld) k
  let F : (GLv (Fin n) (w 0) → ℂ) → ∀ k, GLv (Fin n) (w k) → ℂ := fun h k y => C k ((e k).symm y) * g h k ((e k).symm y)
  have lF : ∀ h, IsLocallyConstantCompactSupport₂ h → ∀ k, IsLocallyConstantCompactSupport₂ (F h k) := fun h hh k => locallyConstantCompact_comp_equiv (e k) (locallyConstantCompact_character_mul hU (CU k) (lg h hh k))
  let T := fun h => ProductTestFunction₃ (Sum.elim w w') A (fS (F h) f')
  have aT : ∀ h, IsLocallyConstantCompactSupport₂ h → Adm (AdelicUnipotentRadicals L n) s.hD (T h) := fun h hh =>
    (side L n c s hn hc _ _ A hW t4).1 _ (fun i => Sum.rec (lF h hh) lf' i) ⟨.inr i₀, cu⟩
  let O := fun k (h : GLv (Fin n) (w 0) → ℂ) => Op (s.π.comp (j k) (hj k)) (mv n (w 0)) fun a => C k a * h a
  have RT : ∀ h, IsLocallyConstantCompactSupport₂ h → ((∏ k, r k) • B) * (O 0 h * (List.ofFn fun k : Fin m => O k.succ (doubleCosetIndicator₄ U 1)).prod) = s.R (T h) :=
    fun h hh => by
    have q : (fun k => s.Ov (w k) (F h k)) = fun k => r k • O k (g h k) :=
      funext fun k => hr k (fun a => C k a * g h k a) (locallyConstantCompact_character_mul hU (CU k) (lg h hh k))
    rw [(B3 _ (lF h hh)).2.2, q, prod_smul, List.ofFn_succ, List.prod_cons, smul_mul_assoc, mul_smul_comm]
    rfl
  have ir := ApproxIdentitySeparation.irr s hn hc t
  have := ir.1.hop
  let W := fun h => ((∏ k, r k) • B) * (O 0 h * (List.ofFn fun k : Fin m => O k.succ (doubleCosetIndicator₄ U 1)).prod) * cl J
  have WT : ∀ h, IsLocallyConstantCompactSupport₂ h → W h = s.R (T h) * cl J := fun h hh => congrArg (· * cl J) (RT h hh)
  have key : (∃ t, HasTr (W (doubleCosetIndicator₄ U 1)) t) → ∀ f, IsLocallyConstantCompactSupport₂ f → BiInv U f → trR (mv n (w 0)) (τ.loc (w 0)) f ≠ 0 →
      (∀ x ∈ H1 n w, HasTr (s.p τ * (s.π.L x * W f)) 0) → ∀ z ∈ s.Z τ, W (doubleCosetIndicator₄ U 1) z = 0 := h7 (GA L (Fin n)) (GLv (Fin n) (w 0)) (mv n (w 0)) lGrp_GLv s.π (s.Z τ) (s.p τ) (cl J) ((∏ k, r k) • B) m j hj
    (H1 n w) C (τ.loc (w 0)) φ U ir
    (fun x => ⟨Submodule.starProjection_apply_mem _ _, Submodule.sub_starProjection_mem_orthogonal _⟩)
    (fun k k' hk a b => Soft.mul_localInclusion_comm (w k') _ _ (Soft.component_localInclusion_of_ne (hw.ne hk.symm) _))
    (fun k a x hx => Soft.mul_localInclusion_comm (w k) _ _ (mem_H1.1 hx k))
    (fun x => by
      obtain ⟨x₁, hx, q⟩ := dec hw x
      refine ⟨x₁, hx, fun k => (e k).symm (cp (w k) x.2), q.trans ?_⟩
      exact congrArg (fun l => x₁ * (List.ofFn l).prod) (funext fun k => congrArg (finitePlaceEmbeddingGL (w k)) ((e k).apply_symm_apply _).symm))
    C0 CU CJ Jp ((B2 τ t).smul_left _) (fun k a => (B1 k _).smul_left _) gd (adm_gl gd) φ0 φZ
    (fun a y => (φi a y).trans (congrArg (fun b => s.π.ρ (finitePlaceEmbeddingGL (w 0) b) (φ y)) (e0 a).symm)) hU
  rw [WT _ ld] at key
  have key := key (tr _ (aT _ ld)) f lf bf tf
    (fun x hx => by
      rw [WT _ lf]
      refine transl h2 h6 s hn hc τ t w _ _ geo (aT f lf) (B3 _ (lF f lf)).2.1 (fun y hz z h => ?_) hx
      have b : ∀ k, g f k ((e k).symm (cp (w k) z.2)) ≠ 0 := fun k => by
        have q : cp (w k) (y * z).2 = cp (w k) z.2 := by
          have := mem_H1.1 hz k
          rw [Prod.snd_mul, map_mul, this, one_mul]
        have := factor_ne_zero_of_Tf_ne_zero h k
        rw [q] at this
        exact right_ne_zero_of_mul this
      have u : (List.ofFn fun k : Fin m => (e k.succ).symm (cp (w k.succ) z.2)).prod ∈ U :=
        U.list_prod_mem fun a ha => by
          obtain ⟨k, rfl⟩ := List.mem_ofFn.1 ha
          by_contra q
          exact b k.succ ((doubleCosetIndicator_one_eq_ite U _).trans (if_neg q))
      refine el _ ?_
      rw [(bf _ u _).1]
      have q : (e 0).symm (cp (w 0) z.2) = cp (w 0) z.2 := (e0 _).symm.trans ((e 0).apply_symm_apply _)
      exact q ▸ b 0)
  obtain ⟨z, zZ, z0⟩ := nz (fun k => U.map (e k : _ →* _)) fun k => ⟨co_map _ hU, by
    rintro _ ⟨a, ha, rfl⟩; exact (UV ha k).1⟩
  have eF : F (doubleCosetIndicator₄ U 1) = fun k => doubleCosetIndicator₄ (U.map (e k : _ →* _)) 1 := funext fun k => by
    rw [← char_mul_doubleCosetIndicator_map (e k) (CU k)]
    exact Fin.cases rfl (fun _ => rfl) k
  have k2 := key _ (UpperFieldFiniteness.p_mem' s τ (J.symm z))
  have k3 : cl J (s.p τ (J.symm z)) = z := (DFunLike.congr_fun Jp.eq (J.symm z)).trans
    ((congrArg (s.p τ) (J.apply_symm_apply z)).trans (UpperFieldFiniteness.p_id s zZ))
  rw [ContinuousLinearMap.mul_apply, k3] at k2
  exact z0 (eF ▸ k2)
end NonSolubleDescent.TwistedOperatorSubspace
end
end
section
open scoped NumberField Topology Classical
open MeasureTheory Filter Matrix NumberField
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace NonSolubleDescent.TwistedOperatorSubspace
open SimpleTraceFormula SimpleTraceFormula.SpectralComparison LocalHarmonicAnalysis SymplecticTransfer EisensteinContinuation.N
open AutomorphicComparison (GLv)
open AdelicSymplecticBasics (Pl Fv)
open AutomorphicRepresentationsGL (GA finitePlaceEmbeddingGL Cusp cjE)
variable {L : Type} [Field L] [NumberField L] {n m : ℕ}
theorem core2 (h1 : SimpleTwistedTraceFormula) (h2 : AdmissibleLeftTranslate) (h6 : SeparationAwayFromFinitePlaces) (h7 : TwistedTraceAtSplitPlace) (h8 : EllipticFunctionNonzeroTrace) (h9 : NonvanishingTestFunctionExists) (h10 : ProductFunctionOperator) {c : ℝ} (s : L2Setting L n c) (hn : 0 < n)
    (hc : 0 < c) (τ : Cusp L (Fin n)) (t : Triv c τ) (w : Fin (m + 1) → Pl L) (e : ∀ k, GLv (Fin n) (w 0) ≃ₜ* GLv (Fin n) (w k))
    (hw : Function.Injective w) (e0 : ∀ a, e 0 a = a) (w₀ : Pl L) (h0 : w₀ ∉ Set.range w) (sc : AutomorphicRepresentationsGL.SCusp (τ.loc (w 0)))
    (sc' : AutomorphicRepresentationsGL.SCusp (τ.loc w₀)) (σ : L ≃+* L) (M : GA L (Fin n) →* ℂ) (ml : IsAutomorphicMultiplier (Gam L n c) (AdelicUnipotentRadicals L n) M)
    (pr : ∀ x, ∏ j ∈ Finset.range (m + 1), M ((cjE σ)^[j] x) = 1)
    (ej : ∀ k a, cjE σ (finitePlaceEmbeddingGL (w k) (e k a)) = finitePlaceEmbeddingGL (w (k + 1)) (e (k + 1) a))
    (jz : ∀ J, IsTwistedIntertwiner (AdelicUnipotentRadicals L n) s.hD (cjE σ) M J → Commute (cl J) (s.p τ))
    (geo : ∀ φ, Continuous φ → HasCompactSupport φ → (∀ y, φ y ≠ 0 →
      Ell ((List.ofFn fun k : Fin m => (e k.succ).symm (cp (w k.succ) y.2)).prod * cp (w 0) y.2)) →
      ∫ x in s.D, M x * AutomorphicKernel (Gam L n c) φ (cjE σ x) x ∂s.μ = 0) : False := by
  have so := soft L n
  obtain ⟨J, hJ, tJ⟩ := h1 (GA L (Fin n)) (Gam L n c) s.μ s.D (AdelicUnipotentRadicals L n) s.hD ((so.fd hn c hc s.μ inferInstance).2 _ s.hD)
    (so.disc hn c hc) (cjE σ) M (so.aut hn c hc s.μ inferInstance σ) ml
  let j : Fin (m + 1) → GLv (Fin n) (w 0) →* GA L (Fin n) := fun k => (finitePlaceEmbeddingGL (w k)).comp (e k : _ →* _)
  have hj : ∀ k, Continuous (j k) := fun k => (LocalHarmonicAnalysis.NumberFieldFlath.continuous_finitePlaceEmbedding (w k)).comp (e k).continuous
  have ej' : ∀ k a, cjE σ (j k a) = j (k + 1) a := fun k a => ej k a
  obtain ⟨C, C0, cC, CS⟩ := ex_c (cjE (ι := Fin n) σ) M j ml.cont hj ej' pr
  refine core h2 h6 h7 h8 h9 h10 s hn hc τ t w e hw e0 w₀ h0 sc sc' J (jz J hJ) C C0 cC (fun k a => ?_)
    (fun φ a => ⟨_, tr_swap J (tJ φ a)⟩) fun φ a cs el => tr_swap J ?_
  · have q : ∀ x y, cjE σ x = y → M x • (cl J * s.π.L y) = s.π.L x * cl J := fun x y h =>
      ContinuousLinearMap.ext fun v => h ▸ hJ.int x v
    exact (congrArg (· • _) (CS k a)).trans ((mul_smul _ _ _).trans (congrArg (C k a • ·) (q _ _ (ej k a))))
  · have := tJ φ a
    rwa [geo φ a.cont cs el] at this
end NonSolubleDescent.TwistedOperatorSubspace
namespace NonSolubleDescent
open SimpleTraceFormula SimpleTraceFormula.SpectralComparison LocalHarmonicAnalysis SymplecticTransfer EisensteinContinuation.N TwistedOperatorSubspace
open AutomorphicRepresentationsGL (GA finitePlaceEmbeddingGL Cusp cjE)
theorem TwistedOperatorSubspace.mid (h1 : SimpleTwistedTraceFormula) (h2 : AdmissibleLeftTranslate) (h3 : GeometricSideVanishes) (h4 : DeterminantMultiplierProperties) (h5 : IntertwinerPreservesCuspSpace) (h6 : SeparationAwayFromFinitePlaces) (h7 : TwistedTraceAtSplitPlace) (h8 : EllipticFunctionNonzeroTrace) (h9 : NonvanishingTestFunctionExists) (h10 : ProductFunctionOperator)
    (h11 : PlacesOverSplitPlace) {K L : CharactersWithLocalConditions.Fld} [NumberField K] [NumberField L] {m : ℕ} {sg σ} {κ : AutomorphicRepresentationsGL.Hecke L} (cy : IsCyclicPrimeDegree K L (m + 1) sg σ)
    (uh : BaseChangeAndInduction.UH κ) (nm : HasTrivialNorm σ (m + 1) κ) (h : K ≤ L) {n : ℕ} (hn : 0 < n) (τ : Cusp L (Fin n)) (w₁ w₀ : AutomorphicTensorProduct.Pl L)
    (un : τ.Unitary) (ej : τ.cj σ = τ.tw κ) (ns : AutomorphicTensorProduct.below σ.toRingHom w₁ ≠ w₁) (ne : AutomorphicTensorProduct.und h w₀ ≠ AutomorphicTensorProduct.und h w₁)
    (sc : AutomorphicRepresentationsGL.SCusp (τ.loc w₁)) (sc' : AutomorphicRepresentationsGL.SCusp (τ.loc w₀)) (hne : Hne σ κ) : False := by
  obtain ⟨c, hc, t⟩ := BaseChangeLocalConclusion.exists_triv un one_pos
  rw [one_mul] at t
  obtain ⟨s⟩ := ex_s (L := L) hn hc
  obtain ⟨w, e, w0, hw, uw, e0, ej', -, nr⟩ := h11 K L m sg σ h n w₁ cy ns
  rw [← w0] at sc
  obtain ⟨-, ml, pr, -⟩ := (h4 K L _ sg σ κ cy uh nm).2 n c hn hc
  exact core2 h1 h2 h6 h7 h8 h9 h10 s hn hc τ t w e hw e0 w₀ (fun ⟨k, q⟩ => ne (q ▸ uw k)) sc sc' σ (mK n κ) ml pr ej'
    (fun J hJ => h5 K L _ sg σ κ cy uh nm n c s τ J hn hc t ej hJ)
    fun φ a cs el => h3 K L _ sg σ κ cy uh nm hne n c s (w 0) φ hn hc a cs fun y hy => by rw [nr y]; exact el y hy
theorem twistedTraceFormulaCriterion_of_inputs (h1 : SimpleTwistedTraceFormula) (h2 : AdmissibleLeftTranslate) (h3 : GeometricSideVanishes) (h4 : DeterminantMultiplierProperties) (h5 : IntertwinerPreservesCuspSpace) (h6 : SeparationAwayFromFinitePlaces) (h7 : TwistedTraceAtSplitPlace) (h8 : EllipticFunctionNonzeroTrace) (h9 : NonvanishingTestFunctionExists) (h10 : ProductFunctionOperator)
    (h11 : PlacesOverSplitPlace) : TwistedTraceFormulaCriterion := by
  intro K L _ _ p sg σ κ cy uh nm h π w₁ w₀ un ej ns ne sc sc' hne
  obtain ⟨m, rfl⟩ : ∃ m, p = m + 1 := ⟨p - 1, by have := cy.2.1.pos; omega⟩
  exact mid h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 cy uh nm h π.2 π.f w₁ w₀ un ej ns ne sc sc' hne
end NonSolubleDescent
end
end
section
namespace NonSolubleDescent
namespace C
open B
theorem tf : TwistedTraceFormulaCriterion := twistedTraceFormulaCriterion_of_inputs simpleTwistedTraceFormula_holds admissibleLeftTranslate_holds (geometricSideVanishes_of_inputs gV gA1 (gT (rT (WeilDeligneTheory.chebotarev ClassFieldsTheory.chebotarev_holds₂)) determinantMultiplierProperties_holds) determinantMultiplierProperties_holds) determinantMultiplierProperties_holds (intertwinerPreservesCuspSpace_of_determinantMultiplier determinantMultiplierProperties_holds)
  (separationAwayFromFinitePlaces_of_smo (SimpleTraceFormula.strongMultiplicityOne_of_isobaric₄ I.smo I.glob)) (sPX tz bur) (ell BaseChangeAndInduction.Main.localJacquetLanglandsTransfer_holds exD) nZ fact_holds pLC
theorem eD : NumberFieldDescent := numberFieldDescent_holds (desc tf) bM bP formsTransferToModel_holds (fsC fl) fsA fsR au
theorem eF : NumberFieldFibres := numberFieldFibres_holds fib (fibB fsA fsR fl au) bM bP formsTransferToModel_holds (fsT fl) (fsC fl) (fsN fi) fsA fsR au fl
theorem eT : EndT := endT bM bP formsTransferToModel_holds (fsC fl) fsA fsR au ag fib fl
theorem fc : FrC := frC bM formsTransferToModel_holds (fsT fl) (fsC fl)
end C
theorem main : NonSolubleDescentTheorem := fun F L _ _ _ _ _ _ h => ⟨C.eD F L h, C.eT F L h, C.eF F L h⟩
theorem nonSolubleDescent_theorem_holds : GaloisDescentGLN.Theorem := fun F L _ _ _ _ _ _ h => ⟨bl1 C.eD C.fc F L h,
  bl2 C.eF C.fc (complementExponentsVanish_holds bM bP formsTransferToModel_holds B.O.bcW (AutomorphicTensorProduct.strongMultiplicityOneNonunitary_holds B.I) fl B.au) irreducibleIsoOfCharacterEq_holds F L h, bl3 C.eT C.fc F L h⟩
end NonSolubleDescent
end
