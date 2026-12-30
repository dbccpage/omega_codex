import Gln.ArtinConjecture.GaloisFields.Statements.SpectralTheory.SpectralComparison
import Gln.Functoriality.SmallRank.PadicGroups.JacquetExponents.PolynomialRoots
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.TwistConjugateDual.DualParameters
set_option autoImplicit false
set_option linter.unusedVariables false
open NumberField Filter Complex
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.EigenfunctionCuspidalSupport
open ArtinGalois.Aut ArtinGalois.Pair ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.AdelicMeasuresSpectralDensities
def CuspidalSupportLocal : Prop := ArtinGalois.BaseChangeLemmaOfInputs.In → SatakeG → ∀ (K : CharactersWithLocalConditions.Fld) [NumberField K] (n : ℕ) (S : Finset (RamanujanSelberg.Pl K))
  (t : RamanujanSelberg.Pl K → Fin n → ℂ) (V : Submodule ℂ (UnitaryConverseTheorem.GLAdeles K n → ℂ)) (l : UnitaryConverseTheorem.Lev n) (ρ : ∀ i, AutomorphicRepresentationsGL.Cusp K (Fin (l.m i)))
  (R : UnitaryConverseTheorem.LeviCuspRealisation l ρ) H (s : Fin l.β.r → ℂ), 1 ≤ n → (∀ v i, t v i ≠ 0) → IsModerateGrowthHeckeModule S t V → IsEquivariantMapToSections V R.B H → TwistedTraceFormula.S.BlockCoefficientsGelfandEigenvalues l R →
  (∀ φ ∈ V, ∀ x g, H φ (UnitaryConverseTheorem.B.SplitCentreHom K l (.ofAdd x) * g) = exp (∑ i, s i * x i) • H φ g) →
  ∃ z : Fin l.β.r → ℂ, ∀ v ∉ S, (∀ i, ((ρ i).loc v).Sph) ∧
    Finset.univ.val.map (t v) = ∑ i, (RamanujanSelberg.satR (ρ i) v).map fun a => a * (RamanujanSelberg.q v : ℂ) ^ (-z i)
def DetTwistSatakeParameters : Prop := ∀ (F : Type) [Field F] [NumberField F] (n : ℕ) (φ : RamanujanSelberg.G F n → ℂ) (y : ℝ), RamanujanSelberg.IsCuspForm φ →
  ∃ φ' : RamanujanSelberg.G F n → ℂ, RamanujanSelberg.IsCuspForm φ' ∧ ∀ v a, RamanujanSelberg.Sat v φ a → RamanujanSelberg.Sat v φ' (a.map fun b => b * (RamanujanSelberg.q v : ℂ) ^ ((y : ℂ) * I))
theorem cpow_split (q : ℝ) (hq : 0 < q) (c z : ℂ) :
    (c * (q : ℂ) ^ (-z))⁻¹ = (c * (q : ℂ) ^ (((-z.im : ℝ) : ℂ) * I))⁻¹ * ((q ^ (-(-z.re)) : ℝ) : ℂ) := by
  have hq0 : (q : ℂ) ≠ 0 := by exact_mod_cast hq.ne'
  have h1 : (q : ℂ) ^ z = (q : ℂ) ^ ((z.im : ℂ) * I) * ((q ^ z.re : ℝ) : ℂ) := by
    rw [Complex.ofReal_cpow hq.le, ← Complex.cpow_add _ _ hq0]
    congr 1
    rw [add_comm]; exact (Complex.re_add_im z).symm
  rw [neg_neg, mul_inv, Complex.cpow_neg, inv_inv, mul_inv, h1, Complex.ofReal_neg, neg_mul, Complex.cpow_neg, inv_inv,
    mul_assoc]

theorem multiset_map_finset_sum₁₃ {ι : Type} (s : Finset ι) (f : ℂ → ℂ) (m : ι → Multiset ℂ) :
    (∑ i ∈ s, m i).map f = ∑ i ∈ s, (m i).map f :=
  map_sum (Multiset.mapAddMonoidHom f) m s

theorem af1_of (hL : CuspidalSupportLocal) (hT : DetTwistSatakeParameters) : ArtinGalois.BaseChangeLemmaOfInputs.AutomorphicFormReductionOne := by
  unfold ArtinGalois.BaseChangeLemmaOfInputs.AutomorphicFormReductionOne
  intro hIn hFO hSat hMod hAFa hAFb k _ _ r Z hr Sg x f hG hE hf0
  obtain ⟨e, he⟩ := RamanujanSelberg.exists_adelicModelComparison k r
  obtain ⟨t, V, ht0, htx, hfV, hU, -, -⟩ := hMod k r Z hr Sg x f e he hG hE hf0
  obtain ⟨l, ρ, R, H, hH, hInfB⟩ := hAFa k r Sg t _ hr hU
  obtain ⟨s, H', hH', hexp⟩ := hAFb k r Sg t _ l ρ R H hr ht0 hU hH
  obtain ⟨z, hz⟩ := hL hIn hSat k r Sg t _ l ρ R H' s hr ht0 hU hH' hInfB hexp
  have hm : ∀ i, 0 < l.m i := fun i => by
    obtain ⟨a, ha⟩ := l.β.surj i
    exact (l.e i ⟨a, ha⟩).pos
  let π : Fin l.β.r → AutomorphicRepresentationsGL.UC k := fun i => ⟨⟨l.m i, ρ i⟩, hm i, ⟨0, Complex.zero_re, R.cen i⟩⟩
  choose fF hfn hfS hfI using fun i => RamanujanSelberg.up k (π i)
  choose g hgc hgS using fun i => hT k (fF i).n (fF i).φ (-(z i).im) (fF i).cusp
  let S : RamanujanSelberg.RealIsobaricSum k := ⟨l.β.r, fun i => ⟨(fF i).n, (fF i).pos, ArtinGaloisProofs.F8B_tw.du (g i), ArtinGaloisProofs.F8B_tw.isCuspForm_dualForm (hgc i)⟩,
    fun i => -(z i).re⟩
  have hsat : ∀ v ∉ Sg, ∀ i, RamanujanSelberg.Sat v (S.f i).φ
      (((RamanujanSelberg.satR (ρ i) v).map fun b => b * (RamanujanSelberg.q v : ℂ) ^ (((-(z i).im : ℝ) : ℂ) * I)).map (·⁻¹)) := fun v hv i =>
    ArtinGaloisProofs.F8B_tw.satake_dualForm (hgS i v _ (hfS i v ((hz v hv).1 i)))
  have hev : ∀ᶠ v in cofinite, v ∉ Sg := Sg.finite_toSet.compl_mem_cofinite
  have hrank : ∑ i, l.m i = r := by
    have h1 : ∀ i, l.m i = Fintype.card (l.β.B i) := fun i => by
      rw [Fintype.card_congr (l.e i).toEquiv, Fintype.card_fin]
    rw [Finset.sum_congr rfl fun i _ => h1 i, ← Fintype.card_sigma, Fintype.card_congr (Equiv.sigmaFiberEquiv l.β.blk),
      Fintype.card_fin]
  refine ⟨S, fun i => hev.mono fun v hv => ⟨_, hsat v hv i⟩, ?_, fun v hv => ?_⟩
  · show ∑ i, (fF i).n = r
    exact (Finset.sum_congr rfl fun i _ => hfn i).trans hrank
  refine ⟨_, ⟨_, fun i => ⟨(S.f i).φ, Submodule.subset_span ⟨hev.mono fun w hw => ⟨_, hsat w hw i⟩, (S.f i).cusp,
    Eventually.of_forall fun _ _ h => h⟩, (S.f i).cusp.ne, hsat v hv i⟩, rfl⟩, fun m => ?_⟩
  have hq : 0 < RamanujanSelberg.q v := by
    unfold RamanujanSelberg.q; exact_mod_cast Nat.pos_of_ne_zero (Ideal.absNorm_ne_zero_of_nonZeroDivisors ⟨_, mem_nonZeroDivisors_of_ne_zero v.ne_bot⟩)
  have ha : (∑ i, (((RamanujanSelberg.satR (ρ i) v).map fun b => b * (RamanujanSelberg.q v : ℂ) ^ (((-(z i).im : ℝ) : ℂ) * I)).map (·⁻¹)).map
      (· * ((RamanujanSelberg.q v ^ (-S.x i) : ℝ) : ℂ))) = (Finset.univ.val.map (t v)).map (·⁻¹) := by
    rw [(hz v hv).2, multiset_map_finset_sum₁₃]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [Multiset.map_map, Function.comp_def]
    exact Multiset.map_congr rfl fun c _ => (cpow_split _ hq c (z i)).symm
  rw [ha, htx v hv m]
  simp only [ps, Multiset.map_map, Function.comp_def]
  rfl
end ArtinGaloisProofs.EigenfunctionCuspidalSupport
