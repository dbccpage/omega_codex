import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.SolubleFields.ConverseSteps
import Gln.AutomorphicForms.GeneralLinear.EveryPlace.Assembly
import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.SolubleFields.SphericalProduct
import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.SolubleFields.Gauge
import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.SolubleFields.SeriesEquality
import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.SolubleFields.TranslationInvariance
import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.LanglandsLemma.LanglandsLemma
import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.PotentialAutomorphy.Basic

open NumberField Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate
noncomputable section
namespace GeneralLinearForms.OneLevel
open GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.EigenvectorFromZeros GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanParameters
open GeneralLinearForms.SatakeSystemBackground (Sys eulerFactorPolynomial ten Par qs)
open GeneralLinearForms.Arcs (FarRight)
open GeneralLinearForms.ArchimedeanConverse (IsSphericalWhittakerOff DD GluingInvariances ub Ety)

namespace Converse
open Main.Top GeneralLinearForms.AdelicAnalysis
open scoped Topology Matrix.Norms.Operator
variable {k : Type} [Field k] [NumberField k] {n : ℕ}

theorem archComponent_eq_one_of_near₂ {S M} {z : G k n} (hz : Near S 0 M z) : glInfiniteComponent z = 1 := Units.ext (sub_eq_zero.1 (norm_le_zero_iff.1 hz.1))

theorem lev_tr (C1 : AdelicGLComponentProperties k n) {W : G k n → ℂ} (hW : Lev Set.univ 1 W) (y : G k n) : ∃ M, IsModulus₂ Set.univ M ∧ Lev Set.univ M fun g => W (g * y) := by
  have hV : {x : G k n | Near Set.univ 1 1 x} ∈ 𝓝 (1 : G k n) := C1.opn 1 1 one_pos
  have hc : Continuous fun u : G k n => y⁻¹ * u * y := (continuous_const.mul continuous_id).mul continuous_const
  have hU : {u : G k n | Near Set.univ 1 1 (y⁻¹ * u * y)} ∈ 𝓝 (1 : G k n) :=
    (hc.continuousAt (x := 1)).preimage_mem_nhds (t := {x : G k n | Near Set.univ 1 1 x}) (by simpa using hV)
  obtain ⟨ε, M, hε, hM, hN⟩ := C1.nhd' _ hU
  refine ⟨M, hM, fun z g hz => ?_⟩
  have hx : Near Set.univ 1 1 (y⁻¹ * z * y) := hN z ⟨hz.1.trans hε.le, hz.2⟩
  have hz1 := archComponent_eq_one_of_near₂ hz
  have hg : glInfiniteComponent (y⁻¹ * z * y) = 1 := by rw [map_mul, map_mul, map_inv, hz1]; simp
  show W (g * z * y) = W (g * y)
  rw [show g * z * y = g * y * (y⁻¹ * z * y) by group]
  exact hW _ _ ⟨by rw [hg]; simp, hx.2⟩

theorem hecke_sum (v : Pl k) (t : GL (Fin n) (v.adicCompletion k)) : ∃ s : Finset (_ ⧸ KO v n), ∀ (φ : G k n → ℂ) g,
    hecke v t φ g = ∑ h ∈ s, φ (g * finitePlaceEmbedding v h.out) :=
  ⟨_, fun _ _ => finsum_mem_eq_finite_toFinset_sum _ (s_EigenvectorFromZeros_doubleCosetFiniteUnion k v n t)⟩

theorem sat_mul (C1 : AdelicGLComponentProperties k n) {v : Pl k} {sh P : G k n → ℂ} {a : Multiset ℂ} (h : Sat v sh a) (hP : ∀ g g', glInfiniteComponent g = glInfiniteComponent g' → P g = P g') :
    Sat v (fun g => P g * sh g) a := by
  have e : ∀ g y, P (g * finitePlaceEmbedding v y) = P g := fun g y => hP _ _ (by rw [map_mul, (C1.jF v y).1, mul_one])
  refine ⟨h.1, fun κ hκ g => by beta_reduce; rw [e, h.2.1 κ hκ], fun ϖ hϖ i hi g => ?_⟩
  obtain ⟨s, hs⟩ := hecke_sum v (blockScalarDiagonal i ϖ : GL (Fin n) _)
  have := h.2.2 ϖ hϖ i hi g
  rw [hs] at this ⊢
  simp only [e]
  rw [← Finset.mul_sum, this]; ring

theorem satake_preserved_off_finset [AdeleTopologyProperties k] (C1 : AdelicGLComponentProperties k n) {T : Finset (Pl k)} {𝒲 Θ} (H : GodementJacquet.Ph T 𝒲 Θ) {v : Pl k} (hv : v ∉ T) {W : G k n → ℂ} (hW : W ∈ 𝒲)
    {a : Multiset ℂ} (h : Sat v W a) : Sat v (Θ W) a := by
  have rt := fun y => H.rt W (finitePlaceEmbedding v y) (fun u hu => (C1.jF v y).2.2 u fun e => hv (e ▸ hu)) hW
  refine ⟨h.1, fun κ hκ g => ?_, fun ϖ hϖ i hi g => ?_⟩
  · have := congrFun (rt κ).2 g
    rw [funext (h.2.1 κ hκ)] at this
    exact this.symm
  · obtain ⟨s, hs⟩ := hecke_sum v (blockScalarDiagonal i ϖ : GL (Fin n) _)
    set l : ℂ := √(q v) ^ (i * (n - i)) * a.esymm i
    have h1 := H.lin _ s (fun _ => 1) (fun x g => W (g * finitePlaceEmbedding v x.out)) fun x _ => (rt _).1
    have h2 := H.lin Unit Finset.univ (fun _ => l) (fun _ => W) fun _ _ => hW
    have h3 : (∑ x ∈ s, (1 : ℂ) • fun g => W (g * finitePlaceEmbedding v x.out)) = ∑ _x : Unit, l • W := by
      funext g
      have := h.2.2 ϖ hϖ i hi g
      rw [hs] at this
      simpa using this
    rw [h3, h2] at h1
    have := congrFun h1 g
    rw [hs]
    simpa [fun y => (rt y).2] using this.symm

end Converse

open Converse Main.Top GeneralLinearForms.Proofs₂.GaugeEstimatesMain in
theorem s_converse {k : Type} [Field k] [NumberField k] [IsTotallyComplex k] [AdeleTopologyProperties k] {r : ℕ} {E : Setting k} (D : Data E r) : St_converse D := by
  intro hD
  have hB := s_converseTheoremPreliminaries_St_base
  have C1 := hB.cmp k (r + 1)
  obtain ⟨a, a', hE, h1, ht⟩ := s_equal D hD
  obtain ⟨sh, hs⟩ := s_spherical D
  choose f hf hne using fun w => s_ArchimedeanParameters_St_nz2 ℂ E.μ E.dual (r + 1) 1 (D.β w) one_ne_zero
  have hW : D.W sh f ∈ D.family := ⟨sh, f, hs, hf, rfl⟩
  obtain ⟨-, -, ⟨e, he⟩, hT, -⟩ := s_gauge D _ hW
  have hP : ∀ g g' : G k (r + 1), glInfiniteComponent g = glInfiniteComponent g' →
      ∏ w, Wf E.μ 1 (D.β w) (f w) (gA E.A w g) = ∏ w, Wf E.μ 1 (D.β w) (f w) (gA E.A w g') := fun g g' h =>
    Finset.prod_congr rfl fun w _ => by rw [Gauge.gA_congr_of_ginf_eq E.A w h]
  have hL : Lev Set.univ 1 (D.W sh f) := fun z g hz => by
    have hz1 : glInfiniteComponent z = 1 := Converse.archComponent_eq_one_of_near₂ hz
    unfold Data.W
    rw [sh_lev C1 hs _ _ hz, hP (g * z) g (by rw [map_mul, hz1, mul_one])]
  have hG : Good D.S (· ∈ translates (D.W sh f)) := by
    rintro _ ⟨y, rfl⟩
    exact ⟨(hT _ ⟨y, rfl⟩).1, (hT _ ⟨y, rfl⟩).2, ⟨e, fun z g => by beta_reduce; rw [mul_assoc]; exact he z _⟩,
      fun y' => ⟨y' * y, by simp only [mul_assoc]⟩⟩
  have hF : GodementJacquet.WeightedInvariantFamily D.S a (translates (D.W sh f)) := by
    refine ⟨⟨hE.1, by rw [h1]; exact one_ne_zero⟩, s_invariant D a a' hE ht _ hW, fun W' hW' => ?_⟩
    obtain ⟨u1, u2⟩ := uwG hB s_converseTheoremPreliminaries_St_fam converseParameterLists_gw_holds s_converseTheoremPreliminaries_St_iwE
      unipotentCosetSumMajorant_holds hG hW' hE.1
    obtain ⟨g1, g2, -, g4⟩ := hG W' hW'
    refine ⟨g2, g1.1, g4, ?_, u1, u2⟩
    obtain ⟨y, rfl⟩ := hW'
    exact lev_tr C1 hL y
  obtain ⟨Θ, H⟩ := godement_jacquet_aux_five k D.S r a _ hF
  have hm : D.W sh f ∈ translates (D.W sh f) := ⟨1, by simp only [mul_one]⟩
  obtain ⟨⟨ρ, hρ⟩, hI, h0⟩ := H.aut _ hm
  have hW0 : D.W sh f ≠ 0 := fun h => by
    have := congrFun h 1
    simp only [Data.W, map_one, hs.one, mul_one, Pi.zero_apply] at this
    exact Finset.prod_ne_zero_iff.2 (fun w _ => hne w) this
  obtain ⟨Y, hY⟩ := Steinberg.s_langlands k (r + 1) D.b ⟨_, ρ, D.S, h0 hW0, hρ, hI, fun v hv => satake_preserved_off_finset C1 H hv hm (sat_mul C1 (hs.sat v hv).1 hP)⟩
  exact (Descent.was k).ofI (Descent.fl k) Y _ hY
    (((Descent.degs k).inf.and_eventually D.S.eventually_cofinite_notMem).mono fun v h => (D.circ v h.2).2)

end GeneralLinearForms.OneLevel
