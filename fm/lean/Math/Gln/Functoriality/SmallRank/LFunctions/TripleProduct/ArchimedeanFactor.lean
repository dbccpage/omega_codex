import Gln.Functoriality.SmallRank.TraceFormula.GL2BaseChangeSpectral.Statement
import Gln.Functoriality.SmallRank.LFunctions.SolubleConverseTheorem.NiceFamilies
import Gln.Functoriality.SmallRank.AutomorphicForms.SolubleTransfers.GroupRingCancellation
import Gln.Functoriality.SmallRank.AutomorphicForms.CyclicBaseChange.Statement
import Gln.Functoriality.SmallRank.AutomorphicForms.RamanujanInfinitePlaces.TwistParameters
import Gln.Functoriality.SmallRank.AutomorphicForms.BaseChangeGL1.LocalCharacters
import Gln.Functoriality.SmallRank.AutomorphicForms.TensorProduct.WeakProductRanks
open NumberField Filter Topology
open scoped Classical
set_option linter.unusedVariables false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace CyclicBaseChange.E.S.TripleLFunctionLocal
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement BaseChangeAndInduction AutomorphicTensorProduct
variable {k : Fld} [NumberField k]
theorem infinityType_eq_of_complex_parameter {n : ℕ} (π : Cusp k (Fin n)) (w : CP k) : π.inf w.1.embedding = pz (π.parC w) ∧ π.inf (conjugation₂ w.1.embedding) = antiholomorphicExponents (π.parC w) := by
  refine ⟨by rw [BaseChangeAndInduction.Ar.infChar_eq_pPart_param, embeddingParam_eq_embeddingCases, embeddingCases_complex], ?_⟩
  rw [BaseChangeAndInduction.Ar.infChar_eq_pPart_param, embeddingParam_eq_embeddingCases, embeddingCases_conj, pz, antiholomorphicExponents, Multiset.map_map]
  refine Multiset.map_congr rfl fun a _ => ?_
  simp only [Function.comp, Int.cast_neg]
  ring
theorem archimedean_parameters_eq_add_shifts [IsTotallyComplex k] (ms : RankinSelbergTheory.ArchimedeanComponentProperty) (pq : CyclicBaseChange.C.SmallParametersDetermined) (tc : SolubleTowers.InfCharTensorTotallyComplex) {π σ : CF k} {B : Isob k} (uπ : π.f.Unitary) (uσ : σ.f.Unitary)
    (uB : AutomorphicTensorProduct.Unit B) (W : IsWeakTensorProduct₂ {π} {σ} B) {e u l y} (i : RankinSelbergTheory.Ind σ.f e u l y) (hy : ∀ w a, (y w a).re = 0) (w : CP k) {l₀ l₁ : ℤ} {t₀ t₁ : ℝ}
    (p : π.f.parC w = {(l₀, (t₀ * Complex.I : ℂ)), (l₁, (t₁ * Complex.I : ℂ))}) :
    TotallyRealFunctoriality.coI B w = (Finset.univ.val.map fun a => (l w a + l₀, y w a + t₀ * Complex.I)) +
      Finset.univ.val.map fun a => (l w a + l₁, y w a + t₁ * Complex.I) := by
  have T := tc k {π} {σ} B (fun _ m => Multiset.mem_singleton.1 m ▸ uπ) (fun _ m => Multiset.mem_singleton.1 m ▸ uσ) uB W
  obtain ⟨s1, s2⟩ := SolubleTowers.Cv.CvG.inf_ind i w
  refine pq.1 _ _ (fun x m => ?_) ?_ ?_
  · rcases Multiset.mem_add.1 m with m | m
    · obtain ⟨ρ, mρ, m⟩ := Multiset.mem_bind.1 m
      exact (ms k _ ρ.f ρ.2 (uB ρ mρ)).2 w _ ((LocalHarmonicAnalysis.parC_jC_iff_eq _ _ _).2 rfl) x m
    · rcases Multiset.mem_add.1 m with m | m <;> obtain ⟨a, -, rfl⟩ := Multiset.mem_map.1 m <;> simp [hy]
  · have : pz (TotallyRealFunctoriality.coI B w) = isobaricInfinitesimalCharacter B w.1.embedding := by
      rw [pz, TotallyRealFunctoriality.coI, Multiset.map_bind]
      exact Multiset.bind_congr fun ρ _ => (infinityType_eq_of_complex_parameter ρ.f w).1.symm
    rw [this, T, isobaricInfinitesimalCharacter, isobaricInfinitesimalCharacter, Multiset.singleton_bind, Multiset.singleton_bind, (infinityType_eq_of_complex_parameter π.f w).1, s1, p]
    simp only [pz, TotallyRealFunctoriality.InductionCentralCharacter.pE, Multiset.insert_eq_cons, Multiset.map_cons, Multiset.map_singleton, Multiset.cons_bind,
      Multiset.singleton_bind, Multiset.map_add, Multiset.map_map, Function.comp_def]
    congr 1 <;> exact Multiset.map_congr rfl fun a _ => by push_cast; ring
  · have : antiholomorphicExponents (TotallyRealFunctoriality.coI B w) = isobaricInfinitesimalCharacter B (conjugation₂ w.1.embedding) := by
      rw [antiholomorphicExponents, TotallyRealFunctoriality.coI, Multiset.map_bind]
      exact Multiset.bind_congr fun ρ _ => (infinityType_eq_of_complex_parameter ρ.f w).2.symm
    rw [this, T, isobaricInfinitesimalCharacter, isobaricInfinitesimalCharacter, Multiset.singleton_bind, Multiset.singleton_bind, (infinityType_eq_of_complex_parameter π.f w).2, s2, p]
    simp only [antiholomorphicExponents, TotallyRealFunctoriality.InductionCentralCharacter.parametersMinusHalfWeight, Multiset.insert_eq_cons, Multiset.map_cons, Multiset.map_singleton, Multiset.cons_bind,
      Multiset.singleton_bind, Multiset.map_add, Multiset.map_map, Function.comp_def]
    congr 1 <;> exact Multiset.map_congr rfl fun a _ => by push_cast; ring
theorem monomialEquality_arch_gamma_ratio [IsTotallyComplex k] (M : TotallyRealFunctoriality.MbX) (ρ : CF k) {n : ℕ} (hn : 0 < n) {τ : Cusp k (Fin n)} (uρ : ρ.f.Unitary) (uτ : τ.Unitary)
    {e u l y} (i : RankinSelbergTheory.Ind τ e u l y) {a b} (g : RankinSelbergTheory.Gam ρ.f τ a b) :
    MeromorphicEq (fun s => a s / b s) fun s => ∏ w, ((ρ.f.parC w).map fun x => ∏ j, gC (x.1 + l w j) (x.2 + y w j) s).prod := by
  obtain ⟨l₁, z₁, i₁, p⟩ := CyclicBaseChange.TateFactorOrders.exists_induced_complexParam ρ.f
  have := AutomorphicTensorProduct.Sl.empty_case (k := k)
  refine MeromorphicEq.trans (M k _ _ ρ.f τ _ _ _ _ _ _ _ _ a b ρ.2 hn uρ uτ i₁ i g) (MeromorphicEq.of_eq fun s => ?_)
  rw [TotallyRealFunctoriality.gP, Finset.univ_eq_empty, Finset.prod_empty, one_mul]
  refine Finset.prod_congr rfl fun w _ => ?_
  rw [p, Multiset.map_map]
  rfl
theorem arch [IsTotallyComplex k] (M : TotallyRealFunctoriality.MbX) {B : Isob k} (uB : AutomorphicTensorProduct.Unit B) {n : ℕ} (hn : 0 < n) {τ : Cusp k (Fin n)} (uτ : τ.Unitary)
    {e u l' y'} (i : RankinSelbergTheory.Ind τ e u l' y') {a b : CF k → ℂ → ℂ} (g : ∀ ρ ∈ B, RankinSelbergTheory.Gam ρ.f τ (a ρ) (b ρ)) {l : CP k → Fin n → ℤ}
    {y : CP k → Fin n → ℂ} {l₀ l₁ : CP k → ℤ} {t₀ t₁ : CP k → ℝ}
    (h : ∀ w, TotallyRealFunctoriality.coI B w = (Finset.univ.val.map fun a => (l w a + l₀ w, y w a + t₀ w * Complex.I)) +
      Finset.univ.val.map fun a => (l w a + l₁ w, y w a + t₁ w * Complex.I)) :
    MeromorphicEq (fun s => (B.map fun ρ => a ρ s / b ρ s).prod) fun s => gI l l' y y' l₀ t₀ s * gI l l' y y' l₁ t₁ s := by
  refine (MeromorphicEq.mprod B fun ρ m => monomialEquality_arch_gamma_ratio M ρ hn (uB ρ m) uτ i (g ρ m)).trans (MeromorphicEq.of_eq fun s => ?_)
  rw [Multiset.prod_map_prod, gI, gI, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun w _ => ?_
  rw [← Multiset.prod_bind, ← Multiset.map_bind]
  show ((TotallyRealFunctoriality.coI B w).map _).prod = _
  rw [h, Multiset.map_add, Multiset.prod_add, Multiset.map_map, Multiset.map_map]
  congr 1 <;> exact Finset.prod_congr rfl fun a _ => Finset.prod_congr rfl fun b _ => by
    simp only [add_right_comm]
theorem exists_hasCharacterComponents {χ : IdeleGroup₃ k →* ℂˣ} (c : Continuous χ) (u : ∀ a, ‖(χ a : ℂ)‖ = 1)
    (ur : ∀ v (x : (AdelicSymplecticBasics.Fv k v)ˣ), ‖x.val‖ = 1 → χ (localIdeleEmbedding₂ v x) = 1) {l t}
    (h : ∀ x : CP k → ℂˣ, (χ ((1, x), 1) : ℂ) = ∏ w, chC (l w) (t w * Complex.I) (x w)) : ∃ z, IsCh χ l t z := by
  have : ∀ v : AutomorphicTensorProduct.Pl k, ∃ z : ℂ, z.re = 0 ∧ ∀ x : (AdelicSymplecticBasics.Fv k v)ˣ, (χ (localIdeleEmbedding₂ v x) : ℂ) = (‖x.val‖ : ℂ) ^ z := fun v => by
    obtain ⟨z, hz⟩ := BaseChangeAndInduction.SupportCharacterSeparation.ex_s v (χ (localIdeleEmbedding₂ v (SymplecticTransfer.unif v))).ne_zero
    have q := SymplecticTransfer.one_lt_residueCard₇ v
    refine ⟨z, ?_, fun x => ?_⟩
    · have := u (localIdeleEmbedding₂ v (SymplecticTransfer.unif v))
      rw [← hz, Complex.norm_cpow_eq_rpow_re_of_pos (by linarith), ← Real.rpow_zero (SymplecticTransfer.qv v), Real.rpow_right_inj (by linarith) q.ne'] at this
      simpa using this
    · obtain ⟨j, hj⟩ := SymplecticTransfer.exists_norm_zpow x.ne_zero
      have U : LocalCoefficients.BaseChangeRankOne.IsUnramifiedLocalChar (χ.comp (jIH v)) := ur v
      have := U.val (x := x) (k := -j) (by rwa [neg_neg])
      have e : χ (localIdeleEmbedding₂ v x) = χ (localIdeleEmbedding₂ v (SymplecticTransfer.unif v)) ^ (-j) := this
      rw [e, Units.val_zpow_eq_zpow_val, ← hz, hj, LocalCoefficients.BaseChangeRankOne.residueCard_zpow_cpow, Complex.cpow_neg, inv_zpow', neg_neg]
  choose z hz using this
  exact ⟨z, c, h, hz⟩
theorem tmp (du : CMBaseChange.TemperedOfUnitarySupport) (f : TensorProductLocalParameters.T4f) (i : TensorProductLocalParameters.T4i) : ExponentsAndTemperedness := by
  intro k _ _ b
  refine ⟨fun D => ?_, fun n hn π v u c sc => ?_⟩
  · obtain ⟨z₀, h₀⟩ := exists_hasCharacterComponents D.C.c₁ D.C.u₁ (fun v x h => (D.C.unr v x h).1) fun x => (D.arch x).1
    obtain ⟨z₁, h₁⟩ := exists_hasCharacterComponents D.C.c₂ D.C.u₂ (fun v x h => (D.C.unr v x h).2) fun x => (D.arch x).2
    exact ⟨![z₀, z₁], h₀, h₁⟩
  · have ae : ∀ᶠ v in cofinite, TensorProductLocalParameters.TpS (cf π hn) v := du k b (cf π hn) u ⟨v, fun c hc => by
      have cu : LocalHarmonicAnalysis.LinkedSegments.Cu (AutomorphicTensorProduct.localComponentClass π v) := LocalHarmonicAnalysis.LinkedSegments.isSupercuspidalClass_of_supercuspidal (x := ptV k v) ⟨⟨0, hn⟩⟩ (BaseChangeAndInduction.CuspFormLocalComponents₂.loc_good π v) sc
      have hc' : c ∈ LocalHarmonicAnalysis.LinkedSegments.supp (AutomorphicTensorProduct.localComponentClass π v) := hc
      rw [cu.supp, Multiset.mem_singleton] at hc'
      rw [hc']
      exact AutomorphicTensorProduct.cc_unit u v⟩
    refine ⟨u, c, ?_, f k b _ u ae⟩
    obtain ⟨l, z, j, p⟩ := CyclicBaseChange.TateFactorOrders.exists_induced_complexParam π
    refine ⟨_, _, l, z, j, fun w a => i k b _ u ae w.1.embedding (l w a, z w a) ?_⟩
    show _ ∈ π.parameterAtEmbedding _
    rw [embeddingParam_eq_embeddingCases, embeddingCases_complex, p]
    exact Multiset.mem_map_of_mem (fun i => (l w i, z w i)) (Finset.mem_univ_val a)
end CyclicBaseChange.E.S.TripleLFunctionLocal
