import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.SteinbergConverse.LocalTranslates
import Gln.AutomorphicForms.GeneralLinear.EveryPlace.SatakeParameterComparison

open NumberField IsDedekindDomain Filter RamanujanSelberg Matrix MeasureTheory Topology

noncomputable section
namespace GeneralLinearForms.Converse.OperatorKernels
section
open GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.Proofs₂.AdelicCuspForms RamanujanBound.Statement GeneralLinearForms.Main.SatakeParameterComparison GeneralLinearForms.Main.Top RamanujanBound.Cusp

theorem isCusp {k : Type} [Field k] [NumberField k] [AdeleTopologyProperties k] {n : ℕ} {φ : G k n → ℂ} (hc' : Continuous φ) (hb : ∃ C, ∀ g, ‖φ g‖ ≤ C) (h : IsCuspidalFunction₂ φ) :
    Grand.Cusp.IsCusp φ := by
  have inv (γ : GL (Fin n) k) (g : G k n) : φ (rat γ * g) = φ g := h.1 γ g fun a _ ha => absurd a.2 ha.not_gt
  refine ⟨hc', hb, inv, (isCuspidal_iff hc' inv).1 ?_⟩
  intro _ _ μ _ i hi hin g
  obtain ⟨C, hC⟩ := hb
  let π := QuotientAddGroup.mk' (AdeleRing.principalSubgroup (𝓞 k) k)
  have z (a : k) : π (algebraMap k _ a) = 0 := (QuotientAddGroup.eq_zero_iff _).2 ⟨a, rfl⟩
  have : CompactSpace (AdeleClass k) := by
    obtain ⟨h1, -, ⟨R, hR⟩, -⟩ := adelic_analysis_strong_approximation k
    refine ⟨((adelic_analysis_box_statement k R).image (f := π) QuotientAddGroup.continuous_mk).of_isClosed_subset isClosed_univ fun y _ => ?_⟩
    obtain ⟨x, rfl⟩ := QuotientAddGroup.mk'_surjective _ y
    obtain ⟨a, ha, -⟩ := h1 x
    exact ⟨_, hR ha, by rw [map_add, z, zero_add]⟩
  let F : (Fin n → Fin n → AdeleClass k) → ℂ := fun x => φ (unipotent i (fun a b => (x a b).out) * g)
  have e (x : Fin n → Fin n → Ad k) : F (fun a b => π (x a b)) = φ (uni (fun p : Blk n i => x p.1.1 p.1.2) * g) := by
    have (y : Ad k) : ∃ a : k, (π y).out = algebraMap k _ a + y :=
      let ⟨⟨_, a, rfl⟩, h⟩ := QuotientAddGroup.mk_out_eq_add (AdeleRing.principalSubgroup (𝓞 k) k) y; ⟨a, h.trans (add_comm ..)⟩
    choose c hc using this
    rw [← inv (uni fun p : Blk n i => c (x p.1.1 p.1.2)), ← mul_assoc]
    refine congrArg (fun u => φ (u * g)) ?_
    rw [unipotent_eq]
    refine Eq.trans ?_ ((uni_add _ _).trans (congrArg (· * _) (uni_rat _)))
    exact congrArg _ (funext fun p => hc _)
  have cb : Continuous fun y : Blk n i → Ad k => blk y := continuous_matrix fun a b => by
    simp only [blk, of_apply]; split_ifs <;> fun_prop
  have cuni : Continuous fun y : Blk n i → Ad k => uni y := Units.continuous_iff.2 ⟨continuous_const.add cb, continuous_const.sub cb⟩
  have hF : Continuous F := by
    have q := IsOpenQuotientMap.piMap fun _ : Fin n => IsOpenQuotientMap.piMap fun _ : Fin n =>
      QuotientAddGroup.isOpenQuotientMap_mk (N := AdeleRing.principalSubgroup (𝓞 k) k)
    refine q.continuous_comp_iff.1 ((hc'.comp ((cuni.comp (f := fun (x : Fin n → Fin n → Ad k) (p : Blk n i) => x p.1.1 p.1.2) (by fun_prop)).mul continuous_const)).congr fun x => (e x).symm)
  refine integral_eq_zero (adelicAnalysis_average_holds k (Blk n i)) μ hF (fun _ => hC _) (p := fun y a b => π (blk y a b))
    (continuous_pi fun a => continuous_pi fun b => QuotientAddGroup.continuous_mk.comp (cb.matrix_elem a b)) fun x => ?_
  refine Eq.trans (congrArg _ (funext fun y => ?_)) (h.2 i hi hin (uni (fun p : Blk n i => (x p.1.1 p.1.2).out) * g))
  rw [← mul_assoc, ← uni_add]
  refine Eq.trans (congrArg F ?_) ((e fun a b => blk y a b + (x a b).out).trans (congrArg (fun u => φ (uni u * g)) ?_))
  · funext a b
    exact ((map_add π _ _).trans (congrArg _ (x a b).out_eq)).symm
  · funext p
    exact congrArg (· + _) (dite_eq_left p.2)

end
open Complex
open scoped Classical ComplexConjugate Pointwise ENNReal NNReal ContDiff InnerProductSpace
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.Steinberg
open GeneralLinearForms.WhittakerRays (act IsUnramifiedCharacterOff)
open GeneralLinearForms.ConverseTheoremPreliminaries (HasAddCharConductorMaximalIdeal Eqv InJ chi IsTrivialOffPlaces Cong)
open GeneralLinearForms.Main.Top Base Loc
open RamanujanBound.Change.Spectral (L2 Rep right cusp)
section
variable {k : Type} [Field k] [NumberField k] {n m : ℕ}
lemma ex_rep {φ : G k m → ℂ} (h : Arcs.Aut φ) (h2 : Arcs.n2 φ < ⊤) : ∃ w : L2 m k, Rep w φ :=
  RamanujanBound.Change.Spectral.exists_rep h2 h.2
lemma mem_cusp {φ : G k m → ℂ} {w : L2 m k} (hw : Rep w φ) (h : Grand.Cusp.IsCusp φ) : w ∈ cusp m k := by
  refine hw.mem_cusp.2 fun j κ h0 hj hκ => ?_
  rw [RamanujanBound.Change.Spectral.constant_conv hκ h.continuous, show RamanujanBound.Change.Spectral.constant j φ = fun _ => 0 from funext fun g => h.cuspidal j h0 hj g]
  simp [RamanujanBound.Cusp.Bounded.conv]

def tr (μ : G k m →₀ ℂ) : L2 m k →L[ℂ] L2 m k := μ.sum fun y c => c • right y
lemma tr_apply (μ : G k m →₀ ℂ) (w : L2 m k) : tr μ w = μ.sum fun y c => c • right y w := by simp [tr, Finsupp.sum]
lemma rep_tr {φ : G k m → ℂ} {w : L2 m k} (hw : Rep w φ) (μ : G k m →₀ ℂ) : Rep (tr μ w) (act μ φ) := by
  rw [tr_apply]; exact RamanujanBound.Change.Spectral.rep_sum _ fun y => (hw.right y).smul _
variable [AdeleTopologyProperties k] {M : (Ad k)ˣ} {R : Set (G k m →₀ ℂ)}
variable (M R) in
def OperatorKernelCondition (φ : G k m → ℂ) : Prop := Lev Set.univ M φ ∧ ∀ μ ∈ R, act μ φ = 0
lemma inH_rep {φ : G k m → ℂ} {w : L2 m k} (hw : Rep w φ) (hc : w ∈ cusp m k) (h : OperatorKernelCondition M R φ) : IsCuspidalLevelRelationVector M R w :=
  ⟨hc, fun y e => ((hw.right y).congr fun g => h.1 y g e).ext hw, fun μ e => by
    rw [← tr_apply]; exact (h.2 μ e ▸ rep_tr hw μ).ext RamanujanBound.Change.Spectral.rep_zero⟩
end
open scoped Matrix.Norms.Operator
variable {k : Type} [Field k] [NumberField k] [AdeleTopologyProperties k] {n m : ℕ} {S : Finset (Pl k)} {M : (Ad k)ˣ} {φ : G k m → ℂ}

variable (S) in
def Ann (Q : (G k m → ℂ) → Prop) : Set (G k m →₀ ℂ) := {μ | (∀ y ∈ μ.support, lnd y = 0 ∧ ∀ x, Commute y (off S x)) ∧ ∀ φ, Q φ → act μ φ = 0}
omit [AdeleTopologyProperties k] in
lemma jFin_logNormDet_eq_zero_and_commute {v : Pl k} (hv : v ∈ S) {x : AdicGeneralLinear v m} (h : ‖x.val.det‖ = 1) : lnd (finitePlaceEmbedding v x : G k m) = 0 ∧ ∀ y, Commute (finitePlaceEmbedding v x) (off S y) :=
  ⟨logNormDet_eq_zero_of_supported (on_jFin {v} (by simp) x) (by simpa [((adelicAnalysis_aux_three_holds k m).jF v x).2.1] using h), comm_off S subset_rfl (on_jFin S hv x)⟩
omit [AdeleTopologyProperties k] in
lemma of_ann {Q} (h : ∀ μ ∈ Ann S Q, act μ φ = 0) {y : G k m} {c : ℂ} (hy : lnd y = 0 ∧ ∀ x, Commute y (off S x))
    (hq : ∀ ψ, Q ψ → ∀ g, ψ (g * y) = c * ψ g) (g) : φ (g * y) = c * φ g := by
  have e (ψ : G k m → ℂ) (g) : act (Finsupp.single y 1 + Finsupp.single 1 (-c)) ψ g = ψ (g * y) - c * ψ g := by
    rw [act, Finsupp.sum_add_index' (by simp) (by simp [add_mul])]; simp [sub_eq_add_neg, -Finsupp.single_neg]
  refine sub_eq_zero.1 ((e φ g).symm.trans (congrFun (h _ ⟨fun z hz => ?_, fun ψ a => funext fun g => (e ψ g).trans (sub_eq_zero.2 (hq ψ a g))⟩) g))
  rcases Finset.mem_union.1 (Finsupp.support_add hz) with d | d <;> rw [Finset.mem_singleton.1 (Finsupp.support_single_subset d)]
  · exact hy
  · exact ⟨by have := logNormDet_mul_add (1 : G k m) 1; rw [mul_one] at this; linarith, fun _ => .one_left _⟩
omit [AdeleTopologyProperties k] in
lemma unr (hM : IsModulus₂ S M) (h : Lev Set.univ M φ) {v : Pl k} (hv : v ∉ S) : Fix v (finitePlaceEmbedding v) (KO v m) φ := fun x hx g => by
  have J := (adelicAnalysis_aux_three_holds k m).jF v x
  have a := near_of_on {v} (on_jFin _ (by simp) x) ((mem_integralAtPlacesSubgroup _).2 (by simpa [J.2.1] using hx))
  refine h _ g ⟨a.1, a.2.1, fun w => ⟨(a.2.2 w).1, fun i j => ?_⟩⟩
  by_cases e : w = v
  · subst e; simpa [hM.2.2 w hv] using (a.2.2 w).2 i j
  · simp [J.2.2 w e]
omit [AdeleTopologyProperties k] in
lemma inf_one {T} {y : G k m} (h : Near T 0 M y) : glInfiniteComponent y = 1 := by simpa [sub_eq_zero] using h.1

variable {D : Data k n} {τ : D.u.adicCompletion k}
variable (D τ) in
def Q0 (φ : G k m → ℂ) : Prop := (∀ z g, ln z = 0 → φ (blockScalarDiagonal m z * g) = φ g) ∧ D.RightConditionsAtPlaces τ φ
lemma q0_of (hm : 2 ≤ m) (h : ∀ μ ∈ Ann D.S (Q0 D τ), act μ φ = 0) : Q0 D τ φ := by
  obtain ⟨hL, h0, hu, -⟩ := D.sets
  rw [Finset.mem_sdiff] at h0 hu
  have f {v} (hv : v ∈ D.S) {U : Set (AdicGeneralLinear v m)} (d : ∀ x ∈ U, ‖x.val.det‖ = 1) (e : ∀ ψ, D.RightConditionsAtPlaces τ ψ → Fix v (finitePlaceEmbedding v) U ψ) : Fix v (finitePlaceEmbedding v) U φ := fun x hx g =>
    (of_ann h (jFin_logNormDet_eq_zero_and_commute hv (d x hx)) (fun ψ a g => (e ψ a.2 x hx g).trans (one_mul _).symm) g).trans (one_mul _)
  refine ⟨fun z g e => ?_, fun u x g e => ?_, fun v hv => f (hL hv) (fun _ a => a.1) fun ψ a => a.2.1 v hv, f hu.1 (fun _ a => norm_det_eq_one_of_maximalCompact a.1) fun ψ a => a.2.2.1,
    fun v a b c d => f a (fun _ => norm_det_eq_one_of_maximalCompact) fun ψ e => e.2.2.2 v a b c d⟩
  · rw [(scalarMatrix_commute₃ z g).eq]
    refine (of_ann h ⟨?_, fun _ => scalarMatrix_commute₃ z _⟩ (fun ψ a g => by rw [← (scalarMatrix_commute₃ z g).eq, a.1 z g e, one_mul]) g).trans (one_mul _)
    rw [GeneralLinearForms.Proofs₂.TestFunctionDecay.logNormDet_scalar₃ (adelic_analysis_logarithm_statement k) (reductionTheory_matrix_holds _ _) z, e, mul_zero]
  · obtain ⟨J, χ, γ, T⟩ := converseParameterLists_ty_holds k m D.u₀ D.δ D.ϖ hm D.typ.1 D.typ.2
    exact of_ann h (jFin_logNormDet_eq_zero_and_commute h0.1 (T.mul x ((T.mem x).2 ⟨u, e⟩)).2.1) (fun ψ a g => a.2.1 u x g e) g
variable (D) in
lemma ex_lev (hm : 2 ≤ m) (B : ∀ v : Pl k, IwahoriBraidRelations v m) : ∃ M, IsModulus₂ D.S M ∧ ∀ τ (φ : G k m → ℂ), D.RightConditionsAtPlaces τ φ → D.FixU M τ φ := by
  obtain ⟨M, hM, h⟩ := exists_mod D.S (fun v => {x : AdicGeneralLinear v m | v ≠ D.u → ∀ τ φ, D.RightConditionsAtPlaces τ φ → ∀ g, φ (g * finitePlaceEmbedding v x) = φ g}) fun v hv => by
    by_cases x : v ∈ D.L
    · obtain ⟨I, e⟩ := (B v).grp.1
      exact mem_of_superset (I.isOpen.mem_nhds I.one_mem) fun y hy _ τ φ r g => r.2.1 v x y (e ▸ hy) g
    by_cases z : v = D.u₀
    · subst z
      obtain ⟨-, -, -, -, b⟩ := ex_type hm D.typ.1 D.typ.2
      exact mem_of_superset b fun y ⟨u, hy, e⟩ _ τ φ r g => (r.1 u y g hy).trans (by rw [e, one_mul])
    · exact mem_of_superset ((GeneralLinearForms.Proofs₂.RecurrencesAndSeparation_Lib_loc.isOpen_integralGL₇ (adelic_analysis_basis_statement k) (adelicAnalysis_aux_three_holds k m) v).mem_nhds (one_mem _))
        fun y hy c τ φ r g => r.2.2.2 v hv x c z y hy g
  refine ⟨M, hM, fun τ φ r y g a b c => fix_on D.S _ a (fun v hv g => ?_) g⟩
  by_cases e : v = D.u
  · subst e; exact r.2.2.1 _ c g
  · have := b v (Finset.mem_erase.2 ⟨e, hv⟩)
    exact h v hv _ this.1 this.2 e τ φ r g
lemma ex_deep (hm : 1 ≤ m) (hτ : τ ≠ 0) (M₀ : (Ad k)ˣ) : ∃ M, IsModulus₂ D.S M ∧ ∀ φ : G k m → ℂ, D.FixU M₀ τ φ → Lev (↑D.S)ᶜ M φ → Lev Set.univ M φ := by
  obtain ⟨m, rfl⟩ : ∃ r, m = r + 1 := ⟨m - 1, by omega⟩
  have C := adelicAnalysis_aux_three_holds k (m + 1)
  obtain ⟨ε, M, hε, hM, h⟩ := C.nhd _ (inter_mem (C.opn 1 M₀ one_pos)
    ((C.cont.2.2 D.u).continuousAt.preimage_mem_nhds (t := K0 D.u (m + 1) τ) (by rw [map_one]; exact K0_nhds hτ))) D.S
  refine ⟨M, hM, fun φ a b y g e => ?_⟩
  obtain ⟨o, p⟩ := on_part D.S y
  have c := h (y * (off D.S y)⁻¹) ⟨by simp [o.1, hε.le], o.2, fun v => by
    by_cases d : v ∈ D.S
    · rw [p v d]; exact e.2.2 v
    · rw [o.2 v d]; exact ⟨one_mem _, by simp⟩⟩
  have d := near_off D.S e
  rw [← a _ g o (fun v _ => c.1.2.2 v) c.2, ← b (off D.S y) (g * (y * _)) ⟨d.1, fun v hv => by rw [localComponent_off, ite_eq_left (by simpa using hv)], d.2.2⟩]
  simp [mul_assoc]

lemma near_continuous_hasCompactSupport_biinvariant {h : n + 1 < m} {ε κ} (K : D.Kern h ε κ) {η : ℝ → ℂ} (c : Continuous η) (s : HasCompactSupport η) (x : ℝ) :
    Continuous (near η x κ) ∧ HasCompactSupport (near η x κ) ∧ IsBiInvariantIntegralFinite (near η x κ) := by
  obtain ⟨R, hR⟩ := s.isCompact.bddAbove
  obtain ⟨Ω, o, hΩ⟩ := K.good.2.2.2.2 (R + x)
  refine ⟨(c.comp ((reduction_theory_aux_two k m).lnd.1.neg.sub continuous_const)).mul K.good.1, .intro o fun y hy => not_not.1 fun e => hy (hΩ y (right_ne_zero_of_mul e) ?_), fun y g e => ?_⟩
  · have := hR (subset_tsupport _ (left_ne_zero_of_mul e)); linarith
  · have z : lnd y = 0 := by
      refine ((adelic_analysis_logarithm_statement k).fin _ ∅ ?_ fun v _ => ?_).trans Finset.sum_empty
      · exact (pinf.map_det y.val).trans ((congrArg (·.val.det) (inf_one e)).trans det_one)
      · exact (congrArg (‖·‖) (det_localComponent v y)).symm.trans (norm_det_eq_one_of_maximalCompact (e.2.2 v).1)
    simp only [near, logNormDet_mul_add, z, zero_add, add_zero, K.good.2.2.1 y g e, and_self]
end GeneralLinearForms.Converse.OperatorKernels
