import Gln.AutomorphicForms.GeneralLinear.NumberFields.PadicGroups.ParahoricProjections.MatrixCoefficients

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Topology
open scoped Classical ComplexConjugate Pointwise ENNReal NNReal ContDiff InnerProductSpace

noncomputable section
namespace GeneralLinearForms.Steinberg
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions
open GeneralLinearForms.WhittakerRays (act IsUnramifiedCharacterOff)
open GeneralLinearForms.ConverseTheoremPreliminaries (HasAddCharConductorMaximalIdeal Eqv InJ chi IsTrivialOffPlaces Cong)
open GeneralLinearForms.Main.Top Base Loc
open RamanujanBound.Change.Spectral (L2 Rep right cusp)
open scoped Matrix.Norms.Operator
namespace Op
variable {k : Type} [Field k] [NumberField k] [AdeleTopologyProperties k] {n m : ℕ} {S : Finset (Pl k)} {M : (Ad k)ˣ} {φ : G k m → ℂ}

variable (S) in
def Ann (Q : (G k m → ℂ) → Prop) : Set (G k m →₀ ℂ) := {μ | (∀ y ∈ μ.support, lnd y = 0 ∧ ∀ x, Commute y (off S x)) ∧ ∀ φ, Q φ → act μ φ = 0}
omit [AdeleTopologyProperties k] in
lemma logNormDet_localEmbedding_and_commute_off {v : Pl k} (hv : v ∈ S) {x : AdicGeneralLinear v m} (h : ‖x.val.det‖ = 1) : lnd (finitePlaceEmbedding v x : G k m) = 0 ∧ ∀ y, Commute (finitePlaceEmbedding v x) (off S y) :=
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
variable (D τ) in
def Q1 (φ : G k m → ℂ) : Prop := Q0 D τ φ ∧ ∀ v ∈ D.L, ∀ i : Fin m, eP v (finitePlaceEmbedding v) i φ = 0
lemma q0_of (hm : 2 ≤ m) (h : ∀ μ ∈ Ann D.S (Q0 D τ), act μ φ = 0) : Q0 D τ φ := by
  obtain ⟨hL, h0, hu, -⟩ := D.sets
  rw [Finset.mem_sdiff] at h0 hu
  have f {v} (hv : v ∈ D.S) {U : Set (AdicGeneralLinear v m)} (d : ∀ x ∈ U, ‖x.val.det‖ = 1) (e : ∀ ψ, D.RightConditionsAtPlaces τ ψ → Fix v (finitePlaceEmbedding v) U ψ) : Fix v (finitePlaceEmbedding v) U φ := fun x hx g =>
    (of_ann h (logNormDet_localEmbedding_and_commute_off hv (d x hx)) (fun ψ a g => (e ψ a.2 x hx g).trans (one_mul _).symm) g).trans (one_mul _)
  refine ⟨fun z g e => ?_, fun u x g e => ?_, fun v hv => f (hL hv) (fun _ a => a.1) fun ψ a => a.2.1 v hv, f hu.1 (fun _ a => norm_det_eq_one_of_maximalCompact a.1) fun ψ a => a.2.2.1,
    fun v a b c d => f a (fun _ => norm_det_eq_one_of_maximalCompact) fun ψ e => e.2.2.2 v a b c d⟩
  · rw [(scalarMatrix_commute₃ z g).eq]
    refine (of_ann h ⟨?_, fun _ => scalarMatrix_commute₃ z _⟩ (fun ψ a g => by rw [← (scalarMatrix_commute₃ z g).eq, a.1 z g e, one_mul]) g).trans (one_mul _)
    rw [GeneralLinearForms.Proofs₂.TestFunctionDecay.logNormDet_scalar₃ (adelic_analysis_logarithm_statement k) (reductionTheory_matrix_holds _ _) z, e, mul_zero]
  · obtain ⟨J, χ, γ, T⟩ := converseParameterLists_ty_holds k m D.u₀ D.δ D.ϖ hm D.typ.1 D.typ.2
    exact of_ann h (logNormDet_localEmbedding_and_commute_off h0.1 (T.mul x ((T.mem x).2 ⟨u, e⟩)).2.1) (fun ψ a g => a.2.1 u x g e) g
lemma q1_of (hm : 2 ≤ m) (B : ∀ v : Pl k, IwahoriBraidRelations v m) (h : ∀ μ ∈ Ann D.S (Q1 D τ), act μ φ = 0) : Q1 D τ φ := by
  refine ⟨q0_of hm fun μ a => h μ ⟨a.1, fun ψ b => a.2 ψ b.1⟩, fun v hv i => ?_⟩
  obtain ⟨a, s, ha⟩ := (B v).fin i
  rw [ha]
  refine h _ ⟨fun y hy => ?_, fun ψ b => ha _ _ ψ ▸ b.2 v hv i⟩
  obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 (Finsupp.mapDomain_support hy)
  exact logNormDet_localEmbedding_and_commute_off (D.sets.1 hv) (s hx).1
lemma parahoricMean_preserves_condition_and_level {v : Pl k} (B : IwahoriBraidRelations v m) (hv : v ∈ D.L) (i : Fin m) (h : Q0 D τ φ) (hl : Lev (↑D.S)ᶜ M φ) :
    Q0 D τ (eP v (finitePlaceEmbedding v) i φ) ∧ Lev (↑D.S)ᶜ M (eP v (finitePlaceEmbedding v) i φ) := by
  obtain ⟨hL, h0, hu, -⟩ := D.sets
  rw [Finset.mem_sdiff] at h0 hu
  have r := (rel (finitePlaceEmbedding v) B (h.2.2.1 v hv) i).1
  obtain ⟨a, -, ha⟩ := B.fin i
  rw [ha] at r ⊢
  have s {w} (c : w ∉ D.L) := localComponent_eq_one_of_mem_support_mapDomain (v := v) (w := w) (fun e => c (e ▸ hv)) a
  refine ⟨⟨fun z g e => by simp only [act, mul_assoc, h.1 z _ e], fun u x g e => act_rt' (s h0.2) (fun g => h.2.1 u x g e) g, fun w hw => ?_,
    act_fix (s hu.2) h.2.2.2.1, fun w a b c d => act_fix (s b) (h.2.2.2.2 w a b c d)⟩, fun y g e => ?_⟩
  · by_cases e : w = v
    · subst e; exact fun x hx => r x ((B.grp.2.2 i).1 hx)
    · exact act_fix (localComponent_eq_one_of_mem_support_mapDomain e a) (h.2.2.1 w hw)
  · simp only [act_mapDomain₂]
    refine Finsupp.sum_congr fun x _ => ?_
    rw [mul_assoc, (comm_jFin (e.2.1 v (by simpa using hL hv)) x).eq, ← mul_assoc, hl y _ e]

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

lemma near_continuous_compactSupport_biInvariant {h : n + 1 < m} {ε κ} (K : D.Kern h ε κ) {η : ℝ → ℂ} (c : Continuous η) (s : HasCompactSupport η) (x : ℝ) :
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
end Op

open Op in
theorem s_op (k : Type) [Field k] [NumberField k] [AdeleTopologyProperties k] (hb : St_braid k) (hn : St_norm k) (hA : St_supA k) (hB : St_supB k) : St_op k := by
  intro n n1 m h D ε κ η c σ he hm H K sm cs c0
  have B v := hb v m he hm
  have m2 : 2 ≤ m := by omega
  obtain ⟨M₀, hM₀, lev⟩ := ex_lev D m2 B
  obtain ⟨a, a0, ha⟩ := hA n n1 m h D ε κ η K sm cs
  obtain ⟨b, b0, hb'⟩ := hB n n1 m h D ε κ η M₀ c (2 * σ + (1 - m) / 2) H K sm cs hM₀ c0
  refine ⟨a * (D.L.card * (2 * m)) + √(b * a), fun x x0 τ t φ τ1 τ2 au fin cen rt un od => ?_⟩
  have τ0 : τ ≠ 0 := by
    rintro rfl
    rw [norm_zero, zero_pow (by omega)] at τ2
    exact (Real.exp_pos _).not_ge τ2
  obtain ⟨M, hM, deep⟩ := ex_deep (m := m) (by omega) τ0 M₀
  have ob {ψ} (q : Q0 D τ ψ) (l : Lev (↑D.S)ᶜ M ψ) : MatrixCoefficientCondition M (Ann D.S (Q0 D τ)) ψ := ⟨deep ψ (lev τ ψ q.2) l, fun μ e => e.2 ψ q⟩
  obtain ⟨w, hw⟩ := ex_rep au fin
  have hH := isCuspidalLevelRelationVector_of_rep hw (mem_cusp hw (JacquetLanglandsSteinberg.isCusp au.1.1 au.1.2 (converseParameterLists_cu_holds k m D.u₀ D.δ D.ϖ φ D.typ.1 D.typ.2 au.1.1 (fun γ g _ => au.2 γ g) rt.1)))
    (ob ⟨cen, rt⟩ ((adelicAnalysis_aux_three_holds k m).lev _ M φ au.1.1 fun v hv y g e => fix_on {v} φ ⟨inf_one e, by simpa using e.2.1⟩
      (fun u hu g => by rw [Finset.mem_singleton.1 hu]; exact un v hv _ (e.2.2 v).1 g) g))
  obtain ⟨bc, y, z, rp, hy, hz, kill, ny, nz⟩ := ex_lim he hm hb D (fun ψ o v hv => ⟨(q0_of m2 o.2).2.2.1 v hv, fun i =>
    (parahoricMean_preserves_condition_and_level (B v) hv i (q0_of m2 o.2) fun y g e => o.1 y g ⟨e.1, fun _ c => (c trivial).elim, e.2.2⟩).elim ob⟩) hw hH au.1 od t
  obtain ⟨k1, k2, k3⟩ := near_continuous_compactSupport_biInvariant K sm.continuous cs x
  obtain ⟨T, hT, bd⟩ := hn m (by omega) D.S _ k1 k2 k3 fun y e => (K.supp y (right_ne_zero_of_mul e)).2.2.1
  have p : 0 < a * Real.exp ((1 - m) / 2 * x) := by positivity
  have b1 := bd M _ _ _ hM (fun μ e => e.1) p p (fun α ψ f l => ha x x0 α ψ f.1 (fun v => unr hM f.2.1) l) z hz
  have b2 := bd M (Ann D.S (Q1 D τ)) (b * Real.exp (-(2 * σ + (1 - m) / 2) * x)) _ hM (fun μ e => e.1) (by positivity) p
    (fun α ψ f l => ⟨?_, (ha x x0 α ψ f.1 (fun v => unr hM f.2.1) l).2⟩) y
    (isCuspidalLevelRelationVector_iff.2 ⟨hy.1, fun u => ⟨((isCuspidalLevelRelationVector_iff.1 hy).2 u).1, fun μ e => e.2 _ ⟨q0_of m2 ((isCuspidalLevelRelationVector_iff.1 hy).2 u).2, kill u⟩⟩⟩)
  · rw [Real.sqrt_mul_self p.le] at b1
    have e : √(b * Real.exp (-(2 * σ + (1 - m) / 2) * x) * (a * Real.exp ((1 - m) / 2 * x))) = √(b * a) * Real.exp (-σ * x) := by
      rw [mul_mul_mul_comm, Real.sqrt_mul (by positivity), ← Real.exp_add, ← Real.exp_half]; congr 2; ring
    rw [e] at b2
    rw [Arcs.n2, Arcs.n2, (hT _ _ bc rp).enorm, hw.enorm, ← ofReal_norm, ← ofReal_norm, ← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [map_add]
    refine (norm_add_le_of_le (b2.trans (mul_le_mul_of_nonneg_left ny (by positivity))) (b1.trans (mul_le_mul_of_nonneg_left nz p.le))).trans ?_
    have : 0 ≤ (a * (D.L.card * (2 * m)) * Real.exp (-σ * x) + √(b * a) * (Real.exp ((1 - m) / 2 * x) * (D.ℓ : ℝ) ^ (-t / 4 : ℝ))) * ‖w‖ := by positivity
    linarith
  · by_cases e : ψ = 0
    · intro g; simp only [e, opD, cv, Pi.zero_apply, mul_zero, integral_zero, norm_zero]; positivity
    have q := q1_of m2 B f.2.2
    exact hb' x x0 τ α ψ τ1 τ2 ⟨ψ, f.1, e, fun z c g => q.1.1 z g c,
      ⟨D.u₀, D.δ, D.ϖ, fun c => (Finset.mem_sdiff.1 D.sets.2.1).2 ((D.big.2.2.1 _).2 c), D.typ.1, D.typ.2, q.1.2.1⟩,
      fun v c => ⟨q.1.2.2.1 v ((D.big.2.2.1 v).2 c), q.2 v ((D.big.2.2.1 v).2 c)⟩⟩ f.1 (lev τ ψ q.1.2) l

end GeneralLinearForms.Steinberg
