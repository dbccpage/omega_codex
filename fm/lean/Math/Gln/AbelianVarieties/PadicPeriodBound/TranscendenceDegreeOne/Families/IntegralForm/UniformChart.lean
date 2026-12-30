import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.Families.IntegralForm.ChartData
import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.FormalGeometry.NodeJets.ScalingComplement

open Filter Topology Matrix Fintype NumberField
open scoped Kronecker
noncomputable section
namespace TranscendenceDegreeOne.E.CF
open AbcFoundations HeightLimitLattices PeriodBoundConeSystems JetModuleSystems Classical JetModuleSystems.S MumfordTateTateForms.LG MumfordTateTateForms.LG.Raw Rc E.Cx MumfordTateTateForms.AW GW
set_option backward.isDefEq.respectTransparency false
attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid
variable {K₀ : IntermediateField ℚ ℂ} {n g : ℕ} {Φ : Raw K₀ n g} {K : IntermediateField ℚ ℂ} {δ : ℕ}
  [NumberField K] {A : Arith} {l k : ℕ} [Fact l.Prime] {Ax : Type} [Fintype Ax] [DecidableEq Ax] {c : Cx A Φ K l k δ Ax} {v : Win c.F}
theorem isNegligibleSize (C : ℕ) : Lil c.b (fun _ => C + 1) (c.κ · ^ c.E) :=
  tendsto_const_nhds.div_atTop ((tendsto_pow_atTop c.E_pos.ne').comp (tendsto_natCast_atTop_atTop.comp c.κ_top))
theorem exists_uniform_chart (v : Win c.F) (y : Lt) (φ : ∀ j, ℕ → Mx g (c.cov.S j)) (u : ∀ j, ℕ → c.cov.S j) : ∃ T : Mat c.cov.S (P v) (P v),
    (∀ j, ∃ f : c.cov.S j, T j * affM v j (fun r => onL j y fun s s' => if s = s' then u j r else 0) = f • (gamM v j _ * affM v j fun r => onL j y (tensorPowerEntry₂ (φ j r)))) ∧
    ∀ a a₀ q C, c.WindowInRange v → IsPowerMultipleOfSide v a a₀ q → (∀ᶠ j in c.UU, ∀ r < 2 * k, u j r ≠ 0 ∧ (φ j r).det ≠ 0 ∧ u j r ∈ c.CoverDegreeSubgroup j (C * pw v r j) ∧ ∀ s s', φ j r s s' ∈ c.CoverDegreeSubgroup j (C * pw v r j)) → IsGhostChartMultiple v a y T := by
  choose r D e d using fun j => ex_cmp (v := v) (j := j) y (u j)
  have e' := fun j => congrArg ((gamM v j _ * affM v j fun r => onL j y (tensorPowerEntry₂ (φ j r))) * ·) (e j)
  simp only [← Matrix.mul_assoc _ (diagonal _), Matrix.mul_smul, Matrix.mul_one] at e'
  refine ⟨_, fun j => ⟨_, e' j⟩, fun a a₀ q C i H z => ?_⟩
  obtain ⟨G, S⟩ := good_and_forall_boundedDegree_matrix (m := fun _ => (2 * δ + 1) * C + 2 * k * C) i H (isNegligibleSize _)
  have := c.dom
  have f := z.mono fun j z => have : CharZero (FractionRing (c.cov.S j)) := ((algebraMap _ _).comp (c.oK j)).charZero_iff (RingHom.injective _) |>.1 inferInstance
    fraction_field_affine_matrix_identity y _ (IsFractionRing.injective _ (FractionRing (c.cov.S j))) (Finset.prod_ne_zero_iff.2 fun r a => pow_ne_zero _ (z r (Finset.mem_range.1 a)).1)
      (fun r a => ⟨(z r a).1, (z r a).2.1⟩) (e' j)
  refine ⟨exists_rep_of_det_ne_zero G (S _ (z.mono fun j z x x' => ?_)) (f.mono fun j f => ?_), f.mono fun _ f => f.2⟩
  · have F := (c.degreeFiltration_filtration_and_mem_iff j).1
    rw [mul_diagonal, add_mul]
    refine F.2.2 _ _ _ (sum_mem fun x'' _ => ?_) _ (d j _ C F (fun r a => (z r a).2.2.1) _)
    beta_reduce
    rw [← gamM_map v j (Int.castRingHom _), map_apply, eq_intCast, ← zsmul_eq_mul]
    refine zsmul_mem (affineMatrix_entry_mem_filtration F (fun r a s s' => ?_) _ _) _
    have o : ∀ m, 1 ∈ c.CoverDegreeSubgroup j m := fun m => F.1 (Nat.zero_le _) F.2.1
    show (onL j y (tensorPowerEntry₂ (φ j r))).a s s' ∈ _
    rw [onL_a]
    split_ifs
    exacts [F.1 (by simp [mul_assoc]) (F.prod (a := fun _ => C * pw v r j) _ fun b _ => by
      cases s.1.1 b <;> cases s'.1.1 b; exacts [o _, zero_mem _, zero_mem _, (z r a).2.2.2 _ _]), o _, zero_mem _]
  · rw [det_kronecker, det_one, one_pow, one_mul]; exact pow_ne_zero _ f.1
theorem lex_J : ∀ᶠ j in c.UU, ∀ x : TaylorIndex₂ k c.V c.σU, ((rw 0 j x).2 : ℕ) = lex x.2 := (c.J_top.eventually_ge_atTop (∏ _i : Fin (card c.V), 2 * k)).mono fun j J x => by
  simp only [rw, zero_mul, zero_add, Fin.ofNat]
  exact Nat.mod_eq_of_lt ((Fin.is_lt _).trans_le J)
theorem nabla_mul_nabla_neg {j} (h : ∀ x : TaylorIndex₂ k c.V c.σU, ((rw 0 j x).2 : ℕ) = lex x.2) (D) : nab v D j * nab v (-D) j = 1 := by
  rw [nab, nab, ← map_mul, ← map_one Aff.lin]
  have e : ∀ N N' : Matrix (c.LevelRowIndex j) (c.LevelRowIndex j) (Rc.Wt v j (c.cov.S j)), N' = -N → N * N = 0 → (1 - N) * (1 - N') = 1 := fun N N' a b => by
    rw [a, sub_neg_eq_add, mul_add, mul_one, sub_mul, b, one_mul, sub_zero, sub_add_cancel]
  refine congrArg _ (e _ _ ?_ ?_)
  · simp only [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun α _ => ?_
    split_ifs
    · exact neg_zero.symm
    · refine Matrix.ext fun y z => ?_
      rw [Matrix.neg_apply, single_apply, single_apply]; split_ifs; exacts [rfl, neg_zero.symm]
  · simp only [Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_eq_zero fun x _ => Finset.sum_eq_zero fun α _ => Finset.sum_eq_zero fun x' _ => Finset.sum_eq_zero fun α' _ => ?_
    split_ifs <;> try simp only [zero_mul, mul_zero]
    have z : ∀ x : TaylorIndex₂ k c.V c.σU, ¬lex x.2 = 0 → ∀ α, (Uz δ).at _ α ≠ rw 0 j x := fun x b α e => b (by rw [← h, ← e]; simp [Lt.at])
    exact single_mul_single_of_ne _ _ _ _ (z _ ‹_› _) _
abbrev IsInSubgroupFrame {j} {R : Type} [CommRing R] (d : AddSubgroup R) (h : c.LevelAffineMap j R) := ∀ r, (∀ r', h.a r r' ∈ d) ∧ ∀ s, h.b r s ∈ d
theorem nabla_condition_of_mem {j} {d} (o : 1 ∈ d) {D} (h : ∀ x α, D j x α ∈ d) : IsInSubgroupFrame d (nab v D j) := fun r => ⟨fun r' => by
  show (1 - _ : Matrix _ _ _) r r' ∈ d
  simp only [Matrix.sub_apply, Matrix.sum_apply]
  refine sub_mem (NodeJetData.one_mem' o _ _) (sum_mem fun x _ => sum_mem fun α _ => ?_)
  split_ifs
  · exact zero_mem _
  · rw [single_apply]; split_ifs; exacts [h _ _, zero_mem _], fun _ => zero_mem _⟩
theorem IsInSubgroupFrame.mul {j} {R : Type} [CommRing R] {d : ℕ → AddSubgroup R} (F : Fil d) {a b} {h h' : c.LevelAffineMap j R} (p : IsInSubgroupFrame (d a) h) (q : IsInSubgroupFrame (d b) h') : IsInSubgroupFrame (d (a + b)) (h * h') := fun r =>
  ⟨fun _ => sum_mem fun _ _ => F.2.2 _ _ _ ((p r).1 _) _ ((q _).1 _),
    fun _ => add_mem (sum_mem fun _ _ => F.2.2 _ _ _ ((p r).1 _) _ ((q _).2 _)) (F.1 (Nat.le_add_right _ _) ((p r).2 _))⟩
theorem representsInCoordinates_nabla (d : c.Dcs) (i : c.WindowInRange v) {a a₀ q} (H : IsPowerMultipleOfSide v a a₀ q) {D C} (h : ∀ᶠ j in c.UU, ∀ x α, FD _ (2 * k) (c.CoverDegreeSubgroup j) C (D j x α)) :
    (∃ θ, RepresentsInCoordinates (NodeModuleSystem v) (ρq v) a 1 (tw' v (nab v D)) θ) ∧ ∃ θ, RepresentsInCoordinates (NodeModuleSystem v) (ρq v) a 1 (tw' v fun j => nab v D j * tT (rw 0) j fun u => WittVector.teichmuller _ (c.cov.y j (.X u))) θ := by
  have F := fun j => isFiltration_wittDegreeSubgroup (q := (v j).p.1) (w := 2 * k) (d.fil j).1
  have p := h.mono fun j h => And.intro (nabla_condition_of_mem (v := v) ((F j).1 (Nat.zero_le C) (F j).2.1) h) (nabla_condition_of_mem (v := v) (D := -D) ((F j).1 (Nat.zero_le C) (F j).2.1) fun x α => neg_mem (h x α))
  refine ⟨d.wit v i a a₀ q _ (nab v (-D)) _ H (isNegligibleSize C) ((p.and lex_J).mono fun j p => ⟨nabla_mul_nabla_neg p.2 D, List.forall_mem_cons.2 ⟨p.1.1, List.forall_mem_singleton.2 p.1.2⟩⟩),
    d.wit v i a a₀ q _ (fun j => tT (rw 0) j (-fun u => WittVector.teichmuller _ (c.cov.y j (.X u))) * nab v (-D) j) _ H (isNegligibleSize (C + card c.V * (2 * k)))
      ((p.and lex_J).mono fun j p => ?_)⟩
  have t : ∀ u, WittVector.teichmuller _ (c.cov.y j (.X u)) ∈ fdS (v j).p.1 (2 * k) (d.fil j).1 1 := fun u i _ => by
    cases i
    · simpa using (d.fil j).2.1 u
    · simp [WittVector.teichmuller_coeff_pos]
  have ij : Function.Injective (rw (c := c) 0 j) := fun x y z => Prod.ext (Subtype.ext (Prod.ext_iff.1 z).1) (Vl.lex_inj.1 (by rw [← p.2, z, p.2]))
  exact ⟨by rw [mul_assoc, ← mul_assoc (tT _ _ _), (NodeJetData.taylorShift_neg_mul ij _).2, one_mul, nabla_mul_nabla_neg p.2], List.forall_mem_cons.2 ⟨p.1.1.mul (F j) (NodeJetData.taylorShift_mem_filtration _ (F j) t),
    List.forall_mem_singleton.2 (add_comm C _ ▸ IsInSubgroupFrame.mul (F j) (NodeJetData.taylorShift_mem_filtration _ (F j) fun u => neg_mem (t u)) p.1.2)⟩⟩
theorem clozel_harris_taylor (G : NodeJetsMainStatement) (d : c.Dcs) (J : Type) [Fintype J] (s : J → c.NodeClassWithJet) (F : Φ.Frob K (fun i => (s i).z) fun i => (s i).e) :
  ∃ (D₀ : ∀ t, NodeJetData Φ K (s t).z) (T : ∀ v, Mat c.cov.S (P v) (P v)) (D : ∀ v j, TaylorIndex₂ k c.V c.σU → c.σU → Rc.Wt v j (c.cov.S j)), ∀ v, c.WindowInRange v → Deg v →
    (∀ a a₀ q, IsPowerMultipleOfSide v a a₀ q → IsGhostChartMultiple v a (Uz δ) (T v) ∧ (∃ θ, RepresentsInCoordinates (NodeModuleSystem v) (ρq v) a 1 (tw' v (nab v (D v))) θ) ∧
      ∃ θ, RepresentsInCoordinates (NodeModuleSystem v) (ρq v) a 1 (tw' v fun j => nab v (D v) j * tT (rw 0) j fun u => WittVector.teichmuller _ (c.cov.y j (.X u))) θ) ∧
    ∀ t W m m' h H (r : (s t).JetGridPresentation W m m' h) i (𝒥 : BranchDataOverField r i (D₀ t)), SizeConditions (c := c) m m' h H →
      ∀ᶠ j in c.UU, ∃ (L : Lcl (K := K) (v j)) (E : JetsIntegralAt L (D₀ t)), ∀ o : IntegralFormWithFrobenius 𝒥 j E, ChartAndConnectionAlongPresentation v o (T v j) (D v j) := by
  have D₀ := fun t => (G.2.2.1 _ _ _ l Φ K c.std.2.1 c.std.2.2.1 inferInstance c.std.2.2.2.1 _ (s t).cls.2.1).some
  obtain ⟨C, hC⟩ := ex_dat G s F D₀ (2 * k)
  choose ε ε1 ε2 ε3 using fun j => (d.fil j).2.2.2
  obtain ⟨x, hx⟩ : ∃ x : ∀ v : Plc K, Dat Φ δ v, Far fun v : Plc K => Nat.card v.k = v.p.1 → Szs (2 * k) C (x v) ∧ ∃ L : Lcl v, ∀ t, ∃ E : JetsIntegralAt L (D₀ t),
      At (2 * k) C (x v) E fun a => ⟨_, (s t).cls.2.2.1 a⟩ := ⟨fun v => epsilon _, hC.mono fun q a v e p => epsilon_spec (a v e p)⟩
  choose T T1 T2 using fun v : Win c.F => exists_uniform_chart v (Uz δ) (fun j a => ((x (v j)).1 a).map (ε j)) fun j a => ε j (uu (x (v j)) a)
  refine ⟨D₀, T, fun v j y α => WittVector.map (ε j) (chartWittVector (x (v j)) y α), fun v i dg => ?_⟩
  have hv := ((i.top.eventually hx).and dg).mono fun j a => a.1 _ rfl a.2
  have fil := filtration_regularDegree c.stM
  refine ⟨fun a a₀ q H => ⟨T2 v a a₀ q ((2 * δ + 1) * C) i H (hv.mono fun j b r o => ?_), representsInCoordinates_nabla d i H (C := C) (hv.mono fun j b y α r o => ?_)⟩, fun t W m m' h H r i' 𝒥 z => ?_⟩
  · obtain ⟨b1, b2, b3, b4⟩ := b.1.1 r o
    have := c.dom j
    have : CharZero (c.cov.S j) := (c.oK j).charZero_iff (RingHom.injective _) |>.1 inferInstance
    refine ⟨?_, by rw [← RingHom.mapMatrix_apply, ← RingHom.map_det]; exact (map_ne_zero_iff _ (ε1 j)).2 b2,
      ε3 j _ _ (fil.1 (by nlinarith [Nat.zero_le (C * pw v r j)]) (fil.nat (fil.pow b3 _) _ _)), fun _ _ => ε3 j _ _ (fil.1 (by nlinarith [Nat.zero_le (δ * C * pw v r j)]) (b4 _ _))⟩
    rw [uu, map_mul, map_pow, map_pow, map_natCast]
    exact mul_ne_zero (pow_ne_zero _ (Nat.cast_ne_zero.2 (v j).p.2.ne_zero)) (pow_ne_zero _ ((map_ne_zero_iff _ (ε1 j)).2 b1))
  · rw [WittVector.map_coeff, chartWittVector]
    refine ε3 j _ _ ?_
    split_ifs
    exacts [b.1.2 _ _ _ r o, by simp]
  · filter_upwards [hv, wq (𝒥 := 𝒥) (v := v) (C := C) (by
      filter_upwards [z, i.bd, c.τ_pos, (c.sc_top (i := 0) (by omega)).eventually_ge_atTop (2 * (C + 4 * k))] with j z b p q
      have : c.sc 0 j ≤ c.Q₀ j := Nat.div_le_self _ _
      exact ⟨(Nat.le_add_right _ _).trans ((Nat.le_mul_of_pos_right _ (pow_pos p 4)).trans (z.2.2.1.trans ((Nat.le_mul_of_pos_right _ p).trans (z.2.2.2.trans b.1.1)))),
        by omega, z.2.1⟩)] with j b w
    obtain ⟨-, L, b⟩ := b
    obtain ⟨E, b⟩ := b t
    obtain ⟨f, e⟩ := T1 v j
    exact ⟨L, E, fun o => w _ L E o _ _ f b (ε2 j) e⟩
end CF
theorem uniform_branch_chart_of (G : NodeJetsMainStatement) : BranchChartStatement := fun _ _ _ _ _ => .of_forall fun _ _ _ _ _ _ _ _ _ _ _ _ c _ _ _ _ _ _ _ _ _ _ _ _ _ => CF.clozel_harris_taylor G c.boundedDegreeFiltration

end TranscendenceDegreeOne.E
