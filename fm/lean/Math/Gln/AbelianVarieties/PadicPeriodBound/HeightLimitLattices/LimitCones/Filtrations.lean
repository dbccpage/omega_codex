import Gln.AbelianVarieties.PadicPeriodBound.HeightLimitLattices.LimitCones.SublatticeClosures

open Filter Topology Fintype
open scoped NNReal
noncomputable section
namespace HeightLimitLattices.WF
open AbcFoundations HCone ValLat Tower Tower.Sight

def isoF {L : Type*} [RkLat L] (e : L ≃o L) (hv : ∀ x, val (e x) = val x) (x : Fil L) : Fil L :=
  Fil.mapVal (⟨e, e.monotone⟩ : L →o L) hv e.map_top x
theorem filtrationIso_step {L : Type*} [RkLat L] (e : L ≃o L) (hv) (x : Fil L) (a) : (isoF e hv x).step a = e (x.step a) := rfl
theorem filtrationIso_isometry {L : Type*} [RkLat L] (e : L ≃o L) (hv) :
    Isometry (isoF e hv) ∧ ∀ (c : ℝ≥0) x, isoF e hv (c • x) = c • isoF e hv x :=
  ⟨Fil.isometry_mapVal _ hv e.map_top e.map_inf, Fil.mapVal_smul _ hv e.map_top⟩

variable {A : Arith} {dg : Degree A} {T : Tower} (W : LatW dg T)

theorem top_mem : ⊤ ∈ W.K := by
  have := W.io_mem (fun _ => ⊤) (.of_forall fun _ => A.top_mem_steps)
  simp only [W.io_top] at this
  exact W.U.cls_top ▸ this
theorem bot_mem : ⊥ ∈ W.K := by
  have := W.io_mem (fun _ => ⊥) (.of_forall fun _ => A.bot_mem_steps)
  simp only [fun j => Fil.map_bot_of_val (W.io j) (W.io_val j)] at this
  exact W.U.cls_bot ▸ this

def ioF (y : ℕ → A.M.F) (j : ℕ) : Fil (W.Tj j) := Fil.mapVal (W.io j) (W.io_val j) (W.io_top j) (y j)
theorem uniformIntegrable_inducedFiltration {y : ℕ → A.M.F} (h : T.Par y) : Fil.UniformlySquareIntegrable T.U (ioF W y) := by
  obtain ⟨R, h⟩ := h
  refine Fil.UniformlySquareIntegrable.of_law (L := fun _ => A.M.Sub Unit) (x := y) (fun ε hε => ?_)
    (.of_forall fun j => Fil.law_mapVal _ _ _ _)
  obtain ⟨a, ha⟩ := dist_truncation_le_of_partition A R hε
  exact ⟨a, h.mono fun j hj => ha _ hj.1 hj.2⟩

def world : LimitConeOverField A T where
  X := Fil W.N
  K := St W.K
  K_closed := St_closed
  K_box _ hx _ hy := St_box (top_mem W) (bot_mem W) hx hy
  K_smul c _ hx := St_smul (top_mem W) (bot_mem W) c hx
  par y := W.U.lim (ioF W y)
  par_mem y h a := by
    rw [W.U.lim_step (uniformIntegrable_inducedFiltration W h)]
    obtain ⟨R, h⟩ := h
    exact biInf_mem (top_mem W) fun b => subset_cl _
      (W.io_mem (fun j => (y j).step b) (h.mono fun j hj => par_step hj.1 b))
  op θ := isoF (W.op θ) (W.op_val θ)
  op_iso θ _ := filtrationIso_isometry _ _
  op_mem θ q₁ q₂ a b c d e _ hx s :=
    cl_map (W.op θ).monotone (W.op_val θ) (W.op_mem θ q₁ q₂ a b c d e) (hx s)

variable {W} {S : T.Sight}
def tf (y : S.Fam A) (j : ℕ) : Fil (S.PlaceFamilyLattice A j) := FamT.toFil (S.wt j) (y j)
def mvF (k : ∀ j, S.P j → T.G j) (y : S.Fam A) : S.Fam A := fun j p => A.mv (T.π j (k j p)) (y j p)
theorem familyFiltration_dist_sq (y z : S.Fam A) (j) :
    dist (tf y j) (tf z j) ^ 2 = (∑ p, dist (y j p) (z j p) ^ 2) / card (S.P j) := by
  rw [tf, tf, FamT.dist_toFil, div_eq_inv_mul]; rfl
theorem familyFiltration_clip (y : S.Fam A) (a : ℝ≥0) (j) : (tf y j).clip a = tf (fun j p => (y j p).clip a) j := by
  refine Fil.ext (funext fun b => funext fun p => ?_)
  change _ = ((y j p).clip a).step b
  rw [Fil.step_clip_eq_ite, Fil.step_clip_eq_ite]
  split_ifs <;> rfl
theorem familyFiltration_smul (y : S.Fam A) (c : ℝ≥0) (j) : tf (fun j p => c • y j p) j = c • tf y j := by
  refine Fil.ext (funext fun b => funext fun p => ?_)
  change (c • y j p).step b = _
  rcases eq_or_ne c 0 with rfl | hc
  · rw [HCone.zero_smul, HCone.zero_smul, Fil.zero_step, Fil.zero_step]
    split_ifs <;> rfl
  · rw [Fil.smul_step hc, Fil.smul_step hc]; rfl
theorem familyFiltration_boxAdd (y z : S.Fam A) (j) : tf (fun j p => y j p ⊞₂ z j p) j = tf y j ⊞₂ tf z j := FamT.box_toFil _ _
theorem uniformIntegrable_familyFiltration {y : S.Fam A} (h : Sight.Par y) : Fil.UniformlySquareIntegrable T.U (tf y) := by
  obtain ⟨R, h⟩ := h
  intro ε hε
  obtain ⟨a, ha⟩ := dist_truncation_le_of_partition A R hε
  refine ⟨a, h.mono fun j hj => (abs_le_of_sq_le_sq' ?_ hε.le).2⟩
  rw [familyFiltration_clip, familyFiltration_dist_sq, div_le_iff₀' (S.card_pos j), ← nsmul_eq_mul, ← Finset.card_univ]
  exact Finset.sum_le_card_nsmul _ _ _ fun p _ => pow_le_pow_left₀ dist_nonneg (ha _ (hj p).1 (hj p).2) 2
theorem isPartitionFamily_familyAction {y : S.Fam A} (h : Sight.Par y) (k) : Sight.Par (mvF k y) :=
  h.imp fun _ h => h.mono fun j hj p => ⟨par_mv (hj p).1 _, by
    refine le_trans (le_of_eq ?_) (hj p).2
    rw [nrm, nrm, ← (A.isometry_mv (T.π j (k j p))).dist_eq (y j p), A.mv_zero]; rfl⟩
theorem familyAction_one (y : S.Fam A) : mvF (fun _ _ => 1) y = y := by
  funext j p; rw [mvF, map_one, A.mv_one]
theorem familyAction_mul (k k') (y : S.Fam A) : mvF k (mvF k' y) = mvF (fun j p => k j p * k' j p) y := by
  funext j p; rw [mvF, mvF, mvF, map_mul, A.mv_mul]
theorem near_lim {N : Type} [RkLat N] (U : RkLat.IsUltra T.U (S.PlaceFamilyLattice A) N) {y z : S.Fam A} (hy : Fil.UniformlySquareIntegrable T.U (tf y))
    (h : S.Mean (fun j p => dist (y j p) (z j p) ^ 2) 0) : Fil.UniformlySquareIntegrable T.U (tf z) ∧ U.lim (tf y) = U.lim (tf z) := by
  have h' : Tendsto (fun j => dist (tf y j) (tf z j)) T.U (𝓝 0) := by
    have := h.sqrt
    simpa only [← familyFiltration_dist_sq, Real.sqrt_sq dist_nonneg, Real.sqrt_zero] using this
  have hz : Fil.UniformlySquareIntegrable T.U (tf z) := Fil.UniformlySquareIntegrable.of_near fun ε hε =>
    ⟨_, hy, (h'.eventually (ge_mem_nhds hε)).mono fun j hj => by rwa [dist_comm]⟩
  exact ⟨hz, dist_eq_zero.1 (tendsto_nhds_unique (U.tendsto_dist hy hz) h')⟩
theorem cls_anti {L : ℕ → Type} [∀ j, RkLat (L j)] {N : Type} [RkLat N] (U : RkLat.IsUltra T.U L N)
    (x : ∀ j, Fil (L j)) : Antitone fun b => U.cls fun j => (x j).step b :=
  fun _ _ h => OrderHomClass.mono U.cls fun j => (x j).anti h

end HeightLimitLattices.WF
