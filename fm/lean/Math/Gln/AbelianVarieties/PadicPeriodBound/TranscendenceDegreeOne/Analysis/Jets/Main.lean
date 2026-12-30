import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.Analysis.Jets.ActionOnReadings
import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.Analysis.Jets.ConstantMatrices
import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.Heights.ComplexPlace.Main
import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.Analysis.Carriers.ProjectionsInCone

open Filter Topology Matrix Fintype NumberField
open scoped NNReal Kronecker
noncomputable section
namespace TranscendenceDegreeOne.E
open AbcFoundations HCone HeightLimitLattices HeightLimitLattices.Gr HeightLimitLattices.WF FiniteLengthSystem PeriodBoundConeSystems JetModuleSystems Classical
open PeriodBoundJetGap (Fld)
open MumfordTateTateForms.N (Up Lo mx Tri)
open JetModuleSystems.S MumfordTateTateForms.LG MumfordTateTateForms.LG.Raw
open MumfordTateTateForms.LU UltrafilterModuleSystem
variable {K₀ : IntermediateField ℚ ℂ} {n g : ℕ} {Φ : Raw K₀ n g} {K : IntermediateField ℚ ℂ} [NumberField K] {A : Arith} {l k δ : ℕ} {Ax : Type} [Fintype Ax]
  [DecidableEq Ax] {c : Cx A Φ K l k δ Ax} {ι κ ν μ : ExponentialSizeIndexSets c.b}
namespace Cx
variable {s M : ℕ → ℕ} {v : Win c.F} {e : BoxSides c.b c.V} (hC : 2 * c.h ≤ c.C) (I : c.WindowInRange v) (T : Thin v e s) (L : Le' (c := c) 0 (M ·) (c.Q · ^ c.lam)) (α : At (c := c) s M)
theorem div_lim {f f' : ℕ → ℕ} (h : ∀ᶠ j in c.UU, 0 < f j ∧ f j * c.τ j ≤ f' j) : Tendsto (fun j => ((f j * (f' j / f j) : ℕ) : ℝ) / f' j) c.UU (𝓝 1) := by
  have p := (h.and c.τ_pos).mono fun j a => (Nat.cast_pos (α := ℝ)).2 ((mul_pos a.1.1 a.2).trans_le a.1.2)
  have := (littleO_of_eventually_le (c := c) (f := fun j => (f' j % f j : ℕ)) (f' := (f' ·)) (fun _ => Nat.cast_nonneg _) 1 ((h.and p).mono fun j a => ⟨by
    exact_mod_cast ((Nat.mul_le_mul_right _ (Nat.mod_lt _ a.1.1).le).trans a.1.2).trans_eq (one_mul _).symm, a.2⟩)).const_sub 1
  rw [sub_zero] at this
  refine this.congr' (p.mono fun j a => ?_)
  simp only [eq_div_iff a.ne', sub_mul, div_mul_cancel₀ _ a.ne', one_mul, sub_eq_iff_eq_add]
  exact_mod_cast (Nat.div_add_mod _ _).symm
include hC I T
theorem At.num : ∀ᶠ j in c.UU, 0 < s j ∧ s j * c.τ j ≤ α.m j ∧ (α.m j : ℝ) ≤ α.et j ∧ (s j * c.τ j ^ 3 : ℝ) ≤ α.et j ∧ (c.wt (Rc.pw v 1) j * c.τ j ^ 1 : ℝ) ≤ α.et j ∧
    (c.wt (Rc.pw v 1) j * c.τ j ^ 3 : ℝ) ≤ α.et j ∧ c.b.H₀ j ^ 2 * c.τ j ^ 1 ≤ α.et j := by
  filter_upwards [T.ge I, T.H₀ hC I, α.ok.2.2.1, α.ok.2.2.2.1] with j a b p q
  have t : (1 : ℝ) ≤ c.τ j := Nat.one_le_cast.2 a.2.2
  have m := (le_mul_of_one_le_right (Nat.cast_nonneg _) (one_le_pow₀ t)).trans q
  have f : ∀ i ≤ 4, (s j * c.τ j ^ i : ℝ) ≤ α.m j := fun i h => (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ t h) (Nat.cast_nonneg _)).trans p
  have w : (c.wt (Rc.pw v 1) j : ℝ) ≤ s j := Nat.cast_le.2 ((Nat.le_mul_of_pos_right _ a.2.2).trans a.2.1)
  have g : ∀ {x : ℝ}, x ≤ s j → ∀ i ≤ 4, x * c.τ j ^ i ≤ α.et j := fun h i l => (mul_le_mul_of_nonneg_right h (by positivity)).trans ((f i l).trans m)
  exact ⟨(pow_pos a.2.2 _).trans_le a.1, by exact_mod_cast pow_one (c.τ j : ℝ) ▸ f 1 (by omega), m, g le_rfl 3 (by omega), g w 1 (by omega), g w 3 (by omega), g b 1 (by omega)⟩
theorem At.fil : Fil e α.o := ⟨T.good hC I, T.1.mono fun _ a u => a (.inr u), fun i => (div_lim ((α.num hC I T).mono fun _ a => ⟨a.1, a.2.1⟩)).congr'
  ((T.1.and α.ok.1).mono fun j a => by simp only [a.1 (.inl i), a.2 i, Sum.elim_inl])⟩
theorem At.val {y y' : c.S.X ((ι.mul c.β).mul e.ix)} (f : Fam e y) (f' : Fam e y') : ∃ x x', c.bk.Val α.Ψ y x ∧ c.bk.Val α.Ψ y' x' ∧ dist x x' = dist y y' :=
  val' α.mem α.ok.2.1 (α.fil hC I T) y y' f f'
omit hC I T in
theorem At.see_eq_act_reduction {y : c.S.X (c.SideAuxiliaryType (P v) e)} {x} (h : c.bk.Val α.Ψ y x) : α.see y = α.E.act (rd v α.z α.o) (α.E.red x) :=
  congrArg (fun x => α.E.act (rd v α.z α.o) (α.E.red x)) (val_uniq (epsilon_spec ⟨x, h⟩) h)
theorem At.bt {h : c.IntegralMapPair} (u : IntegralMapPairCondition h) (ν : ExponentialSizeIndexSets c.b) : Tame (ι := (FrameProductIndex v).mul ν) (κ := (FrameProductIndex v).mul ν) α.et fun j => both v ℂ h j ⊗ₖ (1 : Matrix (ν.ι j) (ν.ι j) ℂ) :=
  both_tame u α.E ν ((α.num hC I T).mono fun _ a => a.2.2.2.2.2.1) ((α.num hC I T).mono fun _ a => a.2.2.2.2.2.2)
include L
theorem At.ord : Ord α.o α.m := by
  filter_upwards [α.num hC I T, α.ok.1, α.ok.2.2.2.2.2.1, L, c.τ_pos] with j a b p q t
  rw [pow_zero, mul_one] at p q
  exact ⟨(mul_pos a.1 t).trans_le a.2.1, by exact_mod_cast ((a.2.2.1.trans (α.ok.2.2.2.2.2.2.2 j)).trans p).trans q, fun i => (b i).le⟩
theorem At.tw : IsInvertibleWithSmallEntries α.et (rd v α.z α.o) := (tame' α.mem (α.ord hC I T L) α.ok.2.2.2.1 ((α.num hC I T).mono fun _ a => a.2.2.2.2.1) α.ok.2.2.2.2.2.2.1).2.2
theorem At.read {t : Mat (fun _ => K) ((FrameProductIndex v).mul (c.Gx.mul α.o.ix)) ((FrameProductIndex v).mul (c.Gx.mul α.o.ix))} {t'} (a : Tame α.et t')
    (h : ∀ᶠ j in c.UU, t' j * rd v α.z α.o j = rd v α.z α.o j * (t j).map (algebraMap K ℂ)) (x) :
    α.E.act (rd v α.z α.o) (α.E.red (c.S.op t x)) = α.E.act t' (α.E.act (rd v α.z α.o) (α.E.red x)) := by
  have w := α.tw hC I T L
  have b := (w.2.1.mul (a.mul w.1)).congr ((h.and w.2.2).mono fun j h => show _ = (t j).map (algebraMap K ℂ) by
    rw [h.1, nonsing_inv_mul_cancel_left _ _ ((isUnit_iff_isUnit_det _).1 h.2)])
  rw [← (α.E.act_mul _ _ a w.1).2, act_congr α.E (a.mul w.1) h, (α.E.act_mul _ _ w.1 b).2, (α.E.act_red b (off_eq (.of_forall fun _ => rfl))).2]; rfl
theorem At.mv_eq (t : Mat c.cov.S (FrameProductIndex v) (FrameProductIndex v)) (t' : ComplexMatrixFamily ((FrameProductIndex v).mul (c.Gx.mul α.o.ix)) ((FrameProductIndex v).mul (c.Gx.mul α.o.ix))) (r : ∃ θ, Rep e t θ) (a : Tame α.et t')
    (h : ∀ᶠ j in c.UU, ∃ r : K, r ≠ 0 ∧ t' j * rd v α.z α.o j = (r : ℂ) • rd v α.z α.o j * (onM α.Ψ t j).map (algebraMap K ℂ)) (y) (f : Fam e y) :
    Fam e (mv e t y) ∧ α.see (mv e t y) = α.E.act t' (α.see y) := by
  obtain ⟨θ, r⟩ := r
  obtain ⟨d, h⟩ := h.choice
  obtain ⟨x, -, V, -⟩ := α.val hC I T f f
  obtain ⟨q, b⟩ := rep' α.mem α.ok.2.1 (α.fil hC I T) r.eps
  refine ⟨(c.bk.into _ _ _ (b y x V)).1, (α.see_eq_act_reduction (b y x V)).trans ?_⟩
  rw [α.see_eq_act_reduction V, ← (op_sc q (h.mono fun _ a => ⟨a.1, rfl⟩)).2]
  exact α.read hC I T L a (h.mono fun j h => h.2.trans ((smul_mul_assoc ..).trans ((mul_smul_comm ..).symm.trans (congrArg _ (Matrix.ext fun _ _ => rfl))))) x
omit I T L in
theorem jets : c.Jets where
  ex _ hz w := (nonempty_jetsOnAllBranches hz w).map JetsOnAllBranches.toJD
  jet := JD.jet
  sheet D o _ _ := D.sheet_intertwines_sheetMatrix o
  shM_mul o _ _ _ := shM_mul o
  rd_eq := readingMatrix_eq_sheet
  val _ hz _ _ _ _ h F _ := val' hz h F
  low _ hz _ _ _ _ _ _ h F O L B _ _ _ := low' hz h F O L B
  rep _ hz _ _ _ _ h F _ _ _ _ r := ⟨(rep' hz h F r).1, fun y x V => ⟨(rep' hz h F r).2 y x V, (rep' hz h F r.eps).2 y x V⟩⟩
  cst _ _ _ _ := cst'
  tame _ _ _ hz _ _ _ := tame' hz
  both _ _ _ u := ⟨quasiInvertible_both_of_unimodular u, fun _ _ => both_tame u, both_comm⟩
  at' _ I _ _ _ T L α := ⟨α.fil hC I T, α.ord hC I T L, α.tw hC I T L, fun _ _ => α.see_eq_act_reduction, α.mv_eq hC I T L⟩
omit hC I T L in
theorem ind_iso {ι : ExponentialSizeIndexSets c.b} : Iso (ind c.S (c := c) (M := ι)) ∧ ∀ H, Bud c.b H → ∀ w ∈ c.g.K.K H ι, ind c.S w ∈ c.g.K.K H _ := by
  have q : c.S.AsymptoticMatrixCondition (ι := ι.mul c.Fx) (κ := c.Fx.mul ι) fun _ => mx _ Prod.swap := UltrafilterModuleSystem.AsymptoticMatrixCondition.equiv (ι := ι.mul c.Fx) (κ := c.Fx.mul ι) fun _ => Equiv.prodComm ..
  refine ⟨(c.lw.op_iso _ q).1.comp (c.lw.cp_iso _), fun H B w m => ?_⟩
  have p : (fun j => PeriodBoundConeSystems.up (mx (𝓞 K) Prod.swap) : Mat (fun _ => K) (c.Fx.mul ι) (ι.mul c.Fx)) = fun _ => mx _ Prod.swap := funext fun _ => MumfordTateTateForms.N.map_functionMatrix _ _
  have := c.g.hK.int_mem H (ι.mul c.Fx) (c.Fx.mul ι) (fun _ => mx _ Prod.swap) 0 B (q.nr (UltrafilterModuleSystem.AreNearMatrices.of_eq (.of_forall (congrFun p.symm))))
    (.of_forall fun j a a' σ => by rw [mx]; split_ifs <;> simp)
  exact Set.mem_of_eq_of_mem (congrArg (c.S.op · _) p.symm) ((this _).2 (c.g.hK.cp_mem _ _ _ _ B w m))
theorem At.sees : Tame α.et (rd v α.z α.o) ∧ IsoOn (Lo (v := v) s e) α.see ∧ IsoOn (K₁ v) α.pl ∧
    ∀ y y' : c.S.X (c.SideAuxiliaryType (P v) e), Fam e y → Fam e y' → (∃ z, c.bk.Val α.Ψ y z) ∧ nrm (α.see y) = nrm y ∧ dist (α.see y) (α.see y') ≤ dist y y' := by
  have t := (α.tw hC I T L).1
  have i := (α.E.act_iso _ t).1
  have B := α.ok.2.2.2.2.2.2.1
  have N := α.num hC I T
  have n : ∀ y : c.S.X (c.SideAuxiliaryType (P v) e), Fam e y → nrm (α.see y) = nrm y := fun y f => by
    obtain ⟨x, x', V, V', d⟩ := α.val hC I T f (c.bk.cn _ e f.1).1.zero
    have := (c.bk.ren _ _ _ 1 0 V).2
    rw [show (0 : ℝ≥0) • y = 0 from nrm_eq_zero.1 (by simp [nrm_smul]), show (0 : ℝ≥0) • x = 0 from nrm_eq_zero.1 (by simp [nrm_smul])] at this
    rwa [α.see_eq_act_reduction V, i.nrm_eq, ((α.E.red_lip _).2 x).1, nrm, ← val_uniq V' this]
  have G := c.bk.cn (FrameProductIndex v) e (T.good hC I)
  have p : ∀ w ∈ K₁ v, c.S.cp 1 (ind c.S w) ∈ c.g.K.K α.et ((FrameProductIndex v).mul (c.Gx.mul α.o.ix)) := fun w m => c.g.hK.cp_mem _ _ _ _ B _ (ind_iso.2 _ B w (Rc.boundCone_subset B 1
    ((N.and c.τ_pos).mono fun j a => by
      rw [one_mul, Nat.cast_mul, Nat.cast_pow]
      exact (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (Nat.one_le_cast.2 a.2) (show 2 ≤ 3 by omega)) (Nat.cast_nonneg _)).trans a.1.2.2.2.2.2.1) _ m))
  have i' := (c.lw.cp_iso (ν := c.Gx.mul α.o.ix) 1).comp (ind_iso (ι := P v)).1
  refine ⟨t, See.isoOn ⟨G.2.inter (c.isClosed_boundCone _ _), G.1.inter (c.isCone_boundCone _ _), fun y m => n y m.1, fun y m y' m' => ?_⟩,
    See.isoOn ⟨c.isClosed_boundCone _ _, c.isCone_boundCone _ _, fun w _ => ((α.E.red_lip _).2 _).1.trans (i'.nrm_eq w), fun w m w' m' =>
      ((α.E.red_iso _).2 _ (p w m) _ (p w' m')).1.trans (i'.dist_eq w w')⟩, fun y y' f f' => ?_⟩
  · obtain ⟨x, x', V, V', d⟩ := α.val hC I T m.1 m'.1
    have k := fun y x (V : c.bk.Val α.Ψ y x) (m : y ∈ Lo (v := v) s e) => low' α.mem α.ok.2.1 (α.fil hC I T) (α.ord hC I T L) α.ok.2.2.2.1 B V
      (Rc.boundCone_subset B 1 (N.mono fun j a => by simpa using a.2.2.2.1) _ m.2)
    rw [α.see_eq_act_reduction V, α.see_eq_act_reduction V', i.dist_eq, ((α.E.red_iso _).2 _ (k _ _ V m) _ (k _ _ V' m')).1, d]
  · obtain ⟨x, x', V, V', d⟩ := α.val hC I T f f'
    exact ⟨⟨x, V⟩, n y f, by rw [α.see_eq_act_reduction V, α.see_eq_act_reduction V', i.dist_eq, ← d]; simpa using (α.E.red_lip _).1.dist_le_mul x x'⟩
theorem At.see_rename_comm (r) (y : c.S.X (c.SideAuxiliaryType (P v) e)) (f : Fam e y) : α.see (c.S.ren r y) = α.E.ren r (α.see y) := by
  obtain ⟨x, -, V, -⟩ := α.val hC I T f f
  rw [α.see_eq_act_reduction V, α.see_eq_act_reduction (c.bk.ren _ _ _ r 1 V).1, α.E.rename_action_comm _ _ _ (α.tw hC I T L).1, (α.E.rename_iso _ r 1).2.2]; rfl
theorem At.cen {h : c.IntegralMapPair} (u : Cen h) (y) (f : Fam e y) : α.see (o₂ c.S e (both v K h) y) = α.E.act (ι := (FrameProductIndex v).mul (c.Gx.mul α.o.ix)) (κ := (FrameProductIndex v).mul (c.Gx.mul α.o.ix))
    (fun j => both v ℂ h j ⊗ₖ (1 : Matrix ((c.Gx.mul α.o.ix).ι j) ((c.Gx.mul α.o.ix).ι j) ℂ)) (α.see y) := by
  obtain ⟨x, -, V, -⟩ := α.val hC I T f f
  rw [α.see_eq_act_reduction V, α.see_eq_act_reduction ((cst' _ _ y f.1 (quasiInvertible_both_of_unimodular u.1)).2 x V)]
  exact α.read hC I T L (α.bt hC I T u.1 _) ((both_comm u α.z α.o).mono fun j a => a.eq.symm.trans (congrArg _ (both_kron _ j).symm)) x
theorem carrier_of_mem_of_forall_index (w) (m : w ∈ K₁ v) (h : ∀ σ : ∀ j, c.Gx.ι j, o₁ c.S (ι := c.Fx) (κ := c.Fx) (P v) (fun j => c.pm K (θ j (σ j))) (ind c.S w) = ind c.S w)
    (h' : ∀ (o : c.CommutativeCoefficients₂ fun _ => K) (t : ∀ j, (Mx g (o.𝔞 j))ˣ × (o.𝔞 j)ˣ), c.S.op (o.on (M := P v) fun j => tq v j (tens (t j).1.1 (t j).2.1)) (c.S.cp 1 w) = c.S.cp 1 w) :
    Car s M w (cn c.S e w) := by
  have G := T.good hC I
  obtain ⟨Ψ, -⟩ := full_ex' G
  have B := c.heightBound_admissible (s * c.τ ^ 3)
  exact ⟨⟨(c.bk.into _ _ _ (c.bk.const Ψ _ G)).1, c.g.hK.cp_mem _ _ _ _ B _ (c.g.hK.cp_mem _ _ _ _ B _ (ind_iso.2 _ B w (Rc.boundedElements_mono 1 ((T.ge I).mono fun j a =>
    (Nat.mul_le_mul ((Nat.le_mul_of_pos_right _ a.2.2).trans a.2.1) (Nat.pow_le_pow_right a.2.2 (show 2 ≤ 3 by omega))).trans_eq (one_mul _).symm) _ m)))⟩,
    fun α => (α.see_eq_act_reduction (c.bk.const α.Ψ _ G)).trans (action_on_reading α.E α.mem (α.ord hC I T L) α.ok.2.2.2.1 ((α.num hC I T).mono fun _ a => a.2.2.2.2.1) α.ok.2.2.2.2.2.2.1 h h')⟩
theorem ex_at (l : Le' (c := c) 8 (s ·) (M ·)) (z) (hz : z ∈ c.Z) : ∃ α : At (c := c) s M, α.z = z := by
  have N : ∀ᶠ j in c.UU, 0 < s j ∧ ∀ i i', i ≤ i' → (s j * c.τ j ^ i : ℝ) ≤ s j * c.τ j ^ i' := (T.ge I).mono fun j a =>
    ⟨(pow_pos a.2.2 _).trans_le a.1, fun _ _ h => mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (Nat.one_le_cast.2 a.2.2) h) (Nat.cast_nonneg _)⟩
  obtain ⟨o, so⟩ := c.ex_sd (Fin n) (m := fun j => s j * c.τ j ^ 4) (i := c.lam) (by
    filter_upwards [N, l, L, c.τ_pos] with j a p q t
    rw [pow_zero, mul_one] at q
    exact ⟨mul_pos a.1 (pow_pos t _), by exact_mod_cast ((a.2 4 8 (by omega)).trans p).trans q⟩)
  obtain ⟨D⟩ := nonempty_jetsOnAllBranches hz 0
  let et := fun j => max (c.b.H₀ j ^ 2) (s j * c.τ j ^ 7)
  let r := fun j => max (et j) (s j * c.τ j ^ 8)
  have k : ∀ᶠ j in c.UU, et j = s j * c.τ j ^ 7 ∧ r j = s j * c.τ j ^ 8 := (N.and (T.H₀ hC I)).mono fun j a =>
    have b : et j = _ := max_eq_right (a.2.trans (by simpa using a.1.2 0 7 (by omega))); ⟨b, max_eq_right (b.trans_le (a.1.2 7 8 (by omega)))⟩
  have B : Bud c.b et := fun _ => le_max_left _ _
  have q : ∀ j, et j ≤ r j := fun _ => le_max_left _ _
  have u : Lil c.b et r := littleO_of_eventually_le (fun j => (GK.H_le B j).2) 1 (k.mono fun j a => ⟨by rw [a.1, a.2]; exact le_of_eq (by ring),
    (zero_lt_one.trans_le ((c.b.ge j).trans (GK.H_le B j).1)).trans_le (q j)⟩)
  obtain ⟨E⟩ := one_complex_place _ _ _ _ _ c.g.m c.g.hK _ et r c.I_mem B q u
  exact ⟨⟨z, hz, o, _, D.mo o, et, r, E, so, (D.jet o).1, .of_forall fun j => by simp, k.mono fun j a => by rw [a.1]; push_cast; exact le_of_eq (by ring), u,
    (k.and l).mono fun j a => by rw [pow_zero, mul_one, a.1.2]; exact a.2, B, q⟩, rfl⟩
omit L
theorem bijOn_family_low_of_unimodular {h : c.IntegralMapPair} (u : IntegralMapPairCondition h) : Iso (o₂ c.S e (both v K h)) ∧ Set.BijOn (o₂ c.S e (both v K h)) {y | Fam e y} {y | Fam e y} ∧
    Set.BijOn (o₂ c.S e (both v K h)) (Lo s e) (Lo s e) := by
  obtain ⟨Ψ, -⟩ := full_ex' (T.good hC I)
  have i := c.lw.op_iso _ (c.lw.quasiIso_kronecker _ _ (c.lw.quasiIso_kronecker _ _ (quasiInvertible_both_of_unimodular (v := v) u) (UltrafilterModuleSystem.AsymptoticMatrixCondition.one (ι := c.β))) (UltrafilterModuleSystem.AsymptoticMatrixCondition.one (ι := e.ix)))
  have b : ∀ U : Set _, (∀ y, o₂ c.S e (both v K h) y ∈ U ↔ y ∈ U) → Set.BijOn (o₂ c.S e (both v K h)) U U := fun U a =>
    ⟨fun y => (a y).2, i.1.1.injective.injOn, fun y m => let ⟨x, q⟩ := i.2 y; ⟨x, (a x).1 (Set.mem_of_eq_of_mem q m), q⟩⟩
  exact ⟨i.1, b _ fun y => (cst' Ψ _ y (T.good hC I) (quasiInvertible_both_of_unimodular u)).1, b _ (unimodular_action_mem_low_iff hC I T u)⟩
theorem carrier_of_thin_of_le {e' s' w} {y : c.S.X (c.SideAuxiliaryType (P v) e)} {y' : c.S.X (c.SideAuxiliaryType (P v) e')} (T' : Thin v e' s') (l : Le' (c := c) 0 (s ·) (s' ·)) (u : Up y y') (a : Car s M w y) :
    Car s' M w y' := by
  have G := T'.good hC I
  have f' := up_fam u G
  obtain ⟨f, r, q, rfl⟩ := u
  have l : ∀ᶠ j in c.UU, s j ≤ s' j := l.mono fun _ a => by simpa using a
  have B := c.heightBound_admissible (s' * c.τ ^ 3)
  have p : (fun j => PeriodBoundConeSystems.up (bM (fun _ => 𝓞 K) ((FrameProductIndex v).mul c.β) e' e r j)) = bM (fun _ => K) ((FrameProductIndex v).mul c.β) e' e r := by
    ext j x y; rw [PeriodBoundConeSystems.up, map_apply, blockMatrix_apply_ite, blockMatrix_apply_ite]; split_ifs <;> simp
  have := c.g.hK.int_mem _ _ _ (bM (fun _ => 𝓞 K) ((FrameProductIndex v).mul c.β) e' e r) 0 B (q.nr (UltrafilterModuleSystem.AreNearMatrices.of_eq (.of_forall (congrFun p.symm)))) (.of_forall fun j a a' σ => by rw [blockMatrix_apply_ite]; split_ifs <;> simp)
  refine ⟨⟨f', Set.mem_of_eq_of_mem (congrArg (c.S.op · _) p.symm) ((this _).2 (c.g.hK.cp_mem _ _ _ _ B _
    (Rc.boundedElements_mono 1 (l.mono fun j a => (Nat.mul_le_mul_right _ a).trans_eq (one_mul _).symm) _ a.1.2)))⟩, fun α => ?_⟩
  let α' : At (c := c) s M := { α with ok := ⟨α.ok.1, α.ok.2.1, (α.ok.2.2.1.and l).mono fun j a =>
    (mul_le_mul_of_nonneg_right (Nat.cast_le.2 a.2) (by positivity)).trans a.1, α.ok.2.2.2⟩ }
  obtain ⟨x, -, V, -⟩ := α'.val hC I T f f
  exact (α.see_eq_act_reduction ((c.bk.up _ _ _ f.1 G q).1 V)).trans ((α'.see_eq_act_reduction V).symm.trans (a.2 α'))
end Cx
theorem jetProperty_holds : JetProperty := fun _ _ _ _ _ => .of_forall fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ e h => Cx.jets (e ▸ h)

end TranscendenceDegreeOne.E
