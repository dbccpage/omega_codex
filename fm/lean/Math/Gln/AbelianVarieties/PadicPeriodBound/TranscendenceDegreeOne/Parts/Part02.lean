import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.Analysis.Carriers.ProjectionsInCone
import Gln.AbelianVarieties.PadicPeriodBound.JetModuleSystems.JetHull.LimitStatements
import Gln.AbelianVarieties.PadicPeriodBound.ConeSystems.IndexEmbeddings
import Gln.AbelianVarieties.PadicPeriodBound.ConeSystems.PointSystem
import Gln.AbelianVarieties.PadicPeriodBound.HeightLimitLattices.UniformVariables.Laws
import Gln.AbelianVarieties.PadicPeriodBound.HeightLimitLattices.Cells
import Gln.AbelianVarieties.PadicPeriodBound.HeightLimitLattices.Partitions.Entropy
import Gln.AbcConjecture.Foundations.JetTheory.IndependenceClass

open Filter Topology Matrix Fintype
open scoped NNReal Kronecker
noncomputable section
namespace TranscendenceDegreeOne.E.Ca
open AbcFoundations HCone HeightLimitLattices HeightLimitLattices.Gr HeightLimitLattices.WF PeriodBoundConeSystems HadamardCones
open JetTheory (NameSampleSpace Ren coord variableMap₂ Loc Indep IndepF FunOf SameLaw pair CoordinateRestriction₂)
abbrev Vr (Γ : ℕ → Type) := ∀ j, NameSampleSpace → Γ j
structure Ut (b : Base) where
  t : ℕ → ℝ
  nn : ∀ j, 0 ≤ t j
  top : Tendsto t b.U atTop
variable {Γ Δ Θ : ℕ → Type} {b : Base} {s : Ut b} {F k : ℕ → Type} [∀ j, Field (F j)] [∀ j, Field (k j)] {W : ∀ j, LeveledPartitionPartyModel (F j)}
  {S : Sys W b k} {ι κ ν : ExponentialSizeIndexSets b} {Y Y₁ : Vr Γ} {Y' : Vr Δ}
local notation "𝓤" => (Base.U b : Filter ℕ)
local notation "Hh" => JetTheory.H
abbrev pr2 (Y : Vr Γ) (Y' : Vr Δ) : Vr fun j => Γ j × Δ j := fun j => pair (Y j) (Y' j)
abbrev vm (g : ℕ → Ren) (Y : Vr Γ) : Vr Γ := fun j => variableMap₂ (g j) (Y j)
def Ut.Sm (s : Ut b) (Y : Vr Γ) : Prop := ∃ C : ℝ, ∀ᶠ j in 𝓤, Loc (Y j) ∧ Hh (Y j) ≤ C * s.t j
def Ut.SmU (s : Ut b) {P : ℕ → Type} (Y : ∀ j, P j → NameSampleSpace → Γ j) : Prop := ∃ C : ℝ, ∀ᶠ j in 𝓤, ∀ a, Loc (Y j a) ∧ Hh (Y j a) ≤ C * s.t j
def Ut.Lo (s : Ut b) (f : ℕ → ℝ) : Prop := Tendsto (fun j => f j / s.t j) 𝓤 (𝓝 0)
abbrev Ut.w (s : Ut b) (j : ℕ) : ℝ≥0 := JetModuleSystems.U.sc (s.t j)
def Ut.fz (s : Ut b) {F Γ : Type} [Field F] (W : LeveledPartitionPartyModel F) (j : ℕ) (Y : NameSampleSpace → Γ) : W.M.F := s.w j • W.F (LeveledPartitionParty.F (Setoid.ker Y))
def Ut.pt (s : Ut b) (S : Sys W b k) (ι : ExponentialSizeIndexSets b) (Y : Vr Γ) : S.X ι := S.par fun j _ => s.fz (W j) j (Y j)
theorem Ut.pt_eq : s.pt S ι Y = S.par fun j _ => JetModuleSystems.U.sc (s.t j) • JetTheory.FZ (W j) (Y j) := rfl
abbrev Dt {Γ Δ : Type} (m : ℕ) (Y : NameSampleSpace → Γ) (Y' : NameSampleSpace → Δ) : Prop := Det m (Setoid.ker Y) (Setoid.ker Y')
theorem Ut.pos (s : Ut b) : ∀ᶠ j in 𝓤, 0 < s.t j := s.top.eventually_gt_atTop 0
theorem Ut.w_sq (s : Ut b) (j) : (s.w j : ℝ) ^ 2 = (s.t j)⁻¹ := by simp [JetModuleSystems.U.sc, Real.sq_sqrt, s.nn j]
open JetTheory.FiniteVariables
theorem plus_ker {Γ : Type} {Y : NameSampleSpace → Γ} (l : Loc Y) : (LeveledPartitionParty.F (Setoid.ker Y)).Plus := l.imp fun _ d => LeveledPartitionParty.isOn_F (JetTheory.dependsOn_iff_on.1 d)
theorem ker_pair {Γ Δ : Type} (Y : NameSampleSpace → Γ) (Y' : NameSampleSpace → Δ) : Setoid.ker (pair Y Y') = Setoid.ker Y ⊓ Setoid.ker Y' := Setoid.ext fun _ _ => Prod.ext_iff
theorem loc_unit : Loc fun _ : NameSampleSpace => () := ⟨∅, fun _ _ _ => rfl⟩
theorem H_congr {Γ Δ : Type} {Y : NameSampleSpace → Γ} {Y' : NameSampleSpace → Δ} (l : Loc Y) (a : FunOf Y Y') (b : FunOf Y' Y) : Hh Y = Hh Y' :=
  le_antisymm (JetTheory.H_mono (l.funOf b) a) (JetTheory.H_mono l b)
theorem fz_dist {F Γ Δ : Type} [Field F] (W : LeveledPartitionPartyModel F) (j) {Y : NameSampleSpace → Γ} {Y' : NameSampleSpace → Δ} (l : Loc Y) (l' : Loc Y') :
    dist (s.fz W j Y) (s.fz W j Y') ^ 2 ≤ 2 * ((2 * Hh (pair Y Y') - Hh Y - Hh Y') / s.t j) ∧ (FunOf Y' Y ∨ Indep Y Y' →
      dist (s.fz W j Y) (s.fz W j Y') ^ 2 = (2 * Hh (pair Y Y') - Hh Y - Hh Y') / s.t j) := by
  have a := JetTheory.H_mono (l.pair l') (funOf_fst Y Y'); have a' := JetTheory.H_mono (l.pair l') (funOf_snd Y Y')
  have e := fun i : Indep Y Y' => i.H
  obtain ⟨I, d, d'⟩ := exists_common₂ l l'
  rw [JetTheory.H_eq_ent d, JetTheory.H_eq_ent d', JetTheory.H_eq_ent (dependsOn_pair' d d'), ker_pair] at *
  have o := JetTheory.dependsOn_iff_on.1 d; have o' := JetTheory.dependsOn_iff_on.1 d'
  rw [Ut.fz, Ut.fz, HCone.dist_smul, mul_pow, s.w_sq, div_eq_inv_mul, mul_left_comm]
  refine ⟨mul_le_mul_of_nonneg_left ((pow_le_pow_left₀ dist_nonneg (W.dist_F_le o o') 2).trans (add_sq_le.trans_eq ?_)) (inv_nonneg.2 (s.nn j)),
    fun h => by rw [W.dist_F_sq o o' (h.imp id fun i => .inr (e i))]⟩
  rw [Real.sq_sqrt (sub_nonneg.2 a), Real.sq_sqrt (sub_nonneg.2 a')]; ring
theorem fz_unit {F : Type} [Field F] (W : LeveledPartitionPartyModel F) (j) : s.fz W j (fun _ => ()) = 0 := by
  rw [Ut.fz, show Setoid.ker (fun _ : NameSampleSpace => ()) = ⊤ from Setoid.ext fun _ _ => by simp [Setoid.ker_def], show W.F (LeveledPartitionParty.F ⊤) = 0 from W.F_zero]; simp
theorem H_vmv {Γ : Type} {Y : NameSampleSpace → Γ} (l : Loc Y) (g) : Hh (variableMap₂ g Y) = Hh Y := finsum_congr fun c => congrArg _ (sameLaw_varMove l g c)
theorem fz_congr {F Γ Δ : Type} [Field F] (W : LeveledPartitionPartyModel F) (j) {Y : NameSampleSpace → Γ} {Y' : NameSampleSpace → Δ} (a : FunOf Y Y' ∧ FunOf Y' Y) : s.fz W j Y = s.fz W j Y' := by
  rw [Ut.fz, show Setoid.ker Y = Setoid.ker Y' from Setoid.ext fun _ _ => ⟨a.2 _ _, a.1 _ _⟩, Ut.fz]
theorem H_le_log {Γ : Type} {Y : NameSampleSpace → Γ} (l : Loc Y) {m : ℕ} (h : (Set.range Y).ncard ≤ m) : Hh Y ≤ Real.log m := by
  obtain ⟨I, d⟩ := id l
  haveI := l.finite_range.fintype
  rw [entropy_eq_finiteEntropy_extend d]
  refine ((FiniteEntropy₂.H_congr (Z := fun x => (⟨_, _, rfl⟩ : Set.range Y)) fun _ _ => Subtype.ext_iff).le.trans (FiniteEntropy₂.H_le_log_card _)).trans ?_
  exact Real.log_le_log (Nat.cast_pos.2 card_pos) (Nat.cast_le.2 (by rwa [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]))
theorem parts_lemma15 {Γ Δ : Type} {Y : NameSampleSpace → Γ} {Y' : NameSampleSpace → Δ} {m : ℕ} (l : Loc Y) (l' : Loc Y') (h : Dt m Y Y') : Hh (pair Y Y') ≤ Hh Y + Real.log m := by
  obtain ⟨I, d, d'⟩ := exists_common₂ l l'
  have := Det.H_le (Y := Setoid.ker fun x : OmI I => Y (extend I x)) (det_ker_iff (f := fun x : OmI I => Y' (extend I x)).2 fun x =>
    (det_ker_iff.1 h (extend I x)).imp fun _ a => ⟨a.1, fun x' e => a.2 _ e⟩)
  rw [entropy_eq_finiteEntropy_extend d, entropy_eq_finiteEntropy_extend (dependsOn_pair' d d')]
  convert this using 1
  · exact FiniteEntropy₂.H_congr fun _ _ => Quotient.eq.trans ⟨fun a => Prod.ext a.1 a.2, fun a => ⟨congrArg Prod.fst a, congrArg Prod.snd a⟩⟩
  · exact congrArg (· + _) (FiniteEntropy₂.H_congr fun _ _ => Quotient.eq)
theorem H_unit : Hh (fun _ : NameSampleSpace => ()) = 0 := le_antisymm (by simpa using H_le_log loc_unit (m := 1) (by simp)) (JetTheory.H_nonneg _)
theorem fz_nrm {F Γ : Type} [Field F] (W : LeveledPartitionPartyModel F) (j) {Y : NameSampleSpace → Γ} (l : Loc Y) : nrm (s.fz W j Y) ^ 2 = Hh Y / s.t j := by
  rw [nrm, ← fz_unit (s := s) W j, (fz_dist W j l loc_unit).2 (.inl fun _ _ _ => rfl), H_unit,
    ← H_congr l (funOf_fst _ _) fun _ _ e => Prod.ext e rfl]; ring
theorem Ut.sm_card [∀ j, Fintype (Γ j)] {C : ℝ} (h : ∀ᶠ j in 𝓤, Loc (Y j) ∧ Real.log (card (Γ j)) ≤ C * s.t j) : s.Sm Y := ⟨C, h.mono fun j a => ⟨a.1, (H_le_log a.1 (by
    simpa using Set.ncard_le_ncard (Set.subset_univ (Set.range (Y j))))).trans a.2⟩⟩
theorem Ut.Sm.mono (h : s.Sm Y) (f : ∀ᶠ j in 𝓤, FunOf (Y' j) (Y j)) : s.Sm Y' := h.imp fun _ h => (h.and f).mono fun _ a => ⟨a.1.1.funOf a.2, (JetTheory.H_mono a.1.1 a.2).trans a.1.2⟩
theorem Ut.Sm.pair (h : s.Sm Y) (h' : s.Sm Y') : s.Sm (pr2 Y Y') := let ⟨C, a⟩ := h; let ⟨C', a'⟩ := h'
  ⟨C + C', (a.and a').mono fun _ a => ⟨a.1.1.pair a.2.1, (JetTheory.H_pair_le a.1.1 a.2.1).trans (by linarith [a.1.2, a.2.2])⟩⟩
theorem Ut.Sm.vm (h : s.Sm Y) (g) : s.Sm (vm g Y) := h.imp fun _ h => h.mono fun _ a => ⟨a.1.variableMap₅ _, (H_vmv a.1 _).trans_le a.2⟩
theorem Ut.Sm.loc (h : s.Sm Y) : ∀ᶠ j in 𝓤, Loc (Y j) := h.choose_spec.mono fun _ a => a.1
theorem Ut.Sm.smU (h : s.Sm Y) {P : ℕ → Type} (g : ∀ j, P j → Ren) : s.SmU fun j a => variableMap₂ (g j a) (Y j) := h.imp fun _ h => h.mono fun _ a _ => ⟨a.1.variableMap₅ _, (H_vmv a.1 _).trans_le a.2⟩
theorem fz_le {F Γ : Type} [Field F] (W : LeveledPartitionPartyModel F) {j C} {Y : NameSampleSpace → Γ} (l : Loc Y ∧ Hh Y ≤ C * s.t j) (p : 0 < s.t j) : nrm (s.fz W j Y) ≤ √C :=
  Real.le_sqrt_of_sq_le ((fz_nrm W j l.1).trans_le ((div_le_iff₀ p).2 l.2))
theorem Ut.SmU.tight {Y : ∀ j, ι.ι j → NameSampleSpace → Γ j} (h : s.SmU Y) : Tight W fun j a => s.fz (W j) j (Y j a) := fun ε e => by
  obtain ⟨C, h⟩ := h
  obtain ⟨a, ha⟩ := uniform_variable_laws.2.2 (√C) ε e
  exact ⟨a, (h.and s.pos).mono fun j h p => ha _ _ _ _ (plus_ker (h.1 p).1) (fz_le _ (h.1 p) h.2)⟩
theorem Ut.SmU.par {A : Arith} {P : ℕ → Type} {Y : ∀ j, P j → NameSampleSpace → Γ j} (h : s.SmU Y) :
    Par b fun j a => s.fz A.toLeveledPartitionPartyModel j (Y j a) := let ⟨C, h⟩ := h; ⟨√C, (h.and s.pos).mono fun _ h p => ⟨⟨_, _, plus_ker (h.1 p).1, rfl⟩, fz_le _ (h.1 p) h.2⟩⟩
theorem Ut.Sm.tight (h : s.Sm Y) : Tight W (ι := ι) fun j _ => s.fz (W j) j (Y j) := (h.smU fun _ _ => 1).tight
theorem mv_fz {F Γ : Type} [Field F] (W : LeveledPartitionPartyModel F) (j g) {Y : NameSampleSpace → Γ} (l : Loc Y) : W.mv g (s.fz W j Y) = s.fz W j (variableMap₂ g Y) := by rw [Ut.fz, W.mv_smul, W.mv_F g (plus_ker l)]; exact congrArg (fun x => s.w j • W.F x) (funext fun t => by
    simp only [LeveledPartitionParty.move, LeveledPartitionParty.F]; split_ifs
    exacts [Setoid.ext fun _ _ => g.1.symm.injective.eq_iff, rfl, rfl])
theorem red_fz {Γ : Type} (A : Arith) (p j) {Y : NameSampleSpace → Γ} (l : Loc Y) : A.reduceFiltration p (s.fz A.toLeveledPartitionPartyModel j Y) = s.fz (A.res p) j Y := (Fil.mapVal_smul _ _ _ _ _).trans (congrArg _ (A.reduceFiltration_F _ (plus_ker l)))
theorem par_ent {Y : ∀ j, ι.ι j → NameSampleSpace → Γ j} {Y' : ∀ j, ι.ι j → NameSampleSpace → Δ j} (h : s.SmU Y) (h' : s.SmU Y') (e : ∀ ε > 0, ∀ᶠ j in 𝓤, ∀ a,
    2 * Hh (pair (Y j a) (Y' j a)) - Hh (Y j a) - Hh (Y' j a) ≤ ε * s.t j) :
    S.par (fun j a => s.fz (W j) j (Y j a)) = S.par fun j a => s.fz (W j) j (Y' j a) := by
  refine dist_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm (le_of_forall_pos_le_add fun ε p =>
    le_of_tendsto (S.par_dist _ _ h.tight h'.tight) ?_) (sq_nonneg _)))
  filter_upwards [e _ (half_pos p), h.choose_spec, h'.choose_spec, s.pos] with j a l l' tp
  rw [div_le_iff₀ (ι.pos j), zero_add, mul_comm, ← nsmul_eq_mul]
  exact Finset.sum_le_card_nsmul _ _ _ fun q _ => (fz_dist _ j (l q).1 (l' q).1).1.trans (by linarith [(div_le_iff₀ tp).2 (a q)])
theorem par_det {Y : ∀ j, ι.ι j → NameSampleSpace → Γ j} {Y' : ∀ j, ι.ι j → NameSampleSpace → Δ j} (h : s.SmU Y) {m : ℕ → ℕ} (o : s.Lo fun j => Real.log (m j))
    (e : ∀ᶠ j in 𝓤, ∀ a, Loc (Y' j a) ∧ Dt (m j) (Y j a) (Y' j a) ∧ Dt (m j) (Y' j a) (Y j a)) :
    S.par (fun j a => s.fz (W j) j (Y j a)) = S.par fun j a => s.fz (W j) j (Y' j a) := by
  have k : ∀ ε > 0, ∀ᶠ j in 𝓤, ∀ a, Hh (pair (Y j a) (Y' j a)) ≤ Hh (Y j a) + ε * s.t j ∧ Hh (pair (Y j a) (Y' j a)) ≤ Hh (Y' j a) + ε * s.t j := fun ε p => by
    filter_upwards [e, h.choose_spec, o.eventually (gt_mem_nhds p), s.pos] with j a l c tp q
    have := (div_lt_iff₀ tp).1 c
    have b := JetTheory.H_mono ((a q).1.pair (l q).1) (Z' := pair (Y j q) (Y' j q)) fun _ _ e => congrArg Prod.swap e
    exact ⟨by linarith [parts_lemma15 (l q).1 (a q).1 (a q).2.1], by linarith [parts_lemma15 (a q).1 (l q).1 (a q).2.2]⟩
  refine par_ent h ⟨h.choose + 1, ?_⟩ fun ε p => (k _ (half_pos p)).mono fun j a q => by linarith [(a q).1, (a q).2]
  filter_upwards [e, h.choose_spec, k 1 one_pos] with j a l c q
  exact ⟨(a q).1, by linarith [(c q).1, (l q).2, JetTheory.H_mono ((l q).1.pair (a q).1) (funOf_snd _ _)]⟩
theorem pt_det (h : s.Sm Y) {m : ℕ → ℕ} (o : s.Lo fun j => Real.log (m j))
    (e : ∀ᶠ j in 𝓤, Loc (Y' j) ∧ Dt (m j) (Y j) (Y' j) ∧ Dt (m j) (Y' j) (Y j)) : s.pt S ι Y = s.pt S ι Y' := par_det (h.smU fun _ _ => 1) o (e.mono fun _ a _ => a)
theorem pt_congr (h : s.Sm Y) (e : ∀ᶠ j in 𝓤, FunOf (Y j) (Y' j) ∧ FunOf (Y' j) (Y j)) : s.pt S ι Y = s.pt S ι Y' := S.par_congr h.tight (e.mono fun j a => funext fun _ => fz_congr _ j a)
theorem pt_dist (h : s.Sm Y) (h' : s.Sm Y') : Tendsto (fun j => dist (s.fz (W j) j (Y j)) (s.fz (W j) j (Y' j)) ^ 2) 𝓤
    (𝓝 (dist (s.pt S ι Y) (s.pt S ι Y') ^ 2)) := (S.par_dist _ _ h.tight h'.tight).congr fun j => by simp
theorem sm_unit : s.Sm fun _ _ => () := ⟨0, .of_forall fun _ => ⟨loc_unit, by simp [H_unit]⟩⟩
theorem pt_unit : s.pt S ι (fun _ _ => ()) = 0 := by
  have := S.par_smul 0 _ ((sm_unit (s := s)).tight (ι := ι))
  simp only [HCone.zero_smul] at this
  rw [← this]; exact congrArg S.par (funext₂ fun j _ => fz_unit _ j)
theorem pt_nrm (h : s.Sm Y) : Tendsto (fun j => Hh (Y j) / s.t j) 𝓤 (𝓝 (nrm (s.pt S ι Y) ^ 2)) := by
  rw [nrm, ← pt_unit]; exact (pt_dist h sm_unit).congr' (h.loc.mono fun j a => by simp only [fz_unit]; exact fz_nrm _ j a)
theorem pt_nrm_unif [∀ j, Fintype (Γ j)] (u : ∀ᶠ j in 𝓤, JetTheory.Unif (Y j)) {c : ℝ}
    (h : Tendsto (fun j => Real.log (card (Γ j)) / s.t j) 𝓤 (𝓝 c)) : s.Sm Y ∧ nrm (s.pt S ι Y) ^ 2 = c := by
  have m : s.Sm Y := Ut.sm_card (C := c + 1) (((u.and (h.eventually (gt_mem_nhds (lt_add_one c)))).and s.pos).mono fun j ⟨a, tp⟩ =>
    ⟨a.1.1, ((div_lt_iff₀ tp).1 a.2).le⟩)
  exact ⟨m, tendsto_nhds_unique (pt_nrm m) (h.congr' (u.mono fun j a => by simp only [a.H]))⟩
theorem parts_lemma123 (h : s.Sm Y) (h' : s.Sm Y') (f : ∀ᶠ j in 𝓤, FunOf (Y' j) (Y j) ∨ Indep (Y j) (Y' j)) :
    ip (s.pt S ι Y) (s.pt S ι Y') = nrm (s.pt S ι Y) ^ 2 + nrm (s.pt S ι Y') ^ 2 - nrm (s.pt S ι (pr2 Y Y')) ^ 2 := by
  have := tendsto_nhds_unique (pt_dist (S := S) (ι := ι) h h') (((((pt_nrm (S := S) (ι := ι) (h.pair h')).const_mul 2).sub
    (pt_nrm (S := S) (ι := ι) h)).sub (pt_nrm (S := S) (ι := ι) h')).congr' (by
      filter_upwards [f, h.loc, h'.loc] with j a l l'
      rw [(fz_dist _ j l l').2 a]; ring))
  rw [dist_sq_eq] at this; linarith
theorem parts_lemma124 (h : s.Sm Y) (f : ∀ᶠ j in 𝓤, FunOf (Y' j) (Y j)) : ip (s.pt S ι Y) (s.pt S ι Y') = nrm (s.pt S ι Y') ^ 2 := by
  rw [parts_lemma123 h (h.mono f) (f.mono fun _ => .inl), ← pt_congr (Y' := pr2 Y Y') h (f.mono fun j a => ⟨funOf_fst _ _, fun _ _ e => Prod.ext e (a _ _ e)⟩)]; ring
theorem pt_indep (h : s.Sm Y) (h' : s.Sm Y') (i : ∀ᶠ j in 𝓤, Indep (Y j) (Y' j)) :
    ip (s.pt S ι Y) (s.pt S ι Y') = 0 ∧ s.pt S ι (pr2 Y Y') = s.pt S ι Y ⊞₂ s.pt S ι Y' := by
  have e := tendsto_nhds_unique (pt_nrm (S := S) (ι := ι) (h.pair h')) (((pt_nrm (S := S) (ι := ι) h).add (pt_nrm (S := S) (ι := ι) h')).congr'
    (i.mono fun j a => by simp only [a.H, add_div]))
  have z : ip (s.pt S ι Y) (s.pt S ι Y') = 0 := by rw [parts_lemma123 h h' (i.mono fun _ => .inr), e, sub_self]
  refine ⟨z, eq_box ((sq_le_sq₀ (nrm_nonneg _) (nrm_nonneg _)).1 (by rw [nrm_box_sq, z, e]; simp)) ?_⟩
  rw [parts_lemma124 (h.pair h') (.of_forall fun _ => funOf_fst _ _), parts_lemma124 (h.pair h') (.of_forall fun _ => funOf_snd _ _), nrm_box_sq, z]; simp
theorem ren_pt (h : s.Sm Y) (g) : S.ren g (s.pt S ι Y) = s.pt S ι (vm g Y) := (S.partition_rename g _ h.tight).trans (S.par_congr (h.vm g).tight (h.loc.mono fun j a => funext fun _ => (mv_fz _ j _ a).symm)).symm
theorem sm_pi {σ : Type} [Fintype σ] {Γ : σ → ℕ → Type} {Y : ∀ α, Vr (Γ α)} (h : ∀ α, s.Sm (Y α)) (J : Finset σ) :
    s.Sm fun j ω (α : J) => Y α j ω := by
  classical
  induction J using Finset.induction_on with
  | empty => exact sm_unit.mono (.of_forall fun _ _ _ _ => funext fun α => absurd α.2 (Finset.notMem_empty _))
  | insert a J _ ih => exact ((h a).pair ih).mono (.of_forall fun _ _ _ e => funext fun ⟨α, m⟩ => by
      rcases Finset.mem_insert.1 m with rfl | m
      exacts [congrArg Prod.fst e, congrFun (congrArg Prod.snd e) ⟨α, m⟩])
theorem op_pt (h : s.Sm Y) {θ : Mat k κ ι} (q : IsQuasiIsomorphism₂ θ) : S.op θ (s.pt S ι Y) = s.pt S κ Y := S.par_op θ _ _ q h.tight h.tight (.of_forall fun _ _ _ _ => rfl)
theorem cp_pt (h : s.Sm Y) {ρ : RenamingFamily ν} (e : ∀ᶠ j in 𝓤, ∀ q, FunOf (variableMap₂ (ρ j q) (Y j)) (Y' j) ∧ FunOf (Y' j) (variableMap₂ (ρ j q) (Y j))) :
    S.cp ρ (s.pt S ι Y) = s.pt S (ι.mul ν) Y' := by
  have t : Tight W (ι := ι.mul ν) _ := (h.smU fun j (a : (ι.mul ν).ι j) => ρ j a.2).tight
  exact (S.partition_copy ρ _ h.tight).trans ((S.par_congr t (h.loc.mono fun j a => funext fun _ => (mv_fz _ j _ a).symm)).symm.trans
    (S.par_congr t (e.mono fun j a => funext fun q => fz_congr _ j (a q.2))))
theorem unif_lin {N : ℕ} [NeZero N] {R R' : Type} [Fintype R] [Fintype R'] [DecidableEq R] [DecidableEq R'] {Z : NameSampleSpace → R → ZMod N}
    (u : JetTheory.Unif Z) {a : Matrix R' R (ZMod N)} (h : Function.Surjective a.mulVec) : JetTheory.Unif fun ω => a *ᵥ Z ω := u.comp (JetTheory.balanced_hom a.mulVecLin.toAddMonoidHom h)
theorem unif_cell {N : ℕ} [NeZero N] {R : Type} [Fintype R] [DecidableEq R] {Z : NameSampleSpace → R → ZMod N} (u : JetTheory.Unif Z) {M : R → ℕ}
    (h : ∀ r, M r ∣ N) : JetTheory.Unif (pair (fun ω r => hi (h r) (Z ω r)) fun ω r => lo (h r) (Z ω r)) := unif_equiv u ((Equiv.piCongrRight fun r => digits (h r)).trans (Equiv.arrowProdEquivProdArrow _ _ _))
theorem exists_fresh {Γ Δ : Type} [Fintype Γ] [Nonempty Γ] {Y : NameSampleSpace → Δ} (l : Loc Y) : ∃ E : NameSampleSpace → Γ, JetTheory.Unif E ∧ Indep E Y := JetTheory.exists_indep Γ l
theorem dt_lin {N : ℕ} [NeZero N] {R R' : Type} [Fintype R] [Fintype R'] (Z : NameSampleSpace → R → ZMod N) (a : Matrix R' R ℤ) {M : R → ℕ} {M' : R' → ℕ}
    {c : ℕ} (h' : ∀ r, M' r ∣ N) (le : ∀ r', ∑ r, |a r' r| * M r ≤ c * M' r') (pos : ∀ r, 0 < M r) :
    Dt ((2 * c + 1) ^ card R') (fun ω => cell M (Z ω)) fun ω => (cell M' (a.map (↑) *ᵥ Z ω),
      fun r' => (a *ᵥ fun r => ((Z ω r).val : ℤ)) r' - ((a.map (↑) *ᵥ Z ω) r').val) := by
  refine (Det.pi (f := fun ω r' => (a *ᵥ fun r => ((Z ω r).val : ℤ)) r' / M' r') fun r' => det_ker_iff.2 fun ω =>
    ⟨Finset.Icc ((a *ᵥ fun r => ((Z ω r).val : ℤ)) r' / M' r' - c) ((a *ᵥ fun r => ((Z ω r).val : ℤ)) r' / M' r' + c), by
      rw [Int.card_Icc]; omega, fun ω' e => ?_⟩).mono_right fun ω ω' e => ?_
  · have p : (0 : ℤ) < M' r' := Nat.cast_pos.2 (Nat.pos_of_dvd_of_pos (h' r') (NeZero.pos N))
    have d : |(a *ᵥ fun r => ((Z ω' r).val : ℤ)) r' - (a *ᵥ fun r => ((Z ω r).val : ℤ)) r'| ≤ c * M' r' := by
      simp only [mulVec, dotProduct, ← Finset.sum_sub_distrib, ← mul_sub]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (le_trans (Finset.sum_le_sum fun r _ => ?_) (le r'))
      have e : (Z ω r).val / M r = (Z ω' r).val / M r := congrFun e r
      have k := Nat.div_add_mod (Z ω r).val (M r); have k' := Nat.div_add_mod (Z ω' r).val (M r)
      have l := Nat.mod_lt (Z ω r).val (pos r); have l' := Nat.mod_lt (Z ω' r).val (pos r)
      rw [e] at k; rw [abs_mul]; gcongr; rw [abs_le]; omega
    rw [Finset.mem_Icc, ← Int.add_mul_ediv_right _ _ p.ne', sub_eq_add_neg, ← Int.add_mul_ediv_right _ _ p.ne']
    exact ⟨Int.ediv_le_ediv p (by linarith [(abs_le.1 d).1]), Int.ediv_le_ediv p (by linarith [(abs_le.1 d).2])⟩
  · have v : ∀ ω r', (((a.map (↑) *ᵥ Z ω) r').val : ℤ) = (a *ᵥ fun r => ((Z ω r).val : ℤ)) r' % N := fun ω r' => by
      rw [← ZMod.val_intCast]; simp [mulVec, dotProduct]
    have q : ∀ r', ∃ K : ℤ, ∀ x : ℤ, x - x % N = N * (x / M' r' / K) ∧ x % N / M' r' = x / M' r' - K * (x / M' r' / K) := fun r' => by
      obtain ⟨K, k⟩ := h' r'
      have p : (0 : ℤ) < M' r' := Nat.cast_pos.2 (Nat.pos_of_dvd_of_pos (h' r') (NeZero.pos N))
      refine ⟨K, fun x => ?_⟩
      rw [Int.ediv_ediv_of_nonneg p.le, ← Nat.cast_mul, ← k, Int.emod_def]
      exact ⟨by ring, by rw [sub_eq_add_neg (x / _), ← Int.add_mul_ediv_right _ _ p.ne']; congr 1; generalize x / N = y; rw [k]; push_cast; ring⟩
    refine Prod.ext (funext fun r' => Nat.cast_injective (R := ℤ) ?_) (funext fun r' => ?_) <;> obtain ⟨K, k⟩ := q r' <;> have e := congrFun e r'
    · simp only [cell, Int.natCast_div, v, (k _).2] at e ⊢; rw [e]
    · simp only [v, (k _).1] at e ⊢; rw [e]

end TranscendenceDegreeOne.E.Ca
