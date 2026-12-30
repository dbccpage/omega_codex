import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.Parts.Part07
import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.Parts.Part04
import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.Parts.Part03

open Filter Topology Matrix Fintype NumberField
open scoped NNReal Kronecker
noncomputable section
namespace TranscendenceDegreeOne.E
open AbcFoundations HCone HeightLimitLattices HeightLimitLattices.Gr HeightLimitLattices.WF FiniteLengthSystem PeriodBoundConeSystems JetModuleSystems Classical
open JetTheory (NameSampleSpace Ren variableMap₂ pair FZ)
variable {b : Base} {A : Arith} {dg : Degree A} {K : Type} [Field K] [NumberField K] {p : ℕ} [Fact p.Prime] {W : BoundedHeightWordSystem dg b (cF K)}
  {io : K →+* ℂ_[p]} {r : ℕ → ℕ} {m : LevelwiseModuleStructure W.L} {l : ℕ} {T : Type} [Fintype T] [DecidableEq T] {I : ℕ → ℕ}
local notation "𝓤" => (Base.U b : Filter ℕ)
structure Lc (W : BoundedHeightWordSystem dg b (cF K)) (r : ℕ → ℕ) (V : ∀ j, NameSampleSpace → T → ZMod (l ^ I j)) (t h : ℕ → ℝ) (H C : ℝ) (ch : Chain) : Prop where
  law : W.Laws
  t_top : Tendsto t b.U atTop
  H_eq : Tendsto (fun j => I j * Real.log l / t j) b.U (𝓝 H)
  bud : Bud b h ∧ Lil b h (r ·) ∧ ∀ j, ch.n j * b.H₀ j ≤ h j
  n_eq : ∀ j, ch.n j = (I j + 1) ^ 3
  flg : ∀ᶠ j in 𝓤, JetTheory.Loc (V j) ∧ Flg A.toLeveledPartitionPartyModel (V j) (ch.x j) C
theorem sc_sq {t : ℝ} (h : 0 < t) : (U.sc t : ℝ) ^ 2 = t⁻¹ := by
  rw [U.sc, NNReal.coe_inv, Real.coe_sqrt, Real.coe_toNNReal _ h.le, inv_pow, Real.sq_sqrt h.le]
theorem Sel.loc {I} {V : NameSampleSpace → T → ZMod (l ^ I)} {u s} {Γ : Type} {Y : NameSampleSpace → Γ} (h : Sel V u s Y) (o : JetTheory.Loc V) : JetTheory.Loc Y :=
  o.imp fun _ d _ _ e => (h.2 _ _).2 fun _ _ => by rw [d e]
theorem Sel.unit {I} {V : NameSampleSpace → T → ZMod (l ^ I)} {u s} {Γ : Type} {Y : NameSampleSpace → Γ} (h : Sel V u s Y) : Sel V u ∅ fun _ => () := ⟨h.1, by simp⟩
variable {V : ∀ j, NameSampleSpace → T → ZMod (l ^ I j)} {t h : ℕ → ℝ} {H C : ℝ} {ch : Chain} (L : Lc W r V t h H C ch) {o : Pw io r} (w : FixedPlaceWindow m o)
  {Γ Γ' Γ'' : ℕ → Type} {Y : ∀ j, NameSampleSpace → Γ j} {Y' : ∀ j, NameSampleSpace → Γ' j} {Y'' : ∀ j, NameSampleSpace → Γ'' j} {u u' : ∀ j, Matrix T T (ZMod (l ^ I j))} {s s' : Set T} {ι κ : ExponentialSizeIndexSets b}
theorem FixedPlaceWindow.sh (ch ι) : HadamardCones.Sh ((w.g ch).D.red (ι := ι)) := ⟨((gradingProjectionStatement_holds _).lip ι).1, fun x => (((gradingProjectionStatement_holds _).lip ι).2.1 x).1⟩
include L
theorem Lc.par {P : ℕ → Type} {Y : ∀ j, P j → NameSampleSpace → Γ j} (a : ∀ᶠ j in 𝓤, ∀ q, ∃ u, Sel (V j) u s (Y j q)) :
    Par b fun j q => U.sc (t j) • FZ A.toLeveledPartitionPartyModel (Y j q) := ⟨√((H + 1) * nd s ∅), by
  filter_upwards [a, L.flg, L.t_top.eventually_gt_atTop 0, L.H_eq.eventually (gt_mem_nhds (lt_add_one H))] with j a f t0 e q
  obtain ⟨u, a⟩ := a q
  refine ⟨⟨_, _, plus_ker (a.loc f.1), rfl⟩, Real.le_sqrt_of_sq_le ?_⟩
  rw [nrm_smul, mul_pow, sc_sq t0, nrm, ← FZ_unit, (f.2.flat a a.unit).1, ← mul_assoc, ← div_eq_inv_mul]
  exact mul_le_mul_of_nonneg_right e.le (Finset.sum_nonneg fun _ _ => by split_ifs <;> simp)⟩
theorem Lc.par1 (a : ∀ᶠ j in 𝓤, Sel (V j) (u j) s (Y j)) (ι : ExponentialSizeIndexSets b) : Par b fun j (_ : ι.ι j) => U.sc (t j) • FZ A.toLeveledPartitionPartyModel (Y j) :=
  L.par (a.mono fun _ a _ => ⟨_, a⟩)
theorem Lc.dist (a : ∀ᶠ j in 𝓤, Sel (V j) (u j) s (Y j)) (a' : ∀ᶠ j in 𝓤, Sel (V j) (u j) s' (Y' j)) : dist (w.pt t ι Y) (w.pt t ι Y') ^ 2 = H * nd s s' ∧
    dist ((w.g ch).D.red (w.pt t ι Y)) ((w.g ch).D.red (w.pt t ι Y')) = dist (w.pt t ι Y) (w.pt t ι Y') := by
  have k := L.law.par_mem h ι _ L.bud.1 (L.par1 a ι)
  have k' := L.law.par_mem h ι _ L.bud.1 (L.par1 a' ι)
  have d := W.h.par_dist _ _ (L.par1 a ι).tight (L.par1 a' ι).tight
  rw [FixedPlaceWindow.pt, FixedPlaceWindow.pt, w.red_Gr h ι ch L.bud.1 L.bud.2.1 L.bud.2.2 _ k _ k', (w.red_iso h ι L.bud.1 L.bud.2.1).dist_eq k k', ← sq_eq_sq₀ dist_nonneg dist_nonneg]
  refine ⟨tendsto_nhds_unique d ((L.H_eq.mul_const _).congr' ?_),
    tendsto_nhds_unique ((W.h.Gr_par ch ι _ _ (L.par1 a ι).tight (L.par1 a' ι).tight).pow 2) (d.congr' ?_)⟩ <;>
    filter_upwards [a, a', L.flg, L.t_top.eventually_gt_atTop 0] with j a a' f t0
  · simp [HCone.dist_smul, mul_pow, sc_sq t0, (f.2.flat a a').1]; ring
  · simp [HCone.dist_smul, PeriodBoundGradedLattices.Ar.gradedDist_smul, L.n_eq, (f.2.flat a a').2.1]
theorem Lc.nrm (a : ∀ᶠ j in 𝓤, Sel (V j) (u j) s (Y j)) : nrm (w.pt t ι Y) ^ 2 = H * nd s ∅ := by
  have z := W.h.par_smul 0 _ (L.par1 a ι).tight
  have := (L.dist w (ι := ι) a (a.mono fun _ a => a.unit)).1
  simp only [HCone.zero_smul] at z
  simp only [FixedPlaceWindow.pt, FZ_unit, HCone.smul_zero] at this
  rwa [z, nrm_eq_zero.1 ((((gradingProjectionStatement_holds w.D).lip ι).2.1 0).1.trans nrm_zero)] at this
theorem Lc.box (a : ∀ᶠ j in 𝓤, Sel (V j) (u j) s (Y j)) (a' : ∀ᶠ j in 𝓤, Sel (V j) (u j) s' (Y' j)) (a'' : ∀ᶠ j in 𝓤, Sel (V j) (u j) (s ∪ s') (Y'' j))
    (d : Disjoint s s') : (w.g ch).D.red (w.pt t ι Y'') = (w.g ch).D.red (w.pt t ι Y) ⊞₂ (w.g ch).D.red (w.pt t ι Y') := by
  rw [← map_box (w.sh ch ι).1 (w.sh ch ι).smul (L.dist w a a').2, FixedPlaceWindow.pt, FixedPlaceWindow.pt, FixedPlaceWindow.pt, ← (w.red_iso h ι L.bud.1 L.bud.2.1).box
    (L.law.par_mem h ι _ L.bud.1 (L.par1 a ι)) (L.law.par_mem h ι _ L.bud.1 (L.par1 a' ι)), ← W.S.par_box _ _ (L.par1 a ι).tight (L.par1 a' ι).tight]
  refine congrArg _ (congrArg _ (W.S.par_congr (L.par1 a'' ι).tight ?_))
  filter_upwards [a, a', a'', L.flg] with j a a' a'' f
  simp only [(f.2.flat a a').2.2 d a'', smul_box]
theorem Lc.tw {d} {ρ : RenamingFamily ι} (f : IsConstantOnFibres d ρ) (a : ∀ᶠ j in 𝓤, Sel (V j) (u j) s (Y j)) (a' : ∀ᶠ j in 𝓤, Sel (V j) (u' j) s (Y' j))
    (e : ∀ᶠ j in 𝓤, ∀ q, ∃ v, IsUnit v ∧ (variableMap₂ (ρ j q) (V j) = fun ω => v *ᵥ V j ω) ∧ ∀ i ∈ s, ∀ k, (l : ZMod (l ^ I j)) ∣ (u j * v) i k - u' j i k) :
    (w.g ch).D.red (w.S.gr d ρ (w.pt t ι Y)) = (w.g ch).D.red (w.pt t ι Y') := by
  have k : ∀ᶠ j in 𝓤, ∀ q, ∃ v, Sel (V j) v s (variableMap₂ (ρ j q) (Y j)) ∧ ∀ i ∈ s, ∀ k, (l : ZMod (l ^ I j)) ∣ v i k - u' j i k :=
    (a.and e).mono fun j ⟨a, e⟩ q => let ⟨v, n, e, c⟩ := e q
      ⟨_, ⟨a.1.mul n, fun x y => (a.2 _ _).trans (by rw [← mulVec_mulVec, ← mulVec_mulVec, ← congrFun e x, ← congrFun e y]; rfl)⟩, c⟩
  have P := L.par (k.mono fun _ k q => (k q).imp fun _ k => k.1)
  rw [FixedPlaceWindow.pt, FixedPlaceWindow.pt, w.gr_par f (L.par1 a ι).tight, ← W.S.par_congr P.tight ((a.and L.flg).mono fun j a => funext fun q => by
    rw [A.mv_smul, mv_FZ _ _ (a.1.loc a.2.1)]), ← dist_eq_zero, w.red_Gr h ι ch L.bud.1 L.bud.2.1 L.bud.2.2 _ (L.law.par_mem h ι _ L.bud.1 P) _
    (L.law.par_mem h ι _ L.bud.1 (L.par1 a' ι))]
  refine Gr_blk W.h ch P.tight (L.par1 a' ι).tight fun ε p => ?_
  filter_upwards [k, a', L.flg, L.t_top.eventually_gt_atTop 0, L.t_top.eventually_ge_atTop (C ^ 2 / ε ^ 2)] with j k a' f t0 c q
  obtain ⟨v, k, k'⟩ := k q
  rw [PeriodBoundGradedLattices.Ar.gradedDist_smul, L.n_eq]
  refine (mul_le_mul_of_nonneg_left (f.2.near k a' k') (NNReal.coe_nonneg _)).trans (abs_le_of_sq_le_sq' ?_ p.le).2
  rwa [mul_pow, sc_sq t0, inv_mul_le_iff₀ t0, ← div_le_iff₀ (by positivity)]
theorem Lc.step {θ : Mat o.O κ ι} {θ' : Mat o.O κ κ} (q : w.S.AsymptoticMatrixCondition θ) (q' : w.S.AsymptoticMatrixCondition θ') {d} {ρ : RenamingFamily κ} (f : IsConstantOnFibres d ρ) {M} (g : w.S.gr d 1 (w.S.op θ M) = w.S.op θ M)
    (a : ∀ᶠ j in 𝓤, Sel (V j) (u j) s (Y j)) (a' : ∀ᶠ j in 𝓤, Sel (V j) (u' j) s (Y' j))
    (e : ∀ᶠ j in 𝓤, ∀ q, ∃ v, IsUnit v ∧ (variableMap₂ (ρ j q) (V j) = fun ω => v *ᵥ V j ω) ∧ ∀ i ∈ s, ∀ k,
      (l : ZMod (l ^ I j)) ∣ (u j * v) i k - u' j i k ∧ (l : ZMod (l ^ I j)) ∣ (u' j * v) i k - u j i k) :
    Dist.dist ((w.g ch).D.red M) ((w.g ch).D.red (w.pt t ι Y')) ^ 2 - Dist.dist ((w.g ch).D.red M) ((w.g ch).D.red (w.pt t ι Y)) ^ 2 ≤
      Dist.dist (w.S.op θ' (w.S.gr d ρ (w.S.op θ M))) (w.S.op θ M) * Dist.dist (w.pt t κ Y) (w.pt t κ Y') := by
  have o₁ : ∀ {ι κ} {θ : Mat o.O κ ι}, w.S.AsymptoticMatrixCondition θ → w.S.op θ (w.pt t ι Y) = w.pt t κ Y := fun q => w.op_par q fun ι => (L.par1 a ι).tight
  have o₂ : ∀ {ι κ} {θ : Mat o.O κ ι}, w.S.AsymptoticMatrixCondition θ → w.S.op θ (w.pt t ι Y') = w.pt t κ Y' := fun q => w.op_par q fun ι => (L.par1 a' ι).tight
  have n : HCone.nrm (w.pt t κ Y) = HCone.nrm (w.pt t κ Y') := (sq_eq_sq₀ dist_nonneg dist_nonneg).1 ((L.nrm w a).trans (L.nrm w a').symm)
  have := invStmt.{0} _ _ (w.g ch).D.red (fun x => w.S.op θ' (w.S.gr d ρ x)) (w.S.op θ M) (w.pt t κ Y) (w.pt t κ Y') (w.sh ch κ) (fun y k =>
    (grw_op _ q' _ _).trans (parts_lemma83 _ f ((e.and L.flg).mono fun j e q => let ⟨v, n, c, _⟩ := e.1 q; w.stb ch (e.2.2.stb _ v n c)) g (by
      obtain rfl | rfl := k
      exacts [(w.gr_par (fun _ _ _ _ => rfl) (L.par1 a κ).tight).trans (by simp only [Pi.one_apply, A.mv_one]; rfl),
        (w.gr_par (fun _ _ _ _ => rfl) (L.par1 a' κ).tight).trans (by simp only [Pi.one_apply, A.mv_one]; rfl)])))
    (by rw [← dist_eq_zero, ← o₂ q', grw_op _ q', L.tw w f a a' (e.mono fun _ e q => (e q).imp fun _ e => ⟨e.1, e.2.1, fun i k y => (e.2.2 i k y).1⟩), dist_self])
    (by rw [← dist_eq_zero, ← o₁ q', grw_op _ q', L.tw w f a' a (e.mono fun _ e q => (e q).imp fun _ e => ⟨e.1, e.2.1, fun i k y => (e.2.2 i k y).2⟩), dist_self]) n
  refine le_trans (le_of_eq ?_) ((mul_le_mul_of_nonneg_left (le_abs_self _) zero_le_two).trans this)
  rw [ip, ip, (w.sh ch κ).2 (w.pt t κ Y), (w.sh ch κ).2 (w.pt t κ Y'), n, ← grw_op _ q, ← grw_op _ q M, o₁ q, o₂ q]; ring

end TranscendenceDegreeOne.E
