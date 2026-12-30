import Gln.ArtinConjecture.GaloisFields.Statements.SpectralTheory.SpectralComparison
import Gln.ArtinConjecture.GaloisFields.Adeles.Unimodularity.Main
noncomputable section
open NumberField Filter Topology MeasureTheory ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.Aut ArtinGalois.Pair ArtinGalois.Par ArtinGalois.AutomorphicAnalyticInputs
namespace ArtinSoluble.X.A12.P3.SmoothApproximation
variable {k : Type} [Field k] [NumberField k] {r : ℕ} [IsTotallyComplex k] (Z : Fix k r) (Sg : Finset (RamanujanSelberg.Pl k)) {V : Set (RamanujanSelberg.G k r)}

namespace Bump
open Classical ContDiff Matrix.Norms.Operator InfinitePlace.Completion
variable {v : RamanujanSelberg.Pl k} {g h : RamanujanSelberg.G k r} {L : ℕ} {T : Set (RamanujanSelberg.Pl k)}

def inf : RamanujanSelberg.G k r →* GL (Fin r) (InfiniteAdeleRing k) := Matrix.GeneralLinearGroup.map (RingHom.fst _ _)
abbrev toC (w : InfinitePlace k) := ringEquivComplexOfIsComplex (IsTotallyComplex.isComplex w)
variable (k r) in
abbrev E := InfinitePlace k → Matrix (Fin r) (Fin r) ℂ
def ar : RamanujanSelberg.G k r →* E k r := MonoidHom.pi fun w =>
  (RingHom.mapMatrix (α := RamanujanSelberg.Ad k) ((toC w).toRingHom.comp ((Pi.evalRingHom (fun w : InfinitePlace k => w.Completion) w).comp (RingHom.fst _ _)))).toMonoidHom.comp (Units.coeHom _)
def pr (g : RamanujanSelberg.G k r) : E k r × E k r := (ar g, ar g⁻¹)

theorem inf_apply (i j) : inf g i j = (g i j).1 := rfl
theorem ar_apply_eq_toC (w i j) : ar g w i j = toC w (inf g i j w) := rfl

theorem ext (a : inf g = inf h) (b : ∀ v, cpt v g = cpt v h) : g = h :=
  Units.ext (Matrix.ext fun i j => Prod.ext congr($a i j) (RestrictedProduct.ext _ _ fun v => congr($(b v) i j)))

theorem map_emb {A B C : Type} [CommRing A] [CommRing B] [CommRing C] (ι : A →ₙ+* B) (f : B →+* C) (e : A →+* C) (P : Prop) [Decidable P]
    (h : ∀ a, f (ι a) = if P then e a else 0) (g : GL (Fin r) A) : (RamanujanSelberg.emb ι g).map f = if P then g.map e else 1 := by
  ext i j
  change f ((1 : Matrix _ _ B) i j + ι (g i j - (1 : Matrix _ _ A) i j)) = _
  rw [map_add, h]; split_ifs <;> simp [Matrix.one_apply]

theorem exists_cut (T : Set (RamanujanSelberg.Pl k)) : ∃ c : RamanujanSelberg.G k r →* RamanujanSelberg.G k r, ∀ g, inf (c g) = inf g ∧ ∀ v, cpt v (c g) = if v ∈ T then cpt v g else 1 := by
  let e : RamanujanSelberg.Ad k := (1, ⟨fun v => if v ∈ T then 1 else 0, .of_forall fun v => by dsimp only; split_ifs <;> simp⟩)
  have : e * e = e := Prod.ext (mul_one _) (RestrictedProduct.ext _ _ fun v => 
    show (ite (v ∈ T) 1 0 : v.adicCompletion k) * ite (v ∈ T) 1 0 = ite (v ∈ T) 1 0 by split_ifs <;> simp)
  let ι : RamanujanSelberg.Ad k →ₙ+* RamanujanSelberg.Ad k := ⟨⟨(e * ·), fun x y => by rw [mul_mul_mul_comm, this]⟩, mul_zero e, mul_add e⟩
  exact ⟨RamanujanSelberg.emb ι, fun g => ⟨map_emb ι _ (RingHom.fst _ _) True (fun a => one_mul a.1) g, fun v => map_emb ι _ _ _ (fun a => boole_mul _ (a.2 v)) g⟩⟩

def cut (T : Set (RamanujanSelberg.Pl k)) : RamanujanSelberg.G k r →* RamanujanSelberg.G k r := (exists_cut T).choose
@[simp] theorem inf_cut : inf (cut T g) = inf g := ((exists_cut T).choose_spec g).1
@[simp] theorem cpt_cut : cpt v (cut T g) = if v ∈ T then cpt v g else 1 := ((exists_cut T).choose_spec g).2 v
@[simp] theorem proj_cut₂ : pr (cut T g) = pr g := by ext <;> simp only [pr, ar_apply_eq_toC, map_inv, inf_cut]

theorem inf_jFin (x : GL (Fin r) _) : inf (RamanujanSelberg.finitePlaceEmbedding v x) = 1 := .trans (Units.ext (Matrix.ext fun _ _ => by exact add_zero _)) (map_one inf)
theorem cpt_jFin (x : GL (Fin r) _) : cpt v (RamanujanSelberg.finitePlaceEmbedding v x) = x :=
  map_emb _ _ (.id _) True (fun a => by exact RestrictedProduct.single_eq_same (fun w : RamanujanSelberg.Pl k => w.adicCompletionIntegers k) v a) x
theorem cpt_jFin_ne {w} (ne : w ≠ v) (x : GL (Fin r) _) : cpt w (RamanujanSelberg.finitePlaceEmbedding v x) = 1 := .trans (Units.ext (Matrix.ext fun _ _ => by
  exact add_eq_left.2 (RestrictedProduct.single_eq_of_ne (fun w : RamanujanSelberg.Pl k => w.adicCompletionIntegers k) _ ne))) (map_one (cpt w))

theorem cut_insert (n : v ∉ T) : cut (insert v T) g = cut T g * RamanujanSelberg.finitePlaceEmbedding v (cpt v g) := ext (by simp [inf_jFin]) fun w => by
  obtain rfl | ne := eq_or_ne w v
  · simp [n, cpt_jFin]
  · simp [ne, cpt_jFin_ne]

theorem mem_integralPoints_iff_entries_inv {x : GL (Fin r) (v.adicCompletion k)} :
    x ∈ RamanujanSelberg.KO v r ↔ (∀ i j, x i j ∈ v.adicCompletionIntegers k) ∧ ∀ i j, x⁻¹ i j ∈ v.adicCompletionIntegers k := by
  refine ⟨?_, fun ⟨a, b⟩ => ⟨⟨.of fun i j => ⟨_, a i j⟩, .of fun i j => ⟨_, b i j⟩, ?_, ?_⟩, Units.ext rfl⟩⟩
  · rintro ⟨y, rfl⟩; exact ⟨fun i j => (y i j).2, fun i j => (y⁻¹ i j).2⟩
  all_goals
    apply (Matrix.map_injective Subtype.val_injective : Function.Injective ((v.adicCompletionIntegers k).subtype.mapMatrix (m := Fin r)))
    change (v.adicCompletionIntegers k).subtype.mapMatrix _ = (v.adicCompletionIntegers k).subtype.mapMatrix _
    rw [map_mul, map_one]
  exacts [x.mul_inv, x.inv_mul]

variable (r L) in
def LevelSubgroup₄ : Subgroup (RamanujanSelberg.G k r) := .ofDiv {g | (∀ v, cpt v g ∈ RamanujanSelberg.KO v r) ∧ ∀ v ∈ Sg, ∀ i j, Valued.v (((cpt v g).val - 1) i j) ≤ Valued.v (L : v.adicCompletion k)}
  ⟨1, by simp⟩ fun g a h b => ⟨fun v => by rw [map_mul, map_inv]; exact mul_mem (a.1 v) (inv_mem (b.1 v)), fun v m i j => by
    rw [show (cpt v (g * h⁻¹)).val - 1 = ((cpt v g).val - 1 - ((cpt v h).val - 1)) * (cpt v h)⁻¹.val by
      rw [sub_sub_sub_cancel_right, sub_mul, Units.mul_inv, map_mul, map_inv, Units.val_mul], Matrix.mul_apply]
    exact Valued.v.map_sum_le fun l _ => (map_mul ..).trans_le
      (mul_le_of_le_of_le_one (Valued.v.map_sub_le (a.2 v m i l) (b.2 v m i l)) ((mem_integralPoints_iff_entries_inv.1 (b.1 v)).2 l j))⟩

theorem isOpen_KL (hL : 0 < L) : IsOpen (LevelSubgroup₄ r Sg L : Set (RamanujanSelberg.G k r)) := Subgroup.isOpen_of_mem_nhds _ (g := 1) <| by
  have c (i j) : Continuous fun g : RamanujanSelberg.G k r => (g i j).2 := continuous_snd.comp ((Units.continuous_val (M := Matrix _ _ (RamanujanSelberg.Ad k))).matrix_elem i j)
  have a : ∀ᶠ g : RamanujanSelberg.G k r in 𝓝 1, ∀ i j v, cpt v g i j ∈ v.adicCompletionIntegers k := eventually_all.2 fun i => eventually_all.2 fun j =>
    ((RestrictedProduct.isOpen_forall_mem fun v : RamanujanSelberg.Pl k => Valued.isOpen_valuationSubring (v.adicCompletion k)).preimage (c i j)).mem_nhds
      fun v => (mem_integralPoints_iff_entries_inv.1 ((RamanujanSelberg.KO v r).comap (cpt v)).one_mem).1 i j
  refine inter_mem ((a.and (inv_mem_nhds_one _ a)).mono fun g h v => mem_integralPoints_iff_entries_inv.2 ⟨(h.1 · · v), (h.2 · · v)⟩) <|
    Sg.eventually_all.2 fun v _ => eventually_all.2 fun i => eventually_all.2 fun j => ?_
  have : CharZero (v.adicCompletion k) := charZero_of_injective_algebraMap (algebraMap k _).injective
  have : Continuous fun g : RamanujanSelberg.G k r => ((cpt v g).val - 1) i j := ((RestrictedProduct.continuous_eval v).comp (c i j)).sub continuous_const
  exact ((this.norm.tendsto 1).eventually_le_const (u := ‖(L : v.adicCompletion k)‖) (by simp [hL.ne'])).mono fun _ => Valued.toNormedField.norm_le_iff.1

theorem continuous_proj₂ : Continuous (pr (k := k) (r := r)) :=
  have : Continuous (ar (k := k) (r := r)) := continuous_pi fun w => continuous_matrix fun i j =>
    (isometryEquivComplexOfIsComplex (IsTotallyComplex.isComplex w)).continuous.comp
      ((continuous_apply w).comp (continuous_fst.comp ((Units.continuous_val (M := Matrix _ _ (RamanujanSelberg.Ad k))).matrix_elem i j)))
  this.prodMk (this.comp continuous_inv)

variable (k r) in
theorem exists_glue : ∃ Ψ : E k r × (∀ v : RamanujanSelberg.Pl k, Matrix (Fin r) (Fin r) (v.adicCompletion k)) → Matrix (Fin r) (Fin r) (RamanujanSelberg.Ad k),
    Continuous Ψ ∧ ∀ g : RamanujanSelberg.G k r, (∀ v, cpt v g ∈ RamanujanSelberg.KO v r) → Ψ (ar g, (cpt · g)) = g := by
  have this (v : RamanujanSelberg.Pl k) : ∃ ρ : v.adicCompletion k → v.adicCompletionIntegers k, Continuous ρ ∧ ∀ x ∈ v.adicCompletionIntegers k, ρ x = x :=
    ⟨fun x => ⟨Set.indicator (v.adicCompletionIntegers k) id x, by rw [Set.indicator]; split_ifs with h; exacts [h, zero_mem _]⟩,
      by exact continuous_induced_rng.2 ((Valued.isClopen_valuationSubring (v.adicCompletion k)).continuous_indicator continuous_id), fun _ h => Set.indicator_of_mem h id⟩
  choose ρ c e using this
  refine ⟨fun x i j => (fun w => (toC w).symm (x.1 w i j), RestrictedProduct.structureMap _ _ _ fun v => ρ v (x.2 v i j)),
    continuous_matrix fun i j => .prodMk (continuous_pi fun w => ?_) (RestrictedProduct.isEmbedding_structureMap.continuous.comp (continuous_pi fun v => ?_)),
    fun g h => Matrix.ext fun i j => Prod.ext (funext fun w => (toC w).symm_apply_apply _) (RestrictedProduct.ext _ _ fun v => e v _ ((mem_integralPoints_iff_entries_inv.1 (h v)).1 i j))⟩
  · exact (isometryEquivComplexOfIsComplex (IsTotallyComplex.isComplex w)).symm.continuous.comp (((continuous_apply w).comp continuous_fst).matrix_elem i j)
  · exact (c v).comp (Continuous.matrix_elem (by fun_prop) i j)

theorem tendsto_cut {ι : Type} {l : Filter ι} {x : ι → RamanujanSelberg.G k r} {T : ι → Set (RamanujanSelberg.Pl k)} (hx : ∀ᶠ i in l, ∀ v, cpt v (x i) ∈ RamanujanSelberg.KO v r)
    (hg : ∀ v, cpt v g ∈ RamanujanSelberg.KO v r) (a : Tendsto (fun i => pr (x i)) l (𝓝 (pr g)))
    (b : ∀ v, Tendsto (fun i => cpt v (cut (T i) (x i))) l (𝓝 (cpt v g))) : Tendsto (fun i => cut (T i) (x i)) l (𝓝 g) := by
  obtain ⟨Ψ, c, e⟩ := exists_glue k r
  replace hx : ∀ᶠ i in l, ∀ v, cpt v (cut (T i) (x i)) ∈ RamanujanSelberg.KO v r := hx.mono fun i h v => by rw [cpt_cut]; split_ifs; exacts [h v, one_mem _]
  replace a := a.congr fun i => (proj_cut₂ (T := T i)).symm
  refine Units.isInducing_embedProduct.tendsto_nhds_iff.2 (.prodMk_nhds ?_ ((MulOpposite.continuous_op.tendsto _).comp ?_))
  · rw [← e g hg]
    exact ((c.tendsto _).comp (a.fst_nhds.prodMk_nhds (tendsto_pi_nhds.2 fun v => (Units.continuous_val.tendsto _).comp (b v)))).congr' (hx.mono fun _ => e _)
  · rw [← e g⁻¹ fun v => inv_mem (hg v)]
    exact ((c.tendsto _).comp (a.snd_nhds.prodMk_nhds (tendsto_pi_nhds.2 fun v => (Units.continuous_val.tendsto _).comp (b v).inv))).congr'
      (hx.mono fun i h => e (cut (T i) (x i))⁻¹ fun v => inv_mem (h v))

theorem apply_cut {w} (hw : Z.L2 Sg w) (hg : ∀ v, cpt v g ∈ RamanujanSelberg.KO v r) (x) : w (x * g) = w (x * cut Sg g) := by
  have := tendsto_cut (l := atTop) (T := fun T : Finset (RamanujanSelberg.Pl k) => T ∪ Sg) (.of_forall fun _ => hg) hg tendsto_const_nhds fun v =>
    tendsto_atTop_of_eventually_const (i₀ := {v}) fun T h => by simp [Finset.singleton_subset_iff.1 h]
  refine tendsto_nhds_unique (((hw.1.tendsto _).comp (this.const_mul x)).congr fun T => ?_) tendsto_const_nhds
  induction T using Finset.induction with
  | empty => simp
  | insert v T _ ih =>
    rw [Function.comp_apply, Finset.coe_insert, Set.insert_union]
    by_cases m : v ∈ (T ∪ Sg : Set _)
    · rwa [Set.insert_eq_of_mem m]
    · rwa [cut_insert m, ← mul_assoc, hw.2.2.1 v (fun h => m (.inr h)) _ (hg v)]

theorem compact_int (v : RamanujanSelberg.Pl k) : IsCompact (v.adicCompletionIntegers k : Set (v.adicCompletion k)) :=
  isCompact_iff_compactSpace.2 (inferInstanceAs (CompactSpace (v.adicCompletionIntegers k)))

theorem tendsto_factorial (v : RamanujanSelberg.Pl k) : Tendsto (fun n : ℕ => (n.factorial : v.adicCompletion k)) atTop (𝓝 0) := by
  obtain ⟨_, -, φ, mono, t⟩ := (compact_int v).tendsto_subseq (natCast_mem (v.adicCompletionIntegers k))
  refine NormedAddGroup.tendsto_nhds_zero.2 fun ε ε0 => ?_
  obtain ⟨N, h⟩ := Metric.cauchySeq_iff'.1 t.cauchySeq ε ε0
  have lt := mono N.lt_succ_self
  filter_upwards [eventually_ge_atTop (φ (N + 1) - φ N)] with n le
  obtain ⟨c, e⟩ := Nat.dvd_factorial (Nat.sub_pos_of_lt lt) le
  rw [e, Nat.cast_mul, Nat.cast_sub lt.le, norm_mul, ← dist_eq_norm]
  exact (mul_le_of_le_one_right dist_nonneg (IsUltrametricDist.norm_natCast_le_one _ c)).trans_lt (h _ N.le_succ)

theorem tendsto_cpt {ι : Type} {l : Filter ι} {n : ι → ℕ} (hn : Tendsto n l atTop) {y : ι → RamanujanSelberg.G k r} (m : ∀ᶠ x in l, y x ∈ LevelSubgroup₄ r Sg (n x).factorial)
    (hv : v ∈ Sg) : Tendsto (fun x => (cpt v (y x)).val) l (𝓝 1) := by
  refine tendsto_pi_nhds.2 fun i => tendsto_pi_nhds.2 fun j => tendsto_sub_nhds_zero_iff.1 ?_
  refine squeeze_zero_norm' (m.mono fun _ h => ?_) ((tendsto_norm_zero.comp (tendsto_factorial v)).comp hn)
  dsimp only [Function.comp]
  exact Valued.toNormedField.norm_le_iff.2 (h.2 v hv i j)

theorem tendsto_one {ι : Type} {l : Filter ι} {n : ι → ℕ} (hn : Tendsto n l atTop) {y : ι → RamanujanSelberg.G k r} (m : ∀ᶠ x in l, y x ∈ LevelSubgroup₄ r Sg (n x).factorial)
    (a : Tendsto (fun i => pr (y i)) l (𝓝 (pr 1))) : Tendsto (fun i => cut Sg (y i)) l (𝓝 1) := by
  refine tendsto_cut (m.mono fun _ h => h.1) (by simp) a fun v => ?_
  by_cases hv : v ∈ Sg <;> simp only [cpt_cut, Finset.mem_coe, hv, if_true, if_false, map_one, tendsto_const_nhds]
  have := (tendsto_cpt Sg hn m hv).prodMk_nhds ((MulOpposite.continuous_op.tendsto _).comp (tendsto_cpt Sg hn (m.mono fun _ => inv_mem) hv))
  simp only [map_inv] at this
  exact Units.isInducing_embedProduct.tendsto_nhds_iff.2 this

theorem exists_small (hV : V ∈ 𝓝 1) : ∃ L > 0, ∃ ε > 0, ∀ g ∈ LevelSubgroup₄ r Sg L, pr g ∈ Metric.ball (pr 1) ε → cut Sg g ∈ V := by
  by_contra! h
  choose y a b c using fun n : ℕ => h _ n.factorial_pos (1 / (n + 1)) (by positivity)
  refine ((tendsto_one Sg (y := y) tendsto_id (.of_forall a) ?_).eventually_mem hV).exists.elim c
  have := tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun _ => dist_nonneg) (fun n => (Metric.mem_ball.1 (b n)).le) tendsto_one_div_add_atTop_nhds_zero_nat)
  exact this

theorem archimedeanEmbedding_mem_levelSubgroup (w : InfinitePlace k) (x) : complexPlaceInclusion₂ w x ∈ LevelSubgroup₄ r Sg L := by
  have e (v) : cpt v (complexPlaceInclusion₂ w x) = 1 := .trans (Units.ext (Matrix.ext fun i j => add_zero _)) (map_one (cpt v))
  constructor <;> simp [e]

theorem exists_field (a : LieAlgebraBasisIndex k r) : ∃ Y : E k r × E k r → E k r × E k r, ContDiff ℝ ∞ Y ∧
    ∀ g, HasDerivAt (fun t : ℝ => pr (g * complexPlaceInclusion₂ a.1 (Matrix.isUnit_exp ((t : ℂ) • a.X)).unit)) (Y (pr g)) 0 := by
  have e (x : GL (Fin r) ℂ) (w) : ar (complexPlaceInclusion₂ a.1 x) w = (if w = a.1 then x else 1).val := congrArg Units.val <|
    map_emb (B := RamanujanSelberg.Ad k) _ ((toC w).toRingHom.comp ((Pi.evalRingHom (fun w : InfinitePlace k => w.Completion) w).comp (RingHom.fst _ _))) (.id ℂ) (w = a.1) (fun z => by
      change toC w (Pi.single (M := fun w : InfinitePlace k => w.Completion) a.1 ((toC a.1).symm z) w) = _
      split_ifs with h
      · rw [h, Pi.single_eq_same]; exact RingEquiv.apply_symm_apply _ _
      · rw [Pi.single_eq_of_ne h, map_zero]) x
  have d : DifferentiableAt ℝ (fun t : ℝ => ar (complexPlaceInclusion₂ a.1 (Matrix.isUnit_exp ((t : ℂ) • a.X)).unit)) 0 := differentiableAt_pi.2 fun w => by
    simp only [e]; split_ifs
    exacts [(hasDerivAt_exp_smul_const a.X (0 : ℝ)).differentiableAt, differentiableAt_const _]
  have inv (g : RamanujanSelberg.G k r) : Ring.inverse (ar g) = ar g⁻¹ := Ring.inverse_unit (ar.toHomUnits g)
  obtain ⟨A, hA⟩ : ∃ A, HasDerivAt _ A _ := ⟨_, d.hasDerivAt⟩
  obtain ⟨B, hB⟩ : ∃ A, HasDerivAt _ A _ := ⟨_, (d.inverse ((Group.isUnit _).map ar)).hasDerivAt⟩
  refine ⟨fun x => (x.1 * A, B * x.2), (contDiff_fst.mul contDiff_const).prodMk (contDiff_const.mul contDiff_snd), fun g => ?_⟩
  simp only [inv] at hB
  simp only [pr, mul_inv_rev, map_mul]
  exact (hA.const_mul _).prodMk (hB.mul_const _)

variable (L) in
def fn (F : E k r × E k r → ℂ) (g : RamanujanSelberg.G k r) : ℂ := if g ∈ LevelSubgroup₄ r Sg L then F (pr g) else 0

theorem fn_inv (F : E k r × E k r → ℂ) (g) : fn Sg L F g⁻¹ = fn Sg L (F ∘ Prod.swap) g := by simp [fn, pr]

theorem fn_mul (F) (m : h ∈ LevelSubgroup₄ r Sg L) (e : inf h = 1) (g) : fn Sg L F (g * h) = fn Sg L F g := by
  have : pr (g * h) = pr g := by ext <;> simp only [pr, ar_apply_eq_toC, map_inv, inf.map_mul, e, mul_one]
  simp only [fn, this, mul_mem_cancel_right m]

theorem lev_fn (F : E k r × E k r → ℂ) : ArtinGalois.AdelicMeasuresSpectralDensities.Lev L (fn Sg L F) := fun _ a b =>
  fn_mul Sg F ⟨fun v => (b v).1, fun v _ => (b v).2⟩ (Units.ext (Matrix.ext a))

theorem smooth_fn_of_contDiff (hL : 0 < L) {F : E k r × E k r → ℂ} (hF : ContDiff ℝ ∞ F) : IsSmoothAtInfinity₃ (fn Sg L F) := fun l => by
  have step {F : E k r × E k r → ℂ} (hF : ContDiff ℝ ∞ F) (a : LieAlgebraBasisIndex k r) : ∃ F' : E k r × E k r → ℂ, ContDiff ℝ ∞ F' ∧
      ∀ g, HasDerivAt (fun t : ℝ => fn Sg L F (g * complexPlaceInclusion₂ a.1 (Matrix.isUnit_exp ((t : ℂ) • a.X)).unit)) (fn Sg L F' g) 0 := by
    obtain ⟨Y, hY, d⟩ := exists_field a
    obtain ⟨dF, hF⟩ := contDiff_infty_iff_fderiv.1 hF
    refine ⟨_, hF.clm_apply hY, fun g => ?_⟩
    simp only [fn, mul_mem_cancel_right (archimedeanEmbedding_mem_levelSubgroup Sg _ _)]; split_ifs
    exacts [(dF _).hasFDerivAt.comp_hasDerivAt_of_eq _ (d g) (by simp), hasDerivAt_const _ _]
  obtain ⟨F', h, e⟩ : ∃ F' : E k r × E k r → ℂ, ContDiff ℝ ∞ F' ∧ der l (fn Sg L F) = fn Sg L F' := by
    induction l with
    | nil => exact ⟨F, hF, rfl⟩
    | cons a l ih =>
      obtain ⟨F', h, e⟩ := ih
      exact (step h a).imp fun _ => .imp_right fun d => (congrArg (RamanujanSelberg.lie (complexPlaceInclusion₂ a.1) a.X) e).trans (funext fun g => (d g).deriv)
  rw [e]
  exact ⟨IsClopen.continuous_indicator ⟨Subgroup.isClosed_of_isOpen _ (isOpen_KL Sg hL), isOpen_KL Sg hL⟩ (h.continuous.comp continuous_proj₂),
    fun a g => (step h a).elim fun _ d => (d.2 g).differentiableAt⟩

theorem isTestFunction_bump (hL : 0 < L) {F : E k r × E k r → ℂ} (hF : ContDiff ℝ ∞ F) (c : HasCompactSupport F) : IsAdelicTestFunction₂ Sg (fn Sg L F) := by
  simp only [IsAdelicTestFunction₂, fn_inv]
  refine ⟨smooth_fn_of_contDiff Sg hL hF, smooth_fn_of_contDiff Sg hL (hF.comp (contDiff_snd.prodMk contDiff_fst)), ?_, ⟨L, hL, lev_fn Sg _, lev_fn Sg _⟩,
    fun v n => ⟨fun g h => (ite_ne_right_iff.1 h).1.1 v, fun x m => fn_mul Sg F ⟨fun w => ?_, fun w h => ?_⟩ (inf_jFin x)⟩⟩
  · obtain ⟨Ψ, cΨ, e⟩ := exists_glue k r
    have o := isCompact_univ_pi fun v : RamanujanSelberg.Pl k => (compact_int v).matrix (m := Fin r) (n := Fin r)
    have : T2Space (RamanujanSelberg.Ad k) := inferInstanceAs (T2Space ((∀ w : InfinitePlace k, w.Completion) × RestrictedProduct _ _ _))
    have : T2Space (Fin r → RamanujanSelberg.Ad k) := Pi.t2Space
    have : T2Space (Matrix (Fin r) (Fin r) (RamanujanSelberg.Ad k)) := Pi.t2Space
    have : T1Space (Matrix (Fin r) (Fin r) (RamanujanSelberg.Ad k)) := T2Space.t1Space
    have : T2Space (Matrix (Fin r) (Fin r) (RamanujanSelberg.Ad k))ᵐᵒᵖ := MulOpposite.opHomeomorph.t2Space
    have : T2Space (Matrix (Fin r) (Fin r) (RamanujanSelberg.Ad k) × (Matrix (Fin r) (Fin r) (RamanujanSelberg.Ad k))ᵐᵒᵖ) := Prod.t2Space
    have : T2Space (RamanujanSelberg.G k r) := Units.isEmbedding_embedProduct.t2Space
    have : R1Space (RamanujanSelberg.G k r) := T2Space.r1Space
    refine .of_support_subset_isCompact (Units.isClosedEmbedding_embedProduct.isCompact_preimage ((((c.image continuous_fst).prod o).image cΨ).prod
      ((((c.image continuous_snd).prod o).image cΨ).image MulOpposite.continuous_op))) fun g h => ?_
    obtain ⟨m, s⟩ := ite_ne_right_iff.1 h
    replace s := subset_tsupport F s
    refine ⟨⟨_, ?_, e g m.1⟩, g⁻¹.val, ⟨_, ?_, e _ (inv_mem m).1⟩, rfl⟩
    exacts [⟨⟨_, s, rfl⟩, fun v _ => (mem_integralPoints_iff_entries_inv.1 (m.1 v)).1⟩, ⟨⟨_, s, rfl⟩, fun v _ => (mem_integralPoints_iff_entries_inv.1 (m.1 v)).2⟩]
  · obtain rfl | ne := eq_or_ne w v
    · rwa [cpt_jFin]
    · simp [cpt_jFin_ne ne]
  · simp [cpt_jFin_ne (ne_of_mem_of_not_mem h n)]

theorem exists_fn (hL : 0 < L) {ε : ℝ} (ε0 : 0 < ε) : ∃ α, IsAdelicTestFunction₂ Sg α ∧ ∫ g, α g ∂Z.μ = 1 ∧ ∫ g, ‖α g‖ ∂Z.μ = 1 ∧ ArtinGalois.AdelicMeasuresSpectralDensities.Lev L (fun g => α g⁻¹) ∧
    ∀ g, α g ≠ 0 → g ∈ LevelSubgroup₄ r Sg L ∧ pr g ∈ Metric.ball (pr 1) ε := by
  obtain ⟨b, sub, c, d, pos, one⟩ := exists_contDiff_tsupport_subset (n := ⊤) (Metric.ball_mem_nhds (pr (1 : RamanujanSelberg.G k r)) ε0)
  have t (s : ℝ) : IsAdelicTestFunction₂ Sg (fn Sg L fun x => (s * b x : ℝ)) :=
    isTestFunction_bump Sg hL (Complex.ofRealCLM.contDiff.comp (contDiff_const.mul d)) (c.comp_left (g := fun y => ((s * y : ℝ) : ℂ)) (by simp))
  have := Z.h
  have : BorelSpace (RamanujanSelberg.G k r) := ⟨rfl⟩
  have I0 := Continuous.integral_pos_of_hasCompactSupport_nonneg_nonzero (μ := Z.μ) (x := 1) (by exact ((t 1).1 []).1.norm) (t 1).2.2.1.norm
    (fun _ => norm_nonneg _) (by simp [fn, one])
  generalize eI : integral (G := ℝ) Z.μ _ = I at I0
  have e := (integral_const_mul I⁻¹ _).trans ((congrArg _ eI).trans (inv_mul_cancel₀ I0.ne'))
  refine ⟨_, t I⁻¹, ?_, .trans (congrArg _ (funext fun g => ?_)) e, by simp only [fn_inv]; exact lev_fn Sg _,
    fun g h => (ite_ne_right_iff.1 h).imp_right fun h => sub (subset_tsupport _ fun z => h (by simp [z]))⟩
  · refine .trans (congrArg _ (funext fun g => ?_)) (integral_complex_ofReal.trans (congrArg Complex.ofReal e))
    unfold fn; split_ifs <;> simp [abs_of_nonneg (pos ⟨_, rfl⟩).1]
  · unfold fn; split_ifs <;> simp [abs_of_pos I0]

end Bump
open Bump

theorem exists_bump (hV : V ∈ 𝓝 1) {L : ℕ} (hL : 0 < L) : ∃ α, IsAdelicTestFunction₂ Sg α ∧ ∫ g, α g ∂Z.μ = 1 ∧ ∫ g, ‖α g‖ ∂Z.μ = 1 ∧ ArtinGalois.AdelicMeasuresSpectralDensities.Lev L (fun g => α g⁻¹) ∧
    ∀ g, α g ≠ 0 → ∃ a ∈ V, IsArchimedeanElement a ∧ (∀ i j, (g.val i j).1 = (a.val i j).1) ∧ ∀ w, Z.L2 Sg w → ArtinGalois.AdelicMeasuresSpectralDensities.Lev L w → ∀ x, w (x * g) = w (x * a) := by
  obtain ⟨_, -, ε, ε0, small⟩ := exists_small ∅ hV
  obtain ⟨α, a, b, c, d, e⟩ := exists_fn Z Sg hL ε0
  refine ⟨α, a, b, c, d, fun g h => ?_⟩
  obtain ⟨m, s⟩ := e g h
  refine ⟨cut ∅ g, by simpa using small g ⟨m.1, by simp⟩ s, fun v => by simp, fun i j => by rw [← inf_apply, ← inf_apply, inf_cut], fun w hw lev x => ?_⟩
  rw [apply_cut Z Sg hw m.1, ← lev ((cut ∅ g)⁻¹ * cut Sg g) ?_ ?_ (x * cut ∅ g), mul_assoc, mul_inv_cancel_left]
  · intro i j
    rw [← inf_apply, map_mul, map_inv, inf_cut, inf_cut, inv_mul_cancel]; rfl
  · intro v
    by_cases hv : v ∈ Sg
    · simpa [hv] using And.intro (m.1 v) (m.2 v hv)
    · simp [hv]

theorem exists_bump₀ (hV : V ∈ 𝓝 1) : ∃ α, IsAdelicTestFunction₂ Sg α ∧ ∫ g, α g ∂Z.μ = 1 ∧ ∫ g, ‖α g‖ ∂Z.μ = 1 ∧
    ∀ g, α g ≠ 0 → ∃ a ∈ V, ∀ w, Z.L2 Sg w → ∀ x, w (x * g) = w (x * a) := by
  obtain ⟨L, hL, ε, ε0, small⟩ := exists_small Sg hV
  obtain ⟨α, a, b, c, -, e⟩ := exists_fn Z Sg hL ε0
  exact ⟨α, a, b, c, fun g h => ⟨_, small g (e g h).1 (e g h).2, fun w hw => apply_cut Z Sg hw (e g h).1.1⟩⟩

end ArtinSoluble.X.A12.P3.SmoothApproximation
