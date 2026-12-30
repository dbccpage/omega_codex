import Gln.GaussianModel.AllRanks.Heights.FarCycle.GenericIntegerPoints
import Gln.GaussianModel.AllRanks.Heights.Pencil.MonomialModel
import Gln.GaussianModel.AllRanks.Heights.Pencil.Operations
import Gln.GaussianModel.AllRanks.Heights.Limit
import Gln.GaussianModel.AllRanks.ShtukaField.FarPoints
import Gln.GaussianModel.AllRanks.AmbientModel.FrameIndependence
import Gln.GaussianModel.MaassForms.RichFields.UltraproductRealisation

noncomputable section

namespace Grand.FarCycle
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass RankTwoForms.Planes Filter Topology Far Real
open GaussianFoundations.Motives (Qbar)

variable {τ : Scale} {L : Lin} [World L] (W : AllFields τ L) {𝕂 : Type} [Field 𝕂] {𝔢 : 𝕂 →+* Qbar} (ι : Type) [Fintype ι] [DecidableEq ι] {κ μ ν : Type} [Finite κ] [Finite μ] [Finite ν] {l ε : ℝ}

def kern (l : ℝ) (z : ℚ) (ε : ℝ) : L.Sub Unit := ((levels W).frame l).kernel Unit 1 z ε

theorem kern_eq (l z ε) : kern W l z ε = ((levels W).frame l).model 1 {()} (fun _ => z) fun _ => ε := Acts.kernel_eq_model _ (by simp)

theorem on_kern (l z ε) : On (levels W).sites (kern W l z ε) := (levels W).on_kernel

theorem kern_max (l z ε) : kern W l z (max ε 0) = kern W l z ε := by simp [kern, Acts.kernel, Acts.jet]

theorem rk_kern (l z) (p : 0 ≤ ε) : rk (kern W l z ε) = max (1 - ε) 0 := by rw [kern_eq, Acts.rk_model_eq _ (by simp)]; simp [p]

theorem ddeg_taylorSize_le_logHeight (z : ℚ) : ddeg (taylorSize W z) ≤ _root_.Height.logHeight₁ z + log 2 := (degree_taylorSize_le z).trans (by simp [Rat.logHeight₁_eq_log_max])

theorem hasSize_kern (p : 0 < l) (z : ℚ) (e : 0 ≤ ε) : HasSize (kern W l z ε) (ε * l * (_root_.Height.logHeight₁ z + log 2)) 0 :=
  .of_height_le₂ (Frame.bdl_frame_kernel _) ((Frame.ht_kernel_le _ zero_le_one e).trans (by grw [(levels W).scale_width p, ddeg_taylorSize_le_logHeight]; linarith))

theorem logHeight_int (z : ℤ) : _root_.Height.logHeight₁ (z : ℚ) = log z := by
  obtain rfl | n := eq_or_ne z 0
  · simp
  rw [Rat.logHeight₁_eq_log_max, max_eq_left (by simp; lia)]; simp

omit [Fintype ι] [DecidableEq ι] in
variable {ι} in
theorem isCount_rk_directSum_inf {σ : Type} [Fintype σ] (p : σ → Equiv.Perm Site) (g : σ → ι × Pos × ℝ) (C : L.Sub σ) :
    IsCount fun x : ι → ℤ => rk (directSumSub₂ (fun s => perm (p s) (kern W (g s).2.1 (x (g s).1) (g s).2.2)) ⊓ C) := by
  refine ⟨by simp, fun a b c₀ t lt => ?_⟩
  choose Y m using fun s => Pencil.exists_member ((levels W).frame (g s).2.1) (by rw [(levels W).scale_width (g s).2.1.2]; exact (g s).2.1.2) 1 {()}
    (fun _ => a (g s).1) (fun _ => b (g s).1) fun _ => (g s).2.2
  replace m := (Pencil.Line.Member.member_directSumSub fun s => ((m s).perm (p s)).mono (Set.subset_univ _) le_rfl le_rfl).restrict ⟨_, Int.cast_injective⟩
  have pos := sub_pos.2 lt
  refine atTop_le_cofinite (Set.not_infinite.1 fun inf => ?_)
  generalize Finset.sum (M := ℝ) (.univ : Finset σ) _ = D at m; generalize Finset.sum (M := ℝ) (.univ : Finset σ) _ = h at m
  obtain ⟨N, big⟩ := exists_lt_nsmul (pow_pos pos 2) (4 * D * h)
  obtain ⟨s, sub, rfl⟩ := inf.exists_subset_card_eq N
  exact big.not_ge ((nsmul_eq_mul ..).trans_le (m.card_le_of_point C pos c₀ fun c m => by simpa [kern_eq] using sub m))

structure Base (𝔢 : 𝕂 →+* Qbar) (ι : Type) [Fintype ι] [DecidableEq ι] extends Grid ι where
  Φ : Lin
  [tensor : Tensor Φ]
  [complete : Complete Φ]
  const : SitedFieldEmbedding L Φ
  swaps : const.range.Swaps ⊤
  gen : ι × Pos × ℝ → Φ.Sub Unit
  adjoin : const.range.adjoin gen = ⊤
  M : ι → Lin
  [world : ∀ i, World (M i)]
  limit (i) : ModelUltralimit (𝒱 i) (fun _ => L) unit (M i)
  emb (i) : SitedFieldEmbedding Φ (M i)
  to_const {κ : Type} [Finite κ] (X : L.Sub κ) (i) : (limit i).To (fun _ => X) (emb i (const X))
  neutral {κ : Type} [Finite κ] (X : L.Sub κ) (i) : Neutral (emb i (const X))
  to_gen (g i) : (limit i).To (fun k => kern W g.2.1 (pt k g.1) g.2.2) (emb i (gen g))

attribute [instance] Base.tensor Base.complete Base.world

instance [IsRich L] [Nonempty ι] : Nonempty (Base W 𝔢 ι) := by
  have G : Grid ι := Classical.arbitrary _
  have : (⨆ i, (G.𝒱 i : Filter ℕ)).NeBot := iSup_neBot.2 ⟨Classical.arbitrary _, inferInstance⟩
  obtain ⟨Φ, _, _, j, A, type, adjoin, -, swaps⟩ := exists_realisation (l := ⨆ i, (G.𝒱 i : Filter ℕ)) (c := fun _ => .id L)
    (B := fun k (g : ι × Pos × ℝ) => kern W g.2.1 (G.pt k g.1) g.2.2) fun α _ p g C => by
      have := Fintype.ofFinite α
      refine ⟨_, tendsto_iSup.2 fun i => (G.tendsto_count i (isCount_rk_directSum_inf W p g (C.reindex (.sigmaPUnit α)))).congr fun k => ?_⟩
      refine .trans (congrArg rk ?_) (rk_reindex (.sigmaPUnit α) _)
      ext; simp [blockOf]
  choose M _ Λ using fun i => HasLimits.out (G.𝒱 i) (fun _ => L) G.unit (G.le_atTop i) G.unit_pos
  replace Λ i := (Λ i).some
  choose d diag using fun i => Pencil.exists_constant (Λ i) (G.tendsto_unit i)
  have (i) (g : ι × Pos × ℝ) : ∃ Y, (Λ i).To (fun k => kern W g.2.1 (G.pt k g.1) g.2.2) Y := (Λ i).exists_lim <| .of_ht_le <|
    ((((G.tendsto_log i g.1).add ((G.tendsto_unit i).const_div_atTop (log 2))).const_mul (max g.2.2 0 * g.2.1)).eventually_le_const (lt_add_one _)).mono fun k l => by
      have ⟨b, h⟩ := hasSize_zero.1 (hasSize_kern W g.2.1.2 (G.pt k g.1) (le_max_right g.2.2 0))
      rw [kern_max] at b h
      exact ⟨b, le_trans (by rw [← add_div, mul_div, ← logHeight_int]; exact div_le_div_of_nonneg_right h (G.unit_pos k).le) l⟩
  choose Y y using this
  have same i := (type.mono (le_iSup (fun i => (G.𝒱 i : Filter ℕ)) i)).sameType (j' := d i) (A' := Y i) fun α _ p g C =>
    ((Limit.To.sigma fun a => (Λ i).to_perm (p a) (y i (g a))).inf (diag i C).1).tendsto_rk
  refine ⟨⟨G, Φ, j, (swaps fun g => .of_forall fun p ε pos => ?_).1, A, adjoin, M, Λ, fun i => (same i).extend.after (.id Φ) (by simp [adjoin]),
    fun X i => by simpa using (diag i X).1, fun X i => by simpa using (diag i X).2, fun g i => by simpa using y i g⟩⟩
  obtain ⟨u, b, e⟩ := ((levels W).frame g.2.1).ordinary.exists_turn (((levels W).frame g.2.1).move p).ordinary rfl
    (by rw [(levels W).scale_width g.2.1.2]; exact g.2.1.2)
  refine ⟨u.graph, .of_forall fun k => (dist_eq_zero.2 ?_).trans_lt pos⟩
  rw [kern_eq, ← Frame.model_move]
  refine .trans ?_ (e _ _ _ _ (by simp))
  ext y; rw [mem_turn, Lin.Map.mem_image]
  exact exists_congr fun x => and_congr_right' (Iff.trans (b := u.graph.Rel x y) ⟨fun h => h (), fun h _ => h⟩ (by simp))

namespace Base
variable {W ι} (C : Base W 𝔢 ι)

abbrev k : SubField C.Φ := C.const.range

theorem packings : C.k.HasPackings := fun κ _ _ =>
  have ⟨Φ, p, _⟩ := World.exists_packing (L := L) κ
  ⟨C.const Φ, p.hom C.const.toHom, by simp⟩

theorem rich : C.k.Rich := ⟨C.packings, C.swaps.mono le_rfl le_top⟩

@[reducible] def height (i : ι) : Maass.Height C.k ⊤ where
  L := C.M i
  emb := (C.emb i).toPartialFieldEmb ⊤
  le := le_top
  neutral := by rintro _ _ _ ⟨X, -, rfl⟩; exact C.neutral X i

def Rep (X : ℕ → L.Sub κ) (Y : C.Φ.Sub κ) : Prop := ∀ i, (C.limit i).To X (C.emb i Y)

def IsFun (X : ℕ → L.Sub κ) : Prop := ∃ Y, C.Rep X Y

namespace Rep
variable {C} {X X' : ℕ → L.Sub κ} {Y Y' : C.Φ.Sub κ}

protected theorem const (X : L.Sub κ) : C.Rep (fun _ => X) (C.const X) := C.to_const X

theorem natural₂ (E : ∀ {L : Lin}, L.Sub κ → L.Sub μ → L.Sub ν) (e : ∀ {L L' : Lin} (φ : Hom L L') X Z, φ (E X Z) = E (φ X) (φ Z)) {X' Y'}
    (h : C.Rep X Y) (h' : C.Rep X' Y') : C.Rep (fun k => E (X k) (X' k)) (E Y Y') := fun i => by rw [e]; exact ModelUltralimit.to_natural₂ E e (h i) (h' i)

protected theorem inf (h : C.Rep X Y) (h' : C.Rep X' Y') : C.Rep (fun k => X k ⊓ X' k) (Y ⊓ Y') := natural₂ (· ⊓ ·) (by simp) h h'

protected theorem sup (h : C.Rep X Y) (h' : C.Rep X' Y') : C.Rep (fun k => X k ⊔ X' k) (Y ⊔ Y') := natural₂ (· ⊔ ·) (by simp) h h'

protected theorem perm (h : C.Rep X Y) (g) : C.Rep (fun k => perm g (X k)) (perm g Y) := fun i => by simpa using (C.limit i).to_perm g (h i)

protected theorem relImage (h : C.Rep X Y) (R : L.Sub (κ ⊕ μ)) : C.Rep (fun k => R.relImage (X k)) ((C.const R).relImage Y) :=
  natural₂ relImage (by simp) (.const R) h

protected theorem relPreimage (h : C.Rep X Y) (R : L.Sub (μ ⊕ κ)) : C.Rep (fun k => R.relPreimage (X k)) ((C.const R).relPreimage Y) :=
  natural₂ relPreimage (by simp) (.const R) h

protected theorem finsetInf {β : Type*} {s : Finset β} {X : β → ℕ → L.Sub κ} {Y} (h : ∀ a ∈ s, C.Rep (X a) (Y a)) : C.Rep (fun k => s.inf (X · k)) (s.inf Y) :=
  fun i => by simpa using Limit.To.finsetInf fun a m => h a m i

theorem congr (h : C.Rep X Y) (e : ∀ i, ∀ᶠ k in C.𝒱 i, X k = X' k) : C.Rep X' Y := fun i => (h i).congr (e i)

theorem tendsto_dist (h : C.Rep X Y) (h' : C.Rep X' Y') (i) : Tendsto (fun k => dist (X k) (X' k)) (C.𝒱 i) (𝓝 (dist Y Y')) := by
  simpa using (h i).tendsto_dist (h' i)

theorem unique [Nonempty ι] (h : C.Rep X Y) (h' : C.Rep X Y') : Y = Y' := by simpa using (h (Classical.arbitrary _)).unique (h' _)

end Rep

variable {C} [Nonempty ι]

theorem IsFun.of_near {X : ℕ → L.Sub κ} (h : ∀ ε > 0, ∃ E, C.IsFun E ∧ ∀ k, dist (E k) (X k) ≤ ε) : C.IsFun X := by
  let f (Y : C.Φ.Sub κ) i := (C.limit i).toUProd (C.emb i Y)
  have iso : Isometry f := .of_nndist_eq fun Y Z => by rw [nndist_pi_def]; simp [f, nndist_dist, Finset.sup_const]
  obtain ⟨Y, e⟩ := iso.isClosedEmbedding.isClosed_range.closure_subset (a := fun i => ulim (C.𝒱 i) X) <| Metric.mem_closure_range_iff.2 fun ε p => by
    obtain ⟨E, ⟨Y, y⟩, d⟩ := h _ (half_pos p)
    refine ⟨Y, (dist_pi_lt_iff p).2 fun i => lt_of_le_of_lt ?_ (half_lt_self p)⟩
    rw [dist_comm, show f Y i = _ from (C.limit i).to_iff.1 (y i)]; exact dist_ultralimit_le (.of_forall d)
  exact ⟨Y, fun i => (C.limit i).to_iff.2 (congrFun e i)⟩

theorem IsFun.of_factor {X : ℕ → L.Sub Unit} {S : Set Site} (c : S.Countable) (o : ∀ k, On S (X k))
    (h : ∀ ε > 0, ∃ E Q, C.IsFun E ∧ On Sᶜ Q ∧ 0 < rk Q ∧ ∀ k, E k ≤ X k ⊓ Q ∧ exc (X k ⊓ Q) (E k) ≤ ε * rk Q) : C.IsFun X := .of_near fun ε p => by
  obtain ⟨E, Q, ⟨Y, y⟩, q, pos, near⟩ := h (ε / 2 / (2 / ε + 1)) (by positivity)
  have one (Z : L.Sub Unit) : rk Z ≤ 1 := by simpa using rk_le_card Z
  have (J : ℕ) : ∃ F R, C.IsFun F ∧ On Sᶜ R ∧ (1 - rk R) * (1 + J * rk Q) ≤ 1 ∧ ∀ k, F k ≤ X k ∧ exc (X k ⊓ R) (F k) ≤ ε / 2 / (2 / ε + 1) * (J * rk Q) := by
    induction J with
    | zero => exact ⟨_, ⊥, ⟨_, .const ⊥⟩, by simp⟩
    | succ J ih =>
      obtain ⟨F, R, ⟨Z, z⟩, r, big, h⟩ := ih
      obtain ⟨T, t, ct, ot⟩ := On.exists_countable r
      obtain ⟨U, u, cu, ou⟩ := On.exists_countable q
      obtain ⟨g, fix, d⟩ := exists_copy c cu ct (Set.subset_compl_iff_disjoint_left.1 u)
      have x k : perm g (X k) = X k := On.fixed (o k) fix
      have q' : On Sᶜ (perm g Q) := On.mono (On.image q g) (by rintro _ ⟨s, n, rfl⟩ m; exact n (g.injective (fix _ m) ▸ m))
      refine ⟨_, R ⊔ perm g Q, ⟨_, z.sup (y.perm g)⟩, (On _).sup r q', ?_, fun k => ⟨sup_le (h k).1 ?_, ?_⟩⟩
      · have e := rk_sup_add_inf R (perm g Q)
        rw [(On.indep ot (On.image ou g) d).rk_inf, Emb.rk_eq] at e
        rw [eq_sub_of_add_eq e]; push_cast
        linarith [mul_nonneg (sub_nonneg.2 (one R)) (show 0 ≤ (J + 1) * rk Q ^ 2 by positivity)]
      · rw [← x k, Emb.le_iff]; exact (near k).1.trans inf_le_left
      have e : exc (X k ⊓ perm g Q) (perm g (E k)) = exc (X k ⊓ Q) (E k) := by rw [← (perm g).excess_hom_eq (X k ⊓ Q), Hom.map_inf, x]
      grw [Indep.inf_sup ⟨S, o k, r⟩ ⟨S, o k, q'⟩, excess_sup_sup, (h k).2, e, (near k).2]; push_cast; linarith
  obtain ⟨F, R, f, r, big, h⟩ := this ⌈2 / ε / rk Q⌉₊
  refine ⟨F, f, fun k => ?_⟩
  have lo := (div_le_iff₀ pos).1 (Nat.le_ceil (2 / ε / rk Q))
  have hi : ⌈2 / ε / rk Q⌉₊ * rk Q ≤ 2 / ε + 1 := by grw [Nat.ceil_lt_add_one (by positivity), add_one_mul, div_mul_cancel₀ _ pos.ne', one Q]
  have a : 1 - rk R ≤ ε / 2 := by rw [← one_div_div, le_div_iff₀ (by positivity)]; nlinarith [one R]
  have b := (h k).2
  grw [hi, div_mul_cancel₀ _ (by positivity)] at b
  rw [dist_of_le (h k).1]
  nlinarith [rk_le_rk_add_excess (X k ⊓ R) (F k), (On.indep_compl (o k) r).rk_inf, one R, one (X k)]

end Base
end Grand.FarCycle
