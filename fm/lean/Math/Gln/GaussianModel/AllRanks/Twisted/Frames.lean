import Gln.GaussianModel.AllRanks.Twisted.FunctionField
import Gln.GaussianModel.AllRanks.Twisted.CharacterEquidistribution
import Gln.GaussianModel.AllRanks.Units.FirstLegDensity

noncomputable section

namespace Grand
open GaussianFoundations GaussianFoundations.Galois Maass Filter Topology Function Descent Far Twisted Twisted.Values

def Twisted.Values.bounded {E L : Lin} [Tensor E] [World L] {I : Type} {l : Filter I} (x : Twisted.Values E L l) : SubField E where
  Mem X := ∀ ε > 0, ∃ s Y, x.Follows ε X Y ∧ ∀ i, HasSize (Y i) s 0
  top _ p := ⟨0, _, (follows_of_eq fun i => (x.val i).map_top).mono p.le, fun _ => .of_neutral (Class.top _)⟩
  inf a b ε p := let ⟨s, _, f, u⟩ := a _ (half_pos p); let ⟨t, _, g, v⟩ := b _ (half_pos p)
    ⟨s + t, _, (f.inf g).mono (add_halves ε).le, fun i => by simpa using (u i).inf (v i)⟩
  map a ε p := let ⟨s, _, f, u⟩ := a ε p; ⟨s, _, f.map _, fun i => (u i).map _⟩
  comap a ε p := let ⟨s, _, f, u⟩ := a ε p; ⟨s, _, f.comap _, fun i => (u i).comap _⟩
  closed _ _ := isClosed_of_closure_subset fun X m ε p => by
    obtain ⟨Z, a, d⟩ := Metric.mem_closure_iff.1 m _ (half_pos p)
    obtain ⟨s, Y, f, u⟩ := a _ (half_pos p)
    exact ⟨s, Y, fun δ q => (f δ q).mono fun i _ => by linarith [dist_triangle (x.val i X) (x.val i Z) (Y i), (x.val i).dist_le X Z], u⟩
  perm_mem g _ a ε p := let ⟨s, Y, f, u⟩ := a ε p; ⟨s, (perm g <| Y ·), by simpa [Follows] using f, by simpa using u⟩

variable {L : Lin} [World L] [Arith L] {n : ℕ} [HasField n] [NeZero n]

section
variable {k : Lin} [Tensor k] {A : Maass.Curve k (FarGroup n) (Fin n → 𝔸)} [Complete k] (O : Above A 0)

theorem Above.smul_base (ξ : FarGroup n) : ξ • O.var.base = O.ext.pt (shift.symm ξ) := by
  rw [O.base, ← map_smul]; exact congrArg _ (add_zero (shift.symm ξ))

theorem Above.tendsto_far : Tendsto (· • O.var.base) (cocompact (FarGroup n)) (far (FarGroup n) O.Pt) := by
  simp only [O.smul_base, ← far_self]; exact Theta.tendsto_far O.ext.pt O.ext.injective

end

namespace Stage
variable (S : Stage (matrices L) n) (H : FarHeight (matrices L) n) (m : Mirror (matrices L) n) {δ : ℝ}

theorem exists_bound_values {X : S.field.Sub Unit} (f : S.var.field X) (p : 0 < δ) :
    ∃ s, ∀ᶠ ξ : FarGroup n in cocompact _, ∃ Y, S.ext.emb Y = S.var.val (ξ • S.var.base) X ∧ HasSize (H.emb (m Y)) s δ := by
  obtain ⟨W⟩ := Theta.nonempty_bridge S.var.rational_base
  obtain ⟨y, ey⟩ := (W.values S.tendsto_far).exists_lift S.ext.emb fun ξ _ _ X => S.isOver.const_eq ▸ S.var.const_val (S.var.rational_base.smul ξ) (W.field_j X)
  let F := (y.push (H.emb.comp m.emb)).bounded.image W.j
  have mem {X : S.field.Sub Unit} {Z : (Fin n → 𝔸) → (Sht (matrices L) n).Sub Unit} {s : ℝ} (f : S.var.field X) (z : ∀ u, HasSize (H.emb (m (Z u))) s 0)
      (t : Tendsto (fun u => dist (S.var.val (S.ext.pt u) X) (S.ext.emb (Z u))) (cocompact _) (𝓝 0)) : F X := by
    obtain ⟨X, rfl⟩ := W.field_iff.1 f
    refine ⟨X, fun ε p => ⟨s, fun ξ => H.emb (m (Z (shift.symm ξ))), follows_of_le ?_, fun ξ => z _⟩, rfl⟩
    filter_upwards [(t.comp shift.symm.map_cocompact.le).eventually_le_const p] with ξ d
    rw [push_val, SitedFieldEmbedding.comp_apply, Emb.dist_eq, Emb.dist_eq, ← S.ext.emb.dist_eq, ey, W.values_val, S.smul_base, dist_comm]; exact d
  suffices le : S.var.field ≤ F by
    obtain ⟨X, a, rfl⟩ := SubField.image_apply.1 (le f)
    obtain ⟨s, Y, f, u⟩ := a _ (half_pos p)
    refine ⟨s, (f _ (half_pos p)).mono fun ξ d => ⟨y.val ξ X, (ey ξ X).trans (W.values_val _ ξ), ?_⟩⟩
    rw [dist_comm, push_val, SitedFieldEmbedding.comp_apply] at d; exact ((u ξ).move d).mono le_rfl (by linarith)
  obtain ⟨e, u, T, R, b, r, moves⟩ := (Sht.isGeneric (matrices L) n).vote_exists_coordInvariant_not_tendsto
  obtain ⟨A, a, t⟩ := m.exists_function S.ext S.var S.isOver.const_eq.ge S.isOver.frames b r
  refine S.isOver.field_le S.full a (fun c => ?_) (fun ι _ X c => ?_) fun ξ k z X bdl val => ?_
  · obtain ⟨Y, rfl⟩ := S.onto c
    refine moves (m Y) (tendsto_iff_dist_tendsto_zero.2 ((t.comp (f := tw) tw.toHomeomorph.map_cocompact.le).congr fun ξ => ?_))
    rw [comp_apply, ← tw_apply, tw_tw, S.var.val_const _ c, Emb.dist_eq, ← m.emb.dist_eq, dist_comm, m.apply_symm_apply]
  · obtain ⟨X, rfl⟩ := W.field_iff.1 (S.var.const_le c)
    refine ⟨X, fun ε p => ?_, rfl⟩
    obtain ⟨s, B, b, h, d⟩ := exists_hasSize (H.emb (m (y.val 1 X))) p
    refine ⟨s, fun _ => B, follows_of_le (.of_forall fun ξ => ?_), fun _ => hasSize_zero.2 ⟨b, h⟩⟩
    rwa [push_val, SitedFieldEmbedding.comp_apply, show y.val ξ X = y.val 1 X from S.ext.emb.eq_iff.1 (by simp only [ey, W.values_val, S.var.val_const _ c])]
  obtain ⟨s, size⟩ := H.vote_exists_hasSize_mixture b r (fun ξ w E => ((E.divisorAtFrequency ξ).divisorProfile, w.1)) fun _ E => let ⟨c, h⟩ := E.exists_apply_le
    ⟨_, c, E.hasCompactSupport_points.isCompact.image continuous_fst, fun ξ => ⟨fun u n => ⟨(u, _), subset_tsupport _ n, rfl⟩, fun _ => h _⟩⟩
  refine mem (Z := fun v => Sht.flow _ n ξ (m.symm (e.formulaMixtureVote u T (Sht.const _ n) ((Sht.model (matrices L) n).kernelsAtFrequency (tw ((k : ℚ)⁻¹ • v + z))))))
    (s := ξ.exp * s) bdl.1 (fun v => by rw [m.map_flow, m.apply_symm_apply, H.hasSize_flow]; exact size _) ?_
  refine (t.comp ((Homeomorph.smulOfNeZero (k : ℚ)⁻¹ (by simp)).trans (.addRight z)).map_cocompact.le).congr fun v => ?_
  rw [val, S.isOver.val_flow _ a.1, ← S.isOver.flow_emb,
    PartialRankEmbedding.dist_eq _ (S.var.const_le (S.var.const_val (S.isOver.rational _) a.1)) (S.var.const_le (S.isOver.const _))]; rfl

theorem exists_thick (w : Pos) : ∃ K : PhaseProfile (Addr n) → S.field.Sub Unit, (∀ χ, S.var.field (K χ)) ∧ ∀ s : Finset _, ∀ δ > 0, ∀ᶠ ξ : Addr n in cocompact _,
    ∃ U, Whole (Sht.line (matrices L) n) w U ∧ ∀ χ ∈ s, dist (S.ext.emb (m.symm (U.K (PhaseProfile.profileAtFrequency χ ξ)))) (S.var.val (ξ • S.var.base) (K χ)) ≤ δ := by
  classical
  obtain ⟨c, cont, e⟩ := exists_char
  obtain ⟨K, f, h⟩ := m.exists_twisted S.ext S.var S.isOver w
  let E (χ : PhaseProfile (Addr n)) : Divisor (TwistGroup n) ((Fin n → 𝔸) × 𝕋) := .ofContinuous _ _ (by simp) (by fun_prop) (χ.hasCompactSupport c)
  refine ⟨(K <| E ·), fun _ => f _, fun s δ p => ?_⟩
  filter_upwards [Tendsto.eventually shift.symm.map_cocompact.le (h (s.image E) δ p)] with ξ ⟨Θ, pack, d⟩
  obtain ⟨a, rfl⟩ := Auto.exists_graph (Maass.Descent.Limit.isPacking_iff.1 pack)
  have g := Sht.isGeneric (matrices L) n
  obtain ⟨U, u, -, k⟩ := Whole.exists_smul_off (A := ∅) ⟨g.frame_mem w, g.frame_width w, rk_eq_card.1 (by simp [Frame.rk_K, w.2.le, w.2.ne'])⟩ g.isFull_line
    (Auto.hom m.emb.toHom a) (by simp) (by simp)
  refine ⟨U, u, fun χ i => ?_⟩
  rw [show χ.profileAtFrequency ξ = (E χ).divisorAtFrequency ((twist n).1.mulVec (shift.symm ξ)) from Divisor.ext fun u => congrArg (χ u) (e _).symm, k, g.frame_K, dist_comm, S.smul_base]
  convert d _ (Finset.mem_image_of_mem E i) using 3
  rw [← m.emb.eq_iff, m.apply_symm_apply, show ∀ X : Lin.Sub _ Unit, turn a.1.graph X = a • X from fun X => by
    ext; simp [Auto.smul_unit, mem_turn, Lin.Map.mem_graph, Unique.forall_iff], Auto.hom_smul, m.apply_symm_apply]

theorem hasFrames : HasFrames S.var (Sht.line (matrices L) n) (S.ext.emb.comp m.symm.emb) H.emb := by
  refine ⟨fun s w z δ p => (S.exists_thick m ⟨w, z⟩).imp fun K h => ⟨fun χ _ => h.1 χ, (h.2 s δ p).mono fun ξ ⟨U, u, d⟩ => ⟨U, u.mem, u.width, u.top, d⟩⟩,
    fun s δ p => Eventually.frequently ?_⟩
  obtain ⟨K, f, h⟩ := S.exists_thick m 1
  choose t size using fun χ => S.exists_bound_values H m (f χ) (half_pos p)
  obtain ⟨W⟩ := Theta.nonempty_bridge S.var.rational_base
  have this (χ : PhaseProfile (Addr n)) : ∃ X, S.var.Subbundle₃ X ∧ dist X (K χ) ≤ δ / 2 := by
    obtain ⟨X, e⟩ := W.field_iff.1 (f χ)
    obtain ⟨_, B, b, -, d⟩ := exists_hasSize X (half_pos p)
    exact ⟨_, W.bdl_iff.2 b, by rwa [← e, Emb.dist_eq]⟩
  choose X b near using this
  have small (c : ℝ) : ∀ᶠ ε : ℝ in 𝓝[>] 0, ε * c ≤ δ := nhdsWithin_le_nhds (((continuous_mul_const c).tendsto' 0 0 (zero_mul c)).eventually_le_const p)
  filter_upwards [self_mem_nhdsWithin, s.eventually_all.2 fun χ _ => (small (t χ)).and (small (S.var.ht (X χ)))] with ε z l
  obtain ⟨r, rfl⟩ : ∃ r, Real.exp r = ε := ⟨_, Real.exp_log z⟩
  refine ⟨fun χ => (S.isOver.flow r).emb (X χ), fun χ i => ⟨((S.isOver.flow r).subbundle_emb_iff (b χ).1).2 (b χ), by
    rw [(S.isOver.flow r).ht_eq (b χ).1, scale_flowLevel]; exact (l χ i).2⟩, ?_⟩
  filter_upwards [h s _ (half_pos p), s.eventually_all.2 fun χ _ => size χ] with ξ ⟨U, u, d⟩ size
  obtain ⟨U', mem, w, -, k⟩ := Sht.exists_frame_flow r u.mem
  refine ⟨U', mem, w.trans (by rw [u.width]; exact mul_one _), ((congrArg U'.K (Divisor.ext fun _ => (mul_zero _).symm)).trans (k 0)).trans (by simp [u.top]), fun χ i => ?_⟩
  obtain ⟨Y, e, size⟩ := size χ i
  have d := d χ i
  rw [show Frame.K (P := FarGroup n) U' (Real.exp r • χ.profileAtFrequency ξ) = _ from k (χ.profileAtFrequency ξ)]
  constructor
  · rw [S.smul_base] at d ⊢
    rw [S.isOver.val_flow _ (b χ).1, SitedFieldEmbedding.comp_apply, m.symm.map_flow, ← S.isOver.flow_emb,
      PartialRankEmbedding.dist_eq _ (S.var.const_le (S.isOver.const _)) (S.var.const_le (S.var.const_val (S.isOver.rational _) (b χ).1)), ← add_halves δ]
    exact le_trans (dist_triangle_right ..) (add_le_add d (((S.var.val _).dist_le (b χ).1 (f χ)).trans (near χ)))
  · rw [← e, Emb.dist_eq, ← m.emb.dist_eq, m.apply_symm_apply, ← H.emb.dist_eq, dist_comm] at d
    exact ((H.hasSize_flow _ r).2 (size.move d)).mono (l χ i).1 (add_halves δ).le

end Stage
end Grand
