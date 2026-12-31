import Gln.GaussianModel.AllRanks.Units.FirstLegDensity
import Gln.GaussianModel.AllRanks.Units.SecondLegKernels
import Gln.GaussianModel.AllRanks.Units.CommonBase
import Gln.GaussianModel.AllRanks.Units.Powers
import Gln.GaussianModel.AllRanks.Base.Kernels
import Gln.GaussianModel.AllRanks.Twisted.Main

noncomputable section

namespace Grand
open GaussianFoundations GaussianFoundations.Galois Filter Topology Maass Function Descent Far

variable {L : Lin} [World L] [Arith L] {n : ℕ} [HasField n] [NeZero n] {ι : Type} [Finite ι] {s : Sight n (Sht (matrices L) n)} {t δ ε : ℝ}

namespace Stage
variable (S : Stage (matrices L) n)

abbrev sight (h : Lens S.flow) : Sight n (Sht (matrices L) n) := h.sight S.ext.emb fun _ _ => S.isOver.const

theorem generated : S.flow.Generated := S.isOver.generated S.base le_rfl

theorem exists_base : ∃ l ≤ Base.fresh S.var, l.NeBot ∧ ∀ h : Lens S.flow, ∃ c, h.IsBase c l id := S.generated.exists_base S.full S.pointed

theorem exists_second (H : FarHeight (matrices L) n) : ∃ h, S.sight h = H.sight := by
  obtain ⟨e, emb, pt⟩ := H.exists_lineExt
  obtain ⟨O⟩ := nonempty_above H.line H.isFull_line 0
  let x := e.comp H.isGeneric.lineExt
  have eq {ι : Type} [Finite ι] (X : (Sht (matrices L) n).Sub ι) : x.emb X = H.emb X := congr($emb (H.emb X))
  have zero : x.pt 0 = 0 := pt 0
  let V := S.view x O zero (Theta.offsetMean n) Theta.offsetMean_le_far fun X => by simpa [eq] using H.neutral_coeff X
  have ready : V.Ready (Base.smooth n) := ⟨V.takes_after S.pointed (S.takes_hom x O zero), fun w p s _ =>
    (s.eventually_all.2 fun ψ _ => H.exists_size_frame O ⟨w, p⟩ ψ).exists.imp fun c h t q δ z => by
      have m := H.lineFrame_mem (⟨t, q⟩ * ⟨w, p⟩)
      refine ⟨_, ⟨O.isOver.frames _ m, by simp [O.ext.width_eq m], ?_⟩, fun ψ i => (h ψ i ⟨t, q⟩).imp (·.mono le_rfl z.le) (·.mono le_rfl z.le)⟩
      exact rk_eq_card.1 (by simp [Frame.rk_K, O.ext.width_eq m, O.ext.unit_eq m, (mul_pos q p).le]; field_simp)⟩
  refine ⟨⟨V, H.scalars, FarHeight.hasThetas O.isGround O.base, O.free (Translates.smul_injective 0), S.takes_hom x O zero, fun X a ε p => ?_⟩,
    congrArg (Sight.mk H.world · H.scalars) (SitedFieldEmbedding.ext fun _ _ X => ((congrArg _ (S.hom_emb x O X)).trans (General.ofExt_emb O.isGround _ Theta.offsetMean_le_far _)).trans (eq X))⟩
  obtain ⟨Y, -, d, k⟩ := S.generated.limit (𝓗 := {V}) Base.dense_smooth (forall_eq.2 ready) S.full X a ε p
  exact ⟨Y, (k V rfl).imp fun _ => (⟨d, ·⟩)⟩

theorem exists_first (H : FarHeight (matrices L) n) (m : Mirror (matrices L) n) : ∃ h, S.sight h = H.sight.mirror m := by
  obtain ⟨O⟩ := nonempty_above ((Sht.line (matrices L) n).map (H.emb.comp m.emb)).full (Curve.isFull_full _) 0
  let x := (Curve.Ext.ofFull _).comp (.ofMap (Sht.line (matrices L) n) (H.emb.comp m.emb))
  have emb : x.emb = H.emb.comp m.emb := rfl
  have cross : Twisted.HasCross (FarHeight.dual O.isGround) H.line 0 := FarHeight.hasCross H m O emb rfl
  refine ⟨⟨S.first H m O emb fun _ => rfl, H.scalars.comp .fourierOperator, FarHeight.hasThetas_dual O.isGround O.base cross, O.free (Translates.smul_injective 0),
    S.takes_hom x O rfl, fun X a ε p => ?_⟩, congrArg (Sight.mk H.world · (H.scalars.comp .fourierOperator)) (SitedFieldEmbedding.ext fun _ _ X => (congrArg _ (S.hom_emb x O X)).trans (General.ofExt_emb O.isGround _ Theta.farMean_le_far _))⟩
  obtain ⟨Y, -, d, k⟩ := S.field_le_first H m O emb (fun _ => rfl) a ε p
  exact ⟨Y, (k _ rfl).imp fun _ => (⟨d, ·⟩)⟩

theorem exists_lens (far : s.IsFar) : ∃ h, S.sight h = s := by
  induction far with
  | second H => exact S.exists_second H
  | first H m => exact S.exists_first H m
  | flow _ ξ h =>
    obtain ⟨h, rfl⟩ := h
    exact ⟨h.relabel (S.isSymmetry_flow ξ) (g := 1) (fun u => by rw [Units.val_one, Matrix.one_mulVec]; rfl) (.smul ξ.exp) (by simp),
      congrArg (Sight.mk h.L · _) (SitedFieldEmbedding.ext fun _ _ X => congrArg (h.rationalConstantsEmbedding ·) (S.isOver.flow_emb ξ X))⟩
  | act _ g h =>
    obtain ⟨h, rfl⟩ := h
    exact ⟨h.relabel (S.isSymmetry_act g.2) (g := g) (fun _ => rfl) (.act g) (by simp),
      congrArg (Sight.mk h.L · _) (SitedFieldEmbedding.ext fun _ _ X => congrArg (h.rationalConstantsEmbedding ·) (S.isOver.act_emb g.2 X))⟩

end Stage

instance hasFarUnits : HasFarUnits (matrices L) n := by
  obtain ⟨S⟩ : Nonempty (Stage (matrices L) n) := inferInstance
  obtain ⟨l, fresh, _, base⟩ := S.exists_base
  exact ⟨(Lens.hasUnits (𝓗 := .univ) S.pointed S.free fresh (fun h _ => base h) S.ext.emb (fun _ _ => S.isOver.const) fun _ => S.onto).mono
    fun _ far => (S.exists_lens far).imp fun _ => (⟨trivial, ·⟩)⟩

theorem Jets.emb_div {k k' : Lin} [Tensor k] [Tensor k'] (j : SitedFieldEmbedding k k') (X Y : InvertibleMatrixClass k) : InvertibleMatrixClass.emb j (X / Y) = InvertibleMatrixClass.emb j X / InvertibleMatrixClass.emb j Y := by
  obtain ⟨a, rfl⟩ := Y.exists_rep
  rw [div_eq_mul_inv, map_mul, ← matrixClass_inv, InvertibleMatrixClass.emb_matrixClass, InvertibleMatrixClass.emb_matrixClass, map_inv, matrixClass_inv, div_eq_mul_inv]

namespace Sight.IsFar
variable (far : s.IsFar)
include far

theorem neutral_const (X : (Const L).Sub ι) : Neutral (s.emb (Sht.const _ n X)) := by
  induction far with
  | second H | first H => simpa using H.neutral_coeff X
  | flow _ _ h | act _ _ h => simpa using h

theorem disc_mult (a : (Fld n)ˣ) (σ : Exponent n) : disc (s.ρ (multGL n a • σ.val)) (s.ρ σ) = 0 := by
  refine (disc_nonneg ..).antisymm' (le_of_forall_pos_le_add fun ε p => ?_)
  obtain ⟨u, h⟩ := HasFarUnits.out σ _ (half_pos p) {s, s.act (multGL n a)} (Set.pair_subset far (far.act ⟨_, multGL_mem a⟩)) (by simp)
  have k := h (s.act (multGL n a)) (by simp)
  rw [gap_comp, show Sht.act (matrices L) (multGL n a) = .id _ from SitedFieldEmbedding.ext fun _ _ X => Sht.act_multGL X a, InvertibleMatrixClass.emb_id, Operator.act_apply] at k
  grw [disc_triangle _ (InvertibleMatrixClass.emb s.emb u), disc_comm, zero_add, ← add_halves ε]
  exact add_le_add k (h s (by simp))

theorem gap_mult (u) (a : (Fld n)ˣ) (σ : Exponent n) : s.gap u (multGL n a • σ.val) = s.gap u σ :=
  le_antisymm ((disc_triangle _ (s.ρ σ) _).trans (add_le_of_nonpos_right ((disc_comm ..).trans (far.disc_mult a σ)).le))
    ((disc_triangle ..).trans (add_le_of_nonpos_right (far.disc_mult a σ).le))

theorem hasSize_flow (ξ : ℝ) (X : (Sht (matrices L) n).Sub ι) : HasSize (s.emb (Sht.flow _ n ξ X)) (ξ.exp * t) δ ↔ HasSize (s.emb X) t δ := by
  induction far generalizing X with
  | second H => exact H.hasSize_flow X ξ
  | first H m => simpa [m.map_flow] using H.hasSize_flow (m X) ξ
  | flow _ η h => simpa [Sht.flow_flow, add_comm] using h (Sht.flow _ n η X)
  | act _ g h => simpa [Sht.act_flow] using h (Sht.act _ g X)

theorem size_of_gap_flow {X} {φ : Exponent n} (one : 1 ≤ t) (h : s.gap (InvertibleMatrixClass.emb (Sht.flow _ n t⁻¹.log) X) φ < ε) : (InvertibleMatrixClass.emb s.emb X / s.ρ (t • φ.val)).Size (t * ε) ε := by
  obtain ⟨η, p, lt⟩ := exists_pos_mul_lt (sub_pos.2 h) 2
  have z := one_pos.trans_le one
  obtain ⟨u, k⟩ := HasFarUnits.out (t • φ) η p {s, s.flow t⁻¹.log} (Set.pair_subset far (far.flow _)) (Set.toFinite _)
  have a := k _ (.inr rfl)
  rw [gap_comp, Operator.smul_apply, Real.exp_log (inv_pos.2 z), show (t • φ).val = t • φ.val from rfl, inv_smul_smul₀ z.ne'] at a
  have b := size_of_disc ((disc_triangle ..).trans (add_le_add (show s.gap (InvertibleMatrixClass.emb (Sht.flow _ n t⁻¹.log) X) φ ≤ ε - 2 * η by linarith) ((disc_comm ..).trans_le a)))
  have c : (InvertibleMatrixClass.emb s.emb X / InvertibleMatrixClass.emb s.emb u).Size (t * (ε - 2 * η + η)) (ε - 2 * η + η) := by
    simp only [← Jets.emb_div] at b ⊢
    generalize X / u = Y at b
    obtain ⟨y, rfl⟩ := Y.exists_rep
    simp only [InvertibleMatrixClass.emb_matrixClass, InvertibleMatrixClass.size_matrixClass, Auto.graph_hom] at b ⊢
    rwa [← far.hasSize_flow t⁻¹.log, Real.exp_log (inv_pos.2 z), inv_mul_cancel_left₀ z.ne']
  exact (c.trans (size_of_disc (k s (.inl rfl)))).mono (by nlinarith) (by linarith)

end Sight.IsFar

theorem Stage.powers (S : Stage (matrices L) n) {h : Lens S.flow} (far : (S.sight h).IsFar) {σ : Test (Fin n) ℝ} {τ : Exponent n} {β β'}
    (compact : HasCompactSupport σ) (zero : ∫ x, σ x = 0) (b : Jets.Apart β σ) (b' : Jets.Apart β' σ)
    (e : ∀ x, τ.val x = (∫ u, σ (u + x) * β (shift u)) - ∫ u, σ (u + x) * β' (shift u)) (c : ℝ) (p : 0 < ε) :
    ∀ᶠ l : ℕ in atTop, ∀ᶠ a : ℕ in atTop, ∀ᶠ δ in 𝓝[>] 0, ∀ᶠ T in h.bases c, ∀ F m m', Lens.Acts S.var σ β β' T δ F m m' →
      ((matrixClass (m ^ a * (m' ^ a)⁻¹) ^ l).map h.rationalConstantsEmbedding / h.ρ τ.val ^ (a * l)).Size (a * l * ε) ε := by
  filter_upwards [h.powers S.pointed compact zero b b' e c (half_pos p), eventually_gt_atTop 0] with l k pl
  filter_upwards [k, eventually_gt_atTop 0] with a k pa
  refine k.mono fun δ k => k.mono fun T k F m m' acts => ?_
  replace k := (k F m m' acts).trans_lt (half_lt_self p)
  have const := Auto.mul_mem (Auto.pow_mem acts.const a) (Auto.inv_mem (Auto.pow_mem acts.const' a))
  generalize m ^ a * (m' ^ a)⁻¹ = R at k const
  obtain ⟨r, eq⟩ := Jets.exists_auto_below S.ext.emb (S.onto const)
  have emb (f : PartialFieldEmb S.var.const h.L) (j : SitedFieldEmbedding _ h.L) (e : f (S.ext.emb r.1.graph) = j r.1.graph) : (matrixClass R ^ l).map f = InvertibleMatrixClass.emb j (matrixClass r ^ l) := by
    rw [InvertibleMatrixClass.map_pow _ (InvertibleMatrixClass.over_matrixClass_iff.2 const), map_pow, InvertibleMatrixClass.map_matrixClass _ const, InvertibleMatrixClass.emb_eq j (b := .map f.toPHom R) (by rw [Auto.graph_map _ const, ← eq, e])]
  rw [emb _ ((S.sight h).emb.comp (Sht.flow _ n (a * l : ℝ)⁻¹.log)) (by rw [h.flowed_apply (by positivity), flow_emb, S.isOver.flow_emb]; rfl)] at k
  rw [emb _ (S.sight h).emb rfl, ← h.ρ.nsmul, ← Nat.cast_smul_eq_nsmul ℝ, Nat.cast_mul]
  exact far.size_of_gap_flow (mod_cast Nat.mul_pos pa pl) (by simpa only [Sight.gap, InvertibleMatrixClass.emb_comp] using k)

end Grand
