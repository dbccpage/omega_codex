import Gln.GaussianModel.AllRanks.Theta.ThinCell
import Gln.GaussianModel.AllRanks.Twisted.FunctionField
import Gln.GaussianModel.AllRanks.Twisted.Defs

noncomputable section

namespace Grand.Twisted
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Filter Topology Function MeasureTheory ComplexConjugate 𝔸
open GaussianFoundations.Integers (constants)

variable {k Ω₀ Ω₁ Ω L : Lin} [Tensor k] [Complete k] [IsRich k] [Tensor Ω₀] [Complete Ω₀] [IsRich Ω₀] [Tensor Ω₁] [Complete Ω₁] [IsRich Ω₁] [Tensor Ω] [Complete Ω]
  [IsRich Ω] [World L] [Tame L]

section
variable {G : HaarGroup} [Points G G] [Waves G] {P₀ P₁ P Q : Type} [MulAction G P₀] [Points G P₀] [MulAction G P₁] [Points G P₁] [MulAction G P] [Points G P]
  [MulAction G Q] [Points G Q] {B₀ : Curve Ω₀ G P₀} {B₁ : Curve Ω₁ G P₁} {B : Curve Ω G P} {A : Curve k G G} {C : Curve L G Q}

def Keeps {v₀ : B₀.Var} {v : B.Var} (ρ : v₀.Hom v (.refl G)) : Prop :=
  ∀ ⦃ι : Type⦄ [Finite ι] ⦃X : Ω₀.Sub ι⦄, v₀.field X → ∀ ξ : G, v.val (ξ • v.base) (ρ.emb X) = ρ.emb (v₀.val (ξ • v₀.base) X)

omit [Points G G] [Waves G] [IsRich Ω₀] [IsRich Ω] in
theorem Keeps.takes {v₀ : B₀.Var} {v : B.Var} {ρ : v₀.Hom v (.refl G)} (h : Keeps ρ) : ρ.Takes v₀.base v.base :=
  ⟨v.rational_base, fun _ a => by simpa only [one_smul] using h a 1⟩

structure Common (x : A.Ext C) (v₀ : B₀.Var) (v₁ : B₁.Var) {v : B.Var} (H : General v L) (j₀ : SitedFieldEmbedding k Ω₀) (j₁ : SitedFieldEmbedding k Ω₁) : Prop where
  full : A.IsFull
  bound : A.bound = 0 ∧ C.bound = 0
  neutral : ∃ F : SubField k, F.Rich ∧ ∀ {ι : Type} [Finite ι] {X : k.Sub ι}, F X → Neutral (x.emb X)
  const : v₀.const = j₀.range
  far₀ : Tendsto (· • v₀.base) (cocompact G) (far G P₀)
  far₁ : Tendsto (· • v₁.base) (cocompact G) (far G P₁)
  first : ∃ ρ : v₀.Hom v₁ (.refl G), Keeps ρ ∧ ∀ {ι : Type} [Finite ι] (X : k.Sub ι), ρ.emb (j₀ X) = j₁ X
  second : ∃ ρ : v₀.Hom v (.refl G), Keeps ρ ∧ ∀ {ι : Type} [Finite ι] (X : k.Sub ι), H.emb (ρ.emb (j₀ X)) = x.emb X
  frames : HasFrames v₀ A j₀ x.emb

theorem Common.exists_function {x : A.Ext C} {v₀ : B₀.Var} {v₁ : B₁.Var} {v : B.Var} {H : General v L} {j₀ j₁} (h : Common x v₀ v₁ H j₀ j₁) {q : Quad G} {T₀ c l}
    {σ : G → ℝ} {ε s δ : ℝ} (t₀ : Whole A q.width T₀) (lang : ∀ b, Lang v₁ (T₀.map j₁) c (q.shear b) l (σ <| · * b) ε) (ε₀ : 0 < ε) {T}
    (model : IsModel C (x.pt 1) T q.ψ s) (w : T.width = q.width) {K R} (cK : IsCompact K) (cR : Set.Countable R) (δ₀ : 0 < δ) :
    ∃ Θ : Auto Ω, v.field Θ.1.graph ∧ HasDiv v v.base σ (matrixClass Θ ^ l).graph (4 * ε) (4 * ε) ∧ HasValues H (x.pt 1) T q R (cocompact G ⊔ 𝓟 K) 3000 s δ Θ := by
  obtain ⟨V, hV, closed, sub⟩ := exists_mem_nhds_isClosed_subset (inter_mem A.nhd_mem C.nhd_mem)
  rw [← closed.closure_eq, Set.subset_inter_iff] at sub
  have res {w U} (u : Whole C w U) : Whole (C.restrict x.pt x.injective).full w (U.restrict x.pt x.injective) :=
    ⟨⟨_, ⟨U, u.mem, rfl⟩, .refl _⟩, u.width, by simpa using u.top⟩
  have ker (U : Frame L G Q) (ψ) : (U.restrict x.pt x.injective).K ψ = U.K (ψ.about (x.pt 1)) := by rw [← ψ.push_about _ x.injective, about_one]; rfl
  have ab : LiesOver V A x.emb (C.restrict x.pt x.injective).full := ⟨⟨h.bound.2, sub.2, Curve.isFull_full _⟩, fun u =>
    x.restrict_frame u.mem ▸ res ⟨x.mem u.mem, (x.width_eq u.mem).trans u.width, by simp [x.K_zero u.mem, u.top]⟩⟩
  obtain ⟨W₀⟩ := Theta.nonempty_bridge v₀.rational_base; obtain ⟨W₁⟩ := Theta.nonempty_bridge v₁.rational_base
  obtain ⟨F, rich, ne⟩ := h.neutral; obtain ⟨ρ₁, k₁, e₁⟩ := h.first; obtain ⟨ρ₂, k₂, e₂⟩ := h.second
  have cj {ι : Type} [Finite ι] (X : k.Sub ι) : v₀.const (j₀ X) := h.const ▸ j₀.range_self X
  obtain ⟨j, ej⟩ := W₀.exists_const j₀ cj
  obtain ⟨y, ey⟩ := (W₀.values h.far₀).exists_lift j₀ fun ξ _ _ X => h.const ▸ v₀.const_val (v₀.rational_base.smul ξ) (W₀.field_j X)
  simp only [W₀.values_val] at ey
  obtain ⟨ρ, eρ⟩ : ∃ ρ : SitedFieldEmbedding W₀.L W₁.L, ∀ {ι : Type} [Finite ι] (X : W₀.L.Sub ι), W₁.j (ρ X) = ρ₁.emb (W₀.j X) :=
    W₁.j.exists_lift (ρ₁.emb.after W₀.j fun _ _ => W₀.field_j) fun _ _ X => W₁.j.range_apply.2 (W₁.field_iff.1 (ρ₁.field (W₀.field_j X)))
  obtain ⟨γ, γ₀, γ₁⟩ := exists_pos_mul_lt ε₀ (3 * l)
  obtain ⟨b, Θ, τ, ⟨a, n, div, cn, dn⟩, I, _, θ, Q, n₁, n₂, n₃, n₄, val⟩ := exists_basis (s := s) hV ⟨h.bound.1, sub.1, h.full⟩ ab
    (⟨⟨h.bound.1, sub.1, Curve.isFull_full _⟩, (·.map j₁)⟩ : LiesOver V A j₁ (A.map j₁).full) rich ne y (j := j)
    (fun ξ => ⟨fun X => j₀.eq_iff.1 (by rw [ey, ej, v₀.val_const _ (cj X)]; rfl)⟩) (fun X => W₀.const_j.1 (ej X ▸ cj X)) (W₁.values h.far₁) ρ
    (fun X => by
      obtain ⟨Y, bY, e⟩ := W₀.cost_exists_ht_add_dist_eq X
      simpa [← e, eρ, ρ₁.ht_eq bY.1, ρ₁.emb.dist_eq bY.1 (W₀.field_j X)] using W₁.le_ht_add_dist_for_cost (X := ρ X) ((ρ₁.subbundle_emb_iff bY.1).2 bY))
    (fun X => W₁.const_j.1 (by rw [eρ, ej]; exact ρ₁.const (cj X))) (fun ξ X => by rw [W₁.values_val, eρ, k₁ (W₀.field_j X), ← ey, e₁])
    (fun S δ p => by
      obtain ⟨K, f, like⟩ := h.frames.thick S _ q.width_pos δ p
      choose! Z e using fun χ m => W₀.field_iff.1 (f χ m)
      exact ⟨Z, like.mono fun ξ ⟨U, m, w, t, d⟩ => ⟨U, ⟨m, w, t⟩, fun χ m => by rw [← j₀.dist_eq, ey, e χ m]; exact d χ m⟩⟩)
    (fun S δ p => (h.frames.thin S (δ / 3) (by positivity)).mono fun ε ⟨K, f, like⟩ => by
      choose! Z e using fun χ m => W₀.field_iff.1 (f χ m).1.1
      refine ⟨Z, fun χ m => by grw [W₀.le_ht_add_dist_for_cost (f χ m).1, e χ m, dist_self]; linarith only [(f χ m).2, p], like.mono fun ξ ⟨U, m, w, t, d⟩ => ?_⟩
      have k (χ) (m : χ ∈ S) : dist (U.K (ε • χ.profileAtFrequency ξ)) (y.val ξ (Z χ)) ≤ δ / 3 := by rw [← j₀.dist_eq, ey, e χ m]; exact (d χ m).1
      refine ⟨⟨U, ⟨m, w, t⟩, fun χ m => by linarith only [k χ m, p]⟩, fun χ m => ?_⟩
      grw [cost_complexity_le_add_dist _ (x.emb (U.K (ε • χ.profileAtFrequency ξ))), le_add_of_hasSize_for_cost (d χ m).2, Emb.dist_eq, dist_comm, k χ m]; linarith only)
    (res ⟨model.mem, w, model.whole⟩) (ker .. ▸ model.neutral) model.nonneg
    (fun B r p => (model.eventually_thin h.bound.2 (w ▸ lt_add_of_pos_right _ q.β_pos) B p).mono fun ε k R c l => by
      obtain ⟨U, u, d, k⟩ := k R c l
      exact ⟨_, res u, d, by simpa only [ker, D_restrict _ _ model.mem u.mem (d.mono_left l)] using k⟩)
    (fun b => W₁.crossed h.far₁ (lang b) (t₀.map j₁) (Curve.isFull_full _)) cK cR δ₀ γ₀
  have div₀ : HasDiv v₀ v₀.base (σ <| · * b) (W₀.j (matrixClass Θ ^ l).graph) (4 * ε) (4 * ε) := by
    have d := Grand.dist_relComp (n * a * n⁻¹).1.graph (Auto.hom ρ.toHom Θ).1.graph (n * a⁻¹).1.graph (n * a⁻¹).1.graph
    rw [← Auto.graph_mul, ← Auto.graph_mul, show n * a * n⁻¹ * (n * a⁻¹) = n by group, ← Auto.smul_graph, Auto.graph_hom, dist_self, dist_comm] at d
    have := HasDiv.pow_conj div (W₁.hasDiv_of_sizeBound_le_for_cost ((cost_complexity_le_add_dist _ _).trans (add_le_add cn (d.trans ((add_zero _).trans_le dn))))) (W₁.hasDiv_of_sizeBound_le_for_cost ((cost_sizeBound_graph_inv_le n).trans cn))
    rw [← _root_.map_mul, ← _root_.map_mul, show Auto.hom ρ.toHom Θ * (n * a⁻¹) * a * n⁻¹ = Auto.hom ρ.toHom Θ by group,
      ← InvertibleMatrixClass.emb_matrixClass, ← InvertibleMatrixClass.emb_matrixClass, ← InvertibleMatrixClass.emb_comp, InvertibleMatrixClass.emb_matrixClass, hasDiv_pow_hom, SitedFieldEmbedding.comp_apply, eρ] at this
    exact this.of_hom v₀.rational_base k₁.takes (W₀.field_j _) (by linarith only [γ₁])
  have f₂ {ι : Type} [Finite ι] (X : W₀.L.Sub ι) := ρ₂.field (W₀.field_j X)
  obtain ⟨f, ef⟩ : ∃ f : SitedFieldEmbedding W₀.L Ω, ∀ X : W₀.L.Sub (Unit ⊕ Unit), f X = v.tr b⁻¹ (ρ₂.emb (W₀.j X)) :=
    ⟨(v.tr b⁻¹).after (ρ₂.emb.after W₀.j fun _ _ => W₀.field_j) fun _ _ => f₂, fun _ => rfl⟩
  obtain ⟨u, cu, eu⟩ : ∃ u : Auto Ω, v.const u.1.graph ∧ Auto.map H.emb.toPHom u = τ := by
    have c : v.const (Auto.hom H.incl.toHom τ).1.graph := Auto.graph_hom H.incl.toHom τ ▸ H.const_incl _
    exact ⟨_, c, Units.ext (Lin.Map.graph_injective (by rw [Auto.graph_map _ c, Auto.graph_hom]; exact H.emb_incl _))⟩
  have fΘ : v.field (f Θ.1.graph) := ef _ ▸ v.field_tr _ (f₂ _)
  refine ⟨u * Auto.hom f.toHom Θ * u⁻¹, ?_, ?_, I, inferInstance, θ, Q, n₁, n₂, n₃, n₄, val.mono fun ξ k h₁ h₂ a pr => ?_⟩
  · rw [← Auto.smul_graph, Auto.graph_hom]; exact Auto.smul_mem (v.const_le cu) fΘ
  · have := (div₀.hom_refl k₂.takes (W₀.field_j _)).tr b⁻¹ (f₂ _)
    simp only [← ef, ← hasDiv_pow_hom, Waves.comm b⁻¹, inv_mul_cancel_right] at this
    simpa only [add_zero, mul_zero] using this.pow_conj (.of_const v.rational_base cu) (.of_const v.rational_base (Auto.inv_mem cu))
  refine (k h₁ h₂ a (by simpa only [ker] using pr)).imp fun n d => ⟨hasSize_of_sizeBound_le_for_cost d.1, le_of_eq_of_le (congrArg _ ?_) d.2⟩
  rw [← Auto.smul_graph, Auto.graph_hom, Auto.smul_def, (v.fixes _).map_image (Auto.each_mem cu) fΘ (MulAction.injective u), ← Auto.smul_def, ef,
    v.val_tr _ _ (f₂ _), ← mul_smul, Waves.comm, k₂ (W₀.field_j _), ← ey, ← e₂, ← eu]
  exact Auto.map_smul H.emb.toPHom cu (ρ₂.const (cj _))

end

variable {n : ℕ} [HasField n] [NeZero n]

theorem Quad.Fits.shear {q : Quad (Addr n)} {l σ η} (h : q.Fits l σ η) (b) : (q.shear b).Fits l (σ <| · * b) η := by
  have e (κ : Addr n → ℂ) (ξ) : hat (fun u => κ u * conj (wave b u : ℂ)) ξ = hat κ (ξ * b) :=
    integral_congr_ae (.of_forall fun u => by simp only [mul_character₂, Circle.coe_mul, _root_.map_mul]; ring)
  obtain ⟨φ, k⟩ := h.test; obtain ⟨ψ, ψ', rfl, m⟩ := h.profiles
  refine ⟨⟨Test.modulate (-tw (shift.symm b)) φ, fun u => ?_⟩, ⟨ψ.about b⁻¹, ψ'.about b⁻¹, by ext; simp, by simpa using m⟩, h.pos, h.order, ?_, ?_⟩
  · rw [Test.modulate_apply, k, neg_dotProduct, ← conj_psi, smul_eq_mul, mul_comm]; rfl
  · simpa only [Quad.shear, ContinuousMap.coe_mk, e, integral_mul_right_eq_self fun ξ => ‖hat q.κ ξ‖] using h.integralNormHatLeNoise
  · simp only [Quad.shear, ContinuousMap.coe_mk, e]; exact le_of_eq_of_le (integral_mul_right_eq_self 
      (fun ξ => |l * (hat q.κ ξ * conj (hat q.ν ξ)).re / (2 * q.β.mass) - (⇑ψ - ⇑ψ') ξ|) b) h.mean

variable {P₀ P₁ P Q : Type} [MulAction (Addr n) P₀] [Points (Addr n) P₀] [MulAction (Addr n) P₁] [Points (Addr n) P₁] [MulAction (Addr n) P] [Points (Addr n) P]
  [MulAction (Addr n) Q] [Points (Addr n) Q] {B₀ : Curve Ω₀ (Addr n) P₀} {B₁ : Curve Ω₁ (Addr n) P₁} {B : Curve Ω (Addr n) P} {A : Curve k (Addr n) (Addr n)}
  {C : Curve L (Addr n) Q}

theorem Common.hasCross {x : A.Ext C} {v₀ : B₀.Var} {v₁ : B₁.Var} {v : B.Var} {H : General v L} {j₀ j₁} (h : Common x v₀ v₁ H j₀ j₁) (lang : HasLang v₁ A j₁) :
    HasCross H C (x.pt 1) := ⟨3000, fun ε p => (lang (ε / 4) (by positivity)).imp fun η k => ⟨k.1, fun q l σ fits T s model w K cK R cR δ z => by
  obtain ⟨-, U, m, wU, top, -⟩ := (h.frames.thick ∅ _ q.width_pos 1 one_pos).choose_spec.2.exists
  obtain ⟨c, k⟩ := k.2 U m top
  simpa only [mul_div_cancel₀ ε four_ne_zero] using h.exists_function ⟨m, wU, top⟩ (fun b => k _ l _ wU (fits.shear b)) (by positivity) model w cK cR z⟩⟩

end Grand.Twisted
