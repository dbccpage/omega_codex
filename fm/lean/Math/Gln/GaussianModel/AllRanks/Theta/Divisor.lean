import Gln.GaussianModel.AllRanks.Theta.TwistedHeights
import Gln.GaussianModel.AllRanks.Heights.Discrepancy
import Gln.GaussianModel.MaassForms.Curve.Slopes
namespace Grand
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Filter Topology Theta
variable {Ω Ω' : Lin} [Tensor Ω] [Complete Ω] [Tensor Ω'] [Complete Ω'] {G G' : HaarGroup} {P P' : Type} [MulAction G P] [Points G P]
  [MulAction G' P'] [Points G' P'] {C : Curve Ω G P} {C' : Curve Ω' G' P'} (v : C.Var) (x₀ : P) {x₁ : P'} {ι κ μ : Type} [Finite ι] [Finite κ] [Finite μ]

noncomputable def Theta.marking (ψ ψ' : Profile G) : Marking Ω G P (ι ⊕ κ) :=
  Slopes.twist (Sum.elim (fun _ => ψ'.about x₀) fun _ => ψ.about x₀)

noncomputable def divHt (ψ ψ' : Profile G) (B : Ω.Sub (ι ⊕ κ)) : ℝ := v.htm (marking x₀ ψ ψ') B - ψ.mass * rk B

def HasDiv (σ : G → ℝ) (R : Ω.Sub (ι ⊕ κ)) (s δ : ℝ) : Prop :=
  v.Rational x₀ ∧ ∃ ψ ψ' : Profile G, ⇑ψ - ⇑ψ' = σ ∧ ψ.mass = ψ'.mass ∧ ∃ B, v.Subbundle₃ B ∧ divHt v x₀ ψ ψ' B ≤ s ∧ dist B R ≤ δ

def HasDivisor {I : Type*} (σ : G → ℝ) (l : Filter I) (F : I → Auto Ω) : Prop :=
  ∀ ε > 0, ∀ᶠ i in l, v.field (F i).1.graph ∧ HasDiv v x₀ σ (F i).1.graph ε ε

variable {v x₀} {ψ ψ' φ φ' : Profile G} {σ σ' : G → ℝ} {R R' B : Ω.Sub (ι ⊕ κ)} {T : Frame Ω G P} {s t δ ε : ℝ}

namespace Theta

omit [Complete Ω] [Finite ι] [Finite κ] in
theorem div_elim (r₀ : v.Rational x₀) (i : ι ⊕ κ) : v.Div (Sum.elim (fun _ => ψ'.about x₀) (fun _ => ψ.about x₀) i) := by
  cases i <;> exact r₀.div _

theorem isMarking (r₀ : v.Rational x₀) : v.IsMarking (marking x₀ ψ ψ' : Marking Ω G P (ι ⊕ κ)) := Slopes.marking_twist (div_elim r₀)

theorem marks_marking : T.marks (marking x₀ ψ ψ') = ((T.K (ψ'.about x₀)).pow ι).prod ((T.K (ψ.about x₀)).pow κ) := by
  ext; simp [marking, Slopes.mem_twist]

theorem rk_marking (r₀ : v.Rational x₀) (m : T ∈ v.frames) (d : v.dom T R) :
    rk (v.Γ T R ⊓ ((T.K (ψ'.about x₀)).pow ι).prod ((T.K (ψ.about x₀)).pow κ)) = T.unit * v.h0m (marking x₀ ψ ψ') R T.width := by
  rw [← marks_marking]; exact Slopes.rk_twist (div_elim r₀) m d

end Theta

theorem le_rk_of_divHt (r₀ : v.Rational x₀) (m : T ∈ v.frames) (b : v.Subbundle₃ B) (o : On T.sitesᶜ B) : T.unit * ((T.width - ψ.mass) * rk B - divHt v x₀ ψ ψ' B) ≤
    rk (v.Γ T B ⊓ ((T.K (ψ'.about x₀)).pow ι).prod ((T.K (ψ.about x₀)).pow κ)) := by
  rw [rk_marking r₀ m ⟨b.1, o⟩, divHt]
  exact mul_le_mul_of_nonneg_left (by linarith [v.mul_rk_sub_h0m_le_markedHeight (isMarking (ψ := ψ) (ψ' := ψ') r₀) b T.width]) T.unit_pos.le

theorem hasDiv_of_h0m {w : ℝ} (r₀ : v.Rational x₀) (e : ψ.mass = ψ'.mass) (r : v.field R) (l : ψ.mass < w)
    (h : (w - ψ.mass) * rk R - s ≤ v.h0m (marking x₀ ψ ψ') R w) : HasDiv v x₀ (⇑ψ - ⇑ψ') R s (s / (w - ψ.mass)) := by
  have k := isMarking (ψ := ψ) (ψ' := ψ') (ι := ι) (κ := κ) r₀
  have b := v.bdl_stepm_of_field k r w
  have le := v.stepm_le k r w
  rw [← v.h0m_stepm_of_le k r le_rfl, v.h0m_stepm_of_ge k r le_rfl] at h
  refine ⟨r₀, ψ, ψ', rfl, e, _, b, by rw [divHt]; nlinarith [rk_mono le], ?_⟩
  obtain ⟨T, m, t, d, -⟩ := Slopes.exists_dom b b ψ.mass
  have z := le_rk_of_divHt (ψ := ψ) (ψ' := ψ') r₀ m b d.2 |>.trans (rk_mono inf_le_right)
  rw [T.K_eq_bot.2 (by simp [t, e]), T.K_eq_bot.2 (by simp [t])] at z
  simp only [t, sub_self, zero_mul, rk_prod, rk_pow, rk_bot, mul_zero, add_zero, divHt] at z
  rw [dist_of_le le, le_div_iff₀ (sub_pos.2 l)]
  linarith [nonpos_of_mul_nonpos_right z T.unit_pos]

theorem hasDiv_of_sections (r₀ : v.Rational x₀) (e : ψ.mass = ψ'.mass) (m : T ∈ v.frames) (r : v.dom T R) (l : ψ.mass < T.width)
    (h : T.unit * ((T.width - ψ.mass) * rk R - s) ≤ rk (v.Γ T R ⊓ ((T.K (ψ'.about x₀)).pow ι).prod ((T.K (ψ.about x₀)).pow κ))) :
    HasDiv v x₀ (⇑ψ - ⇑ψ') R s (s / (T.width - ψ.mass)) :=
  hasDiv_of_h0m r₀ e r.1 l (le_of_mul_le_mul_left (h.trans_eq (rk_marking r₀ m r)) T.unit_pos)

variable [IsRich Ω] [IsRich Ω']

section
variable {v' : C'.Var} {l : G.Level G'} {ρ : v.Hom v' l}

structure _root_.Maass.Curve.Var.Hom.Takes (ρ : v.Hom v' l) (x₀ : P) (x₁ : P') : Prop where
  rational : v'.Rational x₁
  val_eq (A : Ω.Sub Unit) : v.field A → v'.val x₁ (ρ.emb A) = ρ.emb (v.val x₀ A)

theorem _root_.Maass.Curve.Var.Hom.Takes.maps (h : ρ.Takes x₀ x₁) {T' : Frame Ω' G' P'} (m : T ∈ v.frames) (m' : T' ∈ v'.frames)
    (k : l.Maps (ρ.emb ·) T v.pt T' v'.pt) : l.Maps (ρ.emb ·) T x₀ T' x₁ :=
  ⟨k.width, fun ψ => by rw [← v.val_K _ m, ← h.val_eq _ (v.field_K m ψ), k.K, v'.val_K _ m']⟩

theorem divHt_hom (r₀ : v.Rational x₀) (h : ρ.Takes x₀ x₁) (b : v.Subbundle₃ B) : divHt v' x₁ (l.profile ψ) (l.profile ψ') (ρ.emb B) = l.scale * divHt v x₀ ψ ψ' B := by
  suffices v'.htm (marking x₁ (l.profile ψ) (l.profile ψ')) (ρ.emb B) = l.scale * v.htm (marking x₀ ψ ψ') B by
    rw [divHt, divHt, this, ρ.emb.rk_eq b.1, l.mass_profile]; ring
  refine tendsto_nhds_unique_of_frequently_eq ((v'.tendsto_markedHeight (isMarking h.rational) ((ρ.subbundle_emb_iff b.1).2 b)).comp (tendsto_id.const_mul_atTop l.scale_pos))
    ((v.tendsto_markedHeight (isMarking r₀) b).const_mul _) (frequently_atTop.2 fun w => ?_)
  obtain ⟨T, m, T', m', le, k, o, o'⟩ := ρ.exists_frame B (max w 1)
  have c (φ : Profile G) : v.field (T.K (φ.about x₀)) := v.const_le (r₀ T m φ)
  have g : v.field (v.Γ T B) := v.const_le (v.const_Γ T B)
  have p : v.field (((T.K (ψ'.about x₀)).pow ι).prod ((T.K (ψ.about x₀)).pow κ)) := by in_class
  have e := rk_marking (ψ := ψ) (ψ' := ψ') r₀ m ⟨b.1, o⟩
  rw [← ρ.emb.rk_eq (v.field.inf g p), ρ.emb.map_inf g p, ρ.emb.map_prod (by in_class) (by in_class), ρ.emb.map_pow (c _), ρ.emb.map_pow (c _),
    (h.maps m m' k).K, (h.maps m m' k).K, ← ρ.Γ_eq m m' k ⟨b.1, o⟩ o', rk_marking h.rational m' ⟨ρ.field b.1, ρ.emb.toPPoint.on b.1 o'⟩,
    k.unit (v.field_K m) (by linarith [le_max_right w 1]), k.width, mul_assoc] at e
  refine ⟨T.width, le_of_max_le_left le, ?_⟩
  simp only [Function.comp_apply, id, mul_left_cancel₀ T'.unit_pos.ne' e, ρ.emb.rk_eq b.1]; ring

end

namespace Theta

structure Bridge (v : C.Var) (x₀ : P) where
  rational : v.Rational x₀
  L : Lin
  [world : World L]
  j : SitedFieldEmbedding L Ω
  div : Profile G →+ L.Div
  div_nonneg (ψ : Profile G) : 0 ≤ div ψ
  div_inf {ψ ψ' : Profile G} : Disjoint (ψ.about x₀) (ψ'.about x₀) → div ψ ⊓ div ψ' = 0
  divisorDegree_div (ψ : Profile G) : ddeg (div ψ) = ψ.mass
  field_iff {ι : Type} [Finite ι] {X : Ω.Sub ι} : v.field X ↔ ∃ Y, j Y = X
  bdl_iff {ι : Type} [Finite ι] {X : L.Sub ι} : v.Subbundle₃ (j X) ↔ Bdl X
  ht_eq {ι : Type} [Finite ι] (X : L.Sub ι) : v.ht (j X) = ht X
  divHt_eq {ι κ : Type} [Finite ι] [Finite κ] {ψ ψ' : Profile G} {X : L.Sub (ι ⊕ κ)} : ψ.mass = ψ'.mass → Bdl X →
    divHt v x₀ ψ ψ' (j X) = twistHt (div ψ - div ψ') X

attribute [instance] Bridge.world

theorem nonempty_bridge (r₀ : v.Rational x₀) : Nonempty (Bridge v x₀) := by
  obtain ⟨L, _, _, Q, _, _, ⟨S⟩⟩ := v.exists_small
  obtain ⟨x, r, rfl⟩ : ∃ x, S.var.Rational x ∧ S.ext.pt x = x₀ := S.rational.subset r₀
  let ρ : S.var.Hom v (.refl G) := ⟨S.ext.emb.toPartialFieldEmb _, fun c => by rw [S.const_eq] at c; exact c, fun w =>
    let ⟨T, m, w, o⟩ := S.var.wide w
    ⟨T, ⟨m, o⟩, S.ext.frame T, S.frames_eq ▸ ⟨T, ⟨m, o⟩, rfl⟩, w, S.pt_eq ▸ S.ext.maps m _⟩⟩
  have h : ρ.Takes x (S.ext.pt x) := ⟨r₀, fun A _ => S.val_eq _ A⟩
  have d (ψ : Profile G) := (S.world.divisorDegree_div (r.div ψ)).trans (ψ.mass_about _)
  refine ⟨r₀, L, S.ext.emb, ⟨⟨fun ψ => S.world.div (ψ.about x), by simp⟩, by simp [Divisor.about_add]⟩, fun _ => S.world.div_nonneg _,
    fun {ψ ψ'} j => ?_, d, by simp [← S.range_eq], S.bdl_iff, S.ht_eq, fun {ι κ _ _ ψ ψ' X} e b => ?_⟩
  · have : Disjoint (ψ.about x) (ψ'.about x) := Divisor.disjoint_def.2 fun y => by
      simpa only [← Divisor.push_about _ S.ext.injective, Divisor.push_apply] using Divisor.disjoint_def.1 j (S.ext.pt y)
    exact (S.world.div_inf ..).symm.trans (by rw [this.eq_bot]; exact map_zero _)
  · have b' := S.world.bdl_iff.1 b
    have h₁ := divHt_hom (ψ := ψ) (ψ' := ψ') r h b'
    have h₂ := S.world.deg_eq (div_elim (ψ := ψ) (ψ' := ψ') r) b'
    have h₃ := deg_elim (-S.world.div (ψ'.about x)) (-S.world.div (ψ.about x)) X
    simp only [HaarGroup.Level.profile_refl, HaarGroup.Level.scale_refl, one_mul] at h₁
    rw [neg_sub_neg, map_neg, d, ← e] at h₃
    have h₄ : -S.var.htm (marking x ψ ψ') X = _ := h₂.symm.trans (.trans (by congr 1; ext1 (i | i) <;> rfl) h₃)
    exact h₁.trans (by rw [divHt]; dsimp; linarith)

end Theta
end Grand
