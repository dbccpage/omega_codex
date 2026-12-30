import Gln.GaussianModel.FiniteCovers.Algebraicity.SeesawBundles.HorizontalSlices
import Gln.GaussianModel.FiniteCovers.Algebraicity.Sections.StripJets
open scoped FiniteCoverTheory.Flags

set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
noncomputable section
namespace FiniteCoverTheory.DivisibilityMarkings.Av.BestSubbundle
open GaussianFoundations (Lin World Sheaves Places PrimeDivisors)
open GaussianFoundations.Flag (extendedHeight)
open Host FiniteCoverTheory.Flags MeasureTheory Filter Topology NeutralBundleDegrees
open scoped ENNReal

section
variable {L : Type} [CompleteLattice L] [GaussianFoundations.RankLattice L] [CompleteSpace L] {c c' y z : GaussianFoundations.Flag L}

structure Central (c c' y : GaussianFoundations.Flag L) : Prop where
  opposite : (c + c') = 0
  le : 0 ≤ GaussianFoundations.Flag.pair y c + GaussianFoundations.Flag.pair y c'

namespace Central

theorem eq (h : Central c c' y) : GaussianFoundations.Flag.pair y c + GaussianFoundations.Flag.pair y c' = 0 := (pair_opposite_le h.opposite y).antisymm h.le

theorem zero (h : (c + c') = 0) : Central c c' 0 := ⟨h, by simp⟩

theorem shift (h : Central c c' y) (a : ℝ) : Central c c' (GaussianFoundations.Flag.shift y a) := ⟨h.1, by
  have := GaussianFoundations.Flag.mean_add c c'
  rw [h.1, GaussianFoundations.Flag.mean_zero] at this
  rw [GaussianFoundations.Flag.pair_shift_left, GaussianFoundations.Flag.pair_shift_left]
  linear_combination h.le + a * this⟩

theorem anchor (h : (c + c') = 0) (a : ℝ) : Central c c' (GaussianFoundations.Flag.const a) := by rw [FiniteCoverTheory.Flags.const_eq_shift]; exact (zero h).shift a

theorem dil (h : Central c c' y) {a : ℝ} (k : 0 ≤ a) : Central c c' ((a : ℝ) • y) :=
  ⟨h.1, by rw [GaussianFoundations.Flag.pair_smul_left _ _ k, GaussianFoundations.Flag.pair_smul_left _ _ k, ← mul_add, h.eq, mul_zero]⟩

theorem inf_sup (h : Central c c' y) (k : Central c c' z) : Central c c' (y ⊓ z) ∧ Central c c' (y ⊔ z) := by
  have a := pair_supermodular c y z
  have b := pair_supermodular c' y z
  simp only [GaussianFoundations.Flag.pair_comm c, GaussianFoundations.Flag.pair_comm c'] at a b
  constructor <;> exact ⟨h.1, by linarith [h.le, k.le, pair_opposite_le h.1 (y ⊓ z), pair_opposite_le h.1 (y ⊔ z)]⟩

theorem clip (h : Central c c' y) (a b : ℝ) : Central c c' (clip y a b) := ((h.inf_sup (anchor h.1 b)).1.inf_sup (anchor h.1 a)).2

theorem isClosed (h : (c + c') = 0) : IsClosed {y | Central c c' y} := by
  convert isClosed_le continuous_const ((continuous_id.pair (continuous_const (y := c))).add (continuous_id.pair (continuous_const (y := c'))))
  exact ⟨fun k => k.2, fun k => ⟨h, k⟩⟩

theorem step (h : Central c c' y) (t : ℝ) : Central c c' (GaussianFoundations.Flag.ind (y t)) :=
  (isClosed h.1).mem_of_tendsto (tendsto_clip_shift_smul_indicator y t) ((eventually_ge_atTop 0).mono fun _ k => ((h.dil k).shift _).clip _ _)

def lattice (h : (c + c') = 0) : CompleteSublattice L := ofClosed {X | Central c c' (GaussianFoundations.Flag.ind X)} (by simpa using zero h)
  (by simpa using anchor h 1) (fun X Y a b => (congrArg _ (ind_sup X Y)).mpr (inf_sup a b).2)
  (fun X Y a b => (congrArg _ (ind_inf X Y)).mpr (inf_sup a b).1) ((isClosed h).preimage (continuous_ind))

end Central
end

variable {W : Lin} [World W] [Sheaves W] [Places W] {𝒟 : PrimeDivisors W Nat.Primes} {φ : GaussianFoundations.Flag.Map (W.Sub Unit) (W.Sub Unit)} {ψ : GaussianFoundations.Flag.Map (W.Sub Unit) (W.Sub Unit)}

theorem map_map_eq_of_comm_square {L₁ L₂ L₃ L₄ : Type} [CompleteLattice L₁] [GaussianFoundations.RankLattice L₁] [CompleteSpace L₁] [CompleteLattice L₂] [GaussianFoundations.RankLattice L₂] [CompleteSpace L₂] [CompleteLattice L₃] [GaussianFoundations.RankLattice L₃] [CompleteSpace L₃] [CompleteLattice L₄] [GaussianFoundations.RankLattice L₄] [CompleteSpace L₄] {a : GaussianFoundations.Flag.Map L₁ L₂} {b : GaussianFoundations.Flag.Map L₂ L₄}
    {c : GaussianFoundations.Flag.Map L₁ L₃} {d : GaussianFoundations.Flag.Map L₃ L₄} (ha : GaussianFoundations.Flag.Map.IsEmb a) (hb : GaussianFoundations.Flag.Map.IsEmb b) (hc : GaussianFoundations.Flag.Map.IsEmb c) (hd : GaussianFoundations.Flag.Map.IsEmb d) (h : ∀ X, b (a X) = d (c X))
    (y : GaussianFoundations.Flag L₁) : GaussianFoundations.Flag.map (GaussianFoundations.Flag.map y a) b = GaussianFoundations.Flag.map (GaussianFoundations.Flag.map y c) d := by
  exact GaussianFoundations.Flag.ext fun t => h (y t)

theorem right_embed : GaussianFoundations.Flag.Map.IsEmb (right : GaussianFoundations.Flag.Map (W.Sub Unit) _) := Host.isEmb_right.embed

variable {G : Type} {K : Cells 𝒟 G} [inst : Terms W K] [Group G] [Fintype G] {L : ℕ × G → GaussianFoundations.Flag (W.Sub Unit)} {E : ℕ × G → GaussianFoundations.Flag (W.Sub Unit)}
  {c : GaussianFoundations.Flag (W.Sub Unit)} {fixed : Set (GaussianFoundations.Flag (W.Sub Unit))}

theorem _root_.FiniteCoverTheory.DivisibilityMarkings.Av.Gated.neutral_E (h : Gated φ ψ fixed c L E) (v) : Neutral (E v) :=
  let ⟨_, g, e, _⟩ := h.gate v
  e ▸ neutral_map g (neutral_map h.prod.right (h.neutral v))

theorem _root_.FiniteCoverTheory.DivisibilityMarkings.Av.Gated.exists_graded (h : Gated φ ψ fixed c L E) (mL : IsMarking K.Split L) (mE : IsMarking K.Split E) :
    ∃ Φ : GaussianFoundations.Flag.Map (W.Sub Unit) (W.Sub Unit), Graded Φ (right.comp ψ) (GaussianFoundations.Flag.map c right) L (fun v => GaussianFoundations.Flag.map (E v) right) ∧
      (∀ Y, Φ (left Y) = left Y) ∧ ∀ Z, Φ (right Z) = right (φ Z) := by
  obtain ⟨Φ, p, a, b⟩ := exists_prod h.prod
  refine ⟨Φ, ⟨p, mL, mE.push Host.isEmb_right, fun v => neutral_map Host.isEmb_right (h.neutral_E v),
    neutral_map Host.isEmb_right h.neutral_c, h.len_eq, fun v => ?_⟩, a, b⟩
  rw [map_map_eq_of_comm_square right_embed p.left.embed h.prod.left.embed right_embed b, ← right_embed.map_add, h.graded,
    right_embed.map_add]; rfl

variable (K) in
structure Lift extends Gates K where
  φ : GaussianFoundations.Flag.Map (W.Sub Unit) (W.Sub Unit)
  ψ : GaussianFoundations.Flag.Map (W.Sub Unit) (W.Sub Unit)
  prod₀ : IsProd φ ψ
  E₀ : ℕ × G → GaussianFoundations.Flag (W.Sub Unit)
  c₀ : GaussianFoundations.Flag (W.Sub Unit)
  marking₀ : IsMarking K.Split E₀
  Φ_left (Y) : Φ (left Y) = left Y
  Φ_right (Z) : Φ (right Z) = right (φ Z)
  Ψ_eq : Ψ = right.comp ψ
  E_eq : E = fun v => GaussianFoundations.Flag.map (E₀ v) right
  c_eq : c = GaussianFoundations.Flag.map c₀ right
  left_mem (Y) : left Y ∈ toGates.fixed

theorem _root_.FiniteCoverTheory.DivisibilityMarkings.Av.Gated.exists_lift (h : Gated φ ψ fixed c L E) (mL : IsMarking K.Split L) (mE : IsMarking K.Split E)
    {z : GaussianFoundations.Flag (W.Sub Unit)} (simple : GaussianFoundations.Flag.IsFinite z) (fin : ∀ x, extendedHeight (z x) ≠ ∞) (len_z : GaussianFoundations.Flag.mean z = 0) {s : ℝ} (s0 : 0 ≤ s) :
    ∃ g : Lift K, g.φ = φ ∧ g.ψ = ψ ∧ g.L = L ∧ g.E₀ = E ∧ g.c₀ = c ∧ g.z = z ∧ g.s = s ∧
      ∀ y ∈ fixed, ∀ t, right (DFunLike.coe (F := GaussianFoundations.Flag _) y t) ∈ g.fixed := by
  obtain ⟨Φ, is, a, b⟩ := h.exists_graded mL mE
  choose _g g gL gc using h.gate
  choose γ e l r using fun v => (g v).exists_tensor
  have sq (v) := map_map_eq_of_comm_square right_embed (e v).embed (g v).embed right_embed (r v)
  refine ⟨⟨⟨⟨Φ, _, is.isProd, z, simple, fin, len_z, s, s0⟩, _, L, _, is, γ, e, fun v => ?_, fun v => ?_⟩, φ, ψ, h.prod, E, c, mE, a, b,
    rfl, rfl, rfl, fun Y v => ?_⟩, rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun y m t v => ?_⟩ <;> dsimp only
  · exact (sq v ((L v).map ψ)).trans (by rw [gL])
  · rw [map_map_eq_of_comm_square right_embed is.isProd.left.embed h.prod.left.embed right_embed b, sq, gc v c (.inl rfl)]
  · rw [a, l]
  · rw [b, r]; exact congrArg (fun x : GaussianFoundations.Flag (W.Sub Unit) => right (x t)) (gc v y (.inr m))

namespace Lift
variable (g : Lift K)

def loss : ℝ := GaussianFoundations.Flag.pair g.z (av g.L) - deg g.E₀ (GaussianFoundations.Flag.map g.z g.ψ)

theorem len_E₀ (v) : GaussianFoundations.Flag.mean (g.E₀ v) = 0 := by
  simpa [g.E_eq, right_embed.mean, g.prod.right.embed.mean, g.is.len_L] using congrArg GaussianFoundations.Flag.mean (g.is.graded v)

theorem neutral_E₀ (v) : Neutral (g.E₀ v) := by simpa [g.E_eq, neutral_map_iff Host.isEmb_right] using g.is.neutral v

theorem map_left_map_Phi (y : GaussianFoundations.Flag (W.Sub Unit)) : GaussianFoundations.Flag.map (GaussianFoundations.Flag.map y left) g.Φ = GaussianFoundations.Flag.map y left := by
  exact GaussianFoundations.Flag.ext fun t => g.Φ_left (y t)

theorem map_right_map_Phi (y : GaussianFoundations.Flag (W.Sub Unit)) : GaussianFoundations.Flag.map (GaussianFoundations.Flag.map y right) g.Φ = GaussianFoundations.Flag.map (GaussianFoundations.Flag.map y g.φ) right :=
  map_map_eq_of_comm_square right_embed g.emb g.prod₀.left.embed right_embed g.Φ_right y

theorem map_Psi_eq_map_map_right (y : GaussianFoundations.Flag (W.Sub Unit)) : GaussianFoundations.Flag.map y g.Ψ = GaussianFoundations.Flag.map (GaussianFoundations.Flag.map y g.ψ) right := by
  rw [g.Ψ_eq]; rfl

theorem deg_eq : Integrable (fun x => dg g.E₀ (g.ψ (g.z x))) ∧ deg g.E₀ (GaussianFoundations.Flag.map g.z g.ψ) = ∫ x, dg g.E₀ (g.ψ (g.z x)) := by
  have e := GaussianFoundations.Flag.map_apply g.z g.ψ
  have : Stair (⇑(GaussianFoundations.Flag.map g.z g.ψ)) := (stair g.simple).map g.ψ.monotone
  simpa only [e] using deg_eq_integral g.marking₀ g.len_E₀ this.finite fun x => by rw [e, ht_emb g.prod₀.right]; exact g.fin x

theorem cylinder_left_top (Y Z) : g.subquotientTensor (left Y) ⊤ Z = left Y ⊔ left ⊤ ⊓ right (g.ψ Z) := by
  rw [g.cylinder_top, g.Φ_left, g.Ψ_eq, GaussianFoundations.Flag.Map.top, top_inf_eq, GaussianFoundations.Flag.Map.comp_apply]

theorem price_defect_left_top_eq {Y : W.Sub Unit} (h : extendedHeight Y = 0) : g.price (left Y) ⊤ = (1 - GaussianFoundations.rk Y) * g.loss := by
  have (x : ℝ) : dg g.E (g.subquotientTensor (left Y) ⊤ (g.z x)) = (1 - GaussianFoundations.rk Y) * dg g.E₀ (g.ψ (g.z x)) := by
    simpa [g.cylinder_left_top, g.E_eq, GaussianFoundations.Flag.map_zero _, degree_top_eq_mass_mean, g.len_E₀, dg_eq_loc_sub_eht fun _ => 0, h] using
      degree_cylinder_eq Host.isProd .zero g.marking₀ (le_top (a := Y)) (ht_ne_of_zero h) (by simp) ((ht_emb g.prod₀.right _).trans_ne (g.fin x))
  simp only [Gates.price, this, integral_const_mul, ← g.deg_eq.2, loss, len_top, total_eq, Host.left_embed.rk_eq, mul_sub]

end Lift
end FiniteCoverTheory.DivisibilityMarkings.Av.BestSubbundle
