import Gln.GaussianModel.FormsAsCovers.Boundary.GenericSheaves.Cuts.Defs

noncomputable section

namespace FormsAsCovers.Boundary.Long

open CategoryTheory RamanujanBound RamanujanBound.Axes Grand.GradedComplexes FormsAsCovers.Tests FormsAsCovers.Tests.Mods Boundary.Flat Filter

structure Model (P : Type) (r n₀ : ℕ) where
  (G B S : Type)
  [group : AddCommGroup G]
  [dec : DecidableEq G]
  [ring : Ring B]
  [set : SetLike S B]
  [sub : AddSubgroupClass S B]
  𝒜 : G → S
  [graded : GradedRing 𝒜]
  𝔸 : Axes 𝒜 r
  [module : Module ℝ G]
  K : Cox 𝔸 P
  reg : RegularFrom 𝔸 n₀

attribute [instance] Model.group Model.dec Model.ring Model.set Model.sub Model.graded Model.module

instance : Nonempty Vals := have ⟨R, _, _, ⟨_⟩⟩ := exists_values; ⟨⟨R⟩⟩

variable {P : Type} {r n₀ : ℕ} [NeZero r] {Y : Space P} {u : P → ℝ}

abbrev Model.T (M : Model P r n₀) (v : Vals) : Sheaves P := M.K.sheaves M.reg v.R

def Model.test (M : Model P r n₀) (test : ∀ T : Sheaves P, (T.Ob → ℝ) → T.Ob → ℝ) (v : Vals) : (M.T v).Ob → ℝ := test _ fun X => (Cox.IsomorphismClass.out X).obj.chi 0

variable (Y r n₀) in
def models : Filter (Model P r n₀) where
  sets := {U | ∃ s ∈ Y.rich, ∀ M : Model P r n₀, (∀ v, M.T v ∈ s) → M ∈ U}
  univ_sets := ⟨_, univ_mem, by simp⟩
  sets_of_superset := fun ⟨s, m, h⟩ l => ⟨s, m, fun M k => l (h M k)⟩
  inter_sets := fun ⟨_, m, h⟩ ⟨_, m', h'⟩ => ⟨_, inter_mem m m', fun M k => ⟨h M (k · |>.1), h' M (k · |>.2)⟩⟩

instance : CountableInterFilter (models r n₀ Y) := ⟨fun S c h => by
  choose s m k using h
  exact ⟨_, (countable_bInter_mem c).2 m, fun M all U e => k U e M fun v => Set.mem_iInter₂.1 (all v) U e⟩⟩

theorem all_values {Q : Sheaves P → Prop} (h : ∀ᶠ T in Y.rich, Q T) : ∀ᶠ M in models r n₀ Y, ∀ v, Q (M.T v) := ⟨_, h, fun _ => id⟩

theorem eventually_converges {β test} : IsSteady Y β test → ∀ᶠ M in models r n₀ Y, ∀ g, M.K.ord g = β → Converges (M.K.toTest M.reg β test).t (M.K.form g)
  | ⟨s, m, h⟩ => ⟨s, m, fun M k => h M.K M.reg fun R _ _ _ => k ⟨R⟩⟩

namespace Model

variable (M : Model P r n₀) {v : Vals} {X : M.𝔸.Mod v.R}

theorem norm_res {x} (d : (M.T v).Dom x u) (one : 1 ≤ x) : ‖res (eqn M.K u) X‖ ≤ (2 * x) ^ Cox.const r n₀ * (M.T v).mass ((M.T v).cone u (Cox.ob X)) := by
  refine le_of_eq_of_le ((Cox.mass_isoClass ..).symm.trans (congrArg Cox.IsomorphismClass.mass ?_)) (d.mass_le one _)
  change _ = Cox.IsomorphismClass.twist (M.K.deg u) (Cox.IsomorphismClass.cone (eqn M.K u) _)
  rw [Cox.cone_isoClass, Cox.IsomorphismClass.twist_twist, Cox.twist_isoClass]
  exact Cox.ob_eq_ob_iff_nonempty_iso.2 ⟨(twZero _ (by simp [eqn])).symm⟩

theorem avoids (d : u ∈ (M.T v).Div) (z : (M.T v).mass ((M.T v).cone u (Cox.ob X)) = 0) : Avoids (eqn M.K u) X.obj :=
  have ⟨_, one, d⟩ := (M.T v).exists_dom d
  avoids_iff.2 <| (FinPart.isZero_iff (A := res _ X)).1 <| FinPart.isNorm.eq_zero.1 <| ((M.norm_res d one).trans_eq (by rw [z, mul_zero])).antisymm (FinPart.norm_nonneg _)

omit [NeZero r] in
theorem cancel {y z} (a : Avoids z X.obj) (k : Kills (y * z) (𝟙 X.obj)) : Kills y (𝟙 X.obj) := a.eq_zero (kills_mul.1 k)

theorem mass_le {X : (M.T v).Ob} (e : (M.T v).Eff u) (k : (M.T v).Kills u X) : (M.T v).mass X ≤ (M.T v).mass ((M.T v).cone u X) := by
  obtain ⟨g, p, rfl⟩ := M.K.of_eff e
  induction X using Cox.IsomorphismClass.ind with | _ X =>
  change (Cox.ob X).mass ≤ ((Cox.ob X).cone (eqn M.K _)).mass
  simp only [eqn_ord, Cox.twist_isoClass, Cox.cone_isoClass, Cox.mass_isoClass]
  exact ENNReal.toReal_mono (ne_of_lt (ObjectProperty.FullSubcategory.property (P := isFin _) _)) (Big.esize_le ((M.K.killed_ord p).1 k))

end Model

@[simps] def Ground.plus (W : Ground P) (u : P → ℝ) : Ground P := ⟨W.τ, fun m => W.z m + 2 ^ m • u⁺, W.band_nonneg,
  fun m => add_nonneg (W.nonneg m) (nsmul_nonneg (posPart_nonneg _) _), fun m => by grw [add_add_add_comm, W.grows, pow_succ, mul_two, add_smul]⟩

end FormsAsCovers.Boundary.Long
