import Gln.GaussianModel.AllRanks.Units.Reduction

namespace Maass.Curve.Var
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Filter Topology Roch
open Grand.Reduce hiding pack
variable {Ω : Lin} [Tensor Ω] [Complete Ω] [IsRich Ω] {G : HaarGroup} {P : Type} [MulAction G P] [Points G P] {ι : Type} [Finite ι]
  {C : Curve Ω G P} (v : C.Var) {T U : Frame Ω G P} {E : Divisor G P} {A : Ω.Sub ι} {S : Set Site}

theorem down_reduce_le (c : Cancel S ⊥ (T.K 0)) (m : T ∈ v.frames) (u : U ∈ v.frames) (width : U.width = T.width) (K : ∀ E, U.K E = c.down (T.K E))
    (new : Disjoint c.new T.sites) (w : E.mass ≤ T.width) (a : v.dom T A) (o : On (S ∪ c.new ∪ U.sites)ᶜ A) : c.down (v.reduce T E A) ≤ v.reduce U E A := by
  have w' := w.trans width.ge
  obtain z | pos := le_or_gt T.width 0
  · simp [eq_bot_of_nonpos (v.reduce_le m w a) z]
  have dom {A : Ω.Sub ι} (a : v.dom T A) (o : On (S ∪ c.new ∪ U.sites)ᶜ A) : v.dom U A := ⟨a.1, by sites⟩
  wlog g : Generated v A generalizing A
  · obtain ⟨B, b, t, s⟩ := v.exists_seq_generated m w a o
    exact le_of_tendsto_of_tendsto' ((c.continuous_down.tendsto _).comp s)
      (tendsto_of_dist_le t _ fun k => v.dist_reduce_le u w' (dom (b k).1 (b k).2.1) (dom a o)) fun k => this (b k).1 (b k).2.1 (b k).2.2
  obtain ⟨W, h⟩ := g.exists_bridge pos
  obtain ⟨R, cR, oA, oψ⟩ := Site.exists_large ((eventually_on A).and (eventually_on c.ψ.graph))
  wlog l : S ⊆ R ∪ T.sites generalizing S
  · exact this (S := S ∩ (R ∪ T.sites)) { c with
      disjoint := c.disjoint.mono_left Set.inter_subset_left, on_bot := Class.bot _, on_top := On.inter c.on_top (On.inr (T.on_K 0))
      on_ψ := On.mono (On.inter c.on_ψ oψ) (by grind) } K new (fun a o => ⟨a.1, by sites⟩) (by dsimp only; sites) oψ Set.inter_subset_right
  obtain ⟨T', m', e, d⟩ := v.exists_frame W ((cR.union T.countable).union (c.countable.union U.countable))
  obtain ⟨β, β', b⟩ := h T' m' e.ge (by sites) (by sites) v.base E
  replace b := b E le_rfl w
  generalize β.about v.base = B, β'.about v.base = B' at b
  have b' : Bridge v U T' E B B' A := ⟨m', by sites, width ▸ pos, width ▸ b.mass, width ▸ b.mass', b.free, b.off, b.full⟩
  refine excess_eq_zero₂.1 ((exc_nonneg ..).antisymm' (le_of_forall_pos_le_add fun η p => ?_))
  have n := c.pos; have n' := T'.unit_pos
  obtain ⟨α, x, y, e, q⟩ := ((v.small_dist_carry m w a b (η / 2 * T'.unit * (rk (T.K 0) - rk (⊥ : Ω.Sub Unit))) (by positivity)).and
    ((v.small_dist_carry u w' (dom a o) b' (η / 2 * T'.unit) (by positivity)).and (b.thin_mass.and thin_mass_pos))).exists
  have oT (E) : On c.newᶜ (T.K E) := On.compl (T.on_K E) new
  have oT' (E) : On (S ∪ c.new)ᶜ (T'.K E) := by sites [T'.on_K E]
  have oT'' (E) : On c.newᶜ (T'.K E) := by sites [T'.on_K E]
  have oΓ : On (S ∪ c.new)ᶜ (v.Γ T' A) := by sites [v.on_Γ T' o]
  have oΓ' : On c.newᶜ (v.Γ T' A) := by sites
  have inf {κ : Type} [Finite κ] (X Y : Ω.Sub κ) := c.down_inf (X := X) (by simp) Y
  have pow (Q : Ω.Sub Unit) : c.down (Q.pow ι) = (c.down Q).pow ι := by ext; simpa [c.mem_down] using forall_comm
  have D : c.down (T'.D T α) ≤ T'.D U α := (T'.le_D U).2 fun X Y h => (c.down_mono (T'.D_le_box T h)).trans <| by
    rw [Frame.box, c.down_sup (by in_class) (by in_class) (by simp), inf, inf, c.down_off (oT' _), c.down_off (oT' _), ← K, ← K, Frame.box]
  have le : c.down (carry T T' B B' α (v.Γ T' A ⊔ (T'.K E).pow ι)) ≤ carry U T' B B' α (v.Γ T' A ⊔ (T'.K E).pow ι) := by
    rw [carry, inf, c.down_sup (by in_class) (by sites [T'.on_D T α]) (inf_le_right.trans (pow_mono (T.K_le _))), inf, c.down_off (Y := _ ⊓ _) (by in_class),
      pow, pow, pow, inf, c.down_off (oT' _), ← K, ← K, carry]
    gcongr
  have oS := v.on_reduce m w a o
  have t := (c.excess_down_le (X := v.reduce T E A ⊓ (T'.K (B' + cut B α)).pow ι) (Y := carry T T' B B' α (v.Γ T' A ⊔ (T'.K E).pow ι))
    (Class.inf _ (by sites) (by in_class)) (by have : On c.newᶜ (T'.D T α) := (by sites [T'.on_D T α]); unfold carry; in_class)).trans
    (div_le_of_le_mul₀ n.le (c := η / 2 * T'.unit * α.mass) (by positivity) ((excess_le_dist₂ ..).trans (by rw [dist_comm]; linarith)))
  have t := (excess_triangle₄ ..).trans (add_le_add ((excess_mono₃ le_rfl le).trans t) ((excess_le_dist₂ ..).trans y))
  rw [inf, c.down_off (Class.pow _ (oT' _)), excess_inf_pow₃ (indep_K (by sites [c.on_down (v.on_reduce m w a oA)]) _)
    (indep_K (by sites [v.on_reduce u w' (dom a o) oA]) _), rk_K_cut e] at t
  exact le_of_mul_le_mul_right (by linarith) (mul_pos n' q)

end Maass.Curve.Var
