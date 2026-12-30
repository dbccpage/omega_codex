import Gln.GaussianModel.FormsAsCovers.MainTheorem.Diagonal.ShtukaModels.ChartMaps
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Diagonal.RelativeFreeModule.Denominators
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Model.Free.SectionTerms
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Model.DirectImage

noncomputable section

namespace FormsAsCovers.Summit.Model.Hom

open GaussianFoundations GaussianFoundations.Laurent QuaternionForms Grand Grand.Variety Grand.Limit Set Filter Topology Diagonal Diagonal.Seeds
open Submodule (span)

variable {P P' : Type} [Divisors P] [Divisors P'] {d d' : ℕ} {X : Model P d} {X' : Model P' d'} {π : (P → ℝ) → P' → ℝ} (f : X.Hom X' π) {ε : ℝ} {D R : P → ℝ}

theorem mk₂_mem {Q} (q : X.Near D Q) {z : ℕ × ℕ → X.F} (h : ∀ᶠ i in iteratedPairUltrafilter, ∃ γ : 𝔖, z i ∈ span X.kᵐᵒᵖ ((γ • ·) '' X.tailChartSectionSet Q i)) :
    mk₂ (f.change.hom <| z ·) ∈ X'.self.secs (π D) := by
  have this : ∀ᶠ n in late, UltraPower.mk late (fun k => f.change.hom (z (n, k))) ∈ (X'.self.variety n).𝒜 fun G => Q n (G.comp (f.exp n)) :=
    (eventually_pair_iff_eventually_eventually.1 h).mono fun n h => (X'.self.variety n).mk_mem fun U u => by
      have := (X'.self.variety n).eventually_span u
      rw [self_sections] at this
      refine ((((f.maps n).tendsto_image (Q n)).eventually this).and h).mono fun k ⟨h, γ, m⟩ => h γ⁻¹ _ (finite_singleton _) ?_
      refine image_singleton.trans_subset (singleton_subset_iff.2 ?_)
      simpa [image_image] using! map_mem_span ((MulSemiringAction.toRingHom 𝔖 X'.k γ⁻¹).comp f.change.j.toRingHom)
        ((MulSemiringAction.toRingHom 𝔖 X'.F γ⁻¹).comp f.change.hom.toRingHom).toAddMonoidHom (by simp [f.change.const, smul_mul']) m
  exact ⟨fun n => UltraPower.mk late fun k => f.change.hom (z (n, k)), (Tests.Tower.mem_sec (T := X'.self.tower) (f.near_pull q)).2 fun _ _ _ =>
    tendsto_const_nhds.congr' (this.mono fun _ m => (Rk.eq_zero (Tests.Sec.map_le_Γ m _)).symm), rfl⟩

theorem eventually_cleared (c : IsConvex D) (big : X.IsBig R) (z : 0 ≤ R) (p : 0 < ε) :
    ∀ᶠ N in X.systems D, X'.self.IsCleared ε (π R) (π (D + R)) (X'.self.embed '' (f.change.hom '' N)) := by
  obtain ⟨⟨Q, q⟩, T, r⟩ := And.intro (X.exists_near c) (X.exists_near big.1)
  refine (systems_fraction q r big.3 p).mono fun N h => ?_
  obtain ⟨x, h⟩ := skolem.1 (h.mono fun i ⟨σ, m, u, γ, y, n, k⟩ => show ∃ x : (X.F × X.k) × X.F × (X.F → X.F), letI σ := x.1.1 + emb X.k X.F x.1.2
      x.1.1 ∈ span X.kᵐᵒᵖ (X.tailChartSectionSet T i) ∧ IsUnit σ ∧ ‖x.2.1‖ ≤ ε ∧
      ∀ a ∈ N, ∃ γ : 𝔖, ev a * od σ - x.2.1 * x.2.2 a ∈ span X.kᵐᵒᵖ ((γ • ·) '' X.tailChartSectionSet (Q + T) i) by
    rw [Submodule.span_union] at m
    obtain ⟨a, pad, _, one, rfl⟩ := Submodule.mem_sup.1 m
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 one
    choose! b mem w e using fun a i => mem_share.1 (k a i)
    rw [show c • (1 : X.F) = emb X.k X.F c.unop from one_mul _] at u e
    exact ⟨((a, c.unop), y, w), pad, u, n, fun s i => ⟨γ, by simpa only [← e s i, sub_sub_cancel] using mem s i⟩⟩)
  let φ := f.change.hom
  refine ⟨mk₂ fun i => φ ((x i).1.1 + emb X.k X.F (x i).1.2), ?_, mk₂ fun i => φ (x i).2.1,
    ge_of_tendsto (tendsto_mk₂ _) (h.mono fun _ h => (sub_le_self _ p.le).trans (isUnit_iff_rank.1 (h.2.1.map φ)).ge),
    le_of_tendsto (tendsto_mk₂ _) (h.mono fun _ h => (φ.rank_map _).trans_le h.2.2.1), forall_mem_image.2 (forall_mem_image.2 fun a m =>
    mem_share.2 ⟨_, f.mk₂_mem (q.add r) (h.mono fun _ h => h.2.2.2 a m), mk₂ fun i => φ ((x i).2.2 a), ?_⟩)⟩
  · refine mem_of_eq_of_mem ?_ (add_mem (f.mk₂_mem r (z := (x · |>.1.1)) (h.mono fun _ h => ⟨1, by simpa using h.1⟩))
      (Over.IsCleared.sections_le_of_le (f.isPull.linear.map_zero.ge.trans (f.isPull.monotone z)) (Over.emb_const_mem_sections (Y := X'.self) (mk₂ fun i => f.change.j (x i).1.2))))
    refine .trans (congrArg mk₂ (funext fun i => (map_add φ ..).trans (congrArg _ (f.change.const _)))) ((map_add mk₂ ..).trans (congrArg _ ?_))
    exact (twice_mk (emb X'.k X'.F) _).symm
  rw [← map_ev, show X'.self.embed (ev (φ a)) = mk₂ fun _ => ev (φ a) from rfl, show ∀ z : _ → X'.F, od (mk₂ z) = mk₂ (od <| z ·) from fun _ => move_mk₂ .., ← map_mul,
    ← map_mul, ← map_sub]
  exact congrArg mk₂ (funext fun i => by simp [φ, -map_add])

end FormsAsCovers.Summit.Model.Hom
