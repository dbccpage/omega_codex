import Gln.ArtinConjecture.SolubleLayers.LinearMethod.BoundaryRing.RationalValues
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.BoundaryRing.Annulus
open Filter Topology IsLocalRing
namespace ArtinSoluble.L.Edge
open Iwasawa Chars
variable {p : ℕ} [Fact p.Prime] {α G Λ C : Type} [CommGroup G] [TopologicalSpace G] [IsFiniteZpModule p G] [IsMulTorsionFree G]
  [CommRing Λ] [IsLocalRing Λ] [IsNoetherianRing Λ] [PComplete p Λ] [IsAdicComplete (maximalIdeal Λ) Λ]
  [NormedField C] [NormedAlgebra ℚ_[p] C] [IsUltrametricDist C] [CompleteSpace C] [IsAlgClosed C] (E : Edge p G) {x y : E.𝔸 Λ}

theorem exists_measure_of_bounded [IsDomain Λ] [IsDiscreteValuationRing Λ] {ι : Λ →+* C} (hι : IsPoint ι)
    (hi : Function.Injective ι) (hx : x.IsOver) (hy : y.IsOver) {g : Chars G C → C} (hg : Hol g) {M : ℝ} (hM : ∀ χ, ‖g χ‖ ≤ M)
    (h : ∀ᶠ χ in E.near C, E.val ι y χ = g χ * E.val ι x χ) :
    ∃ (k : ℕ) (a : Iwasawa Λ G), (p : E.𝔸 Λ) ^ k * y = algebraMap _ _ a * x := by
  obtain ⟨z⟩ : Nonempty (Roots p C) := inferInstance
  suffices ∃ (k : ℕ) (a : Iwasawa Λ G), ∀ᶠ χ in E.near C, IsOfFinOrder χ → ev ι a χ * E.val ι x χ = p ^ k * g χ * E.val ι x χ by
    obtain ⟨k, a, e⟩ := this
    have o : ∀ a, (algebraMap (Iwasawa Λ G) (E.𝔸 Λ) a).IsOver := Bdry.isOver_algebraMap
    have : ∀ᶠ χ in E.near C, IsOfFinOrder χ →
        E.val ι (algebraMap (Iwasawa Λ G) _ (algebraMap Λ _ (p ^ k)) * y - algebraMap _ _ a * x) χ = 0 := by
      filter_upwards [e, h, E.val_sub hι ((o (algebraMap Λ _ (p ^ k))).mul hy) ((o a).mul hx), E.val_mul hι (o (algebraMap Λ _ (p ^ k))) hy,
        E.val_mul hι (o a) hx, E.val_algebraMap hι] with χ e h s u v w fin
      rw [s, u, v, w, w, ev_algebraMap (p := p), e fin, h, map_pow, map_natCast, mul_assoc, sub_self]
    have := E.eq_zero hι z hi (((o _).mul hy).sub ((o a).mul hx)) 1 fun ξ fin =>
      ((E.tendsto_θ_mul z _).eventually this).frequently.mono fun n k => k ((E.isOfFinOrder_θ z n).mul (IsOfFinOrder.one.mul fin))
    exact ⟨k, a, by simpa only [map_pow, map_natCast, sub_eq_zero] using this⟩
  obtain ⟨hol, N, bd⟩ := E.overFun_val (C := C) hι hx
  obtain zero | ⟨m, ne⟩ := forall_or_exists_not fun m => ∀ δ : Chars G C, E.top.lcoeff (E.val ι x) m δ = 0
  · exact ⟨0, 0, (hol.eq_zero_of_along fun δ => hol.along_iff.2 (zero · δ)).mono fun χ e _ => by simp [e]⟩
  have mem := fun χ => Rat.mem_of_generic (p := p) (χ := χ) (hol.toTop.hol_lcoeff rfl m)
    ⟨N, fun δ => hol.toTop.norm_lcoeff_le rfl (by rw [top_along]; exact E.along_le δ bd) m⟩ ne hg fun χ n =>
      Rat.mem_value E hι hi hx hy hg h z _ (fun a => Rat.padic_mem (χ a).1) <| (E.tendsto_along z _).eventually (eventually_inf_principal.2
        ((E.zero_or_ne_zero hι (f := E.val ι x) (Algebra.subset_adjoin ⟨x, 1, hx, by simp⟩) (Rat.up C χ)).resolve_left
          fun k => n (hol.along_iff.1 (eventually_inf_principal.2 k) m))) |>.frequently
  obtain ⟨k, hk⟩ := (((tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg _) ((Rat.norm_lt hι).2 (PComplete.mem_maximalIdeal p Λ))).mul_const
    M).eventually_le_const (u := 1) (by simp)).exists
  obtain ⟨a, e⟩ := Rat.exists_measure (p := p) hι hi ((Hol.const ((p : C) ^ k)).mul hg) (fun χ => (norm_mul_le_of_le (by simp) (hM χ)).trans hk)
    fun χ s => mul_mem (pow_mem (natCast_mem _ p) k) (mem χ s)
  exact ⟨k, a, .of_forall fun χ fin => by rw [e χ fin]⟩

end ArtinSoluble.L.Edge
