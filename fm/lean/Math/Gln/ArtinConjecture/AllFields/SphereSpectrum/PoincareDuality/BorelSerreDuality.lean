import Gln.ArtinConjecture.AllFields.SphereSpectrum.PoincareDuality.ConeGeometry.Main
import Gln.ArtinConjecture.AllFields.Chains.PoincareDuality.HermitianForms
noncomputable section
namespace ArtinAllFields.SphereSpectrum.PoincareDuality₃
open Ch Ch.PD
variable {K V : Type} [Field K] [NumberField K] [NumberField.IsTotallyComplex K] {N : ℕ} [NeZero N] [NormedAddCommGroup V] [NormedSpace ℝ V]
  [FiniteDimensional ℝ V] {X : Set V} [MulAction (GeneralLinearOver K N) X] {ev : (Fin N → K) → V →ₗ[ℝ] ℝ} {q : GeneralLinearOver K N → CoordSubspace K N → V} {b : SubspaceFlagVertex K N → V}

theorem IsIdeal.isCone (hb : IsIdeal ev b) (h : IsForms X ev q)
    (fin : ∀ Λ : Submodule ℤ (Fin N → K), Λ.FG → ∀ Q ∈ X, ∀ R, {x | x ∈ Λ ∧ ev x Q ≤ R}.Finite) : IsCone X b := open ConeGeometry Set in by
  classical
  have pos {Q} (m : Q ∈ X) {E : CoordSubspace K N} (z : ∀ x ∈ E, ev x Q = 0) : E = ⊥ := E.eq_bot_iff.2 fun x i => by_contra fun n =>
    infinite_of_injective_forall_mem (smul_left_injective ℤ n) (fun a => by exact ⟨Submodule.mem_span_singleton.2 ⟨a, rfl⟩, (z _ (zsmul_mem i a)).le⟩)
      (fin _ (Submodule.fg_span_singleton x) Q m 0)
  have nz (s : List (SubspaceFlagVertex K N)) (m : 0 ∈ hl (s.map b)) : False := by
    obtain ⟨-, x, p⟩ := hl_subset_of_convex (K := {Q | (∀ x, 0 ≤ ev x Q) ∧ ∃ x, 0 < ev x Q}) (convex_iff_forall_pos.2 fun Q ⟨n, x, p⟩ Q' ⟨n', _⟩ u v _ _ _ =>
      ⟨fun x => by have := n x; have := n' x; simp only [map_add, map_smul]; positivity, x, by have := n' x; simp only [map_add, map_smul]; positivity⟩)
      (List.forall_mem_map.2 fun v _ => ⟨hb.nonneg v, by
        obtain ⟨E, t, -, -, k⟩ := hb.ker v
        obtain ⟨x, n⟩ := not_forall.1 (Submodule.eq_top_iff'.not.1 t)
        obtain ⟨c, p, k⟩ := k _ (Submodule.fg_span_singleton x)
        exact ⟨x, p.trans_le (k x (Submodule.mem_span_singleton_self x) n)⟩⟩) m
    simp at p
  have cell (B) (u : B ⊆ X) (s : List (SubspaceFlagVertex K N)) : Cuts B (s.map b) → s ≠ [] ∧ ¬ (tits K N).bd s := by
    rintro ⟨_, m, c, -, y, i, rfl⟩
    have : c ≠ 0 := left_ne_zero_of_smul (ne_of_mem_of_not_mem m (nz s))
    exact ⟨by rintro rfl; simp [hl] at m, fun ⟨E, a, t, sh⟩ => a (pos (u i) fun x j => by simpa [this] using eval_eq_zero_of_mem_hull hb t sh m x j)⟩
  have meets (t : List X) : ∃ B ⊆ X, IsCompact B ∧ ∀ s, Meets b t s → Cuts B (s.map b) := by
    obtain ⟨B, u, cp, cv, ⟨y, m⟩, i⟩ : ∃ B ⊆ X, IsCompact B ∧ Convex ℝ B ∧ B.Nonempty ∧ ∀ y ∈ t, y.1 ∈ B :=
      ⟨hl ((⟨_, h.q_bot 1⟩ :: t).map Subtype.val), hl_subset_of_convex h.convex (List.forall_mem_map.2 fun y _ => y.2), (List.finite_toSet _).isCompact_convexHull ℝ,
        convex_convexHull _ _, ⟨_, mem_hull_of_mem₂ List.mem_cons_self⟩, fun y m => mem_hull_of_mem₂ (List.mem_map_of_mem (.tail _ m))⟩
    refine ⟨B, u, cp, fun s k => ?_⟩
    replace k : Cuts B (t.map (-·.1) ++ s.map b) := ⟨0, k, 0, le_rfl, y, m, zero_smul _ _⟩
    induction t with
    | nil => exact k
    | cons x t ih => exact ih (fun y m => i y (.tail _ m)) (.tail cv (fun m => top_ne_bot (pos (u m) (by simp))) (i x (by simp)) k)
  refine ⟨fun t s m => ⟨by rintro rfl; exact nz s m, let ⟨B, u, _, k⟩ := meets t; cell B u s (k s m)⟩,
    fun Δ neat t s => ?_, fun Δ neat k M _ _ _ θ th p pX n z su cl deg => ?_⟩
  all_goals
    obtain ⟨Λ, lat⟩ := exists_isLat neat
    obtain ⟨ρ, c, be⟩ := exists_representation_equivariant h hb neat lat (fin Λ lat.fg)
  · obtain ⟨B, u, cp, k⟩ := meets t
    exact ((c.finite_cuts hb be cp u s).image Subtype.val).subset fun γ m => ⟨⟨γ, m.1⟩, k _ m.2, rfl⟩
  obtain ⟨w, cof, e⟩ := c.bounds hb be cell th pX n (su.fin.imp fun T k t n => let ⟨γ, a, b⟩ := k t n; ⟨⟨γ, a⟩, b⟩) (Fn.del_eq_zero.1 cl) deg
  refine ⟨fun u => if u.length = n + 2 ∧ (tits K N).ok u ∧ ¬ (tits K N).bd u then w u else 0, ⟨fun u n => (ite_ne_right_iff.1 n).1,
    cof.imp fun T k u n => let ⟨γ, a⟩ := k u (ite_ne_right_iff.1 n).2; ⟨γ, γ.2, a⟩⟩, su.eq_del fun t _ nb => ?_⟩
  by_cases l : t.length = n + 1
  · exact (e t l nb).symm.trans (Fn.bdry_congr fun u a _ => (if_pos ⟨by omega, trivial, mt (bd_face a) nb⟩).symm)
  · rw [su.eq_zero l, Fn.bdry_eq_zero fun u _ _ => if_neg (by omega)]

end ArtinAllFields.SphereSpectrum.PoincareDuality₃
