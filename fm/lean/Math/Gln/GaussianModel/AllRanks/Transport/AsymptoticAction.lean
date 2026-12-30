import Gln.GaussianModel.AllRanks.Transport.GenericPoints
import Gln.GaussianModel.AllRanks.Families.EulerCharacteristic

noncomputable section
namespace Grand.Transport
open GaussianFoundations GaussianFoundations.Laurent Maass Lin.Sub Filter Topology
open Variety (late ev od)
open GaussianFoundations.TestsBoundedBy (even odd)
open QuaternionForms (Rk)

attribute [local irreducible] spread

variable {K E Ω : Type} [OpField K] [OpField Ω] [AddCommGroup E] [Module ℚ E] {dim s k : ℕ} {X : Variety K E dim} {ε : ℝ} {Δ : Val E → ℝ}

theorem eventually_excess_spread_le {L : Lin} [Tensor L] [Complete L] [Products L] {ι : Type} [Finite ι] (π : X.Lim →+* Op L) {t : ℝ} (ht : 0 < t) (hε : 0 < ε) {M₀ M M' : L.Sub ι}
    (h₀ : ∀ a ∈ X.𝒜 (Δ + t • X.H), ∀ x ∈ M₀, (fun i => π a (x i)) ∈ M') (h : ∀ a ∈ X.𝒜 (t • X.H), ∀ x ∈ M, (fun i => π a (x i)) ∈ M') :
    ∀ᶠ N in X.sections Δ, exc (spread (fun f _ => π (UltraPower.diag late f)) N M₀) M ≤ rk M' - rk M + Nat.card ι * ε := by
  filter_upwards [X.eventually_move Δ ht hε, eventually_finite X] with N ⟨σ, mem, unit, y, small, move⟩ fin
  obtain ⟨g, e⟩ := exists_move_on even (fin.image (UltraPower.diag late))
  have : (diag fun _ => π (g⁻¹ • od σ)).image (spread (fun f _ => π (UltraPower.diag late f)) N M₀ ⊔ M) ≤ M' ⊔ (π (g⁻¹ • y)).range.pow ι := by
    refine Lin.Map.image_le_iff.2 (sup_le (spread_le_iff.2 fun f m x k => Lin.Map.mem_preimage.2 ?_) fun x k => Lin.Map.mem_preimage.2
      (le_sup_left (a := M') (h _ (X.copy_mem _ ((QuaternionForms.exists_move_eq odd σ).elim fun g e => Set.mem_of_eq_of_mem e (X.copy_mem g mem))) x k)))
    obtain ⟨β, p, z, eq⟩ := move f m
    rw [(Variety.evenEmbedding_apart_oddEmbedding ..).commute.eq, show ev _ = _ from e _ ⟨f, m, rfl⟩, sub_eq_iff_eq_add'] at eq
    exact Lin.Sub.mem_sup.2 ⟨_, h₀ _ (X.copy_mem g⁻¹ p) x k, fun i => π (g⁻¹ • y) (π (g⁻¹ • z) (x i)), by simp,
      funext fun i => by simpa using congr(π (g⁻¹ • $eq) (x i)).symm⟩
  have := (rk_mono this).trans (rk_sup_le ..)
  rw [Lin.Map.rk_image_eq (diag fun _ : ι => π (g⁻¹ • od σ)) _ (Op.isUnit_iff_bijective.1 (((unit.map od).map (MulSemiringAction.toRingHom _ _ g⁻¹)).map π)).1.comp_left,
    rk_pow, Op.rk_range, RamanujanBound.norm_ringHom π, rank_smul] at this
  rw [exc]; grw [← small]; linarith

theorem tendsto_chernCharacter {U : Type} [AddCommGroup U] (χ : Chow U →ₗ[ℝ] ℝ) {D : ℕ → Val U → ℝ} {H} (e : ∀ n, Chow.of (D n) = (n : ℝ)⁻¹ • Chow.of H) :
    Tendsto (fun n => χ (Chow.ch (D n))) atTop (𝓝 (χ 1)) := by
  obtain ⟨m, z⟩ := Chow.isNilpotent H
  simp only [fun n => Chow.chernCharacter_eq_sum (D := D n) (n := m + 1) (by simp [e, smul_pow, pow_succ, z]), e, smul_pow, map_sum, map_smul]
  convert tendsto_finsetSum (.range (m + 1)) fun k _ => ((tendsto_inv_atTop_nhds_zero_nat (𝕜 := ℝ)).pow k).smul_const (χ (Chow.of H ^ k)) |>.const_smul (k.factorial : ℝ)⁻¹
  simp [Finset.sum_range_succ']

variable {V : Blocks} {τ : Fin s → E × V.Lat} {χ : Chow (E × V.Lat) →ₗ[ℝ] ℝ} (T : Thick X.toPads V τ χ) (i : T.K' →ₒ Ω) {P Q : Val (E × V.Lat) → ℝ}

abbrev filt : Filt T.K' χ := ⟨T.M, T.exact, fun p => (T.generators p).imp fun _ => And.left, T.rank, T.injective⟩

variable (k P) in
def part : (lin Ω).Sub (Fin k) := toSub i.toRingHom ((T.M P).map (cut _ k))

theorem mod_part (p : IsPolytope P) : Converse.mod (part k T i P) = QuaternionForms.Mx.push i.toRingHom ((T.M P).map (cut _ k)) := mod_toSub _ (((filt T).fg p).map _)

theorem mem_part {r : T.K'} (h : ∀ ξ ∈ T.M P, r • ξ ∈ T.M Q) : ∀ x ∈ part k T i P, (fun j => toOp Ω (i r) (x j)) ∈ part k T i Q := by
  refine fun _ m => Lin.Map.mem_preimage.1 ((toSub_le _ (X := (diag fun _ => toOp Ω (i r)).preimage (part k T i Q))).2 ?_ m)
  rintro _ ⟨ξ, m, rfl⟩
  exact Lin.Map.mem_preimage.2 (Eq.subst (motive := (· ∈ part k T i Q)) (funext fun j => (map_mul i r (ξ j)).trans toOp_apply.symm)
    ((toSub_le i.toRingHom).1 le_rfl _ (Submodule.mem_map_of_mem (f := cut _ k) (h ξ m))))

theorem on_part (p : IsPolytope P) : On T.S (part k T i P) := by
  obtain ⟨t, e, o⟩ := T.generators p
  have : Converse.mod (part k T i P) = Converse.mod (spread (fun ξ (j : Fin k) => toOp Ω (i (ξ j.1))) (t : Set (ℕ → T.K')) (consts _ _)) := by
    rw [mod_part T i p, consts, mod_spread t.finite_toSet, ← e, Submodule.map_span, push_span, Set.image_image]; simp
  rw [mod_injective this]
  exact on_spread (fun ξ m _ => ((toOp Ω).comp i).lies_iff.2 ((o ξ m).apply _)) (by rw [consts]; in_class)

theorem rk_part (p : IsPolytope P) (q : IsPolytope Q) (l : P ≤ Q) : rk (part k T i Q) - rk (part k T i P) ≤ χ (Chow.ch Q) - χ (Chow.ch P) := by
  have e {P} (p : IsPolytope P) : rk (part k T i P) + Rk.real (T.M P ⊓ (cut _ k).ker) ⊥ = χ (Chow.ch P) := by
    rw [← toReal_Rk_mod, mod_part T i p, Rk_push, ← T.rank p]; exact Rk.real_map_add_ker _ _ (QuaternionForms.Rk_ne_top ((filt T).fg p) _)
  linarith [e p, e q, Rk.real_mono (inf_le_inf_right (cut _ k).ker (show T.M P ≤ T.M Q from T.exact.mono p q l)) le_rfl
    (ne_top_of_le_ne_top (QuaternionForms.Rk_ne_top ((filt T).fg q) ⊥) (Rk.mono_left inf_le_left))]

attribute [irreducible] part

theorem eventually_exc_spread_part_le {m} (d : IsPolytope Δ) (p : IsPolytope P) (q : IsPolytope Q) (l : ∀ (G : Val E) (w : Val V.Lat), Δ G + w m + P (G.coprod w) ≤ Q (G.coprod w))
    (k) (pos : 0 < ε) : ∀ᶠ N in X.sections Δ,
      exc (spread (fun f _ => toOp Ω (i (T.ρ (UltraPower.diag late f) * T.y (V.unit m)))) N (part k T i P)) (part k T i Q) ≤ ε := by
  have poly (n : ℕ) : IsPolytope ((n : ℝ)⁻¹ • X.H) := by simpa using X.polytope.ratCast_smul (q := (n : ℚ)⁻¹) (by positivity)
  have t := tendsto_chernCharacter (χ ∘ₗ .mulLeft ℝ (Chow.ch Q)) (D := fun n => Toric.left V.Lat ((n : ℝ)⁻¹ • X.H)) (H := Toric.left V.Lat X.H) fun n => by
    obtain rfl | ne := eq_or_ne n 0
    · simp only [Nat.cast_zero, inv_zero, zero_smul]; exact Chow.of_zero
    rw [eq_inv_smul_iff₀ (by simpa), ← Chow.of_natCast_smul (Toric.isPolytope_left (poly n)).toric]; congr; ext; simp [Toric.left, ne]
  obtain ⟨n, hn, near⟩ := ((eventually_gt_atTop 0).and (t.eventually_lt_const (lt_add_of_pos_right _ (half_pos pos)))).exists
  have q' := q.add (Toric.isPolytope_left (L := V.Lat) (poly n))
  simp only [LinearMap.comp_apply, LinearMap.mulLeft_apply, mul_one, ← Chow.chernCharacter_add q.toric (Toric.isPolytope_left (poly n)).toric] at near
  have r := rk_part (k := k) T i q q' fun G => le_add_of_nonneg_right (mul_nonneg (by positivity)
    ((X.absorbs 0).elim fun c h => nonneg_of_mul_nonneg_right ((map_zero _).ge.trans (h.2 (G.comp (.inl E V.Lat)))) h.1))
  obtain ⟨δ, hδ, small⟩ := exists_pos_mul_lt (half_pos pos) (Nat.card (Fin k))
  refine (eventually_excess_spread_le (((toOp Ω).comp i).toRingHom.comp T.ρ) (t := (n : ℝ)⁻¹) (by positivity) hδ (M₀ := (diag fun _ => toOp Ω (i (T.y (V.unit m)))).image (part k T i P))
    (M := part k T i Q) (M' := part k T i (Q + Toric.left V.Lat ((n : ℝ)⁻¹ • X.H))) (fun a h x mem => ?_) fun a h => mem_part T i fun ξ mem => ?_).mono fun N h =>
      le_trans (excess_mono₃ (spread_le_iff.2 fun f n x mem => ?_) le_rfl) (h.trans (by linarith))
  · obtain ⟨x, mem', rfl⟩ := Lin.Map.mem_image.1 mem
    have := mem_part T i (fun _ => T.smul_mem (m := m) (d.add (poly n)) p q' (fun G w => by simp; linarith [l G w]) h) x mem'
    rwa [map_mul, map_mul] at this
  · simpa using T.smul_mem (m := 0) (poly n) q q' (by simp [add_comm]) h mem
  · rw [map_mul, map_mul]
    exact mem_spread (ρ := fun f _ => (((toOp Ω).comp i).toRingHom.comp T.ρ) (UltraPower.diag late f)) n (Lin.Map.mem_image.2 ⟨x, mem, rfl⟩)

end Grand.Transport
