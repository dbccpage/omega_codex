import Gln.AnabelianGeometry.GrothendieckTeichmuller.Assembly.LemmasXi.Part01
import Gln.AnabelianGeometry.GrothendieckTeichmuller.Assembly.LemmasXi.Part04

noncomputable section
namespace PadicSections.GrothendieckTeichmullerTheory.Z
open Polynomial Filter Topology PadicSections.GrothendieckTeichmullerTheory.X

theorem hom_vertical_circle_eq_one (b0 : B0) (b2 : B2) (b4 : B4) : HoldsForAllSides fun _ _ ι _ _ D _ a => ∀ θ (n : TubeData a θ) N
    (χ : D.GG → ProfiniteLoopLemmas.MultiplicativeZMod N) (k : PathGroupoidUniversalGroup (TubeAboutPowerCurve D ι) →* ProfiniteLoopLemmas.MultiplicativeZMod N), n.CyclicCharacterCondition χ → (∀ (z : TubeAboutPowerCurve D ι) (γ : Path z z),
      ∀ π ∈ P n.b z, k (discretePathClass γ) = χ (a.Φ (n.ψ (π⁻¹ * cls γ * π)))) →
    ∀ j t c (r : ℝ), j ≠ some D.j0 → DiscMeetsSingleCurve D ι (zf D j) t c r → ∀ (w : TubeAboutPowerCurve D ι) (γ : Path w w),
      (∀ s, (γ s).1.1 = (t, c + r * unitCirclePoint₂ s)) → k (discretePathClass γ) = 1 := by
  intro K _ ι d f h1 h2 h3 h4 h5 D y a ty θ n N χ k ch hk j t c r hj lo w γ hγ
  obtain ⟨pc, -, B⟩ := b0 K ι d f h1 h2 h3 h4 h5 D y a ty
  obtain ⟨π, hπ⟩ := xa_ne n.b w
  have L := Lo_psi_conj_cls n (u := fun s => (t, c + r * unitCirclePoint₂ s)) γ hγ hπ
  have nr : ‖(r : ℂ)‖ = r := by simp [abs_of_pos lo.1]
  rw [hk w γ π hπ]
  cases j with
  | none =>
    have e : c = t ^ d := sub_eq_zero.1 ((fv_om_eq_sub_pow ι (t, c)).symm.trans lo.2.1)
    subst e
    rw [hm_eq_of_cj ch.1 (B θ n).2.1 ((b4 K ι d f h1 h2 h3 h4 h5 D y a ty θ n).2.2 t r _ (nr.symm ▸ lo)
      ⟨_, L, rfl⟩), ch.2.1]
  | some l =>
    exact ch.2.2 l (fun h => hj (congrArg some h)) _ (b2 K ι d f h1 h2 h3 h4 h5 D y a ty l t c r _
      (nr.symm ▸ lo) ((B θ n).2.2.2.1 _ _ _ _ L).1)

theorem xiClauseThree_holds : xiClauseThree := by
  intro tl km fh kh b0 b2 b4 K _ ι d f h1 h2 h3 h4 h5 D y a ty θ n t w w' R g g' _ _ ⟨p, lp, e⟩
    ⟨p', lp', e'⟩ H N χ ch
  obtain ⟨k, hk⟩ := kh K ι d f h1 h2 h3 h4 h5 D y a ty θ n N χ ch.1
  have zc := hom_vertical_circle_eq_one b0 b2 b4 K ι d f h1 h2 h3 h4 h5 D y a ty θ n N χ k ch hk
  obtain ⟨k', hk'⟩ := exists_hom_extending_on_loops D ι km k (U := BoxRegion D ι ∩ {z | fv ι (zf D (some D.j0)) z ≠ 0})
    ((isOpen_boxRegion D ι).inter (isOpen_ne_fun (continuous_fv₂ ι _) continuous_const)) Set.inter_subset_left
    fun j t c r lo hu => zc j t c r (by
      rintro rfl; exact (hu c (Metric.mem_closedBall_self lo.1.le)).2 lo.2.1) lo
  obtain ⟨z, γ, hγ, π, hπ, rfl⟩ := exists_loop_of_Lo n lp
  obtain ⟨z', γ', hγ', π', hπ', rfl⟩ := exists_loop_of_Lo n lp'
  have mem : ∀ (s : unitInterval) (v : ℂ), ‖v‖ < R s →
      (t s, t s ^ d + v) ∈ BoxRegion D ι ∩ {z | fv ι (zf D (some D.j0)) z ≠ 0} := fun s v hv => by
    obtain ⟨-, -, nb, hg, hl⟩ := H s
    have pl : ∀ l : D.Pl, fv ι (zf D (some l)) (t s, t s ^ d + v) = 0 →
        (t s - ι l.1.1) * (t s ^ d + v) = l.1.2.eval₂ ι (t s) := fun l h =>
      sub_eq_zero.1 ((fv_g2_sub D ι l _).symm.trans h)
    have hv' : ‖t s ^ d + v - t s ^ d‖ ≤ R s := by simpa using hv.le
    have np : ∀ l : D.Pl, fv ι (zf D none) (t s, t s ^ d + v) = 0 →
        fv ι (zf D (some l)) (t s, t s ^ d + v) ≠ 0 := fun l h h' => by
      have : t s ^ d + v = t s ^ d := sub_eq_zero.1 ((fv_om_eq_sub_pow ι _).symm.trans h)
      exact nb (Or.inr ⟨l.1, l.2, this ▸ pl l h'⟩)
    refine ⟨⟨fun x hx h => nb (Or.inl ⟨x, hx, h⟩), fun g a b => hv'.trans_lt (hg g a b), ?_⟩,
      fun h => (hl _ D.j0.2 _ (pl _ h) hv').2.1 rfl⟩
    rintro (_ | i) (_ | j) hij <;> rw [or_iff_not_imp_left, not_not]
    · exact (hij rfl).elim
    · exact np j
    · exact fun h h' => np i h' h
    · exact fun h h' => hij (congrArg some (Subtype.ext
        ((hl _ j.2 _ (pl _ h') hv').2.2 _ i.2 (pl _ h))))
  have fm : ∀ x : unitInterval × unitInterval, ((γ x.2).1.1.1, (1 - (x.1 : ℝ)) • (γ x.2).1.1.2 +
      (x.1 : ℝ) • (γ' x.2).1.1.2) ∈ BoxRegion D ι ∩ {z | fv ι (zf D (some D.j0)) z ≠ 0} := fun x => by
    have := mem x.2 ((1 - (x.1 : ℝ)) • w x.2 + (x.1 : ℝ) • w' x.2) (mem_ball_zero_iff.1
      (convex_ball 0 _ (mem_ball_zero_iff.2 (H _).1) (mem_ball_zero_iff.2 (H _).2.1)
        (sub_nonneg.2 x.1.2.2) x.1.2.1 (sub_add_cancel _ _)))
    rw [hγ, hγ']
    convert this using 2
    simp only [Complex.real_smul]; push_cast; ring
  let F : C(unitInterval × unitInterval, ↥(BoxRegion D ι ∩ {z | fv ι (zf D (some D.j0)) z ≠ 0})) :=
    ⟨fun x => ⟨_, fm x⟩, by fun_prop⟩
  have F0 : ∀ r, F (r, 0) = F (r, 1) := fun r => Subtype.ext (by simp [F])
  let δ : ∀ r, Path (F (r, 0)) (F (r, 0)) := fun r => ⟨⟨fun s => F (r, s), by fun_prop⟩, rfl, (F0 r).symm⟩
  rw [e, e', ← hk z γ π hπ, ← hk z' γ' π' hπ', ← hk' _ γ _ (δ 0) fun s => by simp [δ, F],
    ← hk' _ γ' _ (δ 1) fun s => by simp [δ, F, hγ, hγ']]
  exact map_ucls_eq_of_free_homotopy fh k' F _ _ F0 fun s => ⟨rfl, rfl⟩

end PadicSections.GrothendieckTeichmullerTheory.Z
