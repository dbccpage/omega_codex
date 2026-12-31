import Gln.GaussianModel.Arakelov.ThetaMultipliers.Existence.HallSplitting
import Gln.GaussianModel.Arakelov.ThetaMultipliers.Existence.TwoSidedResolutions
import Gln.GaussianModel.Varieties.Heart.Toric.PositiveRank

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Arakelov.Theta.Exist
open CategoryTheory RamanujanBound GaussianCohomology GaussianVarieties GaussianVarieties.Heart GaussianVarieties.Heart.Graded GaussianFoundations.Laurent Filter Real
open Arakelov.Theta.Core (Tate)

variable {R : Type} [OpField R] [Algebra Qbar R] {r : ℕ} {s : Scale r}

theorem low_tw (Θ : Tate R r) (h : 0 ≤ Θ.t) : ∀ p, -(r + 3) ≤ Θ.bundle.tw p
  | 0 => show _ ≤ Θ.t + Θ.c by omega
  | 1 => show _ ≤ Θ.t by omega
  | p + 2 => show _ ≤ (-1 : ℤ) - (min p (r + 2) : ℕ) by omega

theorem ne_zero [NeZero r] {K : Bundle R r} (le : ∀ p, -(r + 3) ≤ K.tw p) (start : s.b₀ = 0)
    (same : SameRanks (Reg.derived r (-(r + 5)) (.id Qbar R)) (K.value _ _) (ranks R s)) : K.cx.d 1 ≠ 0 := fun z => by
  obtain ⟨a, big, pos⟩ := ((eventually_ge_atTop (r + 5)).and <| ((Complex.continuous_re.tendsto _).comp
    (((tendsto_const_div_atTop_nhds_zero_nat ((s.point : ℂ) + r)).add_const 1).pow r)).eventually_const_lt (u := 0) (by simp)).exists
  let M : IdentityRegularModule R r (-(r + 5)) := .of (regular_line.twist a (by omega))
  have n := same.rank (𝟙 M)
  rw [Bundle.rank_value, Bundle.ker_eq (fun p => by have := le p; omega) M 0, show K.cx.d (0 + 1) = 0 from z, Probe.mat_zero, Submodule.map_zero, Submodule.map_bot,
    realDim_of_subsingleton, CategoryTheory.Functor.map_id, ranks_eq, CategoryTheory.Functor.map_id, FormsAsCovers.Hall.Angles.RankFn.r_id, FormsAsCovers.Hall.Angles.dim_rankFn] at n
  refine (mul_pos two_pos (lt_of_lt_of_eq ?_ (rk_line (R := R) (θ := 0) (a := a) start (by simp; positivity) (by omega)).symm)).ne' n
  have a0 : 0 < a := by omega
  rw [show (s.point : ℂ) + (a + r - 1 : ℤ) + 1 = (a : ℝ) * ((s.point + r) / a + 1) by push_cast; field_simp [a0.ne']; ring,
    mul_pow, ← Complex.ofReal_pow, Complex.re_ofReal_mul, cos_zero, sin_zero, one_mul, zero_mul, add_zero]
  exact mul_pos (by positivity) pos

variable (R) [IsHard (lin R)]

theorem exists_linear [NeZero r] (w : Whole s 0) (start : s.b₀ = 0) (wide : 3 ≤ s.v) : ∃ Θ : Core.Linear R r, ∀ Ξ : Tate R r, Ξ.1 = Θ → 0 ≤ Ξ.t →
    SameRanks (Reg.derived r (-(r + 5)) (.id Qbar R)) (Ξ.bundle.value _ _) (ranks R s) := by
  have mid : |0| ≤ π / 3 := by simp; positivity
  obtain ⟨d, far⟩ := exists_nat_gt (max (s.far + 2 * r + 1) 0)
  obtain ⟨far, pos⟩ := max_lt_iff.1 far
  obtain ⟨top, long⟩ := exists_nat_ge (max ((r + 1) * (d + r + 1) + 2 : ℤ) (r + 5))
  obtain ⟨long, _⟩ := max_le_iff.1 long
  obtain ⟨N, proj, fin, zero, rank⟩ := exists_window R start mid (fun _ : Unit => 0) (top + 3)
  obtain ⟨x, j, lift, rank⟩ := rank (.id ..)
  have h : Plain _ N _ := lift.plain rank
  have k := centred (R := R) (s := s)
  have lin : N.Linear 0 top := ⟨proj, fin, zero, fun a l => (lt_or_ge a 0).elim (fun l => ⟨0, by rw [zero a l]; simp⟩) fun _ => by
    have := w.dim (R := R) start mid (fun _ : Unit => 0) (a := a + 1) (by omega)
    rwa [h.dim (by simp; omega), add_sub_cancel_right] at this, fun g p _ => h.exact k start mid wide p (by omega)⟩
  obtain ⟨L, p, split, empty, pres⟩ := lin.exists_complex_of_regular_interval long fun p _ t _ => by
    convert h.depth k start mid zero (c := d + r + 1) (g := 1 - d - p) (a := 1 - d - p + t * (d + r + 1 : ℕ)) (by omega) (by omega) (by simp) (by push_cast; nlinarith) using 1; ring
  have same {a b} {V W : Jets.Idx} {f : Matrix (L.V 0) V _} {g : Matrix V W _} {m z split fin} :
      let K : Bundle R r := ⟨(·.casesOn a (·.casesOn b fun p => -1 - min p (r + 2))), ⟨(·.casesOn W (·.casesOn V L.V)), (·.casesOn g (·.casesOn f L.d)), m, z⟩, split, fin⟩
      (∀ p, -(r + 3) ≤ K.tw p) → SameRanks (Reg.derived r (-(r + 5)) (.id Qbar R)) (K.value _ _) (ranks R s) := by
    intro K low
    refine Bundle.sameRanks (fun p => by have := low p; omega) (fun M _ m => ?_) fun ι κ _ _ f => ?_
    · have := s.le; have := pi_gt_three
      exact k.below ((below_of_hl_eq_zero fun n _ _ l => m.cohomologyLength_eq_zero l (by omega)).shifted 1)
    obtain ⟨m, h, rfl⟩ := exists_matrix (Reg.hom f)
    exact (rank (by simp; omega) (by simp; omega) m h).trans (corank_free lift K (show -1 - (min 0 _ : ℕ) = (-1 : ℤ) by simp)
      (show -1 - (min 1 (r + 2) : ℕ) = (-2 : ℤ) by omega) p (pres _ (by omega)).1 (pres _ (by omega)).2 h ..).symm
  refine ⟨⟨L, ⟨Int.natCast_pos.1 pos, fun p => ⟨L.maps _, L.maps _, L.d_d p, fun j => have ⟨h, m, e⟩ := split j; ⟨_, _, m p, m _, e p⟩⟩, by omega, empty⟩, ?_⟩, ?_⟩
  · obtain ⟨_, _, _, _, split⟩ := split.exists_right
    obtain ⟨_, _, _, _, split⟩ := split.exists_right
    let K : Bundle R r := ⟨_, _, ⟨d, fun _ j => (split j).imp fun _ h => ⟨h.1, fun p _ => h.2 p⟩⟩, r + 3, by simp⟩
    have low : ∀ p, -(r + 3) ≤ K.tw p := by rintro (_ | _ | p) <;> simp [K] <;> omega
    simpa [K] using K.rank_pos (ne_zero low start (same low)) (r + 2) 0 (Matrix.ext (empty _ le_rfl).elim)
  rintro ⟨Θ, T, gen, le, a, b⟩ (rfl : Θ = _) t
  exact same (low_tw _ t)

theorem exists_tate [NeZero r] [Solvable R] : ∃ k, ∀ n, ∃ Θ : Tate R r, Θ.Generates ∧ Θ.IsHereditary k n := by
  obtain ⟨k, cut⟩ := exists_cut (R := R) r
  refine ⟨k, fun n => ?_⟩
  obtain ⟨s, start, wide, whole⟩ : ∃ s : Scale r, s.b₀ = 0 ∧ s.v = n + k + 3 ∧ Whole s 0 :=
    ⟨⟨(10000 * √3)⁻¹, by positivity, by grw [← one_le_sqrt.2 (by simp : (1 : ℝ) ≤ 3)]; norm_num, 0, n + k + 3⟩, rfl, rfl,
      ⟨64 * (r + 1) * (n + k + 3 + 1) * 10000, show _ / (10000 * √3)⁻¹ = _ by rw [div_inv_eq_mul]; push_cast; ring⟩, 2, 0, by simp⟩
  obtain ⟨Θ, same⟩ := exists_linear R whole start (by omega)
  obtain ⟨A, ea, ta, -⟩ := Θ.exists_tate 0
  obtain ⟨w, ew⟩ : ∃ w, w = n + r + 4 := ⟨_, rfl⟩
  obtain ⟨B, eb, tb, gen⟩ := Θ.exists_tate (A.t + (r + 1) * (w + A.c) + Θ.bound + n + 1)
  have : 0 ≤ ((r + 1) * (w + A.c) : ℤ) := by positivity
  have low (p) : ((A.lower w).left (p + 1)).tgt ≤ -1 - w := ((A.lower w).tgt_left p).trans_le (sub_le_self _ (by positivity))
  have reads {Ξ : Tate R r} (h : Ξ.1 = Θ) (t : 0 ≤ Ξ.t) (e : ℤ) (l : -n ≤ e) : Reads (-1 - w) ((ranks R s).comap (Twist R r e)) (Ξ.T.d 0) (Ξ.t + e) :=
    reads_twist (b := -1 - w) (e := e) (same Ξ h t) (fun p => by have := low_tw Ξ t p; omega) (by omega)
  have source : Reads (-1 - w) (ranks R s) (A.T.d 0) A.t := fun m f m' _ p x h v u z => by
    have this {X Y} (f : X ⟶ Y) : ((ranks R s).comap (Twist R r 0)).r f = (ranks R s).r f := rank_iso (ranks R s) (Φ := Twist R r 0) (Ψ := 𝟭 _)
      (NatIso.ofComponents (fun X => ObjectProperty.isoMk _ (((Axes.space r).twistZero R).app X.obj))
        fun f => ObjectProperty.hom_ext _ (((Axes.space r).twistZero R).hom.naturality f.hom)) f
    rw [← add_zero A.t] at u ⊢
    exact reads ea ta 0 (by simp) m f m' ⟨x.1, by rw [this, this, x.2]; exact (this _).symm⟩ (fun k e => (this _).trans (h k e)) v u z
  have key (q : ℕ) (g) (l : B.t + k + q * B.c ≤ g ∨ 0 < q ∧ B.t - n + q * B.c ≤ g) : Core.Lifts B.L B.T 0 q g := by
    have : 0 ≤ (q * B.c : ℤ) := by positivity
    obtain ⟨e, rfl⟩ : ∃ e, B.t + e + q * B.c = g := ⟨g - B.t - q * B.c, by ring⟩
    rw [eb, ← ea]
    refine A.lifts_of_lower (w := w) (B.lifts (by omega) (A.lower w).local_complex (fun p => by have := low p; push_cast; omega) q 0 fun u m x y => ?_) ta (by omega)
    exact exists_extend ((A.lower w).cx.maps _) m y (low _) (low _) (pure (A.lower w).local_complex (A.splits_low w) start source low
      (reads eb (by omega) e (by omega)) (by omega) (fun a E => cut s q e a E start (by omega)) m x y)
  have : B.bound = Θ.bound := congrArg _ eb
  exact ⟨B, gen, by omega, (Core.fine_iff _ _ (by omega)).2 fun q p g l => key q g (.inr ⟨p, l⟩), (Core.fine_iff _ _ (by omega)).2 fun q _ g l => key q g (.inl l)⟩

omit [IsHard (lin R)] in
theorem exists_point (n) : ∃ Θ : Tate R 0, Θ.Generates ∧ Θ.IsHereditary 3 n := by
  obtain ⟨Ξ, z⟩ : ∃ Ξ : Core.Linear R 0, Ξ.L.d 0 = 0 := ⟨⟨⟨fun p => .of (Fin (1 - p)), 0, fun _ => Jets.Scale.maps_zero, fun _ => Matrix.zero_mul _⟩,
    ⟨one_pos, fun _ => ⟨Jets.Scale.maps_zero, Jets.Scale.maps_zero, Matrix.zero_mul _, fun _ => ⟨0, 0, Jets.Scale.maps_zero, Jets.Scale.maps_zero,
      Matrix.ext fun i => absurd i.2 (by omega)⟩⟩, by omega, fun _ _ => ⟨fun i => absurd i.2 (by omega)⟩⟩, by simp [Finset.sum_range_succ]⟩, rfl⟩
  obtain ⟨Θ, rfl, t, h⟩ := Ξ.exists_tate (Ξ.bound + n)
  have reg : Core.Reg ((Core.line R 0 0).dual Θ.L 0).axial 0 := ((Core.reg_line (R := R) (r := 0) (b := 0)).pi (ι := Θ.L.V 0) (b := 0) (e := 1)).congr (e := 0) rfl
    fun g _ => by ext; simp [Core.Both.mem_dual, z]
  have this {M : Type} [AddCommGroup M] {D : Core.Right (toric R 0) M} (reg : Core.Reg D.axial 0) : D.Fine 0 (Θ.t + 3) Θ.T :=
    (Θ.fine (S := ⟨D.act, (D.deg <| · + 3), fun p => D.mem (by simpa using p)⟩) (reg.congr (e := 3) rfl fun _ _ => rfl) (by omega)).congr (e := -3) rfl
      (fun g _ => congrArg D.deg (by ring)) (by omega)
  exact ⟨Θ, h, t, Core.Right.fine_of_reg _ reg.mono (by simp), this reg⟩

end Arakelov.Theta.Exist
