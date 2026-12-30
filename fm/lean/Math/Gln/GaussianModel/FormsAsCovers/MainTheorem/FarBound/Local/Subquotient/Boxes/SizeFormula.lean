import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Local.Subquotient.Boxes.BundleDegrees
import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Local.Subquotient.Boxes.Majorant.Flat
import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.TorsionSheavesShort.BundleVolumes
import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.TorsionSheavesShort.Tilts.CornerTilt

noncomputable section
namespace FormsAsCovers.Summit.Far.Seeded.Stands
open Filter Main Joint
open Grand.Limit (Divisors IsConvex majorant)
open Boxes (isConvex_add₂ isConvex_smul isConvex_nsmul isConvex_congr)
open Diagonal (IsLarge)

variable {G : Given} {C : Choices G} {P P₀ α ι J : Type} [Divisors P] [Divisors P₀] [Nonempty P₀] [Fintype α] [Fintype ι] [DecidableEq ι] {d d₀ N : ℕ} [NeZero d] [NeZero d₀]
  {X : Summit.Model P d} {X₀ : Summit.Model P₀ d₀} {turn : (α → Cover.Model.Special G.n) → P → P} {c} {R : Seeded C.o ι C.𝓖 X X₀ turn c} {A : C.chained.counted.Atlas}
  {small : C.target.square.full.source.Small} (S : R.Stands A small) {H : (convex P).Convex} {f : C.chained.Place → ℝ} (Y : ℕ → Boxes.Cross (Wild.Base.surface S.upon.base ⊤) f)

theorem pull_mem {D} (cv : IsConvex D) (pos : 0 ≤ D) : (S.link ⊤).pull D ∈ R.map.base.cone := R.mem_cone.2 ⟨S.comes cv, (map_zero _).ge.trans ((S.link ⊤).mono pos)⟩

theorem exists_ample {D : ℕ → _} (cv : ∀ j, IsConvex (D j)) (D0 : ∀ j, 0 ≤ D j) : ∃ B ∈ R.map.base.cone, ∀ j, ∃ ν > (0 : ℝ), B - ν • (S.link ⊤).pull (D j) ∈ R.map.base.cone := by
  choose M M0 le using fun j => (cv j).isDivisor.exists_le
  have pos j : 0 < (1 / 2 : ℝ) ^ j / M j := div_pos (by positivity) (M0 j)
  have size j p : ‖(1 / 2) ^ j / M j * D j p‖ ≤ (1 / 2) ^ j * majorant p := by
    have := M0 j; grw [norm_mul, Real.norm_of_nonneg (pos j).le, Real.norm_eq_abs, le]; exact le_of_eq (by field_simp)
  have mem (o : Option ℕ) := S.pull_mem (IsConvex.tsum (f := fun j p => if some j = o then 0 else (1 / 2) ^ j / M j * D j p)
    (fun j => by split; exacts [.zero, (cv j).const_mul (pos j).le])
    (fun j p => by beta_reduce; split; exacts [norm_zero.trans_le ((norm_nonneg _).trans (size j p)), size j p]) summable_geometric_two)
    fun p => tsum_nonneg fun j => ite_nonneg le_rfl (mul_nonneg (pos j).le (D0 j p))
  refine ⟨_, mem none, fun j => ⟨_, pos j, ?_⟩⟩
  rw [← map_smul, ← map_sub]
  convert mem (some j) using 2; ext p
  simp only [Pi.sub_apply, reduceCtorEq, ite_false, Option.some.injEq]
  exact sub_eq_of_eq_add' (((summable_geometric_two.mul_right _).of_norm_bounded (size · p)).tsum_eq_add_tsum_ite j)

theorem exists_first (mul : R.along.Multiplies) (large : IsLarge H.1) {H₀} (eq : H₀.1 = H.1 ∘ R.along.lines.zero) (fits : R.along.lines.Fits H₀ H) :
    ∃ B, ∃ θ > (0 : ℝ), X₀.IsBig B ∧ Subquotient₃.Stage.IsLower (θ • R.along.up B 1) H.1 := by
  have B0 : 0 ≤ H₀.1 := eq ▸ fun _ => large.nonneg _
  obtain ⟨a, a0, vol⟩ := mul 1 one_pos
  obtain ⟨cv, vol⟩ := vol H₀.2
  have sum : R.along.up H₀.1 1 = H₀.1 ∘ R.along.fst + ∑ e, Line.pole R.along.υ e := funext fun p => congrArg (H₀.1 _ + ·) <| by
    rw [one_smul, Finset.sum_apply, Fintype.sum_prod_type]; exact Finset.sum_congr rfl fun i _ => by simp [Line.pole]; try grind
  obtain ⟨K, K1, slope⟩ := ((eventually_ge_atTop 1).and (eventually_all.2 fun e => eventually_ge_atTop (R.along.lines.slope H.1 e))).exists
  have top : H.1 ≤ K • R.along.up H₀.1 1 := (R.along.lines.le_prod H.2).trans <| by
    rw [sum, smul_add, Finset.smul_sum]
    exact add_le_add (fun p => (congrFun eq _).ge.trans (le_mul_of_one_le_left (B0 _) K1)) (Finset.sum_le_sum fun e _ => smul_le_smul_of_nonneg_right (slope e) fun _ => by simp [Line.pole])
  obtain ⟨x, -, less⟩ : R.along.up H₀.1 1 ∈ Deg H := sum ▸ add_mem fits.fst (sum_mem fun e _ => fits.mem e)
  obtain ⟨t, t0, more, below⟩ := ((eventually_gt_atTop 0).and ((eventually_ge_atTop x).and (large.eventually_le cv))).exists
  have big {u k} (p : 0 < k) (l : H.1 ≤ (k : ℝ) • u) : IsLarge u := let ⟨y, y0, h⟩ := large; ⟨_, mul_pos y0 p, h.trans ((smul_le_smul_of_nonneg_left l y0.le).trans (mul_smul ..).ge)⟩
  refine ⟨H₀.1, (2 * t)⁻¹, by positivity, ⟨H₀.2, B0, pos_of_mul_pos_right (((big (k := K) (by positivity) top).isBig (X := X) cv le_rfl).pos.trans_eq vol) a0.le⟩,
    ⟨isConvex_smul cv _, big (k := K * (2 * t)) (by positivity) (top.trans_eq (by match_scalars; field_simp))⟩,
    isConvex_congr (isConvex_smul (isConvex_add₂ (show IsConvex (x • H.1 - _) from less) (isConvex_smul H.2 (2 * t - x) (by linarith))) (2 * t)⁻¹) (by match_scalars <;> field_simp; ring), big two_pos fun p => ?_⟩
  have := (inv_mul_le_iff₀ t0).2 (show R.along.up H₀.1 1 p ≤ t * H.1 p from below p)
  simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul, mul_inv]; linarith

set_option maxHeartbeats 1600000 in
theorem exists_designs {Z V F U : P → ℝ} {D b} {g : J → P → ℝ} {h : Short.IsApt R.toFooted H.1 Z V D N b g} (mul : R.along.Multiplies)
    {H₀} (eq : H₀.1 = H.1 ∘ R.along.lines.zero) (fits : R.along.lines.Fits H₀ H) (mem : F ∈ R.map.base.cone) (flat : ∃ A, Boxes.Flattens A ∧ ∀ j, A ≤ (Y j).A)
    (ample : ∀ j, ∃ ν > (0 : ℝ), IsConvex (Z - ν • (S.link ⊤).pull (Y j).A)) {e} (inside : ∃ c : ℝ, ∀ j, g e ≤ c • (S.link ⊤).pull ((Y j).U ⊓ (Y j).z)) (o : ℕ)
    {W} {E : Short.Sequence X _ _ _ _ W} {k B a β m η size ω} (T : h.TestCoverData E k B a β m η size ω) (slow : IsConvex U ∧ 0 ≤ U) :
    ∃ st : Subquotient₃.Stage J R.map.base H.1 atTop T.L (T.lattices U) fun i => (o : ℝ) • (T.scales.E i).1 + (4 ^ E.n i : ℝ) • F, (IsConvex (st.β - Z) ∧ IsConvex (st.β - st.κ - Z)) ∧
      ∀ (α : Type) [Fintype α] [DecidableEq α], ∀ t > 0, ∀ a ≥ 0, ∃ (D₀ : _) (c area : ℝ) (D : ∀ j, Boxes.Design (Subquotient₃.Block α) D₀ (S.link ⊤) (Y j)), ∀ j, st.Suits t a c area (D j) := by
  have dim := S.dim
  obtain ⟨B, θ, θ0, big, lower⟩ := exists_first mul h.large eq fits
  have cZ := R.map.base.convex h.mem; have cF := R.map.base.convex mem; have less := R.map.base.convex (h.base e).2.1; have d1 : (1 : ℝ) ≤ d := Nat.one_le_cast.2 (NeZero.pos d)
  have o0 := o.cast_nonneg (α := ℝ); have rest := isConvex_add₂ (isConvex_smul cZ (3 * d - 1 + o) (by linarith)) cF
  refine ⟨(T.stage dim slow o mem e).lower _ lower, ⟨isConvex_congr (isConvex_add₂ rest cZ) (by dsimp only; module), isConvex_congr (isConvex_add₂ rest less) (by dsimp only; module)⟩, fun α _ _ t t0 a a0 => ?_⟩
  obtain ⟨_, ⟨G, plus, minus, top⟩, poles⟩ := flat
  have below {u} (m : R.Comes u) : ∃ M : ℕ, u ≤ M • R.size := let ⟨M, l⟩ := m.exists_le
    ⟨⌈M⌉₊, l.trans ((smul_le_smul_of_nonneg_right (Nat.le_ceil M) R.size_nonneg).trans_eq (Nat.cast_smul_eq_nsmul ..))⟩
  obtain ⟨M, bound⟩ := below (R.mem_cone.1 (add_mem (nsmul_mem h.mem (3 * d + 1 + o)) mem)).1
  have pos {D} (p : 0 ≤ D) : 0 ≤ (S.link ⊤).pull D := (map_zero _).ge.trans ((S.link ⊤).mono p)
  have g0 := h.thin.1.trans (h.base e).1.1
  have up A K p : R.along.up A K p = A (R.along.fst p) + K * ∑ i, |R.along.υ i p| := rfl
  have size : R.size = (S.link ⊤).pull majorant + R.along.up 0 1 := funext fun p => (S.size p).trans (congrArg (_ + ·) (by simp [up]))
  have room j {m : ℝ} (l : 2 ≤ m) : Boxes.Room (m • Z + F) (g e) ((S.link ⊤).pull (Y j).A) := by
    obtain ⟨⟨ν, ν0, ample⟩, c, inside⟩ := And.intro (ample j) inside
    refine Subquotient₃.Stage.room_of ⟨cZ, cF, (S.link ⊤).convex (Y j).mem⟩ less ν0 ample (funext fun p => ?_) l
    have zero := congrArg (S.link ⊤).pull (Y j).apart
    rw [Boxes.Link.inf, map_zero] at zero
    obtain ⟨z, -⟩ | ⟨z, -⟩ := min_eq_iff.1 (congrFun zero p)
    exacts [(min_eq_left (z.trans_le (g0 p))).trans z, (min_le_of_right_le ((inside j p).trans_eq (mul_eq_zero_of_right _ z))).antisymm (le_min (pos (Y j).nonneg p) (g0 p))]
  refine Subquotient₃.Stage.exists_designs _ (S.link ⊤) Y (E := M • R.along.up 0 1) (G := M • G) (div_nonneg a0 t0.le) ⟨h.nef, h.large.nonneg⟩
    (lower.rest.2.imp fun c k => ⟨k.1, k.2.trans (smul_le_smul_of_nonneg_left (le_add_of_nonneg_left (T.stage dim slow o mem e).slow.2) k.1.le)⟩)
    ⟨isConvex_nsmul ((mul 1 one_pos).choose_spec.2 .zero).1 M, nsmul_nonneg (fun p => by rw [up]; dsimp; positivity) M⟩ ⟨isConvex_nsmul plus M, smul_neg M G ▸ isConvex_nsmul minus M⟩
    ⟨_, A.model.isBig_first.1, (div_pos_iff_of_pos_right two_pos).1 (A.model.isBig_first.3.trans_eq (Wild.Base.volume_eq _))⟩ (fun x x0 => ?_)
    ⟨g0, (h.base e).1.2.trans (le_add_of_le_of_nonneg (le_self_nsmul (R.mem_cone.1 h.mem).2 (by omega)) (R.mem_cone.1 mem).2)⟩ (fun D cv => ?_)
    (fun j => ⟨M, bound.trans (by grw [size, (S.link ⊤).mono (top.trans (add_le_add le_rfl (poles j))), map_add, map_nsmul]; exact le_of_eq (by module))⟩) inside
    fun j => ⟨by convert room j (m := 3 * d + 1 + o) (by linarith) using 1; dsimp only; module, fun i => by
      convert (room j (m := 2 * d + o) (by linarith)).scale slow.1 (Nat.one_le_pow' (E.n i) 3) using 1
      change (o : ℝ) • (4 ^ E.n i : ℝ) • Z + _ + (U + _) = _; module⟩
  · obtain ⟨D₀, fits⟩ := S.exists_fits ⊤ mul fun k => big.smul (mul_pos (x0 k) θ0)
    refine ⟨D₀, fun n k => ?_⟩
    convert fits k (x k * θ + n * M) (by have := x0 k; positivity) using 6
    ext p; simp [up]; ring
  obtain ⟨⟨n, l⟩, k, cofinal⟩ := And.intro (below (S.comes cv)) ((T.stage dim slow o mem e).axial.2 ⟨_, R.mem_cone.2 ⟨R.comes_size, R.size_nonneg⟩⟩)
  exact ⟨(M + n) * k, (add_le_add (nsmul_le_nsmul_right ((le_add_of_nonneg_left (pos fun p => (Divisors.majorant_pos p).le)).trans size.ge) M) l).trans
    ((add_smul ..).ge.trans ((nsmul_le_nsmul_right cofinal _).trans (mul_smul ..).ge))⟩

set_option maxHeartbeats 1200000 in
theorem exists_mem_base_cone_of_core_le {w : Fibres.FactorWithLines C.pr C.total X} {R : Seeded C.o ι C.𝓖 X X₀ turn fun p => (C.pr (w.σ p)).det} (S : R.Stands A small)
    (Y : ℕ → Boxes.Cross (Wild.Base.surface S.upon.base ⊤) f) (mul : R.along.Multiplies) [Countable J] (φ : J → S.blank.Ω) (flat : ∃ A, Boxes.Flattens A ∧ ∀ j, A ≤ (Y j).A)
    {core : P → ℝ} (inside : ∀ j, core ≤ (S.link ⊤).pull ((Y j).U ⊓ (Y j).z)) : ∃ B ∈ R.map.base.cone,
      (∀ i, letI D := -S.blank.ord (φ i) ⊔ 0; D ∈ R.map.base.cone ∧ ∃ ν > (0 : ℝ), B - ν • D ∈ R.map.base.cone) ∧
      ∀ ⦃H Z V D N b F⦄ ⦃t : ℝ⦄ ⦃g⦄ (_ : Line.Levels R.along.lines (Short.polarisationWithoutLines R H) H) (u : Short.Counts ι d d₀) k (h : Short.IsApt R.toFooted H.1 Z V D N b g),
        g true = t • core⁺ → 0 ≤ t → (∃ ν > (0 : ℝ), Z - ν • B ∈ R.map.base.cone) → F ∈ R.map.base.cone → Short.IsDesigned u k Y h F := by
  let D : ℕ ⊕ J → _ := Sum.elim (Y · |>.A) fun i => -(torusOf A).ord (φ i) ⊔ 0
  have cv : ∀ j, IsConvex (D j) := Sum.rec (Y · |>.mem) fun i => Divisors.sup_mem (S.blank_orders (φ i)).1 IsConvex.zero
  have D0 : ∀ j, 0 ≤ D j := Sum.rec (Y · |>.nonneg) fun _ => le_sup_right
  obtain ⟨e, onto⟩ := exists_surjective_nat (ℕ ⊕ J)
  obtain ⟨B, mem, all⟩ := S.exists_ample (cv <| e ·) (D0 <| e ·)
  replace all j : ∃ ν > (0 : ℝ), B - ν • (S.link ⊤).pull (D j) ∈ R.map.base.cone := by obtain ⟨j, rfl⟩ := onto j; exact all j
  have same i : -S.blank.ord (φ i) ⊔ 0 = (S.link ⊤).pull (D (.inr i)) :=
    (((S.link ⊤).sup ..).trans (congrArg₂ _ ((map_neg ..).trans (congrArg _ (S.blank_ord ⊤ (φ i)).symm)) (map_zero _))).symm
  refine ⟨B, mem, fun i => by rw [same]; exact ⟨S.pull_mem (cv (.inr i)) (D0 _), all (.inr i)⟩, fun H Z V _ N b F t g L u k h eq t0 ⟨ν, ν0, big⟩ corner _ _ _ _ _ _ _ _ _ T _ slow =>
    S.exists_designs Y mul rfl L.fits corner flat (fun j => ?_) (e := true) ⟨t, fun j => eq ▸ smul_le_smul_of_nonneg_left
      (sup_le (inside j) ((map_zero _).ge.trans ((S.link ⊤).mono (le_inf (Y j).U_nonneg (Y j).z_nonneg)))) t0⟩ u.o T slow⟩
  obtain ⟨x, x0, l⟩ := all (.inl j)
  exact ⟨_, mul_pos ν0 x0, isConvex_congr (isConvex_add₂ (R.map.base.convex big) (isConvex_smul (R.map.base.convex l) ν)) (by dsimp only [D, Sum.elim_inl]; module)⟩

theorem σ_eq [C.HasGrids] {K : Kernels C small} (B : Bases A K) : ((∀ a, B.shortWing.σ ∘ K.shortWing.along.fst = (C.shortWing a).σ) ∧ ∀ a, B.singleFactorScalars.σ ∘ K.doubleLineProduct.along.fst = (C.oneFactorWithLines a).σ) ∧
    (∀ a, B.shortWings.σ ∘ K.shortWings.along.fst = (C.shortWings a).σ) ∧ ∀ a, B.wings.σ ∘ K.wings.along.fst = (C.wings a).σ := ⟨⟨fun _ => rfl, fun _ => rfl⟩, fun _ => rfl, fun _ => rfl⟩

theorem size_eq {σ} (e : S.σ ∘ R.along.fst = σ) (p) : R.size p = (C.T.tameBase C.target.square.full).size (σ p) + ∑ i, |R.along.υ i p| :=
  e ▸ (S.size p).trans (congrArg (· + _) (congrFun (Counted.Base.descends_size (B := C.chained)).pull_eq _))

end FormsAsCovers.Summit.Far.Seeded.Stands
