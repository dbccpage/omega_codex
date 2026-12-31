import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Crystalline.Blocks.Rank
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Crystalline.Blocks.Image
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Crystalline.LocalCohomology.Basis
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.BoundaryRing.TateBall
open Filter Topology
noncomputable section
set_option linter.unusedSectionVars false
namespace ArtinSoluble.L.Crys.CrystallineBlocks
open Blk Chars
variable {p : ℕ} [Fact p.Prime] {C A ν : Type} [NormedField C] [NormedAlgebra ℚ_[p] C] [NormedAlgebra (PadicAlgCl p) C]
  [IsUltrametricDist C] [CompleteSpace C] [IsAlgClosed C] [NormedCommRing A] [NormedAlgebra C A] [IsJet C A]
  [Fintype ν] [DecidableEq ν] {S : Site p C A ν}
  [NormedAlgebra (PadicAlgCl p) A] [IsScalarTower (PadicAlgCl p) C A] [NormOneClass A] [IsUltrametricDist A] [CompleteSpace A]
  (F : S.Frames) {χ χ₀ : S.X} {b : S.β} {P : BallNeighbourhood χ₀}

variable (p) in
theorem exists_compact {R : Type} [NormedAddCommGroup R] [IsUltrametricDist R] [CompleteSpace R] [NormedSpace (PadicAlgCl p) R] {s : Set R}
    (h : IsCompact s) : IsCompact (closure (AddSubgroup.closure s : Set R)) := by
  refine (Metric.totallyBounded_of_finite_discretization fun ε pos => ?_).closure.isCompact_of_isClosed isClosed_closure
  let N := IsUltrametricDist.ball_openAddSubgroup R pos
  have := QuotientAddGroup.discreteTopology (N := N.1) N.isOpen
  have f := FoxCalculus₃.finite_closure (h.image (f := QuotientAddGroup.mk' N.1) QuotientAddGroup.continuous_mk).finite_of_discrete (by
    rintro _ ⟨x, -, rfl⟩
    have := (tendsto_pow_atTop_nhds_zero_of_norm_lt_one (Pow.norm_p p (PadicAlgCl p) ▸ Pow.inv_p_lt p)).smul_const x
    simp only [zero_smul, ← Nat.cast_pow, Nat.cast_smul_eq_nsmul] at this
    exact FoxCalculus₃.finOrder (p := p) ((this.eventually_mem N.mem_nhds_zero).mono fun _ => (QuotientAddGroup.eq_zero_iff _).2))
  rw [← AddMonoidHom.map_closure] at f
  refine ⟨_, f.fintype, fun x => ⟨_, x.1, x.2, rfl⟩, fun x y e => ?_⟩
  rw [dist_eq_norm, ← mem_ball_zero_iff]
  exact (QuotientAddGroup.eq_iff_sub_mem (N := N.1)).1 (congrArg Subtype.val e)

open Site.Loc in
theorem exists_sec {Z w} (h : P.Sec Z w) (le : ∀ χ, Z χ ≤ S.Z b χ) : ∃ f : S.X → C, Approx P.U f ∧ f χ₀ ≠ 0 ∧ (∀ χ ∈ P.U, f χ • w χ ∈ Z χ) ∧
    IsSec (monomials S.G C) P.U fun χ => S.cls b χ (f χ • w χ) := by
  obtain ⟨D⟩ := pres S b.1
  obtain ⟨f, a, ne, mem, ap⟩ : ∃ f : S.X → C, Approx P.U f ∧ f χ₀ ≠ 0 ∧ (∀ χ ∈ P.U, f χ • w χ ∈ Z χ) ∧ ∀ i, Approx P.U fun χ => f χ • w χ (D.x i) := by
    choose f a ne ap using fun i => h.1 (D.x i)
    obtain ⟨g, c, g0, mem⟩ := h.2
    have pr s := c.mul P.aff (UnifLim.prod P.aff.unif s fun i _ => (a i).unif).approx
    refine ⟨_, pr .univ, mul_ne_zero g0 (Finset.prod_ne_zero_iff.2 fun i _ => ne i), fun χ m => ?_, fun i =>
      ((pr (.erase .univ i)).smul P.aff (ap i)).congr fun χ _ => by rw [smul_smul, mul_assoc, Finset.prod_erase_mul _ _ (by simp)]⟩
    by_cases z : g χ = 0
    exacts [by simp [z], Submodule.smul_of_tower_mem _ _ (mem χ m z)]
  refine ⟨f, a, ne, mem, ?_⟩
  replace mem χ m := le χ (mem χ m)
  obtain ⟨R⟩ := Fn.nonempty p A P.aff.unif ⟨_, P.mem⟩
  obtain ⟨r, e, u⟩ := exists_univ R P.aff b
  choose y hy using fun i => R.surj (ap i).unif
  obtain ⟨N, cpt, int⟩ : ∃ N : Set R.R, IsCompact N ∧ ∀ μ : FoxCalculus₃.Meas p C (S.H b.1), ∃ d ∈ N, ∀ χ ∈ P.U, R.ev χ d = μ.int (Site.Loc.tw b χ) := by
    have c := exists_compact p (isCompact_range (Units.continuous_val.comp (map_continuous r)))
    refine ⟨_, c, fun μ => ?_⟩
    obtain ⟨d, m, t⟩ := c.ultrafilter_le_nhds' (μ.U.map (FoxCalculus₃.pair · fun g => (r g : R.R))) (Ultrafilter.mem_map.2 <| univ_mem' fun a =>
      subset_closure (AddSubgroup.sum_mem _ fun g _ => zsmul_mem (AddSubgroup.subset_closure (Set.mem_range_self g)) _))
    refine ⟨d, m, fun χ m => tendsto_nhds_unique ?_ (μ.tendsto (isChar_tw b χ).cont)⟩
    exact (((R.continuous χ).tendsto d).comp t).congr fun a => by simp only [Function.comp, FoxCalculus₃.pair, map_sum, map_zsmul, e _ χ m]; rfl
  choose d dN hd using fun g i => int (D.u g i)
  have q g χ (m : χ ∈ P.U) : R.ev χ (∑ i, d g i * y i) = (f χ • w χ) g := by
    simp only [map_sum, map_mul, hd _ _ χ m, hy _ χ m]; exact (D.fox_dotProduct_of_cocycle (isChar_tw b χ) ⟨(mem χ m).1, (mem χ m).2.2⟩).2 g
  have i : IsGal (onUnits r) (r ·) := ⟨r, fun _ => rfl, rfl⟩
  suffices z : (fun g => ∑ i, d g i * y i) ∈ coc (S.base b.1) (r · : _ → R.R) from
    u.isSec (i.cls _ ⟨_, z⟩) fun χ m => (i.map_cls _ _).trans (congrArg _ (funext₂ fun g _ => q g χ m))
  refine ⟨continuous_iff_ultrafilter.2 fun g U le => ?_, R.ext fun χ m => by rw [q _ χ m, (mem χ m).2.1, map_zero],
    fun g k => R.ext fun χ m => by simp only [map_add, map_mul, q _ χ m, e _ χ m]; exact (mem χ m).2.2 g k⟩
  choose l _ t using fun i => cpt.ultrafilter_le_nhds' (U.map (d · i)) (Ultrafilter.mem_map.2 <| univ_mem' (dN · i))
  have t : Tendsto (fun g => ∑ i, d g i * y i) U _ := tendsto_finsetSum _ fun i _ => Tendsto.mul_const (y i) (t i)
  rwa [R.ext (r := ∑ i, d g i * y i) fun χ m => (q g χ m).trans
    (tendsto_nhds_unique (((mem χ m).1.tendsto g).mono_left le) ((((R.continuous χ).tendsto _).comp t).congr (q · χ m)))]

theorem dvd_of_zeros {X B : Type} [CommRing B] [Algebra C B] {e : X → B →ₐ[C] C} (h : TateAlg.Good e) {g : B} (sq : Squarefree g) (f : B)
    (z : ∀ x, e x g = 0 → e x f = 0) : g ∣ f := have := h.domain; have := h.ufd; (h.dvd_pow z).elim (sq.isRadical · _)

theorem reduced (R : Fn p A (monomials S.G C) P.U) {t : R.R} {u σ} (k : C) (e : ∀ χ ∈ P.U, R.ev χ t = algebraMap C A (S.w u σ χ + k)) :
    IsRegular t ∧ ∀ a, (∀ χ : P.U, R.ev χ t = 0 → R.ev χ a = 0) → t ∣ a := by
  have : Tate.IsRad C P.r := ⟨P.pos, P.lt, P.rat⟩
  obtain ⟨c, hc⟩ : ∃ c, ∀ χ, S.w u σ χ = logForm c χ := let ⟨c, _, h⟩ := exists_logForm_wt C univ_mem σ; ⟨_, fun χ => (h _).trans (logForm_comp ..)⟩
  obtain ⟨T, sq, hT⟩ : ∃ T : tateAlg P.U, Squarefree T ∧ ∀ (χ : P.U) a, R.ev χ t * a = Tate.pt χ T • a :=
    ⟨_, Tate.squarefree_form (c := c) (η := S.eps) (by simp [← hc, Site.w_eps]) (-k), fun χ a => by
      rw [Tate.pt_form, e _ χ.2, hc, sub_neg_eq_add, Algebra.smul_def]⟩
  have B := Module.finBasis C A
  obtain ⟨co, hco⟩ : ∃ co : R.R → _ → tateAlg P.U, ∀ a i χ, Tate.pt χ (co a i) = B.repr (R.ev χ a) i :=
    ⟨fun a i => Tate.res ((R.hol a).map ⟨_, S.continuous_linear (B.coord i)⟩).approx, fun _ _ _ => rfl⟩
  have good := Tate.good S.G C P.r
  have := good.domain
  refine ⟨isRegular_iff_mem_nonZeroDivisors.2 (mem_nonZeroDivisors_iff_left.2 fun a z => R.ext fun χ m => B.ext_elem fun i => ?_), fun a z => ?_⟩
  · have : T * co a i = 0 := Subtype.ext <| funext fun χ => show Tate.pt χ T * Tate.pt χ (co a i) = 0 by
      simpa [hT, hco] using congrArg (fun x => B.repr (R.ev χ x) i) z
    rw [← hco a i ⟨χ, m⟩, (mul_eq_zero.1 this).resolve_left sq.ne_zero]; simp
  have this i : ∃ (q : S.X → C) (h : Approx P.U q), co a i = T * Tate.res h := by
    obtain ⟨q, h⟩ := dvd_of_zeros good sq (co a i) fun χ k => by rw [hco, z χ (by simpa [k] using hT χ 1)]; simp
    obtain ⟨q, a, rfl⟩ := Tate.exists_res P.aff q
    exact ⟨q, a, h⟩
  choose q hq eq using this
  obtain ⟨r, hr⟩ := R.surj (UnifLim.sum .univ fun i _ => ((hq i).smul P.aff (.const (B i))).unif)
  refine ⟨r, R.ext fun χ m => ?_⟩
  rw [map_mul, hT ⟨χ, m⟩, hr χ m, Finset.smul_sum, ← B.sum_repr (R.ev χ a)]
  exact Finset.sum_congr rfl fun i _ => by rw [← hco a i ⟨χ, m⟩, eq, smul_smul]; rfl

theorem off_of_unit (h : ∀ j : ℤ, IsUnit ((S.gal b χ primeUnit₂ : A) - algebraMap (PadicAlgCl p) A (p ^ j))) {k η} (e : Shift k η (S.gal b χ)) : Off η :=
  off_of fun _ t _ _ => by_contra fun n => (isUnit_iff C).1 (h _) <| (map_sub ..).trans <| sub_eq_zero.2 <| (collide e t n).2.trans <|
    ((lin_r p C A _).trans (by rw [map_zpow₀, map_natCast])).symm

theorem exists_isSec (cl : χ₀ ∈ S.clean) (h : S.Flat b χ₀ ∨ ∀ {k η}, Shift k η (S.gal b χ₀) → Off η) {w} (k : P.Sec (F.blocks.hi b) w) :
    ∃ (f : S.X → C) (s : ∀ χ, S.Block b χ), Approx P.U f ∧ f χ₀ ≠ 0 ∧ IsSec (monomials S.G C) P.U s ∧
      ∀ᶠ χ in P.ballZariskiNhds, (F.F b.1).shift (S.shift b χ) (s χ) = S.cls b χ (f χ • w χ) := by
  have := isLocalRing C A
  obtain ⟨f, a, ne, mem, sec⟩ := exists_sec k (F.blocks.hi_le b)
  obtain ⟨R⟩ := Fn.nonempty p A P.aff.unif ⟨_, P.mem⟩
  obtain ⟨η, u⟩ : ∃ η, R.IsUniversalCharacter₂ η (S.gal b) := let ⟨_, _, u⟩ := exists_univ R P.aff b; ⟨_, u⟩
  obtain ⟨c, hc⟩ := u.exists_cls sec
  obtain ⟨g, un, im⟩ : ∃ g, IsUnit (R.ev χ₀ g) ∧ g • c ∈ img (F.F b.1) η (S.gap b) := by
    rcases h with h | h
    · exact ⟨_, map_wtPoly (u _ P.mem) (R.lin _) _ ▸ isUnit_wtPoly h, (F.F b.1).exists_shift_eq S.odd (up _ _) c⟩
    obtain ⟨N, nil⟩ := exists_nil C A
    refine img_of_points _ S.odd (fun χ : P.U => u χ χ.2) (R.lin ·) (x₀ := ⟨_, P.mem⟩) (fun a => (ne_or_eq _ _).imp (isUnit_iff C).2 (nil a)) h
      (fun σ i => reduced R (σ := σ) (S.wt b (side σ) + i) fun χ m => by simp [← (u χ m).wt_eq (R.lin χ), wt_gal, add_assoc]) fun ⟨χ, m⟩ => ?_
    obtain ⟨z, x, e⟩ : f χ • w χ ∈ ((img (F.F b.1) _ (S.gap b)).comap (cohomologyClassLinearMap b χ)).map (S.Z b χ).subtype :=
      Submodule.span_le.2 (by exact fun w k => ⟨⟨w, k.1⟩, (mem_img _ (S.shift b χ)).2 k.2, rfl⟩) (mem χ m)
    rw [hc χ m, ← e]; exact x
  obtain ⟨d, v, hd, hv, d0, e⟩ := exists_adj P.aff (R.hol g).approx
  obtain ⟨v, hv⟩ := R.surj hv.unif
  obtain ⟨η', sh⟩ := BlockBundleRank.exists_up η (S.gap b)
  have u' : R.IsUniversalCharacter₂ η' (twist (S.δ b) (onUnits (S.π b.1))) := fun χ m => ⟨R.isHom χ, fun x => by rw [sh, S.shift, map_mul, R.lin, (u χ m).eq]⟩
  obtain ⟨x, hx⟩ := (mem_img _ sh).1 (Submodule.smul_mem _ v im)
  obtain ⟨s, hs, q⟩ := u'.exists_sec x
  refine ⟨_, s, hd.mul P.aff a, mul_ne_zero (d0 _ un) ne, hs, (eventually_mem P).mono fun χ m => ?_⟩
  rw [← q χ m, ← Frame.map_shift _ (u χ m) _ (R.lin χ) sh, hx, smul_smul, LinearMap.map_smulₛₗ, map_mul, hv χ m, e, hc χ m,
    ← CrystallineBlocks.cls_smul (F.blocks.hi_le _ _ (mem χ m)), algebraMap_smul, smul_smul]

end ArtinSoluble.L.Crys.CrystallineBlocks
