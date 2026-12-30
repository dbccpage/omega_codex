import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.MeasureTheory.HullPoints.Statement
import Gln.AbelianVarieties.PadicPeriodBound.JetModuleSystems.ModuleSystems.AllLaws

open Filter Topology Matrix Fintype
open scoped NNReal Kronecker
noncomputable section
namespace TranscendenceDegreeOne.E
open AbcFoundations HCone Hadamard HeightLimitLattices HeightLimitLattices.Gr FiniteLengthSystem PP PeriodBoundConeSystems Classical JetModuleSystems
open HadamardCones (IsometryFamily IsClosedConvex closedConvex_setOf_le_inner₂)
variable {b : Base} {R G : ℕ → Type} [∀ j, CommRing (R j)] [∀ j, Group (G j)] {S : UltrafilterModuleSystem b R G} {ι ν : ExponentialSizeIndexSets b} {x : S.X (ι.mul ν)} {y : (∀ j, ν.ι j) → S.X ι}
theorem most_eq {f : ∀ j, ν.ι j → ℝ} (u : IsUniformlyIntegrableFamily f) (t : ν.Lil fun j => ∑ q, f j q) {a : (∀ j, ν.ι j) → ℝ}
    (k : ∀ᶠ q in most ν, Tendsto (fun j => f j (q j)) b.U (𝓝 (a q)) ∧ 0 ≤ a q) : ∀ᶠ q in most ν, a q = 0 := by
  have z : ν.Lil fun j => ∑ q, (|f j q| - f j q) := ExponentialSizeIndexSets.Lil.iff.2 fun ε e => by
    obtain ⟨d, z, s⟩ := (u.of_le (f := fun j q => |f j q| - f j q) u 1 (.of_forall fun j q => by simpa using abs_sub |f j q| (f j q))).ev
      (k.mono fun q a => ((a.1.abs.sub a.1).eventually_lt_const (by simpa [abs_of_nonneg a.2] using half_pos e)).mono fun _ => le_of_lt) (c := ε / 2)
    refine (ExponentialSizeIndexSets.Lil.iff.1 z _ (half_pos e)).mono fun j a => ?_
    rw [abs_of_nonneg (Finset.sum_nonneg fun q _ => sub_nonneg.2 (le_abs_self _))]
    linarith [s j, le_abs_self (d j)]
  filter_upwards [k, most_zero (f := fun j q => |f j q|) (fun _ _ => abs_nonneg _) ((z.add t).congr fun j => by simp)] with q k t
  exact abs_eq_zero.1 (tendsto_nhds_unique k.1.abs t)
theorem pieces_renaming (p : S.IsDirectSumOfPieces x y) (g) : S.IsDirectSumOfPieces (S.ren g x) fun q => S.ren g (y q) :=
  p.map (fun j _ => S.rnV ι j (g j)) (um (S.U _) (S.U _) fun j => S.rnV _ j (g j)) fun u => (ultraproductMap_class _ _ _ _).trans
    (congrArg (S.U _).cls (funext fun j => S.ext' (by simp only [S.e_rn, S.e_pi', Hom.app_pi])))
theorem closedConvex_setOf_blocks_mem {T : (∀ j, ν.ι j) → Set (S.X ι)} (t : ∀ q, IsClosedConvex (T q)) : IsClosedConvex {x | ∃ y, S.IsDirectSumOfPieces x y ∧ ∀ᶠ q in most ν, y q ∈ T q} := by
  have i : ∀ j, Function.Injective fun q : ν.ι j => (equivFin _ q : ℕ) := fun j _ _ e => (equivFin _).injective (Fin.ext e)
  have P := piecesStatement_holds _ _ _ S
  refine ⟨isClosed_of_closure_subset fun x m => ?_, ?_⟩
  · choose u hu d using fun n : ℕ => Metric.mem_closure_iff.1 m ((1 / 2) ^ n) (by positivity)
    choose v p h using hu
    obtain ⟨y, k⟩ := (UltrafilterModuleSystem.exists_pieces_iff_graded x _ i).2 (closure_minimal (fun _ a => (UltrafilterModuleSystem.exists_pieces_iff_graded _ _ i).1 ⟨_, a.choose_spec.1⟩)
      (isClosed_eq ((moduleSystemLawsStatement_holds _ _ _ S).gr_lip _ _).1.continuous continuous_id) m)
    choose f a _ c using fun n => P.dist _ _ _ _ k (p n)
    obtain ⟨F, F0, F1, F2⟩ := exists_dom (fun n j q => 4 ^ n * f n j q ^ 2) (fun _ _ _ => by positivity) fun n =>
      ((a n).eventually_lt_const (pow_lt_pow_left₀ (d n) dist_nonneg two_ne_zero)).mono fun j l => by
        rw [div_lt_iff₀ (ν.pos j), ← pow_mul, mul_comm n, pow_mul] at l
        rw [← Finset.mul_sum, ← le_div_iff₀' (by positivity), div_eq_inv_mul, ← inv_pow]
        exact l.le.trans_eq (by norm_num)
    refine ⟨y, k, ?_⟩
    filter_upwards [most_bdd 2 F0 F1, eventually_countable_forall.2 c, eventually_countable_forall.2 h] with q ⟨C, e⟩ c h
    refine (t q).1.mem_of_tendsto (b := atTop) (tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun _ => dist_nonneg) (g := fun n => √(C * (1 / 2) ^ n))
      (fun n => Real.le_sqrt_of_sq_le (dist_comm (y q) _ ▸ le_of_tendsto ((c n).pow 2) ((e.and (F2 n)).mono fun j l => ?_))) (by
        simpa using ((tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num) (by norm_num)).const_mul C).sqrt))) (.of_forall h)
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right ((l.2 _).trans l.1) (by positivity))
    rw [← mul_assoc, mul_right_comm, ← mul_pow, ← mul_pow]; norm_num
  · rintro x ⟨y, p, h⟩ x' ⟨y', p', h'⟩ s m
    refine ⟨fun q => geo (y q) (y' q) s, ?_, (h.and h').mono fun q a => (t q).2 _ a.1 _ a.2 s m⟩
    simp only [geo_eq_box _ _ m]
    exact (P.box _ _ _ _ 1 (P.box _ _ _ _ _ p p).2 (P.box _ _ _ _ _ p' p').2).1
theorem gr_blk {R G ι ν : Type} [CommRing R] [Group G] [Fintype ι] [Fintype ν] [DecidableEq ι] [DecidableEq ν] [Nonempty ι] {M : FiniteLengthSystem.{0} R} {α : FiniteLengthSystem.Act G M}
    {d : ν → ℕ} (i : d.Injective) {γ : G} {s s' : M.Sub (ι × ν)} (l : rnR α γ s ≤ s') (q : ν) :
    (rnR α γ (gradedTranslateSubmodule α (fun a => d a.2) 1 s)).map ((1 : Matrix ι ι R) ⊗ₖ single q q 1) ≤ gradedTranslateSubmodule α (fun a => d a.2) 1 s' := by
  have a := rn_grR (α := α) (d := fun a => d a.2) (ρ := 1) (S := s) γ 1
  have a' := rn_grR (α := α) (d := fun a => d a.2) (ρ := 1) (S := s) 1 γ
  simp only [α.one, Pi.one_apply, mul_one, one_mul] at a a'
  rw [a, ← a', show (1 : Matrix ι ι R) ⊗ₖ single q q 1 = pjR _ fun a => d a.2 = d q by
    ext ⟨a, c⟩ ⟨a', c'⟩
    simp only [pjR, kroneckerMap_apply, Matrix.one_apply, Matrix.single_apply, i.eq_iff, Prod.mk.injEq]
    grind]
  exact (map_projection_gradedTranslateSubmodule_le_piece _ _ _).trans ((gradedPiece_mono₂ l).trans ((α.one _ _).ge.trans (le_grR (ρ := 1) (Classical.arbitrary _, q))))
theorem pieces_fixed_of_fixed (p : S.IsDirectSumOfPieces x y) (Γ : ∀ j, Subgroup (G j)) (h : ∀ g : ∀ j, Γ j, S.ren (fun j => g j) x = x) :
    ∀ᶠ q in most ν, ∀ g : ∀ j, Γ j, S.ren (fun j => g j) (y q) = y q := by
  obtain ⟨d, i⟩ : ∃ d : ∀ j, ν.ι j → ℕ, ∀ j, (d j).Injective := ⟨fun j q => equivFin _ q, fun j _ _ e => (equivFin _).injective (Fin.ext e)⟩
  have L := moduleSystemLawsStatement_holds _ _ _ S
  have a := (mapsIntoStatement_holds _ _ _ S).stab (fun j => (Γ j).prod ⊥) x fun γ => by
    have e : (fun j => (γ j).1.2.1) = fun _ => 1 := funext fun j => congrArg Units.val (Subgroup.mem_bot.1 (γ j).2.2)
    rw [e, L.op_one]
    exact h fun j => ⟨_, (γ j).2.1⟩
  have g := (UltrafilterModuleSystem.exists_pieces_iff_graded x _ i).1 ⟨y, p⟩
  refine ((p.into (fun j _ => {r | r.1 ∈ Γ j ∧ r.2 = 1}) p).1 (UltrafilterModuleSystem.into_iff.2 fun c => ?_)).mono fun q a g =>
    (L.op_one _).symm.trans (a.eq (g := fun j => g j) (θ := fun _ => 1) (.of_forall fun j => ⟨(g j).2, rfl⟩) .one le_rfl)
  obtain ⟨s, s', e, e', r⟩ := (UltrafilterModuleSystem.into_iff.1 a c).eq
  have k := fun {s} e => S.gr_step (ι := ι.mul ν) (fun j a => d j a.2) 1 x (c := c) (s := s) e
  rw [g] at k
  refine ⟨_, _, (k e).le, (k e').ge, r.mono fun j r ⟨γ, t⟩ ⟨q, _, ⟨m, e⟩, e'⟩ => ?_⟩
  dsimp only at e e' ⊢
  rw [e', e, S.embed_graded_one_eq_gradedTranslateSubmodule, S.embed_graded_one_eq_gradedTranslateSubmodule]
  exact gr_blk (i j) ((Sub.map_one _).ge.trans (r (γ, 1) ⟨(γ, 1), ⟨m, rfl⟩, rfl⟩)) q
theorem blocks_of_fixed_points_and_means : BlocksOfFixedPointsAndMeans := fun b R G _ _ S ι ν x y p => ⟨pieces_fixed_of_fixed p, fun g a a' => by
  obtain ⟨z, k, h⟩ := IsometryFamily.average_mem_of_closedConvex (E := .of _ a) (closedConvex_setOf_blocks_mem (T := fun q => {z | ∀ m ∈ (IsometryFamily.of _ a').Fix, ip (y q) m ≤ ip z m}) fun q => .all fun m => .all fun _ => closedConvex_setOf_le_inner₂ _ _)
    (IsometryFamily.orb_le ⟨y, p, .of_forall fun _ _ _ => le_rfl⟩ (by
      rintro _ ⟨i, rfl⟩ _ ⟨z, k, h⟩
      exact ⟨_, pieces_renaming k _, h.mono fun q h m f => (h m f).trans_eq (by rw [← (a' i).cone_inner_map_map, IsometryFamily.fix_of.1 f i])⟩))
  have f : ∀ᶠ q in most ν, z q ∈ (IsometryFamily.of _ a').Fix := (eventually_countable_forall.2 fun i => ((piecesStatement_holds _ _ _ S).congr _ _ _ (pieces_renaming k (g i))).1
    (by rwa [IsometryFamily.fix_of.1 (IsometryFamily.average_mem_fix (.of _ a) x) i])).mono fun _ => IsometryFamily.fix_of.2
  obtain ⟨-, u, -, u₁, u₂, u₃⟩ := p.two k
  obtain ⟨-, v, -, v₁, v₂, v₃⟩ := k.two k
  have e := most_eq (f := fun j q => v j q - u j q) (v₂.of_le u₂ 1 (.of_forall fun j q => by simpa using abs_sub _ _))
    (by simpa [ExponentialSizeIndexSets.Lil, sub_div, (IsometryFamily.norm_mean_le_and_inner_mean_eq_sq _ x).2, coneInner_self] using v₁.sub u₁) (a := fun q => ip (z q) (z q) - ip (y q) (z q)) (by
      filter_upwards [u₃, v₃, h, f] with q u v h f using ⟨v.sub u, sub_nonneg.2 (h _ f)⟩)
  refine k.congr ?_
  filter_upwards [e, h, f] with q e h f using (IsometryFamily.mean_eq_of_inner_fixed_le f (by rw [← coneInner_self]; linarith) h).symm⟩

end TranscendenceDegreeOne.E
