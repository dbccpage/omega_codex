import Gln.AbelianVarieties.PadicPeriodBound.ConeSystems.LowHeightMembers
import Gln.AbelianVarieties.PadicPeriodBound.ConeSystems.LimitAtPlaces
import Gln.AbelianVarieties.PadicPeriodBound.GradedLattices.GradedDistance

open Filter Topology Matrix Fintype NumberField
open scoped NNReal Kronecker
noncomputable section
namespace PeriodBoundConeSystems
open AbcFoundations HCone HeightLimitLattices HeightLimitLattices.Gr HeightLimitLattices.WF FiniteLengthSystem PP Classical PeriodBoundGradedLattices.Gr
open PeriodBoundJetGap (Fld)
open MumfordTateTateForms.N (Rel Up Lo Sol mx Tri)
namespace GB
open PeriodBoundGradedLattices
variable {A : Arith} {dg : Degree A} {b : Base} {F : Fld} {W : BoundedHeightWordSystem dg b F} {W₀ : BoundedHeightWordSystem dg b Rat} {S : Sight b F} (V : LV W W₀ S)
abbrev tw (s : SmallF b F) (S : Sight b F) (ι : ExponentialSizeIndexSets b) : Tower :=
  letI g : ∀ j, Group (ι.ι j) := fun j => haveI : NeZero (card (ι.ι j)) := ⟨card_ne_zero⟩
    ((equivFin _).trans ((ZMod.finEquiv (card (ι.ι j))).toEquiv.trans Multiplicative.ofAdd)).group
  { U := b.U, le := b.le, L := F.L, G := ι.ι, grp := g, π := fun _ => 1, H := S.et, H_ge := S.one_le_placeWeight
    small := let ⟨c, h⟩ := exists_eventually_size_bound s ι
      ⟨c, h.mono fun j a =>
        have l : c * b.H₀ j ≤ c * S.et j := mul_le_mul_of_nonneg_left ((le_self_pow₀ a.one two_ne_zero).trans (S.bud j))
          (nonneg_of_mul_nonneg_left a.cH (one_pos.trans_le a.one))
        ⟨a.small.mono l, a.log.trans l⟩⟩ }
abbrev sg (ι : ExponentialSizeIndexSets b) : (tw W.small S ι).Sight :=
  { s := Sight.sc V.fit ι, U_eq := rfl, P := S.P, σ := S.σ, places := S.places, w_eq := fun _ => rfl, adm := adm V ι }

theorem gr_two (ι : ExponentialSizeIndexSets b) (c : Chain) (hF : ∀ j, (c.n j + b.H₀ j) * (b.H₀ j + Real.log (S.r j)) ≤ S.et j) {x x' y y'}
    (hx : x ∈ W.K S.et ι) (hx' : x' ∈ W.K S.et ι) (hy : (V.φ ι).In y) (hy' : (V.φ ι).In y') (e : V.red x = (V.φ ι).fam y)
    (e' : V.red x' = (V.φ ι).fam y') (k : ∀ p, (W₀.L.g c ι).fil (y p) = (W₀.L.g c ι).fil (y' p)) :
    (W.L.g c ι).fil x = (W.L.g c ι).fil x' := by
  obtain ⟨Ta, ⟨C, H, -⟩, -⟩ := head.2.2.2 A dg
  let c₀ : ∀ j, ℕ → W₀.L.T ι j := fun j i => (W₀.L.dsV ι j).f fun _ => chn (A.F (c.x j)) (c.n j) i
  have ch : ∀ j, Chn (c₀ j) (2 * c.n j) := fun j =>
    Ov.valuedMap_isChain ((W₀.L.dsV ι j).comp (diag (fun _ => ι.ι j) (fun _ => A.M.Sub Unit) 0)) (grdLaws.chn _ _ (c.pos j))
  have ce : ∀ j i, un0 (W₀.L.e (c₀ j i)) = HarderNarasimhan.directSumSub fun _ => chn (A.F (c.x j)) (c.n j) i := fun j i => Sub.ext fun v => by
    rw [mem_restrict_rational_basis_iff, show W₀.L.e (c₀ j i) = _ from W₀.L.e_directSum _]
    exact ⟨fun h => Wc.crossedProduct_mem_directSum_iff.2 fun a => Wc.crossedProduct_mem_directSum_iff.1 h (a, default), fun h => Wc.crossedProduct_mem_directSum_iff.2 fun a => Wc.crossedProduct_mem_directSum_iff.1 h a.1⟩
  have ut : ∀ j, un0 (⊤ : A.M.Sub (ι.ι j × B ℚ)) = ⊤ := fun j => top_unique fun _ _ => mem_restrict_rational_basis_iff.2 trivial
  obtain ⟨G, _, g, g₁, g₂⟩ := place (S := sg V ι) (V.Λ ι) (fun j => W.L.e) (fun _ => W.L.val_e)
    (fun j => (W.L.range_e ι j).trans (Set.ext fun U => forall_congr' fun α => by rw [FieldMatrixRepresentation.nf_m])) b.H₀ c.n
    (fun j i => un0 (W₀.L.e (c₀ j i))) 1
    ⟨fun j => ⟨b.ge j, S.bud j⟩, (exists_eventually_size_bound W.small ι).imp fun _ h => h.mono fun _ a => ⟨a.small, a.log⟩⟩ hF fun j =>
    ⟨⟨fun _ _ l => Sub.map_mono _ (OrderHomClass.mono _ ((ch j).1 l)), by beta_reduce; rw [(ch j).2.1, TopHomClass.map_top]; exact ut j,
      by beta_reduce; rw [(ch j).2.2, BotHomClass.map_bot]; exact Sub.map_bot _⟩, fun i => by
      have s := Ov.chain_mem_steps (A := A) (c.plus j) (c.n j) i
      beta_reduce; rw [ce]
      refine ⟨Arith.word_tensorDirectSum fun _ => Arith.word_step s, ?_⟩
      rw [Ta.deg_dsum _ fun _ => Arith.word_step s, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      nlinarith [Ta.deg_step _ s, Real.log_two_lt_d9, Nat.cast_nonneg (α := ℝ) (card (ι.ι j))]⟩
  obtain ⟨GF, _, gF, jF, dF⟩ := Ov.exists_gradedDist_ultralimit (V.UF ι) grdLaws joinProperty_holds (fun j i _ => c₀ j i) (fun j => 2 * c.n j)
    fun j => Ov.valuedMap_isChain (diag S.P (W₀.L.T ι) j) (ch j)
  have mx : ∀ {a a' u t : ℝ}, 0 ≤ t → (u ≤ a * t → u ≤ max a a' * t) ∧ (u ≤ a' * t → u ≤ max a a' * t) := fun t =>
    ⟨fun h => h.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) t), fun h => h.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) t)⟩
  have nn : ∀ j (m : ℕ), 0 ≤ S.et j * m := fun j m => mul_nonneg (zero_le_one.trans (S.one_le_placeWeight j)) m.cast_nonneg
  have d₁ := Ov.dist_le joinProperty_holds (W.L.g c ι) (g.comp (V.rd ι)) (by
    rintro _ ⟨u, a, rfl, hu⟩ _ ⟨u', a', rfl, hu'⟩
    refine (tendsto_nhds_unique (W.L.tendsto_pair_law c ι u u') ?_).le
    change Tendsto _ _ (𝓝 (val (g.f ((V.rd ι).f _) ⊔ g.f ((V.rd ι).f _))))
    rw [(V.reduction_class₂ ι u (hu.mono fun _ h => (mem_K W h).1)).2, (V.reduction_class₂ ι u' (hu'.mono fun _ h => (mem_K W h).1)).2]
    refine g₁ (deep V ι) _ u u' (max a a') (fun j i => ?_) ?_
    · beta_reduce; rw [ce]
      refine (W.L.e_directSum _).trans (Sub.ext fun v => ?_)
      exact ⟨fun h => Sub.mem_pi.2 fun q => Wc.crossedProduct_mem_directSum_iff.2 fun a => Wc.crossedProduct_mem_directSum_iff.1 h (a, q),
        fun h => Wc.crossedProduct_mem_directSum_iff.2 fun a => Wc.crossedProduct_mem_directSum_iff.1 (Sub.mem_pi.1 h a.2) a.1⟩
    · filter_upwards [hu, hu'] with j h h'
      rintro _ (rfl | rfl)
      exacts [(mem_K W h).imp_right (mx (nn _ _)).1, (mem_K W h').imp_right (mx (nn _ _)).2]) hx hx'
  obtain ⟨⟨a, ha⟩, -, y₂⟩ := (V.in_iff ι y).1 hy
  obtain ⟨⟨a', ha'⟩, -, y₂'⟩ := (V.in_iff ι y').1 hy'
  have cq : ∀ j, card (ι.ι j × B ℚ) = card (ι.ι j) := fun j => by rw [card_prod, card_unique (α := B ℚ), mul_one]
  have d₂ := Ov.dist_le joinProperty_holds (g.comp (V.fr ι)) gF (by
    rintro _ ⟨u, a, rfl, hu⟩ _ ⟨u', a', rfl, hu'⟩
    refine (tendsto_nhds_unique (jF u u') ?_).ge
    change Tendsto _ _ (𝓝 (val (g.f ((V.fr ι).f _) ⊔ g.f ((V.fr ι).f _))))
    rw [(V.fr_cls ι u (hu.mono fun _ h p => (mem_K W₀ (h p)).1)).2, (V.fr_cls ι u' (hu'.mono fun _ h p => (mem_K W₀ (h p)).1)).2]
    refine (g₂ _ _ (max a a') ?_).congr fun j => ?_
    · filter_upwards [hu, hu'] with j h h' p
      have lo : ∀ {a} {z : W₀.L.T ι j}, z ∈ (W₀.g S.et ι).Low a j → A.Word (un0 (W₀.L.e z)) ∧
          -dg.deg (un0 (W₀.L.e z)) ≤ a * (S.et j * card (ι.ι j)) := fun h =>
        ⟨Arith.word_map _ (mem_K W₀ h).1, (neg_deg_rationalDescent_le_height Ta H (mem_K W₀ h).1).trans (cq j ▸ (mem_K W₀ h).2)⟩
      rintro _ (rfl | rfl)
      exacts [(lo (h p)).imp_right (mx (nn _ _)).1, (lo (h' p)).imp_right (mx (nn _ _)).2]
    · have n : (card (ι.ι j) : ℝ) ≠ 0 := Nat.cast_ne_zero.2 card_ne_zero
      have := fun p => Ov.graded_join_term_map_of_scaling (fun z : W₀.L.T ι j => un0 (W₀.L.e z)) (card (ι.ι j))
        (fun _ _ => by beta_reduce; rw [SupHomClass.map_sup]; exact Sub.map_sup _ _ _)
        (fun _ _ => by beta_reduce; rw [InfHomClass.map_inf]; exact Sub.ext fun _ => mem_restrict_rational_basis_iff.trans (and_congr mem_restrict_rational_basis_iff.symm mem_restrict_rational_basis_iff.symm))
        (fun z => by rw [W₀.L.val_e, val_eq_length, length_rationalDescent_eq]; erw [cq j]; exact (mul_inv_cancel_left₀ n _).symm) (c₀ j) (2 * c.n j) (u j p) (u' j p)
      refine Eq.trans ?_ (Ov.gradedJoinVal_uniformFamily _ _ _ _).symm
      rw [Finset.sum_congr rfl fun p _ => this p, ← Finset.mul_sum, mul_comm (card (S.P j) : ℝ), mul_div_mul_left _ _ n, div_eq_inv_mul]
      rfl) y₂ y₂'
  have d₃ : dist (gF.fil ((V.UF ι).lim (tf a))) (gF.fil ((V.UF ι).lim (tf a'))) ^ 2 ≤ 0 :=
    limit_mean_le_of_selections (f := fun j p => dG (c₀ j) (2 * c.n j) (a j p) (a' j p) ^ 2) (fun p => (W₀.L.tendsto_gradedDistance c ι _ _ (ha.2 p).1 (ha'.2 p).1).pow 2)
      (((dF _ _ ha.1 ha'.1).pow 2).congr fun j => Ov.gradedDist_uniformFamily grdLaws joinProperty_holds (ch j) _ _)
      fun p => by rw [(ha.2 p).2, (ha'.2 p).2, k]; simp
  rw [← ha.fam (V.UF ι), ← ha'.fam (V.UF ι)] at d₃
  rw [V.fam_eq] at e e'
  change _ ≤ dist (g.fil (V.red x)) (g.fil (V.red x')) at d₁
  rw [e, e'] at d₁
  exact dist_le_zero.1 ((d₁.trans d₂).trans (pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm d₃ (sq_nonneg _))).le)

end GB
end PeriodBoundConeSystems
