import Gln.AbelianVarieties.PadicPeriodBound.ConeSystems.BlockHeightAdditivity
import Gln.AbelianVarieties.PadicPeriodBound.GradedLattices.GradedDistance

open Filter Topology Matrix Fintype NumberField
open scoped NNReal Kronecker
noncomputable section
namespace PeriodBoundConeSystems
open AbcFoundations HCone HeightLimitLattices HeightLimitLattices.Gr HeightLimitLattices.WF FiniteLengthSystem PP Classical PeriodBoundGradedLattices.Gr
open PeriodBoundJetGap (Fld)
open MumfordTateTateForms.N (Rel Up Lo Sol mx Tri)
namespace GB
variable {A : Arith} {dg : Degree A} {C : ℝ}
section
variable {ι : Type} [Fintype ι]
instance instUniqueBRat : Unique (B ℚ) := (card_eq_one_iff_nonempty_unique.1 (card_B.trans (Module.finrank_self ℚ))).some
omit [Fintype ι] in
theorem fst_inj : (Prod.fst : ι × B ℚ → ι).Injective := fun _ _ e => Prod.ext e (Subsingleton.elim _ _)
theorem mem_restrict_rational_basis_iff {S : A.M.Sub (ι × B ℚ)} {y} : y ∈ (un0 S).1 ↔ (fun p => y p.1) ∈ S.1 := by
  rw [un0, Sub.mem_map]
  simp only [act_matrixOfMap fst_inj]
  refine ⟨?_, fun h => ⟨_, h, funext fun a => fst_inj.extend_apply _ _ (a, default)⟩⟩
  rintro ⟨x, h, rfl⟩
  convert h using 1
  exact funext fun p => fst_inj.extend_apply _ _ p
theorem length_rationalDescent_eq (S : A.M.Sub (ι × B ℚ)) : lg (un0 S) = lg S := eq_of_map_eq_of_injective_coeff formLaws (fun x y e => funext fun p => by
  simpa [mx, mulVec, dotProduct, fst_inj.eq_iff] using congrFun e p.1) S
theorem neg_deg_rationalDescent_le_height (T : TauLaws dg) (H : HtLaws dg C) {S : A.M.Sub (ι × B ℚ)} (h : A.Word S) : -dg.deg (un0 S) ≤ HeightForForm dg S (EmbeddingNormSqForm ℚ ι) := by
  rw [un0, (deg_map_of_injective T fst_inj h).2]
  refine (H.plain S h).1.trans ((H.mono S _ _ 0 h euclideanForm_posDef embeddingForm_posDef fun x => ?_).trans_eq (by simp))
  letI : Unique (ℚ →+* ℂ) := @Unique.mk' _ ⟨Rat.castHom ℂ⟩ inferInstance
  rw [mul_zero, Real.exp_zero, one_mul, QL_apply, Fintype.sum_unique, euclideanForm_apply, Fintype.sum_prod_type]
  refine Finset.sum_le_sum fun a _ => ?_
  obtain ⟨z, e⟩ := IsIntegrallyClosed.isIntegral_iff.1 (RingOfIntegers.isIntegral_coe (RingOfIntegers.basis ℚ default))
  have n := (integralBasis ℚ).ne_zero default
  rw [HeightLimitLattices.ev, Fintype.sum_unique, Fintype.sum_unique, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  rw [integralBasis_apply, ← e] at n ⊢
  refine le_mul_of_one_le_left (sq_nonneg _) (one_le_pow₀ ?_)
  rw [eq_intCast, map_intCast, Complex.norm_intCast]
  exact_mod_cast Int.one_le_abs (by simpa using n)
end
theorem rep_dense {𝒰 : Ultrafilter ℕ} (hU : (𝒰 : Filter ℕ) ≤ atTop) {T : ℕ → Type} [∀ j, RkLat (T j)] {N : Type} [RkLat N]
    (U : RkLat.IsUltra 𝒰 T N) {D : ∀ j, Set (T j)} (h : ∀ j, ValLat.cl (D j) = Set.univ) (z : N) : ∃ x, U.cls x = z ∧ ∀ j, x j ∈ D j := by
  obtain ⟨y, rfl⟩ := U.surj z
  choose x hx hd using fun j => ((h j).ge (Set.mem_univ (y j))) (1 / ((j : ℝ) + 1)) (by positivity)
  refine ⟨x, (ValLat.eq_of_d1 (tendsto_nhds_unique (U.tendsto_d1 y x) ?_)).symm, hx⟩
  exact squeeze_zero (fun _ => ValLat.d1_nonneg _ _) (fun j => (hd j).le) (tendsto_one_div_add_atTop_nhds_zero_nat.mono_left hU)
theorem join₂ {N N' : Type} {L : Type 1} [RkLat N] [RkLat N'] [RkLat L] {K : Sublattice N} (f f' : LengthPreservingMonotoneMap N L) (g g' : LengthPreservingMonotoneMap N' L)
    (h : ∀ a ∈ K, ∀ c, val (f.f a ⊔ g.f c) ≤ val (f'.f a ⊔ g'.f c)) {x} (hx : x ∈ St K) (y) :
    dist (f.fil x) (g.fil y) ≤ dist (f'.fil x) (g'.fil y) :=
  PeriodBoundGradedLattices.joinProperty_holds _ _ _ _ rfl (fun _ => (f.hv _).trans (f'.hv _).symm) (fun _ => (g.hv _).trans (g'.hv _).symm) fun a _ =>
    PeriodBoundGradedLattices.Ov.cl_join f f' _ _ (fun x hx => h x hx _) (hx a)
theorem fil_eq {N : Type*} {L : Type 1} [RkLat N] [RkLat L] (f f' : LengthPreservingMonotoneMap N L) (h : ∀ a, f.f a ≤ f'.f a) (x) : f.fil x = f'.fil x :=
  Fil.ext (funext fun _ => ValLat.eq_of_le_of_val_le (h _) ((f'.hv _).trans (f.hv _).symm).le)

variable {b : Base} {F : Fld} {W : BoundedHeightWordSystem dg b F} {W₀ : BoundedHeightWordSystem dg b Rat} {S : Sight b F} (V : LV W W₀ S) {ι κ : ExponentialSizeIndexSets b}
theorem rep_w (W : BoundedHeightWordSystem dg b F) (z : W.L.N ι) : ∃ x, (W.L.U ι).cls x = z ∧ ∀ j, A.Word (W.L.e (x j)) := rep_dense b.le _ (W.dense ι) z
theorem rep_f (z : V.NF ι) : ∃ x, (V.UF ι).cls x = z ∧ ∀ j p, A.Word (W₀.L.e (x j p)) :=
  rep_dense b.le _ (fun j => FamT.dense (W₀.dense ι j)) z
abbrev fm (e : ∀ j, LengthPreservingMonotoneMap (W₀.L.T ι j) (W₀.L.T κ j)) : LengthPreservingMonotoneMap (V.NF ι) (V.NF κ) := um (V.UF ι) (V.UF κ) (famV fun j _ => e j)
theorem in_mv (e : ∀ j, LengthPreservingMonotoneMap (W₀.L.T ι j) (W₀.L.T κ j)) (he : W₀.Lw S.et fun j (_ : Unit) => (e j).f) {y} (h : (V.φ ι).In y) :
    (V.φ κ).In (fun p => (um (W₀.L.U ι) (W₀.L.U κ) e).fil (y p)) ∧
    (V.φ κ).fam (fun p => (um (W₀.L.U ι) (W₀.L.U κ) e).fil (y p)) = ((V.fr κ).comp (fm V e)).fil (famL (W₀.L.U ι) (V.UF ι) y) := by
  obtain ⟨⟨a, ha⟩, y₁, y₂⟩ := (V.in_iff ι y).1 h
  obtain ⟨u, l⟩ := ultraproductMap_lim (V.UF ι) (V.UF κ) (famV fun j _ => e j) ha.1
  have r : Rep (W₀.L.U κ) (fun j p => (e j).fil (a j p)) fun p => (um (W₀.L.U ι) (W₀.L.U κ) e).fil (y p) := ⟨u, fun p => by
    beta_reduce; rw [← (ha.2 p).2]
    exact (ultraproductMap_lim _ _ e (ha.2 p).1).imp_right Eq.symm⟩
  have q : famL (W₀.L.U κ) (V.UF κ) (fun p => (um (W₀.L.U ι) (W₀.L.U κ) e).fil (y p)) = (fm V e).fil (famL (W₀.L.U ι) (V.UF ι) y) := by
    rw [r.fam (V.UF κ), ha.fam (V.UF ι), l]; rfl
  refine ⟨(V.in_iff _ _).2 ⟨⟨_, r⟩, fun p => St_map _ ?_ (y₁ p), q ▸ St_map _ ?_ y₂⟩, by rw [V.fam_eq, q]; rfl⟩
  · rintro _ ⟨z, c, rfl, hz⟩
    obtain ⟨c', h⟩ := he c
    exact ⟨_, c', (ultraproductMap_class _ _ _ _).symm, (hz.and h).mono fun j a => a.2 () _ a.1⟩
  · rintro _ ⟨z, c, rfl, hz⟩
    obtain ⟨c', h⟩ := he c
    exact ⟨_, c', (ultraproductMap_class _ _ _ _).symm, (hz.and h).mono fun j a p => a.2 () _ (a.1 p)⟩
theorem exists_eventually_size_bound (s : SmallF b F) (ι : ExponentialSizeIndexSets b) : ∃ c, ∀ᶠ j in (b.U : Filter ℕ), Wa.Bud (F.L j) (ι.ι j) c (b.H₀ j) := by
  obtain ⟨c, h⟩ := s
  obtain ⟨c', h'⟩ := ι.small
  refine ⟨|c| + |c'| + 2, ?_⟩
  filter_upwards [h, h'] with j h h'
  have o := b.ge j
  have k := mul_le_mul_of_nonneg_right (le_abs_self c) (zero_le_one.trans o)
  have k' := mul_le_mul_of_nonneg_right (le_abs_self c') (zero_le_one.trans o)
  have := mul_nonneg (abs_nonneg c') (zero_le_one.trans o)
  refine ⟨o, h.1.mono (by linarith), ?_⟩
  have p : (1 : ℝ) ≤ card (ι.ι j × B (F.L j)) := Nat.one_le_cast.2 card_pos
  refine (Real.log_le_log (by positivity) (show _ ≤ 2 * 2 * (card (ι.ι j × B (F.L j)) : ℝ) by linarith)).trans ?_
  rw [Real.log_mul (by norm_num) (by positivity), Real.log_mul two_ne_zero two_ne_zero, card_prod, Nat.cast_mul,
    Real.log_mul (Nat.cast_ne_zero.2 card_ne_zero) (Nat.cast_ne_zero.2 card_ne_zero), card_B]
  linarith [Real.log_two_lt_d9, h.2]
theorem card_eq (S : Sight b F) (ι : ExponentialSizeIndexSets b) (j) : card (ι.ι j × B (F.L j)) = card (ι.ι j × S.P j × Bool) := by
  rw [card_prod, card_prod, card_prod, card_bool, card_B, ← S.all, mul_comm 2]
theorem deep (ι : ExponentialSizeIndexSets b) : (Sight.sc V.fit ι).NormalizedTendsto (fun j => S.et j * card (ι.ι j × B (F.L j))) 0 :=
  S.small.congr fun j => by beta_reduce; rw [card_eq S]; exact (mul_div_mul_right _ _ (Nat.cast_ne_zero.2 card_ne_zero)).symm
theorem adm (ι : ExponentialSizeIndexSets b) : (Sight.sc V.fit ι).HasNegligibleMargin fun j => card (ι.ι j × B (F.L j)) :=
  (Scale.Amb.sm (Sight.amb V.fit ι)).of_le (.of_forall fun j => (card_eq S ι j).le)
theorem mem_K {F' : Fld} (W : BoundedHeightWordSystem dg b F') {C j} {x : W.L.T ι j} (h : x ∈ (W.g S.et ι).Low C j) : A.Word (W.L.e x) ∧
    HeightForForm dg (W.L.e x) (EmbeddingNormSqForm (F'.L j) (ι.ι j)) ≤ C * (S.et j * card (ι.ι j × B (F'.L j))) := by
  rwa [W.low, max_eq_left (S.bud j)] at h

end GB
end PeriodBoundConeSystems
