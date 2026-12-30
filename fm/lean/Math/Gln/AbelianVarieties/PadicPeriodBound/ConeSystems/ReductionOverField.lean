import Gln.AbelianVarieties.PadicPeriodBound.ConeSystems.TameActionLimitLattices
import Gln.AbelianVarieties.PadicPeriodBound.ConeSystems.SubobjectMatricesSums
import Gln.AbelianVarieties.PadicPeriodBound.HeightLimitLattices.NumberFieldCharts.EmbeddingCoordinates

open Filter Topology Matrix Fintype NumberField
open scoped NNReal Kronecker
noncomputable section
namespace PeriodBoundConeSystems.Ga
open AbcFoundations HCone HeightLimitLattices HeightLimitLattices.Gr HeightLimitLattices.WF FiniteLengthSystem
open PeriodBoundJetGap (Fld)
open MumfordTateTateForms.N (n2 Rel Up Lo mx)
open PeriodBoundConeSystems.Sight Scale PP
variable {A : Arith} {dg : Degree A} {b : Base} {F : Fld} {S : Sight b F} {C : ℝ}

instance instUniqueBRat : Unique (B ℚ) := (card_eq_one_iff_nonempty_unique.1 ((card_B (L := ℚ)).trans (Module.finrank_self ℚ))).some
section
variable {ι κ : Type} [Fintype ι] [Fintype κ]
theorem rationalDescent_eq_comap (X : A.M.Sub (ι × B ℚ)) : un0 X = X.comap (sel ℚ (Equiv.prodUnique ι (B ℚ))) := by
  classical
  have : mx ℚ (Prod.fst : ι × B ℚ → ι) = sel ℚ (Equiv.prodUnique ι (B ℚ)).symm := by
    ext a ⟨c, d⟩; simp [mx, sel, eq_comm, Subsingleton.elim d default]
  rw [un0, this]
  exact Sub.map_eq_comap (by rw [sel_mul_sel_eq_sel_comp, Equiv.self_comp_symm]; exact sel_id_eq_one) (by rw [sel_mul_sel_eq_sel_comp, Equiv.symm_comp_self]; exact sel_id_eq_one) _
theorem length_rationalDescent (X : A.M.Sub (ι × B ℚ)) : lg (un0 X) = lg X := by rw [rationalDescent_eq_comap]; exact length_comap_reindex (W := A.toLeveledPartitionPartyModel) _ _
theorem rationalDescent_inf (X Y : A.M.Sub (ι × B ℚ)) : un0 (X ⊓ Y) = un0 X ⊓ un0 Y := by simp only [rationalDescent_eq_comap]; exact Sub.comap_inf _ _ _
theorem rationalDescent_directSum (z : ι → A.M.Sub Unit) : un0 (HarderNarasimhan.directSumSub fun p => z p.1) = HarderNarasimhan.directSumSub z := Sub.ext fun x => by
  rw [rationalDescent_eq_comap, Sub.mem_comap_selection_iff, Wc.crossedProduct_mem_directSum_iff, Wc.crossedProduct_mem_directSum_iff]
  exact ⟨fun h a => h (a, default), fun h a => h a.1⟩
theorem rationalDescent_map (t : Matrix κ ι ℤ) (X : A.M.Sub (ι × B ℚ)) : (un0 X).map (intCastMatrix₂ ℚ t) = un0 (X.map ((FieldMatrixRepresentation.nf ℚ).m (intCastMatrix₂ ℚ t))) := by
  classical
  rw [un0, un0, Sub.map_map, Sub.map_map]
  congr 1
  ext a ⟨c, d⟩
  simp only [Matrix.mul_apply, FieldMatrixRepresentation.m_cast]
  simp [mx, intCastMatrix₂, Fintype.sum_prod_type, Subsingleton.elim d default]
theorem neg_deg_rationalDescent_le_height_add (T : TauLaws dg) (H : HtLaws dg C) {X : A.M.Sub (ι × B ℚ)} (w : A.Word X) :
    -dg.deg (un0 X) ≤ HeightForForm dg X (EmbeddingNormSqForm ℚ ι) + C * mu (2 * card ι) := by
  classical
  have e : mx ℚ (Prod.fst : ι × B ℚ → ι) = intCastMatrix₂ ℚ (mx ℤ Prod.fst) := by ext; simp [mx, intCastMatrix₂]
  have h := H.le_Ht (mx ℚ Prod.fst) X _ w (embeddingForm_posDef (L := ℚ)) (fun x y k => funext fun ⟨c, d⟩ => by
    simpa [mx, mulVec, dotProduct, Fintype.sum_prod_type, Subsingleton.elim d default] using congrFun k c) fun x => by
      rw [QL_apply, euclideanForm_apply]
      refine le_trans (Finset.sum_le_sum fun g _ => ?_) (Finset.single_le_sum (f := fun τ : ℚ →+* ℂ => ∑ g, ‖ev τ x g‖ ^ 2)
        (fun _ _ => by positivity) (Finset.mem_univ (Rat.castHom ℂ)))
      obtain ⟨n, hn⟩ := IsIntegrallyClosed.isIntegral_iff.1 (RingOfIntegers.basis ℚ default).isIntegral_coe
      have n0 : n ≠ 0 := fun z => (integralBasis ℚ).ne_zero default (by rw [integralBasis_apply, ← hn, z, map_zero])
      have : (1 : ℝ) ≤ n ^ 2 := by exact_mod_cast (one_le_sq_iff_one_le_abs n).2 (Int.one_le_abs n0)
      rw [ev, Finset.univ_unique, Finset.sum_singleton, integralBasis_apply, ← hn]
      simpa [re, mx, mulVec, dotProduct, Fintype.sum_prod_type, apply_ite (Rat.cast : ℚ → ℝ), mul_pow] using
        le_mul_of_one_le_left (sq_nonneg _) this
  have t := T.int (mx ℤ (Prod.fst : ι × B ℚ → ι)) X w
  rw [← e] at t
  rw [card_prod, card_unique (α := B ℚ), mul_one, ← two_mul] at h
  unfold un0; linarith [t.1, t.2]
end

theorem card_eq (ι : ExponentialSizeIndexSets b) (j) : card (ι.ι j × B (F.L j)) = card (ι.ι j × S.P j × Bool) := by
  simp only [card_prod, card_B, ← S.all j, card_bool, mul_comm]
theorem exists_small_and_log_card_le (s : SmallF b F) (ι : ExponentialSizeIndexSets b) : ∃ c : ℝ, 0 ≤ c ∧ ∀ᶠ j in (b.U : Filter ℕ), Small (F.L j) (c * S.et j) ∧
    Real.log (2 * card (ι.ι j × B (F.L j)) + 2) ≤ c * S.et j := by
  obtain ⟨c, h⟩ := s
  obtain ⟨c', h'⟩ := ι.small
  refine ⟨|c| + |c'| + 2, by positivity, ?_⟩
  filter_upwards [h, h'] with j h h'
  have g := b.ge j
  have l : b.H₀ j ≤ S.et j := le_trans (by nlinarith) (S.bud j)
  have l₁ := mul_le_mul (le_abs_self c) l (by linarith) (abs_nonneg c)
  have l₂ := mul_le_mul (le_abs_self c') l (by linarith) (abs_nonneg c')
  have p := mul_nonneg (abs_nonneg c') (et_pos (S := S) j).le
  refine ⟨h.1.mono (by linarith), ?_⟩
  have n : (1 : ℝ) ≤ card (ι.ι j × B (F.L j)) := Nat.one_le_cast.2 card_pos
  have q := Real.log_le_log (by linarith) (show 2 * (card (ι.ι j × B (F.L j)) : ℝ) + 2 ≤ Real.exp 2 * card (ι.ι j × B (F.L j)) by
    nlinarith [four_le])
  rw [Real.log_mul (Real.exp_pos _).ne' (by linarith), Real.log_exp] at q
  have : Real.log (card (ι.ι j × B (F.L j))) = Real.log (card (ι.ι j)) + Real.log (Module.finrank ℚ (F.L j)) := by
    rw [card_prod, card_B, Nat.cast_mul, Real.log_mul (cpos ι j).ne' (Nat.cast_ne_zero.2 Module.finrank_pos.ne')]
  linarith [h.2]
theorem fit_of (s : SmallF b F) : S.Fit := fun ι => by
  obtain ⟨c, -, h⟩ := exists_small_and_log_card_le (S := S) s ι
  refine squeeze_zero' (.of_forall fun j => div_nonneg (add_nonneg (et_pos j).le (log_nonneg' _)) (r_pos j).le)
    (h.mono fun j a => ?_) (by simpa using S.small.const_mul (1 + c))
  rw [← mul_div_assoc, ← card_eq]
  exact div_le_div_of_nonneg_right (by linarith [a.2]) (r_pos j).le
variable {fit : S.Fit} {ι : ExponentialSizeIndexSets b}
theorem to_et (ι : ExponentialSizeIndexSets b) : (sc fit ι).NormalizedTendsto (fun j => S.et j * card (ι.ι j × S.P j × Bool)) 0 :=
  S.small.congr fun j => (mul_div_mul_right _ _ ((sc fit ι).w_pos j).ne').symm
theorem adm_redL {x : ∀ j, A.M.Sub (ι.ι j × B (F.L j))} (h : ∀ᶠ j in (b.U : Filter ℕ), A.Word (x j)) :
    Adm (k := amb fit ι) fun j => redL (S.σ j) (x j) :=
  ⟨h.mono fun j e => ⟨e, embeddingForm_posDef, fun v => (le_mul_of_one_le_left (euclideanForm_nonneg _) one_le_two).trans (two_mul_euclideanForm_embedding_le (S.places j) v)⟩,
    HasNegligibleMargin.of_le (amb fit ι).sm (.of_forall fun j => (card_eq ι j).le)⟩
theorem stable (W : BoundedHeightWordSystem dg b F) {j} (x : W.L.T ι j) : Stable (W.L.e x) := fun α => by
  have := (W.L.range_e ι j).le ⟨x, rfl⟩ α
  rwa [FieldMatrixRepresentation.nf_m] at this
theorem mass_T (W : BoundedHeightWordSystem dg b F) (ι j) : mass (W.L.T ι j) = 1 := by
  rw [AbcFoundations.mass, W.L.val_e, TopHomClass.map_top, length_top_eq, A.mass, mul_one, inv_mul_cancel₀ (Nat.cast_ne_zero.2 card_ne_zero)]
theorem mass_ultraproduct_eq_one {T : ℕ → Type} [∀ j, RkLat (T j)] {N : Type} [RkLat N] (U : RkLat.IsUltra b.U T N) (h : ∀ j, mass (T j) = 1) :
    mass N = 1 := tendsto_nhds_unique U.tendsto_mass (by simpa only [h] using tendsto_const_nhds)
def wd (W : BoundedHeightWordSystem dg b F) (ι j) : Sublattice (W.L.T ι j) := ⟨{x | A.Word (W.L.e x)},
  fun a ha c hb => by change A.Word (W.L.e (a ⊔ c)); rw [SupHomClass.map_sup]; exact Arith.word_sup ha hb,
  fun a ha c hb => by change A.Word (W.L.e (a ⊓ c)); rw [InfHomClass.map_inf]; exact Arith.word_inf ha hb⟩
theorem low_iff {F' : Fld} (W : BoundedHeightWordSystem dg b F') {c j x} : x ∈ (W.g S.et ι).Low c j ↔ A.Word (W.L.e x) ∧
    HeightForForm dg (W.L.e x) (EmbeddingNormSqForm (F'.L j) (ι.ι j)) ≤ c * (S.et j * card (ι.ι j × B (F'.L j))) := by rw [W.low, max_eq_left (S.bud j)]

variable (T : TauLaws dg) (H : HtLaws dg C) (FL : ∀ (L : Type) [Field L] [NumberField L], FieldLaws dg C L)
  (LL : ∀ s, LimLaws dg s) (Λ : ∀ ι, Lim dg (amb fit ι))
include H FL LL
theorem exists_reduction_map_over_field (W : BoundedHeightWordSystem dg b F) (ι) : ∃ rd : LengthPreservingMonotoneMap (W.L.N ι) (Λ ι).W, (∀ x : ∀ j, W.L.T ι j, (∀ᶠ j in (b.U : Filter ℕ), A.Word (W.L.e (x j))) →
    rd.f ((W.L.U ι).cls x) = (Λ ι).cls fun j => redL (S.σ j) (W.L.e (x j))) ∧ IsoOn (W.K S.et ι) rd.fil := by
  have ad := adm_redL (A := A) (fit := fit) (ι := ι) (x := fun _ => ⊤) (.of_forall fun _ => Arith.word_top)
  obtain ⟨red, rv, rc, rl⟩ := (LL _).red (Λ ι) (fun j => redL (S.σ j) ⊤) (W.L.T ι) (W.L.N ι) (W.L.U ι) (fun j => W.L.e.toLatticeHom)
    (wd W ι) (fun j => C * mu (card (ι.ι j × B (F.L j)))) ad (HasNegligibleMargin.mu ad.2 C) (.of_forall fun j => ⟨W.dense ι j, fun x hx => ⟨hx, by
      have e := (FL (F.L j)).even _ (S.σ j) (W.L.e x) _ (S.places j) (r_pos (S := S) j).le hx (stable W x)
      have e' : S.r j * card (ι.ι j × S.P j × Bool) * val x = S.r j * (2 * card (S.P j) / card (B (F.L j))) * lg (W.L.e x) := by
        have := cpos ι j
        rw [W.L.val_e]
        simp only [card_prod, card_bool]
        push_cast
        field_simp
      exact e' ▸ e⟩⟩)
  refine ⟨⟨red, rv, RkLat.eq_top_of_val (by rw [rv, mass_one LL Λ]; exact (mass_ultraproduct_eq_one (W.L.U ι) (mass_T W ι)).ge)⟩, rc, isoOn_red _ ?_⟩
  rintro _ ⟨x, c, rfl, hx⟩ _ ⟨y, c', rfl, hy⟩
  simp only [low_iff] at hx hy
  obtain ⟨c₁, -, hc⟩ := exists_small_and_log_card_le (S := S) W.small ι
  refine (rl x y ((hx.and hy).mono fun _ e => ⟨e.1.1, e.2.1⟩) fun ε hε => ?_).2
  filter_upwards [((to_et (fit := fit) ι).mul₀ (c + c' + 4 * C * c₁)).eventually_le hε, hx, hy, hc] with j e a b d
  have l₁ := (FL (F.L j)).lower _ (W.L.e (x j ⊔ y j)) _ d.1 ((wd W ι j).sup_mem a.1 b.1)
  have l₂ := (FL (F.L j)).lower _ (W.L.e (x j ⊓ y j)) _ d.1 ((wd W ι j).inf_mem a.1 b.1)
  have l₃ : er (c₁ * S.et j) (card (ι.ι j × B (F.L j))) ≤ 2 * c₁ * (S.et j * card (ι.ι j × B (F.L j))) := by
    have := mul_le_mul_of_nonneg_left d.2 (Nat.cast_nonneg (α := ℝ) (card (ι.ι j × B (F.L j))))
    simp only [er, mu]
    linarith
  have l₄ := mul_le_mul_of_nonneg_left l₃ (zero_le_one.trans H.one_le)
  refine le_trans ?_ e
  rw [← card_eq]
  change HeightForForm dg (W.L.e (x j)) (EmbeddingNormSqForm _ _) + HeightForForm dg (W.L.e (y j)) (EmbeddingNormSqForm _ _) - HeightForForm dg (W.L.e (x j ⊔ y j)) (EmbeddingNormSqForm _ _) -
    HeightForForm dg (W.L.e (x j ⊓ y j)) (EmbeddingNormSqForm _ _) ≤ _
  linarith [a.2, b.2]

end PeriodBoundConeSystems.Ga
