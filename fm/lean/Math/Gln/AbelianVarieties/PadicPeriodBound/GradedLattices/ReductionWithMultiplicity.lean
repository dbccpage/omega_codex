import Gln.AbelianVarieties.PadicPeriodBound.GradedLattices.GradedDistanceUltraproducts
import Gln.AbelianVarieties.PadicPeriodBound.HeightLimitLattices.AffineAction.AffineMaps

open Filter Topology Matrix Fintype NumberField
open scoped NNReal Kronecker
noncomputable section
namespace PeriodBoundGradedLattices
open AbcFoundations HCone HeightLimitLattices
universe u v
open Gr FiniteLengthSystem PP Tower Tower.Sight WF
namespace Ov

variable {A : Arith} {dg : Degree A} {R : Reg} {S : R.tower.Sight}

theorem exists_red' (h : Head) (Z : Lat0 dg R) {W : LatW dg R.tower} (V : LatV W S) (hH : ∀ j, R.H₀ j ≤ S.s.et j)
    (io : ∀ j, LengthPreservingMonotoneMap (T0 A R j) (W.Tj j)) (hio : ∀ j x, W.e j ((io j).f x) = ext (R.L j) (ioS (R.π j) (x ())))
    {N : Type} [RkLat N] (U : RkLat.IsUltra R.U (InducedPlaceFamilyLattice A S) N) : ∃ r : LengthPreservingMonotoneMap N V.Λ.W,
    (∀ x ∈ (Z.g.fam S.P).K U, ∀ y ∈ (Z.g.fam S.P).K U, r.f (x ⊓ y) = r.f x ⊓ r.f y) ∧
    (∀ x, V.red ((um Z.U W.U io).f x) = r.f ((um Z.U U (diag S.P (T0 A R))).f x)) ∧
    ∀ x : ∀ j, InducedPlaceFamilyLattice A S j, (∀ᶠ j in (R.U : Filter ℕ), x j ∈ DF A S j) →
      r.f (U.cls x) = V.Λ.cls fun j => Obj.plain (eF j (x j)) := by
  obtain ⟨Ta, ⟨C, H, Fl⟩, h'⟩ := h.2.2.2 A dg
  have LL := (h' S.s).2
  have M := morLaws formLaws A
  let Us : RkLat.IsUltra S.s.U (InducedPlaceFamilyLattice A S) N := ⟨U.cls, U.surj, by rw [S.U_eq]; exact U.val_cls, by rw [S.U_eq]; exact U.bdd⟩
  have hμ : ∀ c, S.s.NormalizedTendsto (fun j => c * mu (card ((R.G j × R.σ j) × (S.P j × Bool)))) 0 := S.amb.sm.mu
  obtain ⟨red, hv, hc, hl⟩ := LL.red V.Λ (fun j => Obj.top A _) (InducedPlaceFamilyLattice A S) N Us (eH A S) (DF A S) _
    (Scale.Adm.top M _) (hμ C) (.of_forall fun j => ⟨DF_dense j, fun x hx => ⟨word_familySubobject hx, by
      rw [mul_assoc, ← length_familySubobject_eq_mul_val]
      exact (Fl ℚ).even_plain _ _ _ (S.s.r_pos j).le (word_familySubobject hx)⟩⟩)
  have hc' : ∀ x : ∀ j, InducedPlaceFamilyLattice A S j, (∀ j, x j ∈ DF A S j) →
      red (U.cls x) = V.Λ.cls fun j => Obj.plain (eF j (x j)) := fun x hx => hc x (.of_forall hx)
  have cst : ∀ x, V.red ((um Z.U W.U io).f x) = red ((um Z.U U (diag S.P (T0 A R))).f x) := fun x => by
    refine ValLat.eq_of_le_of_val_le ?_ (by rw [hv, V.red_val, LengthPreservingMonotoneMap.hv, LengthPreservingMonotoneMap.hv])
    obtain ⟨x, rfl, hx⟩ := rep_word0 Z x
    have hD : ∀ j, (diag S.P (T0 A R) j).f (x j) ∈ DF A S j := fun j _ u => hx j u
    obtain ⟨ad, e⟩ := V.red_cls (fun j => (io j).f (x j)) (.of_forall fun j => by
      rw [hio]; exact Arith.word_pi fun _ => word_inducedSub (hx j ()))
    rw [ultraproductMap_class, ultraproductMap_class, e, hc' _ hD]
    refine V.Λ.le_of_mor _ _ ad (Scale.Adm.plain M (.of_forall fun j => word_familySubobject (hD j)))
      (Scale.Mor.const M ad zero_le_one (.of_forall fun j => ?_))
    rw [hio]
    exact (Fl _).ext_fam _ _ _ _ (S.places j)
  refine ⟨⟨red, hv, ?_⟩, ?_, cst, fun x hx => hc x ((Wc.ev (S := S)).2 hx)⟩
  · rw [← (um Z.U U (diag S.P (T0 A R))).ht, ← cst, LengthPreservingMonotoneMap.ht, V.red_top]
  · rintro _ ⟨x, c, rfl, hx⟩ _ ⟨y, c', rfl, hy⟩
    have wd : ∀ {c j} {x : InducedPlaceFamilyLattice A S j}, x ∈ (Z.g.fam S.P).Low c j → x ∈ DF A S j ∧
        HeightForForm dg (eF j x) (euc _) ≤ (|c| + C) * er (S.s.et j) (card ((R.G j × R.σ j) × (S.P j × Bool))) := fun {c j x} a => by
      have d : x ∈ DF A S j := fun p _ => ((Z.low _ _ _).1 (a p)).1
      have h0 := R.H₀_ge j
      have h1 := neg_deg_family_le Ta (x := x) (c := |c| * S.s.et j) fun p => ⟨d p (), ((Z.low _ _ _).1 (a p)).2.trans (by
        rw [mul_assoc]
        exact mul_le_mul (le_abs_self c) (mul_le_mul_of_nonneg_right (hH j) (Nat.cast_nonneg _)) (by positivity) (abs_nonneg c))⟩
      have h2 := (H.plain _ (word_familySubobject d)).2
      have h3 : S.s.w j = card ((R.G j × R.σ j) × (S.P j × Bool)) := S.w_eq j
      have h4 := mul_nonneg (abs_nonneg c) (mu_nonneg (card ((R.G j × R.σ j) × (S.P j × Bool))))
      have h5 := mul_nonneg (zero_le_one.trans H.one_le) (mul_pos (S.s.et_pos j) (S.s.w_pos j)).le
      refine ⟨d, ?_⟩
      rw [er, ← h3]
      linarith
    refine (hl x y ((Wc.ev (S := S)).2 ((hx.and hy).mono fun j a => ⟨(wd a.1).1, (wd a.2).1⟩)) fun ε hε => ?_).2
    filter_upwards [(Wc.ev (S := S)).2 hx, (Wc.ev (S := S)).2 hy,
      (Scale.NormalizedTendsto.mul₀ S.amb.sm (|c| + C + (|c'| + C))).eventually_le hε] with j a b d
    have a := wd a
    have b := wd b
    have w₁ := word_familySubobject ((DF A S j).supClosed a.1 b.1)
    have w₂ := word_familySubobject ((DF A S j).infClosed a.1 b.1)
    have := (H.plain _ w₁).1
    have := (H.plain _ w₂).1
    have := dg.nonpos _ w₁
    have := dg.nonpos _ w₂
    change _ * er (S.s.et j) (card ((R.G j × R.σ j) × (S.P j × Bool))) ≤ _ at d
    change HeightForForm dg (eF j (x j)) (euc _) + HeightForForm dg (eF j (y j)) (euc _) - HeightForForm dg (eF j (x j ⊔ y j)) (euc _) -
      HeightForForm dg (eF j (x j ⊓ y j)) (euc _) ≤ _
    linarith [a.2, b.2]

theorem off_gen (h : Head) {W : LatW dg R.tower} (V : LatV W S) {N : Type} [RkLat N] (U : RkLat.IsUltra R.U (InducedPlaceFamilyLattice A S) N)
    (r : LengthPreservingMonotoneMap N V.Λ.W) (hc : ∀ x : ∀ j, InducedPlaceFamilyLattice A S j, (∀ᶠ j in (R.U : Filter ℕ), x j ∈ DF A S j) →
      r.f (U.cls x) = V.Λ.cls fun j => Obj.plain (eF j (x j)))
    {T : ℕ → Type} [∀ j, RkLat (T j)] (ι : ∀ j, LengthPreservingMonotoneMap (T j) (InducedPlaceFamilyLattice A S j)) (D : ∀ j, Sublattice (T j))
    (hD : ∀ j, ⊥ ∈ D j ∧ ValLat.cl (D j : Set (T j)) = Set.univ ∧ ∀ x ∈ D j, (ι j).f x ∈ DF A S j)
    {M : ℕ → Type} [∀ j, Fintype (M j)] (e : ∀ j, M j → LengthPreservingMonotoneMap (T j) (T j)) (he : ∀ j n, ∀ x ∈ D j, (e j n).f x ∈ D j)
    (θ : S.Mat) (N' : ℕ → Type) [∀ j, Fintype (N' j)]
    (u : ∀ j, S.P j → N' j → Matrix (R.G j × R.σ j) (R.G j × R.σ j) ℚ) (c : ∀ j, S.P j → N' j → ℂ) (ht : Tame θ)
    (ho : Off θ (fun j p => ∑ n, c j p n • (u j p n).map fun q => (q : ℂ)))
    (hu : ∀ j x z, (∀ n, (e j n).f x ≤ z) → ∀ p n, (ioS (R.π j) ((ι j).f x p ())).map (u j p n) ≤ ioS (R.π j) ((ι j).f z p ()))
    (x z : ∀ j, T j) (l : ∀ j n, (e j n).f (x j) ≤ z j) :
    V.act θ (r.f (U.cls fun j => (ι j).f (x j))) ≤ r.f (U.cls fun j => (ι j).f (z j)) := by
  choose x' wx z' wz l' rx rz using fun j => exists_dense (D j) (hD j).1 (hD j).2.1 (e j) (he j) (l j)
    (δ := 1 / ((j : ℝ) + 1)) (by positivity)
  have h₁ := Wc.cls_le (T := R.tower) U fun j => (ValLat.rel_map_le (ι j).f.monotone (ι j).hv _ _).trans (rx j)
  have h₂ := Wc.cls_le (T := R.tower) U fun j => (ValLat.rel_map_le (ι j).f.monotone (ι j).hv _ _).trans (rz j)
  refine ((V.act θ).monotone (r.f.monotone h₁)).trans (le_trans ?_ (r.f.monotone h₂))
  have a := fun j => (hD j).2.2 _ (wx j)
  have b := fun j => (hD j).2.2 _ (wz j)
  rw [hc _ (.of_forall a), hc _ (.of_forall b)]
  exact off_words h V θ N' u c ht ho _ _ a b fun j => hu j _ _ (l' j)

theorem off_refl (θ : S.Mat) : Off θ θ :=
  ⟨0, le_rfl, fun ε hε => .of_forall fun j p => ⟨0, by simp; positivity, fun v _ => by simp; positivity⟩⟩
theorem exists_eventually_complexBoundedOn (θ θ' : S.Mat) (C : ℝ) (h : ∀ᶠ j in (R.U : Filter ℕ), ∀ p a b,
    ‖θ j p a b‖ ≤ Real.exp (C * R.H₀ j) ∧ ‖θ' j p a b‖ ≤ Real.exp (C * R.H₀ j)) :
    ∃ C', 0 ≤ C' ∧ ∀ᶠ j in (R.U : Filter ℕ), ∀ p, ∀ H, R.H₀ j ≤ H → CBdOn (C' * H) (θ j p) 0 ∧ CBdOn (C' * H) (θ' j p) 0 := by
  obtain ⟨c, hc⟩ := R.small
  refine ⟨|c| + |C|, by positivity, ?_⟩
  filter_upwards [h, hc] with j h b p H hH
  have b : Wa.Bud (R.L j) (R.G j × R.σ j) c (R.H₀ j) := ⟨R.H₀_ge j, b.1, b.2⟩
  have l : ∀ a : ℝ, Real.exp (a * R.H₀ j) ≤ Real.exp (|a| * H) := fun a => Real.exp_le_exp.2
    (mul_le_mul (le_abs_self a) hH (zero_le_one.trans (R.H₀_ge j)) (abs_nonneg a))
  rw [add_mul]
  exact ⟨complexBoundedOn_of_entries_le (b.card_le.trans (l c)) fun a b => (h p a b).1.trans (l C),
    complexBoundedOn_of_entries_le (b.card_le.trans (l c)) fun a b => (h p a b).2.trans (l C)⟩

section
variable {G σ μ : Type} [Group G] [DecidableEq μ]
theorem norm_permKronecker_kronecker_one_le (k : G) {t : Matrix σ σ ℂ} {c : ℝ} (h : ∀ a b, ‖t a b‖ ≤ c) (i j) :
    ‖kr ℂ k (t ⊗ₖ (1 : Matrix μ μ ℂ)) i j‖ ≤ c := by
  have c0 := (norm_nonneg _).trans (h i.2.1 j.2.1)
  rcases Ca.permKronecker_apply_eq_or_zero k (t ⊗ₖ (1 : Matrix μ μ ℂ)) i j with e | e <;> rw [e]
  · change ‖t _ _ * (1 : Matrix μ μ ℂ) _ _‖ ≤ c
    rw [one_apply]
    split_ifs
    · simpa using h _ _
    · simpa using c0
  · simpa using c0
theorem permKronecker_kronecker_one_inv_mul [Fintype G] [Fintype σ] [Fintype μ] [DecidableEq σ] (d : DecidableEq (G × σ × μ)) (k : G) {t t' : Matrix σ σ ℂ}
    (e : t' * t = 1) : kr ℂ k⁻¹ (t' ⊗ₖ (1 : Matrix μ μ ℂ)) * kr ℂ k (t ⊗ₖ (1 : Matrix μ μ ℂ)) = (letI := d; 1) := by
  rw [Ca.permKronecker_mul, ← mul_kronecker_mul, e, mul_one, one_kronecker_one, mul_inv_cancel]
  exact Ca.permKronecker_one
end

def famD {L : Type} [RkLat L] (c) (P : Type) [Fintype P] (D : Sublattice L) : Sublattice (FamT c P L) where
  carrier := {x | ∀ p, x p ∈ D}
  supClosed' _ a _ b p := D.sup_mem (a p) (b p)
  infClosed' _ a _ b p := D.inf_mem (a p) (b p)
def wD (A : Arith) (σ : Type) [Fintype σ] [Nonempty σ] : Sublattice (Tm A.toLeveledPartitionPartyModel σ) where
  carrier := {x | ∀ u, A.Word (x u)}
  supClosed' x a y b u := Arith.word_sup (S := x u) (S' := y u) (a u) (b u)
  infClosed' x a y b u := Arith.word_inf (S := x u) (S' := y u) (a u) (b u)
theorem closure_familySublattice_eq_univ {L : Type} [RkLat L] (c) (P : Type) [Fintype P] {D : Sublattice L} (h : ValLat.cl (D : Set L) = Set.univ) :
    ValLat.cl (famD c P D : Set (FamT c P L)) = Set.univ := FamT.dense h
theorem closure_wordSublattice_eq_univ (σ : Type) [Fintype σ] [Nonempty σ] : ValLat.cl (wD A σ : Set (Tm A.toLeveledPartitionPartyModel σ)) = Set.univ := closure_words_eq_univ

theorem chain_mem_steps {x : LeveledPartitionParty Name} (hx : x.Plus) (n b) : chn (A.F x) n b ∈ A.steps := by
  unfold chn
  split_ifs
  exacts [A.top_mem_steps, ⟨x, _, hx, rfl⟩, A.bot_mem_steps]
theorem act_filtrationChain_of_fixed {T : A.M.F} {g} (h : A.mv g T = T) (n b) : (A.act.hom g⁻¹).app Unit (chn T n b) = chn T n b := by
  have h' : A.mv g⁻¹ T = T := by
    conv_lhs => rw [← h, ← A.mv_mul, inv_mul_cancel, A.mv_one]
  unfold chn
  split_ifs
  exacts [Hom.app_top _, congrArg (fun y : A.M.F => y.step _) h', Hom.app_bot _]
theorem fine_le {T : Tower} {S : T.Sight} {n H} (h : Fine S n H) (h1 : ∀ j, 1 ≤ H j) (j) : H j ≤ S.s.et j := by
  have := Real.log_nonneg (S.s.r_ge j)
  have := h1 j
  have : (0 : ℝ) ≤ n j := Nat.cast_nonneg _
  refine le_trans ?_ (h j)
  nlinarith
section
variable {G σ μ : Type} [Group G] [Fintype G] [Fintype σ] [Fintype μ] [Nonempty σ] [Nonempty μ]
def kap (π : G →* GG Name) (μ : Type) [Fintype μ] (x : Tm A.toLeveledPartitionPartyModel σ) : A.M.Sub (G × σ × μ) :=
  ioS π (Sub.pi fun _ => x () : A.M.Sub (σ × μ))
variable {π : G →* GG Name}
theorem kap_val (x : Tm A.toLeveledPartitionPartyModel σ) : val (kap π μ x) = card (G × σ × μ) * val x := by
  have b : (card (σ × μ) : ℝ) ≠ 0 := Nat.cast_ne_zero.2 card_ne_zero
  rw [← (emb A σ μ).hv, val_eq_inv_card_mul_length, card_prod G]
  refine (length_inducedSub _).trans ?_
  push_cast
  rw [mul_assoc, mul_inv_cancel_left₀ b]
  rfl
theorem gradedJoinVal_kappa (c : ℕ → Tm A.toLeveledPartitionPartyModel σ) (n x y) :
    jt (fun b => kap π μ (c b)) n (kap π μ x) (kap π μ y) = card (G × σ × μ) * jt c n x y :=
  graded_join_term_map_of_scaling _ _ (fun x y => (congrArg _ (congrFun (emb_sup x y) ())).trans (inducedSub_sup _ _))
    (fun x y => (congrArg _ (congrFun (emb_inf x y) ())).trans (inducedSub_inf _ _)) kap_val c n x y
theorem isChain_kappa {c : ℕ → Tm A.toLeveledPartitionPartyModel σ} {n} (h : Chn c n) : Chn (fun b => kap π μ (c b)) n := by
  refine ⟨fun _ _ l => inducedSub_mono (Sub.pi_mono fun _ => h.1 l ()), ?_, RkLat.eq_bot_of_val ?_⟩
  · beta_reduce
    rw [h.2.1]
    refine top_le_iff.1 fun x _ => mem_inducedSub.2 fun g => ?_
    rw [show (Sub.pi fun _ => (⊤ : Tm A.toLeveledPartitionPartyModel σ) () : A.M.Sub (σ × μ)) = ⊤ from Sub.pi_top, Hom.app_top]
    trivial
  · beta_reduce
    rw [h.2.2, kap_val, RkLat.val_bot, mul_zero]
omit [Nonempty μ] in
theorem pi_low (Ta : TauLaws dg) {x : Tm A.toLeveledPartitionPartyModel σ} {c : ℝ} (w : A.Word (x ())) (h : -dg.deg (x ()) ≤ c * card σ) :
    A.Word (Sub.pi fun _ => x () : A.M.Sub (σ × μ)) ∧ -dg.deg (Sub.pi fun _ => x () : A.M.Sub (σ × μ)) ≤ c * card (σ × μ) := by
  refine ⟨Arith.word_pi fun _ => w, ?_⟩
  rw [Ta.deg_pi _ fun _ => w, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, card_prod]
  push_cast
  linarith [mul_le_mul_of_nonneg_left h (Nat.cast_nonneg (α := ℝ) (card μ))]
omit [Nonempty μ] in
theorem kap_low (Ta : TauLaws dg) {x : Tm A.toLeveledPartitionPartyModel σ} {c : ℝ} (w : A.Word (x ())) (h : -dg.deg (x ()) ≤ c * card σ) :
    A.Word (kap π μ x) ∧ -dg.deg (kap π μ x) ≤ c * card (G × σ × μ) := by
  obtain ⟨a, b⟩ := pi_low (μ := μ) Ta w h
  refine ⟨word_inducedSub a, ?_⟩
  rw [kap, deg_inducedSub Ta a, card_prod G]
  push_cast
  linarith [mul_le_mul_of_nonneg_left b (Nat.cast_nonneg (α := ℝ) (card G))]
end
theorem low_up (Z : Lat0 dg R) (X : Ext R) {C j x} (h : x ∈ Z.g.Low C j) :
    A.Word (x ()) ∧ -dg.deg (x ()) ≤ |C| * X.H₁ j * card (R.σ j) := by
  obtain ⟨a, b⟩ := (Z.low _ _ _).1 h
  have := R.H₀_ge j
  refine ⟨a, b.trans ?_⟩
  rw [mul_assoc]
  exact mul_le_mul (le_abs_self C) (mul_le_mul_of_nonneg_right (X.ge j) (Nat.cast_nonneg _)) (by positivity) (abs_nonneg C)

end Ov
end PeriodBoundGradedLattices
