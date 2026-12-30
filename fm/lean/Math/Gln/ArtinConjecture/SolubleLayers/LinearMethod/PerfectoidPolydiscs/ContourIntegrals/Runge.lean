import Gln.ArtinConjecture.SolubleLayers.LinearMethod.PerfectoidPolydiscs.ContourIntegrals.Flags
import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.ExplicitReciprocity.Fractions.Idempotents
noncomputable section
open Filter Topology
namespace ArtinSoluble.L.BerkovichSpaces.ContourIntegrals
open C.Rec Loc IteratedIntegrals
variable {p : ℕ} [Fact p.Prime] {𝔈 : Curve p} {K : PField p} [FiniteDimensional ℚ_[p] K] {F : Model 𝔈 K} {Λ : Legs F} {J : Type} [LinearOrder J] [Fintype J]
open SheetPushforward (thin tubeFn)
variable {r r' R s : ℝ} {z : Pt p (Hol Λ.B1.D)} {σ τ : Emb p K} {x : Sp Λ J} {j : J}

variable (Λ) in
def tb (σ : Emb p K) : Set (Pt p (Hol Λ.B1.D)) := {z | z (Hol.coord _ 0 1) ≤ SheetPushforward.outer Λ σ ∧ ∀ τ ≠ σ, z (lE Λ τ) = ‖Λ.l τ (Λ.t σ)‖}
variable (Λ) in
def tubes (r : ℝ) : Set (Pt p (Hol Λ.B1.D)) := ⋃ σ, {z ∈ tb Λ σ | z (lE Λ σ) ≤ r}
theorem mem_thin (h : z ∈ spec _) {I} : z ∈ thin Λ σ I ↔ z ∈ tb Λ σ ∧ z (lE Λ σ) ∈ I := by
  simp only [thin, tb, Set.mem_setOf, mem_ball_iff _ (SheetPushforward.outer_mem Λ σ), h, true_and, Fin.forall_fin_one, and_assoc]
theorem isClosed_tube_sep_le (σ r) : IsClosed {z ∈ tb Λ σ | z (lE Λ σ) ≤ r} := by
  refine .and (.and (isClosed_le (Pt.continuous_val _) continuous_const) ?_) (isClosed_le (Pt.continuous_val _) continuous_const)
  simp only [Set.setOf_forall]; exact isClosed_iInter fun _ => isClosed_iInter fun _ => isClosed_eq (Pt.continuous_val _) continuous_const
theorem isClosed_tubes : IsClosed (tubes Λ r) := isClosed_iUnion_of_finite fun σ => isClosed_tube_sep_le σ r
theorem mem_tubes (h : z ∈ spec _) : z ∈ tubes Λ r ↔ ∃ σ, z ∈ thin Λ σ (.Iic r) := Set.mem_iUnion.trans (exists_congr fun _ => (mem_thin h (I := .Iic r)).symm)
theorem isClosed_leg : IsClosed {x : Sp Λ J | leg x j ∈ tubes Λ r} := isClosed_tubes.preimage (Pt.continuous_comap _)
theorem tame_tubes : Tame j {x : Sp Λ J | leg x j ∈ tubes Λ r} := by
  obtain ⟨M, M0, h⟩ := ((isCompact_iUnion fun σ => SheetPushforward.isCompact_thin Λ σ (isClosed_Iic (a := r))).bddAbove_image (f := size) fun z m =>
    (size_cont (SheetPushforward.thin_spec (Set.mem_iUnion.1 m).choose_spec)).continuousWithinAt).exists_ge 0
  filter_upwards [eventually_ge_atTop M] with c l x hx m N N1 _
  exact (h _ ⟨_, Set.mem_iUnion.2 ((mem_tubes (leg_mem hx j)).1 m), rfl⟩).trans (l.trans (le_mul_of_one_le_right (M0.trans l) N1))
theorem tee_mem_thin (σ) : elementT Λ σ ∈ thin Λ σ {0} := by simpa only [one_smul] using SheetPushforward.cpt_thin (Λ := Λ) (σ := σ) norm_one (Set.mem_singleton 0)
theorem near_leg {P : Pt p (Hol Λ.B1.D) → Prop} (h : ∀ᶠ z in 𝓝 (leg x j), P z) : ∀ᶠ y in 𝓝 x, P (leg y j) := ((Pt.continuous_comap _).tendsto x).eventually h
theorem continuous_leg (j a) : Continuous fun x : Sp Λ J => leg x j a := Pt.continuous_val (legAt Λ j a)

variable (Λ) in
structure IsThin (R : ℝ) : Prop where
  sep : ∀ σ σ', ∀ x ∈ thin Λ σ (.Iic R), ∀ y ∈ thin Λ σ' (.Iic R), ∀ a : ℝ, (∀ τ, x (lE Λ τ) = a * y (lE Λ τ)) → σ = σ' ∧ a = 1
  near : ∀ σ, ∀ z ∈ thin Λ σ (.Iic R), ∀ᶠ y in 𝓝 z, y ∈ tb Λ σ
variable (Λ) in
theorem eventually_thin : ∀ᶠ R in 𝓝[>] 0, IsThin Λ R := by
  refine nhdsWithin_le_nhds (((SheetPushforward.thin_sep Λ).and (eventually_all.2 fun σ => SheetPushforward.thin_shrink Λ σ (P := fun z => ∀ᶠ y in 𝓝 z, y ∈ tb Λ σ)
    fun k hk => eventually_eventually_nhds.2 (.and ?_ (eventually_all.2 fun τ => eventually_all.2 fun ne => ?_)))).mono fun _ h => ⟨h.1, h.2⟩)
  · exact ((Pt.continuous_val _).tendsto _).eventually_le_const (by rw [SheetPushforward.cpt_coord, Λ.T.rad_unit hk]; exact SheetPushforward.lt_outer Λ σ)
  · have e := (l_cpt _ τ).symm.trans ((SheetPushforward.cpt_thin (Λ := Λ) (σ := σ) hk (Set.mem_univ 0)).2.1 τ ne)
    filter_upwards [SheetPushforward.near_cpt Λ τ (k • Λ.t σ) (SheetPushforward.norm_l_pos (Λ := Λ) ne)] with y h
    have q : y (algebraMap ℂ_[p] _ (Λ.l τ (k • Λ.t σ))) = ‖Λ.l τ (Λ.t σ)‖ := by rw [← y.norm_ev, AlgHom.commutes, norm_algebraMap', e]
    rw [← q] at h ⊢; exact SheetPushforward.val_eq_of_lt h

theorem fits_ind {S : Set (Sp Λ J)} {Y} {Ψ : Option J → K → ℂ_[p]} (le : S ⊆ {x | leg x j ∈ tubes Λ r}) (v : ∀ a u, Ψ a u ≠ 0 → Ψ a u = 1)
    (h : ∀ x ∈ spec _, Y x → ∀ a u, IsEndAt True x j a u → ∀ᶠ y in 𝓝 x, y ∈ S ↔ Ψ a u ≠ 0) : Fits True j Y Ψ (S.indicator 1) :=
  ⟨fin_cut Set.finite_range_const S, tame_tubes.sub (closure_minimal (Set.support_indicator_subset.trans le) isClosed_leg), fun x hx y a u e =>
    (h x hx y a u e).mono fun y k => (em (y ∈ S)).elim (fun m => (Set.indicator_of_mem m _).trans (v a u (k.1 m)).symm)
      fun m => (Set.indicator_of_notMem m _).trans (not_not.1 (mt k.2 m)).symm⟩
theorem not_sing {S : Set (Sp Λ J)} (m : x ∈ sing (S.indicator 1)) {P : Prop} (h : ∀ᶠ y in 𝓝 x, y ∈ S ↔ P) : False := by
  classical exact m (if P then 1 else 0) (h.mono fun y k => if_congr k rfl rfl)

namespace IsThin
variable (T : IsThin Λ R)
include T
theorem eq (l : r ≤ R) (h : z ∈ thin Λ σ (.Iic r)) (k : z ∈ thin Λ τ (.Iic r)) : σ = τ :=
  (T.sep σ τ z (SheetPushforward.thin_mono (Set.Iic_subset_Iic.2 l) h) z (SheetPushforward.thin_mono (Set.Iic_subset_Iic.2 l) k) 1 (by simp)).1
theorem inside (l : r ≤ R) (h : z ∈ thin Λ σ (.Iic r)) : ∀ᶠ y in 𝓝 z, y ∈ tubes Λ r ↔ y (lE Λ σ) ≤ r := by
  filter_upwards [T.near σ z (SheetPushforward.thin_mono (Set.Iic_subset_Iic.2 l) h), eventually_all.2 fun τ => eventually_all.2 fun ne : σ ≠ τ =>
    (isClosed_tube_sep_le τ r).isOpen_compl.eventually_mem fun k => ne (T.eq l h ((mem_thin (SheetPushforward.thin_spec h)).2 k))] with y a b
  exact Set.mem_iUnion.trans ⟨fun ⟨τ, k⟩ => by rw [not_imp_not.1 (b τ) k]; exact k.2, fun k => ⟨σ, a, k⟩⟩
theorem scale (l : r ≤ R) (l' : r' ≤ R) (ne : r' ≠ r) (h : z ∈ thin Λ σ {r'}) (u : K) : ∀ᶠ y in 𝓝 (sc u z), y ∈ tubes Λ r ↔ ‖u‖ = 1 ∧ r' < r := by
  have e : z (lE Λ σ) = r' := h.2.2
  by_cases c : ‖u‖ = 1 ∧ r' < r
  · have lt : sc u z (lE Λ σ) < r := by rw [l_sc, c.1, one_mul, e]; exact c.2
    filter_upwards [T.inside (z := sc u z) l (SheetPushforward.thin_of (SheetPushforward.comap_dilationPullback_mem_thin h c.1) lt.le), ((Pt.continuous_val _).tendsto _).eventually_le_const lt] with y a b
    exact iff_of_true (a.2 b) c
  refine (isClosed_tubes.isOpen_compl.eventually_mem fun m => c ?_).mono fun y n => iff_of_false n c
  obtain ⟨τ, k⟩ := (mem_tubes (z := sc u z) (mapsTo_comap_actE u (SheetPushforward.thin_spec h))).1 m
  obtain ⟨rfl, u1⟩ := T.sep τ σ _ (SheetPushforward.thin_mono (Set.Iic_subset_Iic.2 l) k) z (SheetPushforward.thin_of h (e.trans_le l')) _ (l_sc z)
  exact ⟨u1, ne.lt_of_le (by simpa only [l_sc, u1, one_mul, e, Set.mem_Iic] using k.2.2)⟩
theorem of_sing (l : r ≤ R) (hx : x ∈ spec _) (m : x ∈ sing ({x | leg x j ∈ tubes Λ r}.indicator 1)) : ∃ σ, leg x j ∈ thin Λ σ {r} :=
  ((mem_tubes (leg_mem hx j)).1 (tsupport_cut isClosed_leg (sing_le m))).imp fun σ h => SheetPushforward.thin_of h <| eq_of_le_of_not_lt h.2.2 fun lt => not_sing m (P := True) <| by
    filter_upwards [near_leg (T.inside l h), ((continuous_leg j _).tendsto x).eventually_le_const lt] with y a b using iff_true_intro (a.2 b)

theorem flag (h : R ∈ Set.Ioo 0 1) (o : J ↪ ℕ) : Flag True (fun j => uc K (ins o j)) fun j => {x : Sp Λ J | leg x j ∈ tubes Λ (R ^ (o j + 1))}.indicator 1 := fun j => by
  have l (j) : R ^ (o j + 1) ≤ R := pow_le_of_le_one h.1.le h.2.le (Nat.succ_ne_zero _)
  have anti := pow_right_strictAnti₀ h.1 h.2
  refine fits_ind le_rfl (fun a u => ?_) fun x hx y a u e => ?_
  · cases a <;> simp only [unitCircle_apply, ins, Option.elim] <;> split_ifs <;> simp
  rcases a with _ | i
  · obtain ⟨σ, e⟩ := e.2
    refine (near_leg (e ▸ T.scale (l j) h.1.le (pow_pos h.1 _).ne (tee_mem_thin σ) u)).mono fun y k => k.trans ?_
    exact (ite_ne_right_iff.trans (and_congr_right' (iff_of_true one_ne_zero (pow_pos h.1 _)))).symm
  · obtain ⟨σ, m⟩ := T.of_sing (l i) hx (y i e.1)
    refine (near_leg (e.leg_eq hx ▸ T.scale (l j) (l i) (anti.injective.ne (by simp [e.1.ne])) m u)).mono fun y k => k.trans ?_
    exact (ite_ne_right_iff.trans (and_congr_right' (by simp [ins, e.1, pow_lt_pow_iff_right_of_lt_one₀ h.1 h.2]))).symm
end IsThin

variable (Λ J) in
theorem carries_thin (hs : s ∈ Set.Ioo 0 1) : ∀ᶠ r in 𝓝[>] 0, ∃ C : Set (Sp Λ J), Carries s {u | ‖u‖ = 1} C ∧
    ∀ x ∈ C, ∀ j, (∃ σ, leg x j ∈ thin Λ σ (.Iic r)) ∧ ∀ τ, r ^ (rk j + 1) ≤ leg x j (lE Λ τ) := by
  obtain ⟨M, M1, hM⟩ := ((eventually_ge_atTop 1).and (eventually_all.2 fun σ => eventually_all.2 fun τ => eventually_ge_atTop ‖Λ.l τ (Λ.t σ)‖)).exists
  filter_upwards [eventually_thin Λ, Ioo_mem_nhdsGT one_pos, nhdsWithin_le_nhds (eventually_all.2 fun σ => eventually_all.2 fun τ => eventually_all.2 fun ne : τ ≠ σ =>
    ((continuous_const_mul (2 * M)).tendsto' 0 0 (mul_zero _)).eventually_lt_const (SheetPushforward.norm_l_pos (Λ := Λ) ne))] with r T ⟨r0, r1⟩ per
  let S (j) := {x : Sp Λ J | leg x j ∈ tubes Λ r ∧ ∀ i < j, ∃ σ τ, 2 * (leg x j (lE Λ σ) * leg x i (lE Λ τ)) ≤ leg x i (lE Λ σ) * leg x j (lE Λ τ)}
  have c (i j σ τ) : Continuous fun x : Sp Λ J => leg x i (lE Λ σ) * leg x j (lE Λ τ) := (continuous_leg _ _).mul (continuous_leg _ _)
  have cl (j) : IsClosed (S j) := isClosed_leg.and <| by
    simp only [Set.setOf_forall, Set.setOf_exists]
    exact isClosed_iInter fun _ => isClosed_iInter fun _ => isClosed_iUnion_of_finite fun _ => isClosed_iUnion_of_finite fun _ => isClosed_le ((c _ _ _ _).const_mul 2) (c _ _ _ _)
  have inn {x : Sp Λ J} {j σ} (h : leg x j ∈ thin Λ σ (.Iio r))
      (k : ∀ i < j, ∀ τ ≠ σ, 2 * (leg x j (lE Λ σ) * leg x i (lE Λ τ)) < leg x i (lE Λ σ) * ‖Λ.l τ (Λ.t σ)‖) : ∀ᶠ y in 𝓝 x, y ∈ S j := by
    obtain ⟨τ, ne⟩ := SheetPushforward.exists_other F σ
    filter_upwards [near_leg (T.inside le_rfl (SheetPushforward.thin_mono Set.Iio_subset_Iic_self h)), ((continuous_leg j _).tendsto x).eventually_le_const h.2.2,
      eventually_all.2 fun i => eventually_all.2 fun l : i < j => (((c j i σ τ).const_mul 2).tendsto x).eventually_lt ((c i j σ τ).tendsto x)
        (by rw [h.2.1 τ ne]; exact k i l τ ne)] with y a b c using ⟨a.2 b, fun i l => ⟨σ, τ, (c i l).le⟩⟩
  have ends {x j a u} (hx : x ∈ spec _) (o : ∀ i < j, Off x i) (e : IsEndAt True x j a u) : ∀ᶠ y in 𝓝 x, y ∈ S j ↔ a = none ∧ ‖u‖ = 1 := by
    have pos (i l σ) := (Pt.nonneg _ _).lt_of_ne' (o i l σ)
    by_cases k : a = none ∧ ‖u‖ = 1
    · obtain rfl := k.1
      obtain ⟨σ, e⟩ := e.2
      have m : leg x j ∈ thin Λ σ {0} := e ▸ SheetPushforward.comap_dilationPullback_mem_thin (tee_mem_thin σ) k.2
      refine (inn (SheetPushforward.thin_mono (Set.singleton_subset_iff.2 (Set.mem_Iio.2 r0)) m) fun i l τ ne => ?_).mono fun _ m => iff_of_true m k
      rw [Set.mem_singleton_iff.1 m.2.2, zero_mul, mul_zero]; exact mul_pos (pos i l σ) (SheetPushforward.norm_l_pos ne)
    refine ((cl j).isOpen_compl.eventually_mem fun m => ?_).mono fun y n => iff_of_false n k
    rcases a with _ | i
    · obtain ⟨σ, e⟩ := e.2
      exact k ⟨rfl, ((T.scale le_rfl r0.le r0.ne (tee_mem_thin σ) u).self_of_nhds.1 (e ▸ m.1)).1⟩
    obtain ⟨σ, t⟩ := (mem_tubes (leg_mem hx j)).1 m.1
    obtain ⟨τ, ne⟩ := SheetPushforward.exists_other F σ
    have u0 := (SheetPushforward.norm_l_pos (Λ := Λ) ne).trans_eq (t.2.1 τ ne).symm
    obtain ⟨σ', τ', le⟩ := m.2 i e.1
    simp only [e.leg_eq hx, l_sc] at u0 le
    linarith [mul_pos (pos_of_mul_pos_left u0 (Pt.nonneg _ _)) (mul_pos (pos i e.1 σ') (pos i e.1 τ'))]
  refine (carries_of hs.1 (isClosed_eq continuous_norm (continuous_const (y := 1))) (S := fun j => sing ((S j).indicator 1)) (fun _ => isClosed_sing)
    (fun j => tame_tubes.sub fun _ m => (tsupport_cut (cl j) (sing_le m)).1) (fun j x hx o m => by_contra fun n => (exists_at hx n).elim fun _ e => not_sing m (ends hx o e))
    fun j Ψ h ⟨v, n⟩ => ⟨(S j).indicator 1, ?a, fun _ => (norm_indicator_le_norm_self _ _).trans norm_one.le, le_rfl⟩).imp fun C ⟨car, D⟩ => ⟨car, fun x m j => ?_⟩
  case a =>
    refine fits_ind (r := r) (fun _ => And.left) (fun a u n => ?_) fun x hx y a u e => (ends hx (fun i l => (y i l).off hx trivial) e).mono fun _ k => k.trans ?_
    · obtain ⟨k, n⟩ := ite_ne_right_iff.1 n; exact (if_pos k).trans ((h.2 _ _).resolve_left n)
    · exact .symm (ite_ne_right_iff.trans ⟨fun k => have e : ‖u‖ = 1 := h.1.2 _ _ k.2; ⟨k.1.resolve_right (hs.2.trans_le e.ge).not_ge, e⟩,
        fun k => ⟨.inl k.1, (h.1.1.root u v (k.2.trans (Eq.symm (h.1.2 _ _ n)))).trans_ne n⟩⟩)
  · induction j using WellFoundedLT.induction with | _ j ih
    have lo (i l τ) := (pow_le_pow_of_le_one r0.le r1.le (rk_mono l)).trans ((ih i l).2 τ)
    have le : r ^ (rk j + 1) ≤ r := pow_le_of_le_one r0.le r1.le (Nat.succ_ne_zero _)
    rcases D x m j with k | ⟨i, u, (u1 : ‖u‖ = 1), -, e⟩
    swap
    · simp only [e.leg_eq (car.le m), l_sc, u1, one_mul]
      exact ⟨(ih i e.1).1.imp fun _ h => SheetPushforward.comap_dilationPullback_mem_thin h u1, fun τ => (pow_le_pow_of_le_one r0.le r1.le (Nat.le_succ _)).trans (lo i e.1 τ)⟩
    obtain ⟨σ, t⟩ := (mem_tubes (leg_mem (car.le m) j)).1 (tsupport_cut (cl j) (sing_le k)).1
    refine ⟨⟨σ, t⟩, fun τ => ?_⟩
    rcases ne_or_eq τ σ with ne | rfl
    · rw [t.2.1 τ ne]; nlinarith [per σ τ ne]
    refine le_of_not_gt fun lt => not_sing k ((inn (SheetPushforward.thin_of t (lt.trans_le le)) fun i l τ' ne => ?_).mono fun _ => iff_true_intro)
    obtain ⟨σ', t'⟩ := (ih i l).1
    have up : leg x i (lE Λ τ') ≤ M := (ne_or_eq τ' σ').elim (fun ne => (t'.2.1 _ ne).trans_le (hM _ _)) fun e => e ▸ le_trans t'.2.2 (r1.le.trans M1)
    calc _ ≤ 2 * (r ^ (rk j + 1) * M) := mul_le_mul_of_nonneg_left (mul_le_mul lt.le up (Pt.nonneg _ _) (by positivity)) two_pos.le
      _ = r ^ rk j * (2 * M * r) := by ring
      _ < _ := mul_lt_mul' (lo i l τ) (per _ _ ne) (by positivity) ((pow_pos r0 _).trans_le (lo i l τ))

section
variable {L : Type} [NormedField L] [IsUltrametricDist L] {δ : ℝ} (d : δ ∈ Set.Icc 0 1)
include d
theorem prod_near {ι : Type} (S : Finset ι) {a b : ι → L} (h : ∀ i, ‖b i‖ ≤ 1) (k : ∀ i, ‖a i - b i‖ ≤ δ) : ‖∏ i ∈ S, a i - ∏ i ∈ S, b i‖ ≤ δ := by
  have add {x y : L} {c} (a : ‖x‖ ≤ c) (b : ‖y‖ ≤ c) := (IsUltrametricDist.norm_add_le_max x y).trans (max_le a b)
  refine (Finset.prod_hom_rel (r := fun x y : L => ‖x‖ ≤ 1 ∧ ‖x - y‖ ≤ δ) (by simp [d.1]) fun i x y H => ⟨?_, ?_⟩).2
  · simpa using norm_mul_le_of_le (add ((k i).trans d.2) (h i)) H.1
  · rw [show a i * x - b i * y = x * (a i - b i) + b i * (x - y) by ring, ← one_mul δ]; exact add (norm_mul_le_of_le H.1 (k i)) (norm_mul_le_of_le (h i) H.2)
theorem pow_near {a b : L} (h : ‖b‖ ≤ 1) (k : ‖a - b‖ ≤ δ) (n : ℕ) : ‖a ^ n - b ^ n‖ ≤ δ := by simpa using prod_near d (.range n) (fun _ => h) fun _ => k
theorem pow_mem_unit (n : ℕ) : δ ^ n ∈ Set.Icc 0 1 := ⟨pow_nonneg d.1 n, pow_le_one₀ d.1 d.2⟩
theorem idem_near {a : L} {P : Prop} [Decidable P] (h : ‖a - if P then 1 else 0‖ ≤ δ) (n : ℕ) : ‖1 - (1 - a ^ n) ^ n - if P then 1 else 0‖ ≤ δ ^ n := by
  split_ifs at h ⊢
  · simpa [norm_sub_rev] using pow_le_pow_left₀ (norm_nonneg _) (pow_near d norm_one.le h n) n
  · simpa [norm_sub_rev] using pow_near (pow_mem_unit d n) (a := 1 - a ^ n) norm_one.le (by simpa using pow_le_pow_left₀ (norm_nonneg _) h n) n
end

open Classical in
variable (Λ σ) in
theorem exists_idem {W : Set K} (o : IsOpen W) (c : IsCompact W) : ∃ E : Hol Λ.B1.D, ∀ τ (k : K), ‖k‖ = 1 →
    ∀ᶠ z : Pt p _ in 𝓝 (cpt _ (k • Λ.t τ)), ‖z.ev E - if τ = σ ∧ k ∈ W then 1 else 0‖ ≤ 2⁻¹ := by
  have d : (4⁻¹ : ℝ) ∈ Set.Icc 0 1 := by norm_num
  have d0 : (0 : ℝ) < 4⁻¹ := by norm_num
  have emb (τ : Emb p K) (k : K) : ‖cEmb τ k‖ = ‖k‖ := LF.norm_emb (cEmb τ) k
  obtain ⟨T, T1, cov⟩ := (isCompact_sphere (0 : K) 1).elim_nhds_subcover _ fun k _ => Metric.closedBall_mem_nhds k d0
  obtain ⟨n, hn⟩ := (T.eventually_all.2 fun k m => (LF.tendsto_pow_factorial ((emb σ k).trans (mem_sphere_zero_iff_norm.1 (T1 k m)))).eventually_mem (Metric.closedBall_mem_nhds _ d0)).exists
  have one (k : K) (h : ‖k‖ = 1) : ‖k ^ n.factorial - 1‖ ≤ 4⁻¹ := by
    obtain ⟨t, m, l⟩ := Set.mem_iUnion₂.1 (cov (mem_sphere_zero_iff_norm.2 h))
    rw [← sub_add_sub_cancel _ (t ^ n.factorial)]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (pow_near d (mem_sphere_zero_iff_norm.1 (T1 t m)).le (mem_closedBall_iff_norm.1 l) _) ?_)
    rw [← emb σ, map_sub, map_pow, map_one]; exact mem_closedBall_iff_norm.1 (hn t m)
  obtain ⟨e, he, e0, e1⟩ := Disc.ReciprocityFractions.exists_idem (SheetPushforward.isZeros Λ σ) o c
  refine ⟨Hol.mk _ e * ∏ τ : {τ // τ ≠ σ}, ((Λ.l τ (Λ.t σ))⁻¹ • lE Λ τ) ^ n.factorial, fun τ k h => ?_⟩
  have near {E : Hol Λ.B1.D} {y} {P : Prop} [Decidable P] (h : ‖Hol.ev _ y E - if P then 1 else 0‖ ≤ 4⁻¹) : ∀ᶠ z : Pt p _ in 𝓝 (cpt _ y), ‖z.ev E - if P then 1 else 0‖ ≤ 2⁻¹ := by
    rw [← MonoidWithZeroHom.map_ite_one_zero (Hol.ev Λ.B1.D y), ← map_sub] at h
    filter_upwards [((Pt.continuous_val _).tendsto (cpt _ y)).eventually_le_const (h.trans_lt (by norm_num : (4⁻¹ : ℝ) < 2⁻¹))] with z k
    rwa [← z.norm_ev, map_sub, MonoidWithZeroHom.map_ite_one_zero] at k
  refine near ?_
  simp only [map_mul, map_prod, map_pow, map_smul (Hol.ev _ _), ev_lE, Hol.ev_mk he.1, SheetPushforward.l_smul, smul_eq_mul]
  rcases ne_or_eq τ σ with ne | rfl
  · rw [Finset.prod_eq_zero (Finset.mem_univ ⟨τ, ne⟩)]
    · simp [ne]
    · rw [norm_eq_zero.1 ((l_cpt (Λ.t τ) τ).symm.trans (endValue_eq_zero_iff.2 rfl)), mul_zero, mul_zero, zero_pow n.factorial_ne_zero]
  by_cases m : k ∈ W
  · rw [e1 k m, one_mul, if_pos ⟨rfl, m⟩, ← Finset.prod_const_one (s := (.univ : Finset {σ // σ ≠ τ}))]
    refine prod_near d _ (fun _ => norm_one.le) fun σ => ?_
    rw [inv_mul_eq_div, mul_div_cancel_right₀ _ (norm_pos_iff.1 (SheetPushforward.norm_l_pos σ.2)), ← map_pow, ← map_one (cEmb σ.1), ← map_sub, emb]; exact one k h
  · simp [e0 k m, m]

open Classical in
variable (Λ σ) in
theorem runge_one {ϑ : Kˣ →ₜ* ℂ_[p]ˣ} (hϑ : IsLocallyConstant ϑ) : ∃ g : ℕ → Hol Λ.B1.D, ∀ᶠ r in 𝓝 0, ∀ τ, ∀ z ∈ thin Λ τ (.Iic r),
    ∃ c, (if τ = σ then tubeFn Λ σ (unitFn ϑ) z else 0) = c ∧ ‖c‖ ≤ 1 ∧ ∀ n, ‖z.ev (g n) - algebraMap _ _ c‖ ≤ 2⁻¹ ^ n := by
  have cc := SheetPushforward.isCc_unitFn hϑ
  have fin : (Set.range (ext0 (unitFn ϑ))).Finite := (SheetPushforward.isTube Λ σ hϑ).finite.subset (Set.range_subset_iff.2 fun k => ⟨_, (SheetPushforward.isTube Λ σ hϑ).eq k⟩)
  have le (k : K) : ‖ext0 (unitFn ϑ) k‖ ≤ 1 := by
    by_cases h : ‖k‖ = 1
    · obtain ⟨u, rfl⟩ := SheetPushforward.isUnit_of h
      have e (n : ℕ) : ext0 (unitFn ϑ) (u ^ n).1 = (ϑ u : ℂ_[p])⁻¹ ^ n := by
        rw [show ∀ v : Kˣ, ext0 (unitFn ϑ) v.1 = unitFn ϑ v from fun v => by simp [ext0, Units.val_injective.extend_apply], unitFn,
          if_pos (by rw [Units.val_pow_eq_pow_val, norm_pow, h, one_pow])]; simp
      obtain ⟨M, b⟩ := fin.isBounded.exists_norm_le
      rw [← pow_one u, e, pow_one]
      exact le_of_not_gt fun l => have ⟨n, k⟩ := pow_unbounded_of_one_lt M l; k.not_ge ((norm_pow _ _).ge.trans (b _ ⟨_, e n⟩))
    · simp [SheetPushforward.extendZero_unitFn_eq_zero h]
  choose! E hE using fun c (c0 : c ≠ 0) => exists_idem Λ σ (cc.1.isOpen_fiber c)
    (IsCompact.of_isClosed_subset cc.2 (cc.1.isClosed_fiber c) fun k e => subset_closure (Eq.trans_ne e c0))
  refine ⟨fun n => ∑ c ∈ fin.toFinset, c • (1 - (1 - E c ^ n) ^ n), eventually_all.2 fun τ => SheetPushforward.thin_shrink Λ τ fun k h => ?_⟩
  filter_upwards [SheetPushforward.tubeFn_near Λ τ hϑ k, fin.eventually_all.2 fun c _ => eventually_all.2 fun c0 => hE c c0 τ k h] with z e H
  refine ⟨if τ = σ then ext0 (unitFn ϑ) k else 0, ite_congr rfl (· ▸ e) fun _ => rfl, by split_ifs <;> simp [le], fun n => ?_⟩
  rw [show algebraMap ℂ_[p] z.H (if τ = σ then ext0 (unitFn ϑ) k else 0) = ∑ c ∈ fin.toFinset, c • if τ = σ ∧ ext0 (unitFn ϑ) k = c then 1 else 0 by
    by_cases q : τ = σ <;> simp [q, Algebra.algebraMap_eq_smul_one], map_sum, ← Finset.sum_sub_distrib]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity) fun c m => ?_
  by_cases c0 : c = 0
  · simp [c0]
  rw [map_smul, ← smul_sub, norm_smul]
  obtain ⟨t, rfl⟩ := fin.mem_toFinset.1 m
  simp only [map_sub, map_pow, map_one]
  exact (mul_le_of_le_one_left (norm_nonneg _) (le t)).trans (idem_near (by norm_num) (by convert H _ ⟨t, rfl⟩ c0) n)

def tf (ϑ : J → Kˣ →ₜ* ℂ_[p]ˣ) (σ : J → Emb p K) (x : Sp Λ J) : ℂ_[p] := ∏ j, tubeFn Λ (σ j) (unitFn (ϑ j)) (leg x j)
open Classical in
def Runge (ϑ : J → Kˣ →ₜ* ℂ_[p]ˣ) (σ : J → Emb p K) (g : ℕ → Hol (LegDisc Λ J)) : Prop := ∀ᶠ r in 𝓝[>] 0, ∀ (τ : J → Emb p K) (x : Sp Λ J),
  (∀ j, leg x j ∈ thin Λ (τ j) (.Iic r)) → ∀ n, x (g n - algebraMap ℂ_[p] _ (if τ = σ then tf ϑ σ x else 0)) ≤ 2⁻¹ ^ n
variable (Λ) in
theorem exists_runge {ϑ : J → Kˣ →ₜ* ℂ_[p]ˣ} (hϑ : ∀ j, IsLocallyConstant (ϑ j)) (σ) : ∃ g, Runge (Λ := Λ) ϑ σ g := by
  classical
  choose g h using fun j => runge_one Λ (σ j) (hϑ j)
  refine ⟨fun n => ∏ j, legAt Λ j (g j n), nhdsWithin_le_nhds ((eventually_all.2 h).mono fun r h τ x m n => ?_)⟩
  choose c e l k using fun j => h j _ _ (m j)
  rw [show (if τ = σ then tf ϑ σ x else 0) = ∏ j, c j by simp only [← e, Fintype.prod_ite_zero, funext_iff, tf], ← x.norm_ev]
  simp only [map_sub, map_prod]
  refine prod_near (pow_mem_unit (by norm_num) n) _ (fun j => by simpa using l j) fun j => ?_
  have := k j n
  rwa [← (leg x j).ev.commutes, ← map_sub, Pt.norm_ev, Pt.comap_apply, ← x.norm_ev, map_sub, map_sub, AlgHom.commutes] at this
end ArtinSoluble.L.BerkovichSpaces.ContourIntegrals
