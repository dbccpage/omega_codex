import Gln.ArtinConjecture.AllFieldsProofs.LFunctions.TateLocalTheory.FunctionalEquation
import Mathlib.NumberTheory.Padics.Complex

set_option autoImplicit false

noncomputable section

open Filter Topology ArtinAllFieldsProofs.Z ArtinAllFieldsLemmas.TateLocalFunctionalEquation IsDedekindDomain
open scoped Classical

namespace ArtinAllFieldsLemmas.KatzMeasureSigmaExistence.Int

variable {K : Type} [Field K] [NumberField K] {w : ArtinAllFieldsProofs.Z.FinitePlaceType K} {p : ℕ} [Fact p.Prime] (ι : ℂ →+* ℂ_[p])

def R (w : ArtinAllFieldsProofs.Z.FinitePlaceType K) (j : ℕ) (h : w.adicCompletion K → ℂ_[p]) : ℂ_[p] :=
  (ι (idx w j))⁻¹ * ∑ᶠ q : w.adicCompletion K ⧸ B w j, h q.out

def I (w : ArtinAllFieldsProofs.Z.FinitePlaceType K) (h : w.adicCompletion K → ℂ_[p]) : ℂ_[p] := limUnder atTop fun j => R ι w j h

structure Good (h : w.adicCompletion K → ℂ_[p]) : Prop where
  supp : ∀ x, h x ≠ 0 → x ∈ B w 0
  osc : ∀ ε : ℝ, 0 < ε → ∃ n : ℕ, ∀ x, ∀ y ∈ B w n, ‖h (x + y) - h x‖ ≤ ε

variable {ι} {h h' : w.adicCompletion K → ℂ_[p]}

theorem fin {j : ℕ} (hh : Good h) : (Function.support fun q : w.adicCompletion K ⧸ B w j => h q.out).Finite := by
  refine (finite_sum (sc_e (0 : w.adicCompletion K) 0) ((inv_e 0 0).mono (Int.natCast_nonneg j))).subset
    fun q hq => ?_
  simp [e, hh.supp _ hq]

theorem R_add (j : ℕ) (hh : Good h) (hh' : Good h') : R ι w j (h + h') = R ι w j h + R ι w j h' := by
  simp only [R, Pi.add_apply, finsum_add_distrib (fin hh) (fin hh'), mul_add]

theorem R_smul (j : ℕ) (c : ℂ_[p]) (_hh : Good h) : R ι w j (c • h) = c * R ι w j h := by
  simp only [R, Pi.smul_apply, smul_eq_mul, ← mul_finsum _ c]; ring

theorem R_norm (hι : ∀ n : ℕ, ‖ι (idx w n)‖ = 1) (j : ℕ) (hh : Good h) {r : ℝ} (r0 : 0 ≤ r)
    (hr : ∀ x, ‖h x‖ ≤ r) : ‖R ι w j h‖ ≤ r := by
  rw [R, norm_mul, norm_inv, hι, inv_one, one_mul, finsum_eq_sum _ (fin hh)]
  exact IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg r0 fun q _ => hr _

theorem R_iota {f : w.adicCompletion K → ℂ} (hf : IsSchwartzWithLevels f) {n j : ℕ} (hn : Inv n f) (nj : n ≤ j) :
    R ι w j (fun x => ι (f x)) = ι (mean w f) := by
  have hj : Inv (j : ℤ) f := hn.mono (by exact_mod_cast nj)
  have e1 := mean_sum hf (Int.natCast_nonneg j) hj
  have e2 := ι.toAddMonoidHom.map_finsum (f := fun q : w.adicCompletion K ⧸ B w j => f q.out) (finite_sum hf hj)
  simp only [RingHom.toAddMonoidHom_eq_coe, AddMonoidHom.coe_coe] at e2
  rw [R, ← e2, ← e1, map_mul, inv_mul_cancel_left₀ ((map_ne_zero ι).2 (idx_ne _))]

theorem Good.add (hh : Good h) (hh' : Good h') : Good (h + h') where
  supp x hx := by
    by_contra k
    exact hx (by simp [not_not.1 (mt (hh.supp x) k), not_not.1 (mt (hh'.supp x) k)])
  osc ε e0 := by
    obtain ⟨n, hn⟩ := hh.osc ε e0
    obtain ⟨m, hm⟩ := hh'.osc ε e0
    refine ⟨max n m, fun x y hy => ?_⟩
    simp only [Pi.add_apply, add_sub_add_comm]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le
      (hn x y (B_mono (by exact_mod_cast le_max_left n m) hy))
      (hm x y (B_mono (by exact_mod_cast le_max_right n m) hy)))

theorem Good.zero : Good (0 : w.adicCompletion K → ℂ_[p]) := ⟨by simp, fun ε e0 => ⟨0, by simp [e0.le]⟩⟩

theorem Good.smul (c : ℂ_[p]) (hh : Good h) : Good (c • h) where
  supp x hx := hh.supp x fun k => hx (by simp [k])
  osc ε e0 := by
    obtain ⟨n, hn⟩ := hh.osc (ε / (‖c‖ + 1)) (by positivity)
    refine ⟨n, fun x y hy => ?_⟩
    simp only [Pi.smul_apply, smul_eq_mul, ← mul_sub, norm_mul]
    calc ‖c‖ * ‖h (x + y) - h x‖ ≤ (‖c‖ + 1) * (ε / (‖c‖ + 1)) :=
          mul_le_mul (by simp) (hn x y hy) (norm_nonneg _) (by positivity)
      _ = ε := mul_div_cancel₀ _ (by positivity)

theorem Good.sub (hh : Good h) (hh' : Good h') : Good (h - h') := by
  simpa [sub_eq_add_neg] using hh.add (hh'.smul (-1))

theorem good_iota {f : w.adicCompletion K → ℂ} (hf : IsSchwartzWithLevels f) (hs : ∀ x, f x ≠ 0 → x ∈ B w 0) :
    Good fun x => ι (f x) := by
  obtain ⟨n, n0, hn⟩ := level hf
  exact ⟨fun x hx => hs x fun k => hx (by simp [k]),
    fun ε e0 => ⟨n.toNat, fun x y hy => by simp [hn x y (B_mono (by omega) hy), e0.le]⟩⟩

def app (n : ℕ) (h : w.adicCompletion K → ℂ_[p]) (x : w.adicCompletion K) : ℂ_[p] :=
  h (QuotientAddGroup.mk x : w.adicCompletion K ⧸ B w n).out

theorem app_le {ε : ℝ} {n : ℕ} (hn : ∀ x, ∀ y ∈ B w n, ‖h (x + y) - h x‖ ≤ ε) (x) : ‖h x - app n h x‖ ≤ ε := by
  obtain ⟨⟨y, hy⟩, e⟩ := QuotientAddGroup.mk_out_eq_add (B w n) x
  rw [norm_sub_rev, app, e]; exact hn x y hy

theorem app_eq (n : ℕ) (hh : Good h) :
    app n h = fun x => ∑ q ∈ (fin (j := n) hh).toFinset, h q.out * ι (e w q.out n x) := by
  funext x
  rw [Finset.sum_eq_single (x : w.adicCompletion K ⧸ B w n)]
  · have : x - (x : w.adicCompletion K ⧸ B w n).out ∈ B w n := by
      rw [← QuotientAddGroup.eq_iff_sub_mem, QuotientAddGroup.out_eq']
    simp [e, app, this]
  · intro q _ hq
    have : x - q.out ∉ B w n := fun hm => hq (by
      rw [← QuotientAddGroup.eq_iff_sub_mem, QuotientAddGroup.out_eq'] at hm
      exact hm.symm)
    simp [e, this]
  · intro hq
    simp only [Set.Finite.mem_toFinset, Function.mem_support, not_not] at hq
    simp [hq]

theorem good_app (n : ℕ) (hh : Good h) : Good (app n h) where
  supp x hx := by
    obtain ⟨⟨y, hy⟩, e⟩ := QuotientAddGroup.mk_out_eq_add (B w n) x
    have := hh.supp _ hx
    rw [e] at this
    simpa using (B w 0).sub_mem this (B_mono (Int.natCast_nonneg n) hy)
  osc ε e0 := ⟨n, fun x y hy => by simp [app, QuotientAddGroup.mk_add_of_mem x hy, e0.le]⟩

theorem R_app {n j : ℕ} (nj : n ≤ j) (hh : Good h) : R ι w j (app n h) = R ι w n h := by
  set F := (fin (j := n) hh).toFinset with hF
  have supp {q : w.adicCompletion K ⧸ B w n} (hq : q ∈ F) (x) (hx : e w q.out n x ≠ 0) : x ∈ B w 0 := by
    have m : x - q.out ∈ B w n := by by_contra k; exact hx (if_neg k)
    simpa using (B w 0).add_mem (hh.supp _ ((fin hh).mem_toFinset.1 hq)) (B_mono (Int.natCast_nonneg n) m)
  have cl : ∀ G : Finset (w.adicCompletion K ⧸ B w n), G ⊆ F →
      Good (fun x => ∑ q ∈ G, h q.out * ι (e w q.out n x)) ∧
        R ι w j (fun x => ∑ q ∈ G, h q.out * ι (e w q.out n x)) = (∑ q ∈ G, h q.out) * ι (vol w n) := by
    intro G
    induction G using Finset.cons_induction with
    | empty => exact fun _ => ⟨by simp only [Finset.sum_empty]; exact Good.zero, by simp [R]⟩
    | cons q G hq ih =>
      intro hs
      obtain ⟨g, e1⟩ := ih (fun x hx => hs (Finset.mem_cons_of_mem hx))
      have g1 := (good_iota (ι := ι) (sc_e _ _) (supp (hs (Finset.mem_cons_self q G)))).smul (h q.out)
      simp only [Finset.sum_cons]
      refine ⟨g1.add g, (R_add j g1 g).trans ?_⟩
      rw [e1, R_smul j _ (good_iota (sc_e _ _) (supp (hs (Finset.mem_cons_self q G)))), R_iota (sc_e _ _) (inv_e _ _) nj,
        mean_e_shift, add_mul]
      rfl
  rw [app_eq (ι := ι) n hh, (cl F subset_rfl).2, R, finsum_eq_sum _ (fin hh), ← hF, mul_comm (ι _)⁻¹]
  congr 1
  rw [← map_inv₀]
  congr 1
  refine eq_inv_of_mul_eq_one_right ?_
  rw [vol, mean_sum (sc_e _ _) (Int.natCast_nonneg n) (inv_e _ _), finsum_eq_single _ (0 : w.adicCompletion K ⧸ B w n)]
  · have := (QuotientAddGroup.eq_zero_iff _).1 (QuotientAddGroup.out_eq' (0 : w.adicCompletion K ⧸ B w n))
    simp [e, this]
  · intro q hq
    have : q.out ∉ B w n := fun k => hq (by rw [← QuotientAddGroup.out_eq' q]; exact (QuotientAddGroup.eq_zero_iff _).2 k)
    simp [e, this]

theorem app_bound (n : ℕ) {r : ℝ} (hr : ∀ x, ‖h x‖ ≤ r) (x) : ‖app n h x‖ ≤ r := hr _

section limit
variable (hι : ∀ n : ℕ, ‖ι (idx w n)‖ = 1)
include hι

theorem R_close {ε : ℝ} (e0 : 0 ≤ ε) {n j : ℕ} (nj : n ≤ j) (hh : Good h)
    (hn : ∀ x, ∀ y ∈ B w n, ‖h (x + y) - h x‖ ≤ ε) : ‖R ι w j h - R ι w n h‖ ≤ ε := by
  have g := hh.sub (good_app n hh)
  have : R ι w j h = R ι w j (h - app n h) + R ι w n h := by
    rw [← R_app nj hh, ← R_add j g (good_app n hh), sub_add_cancel]
  rw [this, add_sub_cancel_right]
  exact R_norm hι j g e0 (app_le hn)

theorem tendsto_R (hh : Good h) : Tendsto (fun j => R ι w j h) atTop (𝓝 (I ι w h)) := by
  refine CauchySeq.tendsto_limUnder (Metric.cauchySeq_iff'.2 fun ε e0 => ?_)
  obtain ⟨n, hn⟩ := hh.osc (ε / 2) (by positivity)
  exact ⟨n, fun j nj => by rw [dist_eq_norm]; linarith [R_close hι (by positivity) nj hh hn]⟩

theorem I_le (hh : Good h) {r : ℝ} (r0 : 0 ≤ r) (hr : ∀ x, ‖h x‖ ≤ r) : ‖I ι w h‖ ≤ r :=
  le_of_tendsto (tendsto_R hι hh).norm (Eventually.of_forall fun j => R_norm hι j hh r0 hr)

theorem I_add (hh : Good h) (hh' : Good h') : I ι w (h + h') = I ι w h + I ι w h' :=
  tendsto_nhds_unique ((tendsto_R hι (hh.add hh')).congr fun j => R_add j hh hh')
    ((tendsto_R hι hh).add (tendsto_R hι hh'))

theorem I_smul (c : ℂ_[p]) (hh : Good h) : I ι w (c • h) = c * I ι w h :=
  tendsto_nhds_unique ((tendsto_R hι (hh.smul c)).congr fun j => R_smul j c hh) ((tendsto_R hι hh).const_mul c)

theorem I_sub (hh : Good h) (hh' : Good h') : I ι w (h - h') = I ι w h - I ι w h' :=
  eq_sub_of_add_eq (by rw [← I_add hι (hh.sub hh') hh', sub_add_cancel])

theorem I_iota {f : w.adicCompletion K → ℂ} (hf : IsSchwartzWithLevels f) (hs : ∀ x, f x ≠ 0 → x ∈ B w 0) :
    I ι w (fun x => ι (f x)) = ι (mean w f) := by
  obtain ⟨n, n0, hn⟩ := level hf
  lift n to ℕ using n0
  exact tendsto_nhds_unique (tendsto_R hι (good_iota hf hs))
    (tendsto_const_nhds.congr' ((eventually_ge_atTop n).mono fun j nj => (R_iota hf hn nj).symm))

theorem I_diff {ε : ℝ} (e0 : 0 ≤ ε) (hh : Good h) (hh' : Good h') (d : ∀ x, ‖h x - h' x‖ ≤ ε) :
    ‖I ι w h - I ι w h'‖ ≤ ε := by rw [← I_sub hι hh hh']; exact I_le hι (hh.sub hh') e0 d

theorem I_lin {α : Type} (F : Finset α) (c : α → ℂ_[p]) (f : α → w.adicCompletion K → ℂ) (hf : ∀ a ∈ F, IsSchwartzWithLevels (f a))
    (hs : ∀ a ∈ F, ∀ x, f a x ≠ 0 → x ∈ B w 0) :
    Good (fun x => ∑ a ∈ F, c a * ι (f a x)) ∧
      I ι w (fun x => ∑ a ∈ F, c a * ι (f a x)) = ∑ a ∈ F, c a * ι (mean w (f a)) := by
  induction F using Finset.cons_induction with
  | empty =>
    refine ⟨by simp only [Finset.sum_empty]; exact Good.zero, ?_⟩
    simpa using tendsto_nhds_unique (tendsto_R hι (h := fun _ => 0) Good.zero) (by simp [R])
  | cons a F ha ih =>
    obtain ⟨g, e1⟩ := ih (fun x hx => hf x (Finset.mem_cons_of_mem hx)) fun x hx => hs x (Finset.mem_cons_of_mem hx)
    have ma := Finset.mem_cons_self a F (h := ha)
    have g1 := (good_iota (ι := ι) (hf a ma) (hs a ma)).smul (c a)
    simp only [Finset.sum_cons]
    refine ⟨g1.add g, (I_add hι g1 g).trans ?_⟩
    rw [e1, I_smul hι _ (good_iota (hf a ma) (hs a ma)), I_iota hι (hf a ma) (hs a ma)]

omit hι in
theorem e_sub {q : w.adicCompletion K} {n : ℕ} (hq : q ∈ B w 0) {x : w.adicCompletion K} (hx : e w q n x ≠ 0) :
    x ∈ B w 0 := by
  have m : x - q ∈ B w n := by by_contra k; exact hx (if_neg k)
  simpa using (B w 0).add_mem hq (B_mono (Int.natCast_nonneg n) m)

theorem I_psi_le {ε : ℝ} (e0 : 0 ≤ ε) {d : ℤ} (hd : ∀ x ∈ B w d, localAdditiveCharacter w x = 1) (hd' : ∃ x ∈ B w (d - 1), localAdditiveCharacter w x ≠ 1)
    {n : ℕ} (hh : Good h) (hn : ∀ x, ∀ y ∈ B w n, ‖h (x + y) - h x‖ ≤ ε) {a : w.adicCompletion K} (ha : a ∉ B w (d - n))
    (hψ : ∀ x, ‖ι (localAdditiveCharacter w (a * x))‖ ≤ 1) (hg : Good fun x => h x * ι (localAdditiveCharacter w (a * x))) :
    ‖I ι w (fun x => h x * ι (localAdditiveCharacter w (a * x)))‖ ≤ ε := by
  have e1 : (fun x => app n h x * ι (localAdditiveCharacter w (a * x))) = fun x =>
      ∑ q ∈ (fin (j := n) hh).toFinset, h q.out * ι (e w q.out n x * localAdditiveCharacter w (a * x)) := by
    funext x; rw [app_eq (ι := ι) n hh, Finset.sum_mul]; simp [mul_assoc]
  obtain ⟨g, e2⟩ := I_lin hι (fin (j := n) hh).toFinset (fun q => h q.out) (fun q x => e w q.out n x * localAdditiveCharacter w (a * x))
    (fun q _ => sc_psi (sc_e _ _) a) fun q hq x hx =>
      e_sub (hh.supp _ ((fin hh).mem_toFinset.1 hq)) (left_ne_zero_of_mul hx)
  have z : ∀ q : w.adicCompletion K, mean w (fun x => e w q n x * localAdditiveCharacter w (a * x)) = 0 := fun q => by
    have := congrFun (fourier_e hd hd' q (n : ℤ)) a
    rw [ArtinAllFieldsProofs.Z.fourier, show e w 0 (d - n) a = 0 by simp [e, ha], zero_mul, mul_zero] at this
    exact (mul_eq_zero.1 this).resolve_left (sd_ne w)
  simp only [z, map_zero, mul_zero, Finset.sum_const_zero] at e2
  rw [← sub_zero (I ι w _), ← e2]
  refine I_diff hι e0 hg g fun x => ?_
  rw [← congrFun e1 x, ← sub_mul, norm_mul]
  simpa using mul_le_mul (app_le hn x) (hψ x) (norm_nonneg _) e0

omit hι in
theorem mem_mul {u x : w.adicCompletion K} (hu : Valued.v u = 1) {j : ℤ} : u * x ∈ B w j ↔ x ∈ B w j := by
  rw [mem_B, mem_B, map_mul, hu, one_mul]

theorem I_unit {u : w.adicCompletion K} (hu : Valued.v u = 1) (hh : Good h) :
    Good (fun x => h (u * x)) ∧ I ι w (fun x => h (u * x)) = I ι w h := by
  have u0 : u ≠ 0 := fun k => by simp [k] at hu
  have gu : ∀ {f : w.adicCompletion K → ℂ_[p]}, Good f → Good fun x => f (u * x) := fun {f} hf =>
    { supp := fun x hx => (mem_mul hu).1 (hf.supp _ hx)
      osc := fun ε e0 => (hf.osc ε e0).imp fun n hn x y hy => by
        rw [mul_add]; exact hn _ _ ((mem_mul hu).2 hy) }
  refine ⟨gu hh, eq_of_forall_dist_le fun ε e0 => ?_⟩
  obtain ⟨n, hn⟩ := hh.osc ε e0
  have he : ∀ q x, e w q n (u * x) = e w (u⁻¹ * q) n x := fun q x => by
    have : u * x - q = u * (x - u⁻¹ * q) := by rw [mul_sub, mul_inv_cancel_left₀ u0]
    unfold ArtinAllFieldsLemmas.TateLocalFunctionalEquation.e; rw [this]; exact if_congr (mem_mul hu) rfl rfl
  have ea : I ι w (fun x => app n h (u * x)) = I ι w (app n h) := by
    simp only [app_eq (ι := ι) n hh, he]
    have sq := fun q (hq : q ∈ (fin (j := n) hh).toFinset) => hh.supp _ ((fin hh).mem_toFinset.1 hq)
    rw [(I_lin hι _ _ _ (fun q _ => sc_e _ _) fun q hq x hx =>
        e_sub ((mem_mul hu).1 (by rw [mul_inv_cancel_left₀ u0]; exact sq q hq)) hx).2,
      (I_lin hι _ _ _ (fun q _ => sc_e _ _) fun q hq x hx => e_sub (sq q hq) hx).2]
    exact Finset.sum_congr rfl fun q _ => by rw [mean_e_shift, mean_e_shift q.out]
  have a1 := I_diff hι e0.le (gu hh) (gu (good_app n hh)) fun x => app_le hn (u * x)
  have a2 := I_diff hι e0.le (good_app n hh) hh fun x => (norm_sub_rev _ _).trans_le (app_le hn x)
  rw [dist_eq_norm, ← sub_add_sub_cancel _ (I ι w fun x => app n h (u * x))]
  exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le a1 (by rwa [ea]))

end limit

theorem localAddChar_nsmul (n : ℕ) (x : w.adicCompletion K) : localAdditiveCharacter w (n • x) = localAdditiveCharacter w x ^ n := by
  induction n with
  | zero => simp [localAdditiveCharacter_zero]
  | succ n ih => rw [succ_nsmul, localAdditiveCharacter_add, ih, pow_succ]

theorem norm_localAddChar_eq_one (ι : ℂ →+* ℂ_[p]) (x : w.adicCompletion K) : ‖ι (localAdditiveCharacter w x)‖ = 1 := by
  obtain ⟨d, hd, -⟩ := exists_cond w
  obtain ⟨j, hj⟩ := exists_mem_B x
  set j' := min j d
  have hj' : x ∈ B w j' := B_mono (min_le_left _ _) hj
  have : CompactSpace (B w j' : Set (w.adicCompletion K)) := isCompact_iff_compactSpace.1 (isCompact_B j')
  have : Finite (B w j' ⧸ (B w d).addSubgroupOf (B w j')) :=
    AddSubgroup.quotient_finite_of_isOpen _ ((isOpen_B d).preimage continuous_subtype_val)
  set N := ((B w d).addSubgroupOf (B w j')).index
  have h1 : ι (localAdditiveCharacter w x) ^ N = 1 := by
    rw [← map_pow, ← localAddChar_nsmul]
    have := hd _ (AddSubgroup.nsmul_index_mem ((B w d).addSubgroupOf (B w j')) ⟨x, hj'⟩)
    simp only [AddSubgroup.coe_subtype, AddSubmonoidClass.coe_nsmul] at this
    rw [this, map_one]
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) AddSubgroup.index_ne_zero_of_finite).1 (by rw [← norm_pow, h1, norm_one])

theorem idx_eq (n : ℕ) : idx w n = (ArtinAllFieldsProofs.Z.nrm K w : ℂ) ^ n := by
  have h : idx w n * vol w n = 1 := by
    rw [vol, mean_sum (sc_e _ _) (Int.natCast_nonneg n) (inv_e _ _), finsum_eq_single _ (0 : w.adicCompletion K ⧸ B w n)]
    · have := (QuotientAddGroup.eq_zero_iff _).1 (QuotientAddGroup.out_eq' (0 : w.adicCompletion K ⧸ B w n))
      simp [e, this]
    · intro q hq
      have : q.out ∉ B w n := fun k => hq (by rw [← QuotientAddGroup.out_eq' q]; exact (QuotientAddGroup.eq_zero_iff _).2 k)
      simp [e, this]
  rw [vol_eq, zpow_neg] at h
  simpa using (mul_inv_eq_one₀ (zpow_ne_zero _ (by exact_mod_cast (zero_lt_one.trans (nrm_one_lt (w := w))).ne'))).1 h

end ArtinAllFieldsLemmas.KatzMeasureSigmaExistence.Int
