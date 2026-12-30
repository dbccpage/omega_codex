import Gln.ArtinConjecture.SolubleLayers.PadicPeriods.Boundary.ConvergentRing
import Gln.ArtinConjecture.SolubleLayers.PadicPeriods.StationaryPhase.BanachRing

open Filter Topology WittVector

noncomputable section
namespace ArtinSoluble.P.Bdry
open Phase
variable {p : ℕ} [hp : Fact p.Prime] {C : Type} [NormedField C] [NormedAlgebra (PadicAlgCl p) C] {B : Boundary p C}
  {m n i : ℕ} {M : ℝ}

theorem teich_cauchy {R : Type} [NormedCommRing R] [NormOneClass R] [IsUltrametricDist R] (τ : Teich p B.T R) {u : ℕ → B.T}
    (h : CauchySeq u) (b : ∀ j, ‖u j‖ ≤ 1) : CauchySeq fun j => τ.tm (u j) := by
  obtain ⟨c, c0, hc⟩ := τ.cont
  simp only [Metric.cauchySeq_iff', dist_eq_norm] at h ⊢
  intro ε e
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one e τ.ε_lt
  exact (h _ (pow_pos c0 (p ^ n))).imp fun N h j l => (hc n _ _ (b _) (b _) (h j l).le).trans_lt hn

theorem exists_scale {u : ℕ → B.T} (h : CauchySeq u) : ∃ (c : B.T) (v : ℕ → B.T), CauchySeq v ∧ (∀ j, ‖v j‖ ≤ 1) ∧ u = fun j => c * v j := by
  by_cases! b : ∀ j, ‖u j‖ ≤ 1
  · exact ⟨1, u, h, b, by simp⟩
  obtain ⟨i, hi⟩ := b
  obtain ⟨M, hM⟩ := h.norm_bddAbove
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt M hi
  have : u i ^ n ≠ 0 := pow_ne_zero _ (norm_pos_iff.1 (one_pos.trans hi))
  exact ⟨u i ^ n, fun j => (u i ^ n)⁻¹ * u j, (uniformContinuous_const_smul (u i ^ n)⁻¹).comp_cauchySeq h, fun j => by
    rw [norm_mul, norm_inv, inv_mul_le_one₀ (norm_pos_iff.2 this), norm_pow]; exact (hM ⟨j, rfl⟩).trans hn.le, by
    simp only [mul_inv_cancel_left₀ this]⟩

theorem norm_sub_of_sharp {x y : B.T} (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1)
    (h : ‖B.sharp ((iterateFrobeniusEquiv B.T p n).symm x) - B.sharp ((iterateFrobeniusEquiv B.T p n).symm y)‖ ≤ (p : ℝ)⁻¹) :
    ‖x - y‖ ≤ (p : ℝ)⁻¹ ^ n := by
  have := B.ultraC
  rw [← root_pow n (x - y), norm_pow, map_sub, ← B.norm_sharp]
  exact (pow_le_pow_left₀ (norm_nonneg _) (nle ((norm_sub_rev _ _).trans_le
    ((B.teich 0).sub' (root_le_one.2 hx) (root_le_one.2 hy))) h) _).trans (qle (Nat.lt_pow_self hp.1.one_lt).le)

instance completeT : CompleteSpace B.T := Metric.complete_of_cauchySeq_tendsto fun u h => by
  have := B.ultraC; have := B.complete
  obtain ⟨c, v, hv, b, rfl⟩ := exists_scale h
  have : ∀ n, CauchySeq fun j => B.sharp ((iterateFrobeniusEquiv B.T p n).symm (v j)) := fun n => by
    refine teich_cauchy (B.teich 0) ?_ fun j => root_le_one.2 (b j)
    simp only [Metric.cauchySeq_iff', dist_eq_norm] at hv ⊢
    exact fun ε e => (hv _ (pow_pos e (p ^ n))).imp fun N h j l => lt_of_pow_lt_pow_left₀ (p ^ n) e.le (by
      rw [← map_sub, ← norm_pow, root_pow]; exact h j l)
  choose a ha using fun n => cauchySeq_tendsto_of_complete (this n)
  obtain ⟨x, hx⟩ := B.sharp_surj a fun n => tendsto_nhds_unique ((ha (n + 1)).pow p) <| (ha n).congr fun j => by
    rw [← map_pow]; congr 1
    rw [RingEquiv.symm_apply_eq, iterateFrobeniusEquiv_def, ← pow_mul, ← pow_succ', root_pow]
  have x1 : ‖x‖ ≤ 1 := (root_le_one (k := 0)).1 <| by
    rw [← B.norm_sharp, hx]; exact le_of_tendsto' (ha 0).norm fun j => (B.norm_sharp _).trans_le (root_le_one.2 (b j))
  refine ⟨c * x, .const_mul c (Metric.tendsto_nhds.2 fun ε e => ?_)⟩
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one e (q1 (p := p))
  filter_upwards [Metric.tendsto_nhds.1 (ha n) _ (q0 (p := p))] with j l
  rw [dist_eq_norm] at l ⊢
  exact (norm_sub_of_sharp (b j) x1 (by rw [hx]; exact l.le)).trans_lt hn

theorem close_sub {ι : Type} {l : Filter ι} {x y y' : ι → WittVector p B.T}
    (hx : ∀ k, (fun j => (x j).coeff k) =O[l] fun _ => (1 : ℝ)) (hy : ∀ k, (fun j => (y' j).coeff k) =O[l] fun _ => (1 : ℝ))
    (h : ∀ k, Tendsto (fun j => (y j).coeff k - (y' j).coeff k) l (𝓝 0)) (k : ℕ) :
    Tendsto (fun j => (x j - y j).coeff k - (x j - y' j).coeff k) l (𝓝 0) := by
  let Cl := fun u v : ι → B.T => v =O[l] (fun _ => (1 : ℝ)) ∧ (fun j => u j - v j) =o[l] fun _ => (1 : ℝ)
  have key : ∀ (u v : ι → Fin 2 × ℕ → B.T), (∀ s, Cl (u · s) (v · s)) → ∀ P : MvPolynomial (Fin 2 × ℕ) ℤ,
      Cl (fun j => MvPolynomial.aeval (u j) P) fun j => MvPolynomial.aeval (v j) P := fun u v h P => by
    induction P using MvPolynomial.induction_on with
    | C a => simp only [MvPolynomial.aeval_C]; exact ⟨Asymptotics.isBigO_const_one _ _ _, by simp [tendsto_const_nhds]⟩
    | add P Q a b => simp only [map_add]; exact ⟨a.1.add b.1, (a.2.add b.2).congr_left fun _ => by ring⟩
    | mul_X P s a =>
      simp only [map_mul, MvPolynomial.aeval_X]
      exact ⟨(a.1.mul (h s).1).congr_right fun _ => mul_one _,
        (((a.2.mul (h s).2).add (a.2.mul_isBigO (h s).1)).add (a.1.mul_isLittleO (h s).2)).congr (fun _ => by ring) fun _ => mul_one _⟩
  simp only [sub_coeff, peval]
  refine (Asymptotics.isLittleO_one_iff ℝ).1 (key _ _ (Prod.forall.2 (Fin.forall_fin_two.2 ⟨fun k => ?_, fun k => ?_⟩)) _).2
  exacts [⟨hx k, by simp [tendsto_const_nhds]⟩, ⟨hy k, (Asymptotics.isLittleO_one_iff ℝ).2 (h k)⟩]

variable (B m) in
def convRing : Subring (WittVector p B.T) where
  carrier := {x | B.Conv m x}
  mul_mem' a b := ((gr a).mul (gr b)).conv
  one_mem' := ConvergentRingGraph.one.conv
  add_mem' a b := ((gr a).add (gr b)).conv
  zero_mem' := ConvergentRingGraph.zero.conv
  neg_mem' a := (gr a).neg.conv

variable (B m) in
def BoundaryBanachRing : Type := convRing B m
instance : CommRing (BoundaryBanachRing B m) := inferInstanceAs (CommRing (convRing B m))
def inc : BoundaryBanachRing B m →+* WittVector p B.T := (convRing B m).subtype
theorem conv_inc (x : BoundaryBanachRing B m) : B.Conv m (inc x) := x.2
theorem inc_inj : Function.Injective (inc (B := B) (m := m)) := Subtype.val_injective

def sz (x : BoundaryBanachRing B m) : ℝ := ⨆ i, B.term m (inc x) i
theorem sz_le {x : BoundaryBanachRing B m} : sz x ≤ M ↔ Bd m M (inc x) := ciSup_le_iff (Tendsto.bddAbove_range (conv_inc x))
theorem bd_sz (x : BoundaryBanachRing B m) : Bd m (sz x) (inc x) := sz_le.1 le_rfl
theorem size_pow_le_of_bound {x : BoundaryBanachRing B m} (h : Bd m M (inc x)) : sz x ^ p ^ m ≤ M ^ p ^ m := pow_le_pow_left₀ (bd_sz x).nonneg (sz_le.2 h) _
theorem size_pow_add_le_max (x y : BoundaryBanachRing B m) : sz (x + y) ^ p ^ m ≤ max (sz x ^ p ^ m) (sz y ^ p ^ m) := by
  obtain h | h := le_total (sz x) (sz y)
  exacts [le_max_of_le_right (size_pow_le_of_bound (((bd_sz x).mono h).add (bd_sz y))), le_max_of_le_left (size_pow_le_of_bound ((bd_sz x).add ((bd_sz y).mono h)))]

instance : NormedCommRing (BoundaryBanachRing B m) where
  toNormedRing := RingNorm.toNormedRing
    { toFun x := sz x ^ p ^ m
      map_zero' := by rw [le_antisymm ((sz_le (x := (0 : BoundaryBanachRing B m))).2 (.zero le_rfl)) (bd_sz _).nonneg, zero_pow (NeZero.ne _)]
      add_le' x y := (size_pow_add_le_max x y).trans (max_le_add_of_nonneg (pow_nonneg (bd_sz _).nonneg _) (pow_nonneg (bd_sz _).nonneg _))
      neg' x := le_antisymm (size_pow_le_of_bound (bd_sz x).neg) (size_pow_le_of_bound (by simpa using (bd_sz (-x)).neg))
      mul_le' x y := (size_pow_le_of_bound ((bd_sz x).mul (bd_sz y))).trans (mul_pow _ _ _).le
      eq_zero_of_map_eq_zero' x h := inc_inj <| digit_ext fun i => by
        simpa [term_eq, hp.1.ne_zero] using le_antisymm (sz_le.1 (eq_zero_of_pow_eq_zero h).le i) term_nonneg }
  mul_comm := mul_comm

theorem norm_le_iff {x : BoundaryBanachRing B m} (h : 0 ≤ M) : ‖x‖ ≤ M ^ p ^ m ↔ Bd m M (inc x) :=
  (pow_le_pow_iff_left₀ (bd_sz x).nonneg h (NeZero.ne _)).trans sz_le

def tch : B.T →*₀ BoundaryBanachRing B m where
  toFun c := ⟨teichmuller p c, (ConvergentRingGraph.tch c).conv⟩
  map_zero' := inc_inj (teichmuller_zero p)
  map_one' := inc_inj (teichmuller p).map_one
  map_mul' a b := inc_inj ((teichmuller p).map_mul a b)

theorem norm_tch_eq (c : B.T) : ‖(tch c : BoundaryBanachRing B m)‖ = ‖c‖ := by
  rw [← B.norm_teichmuller_pow m c]
  refine congrArg (· ^ p ^ m) (le_antisymm (sz_le.2 (.tch c)) ?_)
  simpa [term_eq, digit_teichmuller] using show B.term m (teichmuller p c) 0 ≤ _ from bd_sz (tch c : BoundaryBanachRing B m) 0

instance : NormOneClass (BoundaryBanachRing B m) := ⟨by simpa using norm_tch_eq (m := m) (1 : B.T)⟩
instance : IsUltrametricDist (BoundaryBanachRing B m) := IsUltrametricDist.isUltrametricDist_of_forall_norm_add_le_max_norm size_pow_add_le_max

theorem norm_coeff (x : WittVector p B.T) : ‖x.coeff i‖ = ((B.term m x i / (p : ℝ)⁻¹ ^ i) ^ p ^ m) ^ p ^ i := by
  rw [term_eq, mul_div_cancel_left₀ _ (pow_pos q0 _).ne', B.norm_teichmuller_pow, ← norm_pow, digit_pow]

theorem term_le_iff {x : WittVector p B.T} (h : 0 ≤ M) : B.term m x i ≤ M ↔ ‖x.coeff i‖ ≤ ((M / (p : ℝ)⁻¹ ^ i) ^ p ^ m) ^ p ^ i := by
  have := term_nonneg (n := m) (x := x) (i := i)
  rw [norm_coeff (m := m), ← pow_mul, ← pow_mul, pow_le_pow_iff_left₀ (by positivity) (by positivity) (NeZero.ne _),
    div_le_div_iff_of_pos_right (pow_pos q0 _)]

instance : CompleteSpace (BoundaryBanachRing B m) := Metric.complete_of_cauchySeq_tendsto fun u h => by
  have le : ∀ (x : BoundaryBanachRing B m) k, ‖(inc x).coeff k‖ ≤ (‖x‖ / ((p : ℝ)⁻¹ ^ k) ^ p ^ m) ^ p ^ k := fun x k => by
    have := (term_le_iff (bd_sz x).nonneg).1 (bd_sz x k)
    rwa [div_pow (sz x)] at this
  obtain ⟨M, hM⟩ := h.norm_bddAbove
  have : ∀ k, CauchySeq fun j => (inc (u j)).coeff k := fun k => by
    simp only [cauchySeq_iff_tendsto_dist_atTop_0, dist_eq_norm'] at h ⊢
    simpa using (close_sub (l := atTop) (x := fun j : ℕ × ℕ => inc (u j.1)) (y := fun j => inc (u j.1 - u j.2)) (y' := fun _ => 0)
      (fun k => (Asymptotics.isBigO_one_iff ℝ).2 (isBoundedUnder_of ⟨(M / ((p : ℝ)⁻¹ ^ k) ^ p ^ m) ^ p ^ k, fun j =>
        (le _ k).trans (by gcongr; exact hM ⟨_, rfl⟩)⟩)) (fun _ => Asymptotics.isBigO_const_one _ _ _)
      (fun k => by
        simp only [zero_coeff, sub_zero]
        refine squeeze_zero_norm (fun j => le _ k) ?_
        simpa only [norm_sub_rev, zero_div, zero_pow (NeZero.ne (p ^ k))] using (h.div_const (((p : ℝ)⁻¹ ^ k) ^ p ^ m)).pow (p ^ k)) k).norm
  choose a ha using fun k => cauchySeq_tendsto_of_complete (this k)
  have key : ∀ ε > 0, ∀ᶠ j in atTop, Bd m ε (mk p a - inc (u j)) := fun ε e => by
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.1 h _ (pow_pos e (p ^ m))
    filter_upwards [eventually_ge_atTop N] with j l
    rw [← neg_sub]
    refine Bd.neg fun k => (term_le_iff e.le).2 (le_of_tendsto (tendsto_sub_nhds_zero_iff.1 <|
      close_sub (l := atTop) (x := fun _ => inc (u j)) (y := fun j => inc (u j)) (y' := fun _ => mk p a)
        (fun _ => Asymptotics.isBigO_const_one _ _ _) (fun _ => Asymptotics.isBigO_const_one _ _ _)
        (fun k => tendsto_sub_nhds_zero_iff.2 (ha k)) k).norm ?_)
    filter_upwards [eventually_ge_atTop N] with j' l'
    exact (term_le_iff e.le).1 ((norm_le_iff e.le).1 ((dist_eq_norm _ _).ge.trans (hN j l j' l').le) k)
  obtain ⟨x, hx⟩ : ∃ x : BoundaryBanachRing B m, inc x = mk p a := ⟨⟨_, (conv_of_lim (fun j => gr (conv_inc (u j))) key).1⟩, rfl⟩
  have := (null_of (l := atTop) (fun j => (bd_sz (u j - x)).nonneg) fun ε e => (key ε e).mono fun j h =>
    sz_le.2 (by simpa [hx] using h.neg)).pow (p ^ m)
  rw [zero_pow (NeZero.ne _)] at this
  exact ⟨x, tendsto_iff_norm_sub_tendsto_zero.2 this⟩

theorem bd_of_pow {x : WittVector p B.T} {r : ℝ} (l : m ≤ n) (h : ∀ i, B.term m x i ^ p ^ m ≤ r) (h0 : 0 ≤ M) (g : r ≤ M ^ p ^ n) :
    Bd n M x := fun i => le_of_pow_le_pow_left₀ (NeZero.ne _) h0 ((term_pow_le l).trans ((h i).trans g))

theorem term_le_norm (x : BoundaryBanachRing B m) (i : ℕ) : B.term m (inc x) i ^ p ^ m ≤ ‖x‖ := pow_le_pow_left₀ term_nonneg (bd_sz x i) _

variable (B m) in
def banach : B.Banach m where
  R := BoundaryBanachRing B m
  τ :=
    { tm := tch
      e := 1
      e_pos := one_pos
      normTeichmuller₂ x := by rw [Real.rpow_one]; exact norm_tch_eq x
      ε := (p : ℝ)⁻¹ ^ p ^ m
      ε_pos := pow_pos q0 _
      ε_lt := pow_lt_one₀ q0.le q1 (NeZero.ne _)
      norm_p := (norm_le_iff q0.le).2 (by simpa using (Bd.tch (n := m) (1 : B.T)).mul_p)
      add x y := by
        refine (size_pow_le_of_bound (Bd.teichmuller_add_sub_bound x y)).trans ?_
        rw [mul_pow, norm_tch_eq, norm_tch_eq]
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        obtain h | h := max_choice ‖B.tm m x‖ ‖B.tm m y‖ <;> simp [h, B.norm_teichmuller_pow] }
  e_eq := rfl
  ε_eq := rfl
  incl := inc
  conv := conv_inc
  term_le := term_le_norm
  ι n h :=
    have g := fun x : BoundaryBanachRing B m => gr (conv_mono h (conv_inc x))
    ⟨⟨⟨fun x => B.ιW n (inc x), ConvergentRingGraph.one.eq⟩, fun x y => ((g x).mul (g y)).eq⟩, ConvergentRingGraph.zero.eq, fun x y => ((g x).add (g y)).eq⟩
  ι_eq _ _ _ := rfl
  iota_teichmuller _ _ x := (ConvergentRingGraph.tch x).eq
  norm_ι n h x :=
    have e := Real.rpow_inv_natCast_pow (norm_nonneg x) (NeZero.ne (p ^ n))
    (pow_le_pow_left₀ (norm_nonneg _) ((bd_of_pow h (term_le_norm x) (by positivity) e.ge).norm (gr (conv_mono h (conv_inc x)))) _).trans e.le

end ArtinSoluble.P.Bdry
