import Gln.GaussianModel.FormsAsCovers.FormsAtInfinity.ThomForm.ShortForms
import Gln.GaussianModel.FormsAsCovers.FormsAtInfinity.ThomForm.Fibrewise
import Gln.GaussianModel.FormsAsCovers.FormsAtInfinity.ThomForm.ExplicitPotential
import Gln.GaussianModel.FormsAsCovers.FormsAtInfinity.Norm.RapidlyDecreasingForms

noncomputable section

namespace FormsAsCovers.Infinity.Thom

open Newton Finset Filter Topology
open Norm (Size by₁ Jet jet)
open Capelli (Mat leafForms Weights toForm HasCharacter NonResonant)
open scoped MatrixGroups

variable {n d κ N : ℕ} {ι : Type} {x : Point n} {U F : Forms n} {Q δ T : ℝ} {S : Set (Idx n → ℂ)} {ht : Mat n → ℝ} {f : Weights n} {V : ℕ → Forms n}

def part (k : Fin 4) (w : Jet n) : ExteriorFockSpace (Idx n) := ![w.1, w.2.1, w.2.2.1, w.2.2.2] k

def partOp : Fin 4 → FormOperator n := ![1, d₁, d₂, d₁ * d₂]

def partDeg : Fin 4 → ℕ := ![0, 1, 1, 2]

theorem isDifferentialOfDegree_partOp (k) : IsDifferentialOfDegree (partDeg k) (partOp k : FormOperator n) := by fin_cases k; exacts [.id, .one, .two, .both]
theorem part_sub (k) (v w : Jet n) : part k (v - w) = part k v - part k w := by fin_cases k <;> rfl

theorem part_jet {w} (hx : x ∈ dom n) (h : w =ᶠ[𝓝 x] U) (k) : part k (jet w x) = partOp k U x := by
  rw [Norm.jet_congr h]
  fin_cases k
  exacts [rfl, (d₁_apply U hx).symm, (d₂_apply U hx).symm, .symm ((d₁_apply _ hx).trans (congrArg (·.2.1)
    (Norm.jet_congr (eventually_of_mem (isOpen_dom.mem_nhds hx) fun _ => d₂_apply U))))]

def FaintJet (ht : Mat n → ℝ) (κ d : ℕ) (c : ι → ℝ) (w : ι → Point n → Jet n) : Prop := ∀ k, Faint ht κ (d + partDeg k) c fun i x => part k (w i x)

def Stable (T : ℝ) (V : ℕ → Forms n) : Prop := ∀ ⦃M N⦄, M ≤ N → ∀ x ∈ dom n, T * scale M < rho x → V N x = V M x

def stable (T : ℝ) (V : ℕ → Forms n) (x : Point n) : ExteriorFockSpace (Idx n) := V (sInf {M | T * scale M < rho x}) x

theorem Stable.near (h : Stable T V) (hx : x ∈ dom n) {M} (l : T * scale M < rho x) : stable T V =ᶠ[𝓝 x] V M :=
  eventually_of_mem ((isOpen_far _).mem_nhds ⟨hx, l⟩) fun y m =>
    (h (Nat.sInf_le m.2) y m.1 (Nat.sInf_mem (s := {M | T * scale M < rho y}) ⟨M, m.2⟩)).symm

theorem exists_scale (T) (p : 0 < rho x) : ∃ M, T * scale M < rho x :=
  (((tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).const_mul T).eventually_lt_const (by simpa)).exists

structure Regular (f : Weights n) (d : ℕ) (w : Point n → ExteriorFockSpace (Idx n)) : Prop where
  smooth : ∀ x ∈ dom n, 0 < rho x → ContDiffAt ℝ (⊤ : ℕ∞) w x
  leaf : IsLeafForm w
  degree (x : Point n) : HasDegree d (w x)
  fixed (γ) : Fixes γ f → ∀ x, rightF γ (w (rightAt γ x)) = w x

theorem rho_rescale (c d : ℂ) (x : Point n) : rho (rescale c d x) = ‖c * d‖ * rho x := by
  simp only [rho, Capelli.βC_rescale]
  change len (d • (βC · x)) * len (c • x.2.1) = _
  rw [len_smul, len_smul, norm_mul]; ring

theorem Stable.regular (h : Stable T V) (l : ∀ M, V M ∈ leafForms n d) (r : ∀ M γ, Fixes γ f → right γ (V M) = V M) : Regular f d (stable T V) :=
  ⟨fun x hx p => (exists_scale T p).elim fun M l => ((V M).smooth x hx).congr_of_eventuallyEq (h.near hx l),
    ⟨fun c d e a b x s => by simpa only [stable, rho_rescale, b, norm_pow, a, one_pow, one_mul] using (l _).1.invariant c d e a b x s,
      fun x => (l _).1.hol x, fun x => (l _).1.anti x⟩, fun x => (l _).2 x,
    fun γ z x => by rw [stable, ← right_apply, r _ γ z, show rho (rightAt γ x) = rho x by simp [rho]]; rfl⟩

def oneForm : Forms n := toForm (.of 1 fun _ _ => contDiffAt_const)

theorem oneForm_apply (hx : x ∈ dom n) : (oneForm : Forms n) x = exteriorUnit := by
  rw [oneForm, Capelli.toForm_apply _ hx]; erw [Weights.of_apply hx.2]; simp

theorem thomAt_toForm (M) (f : Weights n) (x) : thomAt M (toForm f) x = f x.1 • thomAt M oneForm x := by
  let h : Coef n := .of (f ·.1) fun x hx => (f.smooth hx.2).comp x contDiffAt_fst
  have c : mul h * thom = thom * mul h :=
    thom_mem (S := .centralizer ℂ {mul h}) (fun b => by rintro _ rfl; simpa using (IsForm.coef h).swap b) _ rfl
  rw [show toForm f = mul h oneForm from Forms.ext fun x hx => by simp [hx, oneForm_apply]; rfl]
  simp only [thomAt, Module.End.mul_apply, dil_apply, ← map_smul]
  exact congrArg (fun B : FormOperator n => stretch _ (B oneForm _)) c.symm

theorem IsFlat.stable (h : IsFlat F) (p : 1 ≤ T) : Stable T (thomAt · F) := fun M N g x hx l => by
  simp only [← sub_eq_zero (a := thomAt N F x), ← Forms.sub_apply]
  rw [← sub_sub_sub_cancel_right _ _ (((n - 1 + 1) • (-fubiniStudyForm) ^ (n - 1) : FormOperator n) F), ← h.del_del_potentialAt, ← h.del_del_potentialAt, ← map_sub, ← map_sub]
  exact vanishes_op (B := Newton.del false * Newton.del true) (isOpen_far (scale M)) (ops_le (mul_mem (del_mem _) (del_mem _)))
    (fun x hx l => sub_eq_zero.2 (h.potentialAt_eq hx l g)) x hx ((le_mul_of_one_le_left (scale_pos M).le p).trans_lt l)

def Theta : Point n → ExteriorFockSpace (Idx n) := stable 1 (thomAt · oneForm)

theorem Theta_eq (hx : x ∈ dom n) {M} (l : scale M < rho x) : Theta x = thomAt M oneForm x :=
  (((isFlat_toForm _).stable le_rfl).near hx (by simpa)).eq_of_nhds

variable [NeZero n]

theorem Theta_size (M₀ R : ℝ) : ∃ C, ∀ S (x : Point n) Q δ, Scene S x Q δ → size x ≤ M₀ → rho x ≤ R →
    n = 1 ∨ Size S (2 * (n - 1)) (Theta x) (C * loss n (2 * (n - 1)) Q * min 1 (δ ^ 3 / rho x)) := by
  rcases eq_or_ne n 1 with z | z; · exact ⟨0, by simp [z]⟩
  obtain ⟨T, p, r⟩ := exists_ge_ge 1 R
  have e (M) : dil (scale M) (thomAt M oneForm) = thom (oneForm : Forms n) := by simp [thomAt, dil_dil]
  have t : Tubular (fun _ : Mat n => 1) T 1 (thomAt · oneForm) := ⟨by linarith,
    ((Bdd.const (ι := Unit) isOpen_dom (thom (oneForm : Forms n)).smooth).index default 1 (by simp)).congr fun a x _ => by
      have := LinearMap.congr_fun (sym_right (thomAt_good 0).1 a.1) oneForm
      have o : right a.1 oneForm = oneForm := Forms.ext fun x hx => by simp [right_apply, oneForm_apply, hx, rightF]
      simpa [e, o] using congrArg (· x) (by simpa [thomAt] using this : right a.1 (thom oneForm) = thom (right a.1 oneForm)),
    fun M x hx y l => e M ▸ value_thom hx y (p.trans_lt l) _⟩
  obtain ⟨C, C0, k⟩ := t.size isModerate_one (by simp) (by have := NeZero.ne n; omega) (fun M => IsDifferentialOfDegree.id.hor (good_leaf (thomAt_good M) _)) M₀
  refine ⟨C * (4 * (T + 1)), fun S x Q δ s l g => .inr ?_⟩
  obtain ⟨M, a⟩ := exists_annulus t.nonneg s.pos (by linarith)
  have q := scale_pos M; have := s.loss_pos (2 * (n - 1)); have := pow_pos s.small 3
  have : min 1 (2 * δ ^ 3 / scale M) ≤ 4 * (T + 1) * min 1 (δ ^ 3 / rho x) := by
    rw [mul_min_of_nonneg _ _ (by positivity)]
    refine min_le_min (by linarith) ?_
    rw [← mul_div_assoc, div_le_div_iff₀ q s.pos]; nlinarith [a.2]
  rw [Theta_eq s.mem (M := M) (by nlinarith [a.1])]
  exact (k M S x Q δ s l a).of_le (by simp only [add_zero, Pi.one_apply]; grw [this]; linarith)

def excess (T : ℝ) (U F : Forms n) (M : ℕ) : Forms n := normal T U F M - mul (cut (2 * T + 5)) (thomAt M F)

omit [NeZero n] in
theorem excess_stable (p : 0 ≤ T) (U) (f : Weights n) : Stable (T + 1) (excess T U (toForm f)) := fun M N g x hx l => by
  simp only [excess, Forms.sub_apply, mul_apply, normal_stable p _ _ g hx l, (isFlat_toForm f).stable (by linarith) g x hx l]

theorem cut_good : mul (cut T) ∈ good n 0 := mul_good
  (fun h d x hx => by simp only [cut_apply, rho, Capelli.rightInvariant_β _ h d x hx]; rfl) fun σ x => by simp [cut_apply, rho_rescale, σ.norm]

theorem excess_good (M) : d₁ * d₂ * greenForm T M - mul (cut (2 * T + 5)) * thomAt M ∈ good n ((n - 1 : ℕ), (n - 1 : ℕ)) :=
  sub_mem (good_mul (good_mul d₁_good d₂_good rfl) (sum_mem fun k _ => add_mem (kappa_good k) (good_mul (good_mul (l := 0)
    (good_mul (l := 0) (dil_good (by simp)) cut_good) (dil_good (by simp))) (remainder_good k) (zero_add _))))
    (good_mul cut_good (thomAt_good M) (zero_add _))

theorem excess_leaf (l : U ∈ leafForms n (2 * (n - 1))) (M) : excess T U (toForm f) M ∈ leafForms n (2 * (n - 1)) := by
  rw [excess, normal, add_sub_assoc]; exact add_mem l (good_leaf (excess_good M) f)

omit [NeZero n] in
theorem bulk_le {M R : ℝ} (hx : x ∈ dom n) (s : size x ≤ M) (l : rho x ≤ R) : bulk x ≤ 1 + (R * M) ^ 2 := by
  have p := norm_pos_iff.2 hx.1
  have a : ‖x.2.1‖⁻¹ ≤ M := le_trans (sub_nonneg.1 (by unfold size; ring_nf; positivity)) s
  have b : ‖x.2.1‖ ≤ len x.2.1 := (pi_norm_le_iff_of_nonneg (len_nonneg _)).2 (le_len _)
  have := len_nonneg (βC · x); have := (rho_nonneg x).trans l
  have : len (βC · x) ≤ R * M := by grw [← a, ← l, rho, ← b]; simp [p.ne']
  exact add_le_add le_rfl (Real.sqrt_le_iff.1 this).2

theorem excess_regular (p : 0 ≤ T) (l : U ∈ leafForms n (2 * (n - 1))) (r : ∀ γ, Fixes γ f → right γ U = U) :
    Regular f (2 * (n - 1)) (stable (T + 1) (excess T U (toForm f))) := by
  have g := excess_good (n := n) (T := T)
  refine (excess_stable p U f).regular (fun M => ?_) fun M γ z => ?_ <;> rw [excess, normal, add_sub_assoc]
  · exact add_mem l (good_leaf (g M) f)
  · rw [map_add, r γ z]
    exact congrArg _ ((LinearMap.congr_fun (sym_right (g M).1 γ) (toForm f)).trans
      (congrArg (d₁ * d₂ * greenForm T M - _ : FormOperator n) (right_toForm γ fun x _ => (z x.1).symm)))

theorem excess_faint (two : 2 ≤ n) (m : IsModerate N ht) (b : BoundedBy ht f) :
    ∃ T ≥ 0, FaintJet ht κ (2 * (n - 1)) 1 fun _ : Unit => jet (stable (T + 1) (excess T (W f) (toForm f))) := by
  have a : ∀ γ : SL(n, ℂ), ∃ g : Weights n, right γ (toForm f) = toForm g ∧ ∀ x ∈ invertibles n, g x = f (times x fun i j => γ i j) := fun γ => by
    have d (g : Mat n) : (Matrix.of (times g fun i j => γ i j)).det = (Matrix.of g).det := detAt_right γ (g, 0)
    have s (g : Mat n) (h : (Matrix.of g).det ≠ 0) : ContDiffAt ℝ (⊤ : ℕ∞) (fun g => f (times g fun i j => γ i j)) g :=
      ContDiffAt.comp (g := f) g (f.smooth (d g ▸ h)) (by unfold times; fun_prop)
    exact ⟨.of _ s, right_toForm γ fun x hx => Weights.of_apply hx.2, fun _ => Weights.of_apply⟩
  choose g r e using a
  have h := bdd_toForm ((b.bdd m).congr e)
  obtain ⟨T, w⟩ := (eventually_wide h).exists
  have p := (w 1).1
  have c {B : FormOperator n} {k} (b : B ∈ good n k) (γ U) : right γ (B U) = B (right γ U) := LinearMap.congr_fun (sym_right b.1 γ) U
  have one : g 1 = f := Weights.ext fun x hx => (e 1 x hx).trans (by congr 1; ext; simp [times, Matrix.one_apply])
  have fl := isFlat_toForm f
  have z (M) : Confined (T + 1) (dil (scale M) (normal T (W f) (toForm f) M)) := fun x hx => value_normal fl (one ▸ w 1) M hx (by simp [W])
  have t : Tubular ht (T + 1) rate fun M => normal T (W f) (toForm f) M - thomAt M (toForm f) := by
    have s (γ x) (hx : x ∈ dom n) := (isFlat_toForm (g γ)).residue_eq (V := W (g γ)) (w γ) two hx (by simp [W])
    have v : Bdd (dom n) _ fun γ => W (g γ) := (W_nice.bdd ((b.bdd m).congr e)).1
    have u (M) (F : Forms n) : dil (scale M) (thomAt M F) = thom F := by simp [thomAt, dil_dil]
    refine ⟨by linarith, (normal_tube (T := T) v h fun _ => isFlat_toForm _).congr fun a x hx => ?_, fun M x hx y l => ?_⟩
    · rw [Forms.sub_apply _ (residue ..), s _ x hx, sub_zero, c (dil_good (scale_ne _)), map_sub, c (thomAt_good _), map_sub, u, r]
      simp only [normal, greenForm, trimmed, W, LinearMap.comp_apply, LinearMap.sum_apply, LinearMap.add_apply, Module.End.mul_apply,
        map_add (right _), map_sum (right _), c source_good, c d₁_good, c d₂_good, c (kappa_good _), c (remainder_good _), c cut_good,
        c (dil_good (scale_ne _)), c (dil_good (inv_ne_zero (scale_ne _))), r]
    · rw [map_sub, map_sub, z M x hx y l, u, value_thom hx y (by linarith), sub_self]
  refine ⟨T, p, fun k M₀ => ?_⟩
  have D := isDifferentialOfDegree_partOp (n := n) k
  have l (M) : excess T (W f) (toForm f) M ∈ leafForms n (2 * (n - 1)) := excess_leaf (W_nice.leaf f) M
  obtain ⟨C, C0, inner⟩ := (t.op D).size m rate_pos (by omega) (fun M => D.hor (d := 2 * (n - 1)) (by
    simpa [excess] using sub_mem (add_mem (l M) (good_leaf (good_mul (cut_good (T := 2 * T + 5)) (thomAt_good M) (zero_add _)) f))
      (good_leaf (thomAt_good M) f))) M₀
  have y := sub_mem (W_nice.tame (ι := Unit) m b) (m.tame (fun _ => cut_within (T := 2 * T + 5) (by linarith) (thomAt 0 (toForm f)))
    ((((h.op (thom_mem IsForm.diffOps)).op (mul_mem_diffOps (cut (2 * T + 5)))).reindex Prod.snd).congr fun a x _ => by
      simp only [c cut_good, c (thomAt_good _), r]; simp [thomAt]))
  obtain ⟨E, E0, outer⟩ := (enough_faint (d := 2 * (n - 1) + partDeg k) n κ (by omega)).filter_mono
    (show pure (ops n : Set (FormOperator n)) ≤ _ by simp [enough]) (ht := ht) (c := 1) (U := fun _ : Unit => partOp k (excess T (W f) (toForm f) 0))
    (by simpa using m.nonneg) (fun B b M => by simpa [excess, normal, greenForm] using y _ (mul_mem b D.mem) M) (fun _ => D.hor (l 0)) M₀
  refine ⟨max (2 * C * (1 + (2 * (T + 2) * M₀) ^ 2) ^ κ) E, fun _ S x Q δ s g => ?_⟩
  have := s.loss_pos (2 * (n - 1) + partDeg k); have := m.nonneg x.1; have := one_le_bulk x; have := s.small
  simp only [Pi.one_apply, one_mul] at outer ⊢
  rcases le_or_gt (rho x) (2 * (T + 1 + 1)) with i | i
  · obtain ⟨M, a⟩ := exists_annulus t.nonneg s.pos i
    rw [part_jet s.mem (U := normal T (W f) (toForm f) M - thomAt M (toForm f))
      (((excess_stable p _ f).near s.mem (M := M) (by nlinarith [a.1, scale_pos M])).trans
        (((continuousOn_rho.continuousAt (isOpen_dom.mem_nhds s.mem)).eventually_le_const (u := 2 * T + 5) (by linarith)).mono
          fun y l => by simp [excess, cut_one l]))]
    have u : bulk x ≤ 1 + (2 * (T + 2) * M₀) ^ 2 := bulk_le s.mem g (by linarith)
    refine (inner M S x Q δ s g a).of_le (le_trans (b := C * loss n (2 * (n - 1) + partDeg k) Q * ht x.1 * (2 * δ)) ?_ ?_)
    · grw [← rate_min s.small M]; linarith
    · grw [← le_max_left, ← pow_le_pow_left₀ (by positivity) u κ]; exact le_of_eq (by field_simp)
  rw [part_jet s.mem ((excess_stable p _ f).near s.mem (M := 0) (by simp; linarith))]
  have q : 0 ≤ T + 1 := t.nonneg
  refine (outer () S x Q δ s g (Confined.drop (T := T + 1) (D.keeps (ι := Unit) (P := fun U => Confined (T + 1) (U ())) (fun U h => ?_)
    (U := fun _ => excess T (W f) (toForm f) 0) fun x hx y l => ?_) s.mem (by linarith))).of_le (by gcongr; simp)
  · have a (e) : Confined _ (del e _) := h.dd q (del_ideal e)
    have b (e) : Confined _ (theta e _) := h.dd q (theta_ideal e)
    constructor <;> intro x hx y l <;> simp [d₁, d₂, a _ x hx y l, b _ x hx y l]
  · have := value_thom hx y (by linarith) (toForm f)
    rw [excess, map_sub, show value x (normal T _ _ 0) = 0 by simpa using z 0 x hx y l]
    rw [value_eq] at this ⊢; simp [thomAt, this]

def tubeJet (T : ℝ) (f : Weights n) : Point n → Jet n := jet fun x => (cut T x * f x.1) • Theta x

structure Plain (S : Set (Idx n → ℂ)) (x : Point n) (Q : ℝ) : Prop where
  mem : x ∈ dom n
  one : 1 ≤ Q
  inv (a) : ∑ b, ‖coframe b a x‖ ≤ Q
  frame : ∃ i, x.2.1 i ≠ 0 ∧ ∀ a, Size S 1 (by₁ (Norm.lower x i a) exteriorUnit) Q

structure IsDiagonal (ht : Mat n → ℝ) (κ : ℕ) (f : Weights n) (T : ℝ) (ω : Point n → Jet n) : Prop where
  factor (M) : ∃ C, ∀ S x Q δ, Scene S x Q δ → size x ≤ M → ∃ a : Fin 3 → ExteriorFockSpace (Idx n),
    (ω x).2 = (by₁ (dyCovector true x) (a 0), by₁ (dyCovector false x) (a 1), by₁ (dyCovector true x) (by₁ (dyCovector false x) (a 2))) ∧
      ∀ i, Size S (2 * (n - 1)) (a i) (C * (loss n (2 * (n - 1)) Q * (ht x.1 / bulk x ^ κ)))
  uniform (M) : ∃ C, ∀ S x Q, Plain S x Q → size x ≤ M → ∃ a : Fin 3 → ExteriorFockSpace (Idx n),
    (ω x).2 = (by₁ (dyCovector true x) (a 0), by₁ (dyCovector false x) (a 1), by₁ (dyCovector true x) (by₁ (dyCovector false x) (a 2))) ∧
      ∀ i, Size S (2 * (n - 1)) (a i) (C * (Q ^ (4 * (n - 1)) * (ht x.1 / bulk x ^ κ)))
  faint : FaintJet ht κ (2 * (n - 1)) 1 fun _ : Unit => ω - tubeJet T f
  limit : ∃ w : ℕ → _, (∀ j, Regular f (2 * (n - 1)) (w j)) ∧ FaintJet ht κ (2 * (n - 1)) 1 (jet <| w ·) ∧
    FaintJet ht κ (2 * (n - 1)) scale fun j => ω - tubeJet T f - jet (w j)

end FormsAsCovers.Infinity.Thom
