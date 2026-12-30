import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.ExplicitReciprocity.Residues.ResidueSymbols
import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.ExplicitReciprocity.PolarParts.Basic
import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.ExplicitReciprocity.Fractions.Main
import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.ExplicitReciprocity.Division.GeometricDecay
import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.ExplicitReciprocity.Fractions.Zeros
noncomputable section
namespace ArtinSoluble.C.Rec.Sh
open Filter Topology Disc
open scoped Matrix
variable {p : ℕ} [hp : Fact p.Prime] {ι κ X V Q : Type} [Fintype ι] [DecidableEq ι] [TopologicalSpace V] [CommRing Q] {D : Disc p ι X} {ρ ρ' : Rad ι}

variable (p) in
def rr (ρ : Rad ι) (i : ι) : ℝ := (p : ℝ) ^ (-ρ.w i)
lemma radius_pos₃ (ρ : Rad ι) (i) : 0 < rr p ρ i := Real.rpow_pos_of_pos (mod_cast hp.out.pos) _
lemma radius_lt_one₂ (ρ : Rad ι) (i) : rr p ρ i < 1 := Real.rpow_lt_one_of_one_lt_of_neg (mod_cast hp.out.one_lt) (neg_neg_of_pos (ρ.pos i))
variable (p ι) in
lemma eventually_rim_lt_radius {r : ℝ} (h : r < 1) : ∀ᶠ ρ in Rad.radiiTendToOne ι, ∀ i, r < rr p ρ i := eventually_all.2 fun i => by
  have t : Tendsto Rad.w (Rad.radiiTendToOne ι) (𝓝 0) := tendsto_comap
  exact ((tendsto_const_nhds (x := (p : ℝ))).rpow (tendsto_pi_nhds.1 t i).neg (.inl (mod_cast hp.out.ne_zero))).eventually_const_lt (by simpa using h)
lemma of_fractions {R N : Type} [CommRing R] [IsDomain R] [AddCommGroup N] (d : R → R → N) (L : FractionRing R →+ N)
    (h : ∀ g F x, F ≠ 0 → algebraMap R _ F * x = algebraMap R _ g → L x = d F g) {F} (F0 : F ≠ 0) :
    (∀ a b, d F (a + b) = d F a + d F b) ∧ ∀ c ≠ 0, ∀ g, d (c * F) (c * g) = d F g := by
  have e {F} (k : F ≠ 0) (g) := h g F _ k (mul_div_cancel₀ _ (by simpa))
  exact ⟨by simp [← e F0, add_div], fun c k g => by rw [← e F0, ← e (mul_ne_zero k F0), map_mul, map_mul, mul_div_mul_left _ _ (by simpa)]⟩
lemma exists_above [Finite κ] {a : κ → ℝ} {b : ℝ} (h0 : 0 < b) (h : ∀ i, a i < b) : ∃ r, r < b ∧ 0 ≤ r ∧ ∀ i, a i ≤ r :=
  ((eventually_ge_nhds h0).and (eventually_all.2 fun i => eventually_ge_nhds (h i))).exists_lt
lemma ne0 {F : D.hol} : F ≠ 0 ↔ F.1 ≠ 0 := by simp
lemma ord_one' : D.ord ρ 1 = 0 := by rw [← Ser.mon_zero (D := D), ord_mon]
lemma mem_spanRange_iff_mem_ideal [Fintype κ] {f : κ → D.hol} {g : D.hol} : g ∈ sp f ↔ g.1 ∈ D.ideal fun i => f i := by
  rw [Ideal.mem_span_range_iff_exists_fun, Disc.ideal, Submodule.mem_span_range_iff_exists_fun]
  exact exists_congr fun c => by rw [Subtype.ext_iff, AddSubmonoidClass.coe_finset_sum]; rfl

variable (D ρ) in
def free (s : Set ι) : Submonoid D.hol where
  carrier := {F | F ≠ 0 ∧ ∀ i ∈ s, D.ord ρ F i = 0}
  one_mem' := ⟨one_ne_zero, fun i _ => congrFun ord_one' i⟩
  mul_mem' {a b} h k := ⟨mul_ne_zero h.1 k.1, fun i m => by simp [ord_mul a.2 b.2 (ne0.1 h.1) (ne0.1 k.1), h.2 i m, k.2 i m]⟩
variable (D ρ ρ') in
def same : Submonoid D.hol where
  carrier := {F | F ≠ 0 ∧ D.ord ρ F = D.ord ρ' F}
  one_mem' := ⟨one_ne_zero, ord_one'.trans ord_one'.symm⟩
  mul_mem' {a b} h k := ⟨mul_ne_zero h.1 k.1, by simp [ord_mul a.2 b.2 (ne0.1 h.1) (ne0.1 k.1), h.2, k.2]⟩

variable (D ρ) in
def torus : Pol D.hol (M p ι) ι where
  d F g := D.polar ρ g F
  S i := free D ρ {i}ᶜ
  N := free D ρ .univ
  ne _ _ h := h.1
  neN _ h := h.1
  add _ h := (exists_pol D ρ).elim fun L e => (of_fractions (fun F g : D.hol => D.polar ρ g F) L e.1 h).1
  cancel _ h := (exists_pol D ρ).elim fun L e => (of_fractions (fun F g : D.hol => D.polar ρ g F) L e.1 h).2
  miss i := ⟨free D ρ {i}, fun _ h => ⟨h.1, fun l _ => h.2 l trivial⟩, fun l k _ h => ⟨h.1, fun a e => h.2 a fun z => k (z.symm.trans e)⟩,
    fun F h g => polar_eq_zero (h.2 i rfl) _⟩

variable {f : ι → D.hol} {g e w : D.hol} {α : M p ι} {v : V → X} {Ψ : V → ℂ_[p]}
lemma eventually_rim_torus_res (H : D.IsRes (fun i => f i) g α) : ∀ᶠ ρ in Rad.radiiTendToOne ι, (torus D ρ).Res f g α := by
  obtain ⟨-, -, P, h, A, hP, hA, h1, e, hg, rfl⟩ := H
  obtain ⟨a, B, -, hB, near⟩ := hP.exists_near (Ser.norm_p_pos (p := p))
  have int (i) : (B *ᵥ P) i ∈ D.int := sum_mem fun l _ => mul_mem (hB i l) (hP.1 l)
  have sys : D.IsSys (B *ᵥ P) := ⟨int, _, Ser.norm_p_lt (p := p), a, 1, norm_nonneg _,
    fun i l => by rw [Matrix.one_apply]; split_ifs <;> simp, by rwa [Matrix.one_mulVec]⟩
  replace near (i x) := (norm_sub_rev _ _).trans_le (near i x)
  obtain ⟨A', dA, mA⟩ := Div.exists_lift hA
  obtain ⟨B', dB, mB⟩ := Div.exists_lift fun i l => mem_hol (hB i l)
  lift h to D.hol using by simpa using add_mem (ReciprocityFractions.toHol h1 (Div.sys_hol hP)) (one_mem _)
  lift P to ι → D.hol using Div.sys_hol hP
  have mo (i) := IsMonic.eventually (D := D) (F := ((B' *ᵥ P) i).1) (a := Pi.single i (a.e i)) (by rw [mB, IsMonic, Ser.mon_single]; exact near i) (Subtype.prop _)
  filter_upwards [eventually_all.2 fun i => (mo i).2] with ρ o
  have m (i) : (B' *ᵥ P) i ∈ (torus D ρ).S i := ⟨ne0.2 (mo i).1, fun l k => by rw [o, Pi.single_eq_of_ne k]⟩
  refine ⟨h, B' *ᵥ P, B' * A', m, le_sat (mem_spanRange_iff_mem_ideal.2 (ReciprocityFractions.kills h1 hg)), ?_, ?_⟩
  · rw [← Matrix.mulVec_mulVec, show A' *ᵥ f = h • P from funext fun i => Subtype.ext ((mA f i).trans (e i).symm), Matrix.mulVec_smul]
  have op (J : Finset ι) : D.ord ρ (∏ i ∈ J, (B' *ᵥ P) i).1 = ∑ i ∈ J, Pi.single i (a.e i) := by
    induction J using Finset.cons_induction with
    | empty => exact ord_one'
    | cons i J k ih =>
      rw [Finset.prod_cons, Finset.sum_cons, ← ih, ← o]; exact ord_mul (Subtype.prop _) (Subtype.prop _) (mo i).1 (ne0.1 (Pol.prod_ne _ m J))
  change D.polar ρ _ _ = _
  rw [polar, op, Finset.univ_sum_single, SubmonoidClass.coe_finset_prod]; simp only [mB]
  rw [← inv_eq_invAt (fun i => mem_hol (int i)) a near, inv_eq_mul_det hP.1 hB sys, ← dA, ← dB, ← sys.isFin.mul_mul (mul_mem g.2 A'.det.2) B'.det.2,
    Matrix.det_mul, mul_comm B'.det, ← mul_assoc]; rfl

lemma exists_dominant (hv : D.IsZeros (fun i => f i) v) (he : e * (e - 1) ∈ sp f) {r r' : ℝ} (r0 : 0 ≤ r) (lt : r < r') (r1 : r' < 1) (c : ℂ_[p]) (b)
    (h : ∀ a, D.rad (v a) ≤ r' → e.1 (v a) = 1 → ‖c * D.mon b (v a)‖ < 1) :
    ∃ (s : D.hol) (n : ℕ), e * s ∈ sp f ∧ ∀ ρ : Rad ι, (∀ i, rr p ρ i ≤ r) → 1 ≤ ‖c‖ * ρ.wt b → s ≠ 0 ∧ D.ord ρ s = n • b := by
  obtain ⟨n, u, m, hu, k⟩ := ReciprocityFractions.pow_near (Q := fun _ : Unit => (e - 1).1) hv (fun _ => (e - 1).2) (ReciprocityFractions.smul_mem_hol c (mon_mem b)) lt r1 one_half_pos
    fun a x y => h a x (sub_eq_zero.1 (y ()))
  refine ⟨⟨u, hu⟩, n, mem_spanRange_iff_mem_ideal.2 ?_, fun ρ x y => ?_⟩
  · obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 m
    exact ReciprocityFractions.ofEq (add_mem (ReciprocityFractions.lmul e.2 ha) (ReciprocityFractions.kills (e := e.1) hb fun _ => mem_spanRange_iff_mem_ideal.1 he)) (mul_add ..)
  have z (n : ℕ) : D.mon (n • b) = D.mon b ^ n ∧ ρ.wt (n • b) = ρ.wt b ^ n := by
    induction n with
    | zero => simp [Ser.mon_zero, Rad.wt]
    | succ n ih =>
      rw [succ_nsmul, pow_succ, pow_succ, ← ih.1, ← ih.2]; refine ⟨Ser.mon_add .., ?_⟩
      simp only [Rad.wt, ← Real.rpow_add (mod_cast hp.out.pos : (0 : ℝ) < p), ← neg_add, ← Finset.sum_add_distrib]; simp [add_mul]
  rw [ne0]; exact ord_eq_of_near (c := c ^ n) (ε := 1 / 2) hu x r0 (by rw [(z n).2, norm_pow, ← mul_pow]; exact one_half_lt_one.trans_le (one_le_pow₀ y))
    fun x hx => by rw [norm_sub_rev, (z n).1, Pi.pow_apply, ← mul_pow]; exact k x hx

lemma inside [Finite κ] (hv : D.IsZeros (fun i => f i) v) (he : e * (e - 1) ∈ sp f) (ρ : κ → Rad ι) {r : ℝ} (i : ι) (lt : ∀ k, r < rr p (ρ k) i)
    (h : ∀ a, e.1 (v a) = 1 → D.rad (v a) ≤ r) : ∃ s, e * s ∈ sp f ∧ ∀ k, s ∈ free D (ρ k) {i}ᶜ ∧ ∀ l, s ∈ same D (ρ k) (ρ l) := by
  obtain ⟨R, R1, R0, hR⟩ := exists_above one_pos fun x : κ × ι => radius_lt_one₂ (p := p) (ρ x.1) x.2
  obtain ⟨R', a, b⟩ := exists_between R1
  obtain ⟨t, t1, t2⟩ := (eventually_all.2 fun k => eventually_lt_nhds (max_lt (lt k) (radius_pos₃ (ρ k) i))).exists_gt
  obtain ⟨u, u1, u2⟩ := exists_between t1
  rw [max_lt_iff] at u1
  obtain ⟨c, c1, c2⟩ := Ser.exists_norm_btwn (p := p) u1.2 u2
  obtain ⟨s, n, m, H⟩ := exists_dominant hv he R0 a b c⁻¹ (Pi.single i 1) fun a _ k => by
    rw [Ser.mon_single, norm_mul, norm_inv, inv_mul_lt_one₀ (u1.2.trans c1)]; exact ((ReciprocityFractions.le_rad _ i).trans (h a k)).trans_lt (u1.1.trans c1)
  have H (k) := H (ρ k) (fun i => hR (k, i)) (by
    rw [norm_inv, one_le_inv_mul₀ (u1.2.trans c1), Rad.wt, Fintype.sum_eq_single i fun l k => by simp [k]]; simpa [rr] using (c2.trans (t2 k)).le)
  exact ⟨s, m, fun k => ⟨⟨(H k).1, fun l (z : l ≠ i) => by simp [(H k).2, z]⟩, fun l => ⟨(H k).1, (H k).2.trans (H l).2.symm⟩⟩⟩

lemma outside [Finite κ] (hv : D.IsZeros (fun i => f i) v) (he : e * (e - 1) ∈ sp f) (ρ : κ → Rad ι) {r : ℝ} (r0 : 0 < r) (r1 : r < 1)
    (lt : ∀ k i, rr p (ρ k) i < r) (h : ∀ a, e.1 (v a) = 1 → r ≤ D.rad (v a)) : ∃ s, e * s ∈ sp f ∧ ∀ k, s ≠ 0 ∧ D.ord (ρ k) s = 0 := by
  obtain ⟨R, R1, R0, hR⟩ := exists_above r0 fun x : κ × ι => lt x.1 x.2
  obtain ⟨R', a, b⟩ := exists_between R1
  obtain ⟨s, n, m, H⟩ := exists_dominant hv he R0 a (b.trans r1) 1 0 fun a x y => (b.not_ge ((h a y).trans x)).elim
  exact ⟨s, m, fun k => by simpa using H (ρ k) (fun i => hR (k, i)) (by simp [Rad.wt])⟩

lemma present (hv : D.IsZeros (fun i => f i) v) (he : e * (e - 1) ∈ sp f) (H : D.IsRes (fun i => f i) g α) (hg : g * (e - 1) ∈ sp f) {r : ℝ} (r1 : r < 1)
    (lt : ∀ i, r < rr p ρ i) (lt' : ∀ i, r < rr p ρ' i) (h : ∀ a, e.1 (v a) = 1 → D.rad (v a) ≤ r) : ∃ (s : ι → D.hol) (A : Matrix ι ι D.hol),
    (∀ i, s i ∈ free D ρ {i}ᶜ) ∧ (∀ i, s i ∈ same D ρ ρ') ∧ A *ᵥ f = e • s ∧ (torus D ρ).d (∏ i, s i) (g * A.det) = α := by
  obtain ⟨σ, res, l⟩ := ((eventually_rim_torus_res H).and (eventually_rim_lt_radius p ι r1)).exists
  choose s m k using fun i => inside hv he ![ρ, ρ', σ] i (by simp [Fin.forall_fin_succ, lt, lt', l]) h
  choose A hA using fun i => Ideal.mem_span_range_iff_exists_fun.1 (m i)
  refine ⟨s, A, fun i => (k i 0).1, fun i => (k i 0).2 1, funext hA, ?_⟩
  rw [res.unique ⟨e, s, A, fun i => (k i 2).1, le_sat hg, funext hA, rfl⟩]
  simp only [torus, polar, ((same D ρ σ).prod_mem fun i _ => (k i 0).2 2).2]

lemma exists_idem (hv : D.IsZeros (fun i => f i) v) {S : Set V} (o : IsClopen S) (c : IsCompact S) :
    ∃ e : D.hol, D.IsStep (fun i => f i) e ∧ e * (e - 1) ∈ sp f ∧ ∀ a, e.1 (v a) = S.indicator 1 a := by
  obtain ⟨e, s, h⟩ := hv.exists_step (Ψ := S.indicator 1) (LocallyConstant.charFn ℂ_[p] o).2 (.intro' c o.1 fun _ h => Set.indicator_of_notMem h _)
  have h (a) : e (v a) = _ := congrFun h a
  exact ⟨⟨e, s.mem⟩, s, mem_spanRange_iff_mem_ideal.2 (ReciprocityFractions.ofEq (hv.step_unique (hv.step_mul s s) s (funext fun a => by by_cases m : a ∈ S <;> simp [h, m])) (mul_sub_one ..)), h⟩

variable (D) in
def cst : ℂ_[p] →+* D.hol := (Pi.constRingHom X ℂ_[p]).codRestrict _ ReciprocityFractions.cmem

variable (f v Ψ w α) in
structure Fr where
  (ψ γ e : D.hol)
  zeros : D.IsZeros (fun i => f i) v
  step : D.IsStep (fun i => f i) ψ
  stepE : D.IsStep (fun i => f i) e
  val : ∀ a, ψ.1 (v a) = Ψ a
  valE : ∀ a, e.1 (v a) = (Function.support Ψ).indicator 1 a
  idem : e * (e - 1) ∈ sp f
  cut : ψ * γ * (e - 1) ∈ sp f
  inv : ψ * (γ * w - 1) ∈ sp f
  res : D.IsRes (fun i => f i) (ψ * γ).1 α

lemma nonempty_fr (h : D.FractionHypotheses (fun i => f i) v Ψ 1 w) : Nonempty (Fr f w (D.frac (fun i => f i) v Ψ 1 w) v Ψ) := by
  obtain ⟨ψ, γ, hγ, s, val, inv, res⟩ := h.isFrac
  have o : IsClopen (Function.support Ψ) := (h.smooth.isClopen_fiber 0).compl
  obtain ⟨e, t, idem, k⟩ := exists_idem h.zeros o (h.compact.of_isClosed_subset o.1 subset_closure)
  have val (a) : ψ (v a) = _ := congrFun val a
  refine ⟨⟨ψ, s.mem⟩, ⟨γ, hγ⟩, e, h.zeros, s, t, val, k, idem, mem_spanRange_iff_mem_ideal.2 ?_, mem_spanRange_iff_mem_ideal.2 inv, res⟩
  exact ReciprocityFractions.ofEq (ReciprocityFractions.lmul hγ (h.zeros.step_unique (h.zeros.step_mul s t) s (funext fun a => by by_cases m : Ψ a = 0 <;> simp [val, k, m])))
    (by push_cast; ring)

lemma step_local (s : D.IsStep (fun i => f i) e) (φ : D.hol →+* Q) (hf : ∀ i, φ (f i) = 0) {x} (h : ∀ F, F.1 x ≠ 0 → IsUnit (φ F)) :
    φ e = φ (cst D (e.1 x)) := by
  classical
  obtain ⟨t, ht⟩ := s.sep
  have m : ∏ c ∈ t, (e - cst D c) ∈ sp f := mem_spanRange_iff_mem_ideal.2 (ReciprocityFractions.ofEq ht (by ext; rw [SubmonoidClass.coe_finset_prod, Finset.prod_apply]; rfl))
  have z := map_eq_zero_of_mem_sp φ hf (Ideal.mem_of_dvd _ (Finset.prod_dvd_prod_of_subset _ _ _ (Finset.insert_erase_subset (e.1 x) t)) m)
  rwa [Finset.prod_insert (by simp), map_mul, map_prod,
    (IsUnit.prod_iff.2 fun c k => h (e - cst D c) (sub_ne_zero.2 (Finset.ne_of_mem_erase k).symm)).mul_left_eq_zero, map_sub, sub_eq_zero] at z

lemma exists_ultra (J : Ideal D.hol) (h : ∀ t ∈ J, t ≠ 0 → D.ord ρ t = 0 → D.ord ρ' t ≠ 0) :
    ∃ r < 1, ∃ U : Ultrafilter X, (∀ᶠ x in U, D.rad x ≤ r) ∧ ∀ F ∈ J, Tendsto F.1 U (𝓝 0) := by
  classical
  obtain ⟨R, R1, R0, hR⟩ := exists_above one_pos fun i => max_lt (radius_lt_one₂ (p := p) ρ i) (radius_lt_one₂ (p := p) ρ' i)
  obtain ⟨r, a, b⟩ := exists_between R1
  have k (s : Finset J × ℕ) : ∃ x, D.rad x ≤ r ∧ ∀ F : s.1, ‖F.1.1.1 x‖ ≤ 1 / (s.2 + 1) := by
    by_contra no
    obtain ⟨n, u, m, k⟩ := exists_pow_near (fun F : s.1 => F.1.1.2) (one_mem _) a b (Nat.one_div_pos_of_nat (n := s.2)) one_pos one_half_pos
      fun x c d => (no ⟨x, c, d⟩).elim
    lift u to D.hol using ReciprocityFractions.toHol m fun F => F.1.1.2
    have o (ρ : Rad ι) (z) := ord_eq_of_near (ρ := ρ) (a := 0) (c := 1) (ε := 1 / 2) u.2 z R0 (by norm_num [Rad.wt])
      fun x c => by rw [norm_sub_rev]; simpa [Ser.mon_zero] using k x c
    have o1 := o ρ fun i => (le_max_left ..).trans (hR i)
    exact h u (spanRange_le_of_mem (fun F : s.1 => F.1.2) (mem_spanRange_iff_mem_ideal.2 m)) (ne0.2 o1.1) o1.2 (o ρ' fun i => (le_max_right ..).trans (hR i)).2
  choose x c d using k
  refine ⟨r, b, .of (map x (atTop ×ˢ atTop)), Ultrafilter.of_le _ (mem_map.2 (univ_mem' c)), fun F m => .mono_left (tendsto_map' ?_) (Ultrafilter.of_le _)⟩
  exact squeeze_zero_norm' ((tendsto_fst.eventually (eventually_ge_atTop {(⟨F, m⟩ : J)})).mono fun s k => d s ⟨⟨F, m⟩, Finset.singleton_subset_iff.1 k⟩)
    (tendsto_one_div_add_atTop_nhds_zero_nat.comp tendsto_snd)

lemma tendsto_sub {l : Filter κ} {x y : κ → X} {r : ℝ} (r1 : r < 1) (hx : ∀ᶠ s in l, D.rad (x s) ≤ r) (hy : ∀ᶠ s in l, D.rad (y s) ≤ r)
    (h : ∀ a, Tendsto (fun s => D.mon a (x s) - D.mon a (y s)) l (𝓝 0)) (F : D.hol) : Tendsto (fun s => F.1 (x s) - F.1 (y s)) l (𝓝 0) := by
  refine Metric.nhds_basis_closedBall.tendsto_right_iff.2 fun ε e => ?_
  obtain ⟨g, hg, k⟩ := mem_holIn.1 F.2 r r1 ε e
  have t := Ser.poly_ind (P := fun g => Tendsto (fun s => g (x s) - g (y s)) l (𝓝 0)) (fun c _ a => by simpa [mul_sub] using (h a).const_mul c)
    (fun _ _ a b => by simpa [sub_add_sub_comm] using a.add b) hg
  filter_upwards [hx, hy, Metric.nhds_basis_closedBall.tendsto_right_iff.1 t ε e] with s a b c
  rw [mem_closedBall_zero_iff] at c ⊢
  exact (congrArg norm (by ring)).trans_le (Ser.add_le' c (Ser.sub_le' (k _ a) (k _ b)))
end ArtinSoluble.C.Rec.Sh
