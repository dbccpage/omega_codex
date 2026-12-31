import Gln.AutomorphicForms.UnramifiedPlaces.PotentialAutomorphy.BasedRings.UltrafilterLimits

open Filter Topology MeasureTheory
open scoped Classical ComplexConjugate

noncomputable section
namespace UnramifiedPlaces.PotentialAutomorphy
namespace Lim

theorem bdd_const {P : Type} (c : ℂ) : Bdd (fun _ : P => c) := ⟨‖c‖, fun _ => le_rfl⟩
theorem bdd_add {P : Type} {φ ψ : P → ℂ} (h : Bdd φ) (h' : Bdd ψ) : Bdd (φ + ψ) := by
  obtain ⟨C, hC⟩ := h
  obtain ⟨C', hC'⟩ := h'
  exact ⟨C + C', fun v => (norm_add_le _ _).trans (add_le_add (hC v) (hC' v))⟩
theorem bdd_smul {P : Type} (c : ℂ) {φ : P → ℂ} (h : Bdd φ) : Bdd (c • φ) := by
  obtain ⟨C, hC⟩ := h
  refine ⟨‖c‖ * C, fun v => ?_⟩
  rw [Pi.smul_apply, norm_smul]
  exact mul_le_mul_of_nonneg_left (hC v) (norm_nonneg _)

theorem norm_sum_le_card (m : Multiset ℂ) (h : ∀ y ∈ m, ‖y‖ = 1) : ‖m.sum‖ ≤ m.card := by
  induction m using Multiset.induction_on with
  | empty => simp
  | cons a m ih =>
    rw [Multiset.sum_cons, Multiset.card_cons]
    have h1 := ih fun y hy => h y (Multiset.mem_cons_of_mem hy)
    have h2 := h a (Multiset.mem_cons_self _ _)
    have h3 := norm_add_le a m.sum
    push_cast
    linarith

instance fam_nonempty {n : ℕ} (F : Fam n) : Nonempty F.P := by
  by_contra h
  rw [not_nonempty_iff] at h
  have h1 := F.mean.smul 0 1 (bdd_const 1)
  rw [Subsingleton.elim ((0 : ℂ) • (1 : F.P → ℂ)) 1, F.mean.one] at h1
  simp at h1

abbrev μ : Measure T := AddCircle.haarAddCircle

theorem int_circle (k : ℤ) : ∫ u, circlePoint₂ (k • u) ∂μ = if k = 0 then 1 else 0 := by
  split_ifs with h
  · simp [h, circlePoint_zero]
  · exact integral_eq_zero_of_add_right_eq_neg (μ := μ) (f := fun u : T => fourier k u) (fourier_add_half_inv_index h one_pos)

theorem intg {g : T → ℂ} (h : Continuous g) : Integrable g μ := h.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace g)

variable {n : ℕ} (F : ℕ → Fam n) (𝒰 : Ultrafilter ℕ)

abbrev ListSequence : Type := ∀ i, (F i).P → Multiset ℂ
abbrev Q : Type := (∀ i, (F i).P) × T
abbrev R : Type := Q F → G

variable {F}

def Has (f : Q F → ℂ) (m : ℂ) : Prop := ∃ (φ : T → ∀ i, (F i).P → ℂ) (g : T → ℂ), Continuous g ∧ ∫ u, g u ∂μ = m ∧
  ∀ u, (∀ᶠ i in (𝒰 : Filter ℕ), Bdd (φ u i) ∧ (F i).M (φ u i) = g u) ∧ ∀ v : ∀ i, (F i).P, Tendsto (fun i => φ u i (v i)) 𝒰 (𝓝 (f (v, u)))

def Gd (z : ListSequence F) : Prop := ∃ d, ∀ᶠ i in (𝒰 : Filter ℕ), z i ∈ (F i).C ∧ ∀ v, (z i v).card = d
def wt (z : ListSequence F) (k : ℤ) (q : Q F) : Multiset T := (L 𝒰 fun i => z i (q.1 i)).map (· + k • q.2)
def img (z : ListSequence F) (k : ℤ) : R F := fun q => S (wt 𝒰 z k q)
def tr (q : Q F) : R F →+* ℂ := E.comp (Pi.evalRingHom _ q)
def bar : R F →+* R F := ng.compLeft (Q F)

variable {𝒰}

theorem tr_bar (q : Q F) (r : R F) : tr q (bar r) = conj (tr q r) := eval_negation_eq_conj _
theorem bar_bar (r : R F) : bar (bar r) = r := funext fun _ => negation_negation _

theorem Has.add {f f' : Q F → ℂ} {m m' : ℂ} (h : Has 𝒰 f m) (h' : Has 𝒰 f' m') : Has 𝒰 (fun q => f q + f' q) (m + m') := by
  obtain ⟨φ, g, h1, rfl, h2⟩ := h
  obtain ⟨φ', g', h1', rfl, h2'⟩ := h'
  refine ⟨fun u i => φ u i + φ' u i, fun u => g u + g' u, h1.add h1', integral_add (intg h1) (intg h1'), fun u => ⟨?_, fun v => ?_⟩⟩
  · filter_upwards [(h2 u).1, (h2' u).1] with i a b
    exact ⟨bdd_add a.1 b.1, by rw [(F i).mean.add _ _ a.1 b.1, a.2, b.2]⟩
  · exact ((h2 u).2 v).add ((h2' u).2 v)

theorem Has.smul (c : ℂ) {f : Q F → ℂ} {m : ℂ} (h : Has 𝒰 f m) : Has 𝒰 (fun q => c * f q) (c * m) := by
  obtain ⟨φ, g, h1, rfl, h2⟩ := h
  refine ⟨fun u i => c • φ u i, fun u => c * g u, continuous_const.mul h1, integral_const_mul _ _, fun u => ⟨?_, fun v => ?_⟩⟩
  · filter_upwards [(h2 u).1] with i a
    exact ⟨bdd_smul c a.1, by rw [(F i).mean.smul _ _ a.1, a.2]⟩
  · exact ((h2 u).2 v).const_mul c

theorem has_one : Has 𝒰 (fun _ : Q F => 1) 1 :=
  ⟨fun _ _ => 1, fun _ => 1, continuous_const, by simp, fun _ =>
    ⟨Eventually.of_forall fun i => ⟨bdd_const 1, (F i).mean.one⟩, fun _ => tendsto_const_nhds⟩⟩

theorem Has.of_eq {f f' : Q F → ℂ} {m m' : ℂ} (h : Has 𝒰 f m) (e : ∀ q, f q = f' q) (e' : m = m') : Has 𝒰 f' m' := by
  rw [← e', ← funext e]
  exact h

theorem has_const (c : ℂ) : Has 𝒰 (fun _ : Q F => c) c := (has_one.smul c).of_eq (fun _ => mul_one c) (mul_one c)

theorem Has.pos {f : Q F → ℂ} {m : ℂ} (h : Has 𝒰 f m) (hf : ∀ q, 0 ≤ (f q).re) : 0 ≤ m.re := by
  obtain ⟨φ, g, h1, rfl, h2⟩ := h
  have key : ∀ u, 0 ≤ (g u).re := by
    intro u
    refine le_of_forall_pos_le_add fun ε hε => ?_
    have h3 : ∀ᶠ i in (𝒰 : Filter ℕ), ∀ v, -ε ≤ (φ u i v).re := by
      by_contra hn
      rw [← Ultrafilter.eventually_not] at hn
      have h4 : ∀ i, ∃ v : (F i).P, (¬∀ v, -ε ≤ (φ u i v).re) → (φ u i v).re ≤ -ε := by
        intro i
        by_cases hi : ∀ v, -ε ≤ (φ u i v).re
        · exact ⟨Classical.arbitrary _, fun h => absurd hi h⟩
        · obtain ⟨v, hv⟩ := not_forall.1 hi
          exact ⟨v, fun _ => (not_le.1 hv).le⟩
      choose v hv using h4
      have h5 := le_of_tendsto ((Complex.continuous_re.tendsto _).comp ((h2 u).2 v)) (hn.mono fun i hi => hv i hi)
      have h6 := hf (v, u)
      linarith
    obtain ⟨i, a, b⟩ := ((h2 u).1.and h3).exists
    have hb : Bdd ((ε : ℂ) • (1 : (F i).P → ℂ)) := bdd_smul _ (bdd_const 1)
    have h7 := (F i).mean.pos _ (bdd_add a.1 hb) fun v => by
      have := b v
      simp only [Pi.add_apply, Pi.smul_apply, Pi.one_apply, smul_eq_mul, mul_one, Complex.add_re, Complex.ofReal_re]
      linarith
    rw [(F i).mean.add _ _ a.1 hb, (F i).mean.smul _ 1 (bdd_const 1), (F i).mean.one, a.2] at h7
    simpa using h7
  have h8 := integral_re (𝕜 := ℂ) (intg h1)
  have h9 : 0 ≤ ∫ u, RCLike.re (g u) ∂μ := integral_nonneg fun u => key u
  rw [h8] at h9
  exact h9

theorem Has.le {f f' : Q F → ℂ} {m m' : ℂ} (h : Has 𝒰 f m) (h' : Has 𝒰 f' m') (hf : ∀ q, (f q).re ≤ (f' q).re) : m.re ≤ m'.re := by
  have := (h'.add (h.smul (-1))).pos fun q => by
    have := hf q
    simp only [neg_mul, one_mul, Complex.add_re, Complex.neg_re]
    linarith
  simp only [neg_mul, one_mul, Complex.add_re, Complex.neg_re] at this
  linarith

theorem Has.uniq {f : Q F → ℂ} {m m' : ℤ} (h : Has 𝒰 f m) (h' : Has 𝒰 f m') : m = m' := by
  have h1 := le_antisymm (h.le h' fun _ => le_rfl) (h'.le h fun _ => le_rfl)
  rw [Complex.intCast_re, Complex.intCast_re] at h1
  exact_mod_cast h1

theorem rep_card {z : ListSequence F} {d : ℕ} (h : ∀ᶠ i in (𝒰 : Filter ℕ), z i ∈ (F i).C ∧ ∀ v, (z i v).card = d) (v : ∀ i, (F i).P) :
    ∃ W, Rep 𝒰 W (fun i => z i (v i)) ∧ W.card = d :=
  exists_rep d _ (h.mono fun i hi => ⟨hi.2 _, ((F i).unit _ hi.1).2 _⟩)

theorem Gd.rep {z : ListSequence F} (h : Gd 𝒰 z) (v : ∀ i, (F i).P) : ∃ W, Rep 𝒰 W fun i => z i (v i) :=
  h.elim fun _ hd => (rep_card hd v).imp fun _ e => e.1

theorem card_wt {z : ListSequence F} {d : ℕ} (h : ∀ᶠ i in (𝒰 : Filter ℕ), z i ∈ (F i).C ∧ ∀ v, (z i v).card = d) (k : ℤ) (q : Q F) :
    (wt 𝒰 z k q).card = d := by
  obtain ⟨W, h1, h2⟩ := rep_card h q.1
  rw [wt, L_eq h1, Multiset.card_map, Multiset.card_map, h2]

theorem wt_congr {z z' : ListSequence F} (h : Gd 𝒰 z) (e : ∀ᶠ i in (𝒰 : Filter ℕ), z i = z' i) (k : ℤ) (q : Q F) : wt 𝒰 z k q = wt 𝒰 z' k q := by
  obtain ⟨W, h1⟩ := h.rep q.1
  rw [wt, wt, L_eq h1, L_eq (h1.congr (m' := fun i => z' i (q.1 i)) (e.mono fun i hi => congrFun hi _))]

theorem img_congr {z z' : ListSequence F} (h : Gd 𝒰 z) (e : ∀ᶠ i in (𝒰 : Filter ℕ), z i = z' i) (k : ℤ) : img 𝒰 z k = img 𝒰 z' k :=
  funext fun q => congrArg S (wt_congr h e k q)

theorem tendsto_tr {z : ListSequence F} (h : Gd 𝒰 z) (k : ℤ) (v : ∀ i, (F i).P) (u : T) :
    Tendsto (fun i => (z i (v i)).sum * circlePoint₂ (k • u)) 𝒰 (𝓝 (tr (v, u) (img 𝒰 z k))) := by
  obtain ⟨W, h1⟩ := h.rep v
  have h2 : tr (v, u) (img 𝒰 z k) = ((L 𝒰 fun i => z i (v i)).map circlePoint₂).sum * circlePoint₂ (k • u) := by
    refine (E_S _).trans ?_
    rw [wt, Multiset.map_map, ← Multiset.sum_map_mul_right]
    congr 1
    exact Multiset.map_congr rfl fun t _ => circlePoint_add _ _
  rw [h2]
  exact h1.tendsto.mul_const _

theorem has_pair {z z' : ListSequence F} (h : Gd 𝒰 z) (h' : Gd 𝒰 z') (k k' : ℤ) :
    Has 𝒰 (fun q => tr q (img 𝒰 z k) * conj (tr q (img 𝒰 z' k')))
      ((if (∀ᶠ i in (𝒰 : Filter ℕ), z i = z' i) ∧ k = k' then 1 else 0 : ℤ) : ℂ) := by
  refine ⟨fun u i => circlePoint₂ ((k - k') • u) • fun v => (z i v).sum * conj (z' i v).sum,
    fun u => circlePoint₂ ((k - k') • u) * if ∀ᶠ i in (𝒰 : Filter ℕ), z i = z' i then 1 else 0,
    (continuous_circlePoint₂.comp (continuous_zsmul _)).mul continuous_const, ?_, fun u => ⟨?_, fun v => ?_⟩⟩
  · rw [integral_mul_const, int_circle]
    by_cases h1 : ∀ᶠ i in (𝒰 : Filter ℕ), z i = z' i <;> by_cases h2 : k = k' <;> simp [h1, h2, sub_eq_zero]
  · obtain ⟨d, hd⟩ := h
    obtain ⟨d', hd'⟩ := h'
    have h3 : ∀ᶠ i in (𝒰 : Filter ℕ), z i = z' i ↔ ∀ᶠ i in (𝒰 : Filter ℕ), z i = z' i := by
      by_cases h1 : ∀ᶠ i in (𝒰 : Filter ℕ), z i = z' i
      · exact h1.mono fun i hi => ⟨fun _ => h1, fun _ => hi⟩
      · exact (Ultrafilter.eventually_not.2 h1).mono fun i hi => ⟨fun e => absurd e hi, fun e => absurd e h1⟩
    filter_upwards [hd, hd', h3] with i a b c
    have hb : Bdd fun v => (z i v).sum * conj (z' i v).sum := by
      refine ⟨d * d', fun v => ?_⟩
      rw [norm_mul, Complex.norm_conj, ← a.2 v, ← b.2 v]
      exact mul_le_mul (norm_sum_le_card _ (((F i).unit _ a.1).2 v)) (norm_sum_le_card _ (((F i).unit _ b.1).2 v)) (norm_nonneg _)
        (Nat.cast_nonneg _)
    refine ⟨bdd_smul _ hb, ?_⟩
    rw [(F i).mean.smul _ _ hb, (F i).orth _ a.1 _ b.1]
    congr 1
    exact if_congr c rfl rfl
  · refine ((tendsto_tr h k v u).mul ((Complex.continuous_conj.tendsto _).comp (tendsto_tr h' k' v u))).congr fun i => ?_
    simp only [Function.comp_apply, Pi.smul_apply, smul_eq_mul, map_mul]
    rw [sub_zsmul, circlePoint_add, circlePoint_neg]
    ring

theorem img_inj {z z' : ListSequence F} (h : Gd 𝒰 z) (h' : Gd 𝒰 z') {k k' : ℤ} (e : img 𝒰 z k = img 𝒰 z' k') :
    (∀ᶠ i in (𝒰 : Filter ℕ), z i = z' i) ∧ k = k' := by
  have h1 := has_pair h h' k k'
  rw [← e] at h1
  have h2 := h1.uniq (has_pair h h k k)
  by_contra hn
  rw [if_neg hn, if_pos ⟨Eventually.of_forall fun _ => rfl, rfl⟩] at h2
  exact zero_ne_one h2

theorem wt_of_img {z z' : ListSequence F} (h : Gd 𝒰 z) (h' : Gd 𝒰 z') {k k' : ℤ} (e : img 𝒰 z k = img 𝒰 z' k') (q : Q F) :
    wt 𝒰 z k q = wt 𝒰 z' k' q := by
  obtain ⟨h1, rfl⟩ := img_inj h h' e
  exact wt_congr h h1 k q

theorem eventuallyConstantLength_one : Gd 𝒰 (fun _ _ => {1} : ListSequence F) := ⟨1, Eventually.of_forall fun i => ⟨(F i).one, fun _ => rfl⟩⟩
theorem img_one : img 𝒰 (fun _ _ => {1} : ListSequence F) 0 = 1 := by
  funext q
  have : wt 𝒰 (fun _ _ => {1} : ListSequence F) 0 q = {0} := by
    rw [wt, L_eq rep_one]
    simp [lm_zero]
  exact (congrArg S this).trans S_zero

theorem ev_c : ∀ᶠ i in (𝒰 : Filter ℕ), (F i).c ∈ (F i).C ∧ ∀ v, ((F i).c v).card = n := Eventually.of_forall fun i => ⟨(F i).mem, (F i).card⟩
theorem eventuallyConstantLength_c : Gd 𝒰 (fun i => (F i).c : ListSequence F) := ⟨n, ev_c⟩

theorem Gd.star {z : ListSequence F} (h : Gd 𝒰 z) : Gd 𝒰 (fun i v => (z i v).map conj : ListSequence F) :=
  h.imp fun _ hd => hd.mono fun i hi => ⟨(F i).dual _ hi.1, fun v => by rw [Multiset.card_map, hi.2]⟩

theorem wt_star {z : ListSequence F} (h : Gd 𝒰 z) (k : ℤ) (q : Q F) :
    wt 𝒰 (fun i v => (z i v).map conj : ListSequence F) (-k) q = (wt 𝒰 z k q).map (-·) := by
  obtain ⟨W, h1⟩ := h.rep q.1
  rw [wt, wt, L_eq h1, L_eq h1.star]
  simp only [Multiset.map_map]
  refine Multiset.map_congr rfl fun f _ => ?_
  simp only [Function.comp_apply]
  rw [lm_neg, neg_zsmul, neg_add]

theorem bar_img {z : ListSequence F} (h : Gd 𝒰 z) (k : ℤ) : bar (img 𝒰 z k) = img 𝒰 (fun i v => (z i v).map conj : ListSequence F) (-k) :=
  funext fun q => (negation_multisetSum _).trans (congrArg S (wt_star h k q).symm)

theorem img_mul {z z' : ListSequence F} (h : Gd 𝒰 z) (h' : Gd 𝒰 z') (V : Multiset (ListSequence F)) (hV : ∀ y ∈ V, Gd 𝒰 y)
    (e : ∀ᶠ i in (𝒰 : Filter ℕ), ∀ v, tens (z i v) (z' i v) = (V.map (· i v)).sum) (k k' : ℤ) :
    img 𝒰 z k * img 𝒰 z' k' = (V.map (img 𝒰 · (k + k'))).sum := by
  funext q
  obtain ⟨W, h1⟩ := h.rep q.1
  obtain ⟨W', h2⟩ := h'.rep q.1
  obtain ⟨U, h3, h4⟩ := rep_sum (𝒰 := 𝒰) V (fun y i => y i (q.1 i)) fun y hy => (hV y hy).rep q.1
  have h5 : (multisetPairwiseSums W W').map (lm 𝒰) = U.map (lm 𝒰) :=
    (L_eq ((h1.tens h2).congr (m' := fun i => (V.map (· i (q.1 i))).sum) (e.mono fun i hi => hi _))).symm.trans (L_eq h3)
  have h6 : multisetPairwiseSums (wt 𝒰 z k q) (wt 𝒰 z' k' q) = (V.map fun y => wt 𝒰 y (k + k') q).sum := by
    rw [wt, wt, L_eq h1, L_eq h2, ← map_multisetPairwiseSums _ _ (· + (k + k') • q.2) (fun a b => by rw [add_zsmul]; abel),
      ← map_multisetPairwiseSums _ _ _ lm_add, h5, h4]
    refine (map_multiset_sum (Multiset.mapAddMonoidHom _) _).trans ?_
    rw [Multiset.map_map]
    rfl
  have h7 : (V.map (img 𝒰 · (k + k'))).sum q = ((V.map (img 𝒰 · (k + k'))).map (· q)).sum :=
    map_multiset_sum (Pi.evalAddMonoidHom (fun _ : Q F => G) q) _
  rw [h7, Pi.mul_apply, img, img, ← S_tadd_eq_mul, h6, map_multiset_sum, Multiset.map_map, Multiset.map_map]
  rfl

theorem card_tens (a b : Multiset ℂ) : (tens a b).card = a.card * b.card := by
  simp [tens, Multiset.card_bind]

theorem exists_mul {z z' : ListSequence F} (h : Gd 𝒰 z) (h' : Gd 𝒰 z') : ∃ V : Multiset (ListSequence F), (∀ y ∈ V, Gd 𝒰 y) ∧
    ∀ᶠ i in (𝒰 : Filter ℕ), ∀ v, tens (z i v) (z' i v) = (V.map (· i v)).sum := by
  obtain ⟨d, hd⟩ := h
  obtain ⟨d', hd'⟩ := h'
  have h1 : ∀ i, ∃ m : Multiset ((F i).P → Multiset ℂ), z i ∈ (F i).C → z' i ∈ (F i).C →
      (∀ y ∈ m, y ∈ (F i).C) ∧ ∀ v, tens (z i v) (z' i v) = m.bind (· v) := by
    intro i
    by_cases hi : z i ∈ (F i).C ∧ z' i ∈ (F i).C
    · exact ((F i).mul _ hi.1 _ hi.2).imp fun _ e _ _ => e
    · exact ⟨0, fun a b => absurd ⟨a, b⟩ hi⟩
  choose m hm using h1
  obtain ⟨v₀⟩ : Nonempty (∀ i, (F i).P) := inferInstance
  have h2 : ∀ᶠ i in (𝒰 : Filter ℕ), ((m i).map fun y => (y (v₀ i)).card).sum = d * d' := by
    filter_upwards [hd, hd'] with i a b
    rw [← a.2 (v₀ i), ← b.2 (v₀ i), ← card_tens, (hm i a.1 b.1).2, Multiset.card_bind]
    rfl
  obtain ⟨e, he⟩ := exists_const (𝒰 := 𝒰) (fun i => (m i).card) (d * d') (by
    filter_upwards [hd, hd', h2] with i a b c
    have := Multiset.card_nsmul_le_sum (s := (m i).map fun y => (y (v₀ i)).card) (a := 1) fun x hx => by
      obtain ⟨y, hy, rfl⟩ := Multiset.mem_map.1 hx
      obtain ⟨j, hj, hj'⟩ := ((F i).unit y ((hm i a.1 b.1).1 y hy)).1
      rw [hj']
      exact hj
    rwa [c, Multiset.card_map, smul_eq_mul, mul_one] at this)
  obtain ⟨V, hV⟩ := exists_seq (𝒰 := 𝒰) e m he
  refine ⟨V, fun y hy => ?_, ?_⟩
  · have h3 : ∀ᶠ i in (𝒰 : Filter ℕ), y i ∈ m i := hV.mono fun i hi => hi ▸ Multiset.mem_map_of_mem (· i) hy
    obtain ⟨j, hj⟩ := exists_const (𝒰 := 𝒰) (fun i => (y i (v₀ i)).card) (d * d') (by
      filter_upwards [h2, h3] with i a b
      rw [← a]
      exact Multiset.single_le_sum (fun _ _ => Nat.zero_le _) _ (Multiset.mem_map_of_mem (fun y => (y (v₀ i)).card) b))
    refine ⟨j, ?_⟩
    filter_upwards [hd, hd', h3, hj] with i a b c e
    have h4 := (hm i a.1 b.1).1 _ c
    obtain ⟨l, -, hl⟩ := ((F i).unit _ h4).1
    exact ⟨h4, fun v => by rw [hl v, ← hl (v₀ i), e]⟩
  · filter_upwards [hd, hd', hV] with i a b c v
    rw [(hm i a.1 b.1).2, ← c, Multiset.bind_map]
    rfl

theorem Gd.twist {z : ListSequence F} (h : Gd 𝒰 z) : Gd 𝒰 (fun i v => (z i v).map (((F i).c v).prod * ·) : ListSequence F) :=
  h.imp fun _ hd => hd.mono fun i hi => ⟨(F i).det _ (F i).mem _ hi.1, fun v => by rw [Multiset.card_map, hi.2]⟩

theorem admissible_det : Gd 𝒰 (fun i v => {((F i).c v).prod} : ListSequence F) := by
  simpa using (eventuallyConstantLength_one (F := F) (𝒰 := 𝒰)).twist

theorem wt_det (q : Q F) : wt 𝒰 (fun i v => {((F i).c v).prod} : ListSequence F) n q = {(wt 𝒰 (fun i => (F i).c : ListSequence F) 1 q).sum} := by
  obtain ⟨W, h1, h2⟩ := rep_card (z := fun i => (F i).c) (ev_c (F := F) (𝒰 := 𝒰)) q.1
  rw [wt, wt, L_eq h1, L_eq h1.prod, Multiset.map_singleton, Multiset.map_singleton, lm_sum, Multiset.sum_map_add]
  simp [h2]

theorem det_mul {z : ListSequence F} (h : Gd 𝒰 z) (k : ℤ) : img 𝒰 (fun i v => {((F i).c v).prod} : ListSequence F) n * img 𝒰 z k =
    img 𝒰 (fun i v => (z i v).map (((F i).c v).prod * ·) : ListSequence F) (n + k) := by
  rw [img_mul admissible_det h {fun i v => (z i v).map (((F i).c v).prod * ·)} (fun y hy => by rw [Multiset.mem_singleton.1 hy]; exact h.twist)
    (Eventually.of_forall fun i v => by simp [tens])]
  simp

end Lim
end UnramifiedPlaces.PotentialAutomorphy
