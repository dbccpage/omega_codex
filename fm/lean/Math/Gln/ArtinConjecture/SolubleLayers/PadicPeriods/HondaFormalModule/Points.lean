import Gln.ArtinConjecture.SolubleLayers.PadicPeriods.HondaFormalModule.PolynomialApproximation
import Gln.ArtinConjecture.SolubleLayers.PadicPeriods.StationaryPhase.Basic
noncomputable section
namespace ArtinSoluble.P.Honda
open MvPolynomial Filter Topology Phase
variable {p f : ℕ} [hp : Fact p.Prime] {R σ K : Type} [CommRing R] [IsDomain R] [NormedField K] [IsUltrametricDist K] [CompleteSpace K]

theorem exists_lim {u : ℕ → K} {b : ℕ → ℝ} (hb : Antitone b) (h0 : Tendsto b atTop (𝓝 0)) (h : ∀ n, ‖u (n + 1) - u n‖ ≤ b n) :
    ∃ z, Tendsto u atTop (𝓝 z) ∧ ∀ n, ‖z - u n‖ ≤ b n := by
  have key n m (hm : n ≤ m) : ‖u m - u n‖ ≤ b n := by
    induction m, hm using Nat.le_induction with
    | base => simpa using (norm_nonneg _).trans (h n)
    | succ m hm ih => exact norm_sub_le_trans_ultrametric₂ ((h m).trans (hb hm)) ih
  obtain ⟨z, hz⟩ := cauchySeq_tendsto_of_complete (cauchySeq_of_le_tendsto_0' (s := u) b (fun n m hm => by rw [dist_eq_norm']; exact key n m hm) h0)
  exact ⟨z, hz, fun n => le_of_tendsto (hz.sub_const _).norm (eventually_atTop.2 ⟨n, key n⟩)⟩

theorem pow_tendsto {r : ℝ} (h0 : 0 ≤ r) (h1 : r < 1) {e : ℕ → ℕ} (he : StrictMono e) : Tendsto (fun n => r ^ e n) atTop (𝓝 0) :=
  (tendsto_pow_atTop_nhds_zero_of_lt_one h0 h1).comp he.tendsto_atTop

theorem exists_lim_pow {u : ℕ → K} {r : ℝ} (h0 : 0 ≤ r) (h1 : r < 1) {e : ℕ → ℕ} (he : StrictMono e) (h : ∀ n, ‖u (n + 1) - u n‖ ≤ r ^ e n) :
    ∃ z, Tendsto u atTop (𝓝 z) ∧ ∀ n, ‖z - u n‖ ≤ r ^ e n :=
  exists_lim (fun _ _ h => pow_le_pow_of_le_one h0 h1.le (he.monotone h)) (pow_tendsto h0 h1 he) h

theorem shift_mono (k : ℕ) : StrictMono fun n : ℕ => n + k := fun _ _ h => Nat.add_lt_add_right h k

variable (p f R K) in
structure IntegralType where
  base : Base p R f
  τ : R →+* K
  le : ∀ r, ‖τ r‖ ≤ 1

namespace IntegralType
variable (E : IntegralType p f R K) {r : ℝ} {v w : σ → K} {x y z x' y' : K}

abbrev ev (v : σ → K) : MvPolynomial σ R →+* K := eval₂Hom E.τ v

theorem ev_le (hv : ∀ i, ‖v i‖ ≤ 1) (U) : ‖E.ev v U‖ ≤ 1 := by
  induction U using MvPolynomial.induction_on with
  | C a => simpa using E.le a
  | add U V a b => rw [map_add]; exact norm_add_le_of_le_ultrametric₄ a b
  | mul_X U i a => rw [map_mul]; exact nmul a (by simpa using hv i)

theorem ev_lip (h0 : 0 ≤ r) (hv : ∀ i, ‖v i‖ ≤ 1) (hw : ∀ i, ‖w i‖ ≤ 1) (h : ∀ i, ‖v i - w i‖ ≤ r) (U) : ‖E.ev v U - E.ev w U‖ ≤ r := by
  induction U using MvPolynomial.induction_on with
  | C a => simpa
  | add U V a b => rw [map_add, map_add, add_sub_add_comm]; exact norm_add_le_of_le_ultrametric₄ a b
  | mul_X U i a => simp only [map_mul, eval₂Hom_X']; exact norm_mul_sub_mul_le (E.ev_le hv U) (hw i) a (h i)

theorem ev_pow (h0 : 0 ≤ r) (h1 : r < 1) (hv : ∀ i, ‖v i‖ ≤ r) {n : ℕ} {U} (hU : U ∈ idealOfVars σ R ^ n) : ‖E.ev v U‖ ≤ r ^ n := by
  have hle := E.ev_le fun i => (hv i).trans h1.le
  induction n generalizing U with
  | zero => simpa using hle U
  | succ n ih =>
    rw [pow_succ] at hU ⊢
    refine Submodule.mul_induction_on hU (fun U hU V hV => ?_) fun _ _ a b => by rw [map_add]; exact norm_add_le_of_le_ultrametric₄ a b
    rw [map_mul, norm_mul]
    refine mul_le_mul (ih hU) ?_ (norm_nonneg _) (by positivity)
    induction hV using Submodule.span_induction with
    | mem _ h => obtain ⟨i, rfl⟩ := h; simpa using hv i
    | zero => simpa
    | add _ _ _ _ a b => rw [map_add]; exact norm_add_le_of_le_ultrametric₄ a b
    | smul _ _ _ a => rw [smul_eq_mul, map_mul]; exact nmul (hle _) a

theorem two (hx : ‖x‖ ≤ r) (hy : ‖y‖ ≤ r) : ∀ i, ‖![x, y] i‖ ≤ r := Fin.forall_fin_two.2 ⟨hx, hy⟩

def law (a : R) (x y : K) : K := limUnder atTop fun n => E.ev ![x, y] (pol p f a n)

theorem law_spec (a : R) (h1 : r < 1) (hx : ‖x‖ ≤ r) (hy : ‖y‖ ≤ r) :
    Tendsto (fun n => E.ev ![x, y] (pol p f a n)) atTop (𝓝 (E.law a x y)) ∧ ∀ n, ‖E.law a x y - E.ev ![x, y] (pol p f a n)‖ ≤ r ^ (n + 2) := by
  have h0 := (norm_nonneg _).trans hx
  obtain ⟨z, h⟩ := exists_lim_pow (u := fun n => E.ev ![x, y] (pol p f a n)) h0 h1 (shift_mono 2)
    fun n => by rw [← map_sub]; exact E.ev_pow h0 h1 (two hx hy) (E.base.pol_sub a n)
  rwa [law, h.1.limUnder_eq]

theorem tendsto_law (a : R) (hx : ‖x‖ < 1) (hy : ‖y‖ < 1) : Tendsto (fun n => E.ev ![x, y] (pol p f a n)) atTop (𝓝 (E.law a x y)) :=
  (E.law_spec a (max_lt hx hy) le_sup_left le_sup_right).1

theorem law_le (a : R) (hx : ‖x‖ < 1) (hy : ‖y‖ < 1) : ‖E.law a x y‖ ≤ max ‖x‖ ‖y‖ :=
  le_of_tendsto' (E.tendsto_law a hx hy).norm fun n => (E.ev_pow (n := 1) (by positivity) (max_lt hx hy) (two le_sup_left le_sup_right)
    (by rw [pow_one]; exact (E.base.pol_spec a n).1)).trans (pow_one _).le

theorem law_lt (a : R) (hx : ‖x‖ < 1) (hy : ‖y‖ < 1) : ‖E.law a x y‖ < 1 := (E.law_le a hx hy).trans_lt (max_lt hx hy)

theorem law_lip (a : R) (hx : ‖x‖ < 1) (hy : ‖y‖ < 1) (hx' : ‖x'‖ < 1) (hy' : ‖y'‖ < 1) (h : ‖x - x'‖ ≤ r) (h' : ‖y - y'‖ ≤ r) :
    ‖E.law a x y - E.law a x' y'‖ ≤ r :=
  le_of_tendsto' ((E.tendsto_law a hx hy).sub (E.tendsto_law a hx' hy')).norm fun _ =>
    E.ev_lip ((norm_nonneg _).trans h) (two hx.le hy.le) (two hx'.le hy'.le) (Fin.forall_fin_two.2 ⟨h, h'⟩) _

theorem law_honda [CharP K p] (hx : ‖x‖ < 1) (hy : ‖y‖ < 1) : ‖E.law 1 x y - x - y‖ ≤ (‖x‖ * ‖y‖) ^ p ^ (f - 1) := by
  refine le_of_tendsto' (((E.tendsto_law 1 hx hy).sub_const x).sub_const y).norm fun n => ?_
  obtain ⟨V, W, e⟩ := (E.base.honda_law_eq_add_mod n).2
  simpa [e, sub_sub] using nmul' (le_refl ‖(x * y) ^ p ^ (f - 1)‖) (E.ev_le (two hx.le hy.le) W)

def cut (r : ℝ) (x : K) : K := if ‖x‖ ≤ r then x else 0
theorem cut_le (h : 0 ≤ r) (x : K) : ‖cut r x‖ ≤ r := by unfold cut; split_ifs <;> simpa

def Rep (z : K) (b : ℕ → MvPolynomial K R) : Prop := ∀ᶠ r : ℝ in 𝓝[<] 1, ∀ n, ∃ U ∈ idealOfVars K R,
  ell p (p ^ f) n U - b n ∈ idealOfVars K R ^ (n + 2) ∧ ‖z - E.ev (cut r) U‖ ≤ r ^ (n + 2)

theorem rep_mon (hx : ‖x‖ < 1) (a : R) {k : ℕ} (hk : 0 < k) : E.Rep (E.τ a * x ^ k) fun n => ell p (p ^ f) n (C a * X x ^ k) := by
  filter_upwards [Ico_mem_nhdsLT hx] with r hr n
  exact ⟨C a * X x ^ k, Ideal.mul_mem_left _ _ (Ideal.pow_mem_of_mem _ (X_mem x) _ hk), by simp,
    by simpa [cut, hr.1] using pow_nonneg ((norm_nonneg _).trans hr.1) _⟩

theorem rep_var (hx : ‖x‖ < 1) : E.Rep x fun n => ell p (p ^ f) n (X x) := by simpa using E.rep_mon hx 1 one_pos

theorem rep_teich (hx : ‖x‖ < 1) {a : R} (ha : a ^ p ^ f = a) : E.Rep (E.τ a * x) fun n => C a * ell p (p ^ f) n (X x) := by
  simpa [ell_mul (show (C a : MvPolynomial K R) ^ p ^ f = C a by rw [← map_pow, ha])] using E.rep_mon hx a one_pos

theorem rep_zero : E.Rep 0 fun _ => 0 := by simpa using E.rep_teich (x := 0) (by simp) (zero_pow (pow_ne_zero f hp.1.ne_zero))

variable {E} in
theorem Rep.op (a : R) {b b'} (h : E.Rep x b) (h' : E.Rep y b') : E.Rep (E.law a x y) fun n => C a * b n + b' n := by
  filter_upwards [h, h', Ico_mem_nhdsLT one_pos] with r h h' hr n
  obtain ⟨U, u1, u2, u3⟩ := h n
  obtain ⟨V, v1, v2, v3⟩ := h' n
  have hI : ∀ i, ![U, V] i ∈ idealOfVars K R := Fin.forall_fin_two.2 ⟨u1, v1⟩
  have hle {U} (hU : U ∈ idealOfVars K R) : ‖E.ev (cut r) U‖ ≤ r := by
    simpa using E.ev_pow (n := 1) hr.1 hr.2 (cut_le hr.1) (U := U) (by simpa)
  have hn : r ^ (n + 2) ≤ r := pow_le_of_le_one hr.1 hr.2.le (by omega)
  have hx := nle (u3.trans hn) (hle u1)
  have hy := nle (v3.trans hn) (hle v1)
  refine ⟨aeval ![U, V] (pol p f a n), ?_, ?_, norm_sub_le_trans_ultrametric₂ ((E.law_spec a hr.2 hx hy).2 n) ?_⟩
  · rw [← pow_one (idealOfVars K R)]; exact aeval_mem hI (by rw [pow_one]; exact (E.base.pol_spec a n).1)
  · convert add_mem (aeval_mem hI (E.base.pol_spec a n).2) (add_mem (Ideal.mul_mem_left _ (C a) u2) v2) using 1
    simp [defect, map_ell]; ring
  · rw [aeval_eq_bind₁, eval₂Hom_bind₁]
    exact E.ev_lip (pow_nonneg hr.1 _) (fun i => (two hx hy i).trans hr.2.le) (fun i => (hle (hI i)).trans hr.2.le) (Fin.forall_fin_two.2 ⟨u3, v3⟩) _

variable {E} in
theorem Rep.close {b b'} (h : E.Rep x b) (h' : E.Rep y b') {c : ℕ} (hc : p ∣ c)
    (e : ∀ n, ∃ W, b n - b' n - p ^ n * c * W ∈ idealOfVars K R ^ (n + 2)) : ‖x - y‖ ≤ ‖(c : K)‖ := by
  obtain ⟨r, h, h', hr⟩ := (h.and (h'.and (Ico_mem_nhdsLT one_pos))).exists
  have := (pow_tendsto hr.1 hr.2 (shift_mono 2)).max (tendsto_const_nhds (x := ‖(c : K)‖))
  rw [max_eq_right (norm_nonneg _)] at this
  refine ge_of_tendsto' this fun n => ?_
  obtain ⟨U, u1, u2, u3⟩ := h n
  obtain ⟨V, v1, v2, v3⟩ := h' n
  obtain ⟨W, e⟩ := e n
  obtain ⟨W', e'⟩ := E.base.close (W := W) (n := n) (k := n + 1) u1 v1 (Nat.cast_dvd_cast hc) (by convert add_mem (sub_mem u2 v2) e using 1; ring)
  refine nle (b := c * E.ev (cut r) W') (le_max_of_le_left ?_) (nmul' le_sup_right (E.ev_le (fun i => (cut_le hr.1 i).trans hr.2.le) _))
  refine le_of_eq_of_le (congrArg norm ?_) (norm_add_le_of_le_ultrametric₄ (norm_sub_le_of_le_ultrametric₂ u3 v3) (E.ev_pow hr.1 hr.2 (cut_le hr.1) e'))
  simp only [map_sub, map_add, map_mul, map_natCast]; ring

variable {E} in
theorem Rep.eq {b b'} (h : E.Rep x b) (h' : E.Rep y b') (e : ∀ n, b n = b' n := by intro; simp only [map_one, map_zero, map_add, map_mul, map_neg]; ring) :
    x = y := by simpa [sub_eq_zero] using h.close h' (dvd_zero p) (by simp [e])

@[ext] structure Pt (E : IntegralType p f R K) where
  c : K
  lt : ‖c‖ < 1

instance : Zero E.Pt := ⟨0, by simp⟩
instance : Add E.Pt := ⟨fun x y => ⟨E.law 1 x.c y.c, E.law_lt _ x.lt y.lt⟩⟩
instance : SMul R E.Pt := ⟨fun a x => ⟨E.law a x.c 0, E.law_lt _ x.lt (by simp)⟩⟩
instance : Neg E.Pt := ⟨fun x => (-1 : R) • x⟩

variable {E}
theorem Pt.rep (x : E.Pt) : E.Rep x.c fun n => ell p (p ^ f) n (X x.c) := E.rep_var x.lt
theorem Rep.add {x y : E.Pt} {b b'} (h : E.Rep x.c b) (h' : E.Rep y.c b') : E.Rep (x + y).c fun n => C 1 * b n + b' n := h.op 1 h'
theorem Rep.smul {x : E.Pt} {b} (h : E.Rep x.c b) (a : R) : E.Rep (a • x).c fun n => C a * b n + 0 := h.op a E.rep_zero

instance : AddCommGroup E.Pt :=
  { AddGroup.ofLeftAxioms (G := E.Pt) (fun x y z => Pt.ext (((x.rep.add y.rep).add z.rep).eq (x.rep.add (y.rep.add z.rep))))
      (fun x => Pt.ext ((E.rep_zero.op 1 x.rep).eq x.rep)) fun x => Pt.ext (((x.rep.smul (-1)).add x.rep).eq E.rep_zero) with
    add_comm x y := Pt.ext ((x.rep.add y.rep).eq (y.rep.add x.rep)) }

instance : Module R E.Pt := .ofMinimalAxioms
  (fun a x y => Pt.ext (((x.rep.add y.rep).smul a).eq ((x.rep.smul a).add (y.rep.smul a))))
  (fun a b x => Pt.ext ((x.rep.smul (a + b)).eq ((x.rep.smul a).add (x.rep.smul b))))
  (fun a b x => Pt.ext ((x.rep.smul (a * b)).eq ((x.rep.smul b).smul a))) fun x => Pt.ext ((x.rep.smul 1).eq x.rep)

namespace Pt
variable (a : R) (x y : E.Pt)
@[simp] theorem c_zero : (0 : E.Pt).c = 0 := rfl
theorem c_add : (x + y).c = E.law 1 x.c y.c := rfl
theorem c_smul : (a • x).c = E.law a x.c 0 := rfl
theorem c_op : (a • x + y).c = E.law a x.c y.c := ((x.rep.smul a).add y.rep).eq (x.rep.op a y.rep)
theorem c_teich (ha : a ^ p ^ f = a) : (a • x).c = E.τ a * x.c := (x.rep.smul a).eq (E.rep_teich x.lt ha) (by simp)

theorem c_p : ‖((p : R) • x).c - x.c ^ p ^ f‖ ≤ ‖(p : K)‖ := by
  have := E.rep_mon x.lt 1 (pow_pos hp.1.pos f)
  simp only [map_one, one_mul] at this
  refine (x.rep.smul p).close this dvd_rfl fun n => ⟨X x.c, ?_⟩
  convert neg_mem (Ideal.pow_le_pow_right (Nat.lt_pow_self (n := n + 1) E.base.two_le_q) (Ideal.pow_mem_pow (X_mem (R := R) x.c) _)) using 1
  have := ell_succ (p := p) (q := p ^ f) n (X x.c : MvPolynomial K R)
  rw [ell] at this
  rw [map_natCast]; linear_combination -this

theorem smul_le : ‖(a • x).c‖ ≤ ‖x.c‖ := by simpa [c_smul] using E.law_le a x.lt (0 : E.Pt).lt

theorem norm_sub : ‖x.c - y.c‖ = ‖(x - y).c‖ := by
  have key (x y z : E.Pt) : ‖(x + z).c - (y + z).c‖ ≤ ‖x.c - y.c‖ := E.law_lip 1 x.lt z.lt y.lt z.lt le_rfl (by simp)
  exact le_antisymm (by simpa using key (x - y) 0 y) (by simpa [← sub_eq_add_neg] using key x y (-y))

instance : NormedAddCommGroup E.Pt := AddGroupNorm.toNormedAddCommGroup
  { toFun x := ‖x.c‖
    map_zero' := by simp
    add_le' x y := (E.law_le 1 x.lt y.lt).trans (by simp)
    neg' x := by simpa using (norm_sub 0 x).symm
    eq_zero_of_map_eq_zero' _ h := Pt.ext (norm_eq_zero.1 h) }

instance : IsUltrametricDist E.Pt := IsUltrametricDist.isUltrametricDist_of_forall_norm_add_le_max_norm fun x y => E.law_le 1 x.lt y.lt
end Pt
end IntegralType
end ArtinSoluble.P.Honda
