import Gln.Functoriality.SmallRank.Statements.Ramanujan.SymmetricExteriorSquareAsai
import Gln.Functoriality.SmallRank.Statements.IndependentRestatements.CuspFormsGLn
import Gln.Functoriality.SmallRank.Statements.Ramanujan.Temperedness
import Gln.Functoriality.SmallRank.Statements.Ramanujan.ExactLifts
import Gln.Functoriality.SmallRank.LFunctions.Asai.DirichletMeans
import Gln.Functoriality.SmallRank.LFunctions.ArtinConjecture.EulerProductHolomorphy
import Gln.Functoriality.SmallRank.Statements.Ramanujan.AsaiPoles
import Gln.Functoriality.SmallRank.LFunctions.ExteriorSquare.Statement
section
open NumberField IsDedekindDomain Filter Topology Complex
open scoped Classical
noncomputable section
namespace CyclicBaseChange.RankOneHeckeEigenvalue
open RamanujanSelberg
variable {F : Type} [Field F] [NumberField F]

lemma norm_one_of {H : Type} [Group H] {φ : H → ℂ} {C : ℝ} (hb : ∀ g, ‖φ g‖ ≤ C) (hn : φ ≠ 0) {T : H} {c : ℂ}
    (hT : ∀ g, φ (g * T) = c * φ g) : ‖c‖ = 1 := by
  obtain ⟨g₀, h0⟩ : ∃ g, φ g ≠ 0 := by
    by_contra hh
    exact hn (funext fun g => by_contra fun h0 => hh ⟨g, h0⟩)
  have hp : ∀ (n : ℕ) g, φ (g * T ^ n) = c ^ n * φ g := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      intro g
      rw [pow_succ, ← mul_assoc, hT, ih]
      ring
  have p0 : 0 < ‖φ g₀‖ := norm_pos_iff.2 h0
  have up : ∀ n : ℕ, ‖c‖ ^ n * ‖φ g₀‖ ≤ C := fun n => by
    have := hb (g₀ * T ^ n)
    rwa [hp, norm_mul, norm_pow] at this
  have dn : ∀ n : ℕ, ‖φ g₀‖ ≤ ‖c‖ ^ n * C := fun n => by
    have := hp n (g₀ * (T ^ n)⁻¹)
    rw [inv_mul_cancel_right] at this
    rw [this, norm_mul, norm_pow]
    exact mul_le_mul_of_nonneg_left (hb _) (by positivity)
  refine le_antisymm ?_ ?_
  · by_contra hc
    replace hc := not_le.1 hc
    obtain ⟨n, hn'⟩ := ((tendsto_pow_atTop_atTop_of_one_lt hc).eventually_gt_atTop (C / ‖φ g₀‖)).exists
    have := up n
    rw [div_lt_iff₀ p0] at hn'
    linarith
  · by_contra hc
    replace hc := not_le.1 hc
    have t := (tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg c) hc).mul_const C
    rw [zero_mul] at t
    obtain ⟨n, hn'⟩ := (t.eventually_lt_const p0).exists
    linarith [dn n]

lemma glOne_mul_comm {A : Type} [CommRing A] (x y : Matrix.GeneralLinearGroup (Fin 1) A) : x * y = y * x := by
  refine Units.ext ?_
  ext i j
  obtain rfl : i = 0 := Subsingleton.elim _ _
  obtain rfl : j = 0 := Subsingleton.elim _ _
  simp [Matrix.mul_apply, mul_comm]

lemma hecke_one (v : Pl F) {φ : G F 1 → ℂ} (hK : ∀ k ∈ KO v 1, ∀ g, φ (g * finitePlaceEmbedding v k) = φ g)
    (t : Matrix.GeneralLinearGroup (Fin 1) (v.adicCompletion F)) (g : G F 1) : hecke v t φ g = φ (g * finitePlaceEmbedding v t) := by
  have ho : MulAction.orbit (KO v 1) (t : _ ⧸ KO v 1) = {(t : _ ⧸ KO v 1)} := by
    ext x
    simp only [Set.mem_singleton_iff]
    constructor
    · rintro ⟨k, rfl⟩
      show (((k : Matrix.GeneralLinearGroup (Fin 1) (v.adicCompletion F)) * t : Matrix.GeneralLinearGroup (Fin 1) (v.adicCompletion F)) : _ ⧸ KO v 1) = _
      rw [glOne_mul_comm]
      refine QuotientGroup.eq.2 ?_
      simp
    · rintro rfl
      exact MulAction.mem_orbit_self _
  rw [hecke, ho, finsum_mem_singleton]
  have hm : t⁻¹ * (t : _ ⧸ KO v 1).out ∈ KO v 1 := QuotientGroup.eq.1 (QuotientGroup.out_eq' _).symm
  have := hK _ hm (g * finitePlaceEmbedding v t)
  rw [mul_assoc, ← map_mul, mul_inv_cancel_left] at this
  exact this

lemma ex_unif (v : Pl F) : ∃ ϖ, Unif v ϖ := by
  obtain ⟨π, hπ⟩ := v.valuation_exists_uniformizer F
  have h : Valued.v (π : v.adicCompletion F) = WithZero.exp (-1 : ℤ) := by
    rw [HeightOneSpectrum.valuedAdicCompletion_eq_valuation']
    exact hπ
  have h0 : (π : v.adicCompletion F) ≠ 0 := by
    intro e
    rw [e, map_zero] at h
    exact WithZero.zero_ne_coe h
  exact ⟨Units.mk0 _ h0, h⟩

lemma norm_c (χ : Form F) (hχ : χ.n = 1) {v : Pl F} {c : ℂ} (hs : Sat v χ.φ {c}) : ‖c‖ = 1 := by
  obtain ⟨n, pos, φ, cu⟩ := χ
  simp only at hχ hs
  subst hχ
  obtain ⟨ϖ, hϖ⟩ := ex_unif v
  obtain ⟨-, hK, hE⟩ := hs
  obtain ⟨C, hC⟩ := cu.bdd
  refine norm_one_of hC cu.ne (T := finitePlaceEmbedding v (blockScalarDiagonal 1 ϖ)) fun g => ?_
  have := hE ϖ hϖ 1 le_rfl g
  rw [hecke_one v hK] at this
  have e1 : ({c} : Multiset ℂ).esymm 1 = c := by
    rw [Multiset.esymm, Multiset.powersetCard_one]
    simp
  rw [this, e1]
  simp

lemma ord_eq {L M : ℂ → ℂ} {y : ℝ} (hL : MeromorphicOn L Set.univ) (hM : MeromorphicOn M Set.univ)
    (he : ∀ s : ℂ, y < s.re → L s = M s) (p : ℂ) : meromorphicOrderAt L p = meromorphicOrderAt M p := by
  have hh : MeromorphicOn (fun s => L s - M s) Set.univ := fun s _ => (hL s trivial).fun_sub (hM s trivial)
  let s₁ : ℂ := ((y + 1 : ℝ) : ℂ)
  have r1 : y < s₁.re := by simp only [s₁, Complex.ofReal_re]; linarith
  have o1 : IsOpen {s : ℂ | y < s.re} := isOpen_lt continuous_const Complex.continuous_re
  have t1 : meromorphicOrderAt (fun s => L s - M s) s₁ = ⊤ := by
    rw [meromorphicOrderAt_eq_top_iff]
    filter_upwards [nhdsWithin_le_nhds (o1.mem_nhds r1)] with z a
    rw [he z a, sub_self]
  have tp : meromorphicOrderAt (fun s => L s - M s) p = ⊤ := by
    by_contra hne
    exact hh.meromorphicOrderAt_ne_top_of_isPreconnected isPreconnected_univ (x := p) trivial trivial hne t1
  refine meromorphicOrderAt_congr ?_
  filter_upwards [meromorphicOrderAt_eq_top_iff.1 tp] with z hz
  exact sub_eq_zero.1 hz

end CyclicBaseChange.RankOneHeckeEigenvalue
end
end
section
open Filter Complex Topology
open scoped Classical
noncomputable section
namespace CyclicBaseChange.A.AsaiPoleTransport
def HasEntireNonvanishingContinuation {ι : Type} (T : ℂ → ι → ℂ) (P : ℂ → ℂ) : Prop := ∃ (f : ℂ → ℂ) (x₀ : ℝ),
  Differentiable ℂ f ∧ (∀ s : ℂ, 1 ≤ s.re → f s ≠ 0) ∧ ∀ z : ℂ, x₀ < z.re → ∃ a, HasProd (T z) a ∧ f z = P z * a
theorem meromorphicOrderAt_eq_zero_of_ne_zero {g : ℂ → ℂ} {c : ℂ} (h : AnalyticAt ℂ g c) (n : g c ≠ 0) : meromorphicOrderAt g c = 0 := by
  have : meromorphicOrderAt g c = ((0 : ℤ) : WithTop ℤ) :=
    (meromorphicOrderAt_eq_int_iff h.meromorphicAt).2 ⟨g, h, n, by simp⟩
  simpa using this
theorem meromorphicOrderAt_div_sub_eq_neg_one {f : ℂ → ℂ} {c : ℂ} (h : AnalyticAt ℂ f c) (n : f c ≠ 0) :
    meromorphicOrderAt (fun s => f s / (s - c)) c = ((-1 : ℤ) : WithTop ℤ) := by
  have m : MeromorphicAt (fun s => f s / (s - c)) c :=
    h.meromorphicAt.div (by fun_prop : AnalyticAt ℂ (fun s : ℂ => s - c) c).meromorphicAt
  refine (meromorphicOrderAt_eq_int_iff m).2 ⟨f, h, n, Eventually.of_forall fun z => ?_⟩
  simp [zpow_neg, div_eq_inv_mul]
theorem noZero0 {f : ℂ → ℂ} (d : Differentiable ℂ f) (n : ∀ s : ℂ, 1 ≤ s.re → f s ≠ 0) : NoZero f :=
  ⟨fun s _ => (d.analyticAt s).meromorphicAt, fun s hs => .inl (meromorphicOrderAt_eq_zero_of_ne_zero (d.analyticAt s) (n s hs))⟩
theorem analyticAt_div_sub_of_ne {f : ℂ → ℂ} (d : Differentiable ℂ f) {c s : ℂ} (h : s ≠ c) : AnalyticAt ℂ (fun s => f s / (s - c)) s :=
  (d.analyticAt s).div (by fun_prop) (sub_ne_zero.2 h)
theorem noZero1 {f : ℂ → ℂ} (d : Differentiable ℂ f) (n : ∀ s : ℂ, 1 ≤ s.re → f s ≠ 0) {c : ℂ} (hc : c.re = 1) :
    NoZero fun s => f s / (s - c) := by
  refine ⟨fun s _ => (d.analyticAt s).meromorphicAt.div (by fun_prop : AnalyticAt ℂ (fun s : ℂ => s - c) s).meromorphicAt,
    fun s hs => ?_⟩
  by_cases e : s = c
  · subst e
    exact .inr ⟨hc, meromorphicOrderAt_div_sub_eq_neg_one (d.analyticAt s) (n s hs)⟩
  · exact .inl (meromorphicOrderAt_eq_zero_of_ne_zero (analyticAt_div_sub_of_ne d e) (div_ne_zero (n s hs) (sub_ne_zero.2 e)))
theorem re_c (t : ℝ) : (1 + t * I : ℂ).re = 1 := by simp
theorem share1 {f f' : ℂ → ℂ} (d : Differentiable ℂ f) (n : ∀ s : ℂ, 1 ≤ s.re → f s ≠ 0) (d' : Differentiable ℂ f')
    (n' : ∀ s : ℂ, 1 ≤ s.re → f' s ≠ 0) (t : ℝ) (D : ℝ → Prop) (hD : ∀ u, D u ↔ u = t) :
    Share (fun s => f s / (s - (1 + t * I))) f' D := by
  refine ⟨noZero1 d n (re_c t), noZero0 d' n', fun u => ?_⟩
  have r : 1 ≤ (1 + u * I : ℂ).re := (re_c u).ge
  rw [meromorphicOrderAt_eq_zero_of_ne_zero (d'.analyticAt _) (n' _ r), add_zero]
  by_cases e : u = t
  · subst e
    rw [if_pos ((hD u).2 rfl)]
    exact meromorphicOrderAt_div_sub_eq_neg_one (d.analyticAt _) (n _ r)
  · rw [if_neg fun h => e ((hD u).1 h)]
    have ne : (1 + u * I : ℂ) ≠ 1 + t * I := fun h => e (by
      have := congrArg Complex.im h
      simpa using this)
    exact meromorphicOrderAt_eq_zero_of_ne_zero (analyticAt_div_sub_of_ne d ne) (div_ne_zero (n _ r) (sub_ne_zero.2 ne))
theorem share_comm {L L' : ℂ → ℂ} {D : ℝ → Prop} (h : Share L L' D) : Share L' L D :=
  ⟨h.2.1, h.1, fun t => by rw [add_comm]; exact h.2.2 t⟩
theorem ident {u v : ℂ → ℂ} (du : Differentiable ℂ u) (dv : Differentiable ℂ v) (x : ℝ) (h : ∀ z : ℂ, x < z.re → u z = v z) :
    u = v := by
  have au : AnalyticOnNhd ℂ u Set.univ := fun s _ => du.analyticAt s
  have av : AnalyticOnNhd ℂ v Set.univ := fun s _ => dv.analyticAt s
  refine au.eq_of_eventuallyEq av (z₀ := ((x + 1 : ℝ) : ℂ)) ?_
  have o : IsOpen {z : ℂ | x < z.re} := isOpen_lt continuous_const Complex.continuous_re
  filter_upwards [o.mem_nhds (by simp : ((x + 1 : ℝ) : ℂ) ∈ {z : ℂ | x < z.re})] with z hz using h z hz
theorem pole_pole {ι : Type} {T : ℂ → ι → ℂ} {t u : ℝ} (a : HasEntireNonvanishingContinuation T fun s => s - 1 - t * I) (b : HasEntireNonvanishingContinuation T fun s => s - 1 - u * I) :
    t = u := by
  obtain ⟨f, x, df, nf, hf⟩ := a
  obtain ⟨g, y, dg, ng, hg⟩ := b
  have e := ident (u := fun s => f s * (s - 1 - u * I)) (v := fun s => g s * (s - 1 - t * I)) (by fun_prop) (by fun_prop) (max x y)
    fun z hz => by
      obtain ⟨a, ha, e1⟩ := hf z ((le_max_left _ _).trans_lt hz)
      obtain ⟨a', ha', e2⟩ := hg z ((le_max_right _ _).trans_lt hz)
      rw [ha.unique ha'] at e1
      simp only [e1, e2]
      ring
  have e' := congrFun e (1 + t * I)
  have : f (1 + t * I) * ((t - u : ℝ) * I) = 0 := by
    have z : g (1 + t * I) * (1 + t * I - 1 - t * I) = 0 := by ring
    simp only [z] at e'
    rw [← e']
    push_cast
    ring
  rcases mul_eq_zero.1 this with h | h
  · exact absurd h (nf _ (re_c t).ge)
  · rcases mul_eq_zero.1 h with h | h
    · exact sub_eq_zero.1 (by exact_mod_cast h)
    · exact absurd h I_ne_zero
theorem pole_one {ι : Type} {T : ℂ → ι → ℂ} {t : ℝ} (a : HasEntireNonvanishingContinuation T fun s => s - 1 - t * I) (b : HasEntireNonvanishingContinuation T 1) : False := by
  obtain ⟨f, x, df, nf, hf⟩ := a
  obtain ⟨g, y, dg, ng, hg⟩ := b
  have e := ident (u := f) (v := fun s => g s * (s - 1 - t * I)) df (by fun_prop) (max x y) fun z hz => by
    obtain ⟨a, ha, e1⟩ := hf z ((le_max_left _ _).trans_lt hz)
    obtain ⟨a', ha', e2⟩ := hg z ((le_max_right _ _).trans_lt hz)
    rw [ha.unique ha'] at e1
    simp only [e1, e2, Pi.one_apply]
    ring
  refine nf (1 + t * I) (re_c t).ge ?_
  rw [congrFun e]
  ring
theorem hp1 {ι : Type} {T : ℂ → ι → ℂ} (a : HasEntireNonvanishingContinuation T 1) : ∃ (f : ℂ → ℂ) (x : ℝ), Differentiable ℂ f ∧ (∀ s : ℂ, 1 ≤ s.re → f s ≠ 0) ∧
    ∀ z : ℂ, x < z.re → HasProd (T z) (f z) := by
  obtain ⟨f, x, df, nf, hf⟩ := a
  refine ⟨f, x, df, nf, fun z hz => ?_⟩
  obtain ⟨a, ha, e⟩ := hf z hz
  simpa [e] using ha
theorem hp2 {ι : Type} {T : ℂ → ι → ℂ} {t : ℝ} (a : HasEntireNonvanishingContinuation T fun s => s - 1 - t * I) : ∃ (f : ℂ → ℂ) (x : ℝ), Differentiable ℂ f ∧
    (∀ s : ℂ, 1 ≤ s.re → f s ≠ 0) ∧ ∀ z : ℂ, x < z.re → HasProd (T z) (f z / (z - (1 + t * I))) := by
  obtain ⟨f, x, df, nf, hf⟩ := a
  refine ⟨f, max x 1, df, nf, fun z hz => ?_⟩
  obtain ⟨a, ha, e⟩ := hf z ((le_max_left _ _).trans_lt hz)
  have n : z - (1 + t * I) ≠ 0 := fun h => by
    have := congrArg Complex.re h
    have r : 1 < z.re := (le_max_right _ _).trans_lt hz
    simp at this
    linarith
  have : f z / (z - (1 + t * I)) = a := by
    have e' : f z = (z - (1 + t * I)) * a := e.trans (by simp only []; ring)
    rw [e']
    field_simp
  rwa [this]
theorem side {ι : Type} {T T' : ℂ → ι → ℂ} {D : ℝ → Prop} {t : ℝ} (hD : ∀ u, D u ↔ u = t) (a : HasEntireNonvanishingContinuation T fun s => s - 1 - t * I)
    (b : HasEntireNonvanishingContinuation T' 1) : ∃ (L L' : ℂ → ℂ) (x : ℝ), (∀ s : ℂ, x < s.re → HasProd (T s) (L s) ∧ HasProd (T' s) (L' s)) ∧
      (∀ s : ℂ, s.re ≠ 1 → AnalyticAt ℂ L s ∧ AnalyticAt ℂ L' s) ∧ Share L L' D := by
  obtain ⟨f, x, df, nf, hf⟩ := hp2 a
  obtain ⟨g, y, dg, ng, hg⟩ := hp1 b
  refine ⟨_, g, max x y, fun s hs => ⟨hf s ((le_max_left _ _).trans_lt hs), hg s ((le_max_right _ _).trans_lt hs)⟩,
    fun s hs => ⟨analyticAt_div_sub_of_ne df fun e => hs (by rw [e]; exact re_c t), dg.analyticAt s⟩, share1 df nf dg ng t D hD⟩
theorem main {ι : Type} (T T' : ℂ → ι → ℂ) (D : ℝ → Prop) (h0 : (∀ t, ¬ D t) → HasEntireNonvanishingContinuation T 1 ∧ HasEntireNonvanishingContinuation T' 1)
    (h1 : ∀ t, D t → (HasEntireNonvanishingContinuation T (fun s => s - 1 - t * I) ∧ HasEntireNonvanishingContinuation T' 1) ∨ (HasEntireNonvanishingContinuation T 1 ∧ HasEntireNonvanishingContinuation T' fun s => s - 1 - t * I)) :
    ∃ (L L' : ℂ → ℂ) (x : ℝ), (∀ s : ℂ, x < s.re → HasProd (T s) (L s) ∧ HasProd (T' s) (L' s)) ∧
      (∀ s : ℂ, s.re ≠ 1 → AnalyticAt ℂ L s ∧ AnalyticAt ℂ L' s) ∧ Share L L' D := by
  by_cases h : ∃ t, D t
  · obtain ⟨t, ht⟩ := h
    have hD : ∀ u, D u ↔ u = t := fun u => ⟨fun hu => by
      rcases h1 t ht with ⟨a, a'⟩ | ⟨a, a'⟩ <;> rcases h1 u hu with ⟨b, b'⟩ | ⟨b, b'⟩
      · exact (pole_pole a b).symm
      · exact (pole_one a b).elim
      · exact (pole_one b a).elim
      · exact (pole_pole a' b').symm, fun e => e ▸ ht⟩
    rcases h1 t ht with ⟨a, b⟩ | ⟨b, a⟩
    · exact side hD a b
    · obtain ⟨L, L', x, p, q, r⟩ := side hD a b
      exact ⟨L', L, x, fun s hs => (p s hs).symm, fun s hs => (q s hs).symm, share_comm r⟩
  · obtain ⟨a, b⟩ := h0 fun t ht => h ⟨t, ht⟩
    obtain ⟨f, x, df, nf, hf⟩ := hp1 a
    obtain ⟨g, y, dg, ng, hg⟩ := hp1 b
    refine ⟨f, g, max x y, fun s hs => ⟨hf s ((le_max_left _ _).trans_lt hs), hg s ((le_max_right _ _).trans_lt hs)⟩,
      fun s _ => ⟨df.analyticAt s, dg.analyticAt s⟩, noZero0 df nf, noZero0 dg ng, fun t => ?_⟩
    have r : 1 ≤ (1 + t * I : ℂ).re := (re_c t).ge
    rw [meromorphicOrderAt_eq_zero_of_ne_zero (df.analyticAt _) (nf _ r), meromorphicOrderAt_eq_zero_of_ne_zero (dg.analyticAt _) (ng _ r), if_neg fun ht => h ⟨t, ht⟩]
    rfl
end CyclicBaseChange.A.AsaiPoleTransport
end
end
section
open NumberField IsDedekindDomain Filter Complex Topology
open scoped Classical
noncomputable section
namespace CyclicBaseChange
open RamanujanSelberg
namespace PartialLFunctionPoleOrder
section
variable {F : Type} [Field F] [NumberField F]
theorem q_gt (v : Pl F) : 1 < q v := by
  have h0 : Ideal.absNorm v.asIdeal ≠ 0 := fun h => v.ne_bot (Ideal.absNorm_eq_zero_iff.1 h)
  have h1 : Ideal.absNorm v.asIdeal ≠ 1 := fun h => v.isPrime.ne_top (Ideal.absNorm_eq_one_iff.1 h)
  have : 2 ≤ Ideal.absNorm v.asIdeal := by omega
  have : (2 : ℝ) ≤ (Ideal.absNorm v.asIdeal : ℝ) := by exact_mod_cast this
  unfold q; linarith
theorem q_pos (v : Pl F) : 0 < q v := by have := q_gt v; linarith
theorem qc_ne (v : Pl F) : ((q v : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (q_pos v).ne'
theorem norm_X (v : Pl F) {s : ℂ} (hs : 1 ≤ s.re) : ‖((q v : ℝ) : ℂ) ^ (-s)‖ ≤ (q v)⁻¹ := by
  rw [Complex.norm_cpow_eq_rpow_re_of_pos (q_pos v), ← Real.rpow_neg_one]
  exact Real.rpow_le_rpow_of_exponent_le (q_gt v).le (by simp; linarith)
theorem X_diff (v : Pl F) {E : ℂ → ℂ} (h : Differentiable ℂ E) :
    Differentiable ℂ fun s : ℂ => E (((q v : ℝ) : ℂ) ^ (-s)) :=
  h.comp ((differentiable_neg).const_cpow (Or.inl (qc_ne v)))
theorem ext_prod {S S' : Finset (Pl F)} (h : S ⊆ S') (g : Pl F → ℂ) {A : ℂ}
    (hp : HasProd (fun v : {v // v ∉ S'} => g v.1) A) :
    HasProd (fun v : {v // v ∉ S} => g v.1) (A * ∏ v ∈ S' \ S, g v) := by
  have h1 : HasProd (Set.mulIndicator {v | v ∉ S'} g) A := hasProd_subtype_iff_mulIndicator.1 hp
  have h2 : HasProd (Set.mulIndicator (↑(S' \ S) : Set (Pl F)) g) (∏ v ∈ S' \ S, g v) :=
    hasProd_subtype_iff_mulIndicator.1 (Finset.hasProd (S' \ S) g)
  have h3 := h1.mul h2
  have h4 : HasProd (Set.mulIndicator {v | v ∉ S} g) (A * ∏ v ∈ S' \ S, g v) := by
    convert h3 using 1
    funext v
    by_cases a : v ∈ S <;> by_cases b : v ∈ S' <;> simp [Set.mulIndicator, a, b]
    exact absurd (h a) b
  exact hasProd_subtype_iff_mulIndicator.2 h4
theorem mero_fac {T : Finset (Pl F)} {E : Pl F → ℂ → ℂ} (hd : ∀ v ∈ T, Differentiable ℂ (E v)) (s : ℂ) :
    MeromorphicAt (fun s : ℂ => ∏ v ∈ T, (E v (((q v : ℝ) : ℂ) ^ (-s)))⁻¹) s := by
  induction T using Finset.induction_on with
  | empty => simp only [Finset.prod_empty]; exact MeromorphicAt.const (1 : ℂ) s
  | insert a T ha ih =>
    simp only [Finset.prod_insert ha]
    exact (((X_diff a (hd a (by simp))).analyticAt s).meromorphicAt.inv).mul
      (ih fun v hv => hd v (by simp [hv]))
theorem analyticAt_prod_eulerFactor_inv_and_ne_zero {T : Finset (Pl F)} {E : Pl F → ℂ → ℂ} (hd : ∀ v ∈ T, Differentiable ℂ (E v)) {s : ℂ}
    (hz : ∀ v ∈ T, E v (((q v : ℝ) : ℂ) ^ (-s)) ≠ 0) :
    AnalyticAt ℂ (fun s : ℂ => ∏ v ∈ T, (E v (((q v : ℝ) : ℂ) ^ (-s)))⁻¹) s ∧
      ∏ v ∈ T, (E v (((q v : ℝ) : ℂ) ^ (-s)))⁻¹ ≠ 0 := by
  induction T using Finset.induction_on with
  | empty => simpa using analyticAt_const
  | insert a T ha ih =>
    simp only [Finset.prod_insert ha]
    obtain ⟨i1, i2⟩ := ih (fun v hv => hd v (by simp [hv])) (fun v hv => hz v (by simp [hv]))
    exact ⟨(((X_diff a (hd a (by simp))).analyticAt s).inv (hz a (by simp))).mul i1,
      mul_ne_zero (inv_ne_zero (hz a (by simp))) i2⟩
def bk (T : Finset (Pl F)) (E : Pl F → ℂ → ℂ) (L : ℂ → ℂ) (s : ℂ) : ℂ :=
  L s * ∏ v ∈ T, (E v (((q v : ℝ) : ℂ) ^ (-s)))⁻¹
theorem continuation_mul_eulerFactors {S S' : Finset (Pl F)} (h : S ⊆ S') {E : Pl F → ℂ → ℂ} {L : ℂ → ℂ} {x : ℝ}
    (hE : Euler E S' x L) (hm : MeromorphicOn L Set.univ) (hd : ∀ v ∈ S' \ S, Differentiable ℂ (E v)) :
    CuspFormTheorems.Cont S E (bk (S' \ S) E L) :=
  ⟨fun s _ => (hm s trivial).mul (mero_fac hd s), x, fun s hs =>
    ext_prod h (fun v => (E v (((q v : ℝ) : ℂ) ^ (-s)))⁻¹) (hE s hs)⟩
theorem meromorphicOrderAt_mul_eulerFactors {T : Finset (Pl F)} {E : Pl F → ℂ → ℂ} {L : ℂ → ℂ} {s : ℂ} (hm : MeromorphicAt L s)
    (hd : ∀ v ∈ T, Differentiable ℂ (E v)) (hz : ∀ v ∈ T, E v (((q v : ℝ) : ℂ) ^ (-s)) ≠ 0) :
    meromorphicOrderAt (bk T E L) s = meromorphicOrderAt L s := by
  obtain ⟨a, b⟩ := analyticAt_prod_eulerFactor_inv_and_ne_zero hd hz
  have e : bk T E L = L * fun s : ℂ => ∏ v ∈ T, (E v (((q v : ℝ) : ℂ) ^ (-s)))⁻¹ := rfl
  have o : meromorphicOrderAt (fun s : ℂ => ∏ v ∈ T, (E v (((q v : ℝ) : ℂ) ^ (-s)))⁻¹) s = 0 := by
    rw [a.meromorphicOrderAt_eq, a.analyticOrderAt_eq_zero.2 b]; rfl
  rw [e, meromorphicOrderAt_mul hm a.meromorphicAt, o, add_zero]
end
theorem eul_diff (a : Multiset ℂ) : Differentiable ℂ (CuspFormTheorems.eul a) := by
  induction a using Multiset.induction_on with
  | empty =>
    have : CuspFormTheorems.eul 0 = fun _ => 1 := by funext X; simp [CuspFormTheorems.eul]
    rw [this]; exact differentiable_const _
  | cons z a ih =>
    have : CuspFormTheorems.eul (z ::ₘ a) = fun X => (1 - z * X) * CuspFormTheorems.eul a X := by funext X; simp [CuspFormTheorems.eul]
    rw [this]
    exact ((differentiable_const _).sub ((differentiable_const _).mul differentiable_id)).mul ih
theorem eul_ne {a : Multiset ℂ} {X : ℂ} (h : ∀ z ∈ a, ‖z * X‖ < 1) : CuspFormTheorems.eul a X ≠ 0 := by
  refine Multiset.prod_ne_zero fun h0 => ?_
  obtain ⟨z, hz, e⟩ := Multiset.mem_map.1 h0
  have : z * X = 1 := by linear_combination -e
  have h1 := h z hz
  rw [this] at h1; simp at h1
theorem sym2_eq (a : Multiset ℂ) : sym2 a = CuspFormTheorems.sym2 a := add_comm _ _
theorem mero_of {L g : ℂ → ℂ} {p p' : ℂ} (gd : Differentiable ℂ g)
    (hg : ∀ s : ℂ, s ≠ p → s ≠ p' → g s = (s - p) * (s - p') * L s) : MeromorphicOn L Set.univ := by
  intro z _
  have ne : ∀ w : ℂ, ∀ᶠ s in 𝓝[≠] z, s ≠ w := fun w => by
    by_cases e : z = w
    · subst e; exact eventually_mem_nhdsWithin
    · exact (eventually_ne_nhds e).filter_mono nhdsWithin_le_nhds
  have m : MeromorphicAt (fun s => g s / ((s - p) * (s - p'))) z :=
    (gd.analyticAt z).meromorphicAt.div
      (((analyticAt_id.sub analyticAt_const).mul (analyticAt_id.sub analyticAt_const)).meromorphicAt)
  refine m.congr ?_
  filter_upwards [ne p, ne p'] with s a b
  rw [hg s a b]
  have : (s - p) * (s - p') ≠ 0 := mul_ne_zero (sub_ne_zero.2 a) (sub_ne_zero.2 b)
  field_simp
theorem pole_of {L L' M M' : ℂ → ℂ} {D : ℝ → Prop} (h : Share L L' D) {P : Prop} (hP : P ↔ D 0)
    (e : meromorphicOrderAt M 1 = meromorphicOrderAt L 1) (e' : meromorphicOrderAt M' 1 = meromorphicOrderAt L' 1) :
    CuspFormTheorems.PoleAtOne P M M' := by
  obtain ⟨n, n', k⟩ := h
  have k0 := k 0
  simp only [ofReal_zero, zero_mul, add_zero] at k0
  unfold CuspFormTheorems.PoleAtOne
  rw [e, e']
  have a := n.2 1 (by simp)
  have b := n'.2 1 (by simp)
  have a' : meromorphicOrderAt L 1 = 0 ∨ meromorphicOrderAt L 1 = ((-1 : ℤ) : WithTop ℤ) := a.imp id fun h => h.2
  have b' : meromorphicOrderAt L' 1 = 0 ∨ meromorphicOrderAt L' 1 = ((-1 : ℤ) : WithTop ℤ) := b.imp id fun h => h.2
  refine ⟨fun p => ?_, fun p => ?_⟩
  · rw [if_pos (hP.1 p)] at k0
    rcases a' with a' | a' <;> rcases b' with b' | b' <;> rw [a', b'] at k0
    · norm_num at k0
    · exact Or.inr ⟨a', b'⟩
    · exact Or.inl ⟨a', b'⟩
    · exact absurd k0 (by decide)
  · rw [if_neg (fun d => p (hP.2 d))] at k0
    rcases a' with a' | a' <;> rcases b' with b' | b' <;> rw [a', b'] at k0
    · exact ⟨a', b'⟩
    · exact absurd k0 (by decide)
    · exact absurd k0 (by decide)
    · exact absurd k0 (by decide)
end PartialLFunctionPoleOrder
open PartialLFunctionPoleOrder
theorem restated_exterior_square (h : ExtSq) : CuspFormTheorems.FormCharacterTheorem := by
  intro F _ _ f χ S a c hn hs
  have hae : ∀ᶠ v in cofinite, Sat v f.φ (a v) ∧ Sat v χ.φ {c v} :=
    Filter.eventually_cofinite.2 (S.finite_toSet.subset fun v hv => by
      by_contra hS; exact hv (hs v hS))
  obtain ⟨S', ⟨L, L', x, t, e1, e2, m', g, gd, hg⟩, hS⟩ := ((h F f χ a c hn hae).and (eventually_ge_atTop S)).exists
  have m := mero_of gd (p := t * I) (p' := 1 + t * I) (L := L) fun s a b => by
    rw [hg s a b]; ring
  have dE : ∀ (b : Multiset ℂ) (c : ℂ), Differentiable ℂ fun X => CuspFormTheorems.eul b (c * X) := fun b c =>
    (eul_diff b).comp ((differentiable_const _).mul differentiable_id)
  have e2' : Euler (fun v X => inverseEulerFactor (CuspFormTheorems.sym2 (a v)) (c v * X)) S' x L' := by simpa only [sym2_eq] using e2
  exact ⟨⟨_, continuation_mul_eulerFactors hS (E := fun v X => CuspFormTheorems.eul (CuspFormTheorems.wedge2 (a v)) (c v * X)) e1 m fun v _ => dE _ _⟩,
    ⟨_, continuation_mul_eulerFactors hS (E := fun v X => CuspFormTheorems.eul (CuspFormTheorems.sym2 (a v)) (c v * X)) e2' m' fun v _ => dE _ _⟩⟩
end CyclicBaseChange
end
end
section
open NumberField IsDedekindDomain MeasureTheory Filter
open scoped Classical ComplexConjugate
noncomputable section
namespace CyclicBaseChange
namespace ConjugateCuspForm
open RamanujanSelberg
variable {F : Type} [Field F] [NumberField F]
theorem conj_fs {α : Type*} (s : Set α) (f : α → ℂ) : conj (∑ᶠ x ∈ s, f x) = ∑ᶠ x ∈ s, conj (f x) := by
  rw [finsum_mem_def, finsum_mem_def]
  have := (starRingAut (R := ℂ)).toAddEquiv.map_finsum (s.indicator f)
  refine Eq.trans this (finsum_congr fun x => ?_)
  by_cases h : x ∈ s <;> simp [h]
theorem esymm_conj (a : Multiset ℂ) (i : ℕ) : (a.map conj).esymm i = conj (a.esymm i) := by
  simp only [Multiset.esymm, Multiset.powersetCard_map, Multiset.map_map, map_multiset_sum]
  congr 1
  refine Multiset.map_congr rfl fun s _ => ?_
  simp [map_multiset_prod]
def cForm (f : Form F) : Form F where
  n := f.n
  pos := f.pos
  φ := fun g => conj (f.φ g)
  cusp :=
    { cont := Complex.continuous_conj.comp f.cusp.cont
      inv := fun γ g => by rw [f.cusp.inv]
      cen := fun z => by
        obtain ⟨c, hc⟩ := f.cusp.cen z
        exact ⟨conj c, fun g => by rw [hc, map_mul]⟩
      bdd := by
        obtain ⟨C, h⟩ := f.cusp.bdd
        exact ⟨C, fun g => by simpa using h g⟩
      cusp := fun i i0 i1 μ _ D hD g => by
        rw [integral_conj, f.cusp.cusp i i0 i1 μ D hD g, map_zero]
      ne := fun e => f.cusp.ne (funext fun g => by simpa using congrFun e g) }
theorem sat_conj {n : ℕ} {φ : G F n → ℂ} {v : Pl F} {a : Multiset ℂ} (h : Sat v φ a) :
    Sat v (fun g => conj (φ g)) (a.map conj) := by
  obtain ⟨c, k, e⟩ := h
  refine ⟨by simpa using c, fun k' hk g => by
    show conj (φ _) = conj (φ _)
    rw [k k' hk], fun ϖ hϖ i hi g => ?_⟩
  have := congrArg conj (e ϖ hϖ i hi g)
  rw [esymm_conj]
  simp only [map_mul, map_pow, Complex.conj_ofReal] at this
  exact (conj_fs _ _).symm.trans this
end ConjugateCuspForm
open ConjugateCuspForm
theorem restated_ramanujan_le_six_and_essSelfDual_seven (h6 : RamanujanRankLeSix) (h7 : RamanujanEssentiallySelfDualGL7) : CuspFormTheorems.T5 := by
  rintro F _ _ hF f hE (h | ⟨hn, χ, h1, hs⟩)
  · exact h6 F hF f h
  · refine h7 F hF f hn ⟨cForm χ, h1, hs.mono fun v ⟨a, c, ha, hc, e⟩ => ⟨a, conj c, ha, ?_, ?_⟩⟩
    · have := sat_conj hc
      rw [Multiset.map_singleton] at this
      exact this
    · have t : ‖c‖ = 1 := (h6 F hF χ (by omega)).2.2.2.1 v {c} hc c (by simp)
      have c0 : c ≠ 0 := by rintro rfl; simp at t
      rw [← Complex.inv_eq_conj t]
      have := congrArg (Multiset.map (c⁻¹ * ·)) e
      simp only [Multiset.map_map, Function.comp_def, ← mul_assoc, inv_mul_cancel₀ c0, one_mul, Multiset.map_id'] at this
      exact this
end CyclicBaseChange
end
end
section
open NumberField IsDedekindDomain Filter
open scoped Classical
noncomputable section
namespace CyclicBaseChange
open RamanujanSelberg
namespace CuspidalAdjointLift
def mon (x y z : ℂ) (t : ℕ × ℕ × ℕ) : ℂ := x ^ t.1 * y ^ t.2.1 * z ^ t.2.2
def weightedSumThree (x y z : ℂ) (t : ℕ × ℕ × ℕ) : ℂ := (t.1 : ℂ) * x + (t.2.1 : ℂ) * y + (t.2.2 : ℂ) * z
def T (a b : ℕ) : Multiset (ℕ × ℕ × ℕ) := (Finset.Icc b (a + b)).val.bind fun i => (Finset.Icc 0 b).val.bind fun j =>
  (Finset.Icc j i).val.map fun k => (k, i + j - k, a + 2 * b - (i + j))
theorem schur_T (a b : ℕ) (x y z : ℂ) : schur a b x y z = (T a b).map (mon x y z) := by
  simp only [schur, T, Multiset.map_bind, Multiset.map_map, Function.comp_def, mon]
theorem schurA_T (a b : ℕ) (x y z : ℂ) : gl3SchurFunctorWeights a b x y z = (T a b).map (weightedSumThree x y z) := by
  simp only [gl3SchurFunctorWeights, T, Multiset.map_bind, Multiset.map_map, Function.comp_def, weightedSumThree]
theorem T_three_zero : T 3 0 = {(3, 0, 0), (0, 3, 0), (0, 0, 3), (2, 1, 0), (2, 0, 1), (1, 2, 0), (0, 2, 1), (1, 0, 2), (0, 1, 2), (1, 1, 1)} := by
  decide
theorem T_one_one : T 1 1 = {(2, 0, 1), (2, 1, 0), (0, 2, 1), (1, 1, 1), (1, 2, 0), (0, 1, 2), (1, 0, 2), (1, 1, 1)} := by
  decide
theorem sym3_eq (x y z : ℂ) : CuspFormTheorems.sym3 x y z = schur 3 0 x y z := by
  rw [schur_T, T_three_zero]
  simp only [CuspFormTheorems.sym3, Multiset.insert_eq_cons, Multiset.map_cons, Multiset.map_singleton, mon]
  repeat' first | refine congrArg₂ Multiset.cons ?_ ?_ | refine congrArg (fun t : ℂ => ({t} : Multiset ℂ)) ?_
  all_goals ring_nf
theorem symmetricCubeSums_eq_gl3IrreducibleWeights (x y z : ℂ) : CuspFormTheorems.symmetricCubeSums x y z = gl3SchurFunctorWeights 3 0 x y z := by
  rw [schurA_T, T_three_zero]
  simp only [CuspFormTheorems.symmetricCubeSums, Multiset.insert_eq_cons, Multiset.map_cons, Multiset.map_singleton, weightedSumThree]
  repeat' first | refine congrArg₂ Multiset.cons ?_ ?_ | refine congrArg (fun t : ℂ => ({t} : Multiset ℂ)) ?_
  all_goals (push_cast; ring_nf)
theorem ad_eq {x y z : ℂ} (hx : x ≠ 0) : CuspFormTheorems.ad {x, y, z} = {x / y, x / z, y / x, y / y, y / z, z / x, z / y, z / z} := by
  simp only [CuspFormTheorems.ad, Multiset.insert_eq_cons, Multiset.cons_bind, Multiset.singleton_bind, Multiset.map_cons, Multiset.map_singleton,
    Multiset.cons_add, Multiset.singleton_add, div_self hx, Multiset.erase_cons_head]
theorem ad_mul {x y z : ℂ} (hx : x ≠ 0) (hy : y ≠ 0) (hz : z ≠ 0) :
    (CuspFormTheorems.ad {x, y, z}).map (({x, y, z} : Multiset ℂ).prod ^ 1 * ·) = schur 1 1 x y z := by
  rw [schur_T, T_one_one, ad_eq hx]
  simp only [Multiset.insert_eq_cons, Multiset.map_cons, Multiset.map_singleton, mon, Multiset.prod_cons, Multiset.prod_singleton]
  repeat' first | refine congrArg₂ Multiset.cons ?_ ?_ | refine congrArg (fun t : ℂ => ({t} : Multiset ℂ)) ?_
  all_goals field_simp
theorem sym2_eq (a : Multiset ℂ) : CuspFormTheorems.sym2 a = CyclicBaseChange.sym2 a := add_comm _ _
theorem symmetricSquareSums_eq (a : Multiset ℂ) : CuspFormTheorems.sym2A a = CyclicBaseChange.symmetricSquareSums a := add_comm _ _
theorem ad_of {a b : Multiset ℂ} (h : b + {1} = pairs (· / ·) a a) : CuspFormTheorems.ad a = b := by
  have : CuspFormTheorems.ad a = (pairs (· / ·) a a).erase 1 := rfl
  rw [this, ← h, add_comm, Multiset.singleton_add, Multiset.erase_cons_head]
theorem adjointSums_eq_of_add_zero {a b : Multiset ℂ} (h : b + {0} = pairs (· - ·) a a) : CuspFormTheorems.adA a = b := by
  have : CuspFormTheorems.adA a = (pairs (· - ·) a a).erase 0 := rfl
  rw [this, ← h, add_comm, Multiset.singleton_add, Multiset.erase_cons_head]
theorem rank_of {F : Type} [Field F] [NumberField F] {S : RealIsobaricSum F} {v : RamanujanSelberg.Pl F} {a : Multiset ℂ} (h : S.HasIsobaricSatakeParameters v a) :
    a.card = S.rank := by
  obtain ⟨b, hb, rfl⟩ := h
  rw [Multiset.card_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [Multiset.card_map]; exact (hb i).1
end CuspidalAdjointLift
end CyclicBaseChange
end
end
section
open NumberField IsDedekindDomain Filter Topology Complex Polynomial
open scoped Classical
noncomputable section
namespace CyclicBaseChange.A.DichotomyMeans
open RamanujanSelberg

lemma exteriorSquareProducts_cons (x : ℂ) (s : Multiset ℂ) : exteriorSquareProducts (x ::ₘ s) = exteriorSquareProducts s + s.map (x * ·) := by
  simp only [exteriorSquareProducts]
  rw [show (2 : ℕ) = 1 + 1 from rfl, Multiset.powersetCard_cons, Multiset.map_add, Multiset.powersetCard_one,
    Multiset.map_map, Multiset.map_map]
  congr 1
  refine Multiset.map_congr rfl fun z _ => ?_
  simp

lemma sum_sq (a : Multiset ℂ) : (a.map (· ^ 2)).sum + 2 * (exteriorSquareProducts a).sum = a.sum ^ 2 := by
  induction a using Multiset.induction_on with
  | empty =>
    have : exteriorSquareProducts 0 = 0 := by
      simp only [exteriorSquareProducts]; rw [show (2 : ℕ) = 1 + 1 from rfl, Multiset.powersetCard_zero_right]; rfl
    simp [this]
  | cons x s ih =>
    rw [exteriorSquareProducts_cons, Multiset.map_cons, Multiset.sum_cons, Multiset.sum_cons, Multiset.sum_add, Multiset.sum_map_mul_left,
      Multiset.map_id']
    linear_combination ih

lemma sym2_add (a : Multiset ℂ) : (sym2 a).sum + (exteriorSquareProducts a).sum = a.sum ^ 2 := by
  rw [sym2, Multiset.sum_add, ← sum_sq]; ring

lemma sym2_sub (a : Multiset ℂ) : (sym2 a).sum - (exteriorSquareProducts a).sum = (a.map (· ^ 2)).sum := by
  rw [sym2, Multiset.sum_add]; ring

lemma norm_prod {x : Multiset ℂ} (h : ∀ z ∈ x, ‖z‖ = 1) : ‖x.prod‖ = 1 := by
  induction x using Multiset.induction_on with
  | empty => simp
  | cons y s ih =>
    rw [Multiset.prod_cons, norm_mul, h y (Multiset.mem_cons_self y s),
      ih fun z hz => h z (Multiset.mem_cons_of_mem hz), one_mul]

lemma norm_eq_one_of_mem_exteriorSquareProducts {a : Multiset ℂ} (h : ∀ z ∈ a, ‖z‖ = 1) : ∀ y ∈ exteriorSquareProducts a, ‖y‖ = 1 := by
  intro y hy
  obtain ⟨x, hx, rfl⟩ := Multiset.mem_map.1 hy
  exact norm_prod fun z hz => h z (Multiset.mem_of_le (Multiset.mem_powersetCard.1 hx).1 hz)

lemma norm_sym2 {a : Multiset ℂ} (h : ∀ z ∈ a, ‖z‖ = 1) : ∀ y ∈ sym2 a, ‖y‖ = 1 := by
  intro y hy
  rcases Multiset.mem_add.1 hy with hy | hy
  · obtain ⟨x, hx, rfl⟩ := Multiset.mem_map.1 hy
    simp [h x hx]
  · exact norm_eq_one_of_mem_exteriorSquareProducts h y hy

lemma card_exteriorSquareProducts (a : Multiset ℂ) : (exteriorSquareProducts a).card = a.card.choose 2 := by
  simp [exteriorSquareProducts]

lemma card_sym2 (a : Multiset ℂ) : (sym2 a).card = a.card + a.card.choose 2 := by
  simp [sym2, exteriorSquareProducts]

lemma norm_sum_le {T : Multiset ℂ} (h : ∀ z ∈ T, ‖z‖ = 1) : ‖T.sum‖ ≤ T.card := by
  induction T using Multiset.induction_on with
  | empty => simp
  | cons y s ih =>
    rw [Multiset.sum_cons, Multiset.card_cons]
    have := ih fun z hz => h z (Multiset.mem_cons_of_mem hz)
    have h1 := h y (Multiset.mem_cons_self y s)
    push_cast
    linarith [norm_add_le y s.sum]

def ScaledEulerPolynomial (T : Multiset ℂ) (y : ℂ) : ℂ[X] := (T.map fun z => 1 - C (z * y) * X).prod

lemma Pp_coeff_natDegree_eval (T : Multiset ℂ) (y : ℂ) : (ScaledEulerPolynomial T y).coeff 0 = 1 ∧ (ScaledEulerPolynomial T y).coeff 1 = -(T.sum * y) ∧
    (ScaledEulerPolynomial T y).natDegree ≤ T.card ∧ ∀ x : ℂ, (ScaledEulerPolynomial T y).eval x = inverseEulerFactor T (y * x) := by
  induction T using Multiset.induction_on with
  | empty => simp [ScaledEulerPolynomial, inverseEulerFactor, Polynomial.coeff_one]
  | cons a s ih =>
    obtain ⟨i0, i1, i2, i3⟩ := ih
    have e : ScaledEulerPolynomial (a ::ₘ s) y = (1 - C (a * y) * X) * ScaledEulerPolynomial s y := by simp [ScaledEulerPolynomial]
    have d : (1 - C (a * y) * X : ℂ[X]).natDegree ≤ 1 := by compute_degree
    refine ⟨?_, ?_, ?_, fun x => ?_⟩
    · rw [e, Polynomial.mul_coeff_zero, i0]; simp
    · rw [e, Polynomial.mul_coeff_one, i0, i1]
      simp [Polynomial.coeff_one]
      ring
    · rw [e, Multiset.card_cons]
      refine Polynomial.natDegree_mul_le.trans ?_
      omega
    · rw [e, Polynomial.eval_mul, i3]
      simp only [inverseEulerFactor, Multiset.map_cons, Multiset.prod_cons]
      simp
      left
      ring

variable {F : Type} [Field F] [NumberField F]

lemma hb {N : ℕ} {A : ArtinSatoTate.Pl F → Multiset ℂ} (hA : ∀ v, (A v).card ≤ N ∧ ∀ a ∈ A v, ‖a‖ ≤ 1) {c : ℝ} (hc : 1 < c)
    {s : ℂ} (hs : c ≤ s.re) (v : ArtinSatoTate.Pl F) :
    ‖ArtinSatoTate.EulerProductHolomorphy.H A v s - 1‖ ≤ 3 ^ N * (Ideal.absNorm v.asIdeal : ℝ) ^ (-c) := by
  have h := ArtinSatoTate.EulerProductHolomorphy.bound (A v) (ArtinSatoTate.EulerProductHolomorphy.norm_x_le v hs) (ArtinSatoTate.EulerProductHolomorphy.norm_rpow_le v hc) (hA v).2
  refine h.trans ?_
  have : (3 : ℝ) ^ (A v).card ≤ 3 ^ N := pow_le_pow_right₀ (by norm_num) (hA v).1
  have h0 : (0 : ℝ) ≤ (Ideal.absNorm v.asIdeal : ℝ) ^ (-c) := by positivity
  gcongr
  linarith

lemma eul {N : ℕ} {A : ArtinSatoTate.Pl F → Multiset ℂ} (hA : ∀ v, (A v).card ≤ N ∧ ∀ a ∈ A v, ‖a‖ ≤ 1) :
    DifferentiableOn ℂ (fun s => ∏' v, ArtinSatoTate.EulerProductHolomorphy.H A v s) {s : ℂ | 1 < s.re} ∧
    ∀ s : ℂ, 1 < s.re → HasProd (fun v => ArtinSatoTate.EulerProductHolomorphy.H A v s) (∏' v, ArtinSatoTate.EulerProductHolomorphy.H A v s) ∧ ∏' v, ArtinSatoTate.EulerProductHolomorphy.H A v s ≠ 0 := by
  refine ⟨fun s hs => ?_, fun s hs => ?_⟩
  · obtain ⟨c, hc, hcs⟩ := exists_between (show 1 < s.re from hs)
    have hLU := ArtinSatoTate.EulerProductHolomorphy.hasProdLocallyUniformlyOn_euler N A hA hc
    have hU : IsOpen {s : ℂ | c < s.re} := isOpen_lt continuous_const Complex.continuous_re
    have hP : DifferentiableOn ℂ (fun s => ∏' v, ArtinSatoTate.EulerProductHolomorphy.H A v s) {s : ℂ | c < s.re} := by
      refine TendstoLocallyUniformlyOn.differentiableOn
        (hasProdLocallyUniformlyOn_iff_tendstoLocallyUniformlyOn.1 hLU)
        (Eventually.of_forall fun T => ?_) hU
      exact DifferentiableOn.fun_finsetProd fun v _ =>
        ArtinSatoTate.EulerProductHolomorphy.differentiableOn_H A (fun v => (hA v).2) v hc
    exact ((hP s hcs).differentiableAt (hU.mem_nhds hcs)).differentiableWithinAt
  · have hs' : 1 < s.re := hs
    have hu : Summable fun v => ‖ArtinSatoTate.EulerProductHolomorphy.H A v s - 1‖ :=
      Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (hb hA hs' le_rfl) (ArtinSatoTate.EulerProductHolomorphy.summable_u hs' _)
    have hm := multipliable_one_add_of_summable hu
    simp only [add_sub_cancel] at hm
    refine ⟨hm.hasProd, ?_⟩
    have := tprod_one_add_ne_zero_of_summable (f := fun v => ArtinSatoTate.EulerProductHolomorphy.H A v s - 1) (fun v => ?_) hu
    · simpa only [add_sub_cancel] using this
    · rw [add_sub_cancel]
      refine inv_ne_zero (ArtinSatoTate.EulerProductHolomorphy.prod_ne_zero _ ?_ (hA v).2)
      exact (ArtinSatoTate.EulerProductHolomorphy.norm_x_le v (le_refl s.re)).trans_lt (lt_of_le_of_lt (ArtinSatoTate.EulerProductHolomorphy.norm_rpow_le v hs') (by norm_num : (1 / 2 : ℝ) < 1))

lemma fix {L E : ℂ → ℂ} {x : ℝ} (hm : MeromorphicOn L Set.univ) (hE : DifferentiableOn ℂ E {s : ℂ | 1 < s.re})
    (hn : ∀ s : ℂ, 1 < s.re → E s ≠ 0) (he : ∀ s : ℂ, x < s.re → 1 < s.re → L s = E s) :
    ∃ L₁ : ℂ → ℂ, (∀ s : ℂ, 1 < s.re → L₁ s = E s) ∧ MeromorphicOn L₁ Set.univ ∧
      (∀ s : ℂ, 1 < s.re → meromorphicOrderAt L₁ s = 0) ∧ ∀ p, meromorphicOrderAt L₁ p ≠ ⊤ := by
  have hUo : IsOpen {s : ℂ | 1 < s.re} := isOpen_lt continuous_const Complex.continuous_re
  have hEa : AnalyticOnNhd ℂ E {s : ℂ | 1 < s.re} := hE.analyticOnNhd hUo
  have hh : MeromorphicOn (fun s => L s - E s) {s : ℂ | 1 < s.re} := fun s hs =>
    (hm s trivial).fun_sub (hEa s hs).meromorphicAt
  have htop : ∀ s : ℂ, 1 < s.re → meromorphicOrderAt (fun s => L s - E s) s = ⊤ := by
    intro s hs
    by_contra hne
    let s₁ : ℂ := ((max x 1 + 1 : ℝ) : ℂ)
    have r1 : x < s₁.re := by simp only [s₁, Complex.ofReal_re]; linarith [le_max_left x 1]
    have r2 : 1 < s₁.re := by simp only [s₁, Complex.ofReal_re]; linarith [le_max_right x 1]
    refine hh.meromorphicOrderAt_ne_top_of_isPreconnected (convex_halfSpace_re_gt 1).isPreconnected hs r2 hne ?_
    rw [meromorphicOrderAt_eq_top_iff]
    have o1 : IsOpen {s : ℂ | x < s.re} := isOpen_lt continuous_const Complex.continuous_re
    filter_upwards [nhdsWithin_le_nhds (o1.mem_nhds r1), nhdsWithin_le_nhds (hUo.mem_nhds r2)] with z a b
    rw [he z a b, sub_self]
  have hval : ∀ s : ℂ, 1 < s.re → AnalyticAt ℂ L s → L s = E s := by
    intro s hs ha
    have ev := meromorphicOrderAt_eq_top_iff.1 (htop s hs)
    have c : Tendsto (fun s => L s - E s) (𝓝[≠] s) (𝓝 (L s - E s)) :=
      (ha.continuousAt.sub (hEa s hs).continuousAt).tendsto.mono_left nhdsWithin_le_nhds
    have c0 : Tendsto (fun s => L s - E s) (𝓝[≠] s) (𝓝 0) := tendsto_const_nhds.congr' (ev.mono fun _ h => h.symm)
    exact sub_eq_zero.1 (tendsto_nhds_unique c c0)
  let L₁ : ℂ → ℂ := fun s => if 1 < s.re then E s else L s
  have hc : ∀ p, L₁ =ᶠ[𝓝[≠] p] L := fun p => (hm p trivial).eventually_analyticAt.mono fun s hs => by
    by_cases h : 1 < s.re
    · simp only [L₁, if_pos h]; exact (hval s h hs).symm
    · simp only [L₁, if_neg h]
  have hm₁ : MeromorphicOn L₁ Set.univ := fun p _ => (hm p trivial).congr (hc p).symm
  have ho : ∀ s : ℂ, 1 < s.re → meromorphicOrderAt L₁ s = 0 := by
    intro s hs
    refine (tendsto_ne_zero_iff_meromorphicOrderAt_eq_zero (hm₁ s trivial)).1 ⟨E s, hn s hs, ?_⟩
    refine (((hEa s hs).continuousAt.tendsto).mono_left nhdsWithin_le_nhds).congr' ?_
    filter_upwards [nhdsWithin_le_nhds (hUo.mem_nhds hs)] with z hz
    simp only [L₁, if_pos (show 1 < z.re from hz)]
  refine ⟨L₁, fun s hs => if_pos hs, hm₁, ho, fun p => ?_⟩
  have r2 : (1 : ℝ) < ((2 : ℂ)).re := by norm_num
  exact hm₁.meromorphicOrderAt_ne_top_of_isPreconnected isPreconnected_univ (x := (2 : ℂ)) trivial trivial
    (by rw [ho 2 r2]; exact WithTop.zero_ne_top) 

lemma lim {f : ℂ → ℂ} {t : ℝ} (hm : MeromorphicAt f (1 + t * I)) (ht : meromorphicOrderAt f (1 + t * I) ≠ ⊤) :
    ∃ (e : ℤ) (c : ℂ), c ≠ 0 ∧ meromorphicOrderAt f (1 + t * I) = ((-e : ℤ) : WithTop ℤ) ∧
      Tendsto (fun r : ℝ => ((r : ℂ) - 1) ^ e * f (r + t * I)) (𝓝[>] 1) (𝓝 c) := by
  obtain ⟨n, hn⟩ := WithTop.ne_top_iff_exists.1 ht
  obtain ⟨g, ga, g0, hg⟩ := (meromorphicOrderAt_eq_int_iff hm).1 hn.symm
  refine ⟨-n, g (1 + t * I), g0, by rw [neg_neg]; exact hn.symm, ?_⟩
  have hφ : Tendsto (fun r : ℝ => (r : ℂ) + t * I) (𝓝[>] 1) (𝓝[≠] (1 + t * I)) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have : Continuous fun r : ℝ => (r : ℂ) + t * I := by fun_prop
      have h := (this.tendsto 1).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 1))
      simpa using h
    · filter_upwards [self_mem_nhdsWithin] with r hr h
      have := congrArg Complex.re h
      simp at this
      exact (ne_of_gt hr) this
  have hgt : Tendsto (fun r : ℝ => g ((r : ℂ) + t * I)) (𝓝[>] 1) (𝓝 (g (1 + t * I))) :=
    (ga.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).comp hφ
  refine hgt.congr' ?_
  filter_upwards [hφ.eventually hg, self_mem_nhdsWithin] with r h hr
  rw [h]
  have e1 : (r : ℂ) + t * I - (1 + t * I) = r - 1 := by ring
  have e2 : ((r : ℂ) - 1) ≠ 0 := by
    intro h0
    have : (r : ℂ) = 1 := sub_eq_zero.1 h0
    have : r = 1 := by exact_mod_cast this
    exact (ne_of_gt hr) this
  rw [e1, smul_eq_mul, ← mul_assoc, ← zpow_add₀ e2]
  simp

end CyclicBaseChange.A.DichotomyMeans
end
end
section
open NumberField IsDedekindDomain Filter Topology Complex Polynomial
open scoped Classical
noncomputable section
namespace CyclicBaseChange.A.DichotomyMeans
open RamanujanSelberg
variable {F : Type} [Field F] [NumberField F]

lemma isSummableNormSystem_places : IsSummableNormSystem (q : Pl F → ℝ) := by
  refine ⟨fun v => ?_, fun s hs => ?_⟩
  · have := DirichletSeriesPositivity.two_le_norm F v
    simp only [q]
    exact_mod_cast this
  · simpa [q] using ArtinSatoTate.EulerProductHolomorphy.summable_u (F := F) hs 1

lemma q_ne (v : Pl F) : (q v : ℂ) ≠ 0 := by
  have := (isSummableNormSystem_places (F := F)).1 v
  have h : q v ≠ 0 := by linarith
  exact_mod_cast h

theorem one (hL : LogEulerProductOrderEqMean) {T : Pl F → Multiset ℂ} {c : Pl F → ℂ} {S : Finset (Pl F)} {M : ℕ}
    (hT : ∀ v ∉ S, (T v).card ≤ M ∧ (∀ z ∈ T v, ‖z‖ = 1) ∧ ‖c v‖ = 1) {L : ℂ → ℂ} {x : ℝ}
    (hm : MeromorphicOn L Set.univ) (he : Euler (fun v X => inverseEulerFactor (T v) (c v * X)) S x L) :
    ∃ L₁ : ℂ → ℂ, Euler (fun v X => inverseEulerFactor (T v) (c v * X)) S 1 L₁ ∧ MeromorphicOn L₁ Set.univ ∧
      (∀ s : ℂ, 1 < s.re → meromorphicOrderAt L₁ s = 0) ∧ ∀ t : ℝ, ∃ e : ℤ,
        meromorphicOrderAt L₁ (1 + t * I) = ((-e : ℤ) : WithTop ℤ) ∧
        Mean (q : Pl F → ℝ) (fun v => (T v).sum * (c v * (q v : ℂ) ^ (-(t * I)))) e := by
  let A : ArtinSatoTate.Pl F → Multiset ℂ := fun v => if v ∈ S then 0 else (T v).map (c v * ·)
  have hA : ∀ v, (A v).card ≤ M ∧ ∀ a ∈ A v, ‖a‖ ≤ 1 := by
    intro v
    by_cases h : v ∈ S
    · simp [A, h]
    · obtain ⟨h1, h2, h3⟩ := hT v h
      simp only [A, if_neg h, Multiset.card_map]
      refine ⟨h1, fun a ha => ?_⟩
      obtain ⟨z, hz, rfl⟩ := Multiset.mem_map.1 ha
      rw [norm_mul, h3, h2 z hz, one_mul]
  obtain ⟨hd, hp⟩ := eul hA
  have hH : ∀ (v : Pl F), v ∉ S → ∀ s : ℂ, ArtinSatoTate.EulerProductHolomorphy.H A v s = (inverseEulerFactor (T v) (c v * (q v : ℂ) ^ (-s)))⁻¹ := by
    intro v h s
    simp only [ArtinSatoTate.EulerProductHolomorphy.H, A, if_neg h, inverseEulerFactor, Multiset.map_map, Function.comp_def]
    congr 2
    refine Multiset.map_congr rfl fun z _ => ?_
    simp only [q]
    push_cast
    ring
  have hEu : ∀ s : ℂ, 1 < s.re → HasProd (fun v : {v // v ∉ S} => (inverseEulerFactor (T v.1) (c v.1 * (q v.1 : ℂ) ^ (-s)))⁻¹)
      (∏' v, ArtinSatoTate.EulerProductHolomorphy.H A v s) := by
    intro s hs
    have h1 : HasProd (fun v : {v // v ∉ S} => ArtinSatoTate.EulerProductHolomorphy.H A v.1 s) (∏' v, ArtinSatoTate.EulerProductHolomorphy.H A v s) :=
      (Function.Injective.hasProd_iff (g := fun v : {v // v ∉ S} => v.1) Subtype.val_injective
        (f := fun v => ArtinSatoTate.EulerProductHolomorphy.H A v s) (fun v hv => ?_)).2 (hp s hs).1
    · have e : (fun v : {v // v ∉ S} => ArtinSatoTate.EulerProductHolomorphy.H A v.1 s) =
          fun v : {v // v ∉ S} => (inverseEulerFactor (T v.1) (c v.1 * (q v.1 : ℂ) ^ (-s)))⁻¹ := funext fun v => hH v.1 v.2 s
      rw [← e]
      exact h1
    · have h : v ∈ S := by
        by_contra h
        exact hv ⟨⟨v, h⟩, rfl⟩
      simp [ArtinSatoTate.EulerProductHolomorphy.H, A, h]
  obtain ⟨L₁, h1, h2, h3, h4⟩ := fix (x := x) hm hd (fun s hs => (hp s hs).2)
    (fun s hx hs => HasProd.unique (he s hx) (hEu s hs))
  refine ⟨L₁, fun s hs => ?_, h2, h3, fun t => ?_⟩
  · rw [h1 s hs]
    exact hEu s hs
  obtain ⟨e, c₀, c0, ho, hl⟩ := lim (h2 _ trivial) (h4 _)
  refine ⟨e, ho, ?_⟩
  let P : Pl F → ℂ[X] := fun v => ScaledEulerPolynomial (T v) (c v * (q v : ℂ) ^ (-(t * I)))
  have hu : ∀ v : Pl F, ‖(q v : ℂ) ^ (-(t * I))‖ = 1 := by
    intro v
    have : 0 < q v := by linarith [(isSummableNormSystem_places (F := F)).1 v]
    rw [Complex.norm_cpow_eq_rpow_re_of_pos this]
    simp
  have hpoly : ∀ v ∉ S, (P v).coeff 0 = 1 ∧ (P v).natDegree ≤ M ∧ ∀ z : ℂ, ‖z‖ < 1 → (P v).eval z ≠ 0 := by
    intro v hv
    obtain ⟨a0, a1, a2, a3⟩ := Pp_coeff_natDegree_eval (T v) (c v * (q v : ℂ) ^ (-(t * I)))
    obtain ⟨b1, b2, b3⟩ := hT v hv
    refine ⟨a0, a2.trans b1, fun z hz => ?_⟩
    simp only [P]
    rw [a3]
    refine ArtinSatoTate.EulerProductHolomorphy.prod_ne_zero _ ?_ fun a ha => (b2 a ha).le
    rw [norm_mul, norm_mul, b3, hu, one_mul, one_mul]
    exact hz
  have hdiff : DifferentiableOn ℂ (fun s => L₁ (s + t * I)) {s : ℂ | 1 < s.re} := by
    have hc : DifferentiableOn ℂ (fun s => ∏' v, ArtinSatoTate.EulerProductHolomorphy.H A v (s + t * I)) {s : ℂ | 1 < s.re} :=
      DifferentiableOn.comp (g := fun s => ∏' v, ArtinSatoTate.EulerProductHolomorphy.H A v s) (f := fun s : ℂ => s + t * I) hd (by fun_prop)
        fun s hs => by simpa using hs
    exact hc.congr fun s hs => h1 _ (by simpa using hs)
  have hprod : ∀ s : ℂ, 1 < s.re → HasProd (fun v : {v // v ∉ S} => ((P v.1).eval ((q v.1 : ℂ) ^ (-s)))⁻¹)
      (L₁ (s + t * I)) := by
    intro s hs
    have hs' : 1 < (s + t * I).re := by simpa using hs
    rw [h1 _ hs']
    have e : (fun v : {v // v ∉ S} => ((P v.1).eval ((q v.1 : ℂ) ^ (-s)))⁻¹) =
        fun v : {v // v ∉ S} => (inverseEulerFactor (T v.1) (c v.1 * (q v.1 : ℂ) ^ (-(s + t * I))))⁻¹ := funext fun v => by
      simp only [P]
      rw [(Pp_coeff_natDegree_eval _ _).2.2.2, neg_add, Complex.cpow_add _ _ (q_ne v.1)]
      congr 2
      ring
    rw [e]
    exact hEu _ hs'
  have key := (hL (Pl F) q P S M (fun s => L₁ (s + t * I)) c₀ e 1 isSummableNormSystem_places hpoly hdiff c0 hl hprod).1
  have e1 : (fun v => -(P v).coeff 1) = fun v => (T v).sum * (c v * (q v : ℂ) ^ (-(t * I))) :=
    funext fun v => by simp only [P]; rw [(Pp_coeff_natDegree_eval _ _).2.1, neg_neg]
  rwa [e1] at key

end CyclicBaseChange.A.DichotomyMeans
end
end
section
open NumberField IsDedekindDomain Filter Topology Complex
open scoped Classical
noncomputable section
namespace CyclicBaseChange.RankOneHeckeEigenvalue
open RamanujanSelberg A DichotomyMeans
variable {F : Type} [Field F] [NumberField F]

lemma bdd_of {T : Pl F → Multiset ℂ} {c : Pl F → ℂ} {S : Finset (Pl F)} {M : ℕ}
    (hT : ∀ v ∉ S, (T v).card ≤ M ∧ (∀ z ∈ T v, ‖z‖ = 1) ∧ ‖c v‖ = 1) (t : ℝ) :
    Bdd fun v => (T v).sum * (c v * (q v : ℂ) ^ (-(t * I))) := by
  refine ⟨M, ?_⟩
  have : ∀ᶠ v in cofinite, v ∉ S := S.finite_toSet.eventually_cofinite_notMem
  filter_upwards [this] with v hv
  obtain ⟨b1, b2, b3⟩ := hT v hv
  have h0 : 0 < q v := by linarith [(isSummableNormSystem_places (F := F)).1 v]
  rw [norm_mul, norm_mul, b3, Complex.norm_cpow_eq_rpow_re_of_pos h0]
  simp only [neg_re, mul_re, ofReal_re, I_re, mul_zero, ofReal_im, I_im, mul_one, sub_self, neg_zero, Real.rpow_zero,
    mul_one]
  exact (norm_sum_le b2).trans (by exact_mod_cast b1)

omit [NumberField F] in
lemma bdd_neg {g : Pl F → ℂ} (h : Bdd g) : Bdd fun v => -1 * g v := by
  obtain ⟨C, hC⟩ := h
  exact ⟨C, hC.mono fun v hv => by simpa using hv⟩

lemma ord_one {L : ℂ → ℂ} {k : ℤ} (n : NoZero L) (w : meromorphicOrderAt L 1 = ((-k : ℤ) : WithTop ℤ)) :
    k = 0 ∨ k = 1 := by
  rcases n.2 1 (by simp) with h | ⟨-, h⟩ <;> rw [w] at h
  · left
    have : -k = 0 := by exact_mod_cast h
    omega
  · right
    have : -k = -1 := by exact_mod_cast h
    omega

end CyclicBaseChange.RankOneHeckeEigenvalue
namespace CyclicBaseChange
open RamanujanSelberg A DichotomyMeans RankOneHeckeEigenvalue

theorem signPole (h : OrthogonalSymplecticDichotomy) (h' : FrobSchur) (e : ExtSqSharp) : SignPole := by
  intro F _ _ hF f χ a c hχ hh
  obtain ⟨ε, hε, -⟩ := h' F hF f χ a c hχ hh
  have hs := h F hF f χ a c hχ hh
  have he := e F f χ a c hχ (hh.mono fun v x => ⟨x.1, x.2.1⟩)
  have hbad : ∀ᶠ v in cofinite, ((a v).card = f.n ∧ ‖c v‖ = 1) ∧ ∀ z ∈ a v, ‖z‖ = 1 :=
    hh.mono fun v x => ⟨⟨x.1.1, norm_c χ hχ x.2.1⟩, x.2.2⟩
  have hfin := Filter.eventually_cofinite.1 hbad
  have key : ∀ᶠ S : Finset (Pl F) in atTop, (Odd f.n → ε ≠ -1) ∧ ∃ L L' : ℂ → ℂ, MeromorphicOn L Set.univ ∧
      MeromorphicOn L' Set.univ ∧ Euler (fun v X => inverseEulerFactor (exteriorSquareProducts (a v)) (c v * X)) S 1 L ∧
      Euler (fun v X => inverseEulerFactor (sym2 (a v)) (c v * X)) S 1 L' ∧
      meromorphicOrderAt L 1 = (if ε = -1 then -1 else 0 : ℤ) ∧
      meromorphicOrderAt L' 1 = (if ε = 1 then -1 else 0 : ℤ) := by
    filter_upwards [hs, he, eventually_ge_atTop hfin.toFinset] with S s1 s2 hS
    obtain ⟨L, L', e1, e2, n1, n2, sh⟩ := s1
    have hv : ∀ v ∉ S, ((a v).card = f.n ∧ ‖c v‖ = 1) ∧ ∀ z ∈ a v, ‖z‖ = 1 := by
      intro v hv
      by_contra hc
      exact hv (hS (hfin.mem_toFinset.2 hc))
    have hT1 : ∀ v ∉ S, (exteriorSquareProducts (a v)).card ≤ f.n.choose 2 ∧ (∀ z ∈ exteriorSquareProducts (a v), ‖z‖ = 1) ∧ ‖c v‖ = 1 := fun v h' => by
      obtain ⟨⟨b1, b2⟩, b3⟩ := hv v h'
      exact ⟨by rw [card_exteriorSquareProducts, b1], norm_eq_one_of_mem_exteriorSquareProducts b3, b2⟩
    have hT2 : ∀ v ∉ S, (sym2 (a v)).card ≤ f.n + f.n.choose 2 ∧ (∀ z ∈ sym2 (a v), ‖z‖ = 1) ∧ ‖c v‖ = 1 := fun v h' => by
      obtain ⟨⟨b1, b2⟩, b3⟩ := hv v h'
      exact ⟨by rw [card_sym2, b1], norm_sym2 b3, b2⟩
    obtain ⟨L₁, E1, M1, -, R1⟩ := one logEulerProductOrderEqMean_holds hT1 n1.1 e1
    obtain ⟨L₂, E2, M2, -, R2⟩ := one logEulerProductOrderEqMean_holds hT2 n2.1 e2
    obtain ⟨k, o1, u1⟩ := R1 0
    obtain ⟨k', o2, u2⟩ := R2 0
    have z : (1 : ℂ) + ((0 : ℝ) : ℂ) * I = 1 := by simp
    rw [z] at o1 o2
    have w1 : meromorphicOrderAt L 1 = ((-k : ℤ) : WithTop ℤ) := by
      rw [ord_eq (y := 1) n1.1 M1 (fun s hs => (e1 s hs).unique (E1 s hs)) 1, o1]
    have w2 : meromorphicOrderAt L' 1 = ((-k' : ℤ) : WithTop ℤ) := by
      rw [ord_eq (y := 1) n2.1 M2 (fun s hs => (e2 s hs).unique (E2 s hs)) 1, o2]
    have c1 := ord_one n1 w1
    have c2 := ord_one n2 w2
    have sm := sh 0
    rw [z, w1, w2] at sm
    have c3 : k + k' = 0 ∨ k + k' = 1 := by
      split_ifs at sm
      · right
        have : -k + -k' = -1 := by exact_mod_cast sm
        omega
      · left
        have : -k + -k' = 0 := by exact_mod_cast sm
        omega
    obtain ⟨b1, b2, b3, -, b5, -⟩ := meanB (Pl F) q isSummableNormSystem_places
    have B1 := bdd_of hT1 0
    have B2 := bdd_of hT2 0
    have s3 := b1 _ (fun v => c v * ((a v).map (· ^ 2)).sum) _
      (Eventually.of_forall fun v => by
        have z2 : (q v : ℂ) ^ (-(((0 : ℝ) : ℂ) * I)) = 1 := by simp
        simp only [z2]
        rw [← sym2_sub]
        ring)
      (b2 _ _ _ _ B2 (bdd_neg B1) u2 (b3 _ _ (-1) u1))
    have u : (k' : ℂ) + -1 * k = ε := b5 _ _ _ s3 hε
    have w : k' - k = ε := by
      have : ((k' - k : ℤ) : ℂ) = ε := by
        push_cast
        linear_combination u
      exact_mod_cast this
    refine ⟨fun ho hne => ?_, L₁, L₂, M1, M2, E1, E2, ?_, ?_⟩
    · obtain ⟨g, x, t, gd, ge⟩ := s2
      have E : Euler (fun v X => inverseEulerFactor (exteriorSquareProducts (a v)) (c v * X)) S x g := fun s hs => by
        have := ge s hs
        simpa [Nat.not_even_iff_odd.2 ho] using this
      have gm : MeromorphicOn g Set.univ := fun p _ => (gd.analyticAt p).meromorphicAt
      have eo := ord_eq (y := max 1 x) M1 gm (fun s hs =>
        (E1 s (lt_of_le_of_lt (le_max_left _ _) hs)).unique (E s (lt_of_le_of_lt (le_max_right _ _) hs))) 1
      have nn : (0 : WithTop ℤ) ≤ meromorphicOrderAt g 1 := (gd.analyticAt 1).meromorphicOrderAt_nonneg
      rw [← eo, o1] at nn
      have : (0 : ℤ) ≤ -k := by exact_mod_cast nn
      omega
    · have : -k = if ε = -1 then -1 else 0 := by split_ifs <;> omega
      rw [o1, this]
    · have : -k' = if ε = 1 then -1 else 0 := by split_ifs <;> omega
      rw [o2, this]
  obtain ⟨S, hS⟩ := key.exists
  exact ⟨ε, hε, hS.1, key.mono fun _ x => x.2⟩

end CyclicBaseChange
end
end
