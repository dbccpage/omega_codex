import Gln.AutomorphicForms.GeneralLinear.NumberFields.PadicGroups.ParabolicInduction.UnramifiedVectors
import Gln.AutomorphicForms.GeneralLinear.NumberFields.Parts.Footing

open NumberField Filter Complex RamanujanSelberg Matrix MeasureTheory
open QuaternionForms (WeilGroup)
open scoped Classical TensorProduct

noncomputable section
namespace GeneralLinearForms.LocalBijection.SatakeLc
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.LanglandsGroupStatements GeneralLinearForms.Local GeneralLinearForms.SymmetricFunctions GeneralLinearForms.GodementJacquetLocalFactors
open GeneralLinearForms.RankinSelbergDefinitions (AdeleTopologyProperties)
open GeneralLinearForms.SpinorDefinitions (kv)
open GeneralLinearForms.Cuspidal (Eff Irred)
open GeneralLinearForms.Deligne (Weil Constants)
open BoundedParameterInverseRoots

variable {K : Type} [Field K] [NumberField K] [AdeleTopologyProperties K] {v : Pl K} {p : Nat.Primes} {t : K →+* PadicAlgCl p} {L : Pairs.Place v} {R : Family} {a : Weil t →ₜ* (kv v)ˣ} {ε : Constants} {par : Map v t}
  {n m m' : ℕ} {φ φ' : CompletionLanglandsSubgroup t → ℂ}

theorem irred_unramified (hp : PlaceOf t v) (i : Irred φ) (hn : 0 < n) (e : ∀ g ∈ degreeZero t, φ g = n) : n = 1 ∧ ∃ y : ℝ, φ = nu (y * I) := by
  obtain ⟨μ, _⟩ := LocalBijectionSurjective.exists_haar (t := t)
  obtain ⟨y, d, u⟩ := (s_roots hp).clifford 1 φ μ Cuspidal.eff_one i (by
    rw [setIntegral_congr_fun isOpen_degreeZero.measurableSet (g := fun _ => (n : ℂ)) fun g m => by simp [e g m], setIntegral_const]
    exact smul_ne_zero (ENNReal.toReal_pos (isOpen_degreeZero.measure_pos μ ⟨1, deg_one⟩).ne' isCompact_degreeZero.measure_lt_top.ne).ne' (Nat.cast_ne_zero.2 hn.ne'))
  have c := u.map_one
  rw [mul_one, Pi.sub_apply, nu_one, e 1 deg_one, sub_eq_iff_eq_add] at c
  have c : 1 = d + n := by exact_mod_cast c
  obtain rfl : d = 0 := by omega
  exact ⟨by omega, y, funext fun g => (sub_eq_zero.1 (by simpa using u.norm_le g)).symm⟩
theorem norm_le (hp : PlaceOf t v) (h : IsParameter n φ) {g} (hg : g ∈ degreeZero t) : ‖φ g‖ ≤ n := by
  obtain ⟨o, θ, -, e, rfl⟩ := ((s_slopes hp).1 n φ).1 h
  choose d e using e
  simp only [Finsupp.sum, Finset.sum_apply, Pi.mul_apply, nu_one, nu_of_deg _ hg, one_mul, fun x => (e x).map_one] at o ⊢
  refine (norm_sum_le_of_le _ fun x _ => (e x).norm_le g).trans_eq ?_
  exact_mod_cast o
theorem eq_of_add {z z' : ℂ} (b : ‖z‖ ≤ m) (b' : ‖z'‖ ≤ m') (e : z + z' = (m + m' : ℕ)) : z = m := by
  have c := congrArg re e
  simp only [add_re, natCast_re, Nat.cast_add] at c
  have d : z.re = m := by linarith [re_le_norm z, re_le_norm z']
  refine Complex.ext (by simpa using d) ?_
  have := Complex.sq_norm_sub_sq_re z
  have : z.im ^ 2 ≤ 0 := by nlinarith [norm_nonneg z]
  simpa using this
theorem nu_eq (hp : PlaceOf t v) (s : ℂ) {g : CompletionLanglandsSubgroup t} {k : ℤ} (h : WeilGroup.deg g.1.1 = primeDegreeK v * k) : nu s g = qs v s ^ k := by
  obtain ⟨F, -, b, -⟩ := exists_frobenius hp
  rw [← nu_of_deg_eq hp s b, ← nu_zpow, nu, nu, deg_zpow, h, b, mul_comm k]
theorem sum_nu (hp : PlaceOf t v) (s : Fin n → ℂ) {g : CompletionLanglandsSubgroup t} {k : ℤ} (h : WeilGroup.deg g.1.1 = primeDegreeK v * k) : (∑ j, nu (s j) : CompletionLanglandsSubgroup t → ℂ) g = ((roots v s).map (· ^ k)).sum := by
  simp only [Finset.sum_apply, nu_eq hp _ h, roots, Multiset.map_map]; rfl
theorem sum_nu_congr (hp : PlaceOf t v) {s s' : Fin n → ℂ} (e : roots v s = roots v s') : (∑ j, nu (s j) : CompletionLanglandsSubgroup t → ℂ) = ∑ j, nu (s' j) := funext fun g => by
  obtain ⟨F, -, b, c⟩ := exists_frobenius hp
  obtain ⟨k, o, d, rfl⟩ := c g
  have : WeilGroup.deg (o * F ^ k).1.1 = primeDegreeK v * k := by rw [deg_mul, d, deg_zpow, b, zero_add, mul_comm]
  rw [sum_nu hp s this, sum_nu hp s' this, e]

theorem global (H : Ctx L R a ε par) {π : Irr v n} {γ} (G : π.Global γ) {x} (hx : x ≠ 0) (f : Fixed π.ρ (KO v n) x) : ∀ g ∈ degreeZero t, par π g = n := fun g hg => by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero π.pos.ne'
  rw [H.built.global.compatible π γ G]
  obtain ⟨ψ, hψ, i, c, rfl⟩ := G
  obtain ⟨𝔠, β, w, N⟩ := Newforms.noPremise K m ⟨ψ, hψ, CuspWhittakerModels.eigen c⟩
  obtain ⟨U, u, st, mem⟩ := N.space
  have cl := c.cl x hx
  have fx (l) : Newforms.Fix v l (i x) := fun ϖ _ κ b _ g => by rw [← c.comm, f κ b]
  have z := ((N.place v).least U (st v) u 0).1 ⟨_, (mem _).2 (.inr cl), cl.1.ne, fx 0⟩
  have s := ((N.place v).hecke _ cl (fx _)).1 (Nat.le_zero.1 z)
  obtain ⟨A, hA⟩ := H.laws.2
  have := ((hA K).2.2 p t).good ⟨1, fun _ => ⟨_, π.pos, i x, cl.1⟩, 0⟩ (FunctorialLifts₂.sat ⟨_, π.pos, ψ, hψ⟩) v (β v)
    (EpsilonFactors₂.ind.has_one (cl.2.1.mono fun u ⟨b, d, e⟩ => Main.Top.satake_uniqueness K _ u _ _ d (FunctorialLifts₂.HasSatakeParameterAt.sat ⟨_, d⟩) ▸ e)) (.inl H.set.good) H.set.place
    ⟨fun _ => β v, fun _ => s, by simp⟩ g g.2 0 (hg.trans (by simp))
  exact this.trans (by simp [FunctorialLifts₂.ps, s.1, add_comm])

variable (par) in
def Principal (π : Irr v n) : Prop := ∃ s l, Borel π.ρ s l ∧ par π = ∑ j, nu (s j)
theorem base [Footing] (H : Ctx L R a ε par) {π₀ π : Irr v n} {x : ℝ} (d : π₀.Discrete) (T : π₀.Twist π (absPow x)) (e : ∀ g ∈ degreeZero t, par π₀ g = n) :
    Principal par π ∧ ∃ y ≠ 0, Fixed π.ρ (KO v n) y := by
  obtain ⟨rfl, y, b⟩ := irred_unramified H.set.place ((H.built.bijection.discrete _).1 d) π.pos e
  have c := H.built.bijection.twist _ _ _ T
  rw [b, ← nu_add] at c
  obtain ⟨on, nrm, -⟩ := ((Deligne.endClassOf.2 K).1 p t v H.set.place).2 a H.loc.artin
  obtain ⟨⟨l, B⟩, f⟩ := borel_one (σ := π) (z := x + y * I) fun u w => by
    obtain ⟨g, rfl⟩ := on u
    have := CorrespondenceTransport.rank_one H.loc.correspondence π ⟨(g.1, 1), g.2⟩
    rw [show π.ρ (blockScalarDiagonal 1 (a g)) = _ from this, c, absPow, nrm, Real.log_zpow, nu]
    simp [mul_assoc, -neg_add_rev]
  exact ⟨⟨_, l, B, by simpa using c⟩, f⟩

end GeneralLinearForms.LocalBijection.SatakeLc
