import Gln.ArtinConjecture.SolubleLayers.LinearMethod.ZetaOperator.EllipticFunctions.SeriesRepresentation
import Gln.ForMathlib.Compatibility.MemLp
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.ZetaOperator.EllipticFunctions.SigmaFunction
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.ZetaOperator.EllipticFunctions.LazardQuasiLogarithms
noncomputable section
open Filter Topology PowerSeries NumberField
open scoped Real ComplexConjugate
open Complex (I)
namespace ArtinSoluble.L.Op.EllipticFunctions.Leg
open C.Rec Loc LazardHondaQuasiLogarithm
variable {p : ℕ} [Fact p.Prime] {𝔈 : Curve p} {k : Type} [Field k] [NumberField k] {Q : Quad p k 𝔈} {s : Bool} {Ω : ℂ_[p]}
  {f Θ : ℂ → ℂ} {g : ℂ_[p]⟦X⟧} {a c δ : k} {z γ : ℂ}

variable (Q s) in
def Reg (z : ℂ) : Prop := ∀ x, z = Q.emb s x → x ∈ pInt p k

theorem reg_emb (h : a ∈ pInt p k) : Reg Q s (Q.emb s a) := fun _ e => (Q.emb s).injective e ▸ h

theorem Reg.add (h : Reg Q s z) (ha : a ∈ pInt p k) : Reg Q s (z + Q.emb s a) := fun x e => by
  simpa using add_mem (h (x - a) (by simp [← e])) ha

theorem Reg.mul (h : Reg Q s z) (ha : a ∈ pInt p k) : Reg Q s (Q.emb s a * z) := fun x e => by
  by_cases a0 : a = 0
  · simp [show x = 0 by simpa [a0] using e.symm]
  · simpa [a0] using mul_mem (h (x / a) (by simp [← e, a0])) ha

variable (Q s) in
structure Nice (γ : ℂ) (f : ℂ → ℂ) : Prop where
  mero : ∀ z, MeromorphicAt f z
  an : ∀ z, Reg Q s z → AnalyticAt ℂ f z
  per : ∀ x : k, IsIntegral ℤ x → ∀ z, Reg Q s z → f (z + Q.emb s x) = f z + γ * conj (Q.emb s x)

theorem Nice.quasi (h : Nice Q s γ f) : IsQuasi Q s 1 γ f := by
  refine ⟨⟨(Fact.out : p.Prime).not_dvd_one, h.mero, fun z hz => by simpa [Reg, pInt] using mt (h.an z) hz⟩, fun x hx z => ?_⟩
  simp only [Nat.cast_one, one_mul]
  refine (MeromorphicAt.frequently_eq_iff_eventuallyEq ((h.mero _).comp_analyticAt (g := (· + Q.emb s x)) (by fun_prop))
    ((h.mero z).add (.const _ _))).1 ?_
  have : Countable k := (Module.finBasis ℚ k).equivFun.injective.countable
  rw [frequently_nhdsWithin_iff]
  exact (mem_closure_iff_frequently.1 (((Set.countable_range (Q.emb s)).insert z).dense_compl ℝ z)).mono fun w hw =>
    ⟨h.per x hx w fun y e => (hw (.inr ⟨y, e.symm⟩)).elim, fun e => hw (.inl e)⟩

theorem Nice.deriv (h : Nice Q s γ f) : Nice Q s 0 (deriv f) := by
  refine ⟨fun z => (h.mero z).deriv, fun z r => (h.an z r).deriv, fun x hx z r => ?_⟩
  have : (fun w => f (w + Q.emb s x)) =ᶠ[𝓝 z] fun w => f w + γ * conj (Q.emb s x) :=
    eventuallyEq_nhds_of_eventuallyEq_nhdsNE ((h.quasi.per x hx z).mono fun w e => by simpa using e) (h.per x hx z r)
  simpa [deriv_comp_add_const] using this.deriv_eq

theorem exists_lat : ∃ L : AddSubgroup k, IsLattice L ∧ ∀ a ∈ away p L, a ∈ pInt p k := by
  refine ⟨(Subalgebra.toSubmodule (integralClosure ℤ k)).toAddSubgroup, ⟨?_, fun x => ?_⟩, fun a ⟨n, h⟩ => ⟨n, ?_⟩⟩
  · exact (Submodule.fg_iff_addSubgroup_fg _).1 (Module.Finite.iff_fg.1 (inferInstanceAs (Module.Finite ℤ (𝓞 k))))
  · obtain ⟨n, n0, h⟩ := exists_integral_multiples ℤ ℚ {x}
    refine ⟨n.natAbs, by simpa, ?_⟩
    rw [← natCast_zsmul, ← Int.sign_mul_self_eq_natAbs, mul_smul]
    exact zsmul_mem (by exact h x (by simp)) _
  · rwa [nsmul_eq_mul, Nat.cast_pow] at h

theorem exists_lat' {L : AddSubgroup k} (h : IsLattice L) : ∃ L' : AddSubgroup k, IsLattice L' ∧ ∀ a ∈ away p L', a ∈ away p L ∧ a ∈ pInt p k :=
  let ⟨O, l, m⟩ := exists_lat (p := p) (k := k)
  ⟨L ⊓ O, ⟨(Submodule.fg_iff_addSubgroup_fg (L ⊓ O).toIntSubmodule).1 (((Submodule.fg_iff_addSubgroup_fg L.toIntSubmodule).2 h.fg).of_le fun _ h => h.1),
    fun x => let ⟨n, n0, e⟩ := h.full x; let ⟨r, r0, f⟩ := l.full (n • x); ⟨r * n, mul_ne_zero r0 n0, mul_smul r n x ▸ ⟨L.nsmul_mem e r, f⟩⟩⟩,
    fun a ⟨n, e⟩ => ⟨⟨n, e.1⟩, m a ⟨n, e.2⟩⟩⟩

variable (Q) in
theorem approx' {L : AddSubgroup k} (h : IsLattice L) (b : Q2 p) : ∃ a ∈ away p L, ‖Q.e a - b‖ ≤ 1 := by
  obtain ⟨_, ⟨a, m, rfl⟩, d⟩ := (dense_away Q h).exists_dist_lt b one_pos
  exact ⟨a, m, dist_eq_norm' b _ ▸ d.le⟩

variable (Q) in
theorem approx (b : Q2 p) : ∃ a ∈ pInt p k, ‖Q.e a - b‖ ≤ 1 :=
  let ⟨_, l, m⟩ := exists_lat (p := p) (k := k)
  (approx' Q l b).imp fun a => .imp_left (m a)

theorem tor_eq {a b : Q2 p} (h : ‖a - b‖ ≤ 1) : tor 𝔈 s a = tor 𝔈 s b := (lev_eq_iff 𝔈 s _ _).2 ⟨_, h, by module⟩

theorem tor_zero₂ : tor 𝔈 s 0 = 0 := by rw [tor, zero_smul, lev_zero]

theorem ev0 : ev g 0 = constantCoeff g := by rw [ev, tsum_eq_single 0 (by simp +contextual)]; simp

theorem e_le (h : IsIntegral ℤ a) : ‖Q.e a‖ ≤ 1 := (norm_e_le_iff Q a).2 ⟨1, (Fact.out : p.Prime).not_dvd_one, by simpa⟩

theorem int_of (h : a ∈ pInt p k) (l : ‖Q.e a‖ ≤ 1) : IsIntegral ℤ a := by
  obtain ⟨r, h⟩ := h
  obtain ⟨n, hn, i⟩ := (norm_e_le_iff Q a).1 l
  obtain ⟨u, v, e⟩ := (((Fact.out : p.Prime).coprime_iff_not_dvd.2 hn).pow_left r).isCoprime
  have e := congrArg (Int.cast (R := k)) e
  push_cast at e
  rw [show a = u • (p ^ r * a) + v • (n * a) by simp only [zsmul_eq_mul]; linear_combination -a * e]
  exact (h.zsmul u).add (i.zsmul v)

theorem Nice.val (h : Nice Q s 0 f) (r : Rep Q s Ω (fun _ => f) g) (ha : a ∈ pInt p k) : ev g (tor 𝔈 s (Q.e a)) = Q.ι (f (Q.emb s a)) := by
  obtain ⟨L, l, j⟩ := r.jets
  obtain ⟨L', l', m⟩ := exists_lat' (p := p) l
  obtain ⟨b, hb, d⟩ := approx' Q l' (Q.e a)
  have := h.per (b - a) (int_of (Q := Q) (sub_mem (m b hb).2 ha) (by rwa [map_sub])) _ (reg_emb ha)
  rw [← map_add, add_sub_cancel] at this
  simpa [jet, tor_eq d, this] using ((j b (m b hb).1).2 0).symm

theorem IsSigma.ne_zero (h : IsSigma Q s δ Θ) (r : Reg Q s z) : Θ z ≠ 0 := fun e => let ⟨x, n, e⟩ := h.zero z e; n (r x e)

variable (Q s δ Θ) in
def zeta (z : ℂ) : ℂ := Q.emb s δ / (2 * π * I) * (deriv Θ z / Θ z)

theorem IsSigma.nice (h : IsSigma Q s δ Θ) : Nice Q s 1 (zeta Q s Θ δ) := by
  have an := h.diff.analyticAt
  refine ⟨fun z => .mul (.const _ _) ((an z).deriv.meromorphicAt.div (an z).meromorphicAt),
    fun z r => analyticAt_const.mul ((an z).deriv.div (an z) (h.ne_zero r)), fun x hx z r => ?_⟩
  obtain ⟨c, e⟩ := h.per x hx
  have := h.ne_zero r
  have := (map_ne_zero (Q.emb s)).2 h.ne
  have := Complex.ofReal_ne_zero.2 Real.pi_ne_zero
  rw [zeta, zeta, ← deriv_comp_add_const, funext e, e, ((((hasDerivAt_id' z).const_mul _).const_add c).cexp.fun_mul (h.diff z).hasDerivAt).deriv]
  field_simp; ring

theorem IsSigma.weil (h : IsSigma Q s δ Θ) (hc : c ∈ pInt p k) {N : ℕ} (i : IsIntegral ℤ (N * c)) : ∃ F, Nice Q s 0 F ∧ Nice Q s 0 F⁻¹ ∧ F 0 = 1 ∧
    (∀ x : k, IsIntegral ℤ (N * x) → F (Q.emb s x) = .exp (2 * π * I * (Q.emb s (bar (N * c) * x) + conj (Q.emb s (bar (N * c) * x))))) ∧
    deriv F 0 = N * (2 * π * I) * (conj (Q.emb s c) + (zeta Q s Θ δ (Q.emb s (δ * c)) - zeta Q s Θ δ 0) / Q.emb s δ) := by
  have ha := mul_mem (mem_pInt h.int) hc
  have d0 := (map_ne_zero (Q.emb s)).2 h.ne
  have t0 : Θ 0 ≠ 0 := by simpa using h.ne_zero (reg_emb (zero_mem _))
  have ta := h.ne_zero (reg_emb ha)
  have dd := h.diff
  let A z := Θ 0 / Θ (Q.emb s (δ * c)) * (Complex.exp (2 * π * I * N * conj (Q.emb s c) * z) * Θ (N * z + Q.emb s (δ * c)))
  let F z := A z / Θ (N * z)
  have aA := (show Differentiable ℂ A by fun_prop).analyticAt
  have aB := (show Differentiable ℂ fun z => Θ (N * z) by fun_prop).analyticAt
  have rN {z} (r : Reg Q s z) : Reg Q s (N * z) := by simpa using r.mul (natCast_mem _ N)
  have F0 : F 0 = 1 := by simp only [F, A, mul_zero, zero_add, Complex.exp_zero]; field_simp
  have per (x : k) (hx : IsIntegral ℤ (N * x)) (z) :
      F (z + Q.emb s x) = .exp (2 * π * I * (Q.emb s (bar (N * c) * x) + conj (Q.emb s (bar (N * c) * x)))) * F z := by
    obtain ⟨w, e⟩ := h.per _ hx
    have key (a b c d e t u v : ℂ) (h : a + b = d + e + c) : t * (a.exp * (b.exp * u)) / (c.exp * v) = d.exp * (t * (e.exp * u) / v) := by
      rw [← mul_assoc a.exp, ← Complex.exp_add, h, Complex.exp_add, Complex.exp_add]; field_simp
    simp only [F, A]
    rw [show N * (z + Q.emb s x) = N * z + Q.emb s (N * x) by simp [mul_add], add_right_comm, e, e]
    apply key
    simp only [map_mul, emb_bar, map_natCast, Complex.conj_conj]
    field_simp; ring
  have n : Nice Q s 0 F := ⟨fun z => (aA z).meromorphicAt.div (aB z).meromorphicAt, fun z r => (aA z).div (aB z) (h.ne_zero (rN r)),
    fun x hx z _ => by
      obtain ⟨n, hn⟩ := exists_bar ((int_bar i).mul hx)
      rw [per x ((int_nat N).mul hx), ← emb_bar, hn, ← map_add, add_sub_cancel, map_intCast, mul_comm _ (n : ℂ)]
      simp⟩
  refine ⟨F, n, ⟨fun z => (n.mero z).inv, fun z r => (n.an z r).inv ?_, fun x hx z r => by simp [n.per x hx z r]⟩, F0,
    fun x hx => by simpa only [zero_add, F0, mul_one] using per x hx 0, ?_⟩
  · exact div_ne_zero (mul_ne_zero (div_ne_zero t0 ta) (mul_ne_zero (Complex.exp_ne_zero _) (h.ne_zero ((rN r).add ha)))) (h.ne_zero (rN r))
  · have l (u : ℂ) := (hasDerivAt_id' (0 : ℂ)).const_mul u
    refine ((((l _).cexp.fun_mul ((dd _).hasDerivAt.comp 0 ((l N).add_const _))).const_mul _).fun_div ((dd _).hasDerivAt.comp 0 (l N))
      (by simpa)).deriv.trans ?_
    have := Complex.ofReal_ne_zero.2 Real.pi_ne_zero
    simp only [Function.comp_apply, mul_zero, zero_add, Complex.exp_zero, zeta]
    field_simp; ring

theorem IsSigma.growth (h : IsSigma Q s δ Θ) (P : IsParam Q s Ω) : ∃ B, ∀ c ∈ pInt p k,
    ‖Q.ι (conj (Q.emb s (δ * c)) - zeta Q s Θ δ (Q.emb s (δ * c))) - (Q.per Ω 0 1)⁻¹ * Q.ι (conj (Q.emb s (δ * c)))‖ ≤ B := by
  refine ⟨‖Ω * Q.ι (Q.emb s δ) / Q.ι (2 * π * I) / 𝔈.per s s‖ * 1 + ‖Q.ι (zeta Q s Θ δ 0)‖, fun c hc => ?_⟩
  obtain ⟨n, i⟩ := id hc
  rw [← Nat.cast_pow] at i
  obtain ⟨F, nF, nF', F0, val, dF⟩ := h.weil hc i
  obtain ⟨U, -, lU, -, r⟩ := P.exists_unit nF.quasi nF'.quasi F0
  obtain ⟨g, lg, dg, vg⟩ := exists_char 𝔈 s
  obtain ⟨G, cG, e⟩ := exists_affine 𝔈 s lg.conv (e_le (Q := Q) (int_bar i)) 0
  have e0 (x) := e x 0
  simp only [Function.iterate_zero, id, pow_zero, one_mul, add_zero] at e0
  have lG : SeriesBoundedBy G 1 := cG.le_iff.2 fun u hu => by
    obtain ⟨x, rfl⟩ := (range_lev 𝔈 s).ge hu
    exact e0 x ▸ lg.conv.le_iff.1 lg _ (norm_levelPoint_lt_one _)
  have key := SeriesBoundedBy.coeff_one 𝔈 s (g := U - G) (C := 1) (fun m => by rw [map_sub]; exact norm_sub_le_of_le_bound (lU m) (lG m)) n fun b hb => by
    obtain ⟨x, hx, d⟩ := approx Q b
    have ix : IsIntegral ℤ ((p ^ n : ℕ) * x) := int_of (Q := Q) (mul_mem (natCast_mem _ _) hx) <| by
      have p1 : (1 : ℝ) ≤ p := mod_cast (Fact.out : p.Prime).pos
      have := (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (d.trans (one_le_pow₀ p1)) hb)
      rw [sub_add_cancel] at this
      rwa [map_mul, map_natCast, norm_mul, Nat.cast_pow, norm_pow, ← map_natCast (algebraMap ℚ_[p] (Q2 p)), norm_algebraMap', Padic.norm_p,
        inv_pow, inv_mul_le_one₀ (by positivity)]
    rw [← tor_eq d, eval_series_sub (u := tor 𝔈 s _) lU.conv cG (norm_levelPoint_lt_one _), nF.val r hx, val x ix, tor, e0, ← mul_smul, ← tor, vg, ← map_mul,
      psi_e Q s (mul_mem (mem_pInt (int_bar i)) hx), sub_self]
  have per0 := 𝔈.per_ne_zero s s
  have c1 (g : ℂ_[p]⟦X⟧) : coeff 1 g = 𝔈.per s s * ev (der 𝔈 s g) 0 := by
    have d (g : ℂ_[p]⟦X⟧) : constantCoeff (CompatibilityTheory.PowerSeries.derivative ℂ_[p] g) = coeff 1 g := by simpa using coeff_derivative g 0
    simp [ev0, der, d, per0, show coeff 1 (HondaQuasiLog₂ p 0) = 1 by simpa using cLg (p := p) 0 0]
  have Ω0 := P.ne
  have dU : ev (der 𝔈 s U) 0 = -Q.ι (deriv F 0) / Ω := by
    have := nF.deriv.val r.deriv (zero_mem _)
    rw [map_zero, map_zero, tor_zero₂, ev_smul] at this
    rw [← this]; field_simp
  have dG := e 0 1
  simp only [Function.iterate_one, dg, smul_zero, add_zero, lev_zero, ← ι_emb, emb_bar,
    show ev g 0 = 1 by simpa [tor_zero₂, psi, UniformSpace.Completion.coe_one] using vg 0] at dG
  have p0 := p0 (p := p)
  rw [← np, ← norm_pow, ← div_le_iff₀ (norm_pos_iff.2 (pow_ne_zero n p0)), ← norm_div, map_sub, c1, c1, dU, dG, dF] at key
  refine le_trans (le_of_eq (congrArg _ ?_)) (norm_sub_le_of_le (norm_mul_le_of_le le_rfl key) le_rfl)
  have d0 : Q.ι (Q.emb s δ) ≠ 0 := by simpa using h.ne
  have t0 := (map_ne_zero Q.ι).2 Complex.two_pi_I_ne_zero
  unfold Quad.per
  generalize 2 * π * I = t at t0 ⊢
  simp only [map_mul, map_sub, map_add, map_neg, map_div₀, map_natCast, h.odd]
  push_cast; field_simp; ring

end ArtinSoluble.L.Op.EllipticFunctions.Leg
