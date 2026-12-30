import Gln.ArtinConjecture.SolubleLayers.LinearMethod.ZetaOperator.EllipticFunctions.WeilPairing
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.ZetaOperator.EllipticFunctions.Parametrisation
import Gln.ArtinConjecture.SolubleLayers.ZetaCocycles.KroneckerCocycle.WeilPairing
noncomputable section
open Filter Topology NumberField
open scoped Real ComplexConjugate
namespace ArtinSoluble.L.Op.EllipticFunctions.EllipticPeriod
open Z.K
variable {p : ℕ} [hp : Fact p.Prime] {𝔈 : Loc.Curve p} {k : Type} [Field k] [NumberField k] {Q : Quad p k 𝔈} {s : Bool} {Ω : ℂ_[p]}
  {f : ℂ → ℂ} {X : CMTypeData k p}

theorem disc_le {y : k} (h : y ∈ WeilPairingLegendre.disc X) : y ∈ Leg.pInt p k := by
  obtain ⟨I, mem⟩ : ∃ I : Ideal (𝓞 k), ∀ a, a ∈ I ↔ IsIntegral ℤ (a * y) :=
    ⟨ResidueDiscFormalGroup.ann X (stdLat X.Φ Unit) (ResidueDiscFormalGroup.act_mem X X.isLevel_std) fun _ => y, fun a => WeilPairingLegendre.pt_mem X (y := a * y)⟩
  suffices (p : 𝓞 k) ∈ I.radical from this.imp fun n h => by simpa using (mem _).1 h
  rw [Ideal.radical_eq_sInf, Ideal.mem_sInf]
  rintro P ⟨le, pr⟩
  obtain ⟨n, n0, i⟩ := Ser.exists_den y
  by_contra m
  obtain ⟨a, ha, i⟩ := h ⟨P, pr, fun e => n0 (by simpa [e] using le ((mem n).2 i))⟩ fun ⟨σ, _, h⟩ => m ((exists_induces X.ι _).1 ⟨σ, h⟩)
  exact ha (le ((mem a).2 ((WeilPairingLegendre.mem_std X).1 i ())))

theorem emb_trace (Q : Quad p k 𝔈) (s) (y : k) : Q.emb s y + conj (Q.emb s y) = Algebra.trace ℚ k y := by simp [← Leg.emb_bar, Leg.bar]

variable (hΦ : X.Φ = {Q.emb s})
include hΦ

theorem pt_eq (y : k) : WeilPairingLegendre.pt X y = fun _ => Q.emb s y :=
  funext fun a => RingHom.congr_fun (Finset.mem_singleton.1 (hΦ.subset a.2.2)) y

omit hΦ in
theorem an (c : Chart X.ι (stdLat X.Φ Unit)) (z : ℂ) : AnalyticAt ℂ (fun w => c.θ fun _ => w) z :=
  (c.int.mem.1 _).comp (.pi fun _ => analyticAt_id)

theorem move (h : Leg.Nice Q s 0 f) (c : Chart X.ι (stdLat X.Φ Unit)) {y : k} (i : IsIntegral ℤ y) {z v : ℂ}
    (t : Tendsto (fun w => f w * c.θ fun _ => w) (𝓝[≠] (z + Q.emb s y)) (𝓝 v)) :
    Tendsto (fun w => f w * c.θ fun _ => w) (𝓝[≠] z) (𝓝 (shift c.H (WeilPairingLegendre.pt X y) (fun _ => v) fun _ => z)) := by
  have : Continuous fun w : ℂ => Complex.exp (-(π * herm c.H (fun _ => w) (WeilPairingLegendre.pt X y) + π * herm c.H (WeilPairingLegendre.pt X y) (WeilPairingLegendre.pt X y) / 2)) := by
    unfold herm; fun_prop
  refine ((WeierstrassTaylor.lim this.continuousAt).mul (t.comp (WeierstrassTaylor.tendsto_shift _ _))).congr' ((h.quasi.per y i z).mono fun w e => ?_)
  simp only [Nat.cast_one, one_mul, zero_mul, add_zero] at e
  dsimp only [Function.comp_apply]
  rw [e, mul_left_comm, ← congrFun (c.int.mem.2 _ ((WeilPairingLegendre.pt_mem X).2 i)) fun _ => w, shift_apply, pt_eq hΦ]; rfl

theorem exists_chart (h : Leg.Nice Q s 0 f) :
    ∃ c : Chart X.ι (stdLat X.Φ Unit), 0 ∈ c.tube ∧ ∀ z, WeierstrassTaylor.Reg (fun w => f w * c.θ fun _ => w) z := by
  obtain ⟨c₀, h₀⟩ := ResidueDiscFormalGroup.exists_tube X.ι (ResidueDiscFormalGroup.zero_tors (L := stdLat X.Φ Unit))
  have one (z : ℂ) : ∃ c : Chart X.ι (stdLat X.Φ Unit), 0 ∈ c.tube ∧ WeierstrassTaylor.Reg (fun w => f w * c.θ fun _ => w) z := by
    by_cases! r : ∀ x, z = Q.emb s x → x ∈ Leg.pInt p k
    · exact ⟨c₀, h₀, WeierstrassTaylor.reg ((h.an z r).mul (an c₀ z))⟩
    obtain ⟨y, e, hy⟩ := r
    obtain ⟨c, a, -, b⟩ := X.exists_chart (n := Unit) X.isLevel_std {0} {fun _ => y} ∅
      (by simp only [Finset.mem_singleton, forall_eq, zero_sub]; exact fun h => hy (neg_mem_iff.1 (disc_le (X := X) (y := -y) h))) (by simp)
    have b : c.θ (fun _ => z) = 0 := by rw [e, ← pt_eq hΦ]; exact not_not.1 (b _ (Finset.mem_singleton_self _))
    obtain ⟨n, m⟩ := h.mero z
    refine ⟨ResidueDiscFormalGroup.cpow c n, by simpa using a, _, tendsto_nhdsWithin_congr (fun w hw => ?_) (((WeierstrassTaylor.lim m.continuousAt).mul
      ((an c z).differentiableAt.hasDerivAt.tendsto_slope.pow n)).mul (WeierstrassTaylor.lim (an c z).continuousAt))⟩
    have : w - z ≠ 0 := sub_ne_zero.2 hw
    simp [slope, mul_pow, b, ResidueDiscFormalGroup.cpow, pow_succ]; field_simp
  have key {S : Set ℂ} (hS : IsCompact S) :
      ∃ c : Chart X.ι (stdLat X.Φ Unit), 0 ∈ c.tube ∧ ∀ z ∈ S, WeierstrassTaylor.Reg (fun w => f w * c.θ fun _ => w) z := by
    refine hS.induction_on ⟨c₀, h₀, by simp⟩ (fun s t st ⟨c, a, b⟩ => ⟨c, a, fun z hz => b z (st hz)⟩) ?_ fun z _ => ?_
    · rintro s t ⟨c, c0, a⟩ ⟨d, d0, b⟩
      refine ⟨c.mul d, by simp [c0, d0], ?_⟩
      rintro z (m | m)
      · simpa [Chart.mul, mul_assoc] using (a z m).mul (WeierstrassTaylor.reg (an d z))
      · simpa [Chart.mul, mul_left_comm] using (WeierstrassTaylor.reg (an c z)).mul (b z m)
    · obtain ⟨c, a, b⟩ := one z
      refine ⟨_, mem_nhdsWithin_of_mem_nhds (eventually_nhdsWithin_iff.1 (h.mero z).eventually_analyticAt), c, a, fun w m => ?_⟩
      obtain rfl | e := eq_or_ne w z
      exacts [b, WeierstrassTaylor.reg ((m e).mul (an c w))]
  obtain ⟨Λ, R⟩ := Ser.exists_isRing Q.rank (σ := Q.emb s) (by cases s; exacts [mt ComplexEmbedding.isReal_conjugate_iff.1 Q.imag, Q.imag])
  obtain ⟨c, a, b⟩ := key (ZSpan.fundamentalDomain_isBounded Λ.basis).isCompact_closure
  refine ⟨c, a, fun z => ?_⟩
  obtain ⟨y, i, e⟩ := (R _).1 (neg_mem (Λ.lattice_eq_span_range_basis.ge (ZSpan.floor Λ.basis z).2))
  obtain ⟨v, t⟩ := b _ (subset_closure (ZSpan.fract_mem_fundamentalDomain _ z))
  rw [ZSpan.fract, sub_eq_add_neg, ← e] at t
  exact ⟨_, move hΦ h c i t⟩

theorem const_eq (σ : X.Φ) (z : Unit × X.Φ → ℂ) : (fun _ => z ((), σ)) = z :=
  have : Subsingleton X.Φ := Finset.card_le_one_iff_subsingleton_coe.1 (by simp [hΦ])
  funext fun _ => congrArg z (Subsingleton.elim _ _)

theorem exists_fn (σ : X.Φ) (h : Leg.Nice Q s 0 f) (le : ∀ y ∈ Leg.pInt p k, ‖X.ι (f (Q.emb s y))‖ ≤ 1) :
    ∃ G, WeilPairingLegendre.Fn X.ι (stdLat X.Φ Unit) {0} G ∧ (∀ y ∈ WeilPairingLegendre.disc X, G (WeilPairingLegendre.pt X y) = f (Q.emb s y)) ∧ WeilPairingLegendre.der (WeilPairingLegendre.dir X σ) G 0 = deriv f 0 := by
  obtain ⟨c, c0, r⟩ := exists_chart hΦ h
  choose F t using r
  have eq (z) (a : AnalyticAt ℂ f z) : f z * c.θ (fun _ => z) = F z := tendsto_nhds_unique (WeierstrassTaylor.lim (a.mul (an c z)).continuousAt :) (t z)
  have aF (z : ℂ) : AnalyticAt ℂ F z :=
    have e := (h.mero z).eventually_analyticAt.mono eq
    (((h.mero z).mul (an c z).meromorphicAt).congr e).analyticAt (continuousAt_iff_punctured_nhds.2 ((t z).congr' e))
  let G (z : Unit × X.Φ → ℂ) := F (z ((), σ)) / c.θ z
  have reg : IsReg (stdLat X.Φ Unit) c.gen G := by
    refine ⟨c.H, c.pol, c.θ, c.int.mem, fun z => F (z ((), σ)), ⟨fun z => (aF _).comp (analyticAt_pi_iff.1 analyticAt_id ((), σ)),
      WeilPairingLegendre.forall_pt X fun y i => funext fun z => ?_⟩, fun z hz => ⟨hz, rfl⟩⟩
    have := tendsto_nhds_unique (move hΦ h c i (t _)) (t (z ((), σ)))
    rw [← this, const_eq hΦ, pt_eq hΦ]; rfl
  have ev (z) (a : AnalyticAt ℂ f z) (n : c.θ (fun _ => z) ≠ 0) : G (fun _ => z) = f z := div_eq_of_eq_mul n (eq z a).symm
  have val (y) (hy : y ∈ WeilPairingLegendre.disc X) : G (WeilPairingLegendre.pt X y) = f (Q.emb s y) := by
    have := c.tube_subset_gen (WeilPairingLegendre.disc_tube c0 hy)
    rw [pt_eq hΦ] at this ⊢
    exact ev _ (h.an _ (Leg.reg_emb (disc_le hy))) this
  have fn : WeilPairingLegendre.Fn X.ι (stdLat X.Φ Unit) {0} G := .of_isFn ((X.isFn_iff X.isLevel_std.tors c).2 ⟨reg,
    X.norm_le_of_disc X.isLevel_std c reg (x := 0) (by simpa) fun y hy => by
      rw [zero_add]; exact (congrArg (‖X.ι ·‖) (val (y ()) hy)).trans_le (le _ (disc_le (X := X) hy))⟩) (by simpa)
  have a0 : AnalyticAt ℂ f 0 := by simpa using h.an _ (Leg.reg_emb (zero_mem _))
  refine ⟨G, fn, val, ((WeilPairingLegendre.line (fn.an rfl) _).congr_of_eventuallyEq ?_).deriv.symm⟩
  filter_upwards [a0.eventually_analyticAt, (an c 0).continuousAt.eventually_ne (c.tube_subset_gen c0)] with z a n
  rw [← ev z a n, ← const_eq hΦ σ (0 + _)]; simp

theorem period (hι : X.ι = Q.ι) (P : IsParam Q s Ω) (σ : X.Φ) : X.Ω σ = -Ω := by
  obtain ⟨δ, Θ, S⟩ := Leg.exists_sigma Q s
  obtain ⟨B, gr⟩ := S.growth P
  obtain ⟨C, near⟩ := WeilPairingLegendre.der_near X σ
  refine (tendsto_const_nhds_iff.1 (WeilPairingLegendre.tendsto_of_near
    ⟨C + ‖Q.ι (2 * π * Complex.I / Q.emb s δ)‖ * (B + ‖Q.ι (Leg.zeta Q s Θ δ 0)‖), fun r => ?_⟩)).symm
  have p0 := hp.out.ne_zero
  have one : ((p ^ r : ℕ) : k) * ((p : k) ^ r)⁻¹ = 1 := by simp [p0]
  have m : ((p : k) ^ r)⁻¹ ∈ Leg.pInt p k := ⟨r, by simp [p0, isIntegral_one]⟩
  obtain ⟨F, nF, nF', F0, val, dF⟩ := S.weil m (one ▸ isIntegral_one)
  obtain ⟨U, -, lU, -, rep⟩ := P.exists_unit nF.quasi nF'.quasi F0
  obtain ⟨G, fn, v, d⟩ := exists_fn hΦ σ nF fun y hy => by
    rw [hι, ← nF.val rep hy]; exact lU.conv.le_iff.1 lU _ (Ser.lev_lt 𝔈 s _)
  have := near r G 1 fn isIntegral_one fun y hy => by
    rw [← (WeilPairingLegendre.pt X).map_zero, v 0 (zero_mem _), v y hy.1, val y (by rw [Nat.cast_pow]; exact hy.2), one]
    simp [F0, Leg.emb_bar, emb_trace, WeilPairingLegendre.etr, WeilPairingLegendre.ex]
  rw [add_mul]
  refine le_trans (le_of_eq (congrArg _ ?_)) (norm_add_le_of_le this (norm_mul_le_of_le (a₂ := (p : ℂ_[p]) ^ r)
    (norm_mul_le_of_le le_rfl (norm_add_le_of_le (gr _ m) le_rfl)) (by rw [norm_pow, WeilPairingLegendre.norm_p])))
  have d0 : Q.ι (Q.emb s δ) ≠ 0 := by simpa using S.ne
  have t0 := (map_ne_zero Q.ι).2 Complex.two_pi_I_ne_zero
  have : (p : ℂ_[p]) ≠ 0 := Nat.cast_ne_zero.2 p0
  have := P.ne
  rw [d, dF, hι, Quad.per, show G 0 = 1 by simpa [F0] using v 0 (zero_mem _)]
  generalize 2 * π * Complex.I = t at t0 ⊢
  simp only [map_mul, map_sub, map_add, map_neg, map_div₀, map_inv₀, map_pow, map_natCast, map_one, S.odd]
  push_cast; field_simp; ring

omit hΦ

theorem emb_bijective (Q : Quad p k 𝔈) : Function.Bijective Q.emb :=
  (Fintype.bijective_iff_injective_and_card _).2 ⟨Bool.injective_iff.2 Q.imag, by rw [Embeddings.card, Q.rank]; rfl⟩

theorem period_induced {F : Type} [Field F] [NumberField F] (Y : CMTypeData F p) (i : k →+* F) (hj : Y.j = Q.j)
    (h : ∀ σ, σ ∈ Y.Φ ↔ σ.comp i = Q.emb s) (P : IsParam Q s Ω) (σ : Y.Φ) : Y.Ω σ = -Ω := by
  let _ := i.toAlgebra
  have type : ∀ σ, ComplexEmbedding.conjugate σ = Q.emb s ↔ σ ≠ Q.emb s := (emb_bijective Q).2.forall.2 fun t => by
    rw [show ComplexEmbedding.conjugate (Q.emb t) = Q.emb (!t) by cases t <;> simp [Quad.emb]]
    simp [(emb_bijective Q).1.eq_iff, Bool.eq_not]
  have : IsTotallyComplex k := ⟨fun w => InfinitePlace.isComplex_iff.2 fun r => by
    simpa [ComplexEmbedding.isReal_iff.1 r] using type w.embedding⟩
  have : Algebra.IsQuadraticExtension ℚ k := ⟨Q.rank⟩
  let X : CMTypeData k p := ⟨Y.odd, .ofCMExtension ℚ k, fun d => Y.unr (d.trans (discr_dvd_discr k F)), Q.j, {Q.emb s}, by simpa using type, 1⟩
  rw [X.Ω_comp Y i hj (by simpa [X] using h), period (X := X) rfl rfl P]

end ArtinSoluble.L.Op.EllipticFunctions.EllipticPeriod
