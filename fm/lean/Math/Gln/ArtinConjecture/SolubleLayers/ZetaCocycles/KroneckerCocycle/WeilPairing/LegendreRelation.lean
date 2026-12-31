import Gln.ArtinConjecture.SolubleLayers.ZetaCocycles.KroneckerCocycle.WeilPairing.Periods
import Gln.ArtinConjecture.SolubleLayers.ZetaCocycles.KroneckerCocycle.IntegralModel
import Gln.ArtinConjecture.SolubleLayers.ZetaCocycles.KroneckerCocycle.ThetaFunctions

noncomputable section
open Matrix NumberField Filter Topology Set
open scoped Real ComplexOrder
namespace ArtinSoluble.Z.K.WeilPairingLegendre
variable {k : Type} [Field k] [NumberField k] {p : ℕ} [Fact p.Prime] (X : CMTypeData k p) {n : Type} [Fintype n]
  {L : Submodule ℤ (n × X.Φ → ℂ)} {H : Matrix (n × X.Φ) (n × X.Φ) ℂ} {x : n × X.Φ → ℂ}

def lam (H : Matrix (n × X.Φ) (n × X.Φ) ℂ) (v x : n × X.Φ → ℂ) : ℂ_[p] :=
  ∑ a : n × X.Φ, (X.Ω a.2 / X.ι (2 * π * Complex.I) - 1) * X.ι (π * (v ᵥ* H) a * star (x a))

theorem inj_dir [DecidableEq n] (i : n) (σ) : inj X i (dir X σ) = Pi.single (i, σ) 1 := by
  ext ⟨j, τ⟩; by_cases h : j = i <;> simp [inj, h, Pi.single_apply]

theorem inj_tors (hL : tors L = X.M n) (i y) : inj X i (pt X y) ∈ tors L := by classical exact hL.ge ⟨_, (inj_pt X i y).symm⟩

theorem exists_herm_im_eq_trace (hL : tors L = X.M n) (h : IsPol L H) (hx : x ∈ tors L) (i : n) : ∃ a : k,
    (∀ σ, Complex.I / 2 * herm H (inj X i (dir X σ)) x = σ.1 a) ∧ ∀ y, -(herm H (inj X i (pt X y)) x).im = Algebra.trace ℚ k (a * y) := by
  have re : ∀ z : ℂ, 2 * (Complex.I / 2 * z).re = -z.im := fun z => by simp
  simp only [← re]
  refine exists_two_mul_re_eq_trace X ⟨⟨fun z => Complex.I / 2 * herm H (inj X i z) x, by simp [mul_add]⟩, by simp [mul_left_comm]⟩ fun y _ => ?_
  obtain ⟨m, m0, hm⟩ := hx
  obtain ⟨l, l0, hl⟩ := inj_tors X hL i y
  obtain ⟨e, he⟩ := h.even _ hl _ hm
  rw [herm_nsmul_left, herm_nsmul_right] at he
  exact ⟨-(2 * e / l / m), (re _).trans (by simp [← he, m0, l0])⟩

theorem Ω_pol (hL : tors L = X.M n) (h : IsPol L H) {a b} (ne : H b a ≠ 0) : X.Ω a.2 = X.Ω b.2 := by
  classical
  obtain ⟨cj, hc⟩ := exists_conj X
  refine Ω_hom X X rfl (.pi fun s => ⟨⟨fun z => star (Complex.I / 2 * herm H (inj X b.1 (dir X s.2)) (inj X a.1 z)), by simp [mul_add]⟩,
    by simp [mul_left_comm]⟩) (fun y => ?_) (by simpa [inj_dir, herm] using ne)
  obtain ⟨u, hu, -⟩ := exists_herm_im_eq_trace X hL h (inj_tors X hL a.1 y) b.1
  exact ⟨cj u, funext fun s => (congrArg star (hu s.2)).trans (hc _ _).symm⟩

theorem bounded_dir (hL : tors L = X.M n) (c : Chart X.ι L) (c0 : 0 ∈ c.tube) (i σ) : ∃ C, ∀ θ, IsInt X.ι L c.H θ → ∀ x ∈ tors L,
    ‖X.ι (normalisedValue c.H (der (inj X i (dir X σ)) θ) x) +
      (X.Ω σ / X.ι (2 * π * Complex.I) - 1) * X.ι (π * herm c.H (inj X i (dir X σ)) x) * X.ι (normalisedValue c.H θ x)‖ ≤ C := by
  obtain ⟨C, hC⟩ := der_near X σ
  obtain ⟨m, m0, hm⟩ := exists_nsmul_le ((X.isLevel_std (n := Unit)).lat.fg.map ((inj X i).restrictScalars ℤ)) (L' := L)
    (forall_mem_image.2 (forall_pt X fun y _ => inj_tors X hL i y))
  refine ⟨‖X.ι (c.θ 0) / m‖ * C + ‖X.ι (der (inj X i (dir X σ)) c.θ 0 / c.θ 0)‖ * 1, fun θ int x hx => ?_⟩
  obtain ⟨a, a1, a2⟩ := exists_herm_im_eq_trace X hL c.pol hx i
  obtain ⟨N, N0, hN⟩ := exists_den X a
  let f := m • N • inj X i
  have fL : ∀ y, IsIntegral ℤ (N • y) → f (pt X y) ∈ L := fun y hy => hm _ ⟨_, (pt_mem X).2 hy, by rw [map_nsmul, map_nsmul]; rfl⟩
  have hf : ∀ z ∈ stdLat X.Φ Unit, f z ∈ L := forall_pt X fun y hy => fL y (hy.nsmul N)
  have comm : ∀ y, IsIntegral ℤ (N • y) → shift c.H (f (pt X y)) (shift c.H x θ) = etr (m • N • a * y) • shift c.H x θ := fun y hy => by
    rw [shift_comm c.pol.pos.1 int.mem (fL y hy)]
    refine congrArg (ex · • _) ?_
    simp only [f, LinearMap.smul_apply, herm_nsmul_left, smul_mul_assoc, map_nsmul]
    simp [neg_eq_iff_eq_neg.1 (a2 y)]
  have fn : Fn X.ι (stdLat X.Φ Unit) {0} ((shift c.H x θ / c.θ) ∘ f) := by
    obtain ⟨c₀, s₀, -⟩ := Fn.isFn (loc X).one_mem
    obtain ⟨d, h1, -, h2, h3⟩ := exists_pull c₀ c f hf
    refine ⟨d, _, singleton_subset_iff.2 (h2 0 (s₀ rfl) (by rwa [map_zero])), h3 (L₁ := (stdLat X.Φ Unit).map (f.restrictScalars ℤ))
      ⟨⟨analyticAt_shift₂ int.mem.1 c.H x, forall_mem_image.2 (forall_pt X fun y hy => (comm y (hy.nsmul N)).trans ?_)⟩, fun z hz => ?_⟩
      fun z hz => ⟨z, hz, rfl⟩, h1 ▸ fun z hz => (mul_div_mul_left _ _ (left_ne_zero_of_mul hz)).symm⟩
    · rw [etr_eq_one_of_isIntegral ((hN.nsmul m).mul hy), one_smul]
    · have hz : z ∈ tors L := tors_mono (by rintro _ ⟨z, hz, rfl⟩; exact hf z hz) hz
      exact (norm_shift c.pol hx hz).trans_le (int.le _ (add_mem_tors hz hx))
  have key := hC (padicValNat p N) _ _ fn (hN.nsmul m) fun y hy => by
    have hy : IsIntegral ℤ (N • y) := by
      obtain ⟨u, hu⟩ := pow_padicValNat_dvd (p := p) (n := N)
      rw [hu, mul_nsmul, nsmul_eq_mul _ y, Nat.cast_pow]; exact IsIntegral.nsmul hy.2 u
    have := congrArg₂ (fun a b => a 0 / b 0) (comm y hy) (c.int.mem.2 _ (fL y hy))
    simp only [shift_apply (a := f _), mul_div_mul_left _ _ (Complex.exp_ne_zero _), zero_add] at this
    refine this.trans ?_
    simp only [Function.comp_apply, map_zero, Pi.smul_apply, Pi.div_apply, smul_eq_mul]; ring
  have θ0 : c.θ 0 ≠ 0 := c.tube_subset_gen c0
  have nN : (p : ℝ)⁻¹ ^ padicValNat p N = ‖(N : ℂ_[p])‖ := by
    rw [← map_natCast (algebraMap ℚ_[p] ℂ_[p]), norm_algebraMap', Padic.norm_eq_zpow_neg_valuation (Nat.cast_ne_zero.2 N0)]; simp
  rw [nN, ← div_le_iff₀ (by simpa), ← norm_div, der_comp f ((analyticAt_shift₂ int.mem.1 ..).div (c.int.mem.1 _) (by rwa [map_zero])), Function.comp_apply,
    map_zero, der, LinearMap.smul_apply, LinearMap.smul_apply, map_nsmul (fderiv ..), map_nsmul (fderiv ..), ← der,
    der_div (analyticAt_shift₂ int.mem.1 ..) (c.int.mem.1 _) θ0, der_shift int.mem.1] at key
  refine le_of_eq_of_le (congrArg _ ?_) (norm_add_le_of_le (norm_mul_le_of_le le_rfl key) (norm_mul_le_of_le le_rfl (int.le x hx)))
  have e : σ.1 a = -(π * herm c.H (inj X i (dir X σ)) x / (2 * π * Complex.I)) := by
    have := Complex.ofReal_ne_zero.2 Real.pi_ne_zero
    rw [← a1]; field_simp; simp
  have := (map_ne_zero X.ι).2 θ0
  have := (Nat.cast_ne_zero (R := ℂ_[p])).2 m0
  have := (Nat.cast_ne_zero (R := ℂ_[p])).2 N0
  generalize 2 * π * Complex.I = w at e ⊢
  simp only [normalizedValue_eq_shift_zero, nsmul_eq_mul, map_mul, map_natCast, e, Pi.div_apply, map_div₀, map_sub, map_pow, map_neg]
  field_simp; ring

theorem bounded (hL : tors L = X.M n) (c : Chart X.ι L) (c0 : 0 ∈ c.tube) (v) : ∃ C, ∀ θ, IsInt X.ι L c.H θ → ∀ x ∈ tors L,
    ‖X.ι (normalisedValue c.H (der v θ) x) + lam X c.H v x * X.ι (normalisedValue c.H θ x)‖ ≤ C := by
  classical
  choose C hC using fun b : n × X.Φ => bounded_dir X hL c c0 b.1 b.2
  refine ⟨∑ b, ‖X.ι (v b)‖ * C b, fun θ int x hx => le_of_eq_of_le (congrArg _ ?_) (norm_sum_le_of_le _ fun b _ => norm_mul_le_of_le le_rfl (hC b θ int x hx))⟩
  simp only [inj_dir, mul_add, Finset.sum_add_distrib, ← mul_assoc, ← Finset.sum_mul]
  refine congrArg₂ (· + · * _) ?_ ?_
  · conv_lhs => rw [← (Pi.basisFun ℂ _).sum_repr v]
    simp [normalisedValue, Finset.mul_sum, mul_left_comm]
  · simp only [lam, herm, single_dotProduct, one_mul]
    simp only [vecMul, mulVec, dotProduct, Finset.mul_sum, Finset.sum_mul, map_sum]
    refine Finset.sum_comm.trans (Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun a _ => ?_)
    by_cases h : c.H b a = 0
    · simp [h]
    · simp only [Ω_pol X hL c.pol h, map_mul, Pi.star_apply]; ring

theorem legendre (hL : tors L = X.M n) (c : Chart X.ι L) (v : n × X.Φ → ℂ) {ε : ℝ} (hε : 0 < ε) :
    ∃ L', tors L' = X.M n ∧ ∃ G, IsReg L' c.gen G ∧ ∀ x ∈ c.tube, ‖X.ι (der v c.θ x / c.θ x - G x) + lam X c.H v x‖ ≤ ε := by
  classical
  obtain ⟨c₀, e₀, t₀⟩ := X.exists_unit_two hL c.pol {0}
  obtain ⟨C, hC⟩ := bounded X hL c₀ (by simpa using t₀) v
  rw [e₀] at hC
  obtain ⟨q, q0, hq⟩ : ∃ q : ℕ, q ≠ 0 ∧ ‖X.ι (q / 2)‖ * C ≤ ε := by
    obtain ⟨r, hr⟩ := ((geom p (C / ‖X.ι 2‖)).eventually_le_const hε).exists
    exact ⟨p ^ r, NeZero.ne _, le_of_eq_of_le (by simp [norm_p]; ring) hr⟩
  have q0' := (Nat.cast_ne_zero (R := ℂ)).2 q0
  obtain ⟨M, hM⟩ : ∃ M : Matrix (n × X.Φ) (n × X.Φ) ℂ, ∀ z, M *ᵥ z = (q : ℂ)⁻¹ • z := ⟨(q : ℂ)⁻¹ • 1, by simp [smul_mulVec]⟩
  have qM : ∀ z, q • M *ᵥ z = z := fun z => by rw [hM, ← Nat.cast_smul_eq_nsmul ℂ, smul_inv_smul₀ q0']
  let L' := L.comap (M.mulVecLin.restrictScalars ℤ)
  have le : L' ≤ L := fun z hz => qM z ▸ nsmul_mem (show M *ᵥ z ∈ L from hz) q
  have tM : ∀ z ∈ tors L, M *ᵥ z ∈ tors L := fun z ⟨m, m0, h⟩ => ⟨m * q, mul_ne_zero m0 q0, by rwa [mul_smul, qM]⟩
  have tL : tors L' = tors L := (tors_mono le).antisymm fun z hz => (tM z hz).imp fun m h => ⟨h.1, show M *ᵥ _ ∈ L by rw [mulVec_smul]; exact h.2⟩
  have lat : IsLat L' := c.pol.lat.of_nsmul one_ne_zero (fun a h => nsmul_mem (le h) 1) fun _ h => tL.ge (mem_tors h)
  have pol := c.pol.nsmul two_ne_zero
  let d (θ : {θ // IsInt X.ι L (2 • c.H) θ}) := Chart.comap ⟨_, _, pol, θ.2⟩ M (fun a b e => by rw [← qM a, e, qM]) lat fun _ h => h
  have dH : ∀ θ, (d θ).H = (2 / q ^ 2 : ℂ) • c.H := fun θ => form_ext fun z w => (herm_pullbackHermitianForm ..).trans (by rw [herm_nsmul]; simp [hM]; ring)
  obtain ⟨m, s, g, hg, eq⟩ := X.nullstellensatz (tL.trans hL) (c.down lat le) d (fun z _ => by
    obtain ⟨θ, hθ, ne⟩ := pol.exists_ne_zero (M *ᵥ z)
    obtain ⟨r, y, b, h1, -, h2⟩ := X.exists_basis hL pol
    rw [h2 θ hθ, Finset.sum_apply] at ne
    obtain ⟨i, -, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero ne
    exact mem_iUnion.2 ⟨⟨_, (h1 i).2⟩, right_ne_zero_of_mul hi⟩) fun z hz => by
    obtain ⟨y, hy⟩ := hL.le (tM z (tL.le hz.1))
    obtain ⟨c₁, e, t⟩ := X.exists_unit_two hL c.pol {y}
    have := (t y (by simp)).2
    rw [hy, e, ← normalizedValue_comp_mulVec] at this
    exact mem_iUnion.2 ⟨⟨c₁.θ, e ▸ c₁.int⟩, hz.1, this⟩
  let W := ∑ i ∈ s, g i * ((2 / q ^ 2 : ℂ) • (der v c.θ * (d i).θ) - c.θ * der v (d i).θ)
  have hW : W ∈ theta L' ((m + 1) • c.H) := sum_mem fun i _ => by
    have := mul_mem_theta (hg i).mem (wronskian (theta_anti le c.int.mem) (dH i ▸ (d i).int.mem) v)
    rwa [dH, sub_add_add_cancel, show (c.down lat le).H = c.H from rfl, ← succ_nsmul] at this
  refine ⟨L', tL.trans hL, (q ^ 2 / 2 : ℂ) • W / c.θ ^ (m + 1), ⟨_, (c.pol.mono lat le).nsmul m.succ_ne_zero, _, theta_anti le (c.int.pow _).mem, _,
    Submodule.smul_mem _ _ hW, fun z hz => ⟨pow_ne_zero (m + 1) hz, rfl⟩⟩, fun x hx => ?_⟩
  have θ0 : c.θ x ≠ 0 := c.tube_subset_gen hx
  obtain ⟨w, w1, w2⟩ : ∃ w : _ → ℂ, (∀ i, ‖X.ι (w i)‖ ≤ 1) ∧ ∀ i ψ, w i * normalisedValue (2 • c.H) ψ (M *ᵥ x) = g i x * ψ (M *ᵥ x) / c.θ x ^ m :=
    ⟨fun i => normalisedValue (m • c.H - pullbackHermitianForm M (2 • c.H)) (g i) x / normalisedValue c.H c.θ x ^ m, fun i => by
      rw [map_div₀, norm_div, map_pow, norm_pow, hx.2, one_pow, div_one]; exact (hg i).le x (tL.ge hx.1), fun i ψ => by
      rw [← normalizedValue_comp_mulVec, div_mul_eq_mul_div, ← normalisedValue_mul, sub_add_cancel, ← normalisedValue_pow, normalizedValue_div]; rfl⟩
  have e1 : ∑ i ∈ s, w i * normalisedValue (2 • c.H) i.1 (M *ᵥ x) = 1 := by
    simp only [w2, ← Finset.sum_div]
    exact (div_eq_one_iff_eq (pow_ne_zero m θ0)).2 ((congrFun eq x).trans (Finset.sum_apply ..)).symm
  have e2 : der v c.θ x / c.θ x - ((q ^ 2 / 2 : ℂ) • W / c.θ ^ (m + 1)) x = ∑ i ∈ s, q / 2 * (w i * normalisedValue (2 • c.H) (der v i.1) (M *ᵥ x)) := by
    rw [← mul_one (_ / c.θ x), ← e1]
    simp only [W, w2, Pi.div_apply, Pi.smul_apply, Finset.sum_apply, smul_eq_mul, Finset.mul_sum, Finset.sum_div, ← Finset.sum_sub_distrib,
      Pi.mul_apply, Pi.sub_apply, Pi.pow_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [show der v (d i).θ x = (q : ℂ)⁻¹ * der v i.1 (M *ᵥ x) from (der_comp M.mulVecLin (i.2.mem.1 _)).trans (by simp [hM v]),
      show (d i).θ x = i.1 (M *ᵥ x) from rfl]
    field_simp; ring
  have e3 : lam X c.H v x = X.ι (q / 2) * lam X (2 • c.H) v (M *ᵥ x) * X.ι 1 := by
    rw [map_one, mul_one, lam, lam, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [mul_left_comm, ← map_mul, two_nsmul, vecMul_add, hM]
    congr 2; simp; field_simp; ring
  rw [e2, e3, ← e1, map_sum, map_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg hε.le fun i _ => le_of_eq_of_le (congrArg _ ?_)
    ((norm_mul_le_of_le (w1 i) ((norm_mul_le_of_le le_rfl (hC _ i.2 _ (tM x hx.1))).trans hq)).trans_eq (one_mul _))
  simp only [map_mul]; ring

end ArtinSoluble.Z.K.WeilPairingLegendre
