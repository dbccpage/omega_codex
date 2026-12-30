import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Families.Hypotheses.ValueLaws
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.BoundaryVectors.UniversalSite
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.LocalModel.ModelCoordinates
noncomputable section
namespace ArtinSoluble.L.Fam.Scal
open Filter Topology Loc
set_option linter.unusedSectionVars false
variable {p : ℕ} [hp : Fact p.Prime] {B : Base p} {W : Basic} (V : Values B W) {K : PField p} [FiniteDimensional ℚ_[p] K] [HasQuad K]

def u0 (t : Bool) (ϰ : Chars Kˣ ℂ_[p]) (n : ℕ) (χ : Chars Kˣ ℂ_[p]) : ℂ_[p] :=
  V.u K t ϰ n χ / ((ϰ * χ ^ W.N) (Values.pUnit K) : ℂ_[p]) ^ (n / 2)

variable (p W) in
def pf (n : ℕ) (k : ℤ) : ℂ_[p] := ∏ w ∈ W.weights, (p : ℂ_[p]) ^ (n / 2 * (2 * (w + k) - 1).toNat)

theorem weight_le {w} (h : w ∈ W.weights) : -W.top ≤ w ∧ w ≤ W.top := by
  obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 h
  have : (j : ℕ) ≤ 2 * W.b := Nat.le_of_lt_succ j.2
  have := Nat.mul_le_mul_right W.κ this
  rw [mul_assoc] at this
  rw [Basic.wt, Basic.top, ← Nat.cast_mul]; omega

theorem placeFactor_eq_one_of_le_neg_top (n : ℕ) {k : ℤ} (h : k ≤ -W.top) : pf p W n k = 1 :=
  Finset.prod_eq_one fun w m => by rw [Int.toNat_of_nonpos (by have := weight_le m; omega)]; simp

variable (K) in
def sg : ℤˣ →* Kˣ := Units.map (Int.castRingHom K).toMonoidHom

structure Good (ϰ : Chars Kˣ ℂ_[p]) (n : ℕ) (η : ℤ_[p]) (χ : Chars Kˣ ℂ_[p]) : Prop where
  ne : ∀ t, (∀ σ, side σ = t → W.top < integerWeights χ σ) → u0 V t ϰ n χ ≠ 0
  lim : (∀ σ, W.top < integerWeights χ σ) → ∀ t (ψ : ℕ → Chars Kˣ ℂ_[p]), (∀ i, IsAlg (ψ i) ∧ ∀ σ, side σ = t → integerWeights (ψ i) σ = integerWeights χ σ) →
    (∀ z, Tendsto (fun i => (ψ i z : ℂ_[p])) atTop (𝓝 (χ z))) → Tendsto (fun i => u0 V t ϰ n (ψ i)) atTop (𝓝 (u0 V t ϰ n χ))
  prod : (∀ σ, W.top < integerWeights χ σ) → ∀ ε : ℤˣ, η = (ε : ℤ) → (∏ σ, pf p W n (integerWeights χ σ)) * (u0 V true ϰ n χ * u0 V false ϰ n χ) =
    ↑(V.z.e (.ofAdd ((ε * Module.finrank ℚ_[p] K : ℤ) / (p : ℚ_[p]) ^ n)) ^ W.N /
      (ϰ (sg K ε) * (χ (sg K ε) / algHom (integerWeights χ) (sg K ε)) ^ W.N))

variable {V}

theorem u0_congr (h : V.IsNormalisedByLocalModel) (t ϰ n) {χ χ' : Chars Kˣ ℂ_[p]} (e : ∀ z : Kˣ, ‖(z : K)‖ = 1 → χ z = χ' z) : u0 V t ϰ n χ = u0 V t ϰ n χ' := by
  obtain ⟨𝔈, 𝒱, -, -, h⟩ := h
  obtain ⟨F, ⟨u, s, _, _, _⟩, -, q⟩ := h K
  simp only [u0, q, mul_div_cancel_right₀ _ (pow_ne_zero _ (Units.ne_zero (M₀ := ℂ_[p]) _))]
  exact s.congr _ _ _ _ _ e

theorem smoothPart_apply₂ (χ : Chars Kˣ ℂ_[p]) (u) : sm χ u = χ u / algHom (integerWeights χ) u := (div_eq_mul_inv (χ u) (algHom (integerWeights χ) u)).symm

theorem far_mul {𝔈 : Curve p} {ν : Chars Kˣ ℂ_[p]} (f : IsOfFinOrder ν) (pro : ∀ u : Kˣ, ‖u.1‖ = 1 → ‖(ν u : ℂ_[p]) - 1‖ < 1)
    {P : Vec.Pt K → Prop} (h : ∀ᶠ x in Vec.far 𝔈 K, P x) :
    ∀ᶠ x in Vec.far 𝔈 K, P ⟨x.n, x.η, ν * x.χ⟩ := by
  have w := wt_of_finOrder (p := p) ν f
  obtain ⟨a, z⟩ := isAlg_of_wt (χ := ν) (k := 0) (by simpa using w)
  obtain ⟨r, r0, hr⟩ := (Units.isEmbedding_val₀.basis_nhds (x := (1 : Kˣ)) Metric.nhds_basis_ball).eventually_iff.1 ((wt_eq_zero_iff ν).1 w)
  have p1 : (p : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by exact_mod_cast hp.out.one_lt)
  obtain ⟨i, hi⟩ := exists_pow_lt_of_lt_one r0 p1
  rw [Vec.eventually_far] at h ⊢
  refine fun j => (h (i + j)).imp fun n h x l k => h _ l ⟨k.even, (a.mul k.isAlg).1, fun u m => ?_, fun u m =>
    have l := max_lt (pro u m) (k.pro u m)
    lt_of_le_of_lt ((Pow.nearOne ℂ_[p] (by positivity) l).mul_mem (x := ν u) (y := x.χ u) (by simp) (by simp)) l⟩
  have le : ∀ a ≤ i + j + 1, ‖(u : K) - 1‖ ≤ (p : ℝ)⁻¹ ^ a := fun a h => m.trans (pow_le_pow_of_le_one (by positivity) p1.le h)
  dsimp only
  rw [← k.sm_eq u (le _ (by omega)), smoothPart_apply₂, smoothPart_apply₂, (a.mul k.isAlg).2, z, zero_add, ContinuousMonoidHom.mul_apply,
    @hr u (mem_ball_iff_norm.2 ((le i (by omega)).trans_lt hi)), one_mul]

theorem eventually_good (h : V.IsNormalisedByLocalModel) {ϰ : Chars Kˣ ℂ_[p]} (f : IsOfFinOrder ϰ) :
    ∃ 𝔈 : Curve p, (∀ x, Vec.ex 𝔈 x = V.z.e (.ofAdd x)) ∧ ∀ᶠ x in Vec.far 𝔈 K, Good V ϰ x.n x.η x.χ := by
  obtain ⟨𝔈, 𝒱, ex, size, h⟩ := h
  obtain ⟨F, ⟨u, s, _, _, _⟩, pos, q⟩ := h K
  obtain ⟨κ, hκ, q⟩ : ∃ κ : (Z2 p)ˣ →* ℂ_[p]ˣ, (∀ z, κ z = ϰ (Units.map (Vec.ofUnramifiedQuadraticIntegers F).toMonoidHom z)) ∧ ∀ t n χ, u0 V t ϰ n χ = u t κ n χ :=
    ⟨ϰ.toMonoidHom.comp (Units.map (Vec.ofUnramifiedQuadraticIntegers F).toMonoidHom), fun _ => rfl, fun t n χ => div_eq_of_eq_mul (pow_ne_zero _ (Units.ne_zero _)) (q t ϰ n χ)⟩
  have f : IsOfFinOrder κ := isOfFinOrder_iff_pow_eq_one.2 (f.exists_pow_eq_one.imp fun n e => ⟨e.1, MonoidHom.ext fun z => by
    rw [MonoidHom.pow_apply, hκ, ← ContinuousMonoidHom.pow_apply, e.2]; rfl⟩)
  refine ⟨𝔈, ex, ?_⟩
  filter_upwards [eventually_all.2 fun t => s.ne_zero t κ f, eventually_all.2 fun t => s.tendsto t κ f, s.product κ f,
    (Vec.eventually_far (P := fun x => Even x.n ∧ IsAlg x.χ)).2 fun _ => ⟨0, fun _ _ k => ⟨k.1, k.2⟩⟩] with x ne lim pr ⟨ev, al⟩
  refine ⟨fun t k => q t _ _ ▸ ne t (pos t _ al k), fun k t ψ a l => ?_, fun k ε e => ?_⟩
  · simp only [q]; exact lim t (pos t _ al fun σ _ => k σ) ℕ atTop ψ (.of_forall a) fun z _ => l z
  have sgn : Units.map (Vec.ofUnramifiedQuadraticIntegers F).toMonoidHom x.η₂ = sg K ε :=
    Units.ext (show Vec.ofUnramifiedQuadraticIntegers F (Vec.toUnramifiedQuadraticIntegers x.η.1) = (ε : ℤ) by rw [e, map_intCast, map_intCast])
  have pw : (p : ℂ_[p]) ^ (x.n * Vec.size 𝒱 x.χ) = ∏ σ, pf p W x.n (integerWeights x.χ σ) := by
    have d : (2 : ℤ) ∣ ∑ σ : Emb p K, 𝒱.doubledWeightSize (integerWeights x.χ σ) := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).1 (by
      simp [size, F.finrank_eq, show (2 : ZMod 2) = 0 from rfl])
    simp only [pf, Finset.prod_pow_eq_pow_sum, ← Finset.mul_sum]
    rw [← zpow_natCast, show (x.n : ℤ) = (x.n / 2 : ℕ) * 2 by have := ev.two_dvd; omega, mul_assoc, Vec.size, Int.mul_ediv_cancel' d, Nat.cast_mul]
    simp only [size, Nat.cast_sum]
    exact congrArg _ (congrArg _ (Finset.sum_congr rfl fun σ _ => Finset.sum_congr rfl fun w m => by have := weight_le m; have := k σ; omega))
  have := pr fun t => pos t _ al fun σ _ => k σ
  rw [pw, hκ, Vec.gauss, sgn, ex, e, smoothPart_apply₂, ← q, ← q, ofAdd_neg, map_inv, PadicInt.coe_intCast] at this
  rw [Int.cast_mul, Int.cast_natCast]
  refine (?_ : ∀ (a b : ℂ_[p]) (c d e : ℂ_[p]ˣ), a * (c.1 * (d⁻¹.1 * e.1) ^ W.N) * b = 1 → b * a = (d ^ W.N / (c * e ^ W.N)).1) _ _ _ _ _ this
  intro a b c d e h
  rw [mul_right_comm] at h
  rw [mul_comm, eq_inv_of_mul_eq_one_left h]; simp [mul_pow]; ring

end ArtinSoluble.L.Fam.Scal
