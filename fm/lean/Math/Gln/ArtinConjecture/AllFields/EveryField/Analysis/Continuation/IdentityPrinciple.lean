import Gln.ArtinConjecture.AllFields.EveryField.Analysis.Runge.Main
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.BoundaryRingTheorems
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.BoundaryVectors.PrincipalUnitsSite
noncomputable section
namespace ArtinAllFields.EF.An
open ArtinSoluble ArtinSoluble.L ArtinSoluble.L.Loc Filter Topology
variable {p : ℕ} [Fact p.Prime] {K : PField p} [FiniteDimensional ℚ_[p] K] {G H C V A : Type} [CommGroup G] [TopologicalSpace G] [CommGroup H] [TopologicalSpace H]
  [NormedField C] [NormedAddCommGroup V] [NormedSpace C V] [NormedCommRing A] [NormedAlgebra C A] {X Y : Set (Chars G C)} {f g : Chars G C → V}

theorem HolOn.of_hol (h : Chars.Hol f) : HolOn X f := fun U _ => h U
theorem HolOn.mono (h : HolOn X f) (e : Y ⊆ X) : HolOn Y f := fun U k => h U (k.trans e)
theorem HolOn.add (h : HolOn X f) (k : HolOn X g) : HolOn X fun χ => f χ + g χ := fun U e a => (h U e a).add (k U e a)
theorem HolOn.sub (h : HolOn X f) (k : HolOn X g) : HolOn X fun χ => f χ - g χ := fun U e a => (h U e a).sub (k U e a)
theorem HolOn.mul {f g : Chars G C → A} (h : HolOn X f) (k : HolOn X g) : HolOn X fun χ => f χ * g χ := fun U e a => (h U e a).mul a (k U e a)
theorem HolOn.affine (h : HolOn X f) (χ₀ : Chars G C) (φ : G →ₜ* H) : HolOn {χ : Chars H C | χ₀ * χ.comp φ ∈ X} fun χ => f (χ₀ * χ.comp φ) :=
  fun _ e a => (h _ (Set.image_subset_iff.2 e) (a.affine χ₀ φ)).affine a χ₀ φ fun χ m => ⟨χ, m, rfl⟩

variable [NormedAlgebra (PadicAlgCl p) C] [CompleteSpace C] [CompleteSpace V] [IsUltrametricDist V] [IsFiniteZpModule p G]
  {π : Kˣ →ₜ* G} {T : Finset (Emb p K)} {m : Emb p K → ℤ} {χ₁ : Chars G C}

variable (p) in
include p in
theorem expChar_apply {d : G → C} (hc : Continuous d) (hd : ∀ a b, d (a * b) = d a + d b) (h : ∀ a, ‖d a‖ ≤ (p : ℝ)⁻¹ ^ 2) (a) :
    (expChar d a : C) = NormedSpace.exp (d a) := by
  have : NormedAlgebra ℚ_[p] C := .restrictScalars ℚ_[p] (PadicAlgCl p) C
  have : IsUltrametricDist C := .of_normedAlgebra ℚ_[p]
  simpa using (Runge.exp_spec (p := p) hc hd (x := 1)
    (fun g => by rw [one_mul]; exact (h g).trans_lt (pow_lt_self_of_lt_one₀ (Pow.inv_p_pos p) (Pow.inv_p_lt p) one_lt_two)) a).2.2

variable (p) in
include p in
theorem HolOn.series (h : HolOn X f) {d : G → C} (hc : Continuous d) (hd : ∀ a b, d (a * b) = d a + d b) (k : ∀ᶠ x : C in 𝓝 0, χ₁ * expChar (x • d) ∈ X) :
    ∃ a : ℕ → V, ∀ᶠ x : C in 𝓝 0, HasSum (fun n => x ^ n • a n) (f (χ₁ * expChar (x • d))) := by
  have : NormedAlgebra ℚ_[p] C := .restrictScalars ℚ_[p] (PadicAlgCl p) C
  have : IsUltrametricDist C := .of_normedAlgebra ℚ_[p]
  exact Runge.series (h.affine χ₁ (.id G)) hc hd k

def Cone (π : Kˣ →ₜ* G) (T : Finset (Emb p K)) (ε : ℝ) (n : ℕ) (ν : Chars G C) : Prop := ν ∈ Chars.ball C .univ ε ∧
  ∃ k : Emb p K → ℕ, (∀ σ, n ≤ k σ) ∧ ∀ u : Kˣ, ‖(u : K)‖ = 1 → (ν (π u) : C) = ∏ σ ∈ Tᶜ, embIn C σ u ^ k σ

variable [IsMulTorsionFree G]

theorem runge (hπ : Faithful π) (hT : T ≠ .univ) {r₀ : ℝ} (h0 : r₀ < 1) : ∃ r < 1, r₀ ≤ r ∧ ∀ (m) (f : Chars G C → V),
    Chars.Approx (hyp C π T m ∩ Chars.ball C .univ r) f → ∀ χ₁ ∈ hyp C π T m ∩ Chars.ball C .univ r₀, ∀ ε > 0, ∀ n,
    (∀ ν, Cone π T ε n ν → f (χ₁ * ν) = 0) → ∀ χ ∈ hyp C π T m ∩ Chars.ball C .univ r₀, f χ = 0 := by
  have : NormedAlgebra ℚ_[p] C := .restrictScalars ℚ_[p] (PadicAlgCl p) C
  have : IsUltrametricDist C := .of_normedAlgebra ℚ_[p]
  obtain ⟨r₁, le, h1⟩ := exists_between (max_lt h0 one_pos)
  rw [max_lt_iff] at le
  obtain ⟨r, lt, le', H⟩ := Runge.runge_zero C V hπ hT h1
  refine ⟨r, lt, le.1.le.trans le', fun m f h χ₁ m₁ ε e n z χ hχ => ?_⟩
  obtain ⟨δ, d0, d1, d2⟩ : ∃ δ > 0, δ ≤ ε ∧ δ ≤ r₁ := ⟨_, lt_min e le.2, inf_le_left, inf_le_right⟩
  obtain ⟨ν, b, a⟩ : ∃ ν ∈ Chars.ball C .univ δ, Runge.Alg π Tᶜ n ν := by
    obtain ⟨c, -, h⟩ := ((Runge.nonempty_frame C hπ).some.gen Tᶜ fun _ => n).alg C (k := fun _ => n) (fun _ => le_rfl) d0
    exact ⟨_, h.exists.choose_spec⟩
  have w := Runge.hyp_shift m₁.1 a.hyp
  have bl := Chars.mul_mem_ball h1 (Chars.ball_mono le.1.le m₁.2) (Chars.ball_mono d2 b)
  simpa only [mul_div_cancel] using H (fun ψ => f (χ₁ * ν * ψ)) (h.affine ((Chars.affinoid_ball lt).mono Set.inter_subset_right) (χ₁ * ν) (.id G)
      fun ψ k => ⟨Runge.hyp_shift w k.1, Chars.mul_mem_ball lt (Chars.ball_mono le' bl) k.2⟩) δ d0 (d2.trans le')
    (fun ψ b' a' => by rw [mul_assoc]; exact z _ ⟨Chars.ball_mono d1 (Chars.mul_mem_ball (d2.trans_lt h1) b b'), a.mul a'⟩)
    (χ / (χ₁ * ν)) ⟨Runge.hyp_div hχ.1 w, Chars.div_mem_ball h1 (Chars.ball_mono le.1.le hχ.2) bl⟩

theorem HolOn.eq_zero (h : HolOn (hyp C π T m) f) (hπ : Faithful π) (hT : T ≠ .univ) (h1 : χ₁ ∈ hyp C π T m) {ε : ℝ} (hε : 0 < ε) {n}
    (k : ∀ ν, Cone π T ε n ν → f (χ₁ * ν) = 0) : ∀ χ ∈ hyp C π T m, f χ = 0 := by
  have : NormedAlgebra ℚ_[p] C := .restrictScalars ℚ_[p] (PadicAlgCl p) C
  have : IsUltrametricDist C := .of_normedAlgebra ℚ_[p]
  intro χ hχ
  obtain ⟨r₀, -, h0, le⟩ := ((Chars.Affinoid.singleton χ₁).union (.singleton χ)).subset_ball
  obtain ⟨r, lt, -, H⟩ := runge (C := C) (V := V) hπ hT h0
  exact H m f (h _ Set.inter_subset_left ((Chars.affinoid_ball lt).mono Set.inter_subset_right)) χ₁ ⟨h1, le (.inl rfl)⟩ ε hε n k χ ⟨hχ, le (.inr rfl)⟩

theorem HolOn.cancel {u : Chars G C → C} (h : HolOn (hyp C π T m) f) (hu : HolOn (hyp C π T m) u) (hπ : Faithful π) (hT : T ≠ .univ)
    (h1 : χ₁ ∈ hyp C π T m) (ne : u χ₁ ≠ 0) (k : ∀ χ ∈ hyp C π T m, u χ • f χ = 0) : ∀ χ ∈ hyp C π T m, f χ = 0 := by
  have : NormedAlgebra ℚ_[p] C := .restrictScalars ℚ_[p] (PadicAlgCl p) C
  have : IsUltrametricDist C := .of_normedAlgebra ℚ_[p]
  by_contra no
  have (ε : ℝ) (e : 0 < ε) := mt (h.eq_zero (n := 0) hπ hT h1 e) no
  push Not at this
  choose! ν c z using this
  have w (ε e) := Runge.hyp_shift h1 (Runge.Alg.hyp (c ε e).2)
  obtain ⟨r, r0, lt, b⟩ := Chars.exists_ball χ₁
  refine ne (tendsto_nhds_unique (l := 𝓝[>] (0 : ℝ))
    ((hu _ Set.inter_subset_left ((Chars.affinoid_ball lt).mono Set.inter_subset_right)).tendsto (χ := (χ₁ * ν ·)) ?_ ⟨h1, b⟩ fun g => ?_)
    (tendsto_nhds_of_eventually_eq (eventually_nhdsWithin_of_forall fun ε e => (smul_eq_zero.1 (k _ (w ε e))).resolve_right (z ε e))))
  · filter_upwards [Ioc_mem_nhdsGT r0] with ε e using ⟨w ε e.1, Chars.mul_mem_ball lt b (Chars.ball_mono e.2 (c ε e.1).1)⟩
  have : Tendsto (fun ε => (ν ε g : C)) (𝓝[>] 0) (𝓝 1) := tendsto_iff_norm_sub_tendsto_zero.2 <|
    squeeze_zero' (by simp) (eventually_nhdsWithin_of_forall fun ε e => (c ε e).1 g trivial) (tendsto_id.mono_left nhdsWithin_le_nhds)
  simpa using this.const_mul (χ₁ g : C)

variable [NormedAlgebra ℂ_[p] C] [IsScalarTower (PadicAlgCl p) ℂ_[p] C] {E : Edge p G} {S : Vec.Site K E} {𝔈 : Curve p} {s : Bool} {b : ℤ}

theorem IsAlone.exists_far (hS : IsAlone S) {Q : Vec.Pt K × Chars G C → Prop} (h : ∀ᶠ y in farOn C 𝔈 S s b, Q y) {r : ℝ} (hr : r < 1) :
    ∀ᶠ n in atTop, Even n → ∃ ξ : Chars G C, IsOfFinOrder ξ ∧
      (∀ u : Kˣ, ‖(u : K)‖ = 1 → (ξ (S.π u) : C) = algebraMap _ C (Vec.ex 𝔈 (Vec.logNorm (u : K) / (p : ℚ_[p]) ^ n))) ∧
      ∀ m, (∀ σ ∈ cmType K s, b ≤ m σ) → ∀ δ ∈ hyp C S.π .univ m ∩ Chars.ball C E.D r,
        ∃ χ, IsAlg χ ∧ integerWeights χ = m ∧ S.Lifts (ξ * δ) χ ∧ Q (⟨n, 1, χ⟩, ξ * δ) := by
  have : NormedAlgebra ℚ_[p] C := .restrictScalars ℚ_[p] (PadicAlgCl p) C
  have : IsUltrametricDist C := .of_normedAlgebra ℚ_[p]
  filter_upwards [Runge.exists_theta hS (eventually_inf_principal.1 h) hr] with n H ev
  obtain ⟨ξ, f, e, H⟩ := H ev
  refine ⟨ξ, f, e, fun m le δ k => ?_⟩
  obtain ⟨χ, a, w, l⟩ := Runge.exists_lifts hS (Runge.hyp_mul (Runge.hyp_fin ξ f) k.1)
  obtain rfl := w.trans (zero_add m)
  exact ⟨χ, a, rfl, l, H δ k.2 χ a l ⟨rfl, le⟩⟩

theorem HolOn.eq_zero_far (h : HolOn (hyp C S.π T m) f) (hS : IsAlone S) (hT : T ≠ .univ) (hb : ∀ σ ∈ cmType K s, b ≤ m σ)
    (k : ∀ᶠ y in farOn C 𝔈 S s b, y.2 ∈ hyp C S.π T m → f y.2 = 0) : ∀ χ ∈ hyp C S.π T m, f χ = 0 := by
  have : NormedAlgebra ℚ_[p] C := .restrictScalars ℚ_[p] (PadicAlgCl p) C
  have : IsUltrametricDist C := .of_normedAlgebra ℚ_[p]
  obtain ⟨η, w⟩ := Runge.exists_hyp C m hS.inj
  generalize Runge.up C η = δ at w
  obtain ⟨r, r0, lt, bl⟩ := Chars.exists_ball δ
  obtain ⟨n, ξ, fin, -, H⟩ := (Nat.frequently_even.mp (hS.exists_far k lt)).exists
  have h1 : ξ * δ ∈ hyp C S.π T m := by rw [mul_comm]; exact Runge.hyp_shift (fun σ _ => w σ (Finset.mem_univ _)) (Runge.hyp_fin ξ fin)
  refine h.eq_zero (n := 0) hS.inj hT h1 r0 fun ν ⟨c, j, _, e⟩ => ?_
  have wν := Runge.hyp_of_pow e
  obtain ⟨χ, -, -, -, z⟩ := (H _ · (δ * ν) ⟨Runge.hyp_mul w wν, Chars.ball_anti (Set.subset_univ _) (Chars.mul_mem_ball lt bl c)⟩)
    fun σ s => le_add_of_le_of_nonneg (hb σ s) (by dsimp only; positivity)
  rw [← mul_assoc] at z
  exact z (Runge.hyp_shift h1 (Runge.hyp_compl wν))

end ArtinAllFields.EF.An
