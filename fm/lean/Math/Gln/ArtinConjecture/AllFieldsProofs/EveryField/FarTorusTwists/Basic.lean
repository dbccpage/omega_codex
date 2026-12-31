import Gln.ArtinConjecture.AllFields.EveryField.Companions.LocalTorus
import Gln.ArtinConjecture.AllFields.EveryField.Analysis.Continuation.IdentityPrinciple
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Multivectors.Boundary.AnalyticCoordinates
noncomputable section
set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option maxHeartbeats 800000
open scoped Classical
namespace ArtinAllFieldsProofs.LocalTorusFarTwists
open ArtinSoluble ArtinSoluble.L Filter Topology ArtinAllFields.EF ArtinAllFields.EF.An
open ArtinSoluble.P (padicLogarithm)

section Real
open ArtinAllFields.EF.An.Runge
variable {p : ℕ} [Fact p.Prime] {K : PField p} [FiniteDimensional ℚ_[p] K] {G C V : Type} [CommGroup G] [TopologicalSpace G] [IsFiniteZpModule p G] [IsMulTorsionFree G]
  [NormedField C] [NormedAlgebra (PadicAlgCl p) C] [NormedAlgebra ℚ_[p] C] [IsUltrametricDist C] [CompleteSpace C]
  [NormedAlgebra ℂ_[p] C] [IsScalarTower (PadicAlgCl p) ℂ_[p] C]
  [NormedAddCommGroup V] [NormedSpace C V] [IsUltrametricDist V] {π : Kˣ →ₜ* G} {T : Finset (Emb p K)}
attribute [local instance] Vec.CoefficientExtension₂.ultra

theorem exp_range (y : ℂ_[p]) : NormedSpace.exp (algebraMap ℂ_[p] C y) ∈ Set.range (algebraMap ℂ_[p] C) := by
  have cl : IsClosed (Set.range (algebraMap ℂ_[p] C)) :=
    (AddMonoidHomClass.isometry_of_norm (algebraMap ℂ_[p] C) (_root_.norm_algebraMap' C)).isClosedEmbedding.isClosed_range
  have := Algebra.charZero_of_charZero ℚ_[p] C
  rw [NormedSpace.exp_eq_tsum_div]
  by_cases hs : Summable fun n : ℕ => algebraMap ℂ_[p] C y ^ n / (Nat.factorial n : C)
  · exact cl.mem_of_tendsto hs.hasSum (Eventually.of_forall fun s => ⟨∑ n ∈ s, y ^ n / (Nat.factorial n : ℂ_[p]), by simp⟩)
  · exact ⟨0, (map_zero _).trans (tsum_eq_zero_of_not_summable hs).symm⟩

theorem runge_real (hπ : Faithful π) (hT : T ≠ .univ) {r₀ : ℝ} (h0 : r₀ < 1) : ∃ r < 1, r₀ ≤ r ∧ ∀ f : Chars G C → V, Chars.Approx (Runge.cut (An.hyp C π T 0) r) f →
    ∀ ε > 0, ε ≤ r → (∀ ν ∈ Chars.ball C .univ ε, Runge.Alg π Tᶜ 0 ν → (∀ g, (ν g : C) ∈ Set.range (algebraMap ℂ_[p] C)) → f ν = 0) →
      ∀ χ ∈ Runge.cut (An.hyp C π T 0) r₀, f χ = 0 := by
  obtain ⟨I, l, gen, H⟩ := gen_lims C hπ hT h0
  obtain ⟨r, H, le, lt⟩ := (H.and (Ico_mem_nhdsLT h0)).exists
  refine ⟨r, lt, le, fun f h ε e0 e1 z χ m => ?_⟩
  have o : 1 ∈ Runge.cut (An.hyp C π T 0) r := ⟨hyp_fin _ .one, Chars.one_mem_ball (e0.le.trans e1)⟩
  let R : Subfield C := (algebraMap ℂ_[p] C).fieldRange
  let N : Submonoid (Chars G C) := ⟨⟨{ν | ν ∈ Chars.ball C .univ ε ∧ Runge.Alg π Tᶜ 0 ν ∧ ∀ g, (ν g : C) ∈ R},
    fun a b => ⟨Chars.mul_mem_ball (e1.trans_lt lt) a.1 b.1, a.2.1.mul b.2.1, fun g => by simpa using R.mul_mem (a.2.2 g) (b.2.2 g)⟩⟩,
    Chars.one_mem_ball e0.le, ⟨0, by simp⟩, fun g => by simp⟩
  suffices k : ∀ i, (fun g => algebraMap (PadicAlgCl p) C (l i g)) ∈ lims p (Runge.cut (An.hyp C π T 0) r) (N.map fn) from
    zero_of_lims (p := p) (Y := ⟨⟨Runge.cut (An.hyp C π T 0) r, fun a b => ⟨hyp_shift a.1 b.1, Chars.mul_mem_ball lt a.2 b.2⟩⟩, o⟩) (N := N) h
      ((Chars.affinoid_ball lt).mono fun _ h => h.2) (fun ν h => ⟨h.2.1.hyp, Chars.ball_mono e1 h.1⟩) (fun ν h => z ν h.1 h.2.1 h.2.2) ⟨m.1, Chars.ball_mono le m.2⟩
      (clo_le_clo_of_le (adjoin_le (const_lims o) (Set.range_subset_iff.2 k)) (H χ m))
  intro i
  obtain ⟨k, g⟩ := gen i
  have := Algebra.charZero_of_charZero ℚ_[p] C
  obtain ⟨M, M0, hM⟩ := exists_exponent K C
  have c0 : (M : C) ≠ 0 := Nat.cast_ne_zero.2 M0
  have hc := ((continuous_algebraMap _ C).comp' g.cont).const_mul (M : C)
  have ha : ∀ a b, (M : C) * algebraMap (PadicAlgCl p) C (l i (a * b)) =
      M * algebraMap _ C (l i a) + M * algebraMap _ C (l i b) := by simp [g.add, mul_add]
  have ev : ∀ᶠ j : ℕ in atTop, fn (expChar ((p : C) ^ j • fun x => (M : C) * algebraMap (PadicAlgCl p) C (l i x))) ∈ N.map fn := by
    filter_upwards [(tendsto_p p C).eventually (ev_exp hc ha e0), (tendsto_p p C).eventually (ev_small hc (Pow.inv_p_pos p))] with j ⟨a, b⟩ s
    refine ⟨_, ⟨a, ⟨fun σ => M * (p ^ j * k σ), fun σ => Nat.zero_le _, fun u m => hM _ _ _ _ m (b _).1 ?_⟩, fun x => ?_⟩, rfl⟩
    · simp only [(b _).2, g.unit u m, map_sum, Finset.mul_sum, map_mul, Int.cast_natCast, map_natCast]
      exact Finset.sum_congr rfl fun _ _ => by rw [Nat.cast_mul, Nat.cast_pow]; ring
    · rw [(exp_spec hc ha s x).2.2]
      obtain ⟨y, hy⟩ := exp_range (C := C) ((p : ℂ_[p]) ^ j * ((M : ℂ_[p]) * algebraMap (PadicAlgCl p) ℂ_[p] (l i x)))
      exact ⟨y, hy.trans (by simp [← IsScalarTower.algebraMap_apply])⟩
  rw [← inv_smul_smul₀ c0 fun x => algebraMap (PadicAlgCl p) C (l i x)]
  exact smul_lims o _ (log_lims o hc ha ((ev_exp hc ha (e0.trans_le e1)).mono fun x h =>
    ⟨g.hyp fun g => (h.2 g).2.trans (mul_assoc _ _ _).symm, h.1⟩) ev)

end Real

section Zero
variable {p : ℕ} [Fact p.Prime] {K : PField p} [FiniteDimensional ℚ_[p] K] {G C V : Type} [CommGroup G] [TopologicalSpace G] [IsFiniteZpModule p G] [IsMulTorsionFree G]
  [NormedField C] [NormedAlgebra (PadicAlgCl p) C] [CompleteSpace C]
  [NormedAlgebra ℂ_[p] C] [IsScalarTower (PadicAlgCl p) ℂ_[p] C]
  [NormedAddCommGroup V] [NormedSpace C V] [CompleteSpace V] [IsUltrametricDist V] {π : Kˣ →ₜ* G} {T : Finset (Emb p K)} {m : Emb p K → ℤ} {f : Chars G C → V}

theorem eq_zero_real (h : HolOn (An.hyp C π T m) f) (hπ : Faithful π) (hT : T ≠ .univ) {χ₁ : Chars G C} (h1 : χ₁ ∈ An.hyp C π T m) {ε : ℝ} (hε : 0 < ε)
    (k : ∀ ν ∈ Chars.ball C .univ ε, Runge.Alg π Tᶜ 0 ν → (∀ g, (ν g : C) ∈ Set.range (algebraMap ℂ_[p] C)) → f (χ₁ * ν) = 0) :
    ∀ χ ∈ An.hyp C π T m, f χ = 0 := by
  have : NormedAlgebra ℚ_[p] C := .restrictScalars ℚ_[p] (PadicAlgCl p) C
  have : IsUltrametricDist C := .of_normedAlgebra ℚ_[p]
  intro χ hχ
  obtain ⟨r₀, p0, h0, le⟩ := ((Chars.Affinoid.singleton χ₁).union (.singleton χ)).subset_ball
  obtain ⟨r₁, lt₁, h1'⟩ := exists_between (max_lt h0 one_pos)
  rw [max_lt_iff] at lt₁
  obtain ⟨r, lt, le', H⟩ := runge_real (C := C) (V := V) hπ hT h1'
  have b1 : χ₁ ∈ Chars.ball C .univ r₁ := Chars.ball_mono lt₁.1.le (le (.inl rfl))
  have cid : ∀ ψ : Chars G C, ψ.comp (.id G) = ψ := fun ψ => Chars.ext_val fun _ => rfl
  have hh : Chars.Approx (Runge.cut (An.hyp C π T 0) r) (fun ψ => f (χ₁ * ψ.comp (.id G))) := by
    refine h.affine χ₁ (.id G) _ (fun ψ hψ => ?_) ((Chars.affinoid_ball lt).mono fun _ hψ => hψ.2)
    rw [Set.mem_ofPred_eq, cid]
    exact Runge.hyp_shift h1 hψ.1
  have hz : ∀ ν ∈ Chars.ball C .univ (min ε r₁), Runge.Alg π Tᶜ 0 ν → (∀ g, (ν g : C) ∈ Set.range (algebraMap ℂ_[p] C)) →
      (fun ψ : Chars G C => f (χ₁ * ψ.comp (.id G))) ν = 0 := fun ν b a r => by
    simp only [cid]
    exact k ν (Chars.ball_mono (min_le_left _ _) b) a r
  have hm : χ / χ₁ ∈ Runge.cut (An.hyp C π T 0) r₁ :=
    ⟨Runge.hyp_div hχ h1, Chars.div_mem_ball h1' (Chars.ball_mono lt₁.1.le (le (.inr rfl))) b1⟩
  have res := H _ hh (min ε r₁) (lt_min hε lt₁.2) ((min_le_right _ _).trans le') hz (χ / χ₁) hm
  simp only [cid, mul_div_cancel] at res
  exact res

end Zero

open ArtinAllFields.EF.Companions₂
open ArtinSoluble.L.Blk (weilToGalois recip)
variable {p : ℕ} [Fact p.Prime] {𝔈 : Loc.Curve p} {K : PField p} [FiniteDimensional ℚ_[p] K] [Fact (7 ≤ p)] [HasQuad K] (𝒯 : Companions₂.Torus K) {t : Bool} {C : CompleteFieldOverPadicComplex p} {m : Emb p K → ℤ}

theorem weights {χ : Kˣ →ₜ* ℂ_[p]ˣ} (a : Loc.IsAlg χ) {δ : Chars 𝒯.G C} (hy : δ ∈ 𝒯.hyp t C m)
    (e : ∀ u, (δ (𝒯.S.π u) : C) = algebraMap ℂ_[p] C (χ u)) {σ} (s : σ ∈ cmType K t) : Loc.integerWeights χ σ = m σ := by
  have : NormedAlgebra ℚ_[p] C := .restrictScalars ℚ_[p] (PadicAlgCl p) C
  have w : wt (δ.comp 𝒯.S.π) σ = algebraMap ℂ_[p] C (wt χ σ) :=
    ArtinSoluble.L.wt_map χ (algebraMap ℂ_[p] C) (continuous_algebraMap _ _) (fun x => (IsScalarTower.algebraMap_apply (PadicAlgCl p) ℂ_[p] C x).symm) e σ
  rw [hy σ s, a σ, map_intCast] at w
  have := Algebra.charZero_of_charZero ℚ_[p] C
  exact (Int.cast_injective w).symm

theorem eventually_isAlg : ∀ᶠ y in 𝒯.S.far 𝔈 C, Loc.IsAlg y.1.χ :=
  Eventually.filter_mono inf_le_left <| Filter.Eventually.prod_inl (mem_iSup.2 fun _ => mem_inf_of_right (mem_principal.2 fun _ h => h.isAlg) : ∀ᶠ x in Vec.far 𝔈 K, Loc.IsAlg x.χ) _

theorem dense_π : DenseRange 𝒯.S.π := by
  refine (((Function.Surjective.denseRange 𝒯.onto).comp Blk.denseRange_weilToGalois (map_continuous 𝒯.π))).mono ?_
  rintro _ ⟨s, rfl⟩
  exact ⟨recip s, 𝒯.π_recip s⟩

theorem exists_real (δ : Chars 𝒯.G C) (χ : Kˣ →ₜ* ℂ_[p]ˣ) (e : ∀ u, (δ (𝒯.S.π u) : C) = algebraMap ℂ_[p] C (χ u)) :
    ∃ ψ : Chars 𝒯.G ℂ_[p], Chars.map (algebraMap ℂ_[p] C) (_root_.norm_algebraMap' C) ψ = δ := by
  refine Chars.exists_map_eq _ _ fun g => ?_
  refine (dense_π 𝒯).induction_on (p := fun g => ∃ x, algebraMap ℂ_[p] C x = δ g) g ?_ fun u => ⟨_, (e u).symm⟩
  exact IsClosed.preimage (Chars.continuous_val δ)
    (AddMonoidHomClass.isometry_of_norm (algebraMap ℂ_[p] C) (_root_.norm_algebraMap' C)).isClosedEmbedding.isClosed_range

theorem far_le {b : ℤ} (h : ∀ σ ∈ cmType K t, b ≤ m σ) : 𝒯.far 𝔈 t C m ≤ An.farOn C 𝔈 𝒯.S t b ⊓ An.farOn C 𝔈 𝒯.S₀ t b := by
  have : NormedAlgebra ℚ_[p] C := .restrictScalars ℚ_[p] (PadicAlgCl p) C
  have le : 𝒯.S.far 𝔈 C ≤ 𝒯.S₀.far 𝔈 C := inf_le_inf (prod_mono_right _ (Edge.IsHom.near_le C 𝒯.hom))
    (principal_mono.2 fun y k u hu => by rw [𝒯.π₀]; exact k u hu)
  have first : 𝒯.far 𝔈 t C m ≤ 𝒯.S.far 𝔈 C := inf_le_left.trans inf_le_left
  have w : ∀ᶠ y in 𝒯.far 𝔈 t C m, y.1.η = 1 ∧ ∀ σ ∈ cmType K t, b ≤ Loc.integerWeights y.1.χ σ := by
    filter_upwards [(eventually_isAlg 𝒯).filter_mono first, mem_inf_of_right (mem_principal_self _)] with y a k
    exact ⟨k.1, fun σ s => by rw [weights 𝒯 a k.2.1 k.2.2 s]; exact h σ s⟩
  exact le_inf (le_inf first (le_principal_iff.2 w)) (le_inf (first.trans le) (le_principal_iff.2 w))

theorem far_near : Tendsto Prod.snd (𝒯.far 𝔈 t C m) (𝒯.E.near C) :=
  tendsto_snd.mono_left (inf_le_left.trans (inf_le_left.trans inf_le_left))

theorem eventually_even : ∀ᶠ y in 𝒯.S.far 𝔈 C, Even y.1.n :=
  Eventually.filter_mono inf_le_left <| Filter.Eventually.prod_inl (mem_iSup.2 fun _ => mem_inf_of_right (mem_principal.2 fun _ h => h.even) : ∀ᶠ x in Vec.far 𝔈 K, Even x.n) _

theorem θ_val (z : Roots p ℂ_[p]) (hz : ∀ x : ℚ_[p], (z.e (.ofAdd x) : ℂ_[p]) = Vec.ex 𝔈 (((1 : ℤ_[p]ˣ) : ℤ_[p]) * x)) (n : ℕ) (g : 𝒯.G) :
    (𝒯.E.θ (z.map (algebraMap ℂ_[p] C)) n g : C) = algebraMap ℂ_[p] C (Vec.ex 𝔈 ((𝒯.E.ℓ g).toAdd / (p : ℚ_[p]) ^ n)) := by
  rw [𝒯.E.θ_apply, Roots.map_e, hz, Units.val_one, PadicInt.coe_one, one_mul]

theorem far_far : ∃ ζ : Roots p C, Tendsto (fun y => (y.1.n, y.2 / 𝒯.E.θ ζ y.1.n)) (𝒯.far 𝔈 t C m) (𝒯.E.far C) := by
  obtain ⟨z, hz⟩ := Vec.CoefficientExtension₂.exists_roots 𝔈 1
  refine ⟨z.map (algebraMap ℂ_[p] C), tendsto_iff_eventually.2 fun P hP => ?_⟩
  have ev : ∀ᶠ y in (⨆ r < (1 : ℝ), comap (·.1.n) atTop ⊓ 𝓟 {y : Vec.Pt K × Chars 𝒯.G C | ∀ g,
      ‖(y.2 g : C) - algebraMap ℂ_[p] C (Vec.ex 𝔈 ((𝒯.E.ℓ g).toAdd / (p : ℚ_[p]) ^ y.1.n))‖ ≤ r}),
      Even y.1.n → P (y.1.n, y.2 / 𝒯.E.θ (z.map (algebraMap ℂ_[p] C)) y.1.n) := by
    refine mem_iSup.2 fun r => mem_iSup.2 fun hr => eventually_inf_principal.2 ?_
    filter_upwards [preimage_mem_comap (hP r hr : ∀ᶠ n in atTop, _)] with y h k e
    refine h e _ fun g _ => ?_
    have := k g
    rw [← θ_val 𝒯 z hz] at this
    generalize 𝒯.E.θ (z.map (algebraMap ℂ_[p] C)) y.1.n = θ at this ⊢
    change ‖(((y.2 g / θ g : (C : Type)ˣ)) : C) - 1‖ ≤ r
    rwa [Units.val_div_eq_div_val, div_sub_one (Units.ne_zero _), norm_div, Chars.norm_eq_one θ g, div_one]
  filter_upwards [ev.filter_mono (inf_le_left.trans inf_le_right), (eventually_even (𝔈 := 𝔈) (C := C) 𝒯).filter_mono (inf_le_left.trans inf_le_left)] with y h e
  exact h e

theorem eventually_far_exists_character_padicComplex {Q : Vec.Pt K × Chars 𝒯.G ℂ_[p] → Prop} (h : ∀ᶠ y in 𝒯.S.far 𝔈 ℂ_[p], Q y) :
    ∀ᶠ y in 𝒯.far 𝔈 t C m, ∃ χ : Chars 𝒯.G ℂ_[p], (∀ g, y.2 g = algebraMap ℂ_[p] C (χ g)) ∧ Q (y.1, χ) := by
  have : NormedAlgebra ℚ_[p] C := .restrictScalars ℚ_[p] (PadicAlgCl p) C
  let Φ := Chars.map (G := 𝒯.G) (algebraMap ℂ_[p] C) (_root_.norm_algebraMap' C)
  obtain ⟨pa, ha, pb, hb, hab⟩ := eventually_prod_iff.1 (eventually_inf_principal.1 h)
  obtain ⟨c, hc⟩ := 𝒯.E.eventually_near.1 hb
  have hb' : ∀ᶠ δ in 𝒯.E.near C, ∀ ψ, Φ ψ = δ → pb ψ := 𝒯.E.eventually_near.2 ⟨c, fun δ k ψ e => hc ψ ((Edge.map_mem_nearSet (E := 𝒯.E) _ _).1 (e ▸ k))⟩
  have first : 𝒯.far 𝔈 t C m ≤ 𝒯.S.far 𝔈 C := inf_le_left.trans inf_le_left
  have a : ∀ᶠ y in 𝒯.S.far 𝔈 C, pa y.1 ∧ (∀ ψ, Φ ψ = y.2 → pb ψ) ∧ 𝒯.S.Lifts y.2 y.1.χ :=
    eventually_inf_principal.2 ((ha.prod_mk hb').mono fun y k l => ⟨k.1, k.2, l⟩)
  filter_upwards [a.filter_mono first, mem_inf_of_right (mem_principal_self _)] with y ⟨a, b, l⟩ k
  obtain ⟨ψ, e⟩ := exists_real 𝒯 y.2 y.1.χ k.2.2
  refine ⟨ψ, fun g => by rw [← e, Chars.map_apply], hab a (b ψ e) fun u hu => ?_⟩
  refine (algebraMap ℂ_[p] C).injective ?_
  rw [← Chars.map_apply (algebraMap ℂ_[p] C) (_root_.norm_algebraMap' C), e]
  simpa using l u hu

theorem cmType_ne_univ : cmType K t ≠ .univ := fun e => by
  have c : Fintype.card (Emb p K) = Module.finrank ℚ_[p] K := AlgHom.card ℚ_[p] K (PadicAlgCl p)
  have := Module.finrank_pos (R := ℚ_[p]) (M := K)
  have h := congrArg Finset.card e
  rw [Multivectors.AnalyticCoordinates.card_cmType, Finset.card_univ, c] at h
  omega

variable {A : Type} [NormedCommRing A] [NormedAlgebra C A] [CompleteSpace A] [IsUltrametricDist A]

theorem eqOn_of_far {f g : Chars 𝒯.G C → A} (a : HolOn (𝒯.hyp t C m) f) (b : HolOn (𝒯.hyp t C m) g)
    (h : ∀ᶠ y in 𝒯.far 𝔈 t C m, f y.2 = g y.2) : Set.EqOn f g (𝒯.hyp t C m) := by
  have : NormedAlgebra ℚ_[p] C := .restrictScalars ℚ_[p] (PadicAlgCl p) C
  have : IsUltrametricDist C := .of_normedAlgebra ℚ_[p]
  have hπ : Faithful 𝒯.S.π := 𝒯.π₀ ▸ 𝒯.alone.inj
  obtain ⟨η, w⟩ := Runge.exists_hyp C m hπ
  have hδ : ∀ g, ((Runge.up C η g : (C : Type)ˣ) : C) ∈ Set.range (algebraMap ℂ_[p] C) := fun g =>
    ⟨algebraMap (PadicAlgCl p) ℂ_[p] (η g), (IsScalarTower.algebraMap_apply (PadicAlgCl p) ℂ_[p] C _).symm⟩
  generalize Runge.up C η = δ at w hδ
  obtain ⟨r, r0, lt, bl⟩ := Chars.exists_ball δ
  obtain ⟨z, hz⟩ := Vec.CoefficientExtension₂.exists_roots 𝔈 1
  obtain ⟨As, hA, Bs, hB, hAB⟩ := mem_inf_iff.1 (eventually_inf_principal.1 h)
  have e1 := (𝒯.S.far_of 1 (fun u hu => (𝒯.ℓ_unit hu).trans (by simp)) (hA : ∀ᶠ y in 𝒯.S.far 𝔈 C, y ∈ As)) r lt
  have e2 := eventually_comap.1 (eventually_inf_principal.1 (mem_iSup.1 (mem_iSup.1 hB r) lt : ∀ᶠ y in _, y ∈ Bs))
  obtain ⟨n, ev, H1, H2⟩ := ((Nat.frequently_even).and_eventually (e1.and e2)).exists
  let θ := 𝒯.E.θ (z.map (algebraMap ℂ_[p] C)) n
  have hθ : θ ∈ An.hyp C 𝒯.S.π .univ 0 := Runge.hyp_fin θ (𝒯.E.isOfFinOrder_θ _ _)
  have h1 : θ * δ ∈ 𝒯.hyp t C m := fun σ _ => by simpa using Runge.hyp_mul hθ w σ (Finset.mem_univ _)
  intro χ hχ
  refine sub_eq_zero.1 (eq_zero_real (a.sub b) hπ cmType_ne_univ h1 r0 (fun ν bν alg hν => sub_eq_zero.2 ?_) χ hχ)
  have bn : δ * ν ∈ Chars.ball C .univ r := Chars.mul_mem_ball lt bl bν
  obtain ⟨k, -, hk⟩ := alg
  have hy := Runge.hyp_mul hθ (Runge.hyp_mul w (Runge.hyp_of_pow hk))
  have hR : ∀ x, ((θ * (δ * ν)) x : C) ∈ (algebraMap ℂ_[p] C).fieldRange := fun x => by
    simp only [ContinuousMonoidHom.mul_apply, Units.val_mul]
    exact mul_mem ⟨_, (θ_val 𝒯 z hz n x).symm⟩ (mul_mem (hδ x) (hν x))
  obtain ⟨ψ, eψ⟩ := Chars.exists_map_eq (algebraMap ℂ_[p] C) (_root_.norm_algebraMap' C) hR
  let χ₀ : Kˣ →ₜ* ℂ_[p]ˣ := ψ.comp 𝒯.S.π
  have e (u : Kˣ) : ((θ * (δ * ν)) (𝒯.S.π u) : C) = algebraMap ℂ_[p] C (χ₀ u) := by rw [← eψ]; rfl
  have alg : Loc.IsAlg χ₀ := (Loc.isAlg_of_wt fun σ => (algebraMap ℂ_[p] C).injective <| by
    rw [← ArtinSoluble.L.wt_map χ₀ (algebraMap ℂ_[p] C) (continuous_algebraMap _ _) (fun x => (IsScalarTower.algebraMap_apply (PadicAlgCl p) ℂ_[p] C x).symm) e σ,
      map_intCast]
    exact hy σ (Finset.mem_univ _)).1
  have yA := H1 ev (δ * ν) (Chars.ball_anti (Set.subset_univ _) bn) (z.map (algebraMap ℂ_[p] C)) 1 (fun x => by rw [Roots.map_e, hz]) χ₀ alg
    (fun u _ => e u)
  have yB : (((⟨n, 1, χ₀⟩ : Vec.Pt K), θ * (δ * ν)) : Vec.Pt K × Chars 𝒯.G C) ∈ Bs := H2 _ rfl fun x => by
    rw [ContinuousMonoidHom.mul_apply, Units.val_mul, ← θ_val 𝒯 z hz, ← mul_sub_one, norm_mul, Chars.norm_eq_one, one_mul]
    exact bn x trivial
  rw [mul_one] at yA
  have := (hAB.ge (⟨yA, yB⟩ : ((⟨n, 1, χ₀⟩ : Vec.Pt K), θ * (δ * ν)) ∈ As ∩ Bs)) ⟨rfl, fun σ s => by
    rw [← mul_assoc]; exact Runge.hyp_shift h1 (Runge.hyp_compl (Runge.hyp_of_pow hk)) σ s, e⟩
  rwa [mul_assoc]

end ArtinAllFieldsProofs.LocalTorusFarTwists
