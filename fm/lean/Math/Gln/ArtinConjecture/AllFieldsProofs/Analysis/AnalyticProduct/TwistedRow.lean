import Gln.ArtinConjecture.AllFieldsProofs.Analysis.AnalyticProduct.TwistedRowTwistFamily
import Gln.ArtinConjecture.AllFieldsProofs.Analysis.AnalyticProduct.TwistedRowClassicalFunction
import Gln.ArtinConjecture.AllFieldsProofs.Analysis.AnalyticProduct.TwistedRowTermPair
import Gln.ArtinConjecture.AllFields.EveryField.Operators.LocalMeasure.WittCoefficients
set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
noncomputable section
namespace ArtinAllFieldsProofs.DistributionProduct.ReferenceLeadingMinors
open _root_.ArtinAllFields _root_.ArtinAllFields.EF.An ArtinSoluble ArtinSoluble.L ArtinSoluble.L.Loc Filter Topology
open ArtinSoluble.C.Rec (Pole)

section
variable {p : ℕ} [Fact p.Prime] {𝔈 : Curve p} {K : PField p} [FiniteDimensional ℚ_[p] K] (F : Model 𝔈 K) {s : Bool}

theorem append_zero {N M : ℕ} [NeZero N] (w : Fin N → ℤ) (w' : Fin M → ℤ) : Fin.append w w' 0 = w 0 := by
  have : (0 : Fin (N + M)) = Fin.castAdd M (0 : Fin N) := Fin.ext (by simp)
  rw [this, Fin.append_left]

theorem anti_left {N M : ℕ} {w : Fin N → ℤ} {w' : Fin M → ℤ} (anti : StrictAnti (Fin.append w w')) : StrictAnti w :=
  fun i j h => by simpa only [Fin.append_left] using anti (show Fin.castAdd M i < Fin.castAdd M j from h)

theorem anti_right {N M : ℕ} {w : Fin N → ℤ} {w' : Fin M → ℤ} (anti : StrictAnti (Fin.append w w')) : StrictAnti w' :=
  fun i j h => by
    simpa only [Fin.append_right] using anti (show Fin.natAdd N i < Fin.natAdd N j from Fin.lt_def.2 (by simp [Fin.lt_def.1 h]))

theorem zero_lt {N M : ℕ} [NeZero N] {w : Fin N → ℤ} {w' : Fin M → ℤ} (anti : StrictAnti (Fin.append w w')) (z : Fin M) :
    w' z < w 0 := by
  have := anti (show Fin.castAdd M (0 : Fin N) < Fin.natAdd N z from Fin.lt_def.2 (by simp [NeZero.pos N]))
  simpa only [Fin.append_left, Fin.append_right] using this

theorem hk_all {N M : ℕ} [NeZero N] [NeZero M] {w : Fin N → ℤ} {w' : Fin M → ℤ} (anti : StrictAnti (Fin.append w w'))
    {b : ℤ} (hb : ∀ i, 1 ≤ w' i + b) {χ : Kˣ →ₜ* ℂ_[p]ˣ} (hkb : ∀ σ ∈ cmType K s, b ≤ integerWeights χ σ) :
    ∀ σ ∈ cmType K s, ∀ i, 1 ≤ integerWeights χ σ + Fin.append w w' i := by
  intro σ hσ i
  have hM := NeZero.pos M
  have last : Fin.append w w' ⟨N + M - 1, by omega⟩ ≤ Fin.append w w' i :=
    anti.antitone (Fin.le_def.2 (by simp only; omega))
  have e : Fin.append w w' ⟨N + M - 1, by omega⟩ = w' ⟨M - 1, by omega⟩ := by
    have : (⟨N + M - 1, by omega⟩ : Fin (N + M)) = Fin.natAdd N ⟨M - 1, by omega⟩ := Fin.ext (by simp; omega)
    rw [this, Fin.append_right]
  have := hb ⟨M - 1, by omega⟩
  have := hkb σ hσ
  omega

theorem core_alg {N M : ℕ} [NeZero N] [NeZero M] {w : Fin N → ℤ} {w' : Fin M → ℤ} (anti : StrictAnti (Fin.append w w'))
    {β : Pole p (F.Idx N) × Pole p (F.Idx M)} {D : Pole p (F.Idx (N + M)) → EF.Op.Witt p} (hD : EF.Op.IsRow F s β D)
    (x : Vec.Pt K) (alg : IsAlg x.χ) (hk : ∀ σ ∈ cmType K s, ∀ i, 1 ≤ integerWeights x.χ σ + Fin.append w w' i)
    (hm : ∀ σ ∈ cmType K (!s), integerWeights x.χ σ + w 0 ≤ 0) :
    ∑' α, (D α : ℂ_[p]) * tn F s (rr (Fin.append w w')) x α = tn F s (rr w) x β.1 * tn F s (rr w') x β.2 := by
  have hk1 : ∀ σ ∈ cmType K s, ∀ i, 1 ≤ integerWeights x.χ σ + w i := fun σ h i => by simpa only [Fin.append_left] using hk σ h (Fin.castAdd M i)
  have hk2 : ∀ σ ∈ cmType K s, ∀ i, 1 ≤ integerWeights x.χ σ + w' i := fun σ h i => by simpa only [Fin.append_right] using hk σ h (Fin.natAdd N i)
  have hm0 : ∀ σ ∈ cmType K (!s), integerWeights x.χ σ + Fin.append w w' 0 ≤ 0 := fun σ h => by rw [append_zero]; exact hm σ h
  have hm2 : ∀ σ ∈ cmType K (!s), integerWeights x.χ σ + w' 0 ≤ 0 := fun σ h => by have := zero_lt anti 0; have := hm σ h; omega
  rw [tn_rr_eq_TT_vec F s anti x alg hk hm0, tn_rr_eq_TT_vec F s (anti_left anti) x alg hk1 hm,
    tn_rr_eq_TT_vec F s (anti_right anti) x alg hk2 hm2]
  exact hD _ _ (isTerm F s anti x alg hk hm (isCc_Psi _ x alg) (isCc_Psi _ x alg) (isCc_Psi _ x alg))

theorem scalePole_inj {ι : Type} (l : ℤ) : Function.Injective (scalePole (p := p) (ι := ι) l) := fun a b h => by
  have e (a : Pole p ι) : scalePole (-l) (scalePole l a) = a := Pole.ext (funext fun i => by
    simp only [scalePole, ← mul_assoc, ← LocalModelAction.ppow_add, neg_add_cancel, LocalModelAction.ppow_zero, one_mul])
  rw [← e a, h, e b]

theorem tn_eq_tt_twist_scalePole {n : ℕ} (φ : GL (Fin n) K → ℂ_[p]) (x : Vec.Pt K) (α) :
    tn F s φ x α = tt F s (fun g => (x.χ g.det : ℂ_[p])⁻¹ • φ g) (scalePole (-(2 * ((x.n / 2 : ℕ) : ℤ))) α) := rfl

theorem summable_coeff_mul_twisted_value {n : ℕ} {φ : GL (Fin n) K → ℂ_[p]} (x : Vec.Pt K)
    (hU : ∃ h c, Under (doms n K s h) c (fun g => (x.χ g.det : ℂ_[p])⁻¹ • φ g)) (D : Pole p (F.Idx n) → EF.Op.Witt p) :
    Summable fun α => (D α : ℂ_[p]) * tn F s φ x α := by
  obtain ⟨h, c, hu⟩ := hU
  obtain ⟨bb, hbb, hle⟩ := tt_null n h F s ℂ_[p]
  refine NonarchimedeanAddGroup.summable_of_tendsto_cofinite_zero ?_
  have t0 : Tendsto (fun α => c * bb (scalePole (-(2 * ((x.n / 2 : ℕ) : ℤ))) α)) cofinite (𝓝 0) := by
    simpa using (hbb.comp (scalePole_inj _).tendsto_cofinite).const_mul c
  refine squeeze_zero_norm (fun α => ?_) t0
  rw [norm_mul, tn_eq_tt_twist_scalePole]
  exact (mul_le_of_le_one_left (norm_nonneg _) (EF.Op.WittRing.norm_le (D α))).trans (hle c _ hu _)

theorem norm_tsum_le' {ι : Type} {f : ι → ℂ_[p]} {C : ℝ} (hC : 0 ≤ C) (h : ∀ i, ‖f i‖ ≤ C) : ‖∑' i, f i‖ ≤ C := by
  by_cases hs : Summable f
  · exact le_of_tendsto' ((continuous_norm.tendsto _).comp hs.hasSum) fun t =>
      IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg hC fun i _ => h i
  · rw [tsum_eq_zero_of_not_summable hs, norm_zero]; exact hC

theorem tsum_tendsto {ι : Type} {u : ℕ → ι → ℂ_[p]} {v : ι → ℂ_[p]} {D : ι → ℂ_[p]} (hD : ∀ i, ‖D i‖ ≤ 1)
    (hu : TendstoUniformly u v atTop) (su : ∀ m, Summable fun i => D i * u m i) (sv : Summable fun i => D i * v i) :
    Tendsto (fun m => ∑' i, D i * u m i) atTop (𝓝 (∑' i, D i * v i)) := by
  refine Metric.tendsto_atTop.2 fun ε hε => ?_
  obtain ⟨m0, hm0⟩ := eventually_atTop.1 (Metric.tendstoUniformly_iff.1 hu (ε / 2) (half_pos hε))
  refine ⟨m0, fun m hm => ?_⟩
  rw [dist_eq_norm, ← (su m).tsum_sub sv]
  refine (norm_tsum_le' (half_pos hε).le fun i => ?_).trans_lt (half_lt_self hε)
  rw [← mul_sub, norm_mul]
  refine (mul_le_of_le_one_left (norm_nonneg _) (hD i)).trans ?_
  rw [← dist_eq_norm, dist_comm]; exact (hm0 m hm i).le


theorem rr_eq_zero_of_notMem_iw {n : ℕ} [NeZero n] (V : Fin n → ℤ) {g : GL (Fin n) K} (h : g ∉ iwahoriSubgroup₈ K n) : rr V g = 0 := by
  simp [rr, ref, h]

theorem isAlg_div {χ θ : Kˣ →ₜ* ℂ_[p]ˣ} (a : IsAlg χ) (b : IsAlg θ) : IsAlg (χ / θ) ∧ integerWeights (χ / θ) = integerWeights χ - integerWeights θ := by
  have e (σ) : wt (χ / θ) σ = ((integerWeights χ σ - integerWeights θ σ : ℤ) : ℂ_[p]) := by rw [wt_div, a σ, b σ]; push_cast; rfl
  have w : integerWeights (χ / θ) = integerWeights χ - integerWeights θ := funext fun σ => by
    rw [integerWeights, e]; exact Function.leftInverse_invFun (Int.cast_injective (α := ℂ_[p])) _
  exact ⟨fun σ => by rw [e, w]; rfl, w⟩

theorem core {N M : ℕ} [NeZero N] [NeZero M] {w : Fin N → ℤ} {w' : Fin M → ℤ} (anti : StrictAnti (Fin.append w w'))
    {b : ℤ} (hb : ∀ i, 1 ≤ w' i + b)
    {β : Pole p (F.Idx N) × Pole p (F.Idx M)} {D : Pole p (F.Idx (N + M)) → EF.Op.Witt p} (hD : EF.Op.IsRow F s β D)
    (x : Vec.Pt K) (alg : IsAlg x.χ) (hkb : ∀ σ ∈ cmType K s, b ≤ integerWeights x.χ σ) :
    ∑' α, (D α : ℂ_[p]) * tn F s (rr (Fin.append w w')) x α = tn F s (rr w) x β.1 * tn F s (rr w') x β.2 := by
  obtain ⟨θ, aff, θalg, θrig, θmv, θlim⟩ := exists_twists (K := K) s
  have hk := hk_all anti hb hkb
  have hk1 : ∀ σ ∈ cmType K s, ∀ i, 1 ≤ integerWeights x.χ σ + w i := fun σ h i => by simpa only [Fin.append_left] using hk σ h (Fin.castAdd M i)
  have hk2 : ∀ σ ∈ cmType K s, ∀ i, 1 ≤ integerWeights x.χ σ + w' i := fun σ h i => by simpa only [Fin.append_right] using hk σ h (Fin.natAdd N i)
  let xm : ℕ → Vec.Pt K := fun m => ⟨x.n, x.η, x.χ / θ m⟩
  have algm (m : ℕ) : IsAlg (xm m).χ := (isAlg_div alg (θalg m)).1
  have wm (m : ℕ) (σ : Emb p K) : integerWeights (xm m).χ σ = integerWeights x.χ σ - integerWeights (θ m) σ := congrFun (isAlg_div alg (θalg m)).2 σ
  have hkm (m : ℕ) : ∀ σ ∈ cmType K s, ∀ i, 1 ≤ integerWeights (xm m).χ σ + Fin.append w w' i := fun σ h i => by
    rw [wm, θrig m σ h, sub_zero]; exact hk σ h i
  have ev : ∀ᶠ m in atTop, ∑' α, (D α : ℂ_[p]) * tn F s (rr (Fin.append w w')) (xm m) α =
      tn F s (rr w) (xm m) β.1 * tn F s (rr w') (xm m) β.2 := by
    filter_upwards [θmv fun σ => integerWeights x.χ σ + w 0] with m hm
    exact core_alg F anti hD (xm m) (algm m) (hkm m) fun σ h => by have := hm σ h; rw [wm]; omega
  have rig (m : ℕ) : ∀ σ ∈ cmType K s, wt (θ m) σ = 0 := fun σ h => by rw [θalg m σ, θrig m σ h]; simp
  have conv : ∀ {n : ℕ} [NeZero n] {V : Fin n → ℤ}, StrictAnti V → (∀ σ ∈ cmType K s, ∀ i, 1 ≤ integerWeights x.χ σ + V i) →
      TendstoUniformly (fun m => tn F s (rr V) (xm m)) (tn F s (rr V) x) atTop ∧
        ∀ m, ∃ h c, Under (doms n K s h) c (fun g => ((xm m).χ g.det : ℂ_[p])⁻¹ • rr V g) := by
    intro n _ V aV hV
    obtain ⟨h, c, hu⟩ := dominated_twisted_referenceValue s F aV alg hV
    have le : ∀ (i : ℕ), ∀ g ∉ Vec.cpt K n, (fun g : GL (Fin n) K => (x.χ g.det : ℂ_[p])⁻¹ • rr V g) g = 0 :=
      fun _ g hg => by simp [rr_eq_zero_of_notMem_iw V (fun h => hg (mem_iwahori_iff₆.1 h).1)]
    obtain ⟨h', c', hu'⟩ := BoundaryVector.IsUniformlyDominant.twist (φ := fun (_ : ℕ) (g : GL (Fin n) K) => (x.χ g.det : ℂ_[p])⁻¹ • rr V g)
      ⟨h, c, fun _ => hu⟩ le aff rig
    have eq (m : ℕ) : (fun g : GL (Fin n) K => ((xm m).χ g.det : ℂ_[p])⁻¹ • rr V g) =
        fun g => (θ m g.det : ℂ_[p]) * ((x.χ g.det : ℂ_[p])⁻¹ • rr V g) := funext fun g => by
      have : ((xm m).χ g.det : ℂ_[p]ˣ) = x.χ g.det / θ m g.det := rfl
      rw [this, Units.val_div_eq_div_val, smul_eq_mul, smul_eq_mul, inv_div, div_eq_mul_inv]; ring
    refine ⟨?_, fun m => ⟨h', c', (eq m) ▸ hu' m⟩⟩
    have tu := tt_tendsto F (l := atTop) (Eventually.of_forall fun m => hu' m)
      (f := fun g : GL (Fin n) K => (x.χ g.det : ℂ_[p])⁻¹ • rr V g) fun g => by
        by_cases hg : g ∈ iwahoriSubgroup₈ K n
        · have h1 : ‖((g.det : Kˣ) : K)‖ = 1 := (mem_iwahori_iff₆.1 hg).1.2
          simpa using (θlim g.det h1).mul_const ((x.χ g.det : ℂ_[p])⁻¹ • rr V g)
        · simp [rr_eq_zero_of_notMem_iw V hg]
    have e1 : (fun m => tn F s (rr V) (xm m)) = fun m => (tt F s fun g : GL (Fin n) K =>
        (θ m g.det : ℂ_[p]) * ((x.χ g.det : ℂ_[p])⁻¹ • rr V g)) ∘ scalePole (-(2 * ((x.n / 2 : ℕ) : ℤ))) :=
      funext fun m => funext fun α => by rw [tn_eq_tt_twist_scalePole, eq m]; rfl
    have e2 : tn F s (rr V) x = (tt F s fun g : GL (Fin n) K => (x.χ g.det : ℂ_[p])⁻¹ • rr V g) ∘
        scalePole (-(2 * ((x.n / 2 : ℕ) : ℤ))) := funext fun α => tn_eq_tt_twist_scalePole F _ x α
    rw [e1, e2]; exact tu.comp _
  obtain ⟨cW, uW⟩ := conv anti hk
  obtain ⟨c1, -⟩ := conv (anti_left anti) hk1
  obtain ⟨c2, -⟩ := conv (anti_right anti) hk2
  have L1 := tsum_tendsto (D := fun α => (D α : ℂ_[p])) (fun α => EF.Op.WittRing.norm_le (D α)) cW
    (fun m => summable_coeff_mul_twisted_value F (xm m) (uW m) D) (summable_coeff_mul_twisted_value F x (dominated_twisted_referenceValue s F anti alg hk) D)
  have L2 : Tendsto (fun m => tn F s (rr w) (xm m) β.1 * tn F s (rr w') (xm m) β.2) atTop
      (𝓝 (tn F s (rr w) x β.1 * tn F s (rr w') x β.2)) := (c1.tendsto_at β.1).mul (c2.tendsto_at β.2)
  exact tendsto_nhds_unique (L1.congr' ev) L2

theorem tn_ref_eq_algebraMap_tn_rr {Λ A : Type} [CommRing Λ] [Algebra (Z2 p) Λ] [NormedCommRing A] [NormedAlgebra ℂ_[p] A] [CompleteSpace A]
    {ι : Λ →+* A} (z2 : ∀ z : Z2 p, ι (algebraMap _ Λ z) = algebraMap ℂ_[p] A (z : PadicAlgCl p))
    {n : ℕ} [NeZero n] (V : Fin n → ℤ) (x : Vec.Pt K)
    (hU : ∃ h c, Under (doms n K s h) c (fun g => (x.χ g.det : ℂ_[p])⁻¹ • rr V g)) (α : Pole p (F.Idx n)) :
    tn F s (ι ∘ ref Λ V) x α = algebraMap ℂ_[p] A (tn F s (rr V) x α) := by
  obtain ⟨h, c, hu⟩ := hU
  let L : ℂ_[p] →L[ℂ_[p]] A := (1 : ℂ_[p] →L[ℂ_[p]] ℂ_[p]).smulRight (1 : A)
  have hL (z : ℂ_[p]) : L z = algebraMap ℂ_[p] A z := by simp [L, Algebra.algebraMap_eq_smul_one]
  have hi (z : Z2 p) : ((z : PadicAlgCl p) : ℂ_[p]) = Vec.inc z := rfl
  have e : (fun g : GL (Fin n) K => (x.χ g.det : ℂ_[p])⁻¹ • (ι ∘ ref Λ V) g) =
      L ∘ fun g => (x.χ g.det : ℂ_[p])⁻¹ • rr V g := by
    funext g
    have r : ref (K := K) Λ V g = algebraMap (Z2 p) Λ (ref (Z2 p) V g) := by unfold ref; split_ifs <;> simp
    simp only [Function.comp, r, z2, hL, rr, smul_eq_mul, map_mul, Algebra.smul_def, hi]
  show tt F s _ _ = _
  rw [e, tt_map F hu L, hL]; rfl

theorem far_alg {G C : Type} [CommGroup G] [TopologicalSpace G] [NormedField C] [Algebra ℂ_[p] C] {E : Edge p G}
    (S : Vec.Site K E) (s : Bool) (b : ℤ) :
    ∀ᶠ y in farOn C 𝔈 S s b, IsAlg y.1.χ ∧ ∀ σ ∈ cmType K s, b ≤ integerWeights y.1.χ σ := by
  have h1 : ∀ᶠ x in Vec.far 𝔈 K, IsAlg x.χ := Vec.eventually_far.2 fun j => ⟨0, fun x _ h => h.isAlg⟩
  have h2 : ∀ᶠ y in S.far 𝔈 C, IsAlg y.1.χ := by
    show ∀ᶠ y in (Vec.far 𝔈 K ×ˢ E.near C) ⊓ 𝓟 {y | S.Lifts y.2 y.1.χ}, _
    exact (h1.prod_inl _).filter_mono inf_le_left
  show ∀ᶠ y in S.far 𝔈 C ⊓ 𝓟 {y | y.1.η = 1 ∧ ∀ σ ∈ cmType K s, b ≤ integerWeights y.1.χ σ}, _
  exact ((h2.filter_mono inf_le_left).and (mem_inf_of_right (mem_principal_self _))).mono fun y h => ⟨h.1, h.2.2⟩
end

open _root_.ArtinAllFields.EF.Op (mu HasAdicSumModPowers)
variable {p N : ℕ} [Fact p.Prime] [Fact (7 ≤ p)] {𝔈 : Curve p} {K : PField p} [FiniteDimensional ℚ_[p] K] [NeZero N] {F : Model 𝔈 K} {s : Bool}
  {G Λ C A : Type} [CommGroup G] [TopologicalSpace G] [IsFiniteZpModule p G] {E : Edge p G} {S : Vec.Site K E}
  [CommRing Λ] [IsLocalRing Λ] [IsNoetherianRing Λ] [IsAdicComplete (IsLocalRing.maximalIdeal Λ) Λ] [PComplete p Λ] [Algebra (Z2 p) Λ]
  [NormedField C] [NormedAlgebra ℂ_[p] C] [CompleteSpace C] [NormedCommRing A] [NormedAlgebra C A] [NormedAlgebra ℂ_[p] A] [IsScalarTower ℂ_[p] C A]
  [CompleteSpace A] [IsUltrametricDist A] {ι : Λ →+* A} {b : ℤ} {M : ℕ} [NeZero M]
  [Algebra (EF.Op.Witt p) Λ] [EF.Op.Agree p Λ] {w : Fin N → ℤ} {w' : Fin M → ℤ}

theorem tn_ref_append_row_eq_mul_of_twist (hι : IsPt p ι) (anti : StrictAnti (Fin.append w w')) (hb : ∀ i, 1 ≤ w' i + b)
    {β : Pole p (F.Idx N) × Pole p (F.Idx M)} {D : Pole p (F.Idx (N + M)) → EF.Op.Witt p} (hD : EF.Op.IsRow F s β D) :
    ∀ᶠ y in farOn C 𝔈 S s b, ∑' α, algebraMap ℂ_[p] A (D α : ℂ_[p]) * tn F s (ι ∘ ref Λ (Fin.append w w')) y.1 α =
      tn F s (ι ∘ ref Λ w) y.1 β.1 * tn F s (ι ∘ ref Λ w') y.1 β.2 := by
  filter_upwards [far_alg (C := C) (𝔈 := 𝔈) S s b] with y ⟨alg, hkb⟩
  have hk := hk_all anti hb hkb
  have hk1 : ∀ σ ∈ cmType K s, ∀ i, 1 ≤ integerWeights y.1.χ σ + w i := fun σ h i => by simpa only [Fin.append_left] using hk σ h (Fin.castAdd M i)
  have hk2 : ∀ σ ∈ cmType K s, ∀ i, 1 ≤ integerWeights y.1.χ σ + w' i := fun σ h i => by simpa only [Fin.append_right] using hk σ h (Fin.natAdd N i)
  have UW := dominated_twisted_referenceValue s F anti alg hk
  have U1 := dominated_twisted_referenceValue s F (anti_left anti) alg hk1
  have U2 := dominated_twisted_referenceValue s F (anti_right anti) alg hk2
  let L : ℂ_[p] →L[ℂ_[p]] A := (1 : ℂ_[p] →L[ℂ_[p]] ℂ_[p]).smulRight (1 : A)
  have hL (z : ℂ_[p]) : L z = algebraMap ℂ_[p] A z := by simp [L, Algebra.algebraMap_eq_smul_one]
  simp only [tn_ref_eq_algebraMap_tn_rr F hι.z2 _ y.1 UW, tn_ref_eq_algebraMap_tn_rr F hι.z2 _ y.1 U1, tn_ref_eq_algebraMap_tn_rr F hι.z2 _ y.1 U2]
  calc ∑' α, algebraMap ℂ_[p] A (D α : ℂ_[p]) * algebraMap ℂ_[p] A (tn F s (rr (Fin.append w w')) y.1 α)
      = L (∑' α, (D α : ℂ_[p]) * tn F s (rr (Fin.append w w')) y.1 α) := by
        rw [L.map_tsum (summable_coeff_mul_twisted_value F y.1 UW D)]; simp only [hL, map_mul]
    _ = _ := by rw [core F anti hb hD y.1 alg hkb, hL, map_mul]
end ArtinAllFieldsProofs.DistributionProduct.ReferenceLeadingMinors
