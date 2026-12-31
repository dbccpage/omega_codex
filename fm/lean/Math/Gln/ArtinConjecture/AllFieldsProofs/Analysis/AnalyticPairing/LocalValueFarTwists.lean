import Gln.ArtinConjecture.AllFieldsProofs.Analysis.AnalyticPairing.LocalFamilyVector
import Gln.ArtinConjecture.AllFieldsProofs.Analysis.AnalyticPairing.IntegerPowerDivisibility
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open scoped Polynomial
namespace ArtinAllFieldsProofs.AnalyticPairing
open ArtinAllFields.EF.An ArtinSoluble ArtinSoluble.L ArtinSoluble.L.Loc Filter Topology
open ArtinSoluble.C.Rec (Pole)
open _root_.ArtinAllFields.EF.Op (mu HasAdicSumModPowers IsCont)
variable {p N : ℕ} [Fact p.Prime] [Fact (7 ≤ p)] {𝔈 : Curve p} {K : PField p} [FiniteDimensional ℚ_[p] K] [HasQuad K] [NeZero N] (F : Model 𝔈 K)
  {G : Type} [CommGroup G] [TopologicalSpace G] [IsFiniteZpModule p G] {E : Edge p G} {S : Vec.Site K E}

theorem support_det (𝔉 : Vec.Frame N F) : ∀ᶠ j in atTop, ∀ a ∈ Vec.cpt K N, ∀ b ∈ Vec.cpt K N,
    ∀ (m : Emb p K → Fin N → Fin N → ℕ) (D : Emb p K → ℤ) (Ω : GL (Fin N) K × GL (Fin N) K → NormalClosureIntegers K),
    algebraMap _ ℂ_[p] ∘ Ω = stdFn 𝔉 j a b m D → ∀ k, gOf 𝔉 j Ω k ≠ 0 →
      ∃ u : Kˣ, ‖(u : K)‖ = 1 ∧ (Vec.latPt (𝔉.b j) k).det = u := by
  have hsmall : ∀ᶠ j in atTop, ∀ i r c, ‖𝔉.b j i r c‖ ≤ 1 / 2 := by
    have hp : ‖(p : ℚ_[p])‖ < 1 := Padic.norm_p_lt_one
    have h2 : Tendsto (fun j : ℕ => 2 * j) atTop atTop := Filter.tendsto_atTop_atTop.2 fun b => ⟨b, fun a ha => by omega⟩
    rw [Filter.eventually_all]; intro i
    rw [Filter.eventually_all]; intro r
    rw [Filter.eventually_all]; intro c
    have ht : Tendsto (fun j : ℕ => ‖(p : ℚ_[p])‖ ^ (2 * j) * ‖𝔉.b₀ i r c‖) atTop (𝓝 0) := by
      have := ((tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg _) hp).comp h2).mul_const ‖𝔉.b₀ i r c‖
      simpa [Function.comp_def] using this
    filter_upwards [ht.eventually (ge_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))] with j hj
    have e : 𝔉.b j i r c = (p : ℚ_[p]) ^ (2 * j) • 𝔉.b₀ i r c := rfl
    rw [e, norm_smul, norm_pow]
    exact hj
  filter_upwards [hsmall] with j hj a _ b _ m D Ω _ k _
  have hd := Vec.OverconvergentProduct.det_near (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num) hj k
  have h1 : ‖(Vec.latPt (𝔉.b j) k).det - 1‖ < ‖(1 : K)‖ := by rw [norm_one]; linarith
  have h3 : ‖(Vec.latPt (𝔉.b j) k).det‖ = 1 := by
    have := IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm (ne_of_lt h1)
    rw [sub_add_cancel] at this
    rw [this, max_eq_right h1.le, norm_one]
  have h0 : (Vec.latPt (𝔉.b j) k).det ≠ 0 := norm_ne_zero_iff.1 (by rw [h3]; exact one_ne_zero)
  exact ⟨Units.mk0 _ h0, by simpa using h3, rfl⟩

variable {F} in
theorem far_sum (hS : S.IsUniv) (𝔉 : Vec.Frame N F) : ∀ᶠ j in atTop, ∀ (M : ℕ) (ε : ℝ) (u : Vec.Two N F → Kˣ) (R : Type)
    [NormedCommRing R] [IsUltrametricDist R] [CompleteSpace R] [NormOneClass R] (ι : NormalClosureIntegers K →+* R) (ψ : G →* R) (T : Rˣ) (t : ℝ)
    (κ : (Vec.Two N F →₀ ℕ) → Pole p (Vec.Two N F) → R),
    p ^ 3 * (Fintype.card (Vec.Two N F) + 1) < M → Vec.OverconvergentProduct.Small 𝔉 j ((p : ℝ)⁻¹ ^ (M * 2)) ε u →
    T.1 = ψ (S.π (u (.inl 𝔉.o))) - 1 → 0 < t → t < 1 → ‖T.1‖ ≤ t → ‖T⁻¹.1‖ ≤ t⁻¹ → ‖(p : R)‖ ≤ t ^ (M * 2) →
    (∀ z, ‖ι z‖ ≤ 1) → (∀ g, ‖ψ g‖ ≤ 1) →
    (∀ g, ‖(E.ℓ g).toAdd‖ ≤ (p : ℝ)⁻¹ ^ (M * 2) * ‖(E.ℓ (S.π (u (.inl 𝔉.o)))).toAdd‖ → ‖ψ g - 1‖ ≤ t ^ (M * 2)) →
    (∀ m a, ‖κ m a‖ ≤ (t ^ p ^ 3)⁻¹ ^ (Fintype.card (Vec.Two N F) + m.degree)) →
    ∀ a ∈ Vec.cpt K N, ∀ b ∈ Vec.cpt K N, ∀ (m : Emb p K → Fin N → Fin N → ℕ) (D : Emb p K → ℤ)
      (Ω : GL (Fin N) K × GL (Fin N) K → NormalClosureIntegers K), algebraMap _ ℂ_[p] ∘ Ω = stdFn 𝔉 j a b m D → ∀ a',
      ∃ r, HasSum (fun n => Vec.mahlerCoefficient (Vec.centre 𝔉.o T.1)
        (fun k => ι (gOf 𝔉 j Ω k) * ext0 (fun v => ψ (S.π v)) (Vec.latPt (𝔉.b j) k).det) n * κ n a') r := by
  have := Vec.CoefficientExtension₂.ultra K
  filter_upwards [small F 𝔉] with j sm0 M ε u R _ _ _ _ ι ψ T t κ hM hs eT t0 t1 hT hT' hp hι hψ deep hκ a ha b hb m D Ω hΩ a'
  have g0 := sm0 a ha b hb m D Ω hΩ
  have u1 := Pow.norm_of_sub_one ((hs.near (.inl 𝔉.o)).trans_lt (Pow.inv_p_lt p))
  have one {v : Kˣ} (h : ‖(v : K) - 1‖ ≤ (p : ℝ)⁻¹) := Pow.norm_of_sub_one (h.trans_lt (Pow.inv_p_lt p))
  have hg (n : Vec.Two N F →₀ ℕ) : ‖Vec.mahlerCoefficient 1 (fun k => ι (gOf 𝔉 j Ω k)) n‖ ≤ (t ^ M) ^ n.degree := by
    have e := Vec.OverconvergentProduct.map_mahler ι 1 (gOf 𝔉 j Ω) n
    have e' := Vec.OverconvergentProduct.map_mahler (algebraMap (NormalClosureIntegers K) ℂ_[p]) 1 (gOf 𝔉 j Ω) n
    have h := g0 n
    simp only [Pi.one_apply, map_one] at e e'
    erw [← e'] at h
    obtain ⟨z, hz⟩ : (p : NormalClosureIntegers K) ^ n.degree ∣ Vec.mahlerCoefficient 1 (gOf 𝔉 j Ω) n := by
      refine pow_dvd_of_norm_algebraMap_le ?_
      exact h
    erw [← e]
    rw [hz, map_mul, map_pow, map_natCast]
    refine (norm_mul_le_of_le (norm_pow_le _ _) (hι z)).trans ?_
    rw [mul_one]; gcongr; exact hp.trans (pow_le_pow_of_le_one t0.le t1.le (by omega))
  have hm := hs.norm_mahler_centre_mul_le (ψ.comp S.π.toMonoidHom) T.1 (pow_pos t0 M).le (pow_lt_one₀ t0.le t1 (by omega))
    (hp.trans_eq (pow_mul ..)) (fun v _ => hψ _)
    (fun v a b => (deep (S.π v) (by rw [hS.ℓ_π v (one a), hS.ℓ_π _ u1]; exact b)).trans_eq (pow_mul ..))
    (by rw [eT, add_sub_cancel, MonoidHom.comp_apply]; exact (norm_eq_zero.2 (sub_self _)).trans_le (by positivity)) hg
  obtain ⟨A, -, a1, -⟩ := Vec.OverconvergentProduct.exists_sum t0 t1
    (x := fun n (_ : Unit) => Vec.mahlerCoefficient (Vec.centre 𝔉.o T.1)
      (fun k => ι (gOf 𝔉 j Ω k) * ext0 (fun v => ψ (S.π v)) (Vec.latPt (𝔉.b j) k).det) n * κ n a')
    (fun n => by rw [Filter.cofinite_eq_bot]; exact tendsto_bot) fun n e _ => (norm_mul_le_of_le (hm n) (hκ n a')).trans <| by
      rw [inv_pow, ← pow_mul, ← pow_mul, mul_inv_le_iff₀ (by positivity), ← pow_add]
      refine pow_le_pow_of_le_one t0.le t1.le ?_
      nlinarith [Nat.mul_le_mul_right n.degree (Nat.add_one_le_iff.2 hM),
        Nat.le_mul_of_pos_right (p ^ 3 * Fintype.card (Vec.Two N F))
          (Nat.pos_of_ne_zero (mt (Finsupp.degree_eq_zero_iff n).1 e))]
  exact ⟨A (), a1 ()⟩

variable {F} in
open ArtinSoluble.L.Vec ArtinSoluble.L.Vec.OverconvergentProduct in
theorem far_root (hS : S.IsUniv) (𝔉 : Vec.Frame N F) : ∀ᶠ j in atTop, ∀ (M : ℕ) (ε : ℝ) (u : Vec.Two N F → Kˣ) (R : Type)
    [NormedCommRing R] [IsUltrametricDist R] [CompleteSpace R] [NormOneClass R] (ι : NormalClosureIntegers K →+* R) (ψ : G →* R) (T : Rˣ) (t : ℝ)
    (κ : (Vec.Two N F →₀ ℕ) → Pole p (Vec.Two N F) → R),
    p ^ 3 * (Fintype.card (Vec.Two N F) + 1) < M → Vec.OverconvergentProduct.Small 𝔉 j ((p : ℝ)⁻¹ ^ (M * 2)) ε u →
    T.1 = ψ (S.π (u (.inl 𝔉.o))) - 1 → 0 < t → t < 1 → ‖T.1‖ ≤ t → ‖T⁻¹.1‖ ≤ t⁻¹ → ‖(p : R)‖ ≤ t ^ (M * 2) →
    (∀ z, ‖ι z‖ ≤ 1) → (∀ g, ‖ψ g‖ ≤ 1) →
    (∀ g, ‖(E.ℓ g).toAdd‖ ≤ (p : ℝ)⁻¹ ^ (M * 2) * ‖(E.ℓ (S.π (u (.inl 𝔉.o)))).toAdd‖ → ‖ψ g - 1‖ ≤ t ^ (M * 2)) →
    (∀ m a, ‖κ m a‖ ≤ (t ^ p ^ 3)⁻¹ ^ (Fintype.card (Vec.Two N F) + m.degree)) →
    ∀ᶠ y in S.far 𝔈 ℂ_[p], y.1.η = 1 → ∀ (φ : R →+* ℂ_[p]) (s : ℝ), Continuous φ → 0 < s → (∀ r, ‖φ r‖ ≤ ‖r‖ ^ s) →
      (∀ z, φ (ι z) = algebraMap (NormalClosureIntegers K) ℂ_[p] z) → (∀ g, φ (ψ g) = y.2 g) →
      ‖φ T.1‖ = Vec.cyc p (y.1.n / 2 - j) ∧
      ∀ m, ‖Vec.mahlerCoefficient (Vec.centre 𝔉.o (φ T.1))
        (fun k => ext0 (fun v => (sm y.1.χ v : ℂ_[p])) (Vec.latPt (𝔉.b j) k).det) m‖ ≤ (‖φ T.1‖ ^ (p ^ 3 + 1)) ^ m.degree := by
  have := Vec.CoefficientExtension₂.ultra K
  refine Filter.Eventually.of_forall fun j M ε u R _ _ _ _ ι ψ T t κ hM hs eT t0 t1 hT hT' hp hι hψ deep hκ => ?_
  have u1 := Pow.norm_of_sub_one ((hs.near (.inl 𝔉.o)).trans_lt (Pow.inv_p_lt p))
  have hr := OverconvergentProduct.far_root (𝔈 := 𝔈) (hs.near (.inl 𝔉.o)) (fun k => by
    rw [← hS.ℓ_π _ (by rw [Units.val_pow_eq_pow_val, norm_pow, u1, one_pow]), ← hS.ℓ_π _ u1]; simp) hs.main
  have hy : ∀ᶠ y in S.far 𝔈 ℂ_[p], y ∈ {x : Vec.Pt K | IsAlg x.χ ∧ 1 ≤ x.n / 2 - j ∧ ∃ a : ℚ_[p], ‖a‖ = 1 ∧
      ((sm x.χ (u (.inl 𝔉.o)) : ℂ_[p]) = Vec.ex 𝔈 (a / (p : ℚ_[p]) ^ (2 * (x.n / 2 - j))))} ×ˢ Set.univ ∧
      S.Lifts y.2 y.1.χ :=
    Filter.inter_mem (Filter.mem_inf_of_left (Filter.prod_mem_prod hr Filter.univ_mem))
      (Filter.mem_inf_of_right (Filter.mem_principal_self _))
  filter_upwards [hy] with y ⟨⟨⟨hχ, n1, a, ha, e⟩, _⟩, hl⟩ _ φ s hc s0 hφ φι φψ
  have φψ' (v : Kˣ) (h : ‖(v : K)‖ = 1) : φ (ψ (S.π v)) = y.1.χ v := (φψ _).trans (hl v h)
  have deep' (v : Kˣ) (a : ‖(v : K)‖ = 1) (b : ‖Vec.logNorm (v : K)‖ ≤ (p : ℝ)⁻¹ ^ (M * 2) * ‖Vec.logNorm (u (.inl 𝔉.o) : K)‖) :
      ‖ψ (S.π v) - 1‖ ≤ t ^ (M * 2) := deep (S.π v) (by rw [hS.ℓ_π v a, hS.ℓ_π _ u1]; exact b)
  have one {v : Kˣ} (h : ‖(v : K) - 1‖ ≤ (p : ℝ)⁻¹) := Pow.norm_of_sub_one (h.trans_lt (Pow.inv_p_lt p))
  have le {r : R} {B : ℝ} (h : ‖r‖ ≤ B) : ‖φ r‖ ≤ B ^ s := (hφ r).trans (Real.rpow_le_rpow (norm_nonneg _) h s0.le)
  have T0 : 0 < ‖φ T‖ := norm_pos_iff.2 (T.isUnit.map φ).ne_zero
  have nT : ‖φ T‖ = t ^ s := (le hT).antisymm <| by
    have := le hT'
    rwa [map_units_inv, norm_inv, Real.inv_rpow t0.le, inv_le_inv₀ T0 (by positivity)] at this
  have T1 := nT.trans_lt (Real.rpow_lt_one t0.le t1 s0)
  have le' {r : R} (h : ‖r‖ ≤ t ^ (M * 2)) : ‖φ r‖ ≤ ‖φ T‖ ^ (M * 2) := by rw [nT, Real.rpow_pow_comm t0.le]; exact le h
  have lp := le' hp
  rw [map_natCast] at lp
  have sub {v : Kˣ} (h) : ‖(sm y.1.χ v : ℂ_[p]) - φ (ψ (S.π v))‖ ≤ ‖φ T‖ ^ (M * 2) :=
    (φψ' v (one h)).symm ▸ (norm_smoothPart_sub_le hχ h).trans ((Pow.norm_p p ℂ_[p]).ge.trans lp)
  have cen := sub (hs.near (.inl 𝔉.o))
  rw [← add_sub_cancel 1 (ψ _), ← eT, map_add, map_one] at cen
  have hn : ‖φ T‖ = Vec.cyc p (y.1.n / 2 - j) := by
    refine Eq.trans (P.Phase.neq ?_).symm (Vec.norm_e_sub_one 𝔈 n1 ha)
    rw [sub_sub]; exact (e ▸ cen).trans_lt (pow_lt_self_of_lt_one₀ T0 T1 (by omega))
  have d : ‖φ T‖ ^ (M * 2) ≤ (‖φ T‖ ^ (p ^ 3 + 1)) ^ 2 := by
    rw [← pow_mul]; exact pow_le_pow_of_le_one T0.le T1.le (by rw [Nat.mul_succ] at hM; omega)
  refine ⟨hn, fun m => ?_⟩
  have := hs.norm_mahler_centre_mul_le ((Units.coeHom ℂ_[p]).comp (sm y.1.χ).toMonoidHom) (φ T) (by positivity) (pow_lt_one₀ T0.le T1 (by omega))
    (lp.trans d) (fun v h => (FarTwistSite.isOfFinOrder_smoothPart hχ (Pow.norm_of_sub_one h)).norm_eq_one.le)
    (fun v a b => (Pow.add_le (sub a) (le' (deep' v (one a) b)) (by simp)).trans d) (cen.trans d) (norm_mahler_one_le (by positivity)) m
  simp only [one_mul] at this; exact this

end ArtinAllFieldsProofs.AnalyticPairing
