import Gln.ArtinConjecture.AllFieldsProofs.Analysis.AnalyticPairing.LocalFamilyVector
import Gln.ArtinConjecture.AllFieldsProofs.Analysis.AnalyticPairing.LocalValueHomogeneity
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

theorem frame_value_monom (𝔉 : Vec.Frame N F) : ∃ (W : Vec.Pt K → ℤ → ℂ_[p]ˣ) (ε : ℕ → (NormalClosureIntegers K)ˣ),
    (∀ᶠ x in Vec.far 𝔈 K, (W x 0 : ℂ_[p]) = Vec.fac F (ArtinAllFields.EF.Op.triv N) x) ∧
    ∀ᶠ j in atTop, ∃ c : (Z2 p)ˣ, ∀ᶠ x in Vec.far 𝔈 K, x.η = 1 →
      ∀ (T : ℂ_[p]) (κ : (Vec.Two N F →₀ ℕ) → Pole p (Vec.Two N F) → ℂ_[p]),
      ‖T‖ = Vec.cyc p (x.n / 2 - j) → Vec.IsWeilKernel 𝔈 𝔉.ω 𝔉.o 𝔉.γ T (𝔉.g j) κ →
      (∀ m, ‖Vec.mahlerCoefficient (Vec.centre 𝔉.o T)
          (fun k => ext0 (fun u => (sm x.χ u : ℂ_[p])) (Vec.latPt (𝔉.b j) k).det) m‖ ≤ (‖T‖ ^ (p ^ 3 + 1)) ^ m.degree) →
      ∀ a ∈ Vec.cpt K N, ∀ b ∈ Vec.cpt K N, ∀ (m : Emb p K → Fin N → Fin N → ℕ) (D : Emb p K → ℤ),
        (∀ σ, (N : ℤ) + D σ ≤ integerWeights x.χ σ) → ∀ Ω : GL (Fin N) K × GL (Fin N) K → NormalClosureIntegers K,
        algebraMap _ ℂ_[p] ∘ Ω = stdFn 𝔉 j a b m D → ∃ V : C.Rec.M p (Vec.Two N F),
          (∀ α β, V (pp F α β) = algebraMap (NormalClosureIntegers K) ℂ_[p] (ε j) * W x (deg m D) * TensorOperatorValue F true (stdFn 𝔉 j a b m D) x α β) ∧
          ∀ a', HasSum (fun n => Vec.mahlerCoefficient (Vec.centre 𝔉.o T)
            (fun k => algebraMap (NormalClosureIntegers K) ℂ_[p] (gOf 𝔉 j Ω k) * ext0 (fun v => (x.χ v : ℂ_[p])) (Vec.latPt (𝔉.b j) k).det) n *
              κ n a') (Vec.inc c.1 * 𝔈.pull (𝔉.change (-j)) V a') := by
  classical
  obtain ⟨B, hB0, hBpin, hBr⟩ := Frame.monomial_product_formula F 𝔉
  have p0 : (p : ℂ_[p]) ≠ 0 := NeZero.ne _
  have hfar : ∀ᶠ x in Vec.far 𝔈 K, IsAlg x.χ := Vec.eventually_far.2 fun _ => ⟨0, fun _ _ h => h.isAlg⟩
  obtain ⟨Wv, hWv⟩ : ∃ Wv : Vec.Pt K → ℤ → ℂ_[p], ∀ x k, Wv x k = Vec.gauss F x ^ N *
      (p : ℂ_[p]) ^ (((x.n / 2 * Fintype.card (Vec.Two N F) : ℕ) : ℤ) + (x.n : ℤ) * (N * ∑ σ, integerWeights x.χ σ + k - N * N * Fintype.card (Emb p K))) / B x k :=
    ⟨_, fun _ _ => rfl⟩
  have Wv0 : ∀ x k, IsAlg x.χ → Wv x k ≠ 0 := fun x k h => by
    rw [hWv]
    exact div_ne_zero (mul_ne_zero (pow_ne_zero _ (Vec.FarTwistSite.fin_gauss F h).isUnit.ne_zero) (zpow_ne_zero _ p0)) (hB0 x k)
  obtain ⟨W, hW⟩ : ∃ W : Vec.Pt K → ℤ → ℂ_[p]ˣ, ∀ x k, IsAlg x.χ → (W x k : ℂ_[p]) = Wv x k :=
    ⟨fun x k => if h : Wv x k ≠ 0 then Units.mk0 _ h else 1, fun x k h => by dsimp only; rw [dif_pos (Wv0 x k h), Units.val_mk0]⟩
  refine ⟨W, fun _ => 1, ?_, ?_⟩
  · filter_upwards [hBpin, hfar] with x hpin halg
    rw [hW x 0 halg, hWv, div_eq_iff (hB0 x 0), mul_comm _ (B x 0), hpin]
    congr 2
    push_cast
    ring
  · filter_upwards [Frame.setting_at F 𝔉, Frame.lattice_eq F 𝔉] with j ⟨c, hc⟩ hlat
    refine ⟨c, ?_⟩
    filter_upwards [hc, hBr j, hfar] with x hcx hbx halg hη T κ hT hκ hh a ha b hb m D hD Ω hΩ
    obtain ⟨mm, hm, hn, hS⟩ := hcx hη halg
    have n2 : x.n / 2 = mm + j := by omega
    rw [n2, Nat.add_sub_cancel] at hT
    obtain ⟨M, Ψ, per, hWr, eΨ, hΨ, hu, hΨc⟩ := hS T hT κ hκ hh
    obtain ⟨n, C, f, f', hsp⟩ := Frame.exists_split (Frame.monQ a b m)
    obtain ⟨w, hw⟩ : ∃ w : Emb p K → ℕ, w = fun σ => (integerWeights x.χ σ - D σ - N).toNat := ⟨_, rfl⟩
    have hwσ : ∀ σ, (w σ : ℤ) = integerWeights x.χ σ - D σ - N := fun σ => by
      rw [hw]; exact Int.toNat_of_nonneg (by linarith [hD σ])
    have hwt : (fun σ => ((w σ + N : ℕ) : ℤ)) = fun σ => integerWeights x.χ σ - D σ := by
      funext σ; push_cast; rw [hwσ]; ring
    obtain ⟨hP, hd⟩ := Frame.sum_numerator_operator_of_split F (Frame.monQ a b m) w (fun σ => ∑ i, ∑ i', m σ i i')
      (FrameAsm.monomialPolynomial_isHomogeneous a b m) C f f' hsp
    obtain ⟨d, hdd⟩ : ∃ d : ℕ, d = ∑ σ, (N * w σ + ∑ i, ∑ i', m σ i i') := ⟨_, rfl⟩
    have hdZ : (d : ℤ) = N * ∑ σ, integerWeights x.χ σ + deg m D - N * N * Fintype.card (Emb p K) := by
      rw [hdd, deg]
      push_cast
      simp only [hwσ, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.mul_sum, Finset.sum_const,
        Finset.card_univ, nsmul_eq_mul]
      ring
    have J0 := Vec.det_jacobian_ne_zero (Vec.Val.idx N F) (b := 𝔉.b j)
      (𝔉.linearIndependent.units_smul fun _ => .mk0 ((p : ℚ_[p]) ^ (2 * j)) (pow_ne_zero _ (NeZero.ne _)))
    have hva := Frame.value_aux_mixed F 𝔉 j hm hT hκ
      (h := fun k => ext0 (fun u => (sm x.χ u : ℂ_[p])) (Vec.latPt (𝔉.b j) k).det) per hWr hh eΨ hΨ hu w C f f'
      (Frame.latticePolynomial (Frame.monQ a b m) w) d hP (hdd ▸ hd)
      (c := ((p : ℂ_[p]) ^ (2 * (mm + j))) ^ (Fintype.card (Vec.Two N F) + d) / (Vec.jacobian (Vec.Val.idx N F) (𝔉.b j)).det)
      (by rw [div_mul_cancel₀ _ J0, ← mul_pow, mul_inv_cancel₀ (pow_ne_zero _ p0), one_pow])
    have inc0 : Vec.inc c.1 ≠ 0 := (c.isUnit.map Vec.inc).ne_zero
    have g0 : Vec.gauss F x ≠ 0 := (Vec.FarTwistSite.fin_gauss F halg).isUnit.ne_zero
    have A0 : ((algHom D (Matrix.GeneralLinearGroup.det (a * b)) : ℂ_[p])) ≠ 0 := Units.ne_zero _
    have q0 : (p : Q2 p) ≠ 0 := NeZero.ne _
    have ec : 𝔈.pull (𝔉.change mm) = 𝔈.pull (𝔉.change (-j)) * Vec.dil N F x.n := by
      rw [Vec.dil, ← 𝔈.pull_mul (Matrix.isUnit_diagonal.2 (Pi.isUnit_iff.2 fun _ => (pow_ne_zero _ q0).isUnit)) (𝔉.isUnit_change _),
        ← Matrix.smul_eq_diagonal_mul, Vec.Frame.change, Vec.Frame.change, smul_smul, ← zpow_natCast, ← zpow_add₀ q0, n2,
        Nat.cast_add, add_neg_cancel_right]
    refine ⟨((algHom D (Matrix.GeneralLinearGroup.det (a * b)) : ℂ_[p]) *
        (((p : ℂ_[p]) ^ (2 * (mm + j))) ^ (Fintype.card (Vec.Two N F) + d) / (Vec.jacobian (Vec.Val.idx N F) (𝔉.b j)).det) /
        Vec.inc c.1) • Vec.dil N F x.n (Frame.mPol F Ψ C f f' fun σ => ((w σ + N : ℕ) : ℤ)), ?_, ?_⟩
    · intro α β
      have hb := hbx hη a b m D hD C f f' hsp Ψ hΨ hu _ hΨc α β
      rw [← hwt] at hb
      rw [hW x _ halg, hWv, Units.val_one, map_one, one_mul, ZeroAtInftyContinuousMap.smul_apply, smul_eq_mul]
      have B0 := hB0 x (deg m D)
      have hx : ((Vec.dil N F x.n) (Frame.mPol F Ψ C f f' fun σ => ((w σ + N : ℕ) : ℤ))) (pp F α β) =
          Vec.inc c.1 * (Vec.jacobian (Vec.Val.idx N F) (𝔉.b j)).det * Vec.gauss F x ^ N /
            (p : ℂ_[p]) ^ (x.n / 2 * Fintype.card (Vec.Two N F)) * TensorOperatorValue F true (stdFn 𝔉 j a b m D) x α β /
            (B x (deg m D) * (algHom D (Matrix.GeneralLinearGroup.det (a * b)) : ℂ_[p])) := by
        rw [hb]; field_simp
      rw [hx, show (((x.n / 2 * Fintype.card (Vec.Two N F) : ℕ) : ℤ) + (x.n : ℤ) * (N * ∑ σ, integerWeights x.χ σ + deg m D - N * N * Fintype.card (Emb p K))) =
          ((x.n / 2 * Fintype.card (Vec.Two N F) + x.n * d : ℕ) : ℤ) by push_cast; rw [hdZ], zpow_natCast, n2, hn]
      field_simp
      ring
    · intro a'
      have hs := (hva a').mul_left (algHom D (Matrix.GeneralLinearGroup.det (a * b)) : ℂ_[p])
      have hfun : (fun k : Vec.Two N F →₀ ℕ => algebraMap (NormalClosureIntegers K) ℂ_[p] (gOf 𝔉 j Ω k) *
          ext0 (fun v => (x.χ v : ℂ_[p])) (Vec.latPt (𝔉.b j) k).det) = fun k : Vec.Two N F →₀ ℕ =>
          (algHom D (Matrix.GeneralLinearGroup.det (a * b)) : ℂ_[p]) * (ext0 (fun u => (sm x.χ u : ℂ_[p]))
            (Vec.latPt (𝔉.b j) k).det * Frame.latticePolynomial (Frame.monQ a b m) w (Vec.latPt (𝔉.b j) k)) := by
        funext k
        rw [hlat a ha b hb m D Ω hΩ x hD k, hw]
        ring
      rw [hfun]
      refine (congrArg₂ (fun (g : (Vec.Two N F →₀ ℕ) → ℂ_[p]) (s : ℂ_[p]) => HasSum g s) (funext fun n' => ?_) ?_).mp hs
      · rw [FrameAsm.mahlerCoeff_mul_left]
        ring
      · rw [ec, ContinuousLinearMap.mul_apply, map_smul, ZeroAtInftyContinuousMap.smul_apply,
          ZeroAtInftyContinuousMap.smul_apply, smul_eq_mul, smul_eq_mul]
        field_simp

end ArtinAllFieldsProofs.AnalyticPairing
