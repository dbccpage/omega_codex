import Gln.ArtinConjecture.AllFieldsProofs.EveryField.TwistedOrder.LeadingTerm.IdentityPrinciple
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.BoundaryRing.Characters
import Gln.ArtinConjecture.SolubleLayers.PadicPeriods.PolydiscCharacters
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.RetractionTameTwist
open Filter Topology ArtinAllFields.EF.An ArtinSoluble ArtinSoluble.L

section
variable {p : ℕ} [Fact p.Prime] {C : Type} [NormedField C] [NormedAlgebra ℚ_[p] C] [IsUltrametricDist C] [CompleteSpace C]

theorem exists_padicInt_char_ofAdd_one_eq {z : C} (hz : ‖z‖ < 1) : ∃ χ : Chars (Multiplicative ℤ_[p]) C, (χ (.ofAdd 1) : C) = 1 + z := by
  obtain ⟨κ, hc, h1⟩ := P.Disc.exists_addChar (p := p) hz
  exact ⟨Chars.ofHom κ.toMonoidHom (hc.comp continuous_toAdd), h1⟩

theorem padicInt_char_ext_ofAdd_one {χ ψ : Chars (Multiplicative ℤ_[p]) C} (h : (χ (.ofAdd 1) : C) = ψ (.ofAdd 1)) : χ = ψ := by
  refine Chars.ext_val fun y => ?_
  have := (PadicInt.denseRange_natCast (p := p)).equalizer (g := fun x => (χ (.ofAdd x) : C)) (h := fun x => (ψ (.ofAdd x) : C))
    ((Chars.continuous_val χ).comp continuous_ofAdd) ((Chars.continuous_val ψ).comp continuous_ofAdd)
    (funext fun n => by
      simp only [Function.comp_apply]
      rw [← nsmul_one, ofAdd_nsmul, map_pow, map_pow, Units.val_pow_eq_pow_val, Units.val_pow_eq_pow_val, h])
  exact congrFun this y.toAdd

variable [NormedAlgebra (PadicAlgCl p) C]

theorem lead_box {s : ℕ} {h : Chars (Multiplicative (Fin s → ℤ_[p])) C → C}
    (hh : ∀ ρ : ℝ, ρ < 1 → Chars.Approx (Chars.ball C .univ ρ) h) (ζ : Chars (Multiplicative ℤ_[p]) C)
    (hζ : ∀ n : ℕ, 0 < n → ζ (.ofAdd 1) ^ n ≠ 1)
    (hz : ∀ (c : Fin s → ℤ_[p]) (V : Chars (Multiplicative (Fin s → ℤ_[p])) C),
      (∀ y, V y = ζ (.ofAdd (∑ i, c i * y.toAdd i))) → h V = 0) :
    ∀ V, h V = 0 := by
  suffices key : ∀ (J : Finset (Fin s)) (V : Chars (Multiplicative (Fin s → ℤ_[p])) C),
      (∀ i ∉ J, ∃ c : ℤ_[p], ∀ x, V (.ofAdd (Pi.single i x)) = ζ (.ofAdd (c * x))) → h V = 0 from
    fun V => key .univ V fun i hi => absurd (Finset.mem_univ i) hi
  intro J
  induction J using Finset.induction with
  | empty =>
    intro V hV
    choose c hc using fun i => hV i (Finset.notMem_empty i)
    refine hz c V fun y => ?_
    have hy : y = ∏ i, Multiplicative.ofAdd (Pi.single i (y.toAdd i)) := by
      rw [← ofAdd_sum, Finset.univ_sum_single, ofAdd_toAdd]
    conv_lhs => rw [hy]
    rw [map_prod, ofAdd_sum, map_prod]
    exact Finset.prod_congr rfl fun i _ => hc i _
  | insert j J hj ih =>
    intro V hV
    let emb : Multiplicative ℤ_[p] →ₜ* Multiplicative (Fin s → ℤ_[p]) :=
      { toFun := fun x => .ofAdd (Pi.single j x.toAdd)
        map_one' := by simp
        map_mul' := fun a b => by simp [Pi.single_add, ofAdd_add]
        continuous_toFun := continuous_ofAdd.comp ((continuous_single (A := fun _ : Fin s => ℤ_[p]) j).comp continuous_toAdd) }
    let pr : Multiplicative (Fin s → ℤ_[p]) →ₜ* Multiplicative ℤ_[p] := IsFiniteZpModule.coord j
    let V₀ := V / (V.comp emb).comp pr
    let θ : C → Chars (Multiplicative ℤ_[p]) C := fun z => if hz : ‖z‖ < 1 then (exists_padicInt_char_ofAdd_one_eq hz).choose else 1
    have θ1 : ∀ z : C, ‖z‖ < 1 → (θ z (.ofAdd 1) : C) = 1 + z := fun z hz => by
      simp only [θ, dif_pos hz]; exact (exists_padicInt_char_ofAdd_one_eq hz).choose_spec
    let z₁ : C := (V.comp emb (.ofAdd 1) : C) - 1
    have z₁lt : ‖z₁‖ < 1 := Chars.norm_sub_one_lt (p := p) _ _
    have hV₁ : V = V₀ * (θ z₁).comp pr := by
      have : θ z₁ = V.comp emb := padicInt_char_ext_ofAdd_one (by rw [θ1 _ z₁lt]; exact add_sub_cancel _ _)
      rw [this]; exact (div_mul_cancel _ _).symm
    let r : C := if ‖(p : C)‖ ≤ ‖z₁‖ then z₁ else (p : C)
    have pp : 0 < ‖(p : C)‖ := by rw [Pow.norm_p]; exact Pow.inv_p_pos p
    have rlt : ‖r‖ < 1 := by
      simp only [r]; split_ifs
      · exact z₁lt
      · rw [Pow.norm_p]; exact Pow.inv_p_lt p
    have rge : ‖z₁‖ ≤ ‖r‖ := by
      simp only [r]; split_ifs with hr
      · exact le_rfl
      · exact (not_le.1 hr).le
    have rge' : ‖(p : C)‖ ≤ ‖r‖ := by
      simp only [r]; split_ifs with hr
      · exact hr
      · exact le_rfl
    have r0 : r ≠ 0 := norm_pos_iff.1 (pp.trans_le rge')
    obtain ⟨ρ₀, -, ρ₀lt, V₀mem⟩ := Chars.exists_ball (p := p) V₀
    have ρlt : max ρ₀ ‖r‖ < 1 := max_lt ρ₀lt rlt
    have θmem : ∀ z : C, ‖z‖ ≤ ‖r‖ → θ z ∈ Chars.ball C .univ ‖r‖ := fun z hz g _ =>
      closure_minimal (t := {x : ℤ_[p] | ‖(θ z (.ofAdd x) : C) - 1‖ ≤ ‖r‖}) (Set.range_subset_iff.2 fun n => by
        show ‖_‖ ≤ _
        rw [← nsmul_one, ofAdd_nsmul, map_pow, Units.val_pow_eq_pow_val]
        exact Pow.pow_sub_one_le rlt.le (by rw [θ1 z (hz.trans_lt rlt), add_sub_cancel_left]; exact hz) n)
      (isClosed_le (((Chars.continuous_val (θ z)).comp continuous_ofAdd).sub continuous_const).norm continuous_const)
      (PadicInt.denseRange_natCast (p := p) g.toAdd)
    have mem : ∀ z : C, ‖z‖ ≤ ‖r‖ → V₀ * (θ z).comp pr ∈ Chars.ball C .univ (max ρ₀ ‖r‖) := fun z hz =>
      Chars.mul_mem_ball ρlt (Chars.ball_mono (le_max_left _ _) V₀mem)
        (Chars.ball_mono (le_max_right _ _) (Chars.comp_mem_ball (D := Set.univ) (fun _ _ => trivial) (θmem z hz)))
    have pol : ∀ k : ℕ, ∃ P : Polynomial C, ∀ z : C, ‖z‖ ≤ ‖r‖ → ‖h (V₀ * (θ z).comp pr) - P.eval z‖ ≤ 1 / ((k : ℝ) + 1) := fun k => by
      have e0 : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
      obtain ⟨a, ha⟩ := hh _ ρlt _ e0
      let B : ℝ := 1 + ∑ g ∈ a.support, ‖a g‖
      have B0 : 0 < B := by positivity
      have near : ∀ g : Multiplicative (Fin s → ℤ_[p]), ∃ n : ℕ,
          ∀ z : C, ‖z‖ ≤ ‖r‖ → ‖(θ z (.ofAdd (g.toAdd j)) : C) - (1 + z) ^ n‖ ≤ 1 / ((k : ℝ) + 1) / B := fun g => by
        have ev := (Chars.affinoid_ball (p := p) (G := Multiplicative ℤ_[p]) (C := C) rlt).equi _ (div_pos e0 B0)
        have tt : Tendsto (fun x : ℤ_[p] => Multiplicative.ofAdd (g.toAdd j - x)) (𝓝 (g.toAdd j)) (𝓝 1) :=
          Continuous.tendsto' (continuous_ofAdd.comp (continuous_const.sub continuous_id)) _ _ (by simp)
        obtain ⟨U, hU, hUo, hUg⟩ := mem_nhds_iff.1 (tt.eventually ev)
        obtain ⟨n, hn⟩ := (PadicInt.denseRange_natCast (p := p)).exists_mem_open hUo ⟨_, hUg⟩
        refine ⟨n, fun z hz => ?_⟩
        have hd := hU hn (θ z) (θmem z hz)
        have en : (θ z (.ofAdd (n : ℤ_[p])) : C) = (1 + z) ^ n := by
          rw [← nsmul_one, ofAdd_nsmul, map_pow, Units.val_pow_eq_pow_val, θ1 z (hz.trans_lt rlt)]
        have : (θ z (.ofAdd (g.toAdd j)) : C) - (1 + z) ^ n = (θ z (.ofAdd (n : ℤ_[p])) : C) * ((θ z (.ofAdd (g.toAdd j - (n : ℤ_[p]))) : C) - 1) := by
          rw [mul_sub, mul_one, ← Units.val_mul, ← map_mul, ← ofAdd_add, add_sub_cancel, en]
        rw [this, norm_mul, Chars.norm_eq_one, one_mul]
        exact hd
      choose n hn using near
      refine ⟨∑ g ∈ a.support, Polynomial.C ((V₀ g : C) * a g) * (1 + Polynomial.X) ^ n g, fun z hz => ?_⟩
      have e1 : ‖Chars.poly a (V₀ * (θ z).comp pr) - (∑ g ∈ a.support, Polynomial.C ((V₀ g : C) * a g) * (1 + Polynomial.X) ^ n g).eval z‖
          ≤ 1 / ((k : ℝ) + 1) := by
        rw [Polynomial.eval_finsetSum, Chars.poly, Finsupp.sum, ← Finset.sum_sub_distrib]
        refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg e0.le fun g hg => ?_
        have : ((V₀ * (θ z).comp pr) g : C) • a g - (Polynomial.C ((V₀ g : C) * a g) * (1 + Polynomial.X) ^ n g).eval z
            = (V₀ g : C) * a g * ((θ z (.ofAdd (g.toAdd j)) : C) - (1 + z) ^ n g) := by
          simp [pr]; ring
        rw [this, norm_mul, norm_mul, Chars.norm_eq_one, one_mul]
        calc ‖a g‖ * _ ≤ B * (1 / ((k : ℝ) + 1) / B) := by
              refine mul_le_mul ?_ (hn g z hz) (norm_nonneg _) B0.le
              exact (Finset.single_le_sum (f := fun g => ‖a g‖) (fun i _ => norm_nonneg _) hg).trans (le_add_of_nonneg_left zero_le_one)
          _ = 1 / ((k : ℝ) + 1) := mul_div_cancel₀ _ B0.ne'
      exact Pow.add_le (ha _ (mem z hz)) e1 (sub_add_sub_cancel _ _ _).symm
    choose P hP using pol
    have u : TendstoUniformlyOn (fun k z => (P k).eval z) (fun z => h (V₀ * (θ z).comp pr)) atTop (Metric.closedBall 0 ‖r‖) := by
      refine Metric.tendstoUniformlyOn_iff.2 fun ε e => ?_
      filter_upwards [tendsto_one_div_add_atTop_nhds_zero_nat.eventually_lt_const e] with k hk z hz
      rw [dist_eq_norm]
      exact (hP k z (mem_closedBall_zero_iff.1 hz)).trans_lt hk
    have acc : ∃ᶠ z in 𝓝[≠] (0 : C), h (V₀ * (θ z).comp pr) = 0 := by
      let w : ℕ → C := fun m => (ζ (.ofAdd 1) : C) ^ p ^ m - 1
      have tw : Tendsto w atTop (𝓝 0) := by
        refine Metric.nhds_basis_closedBall.tendsto_right_iff.2 fun ε e => ?_
        obtain ⟨ρ, -, hρ, hm⟩ := Chars.exists_ball (p := p) ζ
        filter_upwards [Pow.eventually_pow p C hρ e] with m hm'
        simpa [w] using hm' _ (hm _ trivial)
      have ne : ∀ m, w m ≠ 0 := fun m hm => hζ (p ^ m) (pow_pos (Fact.out : p.Prime).pos m)
        (Units.ext (by simpa [w, sub_eq_zero] using hm))
      refine (tendsto_nhdsWithin_iff.2 ⟨tw, .of_forall ne⟩).frequently (Eventually.frequently ?_)
      filter_upwards [tw.norm.eventually_lt_const (u := 1) (by simp)] with m hm
      refine ih _ fun i hi => ?_
      by_cases hij : i = j
      · subst hij
        refine ⟨(p : ℤ_[p]) ^ m, fun x => ?_⟩
        let mm : Multiplicative ℤ_[p] →ₜ* Multiplicative ℤ_[p] :=
          { toFun := fun y => y ^ (p ^ m)
            map_one' := one_pow _
            map_mul' := fun a b => mul_pow a b _
            continuous_toFun := continuous_pow _ }
        have e1 : θ (w m) = ζ.comp mm := padicInt_char_ext_ofAdd_one (by
          rw [θ1 _ hm]
          show 1 + w m = ((ζ ((Multiplicative.ofAdd (1 : ℤ_[p])) ^ (p ^ m)) : Cˣ) : C)
          rw [map_pow, Units.val_pow_eq_pow_val]
          simp [w])
        have e2 : V₀ (.ofAdd (Pi.single i x)) = 1 := by
          show V _ * (V (emb (pr (.ofAdd (Pi.single i x)))))⁻¹ = 1
          have : emb (pr (.ofAdd (Pi.single i x))) = .ofAdd (Pi.single i x) := by
            show Multiplicative.ofAdd ((Pi.single i ((Pi.single i x : Fin s → ℤ_[p]) i)) : Fin s → ℤ_[p]) = _
            rw [Pi.single_eq_same]
          rw [this, mul_inv_cancel]
        have e3 : (θ (w m)).comp pr (.ofAdd (Pi.single i x)) = θ (w m) (.ofAdd x) := by simp [pr]
        show V₀ _ * (θ (w m)).comp pr _ = _
        rw [e2, one_mul, e3, e1]
        show ζ ((Multiplicative.ofAdd x) ^ (p ^ m)) = _
        rw [← ofAdd_nsmul, nsmul_eq_mul, Nat.cast_pow]
      · obtain ⟨c, hc⟩ := hV i (by simp [hij, hi])
        refine ⟨c, fun x => ?_⟩
        rw [← hc x]
        have e4 : pr (.ofAdd (Pi.single i x)) = 1 := by simp [pr, Pi.single_eq_of_ne (Ne.symm hij)]
        show (V _ * (V (emb (pr (.ofAdd (Pi.single i x)))))⁻¹) * θ (w m) (pr (.ofAdd (Pi.single i x))) = _
        rw [e4, map_one, map_one, map_one, inv_one, mul_one, mul_one]
    rw [hV₁]
    exact lead_line (p := p) r0 u (by simp) acc z₁ rge

end
end ArtinAllFieldsProofs.RetractionTameTwist
