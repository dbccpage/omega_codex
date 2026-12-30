import Gln.ArtinConjecture.AllFields.EveryField.Analysis.Continuation.Rules
import Gln.ArtinConjecture.AllFieldsProofs.Analysis.ContinuationTwist.TwistContinuation
import Gln.ArtinConjecture.AllFieldsProofs.Analysis.ContinuationTwist.TwistFarCharacters
import Gln.ArtinConjecture.AllFieldsProofs.Analysis.ContinuationTwist.TwistTrivialCharacter
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.ContinuationTwist
open _root_.ArtinAllFields _root_.ArtinAllFields.EF _root_.ArtinAllFields.EF.An ArtinSoluble ArtinSoluble.L ArtinSoluble.CA IsLocalRing Iwasawa Filter
open ArtinSoluble.L.Loc (Curve Model Z2)
open ArtinSoluble.L.Op (Witt)
open scoped MC
open MC (𝕆)
variable {p N : ℕ} [Fact p.Prime] [Fact (7 ≤ p)] [NeZero N] {𝔈 : Curve p} {K : PField p} [FiniteDimensional ℚ_[p] K] {R C : Type}
  [CommRing R] [IsCNL R] [PComplete p R] [Algebra (Z2 p) R]
  [NormedField C] [NormedAlgebra ℂ_[p] C] [NormedAlgebra (PadicAlgCl p) C] [IsScalarTower (PadicAlgCl p) ℂ_[p] C] [CompleteSpace C]
  {𝒯 : Torus K} {F : Model 𝔈 K} {s : Bool} {b : ℤ} {ω : Rˣ} {Θ : MC.𝔸 R 𝒯.G} {x : BanachAlgebraPoint p R C}
  {f : Chars 𝒯.G C → x.A} {w : Fin N → ℤ}

theorem Continues_twist (h : 𝒯.Continues F s b (ref R w) ω Θ x f)
    (anti : StrictAnti w) (hb : ∀ i, 1 ≤ w i + b) (η : 𝒯.G →* Rˣ) (sm : ∀ g, (η g).1 - 1 ∈ maximalIdeal R) {k : ℤ}
    (hk : ∀ z : Kˣ, ‖(z : K)‖ = 1 → (η (𝒯.S.π z) : R) = algebraMap _ R (cycPow k (z : K))) {z : Kˣ} (hz : (z : K) = p)
    (χ₀ : Chars 𝒯.G C) (e : ∀ g, x.baseRingHom₂ (η g) = algebraMap C x.A (χ₀ g)) :
    𝒯.Continues F s (b - k) (ref R (w · + k)) (ω * η (𝒯.S.π z) ^ N) (MC.tw (p := p) η Θ) x fun χ => f (χ * χ₀) := by
  obtain ⟨e₀, α, z₁, hz₁, u₀, a, k₀⟩ := h
  obtain rfl : z₁ = z := Units.ext (hz₁.trans hz.symm)
  have anti' : StrictAnti (w · + k) := fun i j hij => by simpa using anti hij
  have c := ContinuationRules.cen_ref_of_strictAnti R F anti
  have c' := ContinuationRules.cen_ref_of_strictAnti R F anti'
  obtain ⟨e', v, vu, hv, hedge⟩ := RulesTwistExt.ext_twist c c' ContinuationRules.support_reference_subset η sm (ReferenceWeightShift.ref_add_eq_twist 𝒯.S η hk w) e₀
  have hη' := RulesTwistTwo.small' sm
  generalize 𝒯.E.spec (algebraMap R (𝕆 R)) _ = l at a k₀
  rw [ContinuationRules.comp_reference ContinuationRules.z2_𝕆] at a
  obtain ⟨v₁, v₁u, hv₁, a₁⟩ := ArtinAllFields.EF.An.IsScal.twist a x.pt anti hb _ hη' χ₀ (fun g => e g) (RulesTwistCont.unitsMap_comp_eq_algebraMap_cycPow hk)
  obtain ⟨α', ua'⟩ := EF.Op.mu_unit F s 𝒯.S R c'.cont ContinuationRules.support_reference_subset (g := 1) (c'.one ▸ isUnit_one)
  refine ContinuationRules.continues_of c'.cont e' (α := α') hz ua' (l := 𝒯.E.twist _ hη' l * v₁)
    (c := fun y => tn F s (x.baseRingHom₂ ∘ ref R w) ⟨y.n, y.η, ArtinSoluble.L.Loc.algHom (fun _ => k) * y.χ⟩ α) ?_ ?_
  · rw [ContinuationRules.comp_reference ContinuationRules.z2_𝕆]; exact a₁
  · rw [hedge]
    have hv1 := RulesTwistCont.v_eq anti anti' sm hv hv₁ ua'
    have prod : 𝒯.E.twist _ hη' l * v₁ * (𝒯.E.spec (algebraMap R (𝕆 R)) (Ring.inverse v) * 𝒯.E.twist _ hη' (e₀.m.edge e₀.θ)) =
        𝒯.E.twist _ hη' (l * e₀.m.edge e₀.θ) := by
      have : 𝒯.E.spec (algebraMap R (𝕆 R)) v * 𝒯.E.spec (algebraMap R (𝕆 R)) (Ring.inverse v) = 1 := by
        rw [← map_mul, Ring.mul_inverse_cancel v vu, map_one]
      rw [hv1, map_mul]
      linear_combination (𝒯.E.twist _ hη' l * 𝒯.E.twist _ hη' (e₀.m.edge e₀.θ)) * this
    rcases subsingleton_or_nontrivial x.A with hA | hA
    · refine ⟨fun m _ U _ _ ε hε => ⟨0, fun χ _ => by simp [Subsingleton.elim (f (χ * χ₀) - _) 0, hε.le]⟩,
        fun m _ r _ => ⟨0, fun χ _ => by simp [Subsingleton.elim (f (χ * χ₀)) 0]⟩, ?_, Filter.Eventually.of_forall fun _ => Subsingleton.elim _ _⟩
      rw [prod]; exact Edge.isOver_twist _ _ _ k₀.isOver
    have h0 : χ₀ ∈ hyp C 𝒯.S.π (cmType K s) (fun _ => k) := RulesTwistCont.character_mem_weightHyperplane (ι := x.baseRingHom₂) (fun z => x.pt.z2 z) hk e _
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro m hm
      have : NormedAlgebra ℚ_[p] C := .restrictScalars ℚ_[p] ℂ_[p] C
      have : IsUltrametricDist C := .of_normedAlgebra ℚ_[p]
      refine RulesTwistHol.holOn_mul (k₀.hol (m + fun _ => k) (fun σ hσ => ?_)) χ₀ (fun χ hχ => Runge.hyp_mul hχ h0)
      have := hm σ hσ
      simp only [Pi.add_apply]; omega
    · intro m hm r hr
      have : NormedAlgebra ℚ_[p] C := .restrictScalars ℚ_[p] ℂ_[p] C
      have : IsUltrametricDist C := .of_normedAlgebra ℚ_[p]
      obtain ⟨r₀, hr₀, h1⟩ := RulesTwistCont.exists_norm_character_sub_one_le x.pt.point hη' (χ₀ := χ₀) (fun g => e g)
      obtain ⟨M, hM⟩ := k₀.bdd (m + fun _ => k) (fun σ hσ => by have := hm σ hσ; simp only [Pi.add_apply]; omega) (max r r₀) (max_lt hr hr₀)
      refine ⟨M, fun χ ⟨hχ, hb⟩ => hM _ ⟨Runge.hyp_mul hχ h0, Chars.mul_mem_ball (max_lt hr hr₀)
        (fun d hd => (hb d hd).trans (le_max_left _ _)) (fun d _ => (h1 d).trans (le_max_right _ _))⟩⟩
    · rw [prod]; exact Edge.isOver_twist _ _ _ k₀.isOver
    · have : NormedAlgebra ℚ_[p] C := .restrictScalars ℚ_[p] ℂ_[p] C
      have : IsUltrametricDist C := .of_normedAlgebra ℚ_[p]
      have hΦ : Filter.Tendsto (fun y : Vec.Pt K × Chars 𝒯.G C =>
          (({ n := y.1.n, η := y.1.η, χ := ArtinSoluble.L.Loc.algHom (fun _ => k) * y.1.χ } : Vec.Pt K), y.2 * χ₀))
          (farOn C 𝔈 𝒯.S s (b - k)) (farOn C 𝔈 𝒯.S s b) := by
        obtain ⟨r₀, hr₀, h1⟩ := RulesTwistCont.exists_norm_character_sub_one_le x.pt.point hη' (χ₀ := χ₀) (fun g => e g)
        have ca := RulesTwistCont.character_apply_unit_eq_algHom (ι := x.baseRingHom₂) (fun z => x.pt.z2 z) hk e
        have hc : ∀ u : Kˣ, ‖(u : K)‖ = 1 → ‖(ArtinSoluble.L.Loc.algHom (K := K) (fun _ => k) u : ℂ_[p]) - 1‖ < 1 := fun u hu => by
          have := h1 (𝒯.S.π u)
          rw [ca u hu, ← map_one (algebraMap ℂ_[p] C), ← map_sub, norm_algebraMap'] at this
          exact this.trans_lt hr₀
        have hD : ∀ d ∈ 𝒯.E.D, 𝒯.E.ℓ d = 1 → χ₀ d = 1 := RulesTwistRoot.character_eq_one_of_norm_eq_one hr₀ h1 ca
        have base : farOn C 𝔈 𝒯.S s (b - k) ≤ Vec.far 𝔈 K ×ˢ 𝒯.E.near C := inf_le_left.trans inf_le_left
        have alg : ∀ᶠ y in farOn C 𝔈 𝒯.S s (b - k), ArtinSoluble.L.Loc.IsAlg y.1.χ :=
          tendsto_fst.mono_left base |>.eventually (Vec.eventually_far.2 fun j => ⟨0, fun x _ hx => hx.isAlg⟩)
        refine tendsto_inf.2 ⟨tendsto_inf.2 ⟨((RulesTwistFar.tendsto_far k hc).comp (tendsto_fst.mono_left base)).prodMk
          ((RulesTwistFar.tendsto_near hr₀ h1 hD).comp (tendsto_snd.mono_left base)), tendsto_principal.2 ?_⟩, tendsto_principal.2 ?_⟩
        · filter_upwards [mem_inf_of_left (mem_inf_of_right (mem_principal_self _))] with y hy
          intro u hu
          simp only [ContinuousMonoidHom.mul_apply, Units.val_mul, map_mul]
          rw [hy u hu, ca u hu, mul_comm]
        · filter_upwards [mem_inf_of_right (mem_principal_self _), alg] with y hy ha
          refine ⟨hy.1, fun σ hσ => ?_⟩
          rw [((ArtinSoluble.L.Loc.isAlg_algHom (K := K) (fun _ => k)).1.mul ha).2, (ArtinSoluble.L.Loc.isAlg_algHom (K := K) _).2]
          have := hy.2 σ hσ
          simp only [Pi.add_apply]; omega
      have hv := Edge.val_twist 𝒯.E x.pt.point (x := l * e₀.m.edge e₀.θ) _ hη' χ₀ (fun g => e g) k₀.isOver
      have evf (r : R) (g : 𝒯.G) (χ : Chars 𝒯.G C) : ev x.ι (r • of (𝕆 R) g) χ = x.baseRingHom₂ r * algebraMap C x.A (χ g) := by
        rw [Algebra.smul_def, IsScalarTower.algebraMap_apply R (𝕆 R) (MC.𝔸 R 𝒯.G)]
        have := (x.pt.point.evHom χ).map_mul (algebraMap (𝕆 R) (MC.𝔸 R 𝒯.G) (algebraMap R (𝕆 R) r)) (of (𝕆 R) g)
        simp only [IsPoint.evHom_apply] at this
        rw [this, ev_of]
        erw [ev_algebraMap]
        rfl
      filter_upwards [hΦ.eventually k₀.value, MeasureScalarRules.of_near hv] with y h1 h2
      rw [prod, h2, mul_comm χ₀ y.2, h1, evf, evf]
      congr 2
      simp only [ContinuousMonoidHom.mul_apply, Units.val_mul, map_mul, map_pow, Units.val_pow_eq_pow_val, e]
      ring

end ArtinAllFieldsProofs.ContinuationTwist
