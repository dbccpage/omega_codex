import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.RankOneSenTheory.AbelRelation.CoboundaryVanishing

namespace AbsoluteGrothendieck.AbelRelationTateTwists.AbelRelation₅

open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal Polynomial

noncomputable section

variable {p : ℕ} [Fact p.Prime]

def galoisPadicAlgHom (τ : padicInertiaSubgroup p) : ℂ_[p] →ₐ[ℚ_[p]] ℂ_[p] :=
  { (AbsoluteGrothendieck.PadicGaloisTowers.TateBoundOpenSubgroup.inertiaAlgHom τ : ℂ_[p] →+* ℂ_[p]) with
    commutes' := fun q => padicAbsGalois_smul_algebraMap (τ : padicAbsGaloisGroup p) q }

theorem galoisPadicAlgHom_apply (τ : padicInertiaSubgroup p) (x : ℂ_[p]) : galoisPadicAlgHom τ x = τ • x := rfl

theorem inertia_smul_algebraMap_padic (τ : padicInertiaSubgroup p) (q : ℚ_[p]) :
    τ • algebraMap ℚ_[p] ℂ_[p] q = algebraMap ℚ_[p] ℂ_[p] q :=
  padicAbsGalois_smul_algebraMap (τ : padicAbsGaloisGroup p) q

theorem senFinitenessRankOne_holds : senFinitenessRankOne p := by
  intro n ζ H f hζ hopen hfixζ _hcont hadd hcob
  classical
  have hp := (Fact.out : p.Prime)
  have hp0 : p ≠ 0 := hp.ne_zero
  have hp1 : (1 : ℝ) < p := by exact_mod_cast hp.one_lt
  set E := IntermediateField.adjoin ℚ_[p] ({ζ} : Set ℂ_[p]) with hE
  have hζint : IsIntegral ℚ_[p] ζ :=
    ⟨X ^ (p ^ n) - 1, monic_X_pow_sub_C _ (pow_ne_zero _ hp0), by simp [hζ.pow_eq_one]⟩
  haveI : FiniteDimensional ℚ_[p] E := IntermediateField.adjoin.finiteDimensional hζint
  have hQz : ∀ x : ℂ_[p], x ∈ cyclotomicSubfield p ζ ↔ x ∈ E := fun x => by
    rw [cyclotomicSubfield, ← IntermediateField.adjoin_toSubfield ℚ_[p] ({ζ} : Set ℂ_[p])]
    rfl
  have hζE : ζ ∈ E := IntermediateField.mem_adjoin_simple_self _ _
  have hfixσ : ∀ τ ∈ H, ∀ σ : E →ₐ[ℚ_[p]] ℂ_[p], ∀ a : E, τ • σ a = σ a := by
    intro τ hτ σ
    have h1 : (σ ⟨ζ, hζE⟩) ^ (p ^ n) = 1 := by
      have h2 : (⟨ζ, hζE⟩ : E) ^ (p ^ n) = 1 := Subtype.ext (by simp [hζ.pow_eq_one])
      rw [← map_pow, h2, map_one]
    haveI : NeZero (p ^ n) := ⟨pow_ne_zero _ hp0⟩
    obtain ⟨i, -, hi⟩ := hζ.eq_pow_of_pow_eq_one h1
    have hcomp : (galoisPadicAlgHom τ).comp σ = σ :=
      IntermediateField.algHom_ext_of_eq_adjoin ℚ_[p] hE fun x hx => by
        obtain rfl := Set.mem_singleton_iff.1 hx
        show τ • σ ⟨x, hζE⟩ = σ ⟨x, hζE⟩
        rw [← hi, inertia_smul_pow_padicComplex, hfixζ τ hτ]
    intro a
    exact congrArg (fun φ : E →ₐ[ℚ_[p]] ℂ_[p] => φ a) hcomp
  let emb : (E →ₐ[ℚ_[p]] ℂ_[p]) → (cyclotomicSubfield p ζ →+* ℂ_[p]) := fun σ =>
    { toFun := fun x => σ ⟨x, (hQz x).1 x.2⟩
      map_one' := (congrArg σ (Subtype.ext rfl)).trans (map_one σ)
      map_mul' := fun x y => (congrArg σ (Subtype.ext rfl)).trans (map_mul σ _ _)
      map_zero' := (congrArg σ (Subtype.ext rfl)).trans (map_zero σ)
      map_add' := fun x y => (congrArg σ (Subtype.ext rfl)).trans (map_add σ _ _) }
  have hemb : ∀ σ : E →ₐ[ℚ_[p]] ℂ_[p], ∀ q : ℚ_[p], emb σ ⟨algebraMap ℚ_[p] ℂ_[p] q,
      Subfield.subset_closure (Or.inl ⟨q, rfl⟩)⟩ = algebraMap ℚ_[p] ℂ_[p] q := fun σ q =>
    (congrArg σ (Subtype.ext rfl)).trans (σ.commutes q)
  choose v hv using fun σ : E →ₐ[ℚ_[p]] ℂ_[p] => hcob (emb σ) (hemb σ)
  let xf : padicInertiaSubgroup p → E := fun τ => ⟨(f τ : ℂ_[p]), (hQz _).1 (f τ).2⟩
  have hxf : ∀ (σ : E →ₐ[ℚ_[p]] ℂ_[p]) τ, σ (xf τ) = emb σ (f τ) := fun σ τ => rfl
  have hxadd : ∀ σ ∈ H, ∀ τ ∈ H, xf (σ * τ) = xf σ + xf τ := fun σ hσ τ hτ =>
    Subtype.ext (by simp only [xf, hadd σ hσ τ hτ]; rfl)
  have hiso : Isometry (AbsoluteGrothendieck.SenOperatorRankOne.Stmt.rankOneBaseCp p).ι :=
    AddMonoidHomClass.isometry_of_norm _ AbsoluteGrothendieck.SenOperatorRankOne.Inst.norm_rankOneBaseCp_coe
  have htr : ∀ a : E, ∀ τ ∈ H, Algebra.trace ℚ_[p] E (a * xf τ) = 0 := by
    intro a
    set w := ∑ σ : E →ₐ[ℚ_[p]] ℂ_[p], σ a * v σ with hw
    set tr : padicInertiaSubgroup p → ℚ_[p] := fun τ => Algebra.trace ℚ_[p] E (a * xf τ) with htrdef
    have hcobtr : ∀ τ ∈ H, algebraMap ℚ_[p] ℂ_[p] (tr τ) = τ • w - w := by
      intro τ hτ
      rw [htrdef, trace_eq_sum_embeddings (E := ℂ_[p]), hw, inertia_smul_sum_padicComplex,
        ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun σ _ => ?_
      rw [map_mul, hxf, hv σ τ hτ, inertia_smul_mul_padicComplex, hfixσ τ hτ σ a]
      ring
    have htradd : ∀ σ ∈ H, ∀ τ ∈ H, tr (σ * τ) = tr σ + tr τ := fun σ hσ τ hτ => by
      simp only [htrdef, hxadd σ hσ τ hτ, mul_add, map_add]
    obtain ⟨N, hN⟩ := pow_unbounded_of_one_lt ‖w‖ hp1
    have hnorm : ∀ τ ∈ H, ‖(p : ℚ_[p]) ^ N * tr τ‖ ≤ 1 := by
      intro τ hτ
      have h1 : ‖tr τ‖ ≤ ‖w‖ := by
        rw [← padicComplex_norm_algebraMap, hcobtr τ hτ]
        exact padicComplex_norm_sub_le_of_le (le_of_eq (norm_inertia_smul_padicComplex _ _)) le_rfl
      rw [norm_mul, norm_pow, Padic.norm_p, inv_pow]
      have hpN : (0 : ℝ) < (p : ℝ) ^ N := by positivity
      calc ((p : ℝ) ^ N)⁻¹ * ‖tr τ‖ ≤ ((p : ℝ) ^ N)⁻¹ * (p : ℝ) ^ N :=
            mul_le_mul_of_nonneg_left (h1.trans hN.le) (inv_nonneg.2 hpN.le)
        _ = 1 := inv_mul_cancel₀ hpN.ne'
    let tr' : padicInertiaSubgroup p → ℚ_[p] := fun τ => if τ ∈ H then tr τ else 0
    have hnorm' : ∀ τ, ‖(p : ℚ_[p]) ^ N * tr' τ‖ ≤ 1 := fun τ => by
      by_cases h : τ ∈ H
      · simp only [tr', if_pos h]; exact hnorm τ h
      · simp only [tr', if_neg h, mul_zero, norm_zero, zero_le_one]
    let G : padicInertiaSubgroup p → ℤ_[p] := fun τ => ⟨(p : ℚ_[p]) ^ N * tr' τ, hnorm' τ⟩
    have hG : ∀ τ ∈ H, (G τ : ℚ_[p]) = (p : ℚ_[p]) ^ N * tr τ := fun τ hτ => by
      show (p : ℚ_[p]) ^ N * tr' τ = _
      simp only [tr', if_pos hτ]
    set vv := algebraMap ℚ_[p] ℂ_[p] ((p : ℚ_[p]) ^ N) * w with hvv
    have hGv : ∀ τ ∈ H, τ • vv - vv = (AbsoluteGrothendieck.SenOperatorRankOne.Stmt.rankOneBaseCp p).ι (G τ) := by
      intro τ hτ
      show _ = algebraMap ℚ_[p] ℂ_[p] (G τ : ℚ_[p])
      rw [hG τ hτ, map_mul, hcobtr τ hτ, hvv, inertia_smul_mul_padicComplex, inertia_smul_algebraMap_padic]
      ring
    have hGadd : ∀ σ ∈ H, ∀ τ ∈ H, G (σ * τ) = G σ + G τ := fun σ hσ τ hτ => by
      apply Subtype.ext
      show (G (σ * τ) : ℚ_[p]) = (G σ : ℚ_[p]) + (G τ : ℚ_[p])
      rw [hG _ (H.mul_mem hσ hτ), hG σ hσ, hG τ hτ, htradd σ hσ τ hτ, mul_add]
    have hGcont : ContinuousOn G H := by
      refine hiso.comp_continuousOn_iff.1 ?_
      have hc : Continuous fun τ : padicInertiaSubgroup p => τ • vv - vv :=
        ((AbsoluteGrothendieck.SenOperatorRankOne.Stmt.rankOneBaseCp p).orbit_cont vv).sub continuous_const
      refine hc.continuousOn.congr ?_
      intro τ hτ
      exact (hGv τ hτ).symm
    intro τ hτ
    have h0 := hom_eq_zero_of_coboundary_holds p H G vv hopen hGcont hGadd hGv τ hτ
    have h1 := hG τ hτ
    rw [h0, PadicInt.coe_zero] at h1
    exact (mul_eq_zero.1 h1.symm).resolve_left (pow_ne_zero _ (by exact_mod_cast hp0))
  intro τ hτ
  have hx : xf τ = 0 := (traceForm_nondegenerate ℚ_[p] E).1 (xf τ) fun a => by
    rw [Algebra.traceForm_apply, mul_comm]
    exact htr a τ hτ
  exact Subtype.ext (congrArg Subtype.val hx)

end

end AbsoluteGrothendieck.AbelRelationTateTwists.AbelRelation₅
