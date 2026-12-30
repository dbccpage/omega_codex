import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.PotentialDiagonalizability.AuxiliaryFields.Frame
import Gln.ArtinConjecture.AllFieldsProofs.PotentialDiagonalizability.UnramifiedCoefficientExtension.CyclotomicExtension
noncomputable section
namespace ArtinAllFieldsProofs.PotentialDiagonalisability
open PadicHodge
open scoped TensorProduct Matrix Classical
variable {p : ℕ} [Fact p.Prime] {n : ℕ}

theorem coefEx (B : Base p) (E₀ : PadicCoeffField p) [FiniteDimensional ℚ_[p] E₀] :
    ∃ B' : Base p, B'.M = B.M ∧ B'.π = B.π ∧ B'.x = B.x ∧ B.𝒦 ≤ B'.𝒦 ∧
      (∀ s ∈ B.𝒦.fixingSubgroup, ∀ y ∈ B'.𝒦, s y ∈ B'.𝒦) ∧
      ∃ E : PadicCoeffField p, E₀ ≤ E ∧ FiniteDimensional ℚ_[p] E ∧ ∃ ϖ : OE E, IsSplittingCoefficientField B' E ϖ := by
  classical
  have hNfd : FiniteDimensional ℚ_[p] (IntermediateField.normalClosure ℚ_[p] B.𝒦 (Qp p)) :=
    normalClosure.is_finiteDimensional ℚ_[p] B.𝒦 (Qp p)
  let L : PadicCoeffField p := IntermediateField.normalClosure ℚ_[p] B.𝒦 (Qp p) ⊔ E₀
  have hLfd : FiniteDimensional ℚ_[p] L := IntermediateField.finiteDimensional_sup _ _
  obtain ⟨ϖL, hϖL⟩ := PadicHodge.O.ex_u (E := L)
  obtain ⟨-, f, hf0, hfrob, -⟩ := PadicHodge.O.ex_gen hϖL
  have hLc : ∀ c ∈ L, ‖c‖ ≤ 1 → ‖c ^ p ^ f - c‖ < 1 := by
    intro c hc hc1
    obtain ⟨y, hy⟩ := hfrob ⟨c, show c ∈ L ∧ ‖c‖ ≤ 1 from ⟨hc, hc1⟩⟩
    have hy' := congrArg (fun t : OE L => (t : Qp p)) hy
    push_cast at hy'
    rw [hy', norm_mul]
    have hy1 : ‖(y : Qp p)‖ ≤ 1 := (show (y : Qp p) ∈ L ∧ ‖(y : Qp p)‖ ≤ 1 from y.2).2
    calc ‖(ϖL : Qp p)‖ * ‖(y : Qp p)‖ ≤ ‖(ϖL : Qp p)‖ * 1 := mul_le_mul_of_nonneg_left hy1 (norm_nonneg _)
      _ < 1 := by rw [mul_one]; exact hϖL.2.2.1
  have hp1 : 1 < p := (Fact.out : p.Prime).one_lt
  have hq : p ≤ p ^ f := Nat.le_self_pow hf0.ne' p
  have hm0 : 0 < p ^ f - 1 := by omega
  have hm : ¬ p ∣ p ^ f - 1 := ArtinAllFieldsProofs.UnramifiedCyclotomicExtension.not_dvd_pow_sub_one hf0
  have : NeZero ((p ^ f - 1 : ℕ) : Qp p) := ⟨by exact_mod_cast hm0.ne'⟩
  have : NeZero (p ^ f - 1) := ⟨hm0.ne'⟩
  obtain ⟨ζ, hζ⟩ : ∃ ζ : Qp p, IsPrimitiveRoot ζ (p ^ f - 1) := HasEnoughRootsOfUnity.prim
  have hζm : ζ ^ (p ^ f - 1) = 1 := hζ.pow_eq_one
  have hζM : ζ ∈ B.M := B.rootOfUnity_mem₂ _ hm0 hm ζ hζm
  have hintK : IsIntegral B.𝒦 ζ := ArtinAllFieldsProofs.UnramifiedCyclotomicExtension.isIntegral_root B.𝒦 hm0 hζm
  have plain' : ArtinAllFields.EF.EveryFieldAutomorphy.Plain (ArtinAllFieldsProofs.UnramifiedCyclotomicExtension.T B.𝒦 ζ) := ArtinAllFieldsProofs.UnramifiedCyclotomicExtension.plain_T hm0 hm hζm B.plain
  have unif' : ArtinAllFieldsProofs.AuxiliaryFieldChoice.IsUnifL (ArtinAllFieldsProofs.UnramifiedCyclotomicExtension.T B.𝒦 ζ) B.π := ArtinAllFieldsProofs.UnramifiedCyclotomicExtension.unif_T hm0 hm hζm B.unif
  have kplain' : ArtinAllFieldsProofs.AuxiliaryFieldChoice.KPlainAt (ArtinAllFieldsProofs.UnramifiedCyclotomicExtension.T B.𝒦 ζ) B.x := by
    refine ⟨ArtinAllFieldsProofs.UnramifiedCyclotomicExtension.plain_T hm0 hm hζm B.h5.plain.toPlain, ?_⟩
    obtain ⟨s, hs, hdeg, hx, hε⟩ := B.h5.plain.kummer
    exact ⟨s, ArtinAllFieldsProofs.UnramifiedCyclotomicExtension.fix_T hintK hs (ArtinAllFieldsProofs.UnramifiedCyclotomicExtension.inertia_fix hm0 hm hdeg hζm), hdeg, hx, hε⟩
  have hM' : ArtinAllFieldsProofs.AuxiliaryFieldChoice.IsPlainTowerUnion (ArtinAllFieldsProofs.UnramifiedCyclotomicExtension.T B.𝒦 ζ) B.π B.x B.M := by
    refine ⟨ArtinAllFieldsProofs.UnramifiedCyclotomicExtension.T_le hintK B.hM.le hζM, B.hM.plain, fun y hy => ?_, B.hM.fix, B.hM.roots⟩
    obtain ⟨K₁, htow, hpl, hle, hyK⟩ := B.hM.towers y hy
    exact ⟨ArtinAllFieldsProofs.UnramifiedCyclotomicExtension.T K₁ ζ, ArtinAllFieldsProofs.UnramifiedCyclotomicExtension.fieldTower_adjoin_root hm0 hζm htow, ArtinAllFieldsProofs.UnramifiedCyclotomicExtension.plain_T hm0 hm hζm hpl,
      ArtinAllFieldsProofs.UnramifiedCyclotomicExtension.T_le (ArtinAllFieldsProofs.UnramifiedCyclotomicExtension.isIntegral_root K₁ hm0 hζm) hle hζM, ArtinAllFieldsProofs.UnramifiedCyclotomicExtension.le_T K₁ ζ hyK⟩
  let B' : Base p :=
    { 𝒦 := ArtinAllFieldsProofs.UnramifiedCyclotomicExtension.T B.𝒦 ζ, M := B.M, π := B.π, x := B.x, plain := plain', unif := unif',
      h5 := ⟨Or.inr unif', B.h5.untilt, kplain'⟩, hM := hM', hD := B.hD, rootOfUnity_mem₂ := B.rootOfUnity_mem₂ }
  have hintL : IsIntegral L ζ := ArtinAllFieldsProofs.UnramifiedCyclotomicExtension.isIntegral_root L hm0 hζm
  have hEfd : FiniteDimensional ℚ_[p] (ArtinAllFieldsProofs.UnramifiedCyclotomicExtension.T L ζ) :=
    ArtinAllFieldsProofs.UnramifiedCyclotomicExtension.fd_T L hintL (ArtinAllFieldsProofs.UnramifiedCyclotomicExtension.isIntegral_root_Q hm0 hζm)
  obtain ⟨ϖ, hϖ⟩ := PadicHodge.O.ex_u (E := ArtinAllFieldsProofs.UnramifiedCyclotomicExtension.T L ζ)
  refine ⟨B', rfl, rfl, rfl, ArtinAllFieldsProofs.UnramifiedCyclotomicExtension.le_T B.𝒦 ζ, fun s hs y hy => ArtinAllFieldsProofs.UnramifiedCyclotomicExtension.stable_T hm0 hζ hs hy,
    ArtinAllFieldsProofs.UnramifiedCyclotomicExtension.T L ζ, le_sup_right.trans (ArtinAllFieldsProofs.UnramifiedCyclotomicExtension.le_T L ζ), hEfd, ϖ, hEfd, ?_, hϖ, ?_⟩
  ·
    intro s b
    let σ : Qp p →ₐ[ℚ_[p]] Qp p := s.liftNormal (Qp p)
    have hσ : σ (b : Qp p) = s b := by
      have := AlgHom.liftNormal_commutes s (Qp p) b
      simpa using this
    rw [← hσ]
    refine ArtinAllFieldsProofs.UnramifiedCyclotomicExtension.map_mem_T hintK (σ : Qp p →+* Qp p) (fun c hc => ?_) ?_ b.2
    · have h1 : σ c ∈ IntermediateField.normalClosure ℚ_[p] B.𝒦 (Qp p) :=
        AlgHom.fieldRange_le_normalClosure (σ.comp B.𝒦.val) ((AlgHom.mem_fieldRange).2 ⟨⟨c, hc⟩, rfl⟩)
      exact ArtinAllFieldsProofs.UnramifiedCyclotomicExtension.le_T L ζ (le_sup_left (a := IntermediateField.normalClosure ℚ_[p] B.𝒦 (Qp p)) h1)
    · have hσm : (σ ζ) ^ (p ^ f - 1) = 1 := by rw [← map_pow, hζm, map_one]
      obtain ⟨j, -, hj⟩ := hζ.eq_pow_of_pow_eq_one hσm
      change σ ζ ∈ ArtinAllFieldsProofs.UnramifiedCyclotomicExtension.T L ζ
      rw [← hj]
      exact pow_mem (ArtinAllFieldsProofs.UnramifiedCyclotomicExtension.zeta_mem_T L ζ) j
  ·
    intro a
    have ha : (a : Qp p) ∈ ArtinAllFieldsProofs.UnramifiedCyclotomicExtension.T L ζ ∧ ‖(a : Qp p)‖ ≤ 1 := a.2
    rcases ArtinAllFieldsProofs.UnramifiedCyclotomicExtension.res_T hf0 hζ hLc ha.1 ha.2 with h | ⟨j, hj⟩
    · exact ⟨0, zero_mem _, by simp, by simpa using h⟩
    · refine ⟨ζ ^ j, pow_mem (ArtinAllFieldsProofs.UnramifiedCyclotomicExtension.zeta_mem_T B.𝒦 ζ) j, ?_, hj⟩
      rw [norm_pow, ArtinAllFieldsProofs.UnramifiedCyclotomicExtension.norm_root_eq_one hm0 hζm, one_pow]
end ArtinAllFieldsProofs.PotentialDiagonalisability
