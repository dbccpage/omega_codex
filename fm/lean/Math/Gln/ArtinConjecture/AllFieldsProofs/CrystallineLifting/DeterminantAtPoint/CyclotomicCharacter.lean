import Gln.ArtinConjecture.AllFieldsProofs.DeformationComponents.Statements.Families
import Gln.ArtinConjecture.AllFieldsProofs.CrystallineLifting.DeterminantAtPoint.WeilGroupValues
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Crystalline.WideLevels.JetRepresentation
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.BoundaryRing.Evaluation
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace ArtinAllFieldsProofs.DeterminantAtPoint
open ArtinSoluble ArtinSoluble.L ArtinSoluble.L.Blk ArtinAllFieldsProofs.CrystallinePath ArtinAllFields.EF ArtinAllFields.EF.EveryFieldAutomorphy
variable {p : ℕ} [Fact p.Prime] {E : PField p} {B : Dom E}

theorem isometry_coe : Isometry ((↑) : PadicAlgCl p → ℂ_[p]) :=
  AddMonoidHomClass.isometry_of_norm (algebraMap (PadicAlgCl p) ℂ_[p]) fun x => PadicComplex.norm_extends p x

theorem continuous_pt {T : Type} [TopologicalSpace T] {x : T → B.R} (h : IsCont B.R x) (b : B.Pt) :
    Continuous fun t => b.f (x t) := by
  have pt : IsPoint ((algebraMap (PadicAlgCl p) ℂ_[p]).comp b.f) := isPoint_of_norm
    (fun a => (PadicComplex.norm_extends p _).trans_le (b.le a))
    fun a ha => (PadicComplex.norm_extends p _).trans_lt (b.lt a ha)
  exact isometry_coe.isEmbedding.isInducing.continuous_iff.2 (Crys.WideLevels.continuous_of_isCont pt h)

variable (𝒦 : PField p) [FiniteDimensional ℚ_[p] 𝒦]

theorem toQ_eps (g : PadicAbsoluteGaloisGroup₂ p) : toQ (ArtinAllFields.EF.EveryFieldAutomorphy.epsL g) = (PadicHodge.epsL g : PadicAlgCl p) :=
  (IsScalarTower.algebraMap_apply ℤ_[p] ℚ_[p] (PadicAlgCl p) _).symm

theorem exists_eps : ∃ η : (baseK 𝒦).H →ₜ* (PadicHodge.Qp p)ˣ,
    (baseK 𝒦).IsCrysChar η (fun _ => -1) ((p : PadicHodge.Qp p) ^ (-(ArtinAllFields.EF.EveryFieldAutomorphy.resDeg 𝒦 : ℤ))) ∧
    ∀ g, (η g : PadicAlgCl p) = toQ (ArtinAllFields.EF.EveryFieldAutomorphy.epsL g.1) := by
  obtain ⟨c, w⟩ := PadicHodge.V.eps_crys (PadicHodge.local_admissibility_laws p)
  obtain ⟨η, x, h, e⟩ := ArtinAllFields.SL.Loc.Base.exists_of_crys (F := baseK 𝒦) (H := ⊤) le_top c (a := fun _ => -1) w
  refine ⟨η, ?_, fun g => by rw [toQ_eps, e]⟩
  obtain ⟨u, hu⟩ := PeriodModule.CrisCyclotomicPeriodFrobenius.lt_unit (p := p)
  have r : EichlerShimuraIwahori.HasFrobeniusMatrix (baseK 𝒦).H ((baseK 𝒦).charRep η) (baseK 𝒦).f (Matrix.scalar (Fin 1) ((p : PadicHodge.Qp p) ^ (-(ArtinAllFields.EF.EveryFieldAutomorphy.resDeg 𝒦 : ℤ)))) := by
    refine ArtinAllFields.SL.Loc.Ch.filteredModule_diagonal (d := fun g _ => (η g : PadicHodge.Qp p)) (x := fun _ => (p : PadicHodge.Qp p) ^ (-(ArtinAllFields.EF.EveryFieldAutomorphy.resDeg 𝒦 : ℤ)))
      (y := fun _ => (u⁻¹).1) (fun g => ?_) (fun _ => u⁻¹.isUnit) (fun _ g => ?_) fun _ => ?_
    · refine Matrix.ext fun i j => ?_
      fin_cases i; fin_cases j; simp [ArtinAllFields.SL.Loc.Ch.charRep_apply]
    · rw [e, Algebra.smul_def]; exact PeriodModule.CrisCyclotomicPeriodFrobenius.inv_sig g.1 u hu
    · rw [← AlgHom.coe_pow, Algebra.smul_def, mul_comm, zpow_neg, zpow_natCast]
      exact PeriodModule.CrisCyclotomicPeriodFrobenius.inv_phi _ u hu
  obtain rfl := PeriodModule.NearTrivialCharacterContinuity.frobeniusMatrix_scalar_unique (EichlerShimuraIwahori.laws_holds p) (baseK 𝒦).isOpen (ArtinAllFields.SL.Loc.Ch.rd _) h.root r
  exact h

theorem exists_delta {C : Const p} (i : Fin C.N) (c : B.R) (δ : 𝒦.fixingSubgroup →* B.R) (hδ : IsEpsUnr C i c δ) (b : B.Pt) :
    ∃ χ : (baseK 𝒦).H →ₜ* (PadicHodge.Qp p)ˣ, (∀ g, (χ g : PadicAlgCl p) = b.f (δ g)) ∧
      (baseK 𝒦).IsCrysChar χ (fun _ => -C.h i) ((p : PadicHodge.Qp p) ^ (-(ArtinAllFields.EF.EveryFieldAutomorphy.resDeg 𝒦 : ℤ) * C.h i) * b.f c) := by
  obtain ⟨η, hη, ev⟩ := exists_eps 𝒦
  let χ := ArtinAllFields.SL.Loc.Ch.mkChar (F := baseK 𝒦) ((b.f.toMonoidHom.comp δ).toHomUnits) (continuous_pt hδ.1 b)
  refine ⟨χ, fun g => rfl, ?_⟩
  have val : ∀ g, ((χ / η ^ C.h i) g : PadicAlgCl p) = b.f (δ g) / toQ (ArtinAllFields.EF.EveryFieldAutomorphy.epsL g.1) ^ C.h i := fun g => by
    rw [show (χ / η ^ C.h i) g = χ g / evalAt 𝒦 g (η ^ C.h i) from rfl, map_zpow, Units.val_div_eq_div_val, Units.val_zpow_eq_zpow_val, ← ev]
    rfl
  have t0 : ∀ g : (baseK 𝒦).H, toQ (ArtinAllFields.EF.EveryFieldAutomorphy.epsL g.1) ^ C.h i ≠ 0 := fun g => zpow_ne_zero _ (ev g ▸ (η g).ne_zero)
  have un := ArtinAllFields.SL.Loc.Base.isCrysChar_of_unramified (χ := χ / η ^ C.h i) fun g d => Units.ext <| by
    rw [val, hδ.2.1 b g ((deg_iff _ _).1 d), div_self (t0 g)]; rfl
  rw [val, hδ.2.2 b _ ((deg_iff _ _).1 (baseK 𝒦).deg_frob), mul_div_cancel_left₀ _ (t0 _)] at un
  have := un.mul (hη.zpow (C.h i))
  rw [div_mul_cancel, zero_add, ← zpow_mul, mul_comm (b.f c)] at this
  convert this using 1
  funext γ; simp

end ArtinAllFieldsProofs.DeterminantAtPoint
