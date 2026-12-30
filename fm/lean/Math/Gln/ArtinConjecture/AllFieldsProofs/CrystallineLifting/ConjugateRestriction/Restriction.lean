import Gln.ArtinConjecture.AllFieldsProofs.DeformationComponents.Statements.FrobeniusOccurrence
import Gln.ArtinConjecture.AllFields.EveryField.Automorphy.PotentialDiagonalisabilityDefs
import Gln.Functoriality.SmallRank.PadicHodgeTheory.AdmissibleRepresentations.Main
set_option autoImplicit false
set_option maxSynthPendingDepth 3
open scoped Matrix
noncomputable section
namespace ArtinAllFieldsProofs.CrystallineTwistRestriction
open ThetaMeasures.CrystallinePath ArtinAllFields.EF.EveryFieldAutomorphy ArtinSoluble ArtinSoluble.L
variable {p : ℕ} [Fact p.Prime]

theorem eps_near {u : ℤ_[p]ˣ} (h : (p : ℤ_[p]) ∣ (u : ℤ_[p]) - 1) (c : ℤ) :
    ‖((Units.map (algebraMap ℤ_[p] (PadicHodge.Qp p)).toMonoidHom u ^ c : (PadicHodge.Qp p)ˣ) : PadicHodge.Qp p) - 1‖ < 1 ∧
    ‖((Units.map (algebraMap ℤ_[p] (PadicHodge.Qp p)).toMonoidHom u ^ c : (PadicHodge.Qp p)ˣ) : PadicHodge.Qp p)‖ = 1 := by
  have h1 : Units.map (PadicInt.toZMod (p := p)).toMonoidHom u = 1 := by
    refine Units.ext ?_
    have h2 : PadicInt.toZMod ((u : ℤ_[p]) - 1) = 0 := by
      obtain ⟨d, hd⟩ := h
      rw [hd, map_mul, map_natCast, ZMod.natCast_self, zero_mul]
    rw [map_sub, map_one, sub_eq_zero] at h2
    exact h2
  set v := u ^ c with hv
  have h2 : PadicInt.toZMod ((v : ℤ_[p]) - 1) = 0 := by
    have e : Units.map (PadicInt.toZMod (p := p)).toMonoidHom v = 1 := by rw [hv, map_zpow, h1, one_zpow]
    rw [map_sub, map_one, sub_eq_zero]
    exact congrArg Units.val e
  have h3 : ‖(v : ℤ_[p]) - 1‖ < 1 := by
    rw [← PadicInt.mem_nonunits, ← IsLocalRing.mem_maximalIdeal, ← PadicInt.ker_toZMod]
    exact h2
  rw [← map_zpow, ← hv]
  have hn : ∀ x : ℤ_[p], ‖algebraMap ℤ_[p] (PadicHodge.Qp p) x‖ = ‖x‖ := fun x => by
    rw [IsScalarTower.algebraMap_apply ℤ_[p] ℚ_[p] (PadicHodge.Qp p), norm_algebraMap']; rfl
  refine ⟨?_, ?_⟩
  · show ‖algebraMap ℤ_[p] (PadicHodge.Qp p) (v : ℤ_[p]) - 1‖ < 1
    rw [← map_one (algebraMap ℤ_[p] (PadicHodge.Qp p)), ← map_sub, hn]; exact h3
  · exact (hn _).trans (PadicInt.norm_units v)

theorem cont_eps' (c : ℤ) : Continuous fun g : PadicHodge.Γ p => ((PadicHodge.epsL g ^ c : (PadicHodge.Qp p)ˣ) : PadicHodge.Qp p) := by
  have h1 : Continuous fun g : PadicHodge.Γ p => ArtinAllFields.EF.EveryFieldAutomorphy.epsL g := cyclotomicCharacter.continuous p ℚ_[p] (PadicAlgCl p)
  have h2 : Continuous fun v : ℤ_[p]ˣ => algebraMap ℤ_[p] (PadicHodge.Qp p) (v : ℤ_[p]) := by
    have : Continuous fun x : ℤ_[p] => algebraMap ℚ_[p] (PadicHodge.Qp p) (x : ℚ_[p]) :=
      (continuous_algebraMap ℚ_[p] (PadicHodge.Qp p)).comp continuous_subtype_val
    exact this.comp Units.continuous_val
  refine (h2.comp (h1.zpow c)).congr fun g => ?_
  exact congrArg Units.val (map_zpow (Units.map (algebraMap ℤ_[p] (PadicHodge.Qp p)).toMonoidHom) (ArtinAllFields.EF.EveryFieldAutomorphy.epsL g) c)

theorem lift_twist {n : ℕ} {𝒦 : PField p} (hP : Plain 𝒦) {ρ : PadicHodge.LRep p (n + 1)} {X : GL (Fin (n + 1)) (PadicAlgCl p)}
    (c : ℤ) (hl : IsLiftQ (fun s : 𝒦.fixingSubgroup => (X⁻¹ * ρ s * X).val)) :
    IsLiftQ (fun s : 𝒦.fixingSubgroup => (X⁻¹ * twE ρ c s * X).val) := by
  set e : PadicHodge.Γ p → PadicAlgCl p := fun g => ((PadicHodge.epsL g ^ c : (PadicHodge.Qp p)ˣ) : PadicHodge.Qp p) with he
  have key : ∀ g, (X⁻¹ * twE ρ c g * X).val = e g • (X⁻¹ * ρ g * X).val := fun g => by
    have e1 : (twE ρ c g).val = e g • (ρ g).val := by
      rw [Algebra.smul_def]; rfl
    rw [Units.val_mul, Units.val_mul, Units.val_mul, Units.val_mul, e1, Matrix.mul_smul, Matrix.smul_mul]
  refine ⟨fun g h => ?_, ?_, fun g i k => ?_⟩
  · simp only [key]
    rw [hl.mul g h, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
    congr 1
    simp only [he, Subgroup.coe_mul, PadicHodge.cyclotomicCharacter_map_mul, mul_zpow, Units.val_mul]
  · simp only [key]
    exact ((cont_eps' c).comp continuous_subtype_val).smul hl.cont
  · simp only [key]
    obtain ⟨h1, h2⟩ := eps_near (hP.mu g g.2) c
    change ‖e g - 1‖ < 1 at h1
    change ‖e g‖ = 1 at h2
    have r := hl.res g i k
    simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul] at r ⊢
    set y := (X⁻¹ * ρ g * X).val i k
    set d := (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) (PadicAlgCl p)) i k with hd
    rw [show e g * y - d = e g * (y - d) + (e g - 1) * d by ring]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt ?_ ?_)
    · rw [norm_mul, h2, one_mul]; exact r
    · rcases eq_or_ne i k with rfl | hik
      · rw [hd, Matrix.one_apply_eq, mul_one]; exact h1
      · rw [hd, Matrix.one_apply_ne hik, mul_zero, norm_zero]; exact one_pos

theorem crys_res_conj {n : ℕ} {𝒦₁ 𝒦₂ : PField p} (hf : FiniteDimensional ℚ_[p] 𝒦₂) (hle : 𝒦₁ ≤ 𝒦₂)
    {m : PadicHodge.Γ p → Fin n → ℤ} {V : PadicHodge.LRep p n} (X : GL (Fin n) (PadicAlgCl p)) (hV : IsCrysW 𝒦₁ m V) :
    IsCrys 𝒦₂ m (fun g => X⁻¹ * V g * X) := by
  have h := (PadicHodge.local_admissibility_laws p).res n 𝒦₁.fixingSubgroup 𝒦₂.fixingSubgroup V (fun g => X⁻¹ * V g * X) X⁻¹ 1
    (IntermediateField.fixingSubgroup_isOpen 𝒦₂)
    (fun g hg => by simpa using IntermediateField.fixingSubgroup_antitone hle hg)
    (fun g _ => by simp)
  refine ⟨h.1 hV.1, fun γ => ?_⟩
  have h2 := (h.2.2.2.1 ((PadicHodge.local_admissibility_laws p).hodgeTateOfDeRham _ _ _ ((PadicHodge.local_admissibility_laws p).cris_dR _ _ _ hV.1))).2
  exact (h2 γ _).1 (by rw [mul_one]; exact hV.2 γ)

end ArtinAllFieldsProofs.CrystallineTwistRestriction
