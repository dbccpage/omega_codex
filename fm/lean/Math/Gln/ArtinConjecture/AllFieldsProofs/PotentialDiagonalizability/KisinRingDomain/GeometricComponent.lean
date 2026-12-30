import Gln.ArtinConjecture.GaloisFields.Statements.GaloisDeformations.CrystallineLiftingRings
import Gln.ArtinConjecture.AllFields.EveryField.Automorphy.DomainFamilies
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.KisinRingComponentDomain
open ArtinSoluble ArtinSoluble.L ArtinAllFields.EF ArtinAllFields.EF.EveryFieldAutomorphy IsLocalRing
variable {p : ℕ} [Fact p.Prime] {n : ℕ}

theorem res_mem {E : LocalLiftingRing.Cf p} {A : Type} [CommRing A] [IsLocalRing A] [Algebra (LocalLiftingRing.OE E) A]
    (lam : ∀ o : LocalLiftingRing.OE E, ‖(o : AutomorphyLiftingStatement.Ql p)‖ < 1 → algebraMap (LocalLiftingRing.OE E) A o ∈ maximalIdeal A)
    {H : Subgroup CharactersWithLocalConditions.G} {ρ : AutomorphyLiftingStatement.Rep (n + 1) A}
    (h : LocalLiftingRing.IsLift E H (fun _ => 1) (maximalIdeal A) ρ) {g : CharactersWithLocalConditions.G} (hg : g ∈ H) (i k : Fin (n + 1)) :
    ((ρ g : Matrix (Fin (n + 1)) (Fin (n + 1)) A) - 1) i k ∈ maximalIdeal A := by
  obtain ⟨o, m, r⟩ := h.red g hg i k
  let c : LocalLiftingRing.OE E := (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) (LocalLiftingRing.OE E)) i k
  have hc : LocalLiftingRing.rs E (o - c) = 0 := by
    rw [map_sub, r]
    by_cases e : i = k
    · subst e; simp [c]
    · simp [c, e]
  have hm := lam _ (LocalLiftingRing.residue_eq_zero_iff_norm_lt_one₃.1 hc)
  have e2 : algebraMap (LocalLiftingRing.OE E) A c = (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) A) i k := by
    by_cases e : i = k
    · subst e; simp [c]
    · simp [c, e]
  have e3 : ((ρ g : Matrix (Fin (n + 1)) (Fin (n + 1)) A) - 1) i k
      = ((ρ g : Matrix (Fin (n + 1)) (Fin (n + 1)) A) i k - algebraMap _ A o) + algebraMap _ A (o - c) := by
    rw [map_sub, e2, Matrix.sub_apply]; ring
  rw [e3]; exact add_mem m hm

theorem isLift_of {E : LocalLiftingRing.Cf p} {A : Type} [CommRing A] [IsLocalRing A] [Algebra (LocalLiftingRing.OE E) A]
    (lam : ∀ o : LocalLiftingRing.OE E, ‖(o : AutomorphyLiftingStatement.Ql p)‖ < 1 → algebraMap (LocalLiftingRing.OE E) A o ∈ maximalIdeal A)
    {H : Subgroup CharactersWithLocalConditions.G} {ρ : AutomorphyLiftingStatement.Rep (n + 1) A}
    (h : LocalLiftingRing.IsLift E H (fun _ => 1) (maximalIdeal A) ρ) :
    IsLift (fun g : H => ((ρ g : Matrix (Fin (n + 1)) (Fin (n + 1)) A) : ArtinAllFields.Gal.Mat n A)) := by
  refine ⟨fun a b => ?_, ?_, fun g i k => (mem_maximalIdeal _).1 (res_mem lam h g.2 i k)⟩
  · show ((ρ ((a : CharactersWithLocalConditions.G) * b) : Matrix (Fin (n + 1)) (Fin (n + 1)) A)) = _
    rw [h.hom a a.2 b b.2, Units.val_mul]
  · refine DomainFamilyAlgebra.isCont_mat.2 fun i k => isCont_self_iff.2 fun N t => ?_
    obtain ⟨U, hU, hUH⟩ := h.cont N
    have hc : Continuous fun t' : H => (t : CharactersWithLocalConditions.G)⁻¹ * t' := continuous_const.mul continuous_subtype_val
    have ht : Filter.Tendsto (fun t' : H => (t : CharactersWithLocalConditions.G)⁻¹ * t') (nhds t) (nhds 1) := by
      simpa using hc.tendsto t
    filter_upwards [ht hU] with t' ht'
    have hm : (t : CharactersWithLocalConditions.G)⁻¹ * t' ∈ H := H.mul_mem (H.inv_mem t.2) t'.2
    have e : (ρ t' : Matrix (Fin (n + 1)) (Fin (n + 1)) A) = ρ t * ρ ((t : CharactersWithLocalConditions.G)⁻¹ * t') := by
      rw [← Units.val_mul, ← h.hom _ t.2 _ hm, mul_inv_cancel_left]
    have e2 : (ρ t' : Matrix (Fin (n + 1)) (Fin (n + 1)) A) i k - (ρ t : Matrix (Fin (n + 1)) (Fin (n + 1)) A) i k
        = ((ρ t : Matrix (Fin (n + 1)) (Fin (n + 1)) A) * ((ρ ((t : CharactersWithLocalConditions.G)⁻¹ * t') : Matrix (Fin (n + 1)) (Fin (n + 1)) A) - 1)) i k := by
      rw [e, Matrix.mul_sub, Matrix.mul_one, Matrix.sub_apply]
    rw [e2, Matrix.mul_apply]
    exact Ideal.sum_mem _ fun j _ => Ideal.mul_mem_left _ _ (hUH _ ht' hm j k)

theorem mem_integers_iff_norm_le_one₂₁ {E : PField p} {x : PadicAlgCl p} : x ∈ IntegerSubring₂ E ↔ x ∈ E ∧ ‖x‖ ≤ 1 := Iff.rfl

theorem mem_coeffIntegers_iff_norm_le_one {E : LocalLiftingRing.Cf p} {x : AutomorphyLiftingStatement.Ql p} : x ∈ LocalLiftingRing.OE E ↔ x ∈ E ∧ ‖x‖ ≤ 1 := by
  rw [LocalLiftingRing.OE, Subring.mem_inf, ← AutomorphyLiftingStatement.mem_padicClosureIntegers_iff_norm_le_one₂]; rfl

end ArtinAllFieldsProofs.KisinRingComponentDomain

noncomputable section
namespace ArtinAllFieldsProofs.KisinRingComponentDomain
open ArtinSoluble ArtinSoluble.L ArtinAllFields.EF ArtinAllFields.EF.EveryFieldAutomorphy IsLocalRing
open scoped TensorProduct
variable {p : ℕ} [Fact p.Prime]

def integersRetype (E : LocalLiftingRing.Cf p) : LocalLiftingRing.OE E →+* IntegerSubring₂ E :=
  (LocalLiftingRing.OE E).subtype.codRestrict (IntegerSubring₂ E) fun a => mem_coeffIntegers_iff_norm_le_one.1 a.2

def integersRetypeInv (E : LocalLiftingRing.Cf p) : IntegerSubring₂ E →+* LocalLiftingRing.OE E :=
  (IntegerSubring₂ E).subtype.codRestrict (LocalLiftingRing.OE E) fun a => mem_coeffIntegers_iff_norm_le_one.2 (mem_integers_iff_norm_le_one₂₁.1 a.2)

theorem finite_residueField_completeNoetherianLocal {Ec : LocalLiftingRing.Cf p} [FiniteDimensional ℚ_[p] Ec] (R : LocalLiftingRing.CompleteNoetherianLocalAlgebra Ec) : Finite (ResidueField R.R) := by
  let j : IntegerSubring₂ Ec →+* R.R := (algebraMap (LocalLiftingRing.OE Ec) R.R).comp (integersRetypeInv Ec)
  have : IsLocalHom j := ⟨fun a ha => by_contra fun hna => (R.lam _ (IntegerSubring₂.not_isUnit.1 hna)) ha⟩
  have hs : Function.Surjective (ResidueField.map j) := fun r => by
    obtain ⟨x, rfl⟩ := residue_surjective r
    obtain ⟨o, ho⟩ := R.res x
    refine ⟨residue _ (integersRetype Ec o), ?_⟩
    rw [ResidueField.map_residue]
    rw [← sub_eq_zero, ← map_sub, residue_eq_zero_iff]
    have e : j (integersRetype Ec o) = algebraMap _ R.R o := rfl
    rw [e, ← neg_sub]; exact neg_mem ho
  exact Finite.of_surjective _ hs

end ArtinAllFieldsProofs.KisinRingComponentDomain

noncomputable section
namespace ArtinAllFieldsProofs.KisinRingComponentDomain
open ArtinSoluble ArtinSoluble.L ArtinAllFields.EF ArtinAllFields.EF.EveryFieldAutomorphy IsLocalRing
open scoped TensorProduct
variable {p : ℕ} [Fact p.Prime]

set_option maxHeartbeats 1000000 in
theorem exists_dom {Ec : LocalLiftingRing.Cf p} [FiniteDimensional ℚ_[p] Ec] (R : LocalLiftingRing.CompleteNoetherianLocalAlgebra Ec) (I : Ideal R.R)
    (x₁ x₂ : (R.R ⧸ I) →ₐ[LocalLiftingRing.OE Ec] AutomorphyLiftingStatement.Ql p) (hc : LocalLiftingRing.OnComp x₁ x₂) (E : PField p) [FiniteDimensional ℚ_[p] E]
    (hle : Ec ≤ E) :
    ∃ (B : Dom E) (φ : R.R →+* B.R), IsLocalHom φ ∧ (∀ y ∈ I, φ y = 0) ∧
      (∀ (b : B.Pt) (o : LocalLiftingRing.OE Ec), b.f (φ (algebraMap (LocalLiftingRing.OE Ec) R.R o)) = o) ∧
      ∃ b₁ b₂ : B.Pt, (∀ y, b₁.f (φ y) = x₁ (Ideal.Quotient.mk I y)) ∧
        (∀ y, b₂.f (φ y) = x₂ (Ideal.Quotient.mk I y)) := by
  obtain ⟨𝔭, hmin, h₁, h₂⟩ := hc
  have := R.complete
  have hnt : Nontrivial (R.R ⧸ I) :=
    ⟨⟨0, 1, fun e => zero_ne_one (α := AutomorphyLiftingStatement.Ql p) (by simpa using congrArg x₁ e)⟩⟩
  have hcA : CA.IsCNL (R.R ⧸ I) := CA.isCNL_of_surjective_of_nontrivial (Ideal.Quotient.mk I) Ideal.Quotient.mk_surjective
  have : IsLocalHom (Ideal.Quotient.mk I) := IsLocalHom.of_surjective _ Ideal.Quotient.mk_surjective
  have : Finite (ResidueField R.R) := finite_residueField_completeNoetherianLocal R
  have : Finite (ResidueField (R.R ⧸ I)) :=
    DomainFamilyAlgebra.finite_res _ (RingHom.Finite.of_surjective _ Ideal.Quotient.mk_surjective)
  have : 𝔭.IsPrime := hmin.1.1
  let T := TensorProduct (LocalLiftingRing.OE Ec) (AutomorphyLiftingStatement.Ql p) (R.R ⧸ I)
  let K := T ⧸ 𝔭
  let ψ : (R.R ⧸ I) →+* K := (Ideal.Quotient.mk 𝔭).comp Algebra.TensorProduct.includeRight.toRingHom
  let χ : AutomorphyLiftingStatement.Ql p →+* K := (Ideal.Quotient.mk 𝔭).comp Algebra.TensorProduct.includeLeftRingHom
  have hχψ : ∀ o : LocalLiftingRing.OE Ec, χ o = ψ (algebraMap _ (R.R ⧸ I) o) := fun o => by
    simp only [χ, ψ, RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
      Algebra.TensorProduct.includeRight_apply, Algebra.TensorProduct.includeLeftRingHom_apply]
    congr 1
    rw [Algebra.algebraMap_eq_smul_one, ← TensorProduct.smul_tmul, ← Algebra.algebraMap_eq_smul_one]; rfl
  letI : Algebra (R.R ⧸ I) K := ψ.toAlgebra
  let zc : ℤ_[p] →+* (R.R ⧸ I) := (algebraMap (LocalLiftingRing.OE Ec) (R.R ⧸ I)).comp ((integersRetypeInv Ec).comp (DomainFamilyAlgebra.zp Ec))
  have hz : (algebraMap (R.R ⧸ I) K).comp zc = χ.comp (algebraMap ℤ_[p] (AutomorphyLiftingStatement.Ql p)) :=
    RingHom.ext fun z => (hχψ _).symm
  letI : Algebra ℤ_[p] (IntegerSubring₂ E) := (DomainFamilyAlgebra.zp E).toAlgebra
  have : Module.Finite ℤ_[p] (IntegerSubring₂ E) := DomainFamilyAlgebra.finite_padicInt_integers E
  obtain ⟨s, hs⟩ := Module.Finite.fg_top (R := ℤ_[p]) (M := IntegerSubring₂ E)
  let S : Subalgebra (R.R ⧸ I) K := Algebra.adjoin (R.R ⧸ I) (χ '' ((↑) '' (s : Set (IntegerSubring₂ E))))
  have hint : ∀ a : IntegerSubring₂ E, IsIntegral (R.R ⧸ I) (χ a) := fun a =>
    (DomainFamilyAlgebra.integral_iff.2 (mem_integers_iff_norm_le_one₂₁.1 a.2).2).map_of_comp_eq zc χ hz
  have fin : Module.Finite (R.R ⧸ I) S := Module.Finite.iff_fg.2
    (fg_adjoin_of_finite ((s.finite_toSet.image _).image _) (by rintro _ ⟨_, ⟨a, -, rfl⟩, rfl⟩; exact hint a))
  have hmemS : ∀ a : IntegerSubring₂ E, χ a ∈ S := fun a => by
    have ha : a ∈ Submodule.span ℤ_[p] (s : Set (IntegerSubring₂ E)) := hs ▸ Submodule.mem_top
    induction ha using Submodule.span_induction with
    | mem x hx => exact Algebra.subset_adjoin ⟨_, ⟨x, hx, rfl⟩, rfl⟩
    | zero => simp
    | add x y _ _ hx hy => simpa using add_mem hx hy
    | smul c x _ hx =>
      rw [Algebra.smul_def]
      have e : χ ((algebraMap ℤ_[p] (IntegerSubring₂ E) c * x : IntegerSubring₂ E) : AutomorphyLiftingStatement.Ql p) = algebraMap (R.R ⧸ I) K (zc c) * χ x := by
        rw [Subring.coe_mul, map_mul]; congr 1; exact (RingHom.congr_fun hz c).symm
      rw [e]; exact mul_mem (S.algebraMap_mem _) hx
  let ι : IntegerSubring₂ E →+* S := (χ.comp (IntegerSubring₂ E).subtype).codRestrict S hmemS
  letI : Algebra (IntegerSubring₂ E) S := ι.toAlgebra
  have hS : CA.IsCNL S := CA.isCNL_of_finite_of_isDomain (algebraMap (R.R ⧸ I) S) (RingHom.finite_algebraMap.2 fin)
  have : IsLocalRing S := hS.isLocalRing
  have : IsNoetherianRing S := hS.isNoetherianRing
  have := hcA.isLocalRing
  have := hcA.isNoetherianRing
  have hlocA : IsLocalHom (algebraMap (R.R ⧸ I) S) := ⟨fun a ha => by
    by_contra hna
    have hm : algebraMap (R.R ⧸ I) S a ∈ maximalIdeal S := by
      rw [← CA.radical_map_maximalIdeal (RingHom.IsIntegral.of_finite (RingHom.finite_algebraMap.2 fin))]
      exact Ideal.le_radical (Ideal.mem_map_of_mem _ ((mem_maximalIdeal _).2 hna))
    exact hm ha⟩
  have hpA : ¬ IsUnit (p : R.R ⧸ I) := fun hu => by
    have hp : (p : R.R) ∈ maximalIdeal R.R := by
      have := R.lam ((integersRetypeInv Ec) (p : IntegerSubring₂ Ec)) (by simpa using DomainFamilyAlgebra.norm_p)
      simpa using this
    exact hp (isUnit_of_map_unit (Ideal.Quotient.mk I) _ (by simpa using hu))
  have hpS : ¬ IsUnit (p : S) := fun hu =>
    hpA (isUnit_of_map_unit (algebraMap (R.R ⧸ I) S) _ (by simpa using hu))
  have : IsLocalHom (algebraMap (IntegerSubring₂ E) S) := ⟨fun a ha => by
    by_contra hna
    obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one (norm_pos_iff.2 (NeZero.ne (p : PadicAlgCl p))) (IntegerSubring₂.not_isUnit.1 hna)
    obtain ⟨c, hc⟩ : (p : IntegerSubring₂ E) ∣ a ^ k := DomainFamilyAlgebra.dvd_iff.2 (by simpa using hk.le)
    have hu : IsUnit (algebraMap (IntegerSubring₂ E) S (a ^ k)) := by rw [map_pow]; exact ha.pow k
    rw [hc, map_mul, map_natCast] at hu
    exact hpS (isUnit_of_mul_isUnit_left hu)⟩
  have : Finite (ResidueField S) := DomainFamilyAlgebra.finite_res (algebraMap (R.R ⧸ I) S) (RingHom.finite_algebraMap.2 fin)
  let f (x : (R.R ⧸ I) →ₐ[LocalLiftingRing.OE Ec] AutomorphyLiftingStatement.Ql p) (hx : 𝔭 ≤ RingHom.ker (LocalLiftingRing.bar x)) : S →+* AutomorphyLiftingStatement.Ql p :=
    (Ideal.Quotient.lift 𝔭 (LocalLiftingRing.bar x).toRingHom fun a ha => hx ha).comp S.val.toRingHom
  have hfι : ∀ x hx (a : IntegerSubring₂ E), f x hx (algebraMap (IntegerSubring₂ E) S a) = a := fun x hx a => by
    change (LocalLiftingRing.bar x) ((a : AutomorphyLiftingStatement.Ql p) ⊗ₜ[LocalLiftingRing.OE Ec] (1 : R.R ⧸ I)) = a
    simp [LocalLiftingRing.bar]
  have hfA : ∀ x hx (y : R.R ⧸ I), f x hx (algebraMap (R.R ⧸ I) S y) = x y := fun x hx y => by
    change (LocalLiftingRing.bar x) ((1 : AutomorphyLiftingStatement.Ql p) ⊗ₜ[LocalLiftingRing.OE Ec] y) = x y
    simp [LocalLiftingRing.bar]
  have : CharZero S := RingHom.charZero (f x₁ h₁)
  let B : Dom E := Dom.mk S
  let φ : R.R →+* B.R := (algebraMap (R.R ⧸ I) S).comp (Ideal.Quotient.mk I)
  obtain ⟨b₁, e₁⟩ := B.exists_pt (f x₁ h₁) (hfι x₁ h₁)
  obtain ⟨b₂, e₂⟩ := B.exists_pt (f x₂ h₂) (hfι x₂ h₂)
  refine ⟨B, φ, ?_, fun y hy => ?_, fun b o => ?_, b₁, b₂, fun y => ?_, fun y => ?_⟩
  · exact RingHom.isLocalHom_comp _ _
  · simp [φ, Ideal.Quotient.eq_zero_iff_mem.2 hy]
  · have e : φ (algebraMap (LocalLiftingRing.OE Ec) R.R o) =
        algebraMap (IntegerSubring₂ E) S ⟨(o : AutomorphyLiftingStatement.Ql p), mem_integers_iff_norm_le_one₂₁.2 ⟨hle (mem_coeffIntegers_iff_norm_le_one.1 o.2).1, (mem_coeffIntegers_iff_norm_le_one.1 o.2).2⟩⟩ := by
      apply Subtype.ext
      simp [φ, ι, RingHom.algebraMap_toAlgebra]
      exact (hχψ o).symm
    rw [e]; exact b.lin _
  · rw [e₁]; exact hfA x₁ h₁ _
  · rw [e₂]; exact hfA x₂ h₂ _

end ArtinAllFieldsProofs.KisinRingComponentDomain
