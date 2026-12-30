import Mathlib
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Algebra.Idempotents.RootOfUnityIdempotents
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Proofs.OpenCommand
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.ThetaGroups.Action
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.ThetaGroups.GroupLaw
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.AbelianVarieties.ThetaGroup.BaseChangeHom
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.AbelianVarieties.ThetaGroup.GluingAlongIdempotents
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Algebra.RootsOfUnity.OrderIsUnit
section
namespace FermatProofs.S_AddChar_exists_completeOrthogonalIdempotents_forall_mul_eq_pow_mul_of_forall_isUnit_one_sub_pow

set_option autoImplicit false

universe u

open Finset

namespace CharDecomp

variable {R : Type u} [CommRing R]

theorem isUnit_pow_sub_pow {ζ : R} {m : ℕ} (hζ : ζ ^ m = 1)
    (hζu : ∀ j : ℕ, 0 < j → j < m → IsUnit (1 - ζ ^ j)) {i j : ℕ} (hi : i < m) (hj : j < m) (hij : i ≠ j) :
    IsUnit (ζ ^ i - ζ ^ j) := by
  have hm : m ≠ 0 := by rintro rfl; exact absurd hi (Nat.not_lt_zero _)
  have hζU : IsUnit ζ := IsUnit.of_pow_eq_one hζ hm
  rcases lt_or_gt_of_ne hij with h | h
  · have : ζ ^ i - ζ ^ j = ζ ^ i * (1 - ζ ^ (j - i)) := by
      rw [mul_sub, mul_one, ← pow_add, Nat.add_sub_cancel' h.le]
    rw [this]
    exact (hζU.pow i).mul (hζu (j - i) (Nat.sub_pos_of_lt h) (lt_of_le_of_lt (Nat.sub_le j i) hj))
  · have : ζ ^ i - ζ ^ j = -(ζ ^ j * (1 - ζ ^ (i - j))) := by
      rw [mul_sub, mul_one, ← pow_add, Nat.add_sub_cancel' h.le, neg_sub]
    rw [this]
    exact ((hζU.pow j).mul (hζu (i - j) (Nat.sub_pos_of_lt h) (lt_of_le_of_lt (Nat.sub_le i j) hi))).neg

theorem refine {G : Type} [Fintype G] [DecidableEq G] {m : ℕ}
    (e : G → Fin m → R) (he : ∀ g, CompleteOrthogonalIdempotents (e g)) :
    CompleteOrthogonalIdempotents (fun k : G → Fin m => ∏ g, e g (k g)) := by
  classical
  rw [CompleteOrthogonalIdempotents.iff_ortho_complete]
  constructor
  · intro k k' hkk'
    obtain ⟨g₀, hg₀⟩ : ∃ g₀, k g₀ ≠ k' g₀ := by
      by_contra h; push Not at h; exact hkk' (funext h)
    show (∏ g, e g (k g)) * (∏ g, e g (k' g)) = 0
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_eq_zero (Finset.mem_univ g₀) ((he g₀).ortho hg₀)
  · rw [← Fintype.prod_sum]
    exact Finset.prod_eq_one fun g _ => (he g).complete

theorem main (N : ℕ) (hd : IsUnit ((N + 1 : ℕ) : R))
    (ζ : R) (hζ : ζ ^ (N + 1) = 1) (hζu : ∀ j : ℕ, 0 < j → j < N + 1 → IsUnit (1 - ζ ^ j))
    {G : Type} [AddCommGroup G] [Fintype G] [DecidableEq G] (hG : ∀ g : G, (N + 1) • g = 0) (χ : AddChar G R) :
    ∃ e : (G → Fin (N + 1)) → R, CompleteOrthogonalIdempotents e ∧
      ∀ k : G → Fin (N + 1), ∃ c : G →+ ZMod (N + 1), ∀ g : G, χ g * e k = ζ ^ (c g).val * e k := by
  classical
  have hχ : ∀ g : G, χ g ^ (N + 1) = 1 := by
    intro g; rw [← AddChar.map_nsmul_eq_pow, hG, AddChar.map_zero_eq_one]
  choose eg heg₁ heg₂ using fun g : G => exists_completeOrthogonalIdempotents_mul_eq_pow_mul_of_pow_eq_one_of_forall_isUnit_one_sub_pow R N hd ζ hζ hζu (χ g) (hχ g)
  refine ⟨fun k => ∏ g, eg g (k g), refine eg heg₁, fun k => ?_⟩
  show ∃ c : G →+ ZMod (N + 1), ∀ g : G, χ g * (∏ g', eg g' (k g')) = ζ ^ (c g).val * ∏ g', eg g' (k g')
  set E : R := ∏ g', eg g' (k g') with hE

  have hEk : ∀ g : G, χ g * E = ζ ^ (k g : ℕ) * E := by
    intro g
    simp only [hE]
    rw [← Finset.mul_prod_erase Finset.univ (fun g' => eg g' (k g')) (Finset.mem_univ g), ← mul_assoc, heg₂ g (k g), mul_assoc]
  by_cases hadd : ∀ g g' : G, ((k (g + g') : ℕ) : ZMod (N + 1)) = (k g : ℕ) + (k g' : ℕ)
  · refine ⟨AddMonoidHom.mk' (fun g => ((k g : ℕ) : ZMod (N + 1))) hadd, fun g => ?_⟩
    rw [hEk g]
    congr 2
    show (k g : ℕ) = (((k g : ℕ) : ZMod (N + 1))).val
    rw [ZMod.val_natCast, Nat.mod_eq_of_lt (k g).2]
  ·
    refine ⟨0, fun g => ?_⟩
    push Not at hadd
    obtain ⟨g, g', hne⟩ := hadd
    have hE0 : E = 0 := by
      have h1 : ζ ^ (k (g + g') : ℕ) * E = ζ ^ (((k g : ℕ) + (k g' : ℕ)) % (N + 1)) * E := by
        rw [← hEk, AddChar.map_add_eq_mul, mul_assoc, hEk g', mul_left_comm, hEk g, ← mul_assoc, ← pow_add,
          Nat.add_comm (k g' : ℕ) (k g : ℕ)]
        congr 1
        conv_lhs => rw [← Nat.mod_add_div ((k g : ℕ) + (k g' : ℕ)) (N + 1), pow_add, pow_mul, hζ, one_pow, mul_one]
      have h2 : (ζ ^ (k (g + g') : ℕ) - ζ ^ (((k g : ℕ) + (k g' : ℕ)) % (N + 1))) * E = 0 := by
        rw [sub_mul, h1, sub_self]
      have hne' : (k (g + g') : ℕ) ≠ ((k g : ℕ) + (k g' : ℕ)) % (N + 1) := by
        intro h
        apply hne
        rw [← Nat.cast_add, ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt (k (g + g')).2, h]
      exact ((isUnit_pow_sub_pow hζ hζu (k (g + g')).2 (Nat.mod_lt _ (Nat.succ_pos N)) hne').mul_right_eq_zero).mp h2
    rw [hE0, mul_zero, mul_zero]

end CharDecomp

theorem solution
    (R : Type u) [CommRing R] (N : ℕ) (hd : IsUnit ((N + 1 : ℕ) : R))
    (ζ : R) (hζ : ζ ^ (N + 1) = 1) (hζu : ∀ j : ℕ, 0 < j → j < N + 1 → IsUnit (1 - ζ ^ j))
    {G : Type} [AddCommGroup G] [Fintype G] [DecidableEq G] (hG : ∀ g : G, (N + 1) • g = 0) (χ : AddChar G R) :
    ∃ e : (G → Fin (N + 1)) → R, CompleteOrthogonalIdempotents e ∧
      ∀ k : G → Fin (N + 1), ∃ c : G →+ ZMod (N + 1), ∀ g : G, χ g * e k = ζ ^ (c g).val * e k :=
  CharDecomp.main N hd ζ hζ hζu hG χ
end S_AddChar_exists_completeOrthogonalIdempotents_forall_mul_eq_pow_mul_of_forall_isUnit_one_sub_pow
end FermatProofs
end
section

set_option autoImplicit false

universe u

theorem AddChar.exists_completeOrthogonalIdempotents_forall_mul_eq_pow_mul_of_forall_isUnit_one_sub_pow
    (R : Type u) [CommRing R] (N : ℕ) (hd : IsUnit ((N + 1 : ℕ) : R))
    (ζ : R) (hζ : ζ ^ (N + 1) = 1) (hζu : ∀ j : ℕ, 0 < j → j < N + 1 → IsUnit (1 - ζ ^ j))
    {G : Type} [AddCommGroup G] [Fintype G] [DecidableEq G] (hG : ∀ g : G, (N + 1) • g = 0) (χ : AddChar G R) :
    ∃ e : (G → Fin (N + 1)) → R, CompleteOrthogonalIdempotents e ∧
      ∀ k : G → Fin (N + 1), ∃ c : G →+ ZMod (N + 1), ∀ g : G, χ g * e k = ζ ^ (c g).val * e k := by p2m_exact_reverting @_root_.FermatProofs.S_AddChar_exists_completeOrthogonalIdempotents_forall_mul_eq_pow_mul_of_forall_isUnit_one_sub_pow.solution
end
section
namespace FermatProofs.S_AlgebraicGeometry_Polarisation_ThetaPt_exists_forall_act_eq_baseScalar_addChar_smul_of_forall_addMonoidHom

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian AlgebraicGeometry.Polarisation
open scoped BigOperators

namespace ThetaCharacterAction

theorem mul_val_congr {S : Type} [CommRing S] {A : Scheme.{0}} {f : A ⟶ Spec (CommRingCat.of S)} (L : RelativeGroupLaw S f)
    {T : Scheme.{0}} {t₁ t₂ : T ⟶ Spec (CommRingCat.of S)} (h : t₁ = t₂)
    (x y : SchemeHomOver t₁ f) (x' y' : SchemeHomOver t₂ f) (hx : x.1 = x'.1) (hy : y.1 = y'.1) :
    (L.mul t₁ x y).1 = (L.mul t₂ x' y').1 := by
  subst h
  have hx' : x = x' := Subtype.ext hx
  have hy' : y = y' := Subtype.ext hy
  subst hx' hy'
  rfl

end ThetaCharacterAction

theorem solution
    {S : Type} [CommRing S] {A : Scheme.{0}} (f : A ⟶ Spec (CommRingCat.of S)) (L : RelativeGroupLaw S f) (𝓛 : A.Modules)
    {R : Type} [CommRing R] (t : Spec (CommRingCat.of R) ⟶ Spec (CommRingCat.of S))
    (N : ℕ) (ζ : R) (hζ : ζ ^ (N + 1) = 1) (hζu : ∀ j : ℕ, 0 < j → j < N + 1 → IsUnit (1 - ζ ^ j))
    {g : ℕ} (δ : Fin g → ℕ) [∀ i, NeZero (δ i)] (e : Fin (N + 1) ≃ ((i : Fin g) → ZMod (δ i)))
    (σ : ((i : Fin g) → ZMod (δ i)) → Γ((Scheme.Modules.pullback (pullback.fst f t)).obj 𝓛, ⊤))
    (η : (((i : Fin g) → ZMod (δ i)) →+ ZMod (N + 1)) → ThetaPt f L 𝓛 t)
    (hη : ∀ (c : ((i : Fin g) → ZMod (δ i)) →+ ZMod (N + 1)) (h : (i : Fin g) → ZMod (δ i)),
      (η c).act (σ h) = Polarisation.baseScalar f t (ζ ^ (c h).val) • σ h)
    (χ : AddChar ((i : Fin g) → ZMod (δ i)) R) :
    ∃ θ : ThetaPt f L 𝓛 t, ∀ h : (i : Fin g) → ZMod (δ i), θ.act (σ h) = Polarisation.baseScalar f t (χ h) • σ h := by
  classical

  have hd : IsUnit ((N + 1 : ℕ) : R) := isUnit_natCast_succ_of_pow_eq_one_of_forall_isUnit_one_sub_pow R N ζ hζ hζu
  have hG : ∀ hh : (i : Fin g) → ZMod (δ i), (N + 1) • hh = 0 := by
    intro hh
    have hcard : Fintype.card ((i : Fin g) → ZMod (δ i)) = N + 1 := by
      rw [← Fintype.card_fin (N + 1)]; exact (Fintype.card_congr e).symm
    rw [← hcard]; exact card_nsmul_eq_zero

  obtain ⟨E, hE, hEχ⟩ :=
    AddChar.exists_completeOrthogonalIdempotents_forall_mul_eq_pow_mul_of_forall_isUnit_one_sub_pow R N hd ζ hζ hζu hG χ
  choose cc hcc using hEχ

  let eK : (((i : Fin g) → ZMod (δ i)) → Fin (N + 1)) ≃ Fin (Fintype.card (((i : Fin g) → ZMod (δ i)) → Fin (N + 1))) :=
    Fintype.equivFin _
  let ε : Fin (Fintype.card (((i : Fin g) → ZMod (δ i)) → Fin (N + 1))) → R := fun j => E (eK.symm j)
  have hε : ∀ j, IsIdempotentElem (ε j) := fun j => hE.idem _
  have hsum : ∑ j, ε j = 1 := by
    show ∑ j, E (eK.symm j) = 1
    rw [← hE.complete]; exact Equiv.sum_comp eK.symm E
  have horth : ∀ j l, j ≠ l → ε j * ε l = 0 := fun j l hjl => hE.ortho (fun h => hjl (eK.symm.injective h))

  let ψ : ∀ j, R →+* Localization.Away (ε j) := fun j => algebraMap R (Localization.Away (ε j))
  let tj : ∀ j, Spec (CommRingCat.of (Localization.Away (ε j))) ⟶ Spec (CommRingCat.of S) :=
    fun j => Spec.map (CommRingCat.ofHom (ψ j)) ≫ t
  have hcondj : ∀ j, pullback.fst f (tj j) ≫ f = (pullback.snd f (tj j) ≫ Spec.map (CommRingCat.ofHom (ψ j))) ≫ t := by
    intro j; rw [pullback.condition, Category.assoc]
  obtain ⟨b, hb₁, hb₂⟩ : ∃ b : ∀ j, pullback f (tj j) ⟶ pullback f t,
      (∀ j, b j ≫ pullback.fst f t = pullback.fst f (tj j)) ∧
      (∀ j, b j ≫ pullback.snd f t = pullback.snd f (tj j) ≫ Spec.map (CommRingCat.ofHom (ψ j))) :=
    ⟨fun j => pullback.lift (pullback.fst f (tj j)) (pullback.snd f (tj j) ≫ Spec.map (CommRingCat.ofHom (ψ j))) (hcondj j),
      fun j => pullback.lift_fst _ _ _, fun j => pullback.lift_snd _ _ _⟩
  obtain ⟨c⟩ : Nonempty (∀ j, (Scheme.Modules.pullback (b j)).obj ((Scheme.Modules.pullback (pullback.fst f t)).obj 𝓛) ≅
      (Scheme.Modules.pullback (pullback.fst f (tj j))).obj 𝓛) :=
    ⟨fun j => (Scheme.Modules.pullbackComp (b j) (pullback.fst f t)).app 𝓛 ≪≫ (Scheme.Modules.pullbackCongr (hb₁ j)).app 𝓛⟩

  have hgid : CategoryTheory.IsPullback (𝟙 A) f f (Spec.map (CommRingCat.ofHom (RingHom.id S))) := by
    rw [CommRingCat.ofHom_id, Spec.map_id]; exact CategoryTheory.IsPullback.of_id_fst
  have hmulid : ∀ {T : Scheme.{0}} (t'' : T ⟶ Spec (CommRingCat.of S)) (x y : SchemeHomOver t'' f),
      (L.mul t'' x y).1 ≫ 𝟙 A =
        (L.mul (t'' ≫ Spec.map (CommRingCat.ofHom (RingHom.id S)))
          ⟨x.1 ≫ 𝟙 A, by rw [Category.assoc, hgid.w, ← Category.assoc, x.2]⟩
          ⟨y.1 ≫ 𝟙 A, by rw [Category.assoc, hgid.w, ← Category.assoc, y.2]⟩).1 := by
    intro T t'' x y
    rw [Category.comp_id]
    apply ThetaCharacterAction.mul_val_congr L
    · rw [CommRingCat.ofHom_id, Spec.map_id, Category.comp_id]
    · exact (Category.comp_id _).symm
    · exact (Category.comp_id _).symm
  have hr : ∀ j, Spec.map (CommRingCat.ofHom (ψ j)) ≫ t = tj j ≫ Spec.map (CommRingCat.ofHom (RingHom.id S)) := by
    intro j; rw [CommRingCat.ofHom_id, Spec.map_id, Category.comp_id]
  have hb₁' : ∀ j, b j ≫ pullback.fst f t = pullback.fst f (tj j) ≫ 𝟙 A := fun j => by rw [hb₁, Category.comp_id]
  have hβ := fun j =>
    AlgebraicGeometry.Polarisation.ThetaPt.exists_monoidHom_pt_comp_eq_act_eq_of_isPullback (RingHom.id S) L L (𝟙 A) hgid
      hmulid 𝓛 𝓛 t (tj j) (ψ j) (hr j) (b j) (hb₁' j) (hb₂ j) (c j)
  choose β hβpt hβact hβsc hβu using hβ

  have hbapp : ∀ j (r : R), (b j).app ⊤ (Polarisation.baseScalar f t r) = Polarisation.baseScalar f (tj j) (ψ j r) := by
    intro j r
    show ((b j).appTop).hom ((pullback.snd f t).appTop.hom ((Scheme.ΓSpecIso (CommRingCat.of R)).inv.hom r)) =
      (pullback.snd f (tj j)).appTop.hom ((Scheme.ΓSpecIso (CommRingCat.of (Localization.Away (ε j)))).inv.hom (ψ j r))
    rw [← CommRingCat.comp_apply, ← Scheme.Hom.comp_appTop, hb₂, Scheme.Hom.comp_appTop, CommRingCat.comp_apply]
    congr 1
    exact (congrArg (fun k => (CommRingCat.Hom.hom k) r) (Scheme.ΓSpecIso_inv_naturality (CommRingCat.ofHom (ψ j)))).symm
  have hTsmul : ∀ j (r : R) (s : Γ((Scheme.Modules.pullback (pullback.fst f t)).obj 𝓛, ⊤)),
      (c j).hom.app ⊤ (Scheme.Modules.pullbackLocalSection (b j) (Polarisation.baseScalar f t r • s) :
          Γ((Scheme.Modules.pullback (b j)).obj ((Scheme.Modules.pullback (pullback.fst f t)).obj 𝓛), ⊤)) =
        Polarisation.baseScalar f (tj j) (ψ j r) •
          (c j).hom.app ⊤ (Scheme.Modules.pullbackLocalSection (b j) s :
            Γ((Scheme.Modules.pullback (b j)).obj ((Scheme.Modules.pullback (pullback.fst f t)).obj 𝓛), ⊤)) := by
    intro j r s
    rw [Scheme.Modules.pullbackLocalSection_smul]
    refine (Scheme.Modules.Hom.app_smul (c j).hom _ _).trans ?_
    exact congrArg (fun x => x • _) (hbapp j r)

  have hψχ : ∀ j hh, ψ j (χ hh) = ψ j (ζ ^ (cc (eK.symm j) hh).val) := by
    intro j hh
    have hunit : IsUnit (ψ j (ε j)) := IsLocalization.Away.algebraMap_isUnit (ε j)
    have hone : ψ j (ε j) = 1 := (IsIdempotentElem.iff_eq_one_of_isUnit hunit).mp ((hε j).map (ψ j))
    have := congrArg (ψ j) (hcc (eK.symm j) hh)
    rw [map_mul, map_mul] at this
    change ψ j (χ hh) * ψ j (ε j) = ψ j (ζ ^ (cc (eK.symm j) hh).val) * ψ j (ε j) at this
    rwa [hone, mul_one, mul_one] at this

  obtain ⟨θ, -, -, hθ⟩ := AlgebraicGeometry.Polarisation.ThetaPt.exists_pt_eq_comp_act_eq_of_isIdempotentElem_of_sum_eq_one f L 𝓛 t ε hε hsum horth b hb₁ hb₂ c (fun j => β j (η (cc (eK.symm j))))
  refine ⟨θ, fun hh => hθ _ _ fun j => ?_⟩
  rw [hβact, hη, hTsmul, hTsmul, ← hψχ]
end S_AlgebraicGeometry_Polarisation_ThetaPt_exists_forall_act_eq_baseScalar_addChar_smul_of_forall_addMonoidHom
end FermatProofs
end
section
attribute [-instance] AlgebraicGeometry.Polarisation.ThetaPt.instMul AlgebraicGeometry.Polarisation.ThetaPt.instPowInt AlgebraicGeometry.Polarisation.ThetaPt.instDiv AlgebraicGeometry.Polarisation.ThetaPt.instGroup AlgebraicGeometry.Polarisation.ThetaPt.instInv AlgebraicGeometry.Polarisation.ThetaPt.instOne AlgebraicGeometry.Polarisation.PtGrp.instGroup AlgebraicGeometry.Polarisation.ThetaPt.instPowNat CategoryTheory.Pseudofunctor.CoGrothendieck.isIso_homMk GoodReductionJacobian.RelativeGroupLaw.AlgPoints.instAddCommGroup GoodReductionJacobian.RelativeGroupLaw.AlgPoints.instDistribMulAction GoodReductionJacobian.RelativeGroupLaw.AlgPoints.instInhabited GoodReductionJacobian.RelativeGroupLaw.isIso_endKerStr_schemeHomOverId TateModule.instModule TateModule.instSMul GaloisRepAdic.instAddCommGroup GaloisRepAdic.instFree GaloisRepAdic.instFinite GaloisRepAdic.instModule ResidualGaloisRep.instModule ResidualGaloisRep.instModuleFinite ResidualGaloisRep.instAddCommGroup WeierstrassCurve.Affine.Point.instSMulCommClassAlgEquivZModTorsionBy instDecEqAlgebraicClosureRat WeierstrassCurve.Affine.Point.instDistribMulActionAlgEquiv WeierstrassCurve.Affine.Point.instModuleZModTorsionBy WeierstrassCurve.Affine.Point.instSMulTorsionBy WeierstrassCurve.Affine.Point.instDistribMulActionTorsionBy WeierstrassCurve.Affine.Point.instSMulAlgEquiv WeierstrassCurve.Affine.Point.instFinite
attribute [-simp] AlgebraicGeometry.Polarisation.ThetaPt.mul_pt AlgebraicGeometry.Polarisation.ThetaPt.ofScalar_pt AlgebraicGeometry.Polarisation.baseScalarHom_apply AlgebraicGeometry.Polarisation.ThetaPt.ofUnit_pt AlgebraicGeometry.Polarisation.translateIso_hom AlgebraicGeometry.Polarisation.ThetaPt.inv_pt AlgebraicGeometry.Polarisation.translateIso_inv AlgebraicGeometry.Polarisation.ThetaPt.one_pt AlgebraicGeometry.Scheme.Modules.fibration.autOfIso_hom_fiber AlgebraicGeometry.Scheme.Modules.fibration.autOfIso_hom_base AlgebraicGeometry.Scheme.Modules.homothety_app AlgebraicGeometry.Polarisation.ThetaPt.ptHom_apply AlgebraicGeometry.Scheme.Modules.fibration_map_toFunctor CategoryTheory.Pseudofunctor.CoGrothendieck.homMk_base CategoryTheory.Pseudofunctor.CoGrothendieck.isoMk_hom AlgebraicGeometry.RiemannForm.thetaGroup.pt_liftOfIso AlgebraicGeometry.RiemannForm.modulePair_fiber AlgebraicGeometry.RiemannForm.pt_levelLift AlgebraicGeometry.RiemannForm.modulePair_base AlgebraicGeometry.RiemannForm.thetaGroup.pt_apply AlgebraicGeometry.RiemannForm.translationIso_hom AlgebraicGeometry.Scheme.Modules.fibration_obj CategoryTheory.Pseudofunctor.CoGrothendieck.homMk_fiber AlgebraicGeometry.RiemannForm.ofUnitPt_toUnitPt AlgebraicGeometry.RiemannForm.toUnitPt_coe AlgebraicGeometry.RiemannForm.toUnitPt_ofUnitPt AlgebraicGeometry.RiemannForm.ofUnitPt_coe GoodReductionJacobian.RelativeGroupLaw.AlgPoints.ofPoint_toPoint GoodReductionJacobian.RelativeGroupLaw.AlgPoints.toPoint_map_coe GoodReductionJacobian.RelativeGroupLaw.AlgPoints.torsionByEquiv_symm_apply_coe GoodReductionJacobian.RelativeGroupLaw.AlgPoints.toPoint_ofPoint GoodReductionJacobian.RelativeGroupLaw.AlgPoints.torsionByEquiv_apply_coe GoodReductionJacobian.RelativeGroupLaw.AlgPoints.equivPoint_symm_apply GoodReductionJacobian.RelativeGroupLaw.AlgPoints.mapPoint_coe GoodReductionJacobian.RelativeGroupLaw.AlgPoints.toPoint_smul_coe GoodReductionJacobian.RelativeGroupLaw.AlgPoints.equivPoint_apply NeronModelInfra.schemeHomOverNpow_succ NeronModelInfra.schemeHomOverNpow_zero NeronModelInfra.NeronModelPropertyBundle.endExtensionEquiv_symm_restrict NeronModelInfra.schemeHomOverComp_id_left
attribute [-simp] NeronModelInfra.schemeHomOverComp_id_right NeronModelInfra.schemeHomOverId_coe NeronModelInfra.NeronModelPropertyBundle.endExtensionEquiv_apply NeronModelInfra.NeronModelPropertyBundle.restrict_endExtensionEquiv_symm NeronModelInfra.schemeHomOverComp_coe TateModule.smul_apply TateModule.coe_mulP TateModule.proj_apply TateModule.coe_add TateModule.coe_sub WeierstrassCurve.tateModuleRepOfBasis_V TateModule.coe_zero TateModule.rep_apply WeierstrassCurve.tateModuleRep_V WeierstrassCurve.tateModuleRepOfBasis_ρ_apply GaloisRep.padicIntToRingLevel_apply TateModule.coe_neg WeierstrassCurve.tateModuleRep_ρ_apply GaloisRepAdic.mk.injEq GaloisRepAdic.mk.sizeOf_spec GaloisRepAdic.Equiv.mk.sizeOf_spec GaloisRepAdic.Equiv.mk.injEq ResidualGaloisRep.mk.sizeOf_spec ResidualGaloisRep.mk.injEq WeierstrassCurve.Affine.Point.galoisRepModuleEnd_apply FreyPackage.mk.sizeOf_spec FreyPackage.mk.injEq ResidualGaloisRep.Equiv.mk.sizeOf_spec ResidualGaloisRep.Equiv.mk.injEq

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian AlgebraicGeometry.Polarisation

theorem AlgebraicGeometry.Polarisation.ThetaPt.exists_forall_act_eq_baseScalar_addChar_smul_of_forall_addMonoidHom
    {S : Type} [CommRing S] {A : Scheme.{0}} (f : A ⟶ Spec (CommRingCat.of S)) (L : RelativeGroupLaw S f) (𝓛 : A.Modules)
    {R : Type} [CommRing R] (t : Spec (CommRingCat.of R) ⟶ Spec (CommRingCat.of S))
    (N : ℕ) (ζ : R) (hζ : ζ ^ (N + 1) = 1) (hζu : ∀ j : ℕ, 0 < j → j < N + 1 → IsUnit (1 - ζ ^ j))
    {g : ℕ} (δ : Fin g → ℕ) [∀ i, NeZero (δ i)] (e : Fin (N + 1) ≃ ((i : Fin g) → ZMod (δ i)))
    (σ : ((i : Fin g) → ZMod (δ i)) → Γ((Scheme.Modules.pullback (pullback.fst f t)).obj 𝓛, ⊤))
    (η : (((i : Fin g) → ZMod (δ i)) →+ ZMod (N + 1)) → ThetaPt f L 𝓛 t)
    (hη : ∀ (c : ((i : Fin g) → ZMod (δ i)) →+ ZMod (N + 1)) (h : (i : Fin g) → ZMod (δ i)),
      (η c).act (σ h) = Polarisation.baseScalar f t (ζ ^ (c h).val) • σ h)
    (χ : AddChar ((i : Fin g) → ZMod (δ i)) R) :
    ∃ θ : ThetaPt f L 𝓛 t, ∀ h : (i : Fin g) → ZMod (δ i), θ.act (σ h) = Polarisation.baseScalar f t (χ h) • σ h := by p2m_exact_reverting @_root_.FermatProofs.S_AlgebraicGeometry_Polarisation_ThetaPt_exists_forall_act_eq_baseScalar_addChar_smul_of_forall_addMonoidHom.solution
end
