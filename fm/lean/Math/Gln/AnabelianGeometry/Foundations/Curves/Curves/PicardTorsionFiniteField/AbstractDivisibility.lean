import Gln.AnabelianGeometry.Foundations.Curves.Curves.PicardTorsionFiniteField.Statement
import Gln.AnabelianGeometry.Foundations.Curves.Curves.PicardTorsionFiniteField.FiniteTorsionRepresentatives

namespace PadicSections
namespace K

open AbsoluteGrothendieck.ClassGroupPTorsion

noncomputable section

variable {X : Type}

def DegreeZeroClassToClass (X : Type) (Pr : AddSubgroup (X →₀ ℤ)) : AbstractPicZero X Pr →+ (X →₀ ℤ) ⧸ Pr :=
  QuotientAddGroup.lift (Pr.addSubgroupOf (AbstractDivisorDegree X).ker)
    ((QuotientAddGroup.mk' Pr).comp (AbstractDivisorDegree X).ker.subtype) (by
      intro E hE
      rw [AddMonoidHom.mem_ker, AddMonoidHom.comp_apply, QuotientAddGroup.mk'_apply,
        QuotientAddGroup.eq_zero_iff]
      exact AddSubgroup.mem_addSubgroupOf.1 hE)

theorem degreeZeroClassToClass_mk (Pr : AddSubgroup (X →₀ ℤ)) (E : (AbstractDivisorDegree X).ker) :
    DegreeZeroClassToClass X Pr (QuotientAddGroup.mk' (Pr.addSubgroupOf (AbstractDivisorDegree X).ker) E) =
      QuotientAddGroup.mk' Pr (E : X →₀ ℤ) := rfl

theorem degreeZeroClassToClass_inj (Pr : AddSubgroup (X →₀ ℤ)) : Function.Injective (DegreeZeroClassToClass X Pr) := by
  rw [← AddMonoidHom.ker_eq_bot_iff, eq_bot_iff]
  intro a ha
  induction a using QuotientAddGroup.induction_on with
  | H E =>
    rw [AddMonoidHom.mem_ker] at ha
    change QuotientAddGroup.mk' Pr (E : X →₀ ℤ) = 0 at ha
    rw [QuotientAddGroup.mk'_apply, QuotientAddGroup.eq_zero_iff] at ha
    rw [AddSubgroup.mem_bot, QuotientAddGroup.eq_zero_iff]
    exact AddSubgroup.mem_addSubgroupOf.2 ha

theorem mem_ker_abstractDivisorDegree (E : X →₀ ℤ) (h : dg E = 0) : E ∈ (AbstractDivisorDegree X).ker := h

theorem equivMapDomain_pow_mem₂ {τ : Equiv.Perm X} {Pr : AddSubgroup (X →₀ ℤ)}
    (hm : ∀ E : X →₀ ℤ, E ∈ Pr ↔ Finsupp.equivMapDomain τ E ∈ Pr) (m : ℕ) :
    ∀ E ∈ Pr, Finsupp.equivMapDomain (τ ^ m) E ∈ Pr :=
  equivMapDomain_pow_mem (fun E hE => (hm E).1 hE) m

theorem finite_fixedPoints_pow_pow {τ : Equiv.Perm X} {P0 : X} {Pr : AddSubgroup (X →₀ ℤ)} {Q g : ℕ}
    (ax : AbstractFrobeniusSetting X τ P0 Pr Q g) (m : ℕ) (hm : 1 ≤ m) :
    ∀ k : ℕ, 1 ≤ k → {x : X | ((τ ^ m) ^ k) x = x}.Finite := fun k hk => by
  rw [← pow_mul]
  exact ax.fin (m * k) (Nat.mul_pos hm hk)

theorem two_le_pow_of_frobeniusSetting {τ : Equiv.Perm X} {P0 : X} {Pr : AddSubgroup (X →₀ ℤ)} {Q g : ℕ}
    (ax : AbstractFrobeniusSetting X τ P0 Pr Q g) (m : ℕ) (hm : 1 ≤ m) : 2 ≤ Q ^ m :=
  le_trans ax.two_le (Nat.le_self_pow (by omega) Q)

theorem abstractFrobeniusSetting_pow_basePoint {τ : Equiv.Perm X} {P0 : X} {Pr : AddSubgroup (X →₀ ℤ)} {Q g : ℕ}
    (ax : AbstractFrobeniusSetting X τ P0 Pr Q g) (m : ℕ) : (τ ^ m) P0 = P0 :=
  Equiv.Perm.pow_apply_eq_self_of_apply_eq_self ax.fix0 m

theorem abstractFrobeniusSetting_finite_classes {τ : Equiv.Perm X} {P0 : X} {Pr : AddSubgroup (X →₀ ℤ)} {Q g : ℕ}
    (ax : AbstractFrobeniusSetting X τ P0 Pr Q g) (m : ℕ) (hm : 1 ≤ m) : (InvariantDegreeZeroClasses (τ ^ m) Pr : Set ((X →₀ ℤ) ⧸ Pr)).Finite := by
  have h := (classesOnLine_holds₂ X (τ ^ m) P0 Pr (Q ^ m) g (two_le_pow_of_frobeniusSetting ax m hm) (abstractFrobeniusSetting_pow_basePoint ax m)
    ax.degree_principal (mul_ncard_effective_eq_sum newton_eulerProductLogDeriv_holds (τ ^ m) ℂ (finite_fixedPoints_pow_pow ax m hm)).1 (ax.cnt m hm)).1
  exact Set.finite_coe_iff.1 h

theorem abstractPicZero_finite_subset_finite_subgroup (hF : TorsionClassesInvariantUnderSomePower) {τ : Equiv.Perm X} {P0 : X} {Pr : AddSubgroup (X →₀ ℤ)}
    {Q g : ℕ} (ax : AbstractFrobeniusSetting X τ P0 Pr Q g) :
    ∀ S : Set (AbstractPicZero X Pr), S.Finite → ∃ G : AddSubgroup (AbstractPicZero X Pr), (G : Set (AbstractPicZero X Pr)).Finite ∧ S ⊆ G := by
  intro S hSf
  obtain ⟨m, hm, -, hS⟩ := hF X τ P0 Pr Q g ax S hSf 1 le_rfl
  have hfin : ((DegreeZeroClassToClass X Pr) ⁻¹' (InvariantDegreeZeroClasses (τ ^ m) Pr : Set ((X →₀ ℤ) ⧸ Pr))).Finite :=
    Set.Finite.preimage (degreeZeroClassToClass_inj Pr).injOn (abstractFrobeniusSetting_finite_classes ax m hm)
  refine ⟨(InvariantDegreeZeroClasses (τ ^ m) Pr).comap (DegreeZeroClassToClass X Pr), hfin, fun x hx => ?_⟩
  obtain ⟨E, hE, rfl⟩ := hS x hx
  change DegreeZeroClassToClass X Pr _ ∈ InvariantDegreeZeroClasses (τ ^ m) Pr
  rw [degreeZeroClassToClass_mk]
  exact ⟨(E : X →₀ ℤ), ⟨hE, E.2⟩, rfl⟩

theorem abstractPicZeroPrimeDivisible_of_invariant (hF : TorsionClassesInvariantUnderSomePower) : AbstractPicZeroPrimeDivisible := by
  intro X τ P0 Pr Q g ax l hl hT x
  classical
  obtain ⟨R, hRf, hR⟩ := exists_finite_representatives_mod_nsmul l hT (abstractPicZero_finite_subset_finite_subgroup hF ax)
  obtain ⟨m, hm, -, hS⟩ := hF X τ P0 Pr Q g ax (insert x R) (hRf.insert x) 1 le_rfl
  obtain ⟨Ex, hEx, hxE⟩ := hS x (Set.mem_insert _ _)
  have braidPermutation₂ := equivMapDomain_pow_mem₂ ax.principalIffMapPrincipal m
  let c0 : InvariantDegreeZeroClasses (τ ^ m) Pr := ⟨QuotientAddGroup.mk' Pr (Ex : X →₀ ℤ), (Ex : X →₀ ℤ), ⟨hEx, Ex.2⟩, rfl⟩
  obtain ⟨c, hc⟩ := invariantClassNorm_surjective newton_eulerProductLogDeriv_holds classesOnLine_holds₂ l hl.one_le (τ ^ m) P0 Pr (Q ^ m) g
    (two_le_pow_of_frobeniusSetting ax m hm) (abstractFrobeniusSetting_pow_basePoint ax m) ax.degree_principal braidPermutation₂ (finite_fixedPoints_pow_pow ax m hm)
    (ax.cnt m hm) c0
  obtain ⟨E, hE, hcE⟩ := c.2
  have hN := N_mk (τ ^ m) Pr braidPermutation₂ l c E hcE.symm
  rw [hc] at hN
  change QuotientAddGroup.mk' Pr (Ex : X →₀ ℤ) = QuotientAddGroup.mk' Pr (divisorNorm (τ ^ m) l E) at hN
  obtain ⟨r, hrR, z, hyz⟩ :=
    hR (QuotientAddGroup.mk' (Pr.addSubgroupOf (AbstractDivisorDegree X).ker) ⟨E, mem_ker_abstractDivisorDegree E hE.2⟩)
  obtain ⟨ER, hER, hrE⟩ := hS r (Set.mem_insert_of_mem _ hrR)
  obtain ⟨EZ, rfl⟩ := QuotientAddGroup.mk'_surjective (Pr.addSubgroupOf (AbstractDivisorDegree X).ker) z
  subst hrE
  have h1 := congrArg (DegreeZeroClassToClass X Pr) hyz
  rw [map_add, map_nsmul, degreeZeroClassToClass_mk, degreeZeroClassToClass_mk, degreeZeroClassToClass_mk] at h1
  rw [← map_nsmul, ← map_add] at h1
  have h2 := congrArg (divisorClassNorm (τ ^ m) Pr braidPermutation₂ l) h1
  change QuotientAddGroup.mk' Pr (divisorNorm (τ ^ m) l E) =
    QuotientAddGroup.mk' Pr (divisorNorm (τ ^ m) l ((ER : X →₀ ℤ) + l • (EZ : X →₀ ℤ))) at h2
  rw [map_add, map_nsmul, divisorNorm_of_invariant l hER] at h2
  have hW : dg ((ER : X →₀ ℤ) + divisorNorm (τ ^ m) l (EZ : X →₀ ℤ)) = 0 := by
    have hR0 : dg (ER : X →₀ ℤ) = 0 := ER.2
    have hZ0 : dg (EZ : X →₀ ℤ) = 0 := EZ.2
    rw [zetaNorm_degree_add, degree_divisorNorm, hR0, hZ0]; simp
  refine ⟨QuotientAddGroup.mk' _ ⟨_, mem_ker_abstractDivisorDegree _ hW⟩, degreeZeroClassToClass_inj Pr ?_⟩
  rw [map_nsmul, degreeZeroClassToClass_mk, ← hxE, degreeZeroClassToClass_mk, ← map_nsmul, hN, h2, smul_add]

end

end K
end PadicSections
