import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.HalfIntegralShift.GeneralizedEigenspaces
set_option autoImplicit false
set_option maxHeartbeats 800000
open NumberField IsDedekindDomain Filter CategoryTheory Matrix
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.HalfIntegralShiftReduction
open ArtinGalois.ZCoh
variable {L : NumberFieldOddRank} {M : Type} [AddCommGroup M] [Module ℂ M] (σ : Representation ℂ (GL (Fin L.N) L.K) M)
  {U : Subgroup (FiniteAdelicGL₁₂ L)} {Uw : ∀ w : RamanujanSelberg.Pl L.K, Subgroup (GL' L w)} {S : Set (RamanujanSelberg.Pl L.K)}
  (η : (FiniteAdeleRing (𝓞 L.K) L.K)ˣ →* ℂˣ)

def ed : FiniteAdelicGL₁₂ L →* ℂˣ := η.comp GeneralLinearGroup.det

def tw : Representation ℂ (GL (Fin L.N) L.K) M where
  toFun γ := (ed η (iK L γ) : ℂ) • σ γ
  map_one' := by simp
  map_mul' a b := by
    rw [map_mul, map_mul, map_mul, Units.val_mul, smul_mul_smul_comm]

def twL : LevelFunctions₂ L (R := ℂ) (M := M) U →ₗ[ℂ] (FiniteAdelicGL₁₂ L → M) where
  toFun f := fun g => (ed η g : ℂ) • f.1 g
  map_add' f f' := funext fun g => smul_add (ed η g : ℂ) _ _
  map_smul' r f := funext fun g => smul_comm (ed η g : ℂ) r _

variable (hη : ∀ u ∈ U, ed η u = 1)

include hη in
theorem twistedFunction_mem_level (f : LevelFunctions₂ L (R := ℂ) (M := M) U) : twL η f ∈ LevelFunctions₂ L (R := ℂ) (M := M) U := fun u hu g => by
  show (ed η (g * u) : ℂ) • f.1 (g * u) = (ed η g : ℂ) • f.1 g
  rw [map_mul, hη u hu, mul_one, f.2 u hu g]

def phi : LevelFunctionRep₃ U σ ⟶ LevelFunctionRep₃ U (tw σ η) :=
  Rep.ofHom ⟨(twL η).codRestrict _ (twistedFunction_mem_level η hη), fun γ => LinearMap.ext fun f => Subtype.ext (funext fun g => by
    show (ed η g : ℂ) • σ γ (f.1 ((iK L γ)⁻¹ * g)) =
      (ed η (iK L γ) : ℂ) • σ γ ((ed η ((iK L γ)⁻¹ * g) : ℂ) • f.1 ((iK L γ)⁻¹ * g))
    rw [map_smul, smul_smul, ← Units.val_mul, ← map_mul, mul_inv_cancel_left])⟩

include hη in
theorem inv_detCharacter_eq_one_of_mem (u : FiniteAdelicGL₁₂ L) (hu : u ∈ U) : ed η⁻¹ u = 1 := by
  show (η (GeneralLinearGroup.det u))⁻¹ = 1
  rw [show η (GeneralLinearGroup.det u) = 1 from hη u hu, inv_one]

def psi : LevelFunctionRep₃ U (tw σ η) ⟶ LevelFunctionRep₃ U σ :=
  Rep.ofHom ⟨(twL η⁻¹).codRestrict _ (twistedFunction_mem_level η⁻¹ (inv_detCharacter_eq_one_of_mem η hη)), fun γ => LinearMap.ext fun f => Subtype.ext (funext fun g => by
    show (ed η⁻¹ g : ℂ) • ((ed η (iK L γ) : ℂ) • σ γ (f.1 ((iK L γ)⁻¹ * g))) =
      σ γ ((ed η⁻¹ ((iK L γ)⁻¹ * g) : ℂ) • f.1 ((iK L γ)⁻¹ * g))
    rw [map_smul, smul_smul, ← Units.val_mul]
    congr 2
    show (η (GeneralLinearGroup.det g))⁻¹ * η (GeneralLinearGroup.det (iK L γ)) =
      (η (GeneralLinearGroup.det ((iK L γ)⁻¹ * g)))⁻¹
    rw [map_mul, map_inv, map_mul, map_inv, _root_.mul_inv_rev, inv_inv])⟩

theorem phi_psi : phi σ η hη ≫ psi σ η hη = 𝟙 _ := levelFunctionRep_hom_ext fun f g => by
  show (ed η⁻¹ g : ℂ) • ((ed η g : ℂ) • f.1 g) = f.1 g
  rw [smul_smul, ← Units.val_mul, show ed η⁻¹ g * ed η g = 1 from inv_mul_cancel (η _), Units.val_one, one_smul]

theorem psi_phi : psi σ η hη ≫ phi σ η hη = 𝟙 _ := levelFunctionRep_hom_ext fun f g => by
  show (ed η g : ℂ) • ((ed η⁻¹ g : ℂ) • f.1 g) = f.1 g
  rw [smul_smul, ← Units.val_mul, show ed η g * ed η⁻¹ g = 1 from mul_inv_cancel (η _), Units.val_one, one_smul]

theorem phi_comp_heckeOperator_twist (hL : Lev L U Uw S) (t : FiniteAdelicGL₁₂ L) :
    phi σ η hη ≫ hop (tw σ η) hL t = (ed η t : ℂ) • (hop σ hL t ≫ phi σ η hη) := levelFunctionRep_hom_ext fun f g => by
  show ∑ c ∈ (orbit_fin hL t).toFinset, (ed η (g * c.out) : ℂ) • f.1 (g * c.out) =
    (ed η t : ℂ) • ((ed η g : ℂ) • ∑ c ∈ (orbit_fin hL t).toFinset, f.1 (g * c.out))
  rw [smul_smul, Finset.smul_sum]
  refine Finset.sum_congr rfl fun c hc => ?_
  obtain ⟨u, rfl⟩ := (orbit_fin hL t).mem_toFinset.1 hc
  obtain ⟨k, hk⟩ := QuotientGroup.mk_out_eq_mul U (u.1 * t)
  congr 1
  show (ed η (g * ((u.1 * t : FiniteAdelicGL₁₂ L) : FiniteAdelicGL₁₂ L ⧸ U).out) : ℂ) = _
  rw [hk, map_mul, map_mul, map_mul, hη u.1 u.2, hη k.1 k.2, one_mul, mul_one, Units.val_mul, mul_comm]

def hiso (i : ℕ) : HcV L U σ i ≃ₗ[ℂ] HcV L U (tw σ η) i :=
  { InducedCohomologyMap (phi σ η hη) i with
    invFun := InducedCohomologyMap (psi σ η hη) i
    left_inv := fun x => by
      show InducedCohomologyMap (psi σ η hη) i (InducedCohomologyMap (phi σ η hη) i x) = x
      rw [← inducedCohomologyMap_comp, phi_psi, cohomologyMap_id_apply]
    right_inv := fun x => by
      show InducedCohomologyMap (phi σ η hη) i (InducedCohomologyMap (psi σ η hη) i x) = x
      rw [← inducedCohomologyMap_comp, psi_phi, cohomologyMap_id_apply] }

theorem heckeOperator_twist_hiso (hL : Lev L U Uw S) (t : FiniteAdelicGL₁₂ L) (i : ℕ) (x : HcV L U σ i) :
    InducedCohomologyMap (hop (tw σ η) hL t) i (hiso σ η hη i x) = (ed η t : ℂ) • hiso σ η hη i (InducedCohomologyMap (hop σ hL t) i x) := by
  show InducedCohomologyMap (hop (tw σ η) hL t) i (InducedCohomologyMap (phi σ η hη) i x) = (ed η t : ℂ) • InducedCohomologyMap (phi σ η hη) i (InducedCohomologyMap (hop σ hL t) i x)
  rw [← inducedCohomologyMap_comp, ← inducedCohomologyMap_comp, phi_comp_heckeOperator_twist σ η hη hL t, inducedCohomologyMap_smul]

theorem map_hiso_GE_eq_GE_twist (hL : Lev L U Uw S) {A A' : RamanujanSelberg.Pl L.K → Multiset ℂ}
    (hA : ∀ w ∉ S, ∀ (j : Fin (L.N + 1)) (ϖ : (w.adicCompletion L.K)ˣ) t, RamanujanSelberg.Unif w ϖ → IsLoc L w j ϖ t →
      ev L w j (A' w) = (ed η t : ℂ) * ev L w j (A w)) (i : ℕ) :
    (GeneralisedEigenspace L U σ S A i).map (hiso σ η hη i).toLinearMap = GeneralisedEigenspace L U (tw σ η) S A' i := by
  refine Submodule.ext fun y => ?_
  rw [Submodule.mem_map_equiv, mem_GE σ hL, mem_GE (tw σ η) hL]
  refine forall_congr' fun w => imp_congr_right fun hw => forall_congr' fun j => forall_congr' fun ϖ =>
    imp_congr_right fun hϖ => forall_congr' fun t => imp_congr_right fun ht => exists_congr fun k => ?_
  obtain ⟨x, rfl⟩ := (hiso σ η hη i).surjective y
  rw [LinearEquiv.symm_apply_apply, hA w hw j ϖ t hϖ ht]
  set e := hiso σ η hη i
  set T := InducedCohomologyMap (hop σ hL t) i
  set T' := InducedCohomologyMap (hop (tw σ η) hL t) i
  have h : ∀ k, ((T' - ((ed η t : ℂ) * ev L w j (A w)) • 1) ^ k) (e x) =
      ((ed η t : ℂ) ^ k) • e (((T - ev L w j (A w) • 1) ^ k) x) := fun k => by
    induction k with
    | zero => simp
    | succ n ih =>
      rw [pow_succ', Module.End.mul_apply, ih, pow_succ' (T - _), Module.End.mul_apply, map_smul,
        LinearMap.sub_apply, LinearMap.smul_apply, Module.End.one_apply, heckeOperator_twist_hiso σ η hη hL, LinearMap.sub_apply,
        LinearMap.smul_apply, Module.End.one_apply, map_sub, map_smul, pow_succ]
      module
  rw [h, smul_eq_zero, or_iff_right (pow_ne_zero _ (Units.ne_zero _)), LinearEquiv.map_eq_zero_iff]

theorem exists_HkS_of_HkS_twist (hL : Lev L U Uw S) {i : ℕ} {T : Module.End ℂ (HcV L U (tw σ η) i)}
    (hT : HkS L U (tw σ η) S i T) :
    ∃ T₀ : Module.End ℂ (HcV L U σ i), HkS L U σ S i T₀ ∧ ∃ a : ℂ, ∀ x, T (hiso σ η hη i x) = a • hiso σ η hη i (T₀ x) := by
  obtain ⟨t, φ, ht, hφ, rfl⟩ := hT
  exact ⟨_, ⟨t, _, ht, isHk_heckeOperator σ hL t, rfl⟩, ed η t, fun x => by
    rw [hk_eq (tw σ η) hL hφ, cohomologyEnd_eq_inducedCohomologyMap, cohomologyEnd_eq_inducedCohomologyMap]; exact heckeOperator_twist_hiso σ η hη hL t i x⟩

theorem GE_irreducible_of_twist (hL : Lev L U Uw S) {A A' : RamanujanSelberg.Pl L.K → Multiset ℂ} {i : ℕ}
    (e : (GeneralisedEigenspace L U σ S A i).map (hiso σ η hη i).toLinearMap = GeneralisedEigenspace L U (tw σ η) S A' i)
    (h : ∀ W : Submodule ℂ (HcV L U (tw σ η) i), W ≤ GeneralisedEigenspace L U (tw σ η) S A' i →
      (∀ T, HkS L U (tw σ η) S i T → ∀ x ∈ W, T x ∈ W) → W = ⊥ ∨ W = GeneralisedEigenspace L U (tw σ η) S A' i)
    (W : Submodule ℂ (HcV L U σ i)) (hW : W ≤ GeneralisedEigenspace L U σ S A i) (hs : ∀ T, HkS L U σ S i T → ∀ x ∈ W, T x ∈ W) :
    W = ⊥ ∨ W = GeneralisedEigenspace L U σ S A i := by
  have inj := Submodule.map_injective_of_injective (f := (hiso σ η hη i).toLinearMap) (hiso σ η hη i).injective
  refine (h _ (e ▸ Submodule.map_mono hW) ?_).imp (fun h' => inj (h'.trans (Submodule.map_bot _).symm))
    (fun h' => inj (h'.trans e.symm))
  rintro T hT _ ⟨x, hx, rfl⟩
  obtain ⟨T₀, h₀, a, ha⟩ := exists_HkS_of_HkS_twist σ η hη hL hT
  show T (hiso σ η hη i x) ∈ _
  rw [ha, ← map_smul]
  exact Submodule.mem_map_of_mem (f := (hiso σ η hη i).toLinearMap) (W.smul_mem a (hs _ h₀ x hx))

end ArtinGaloisProofs.HalfIntegralShiftReduction
