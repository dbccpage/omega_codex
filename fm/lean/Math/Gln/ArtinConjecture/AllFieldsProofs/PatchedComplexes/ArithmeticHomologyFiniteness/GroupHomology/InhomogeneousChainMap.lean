import Mathlib.RepresentationTheory.Homological.GroupHomology.Basic
import Gln.ArtinConjecture.SolubleLayers.ZetaCocycles.KroneckerCocycle.Coboundary
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open scoped Classical
open CategoryTheory Limits

namespace ArtinAllFieldsProofs.NeatLevelResolution.GeneralLinearFiniteHomology

theorem finite_homology_of_cycles {R : Type} [CommRing R] [IsNoetherianRing R]
    (C : ChainComplex (ModuleCat.{0} R) ℕ) (k : ℕ) (h : C.X k →ₗ[R] C.X (k + 1)) (F : Submodule R (C.X k)) (fg : F.FG)
    (mem : ∀ z : C.cycles k, (C.iCycles k).hom z - (C.d (k + 1) k).hom (h ((C.iCycles k).hom z)) ∈ F) :
    Module.Finite R (C.homology k) := by
  have : Module.Finite R F := Module.Finite.iff_fg.2 fg
  let G : Submodule R (C.cycles k) := F.comap (C.iCycles k).hom
  have inj : Function.Injective (C.iCycles k).hom := (ModuleCat.mono_iff_injective _).1 inferInstance
  have : Module.Finite R G := by
    refine Module.Finite.of_injective (S := R) (N := F) (σ := RingHom.id R) (σ' := RingHom.id R)
      ⟨⟨fun z => ⟨(C.iCycles k).hom z.1, z.2⟩, ?_⟩, ?_⟩ ?_
    · intro a b; ext; simp
    · intro r a; ext; simp
    · intro a b e
      apply Subtype.ext; apply inj
      simpa using congrArg Subtype.val e
  have e1 : ∀ w, (C.iCycles k).hom ((C.toCycles (k + 1) k).hom w) = (C.d (k + 1) k).hom w := fun w => by
    rw [← LinearMap.comp_apply, ← ModuleCat.hom_comp, C.toCycles_i]
  have surj : Function.Surjective ((C.homologyπ k).hom ∘ₗ G.subtype) := by
    intro y
    obtain ⟨z, rfl⟩ := (ModuleCat.epi_iff_surjective (C.homologyπ k)).1 inferInstance y
    refine ⟨⟨z - (C.toCycles (k + 1) k).hom (h ((C.iCycles k).hom z)), ?_⟩, ?_⟩
    · change (C.iCycles k).hom (z - (C.toCycles (k + 1) k).hom (h ((C.iCycles k).hom z))) ∈ F
      rw [map_sub, e1]
      exact mem z
    · change (C.homologyπ k).hom (z - (C.toCycles (k + 1) k).hom _) = (C.homologyπ k).hom z
      rw [map_sub, ← LinearMap.comp_apply, ← ModuleCat.hom_comp, C.toCycles_comp_homologyπ]
      simp
  exact Module.Finite.of_surjective _ surj

section Retract
variable {G : Type} [Group G] (Γ : Subgroup G)

def rep (g : G) : G := if g ∈ Γ then 1 else (Quotient.mk (QuotientGroup.rightRel Γ) g).out

theorem mul_rep_inv_mem (g : G) : g * (rep Γ g)⁻¹ ∈ Γ := by
  unfold rep
  split_ifs with h
  · simpa using h
  · exact QuotientGroup.rightRel_apply.1 (Quotient.mk_out (s := QuotientGroup.rightRel Γ) g)

theorem rep_mul {γ g : G} (hγ : γ ∈ Γ) : rep Γ (γ * g) = rep Γ g := by
  unfold rep
  by_cases h : g ∈ Γ
  · rw [if_pos (Γ.mul_mem hγ h), if_pos h]
  · have h' : γ * g ∉ Γ := fun h' => h (by simpa using Γ.mul_mem (Γ.inv_mem hγ) h')
    rw [if_neg h', if_neg h]
    congr 1
    apply Quotient.sound
    change QuotientGroup.rightRel Γ (γ * g) g
    rw [QuotientGroup.rightRel_apply]
    simpa [mul_inv_rev, mul_assoc] using Γ.inv_mem hγ

def ret (g : G) : Γ := ⟨g * (rep Γ g)⁻¹, mul_rep_inv_mem Γ g⟩

theorem ret_mul (γ : Γ) (g : G) : ret Γ ((γ : G) * g) = γ * ret Γ g := by
  apply Subtype.ext
  simp [ret, rep_mul Γ γ.2, mul_assoc]

theorem ret_coe (γ : Γ) : ret Γ (γ : G) = γ := by
  apply Subtype.ext
  simp [ret, rep, γ.2]

end Retract


section Chains
variable {G : Type} [Group G] (Γ : Subgroup G) {R : Type} [CommRing R] (A : Rep.{0} R Γ)

def πv (m : ℕ) (w : Fin (m + 1) → G) : A →ₗ[R] ((Fin m → Γ) →₀ A) :=
  Finsupp.lsingle (fun k : Fin m => (ret Γ (w k.castSucc))⁻¹ * ret Γ (w k.succ)) ∘ₗ A.ρ (ret Γ (w 0))⁻¹

def πs (m : ℕ) (t : List G) : A →ₗ[R] ((Fin m → Γ) →₀ A) :=
  if h : t.length = m + 1 then πv Γ A m (fun i => t.get (i.cast h.symm)) else 0

theorem πs_ofFn (m : ℕ) (w : Fin (m + 1) → G) : πs Γ A m (List.ofFn w) = πv Γ A m w := by
  unfold πs
  rw [dif_pos (by simp)]
  congr 1
  funext i
  simp only [List.get_eq_getElem, List.getElem_ofFn, Fin.val_cast]

theorem πs_of_ne (m : ℕ) (t : List G) (h : t.length ≠ m + 1) : πs Γ A m t = 0 := by
  simp [πs, h]

def ι {m : ℕ} (g : Fin m → Γ) : List G := List.ofFn fun i : Fin (m + 1) => ((Fin.partialProd g i : Γ) : G)

theorem πs_ι {m : ℕ} (g : Fin m → Γ) : πs Γ A m (ι Γ g) = Finsupp.lsingle g := by
  rw [ι, πs_ofFn]
  ext a : 1
  simp only [πv, ret_coe, LinearMap.comp_apply, Fin.partialProd_zero, inv_one, map_one, Module.End.one_apply]
  have e : (fun k : Fin m => (Fin.partialProd g k.castSucc)⁻¹ * Fin.partialProd g k.succ) = g :=
    funext fun k => by rw [Fin.partialProd_succ, inv_mul_cancel_left]
  rw [e]

theorem πs_map (m : ℕ) (γ : Γ) (t : List G) :
    πs Γ A m (t.map ((γ : G) * ·)) = πs Γ A m t ∘ₗ A.ρ γ⁻¹ := by
  by_cases h : t.length = m + 1
  · obtain ⟨v, rfl⟩ := ArtinSoluble.Z.K.exists_ofFn h
    rw [List.map_ofFn, πs_ofFn, πs_ofFn]
    ext a : 1
    simp only [πv, Function.comp_apply, ret_mul, LinearMap.comp_apply, mul_inv_rev, mul_assoc, inv_mul_cancel_left, map_mul,
      Module.End.mul_apply]
  · rw [πs_of_ne Γ A m _ (by simpa using h), πs_of_ne Γ A m _ h, LinearMap.zero_comp]

theorem ret_eq_mul_partialProd {m : ℕ} (v : Fin (m + 1) → G) (i : Fin (m + 1)) :
    ret Γ (v i) = ret Γ (v 0) * Fin.partialProd (fun k : Fin m => (ret Γ (v k.castSucc))⁻¹ * ret Γ (v k.succ)) i := by
  induction i using Fin.induction with
  | zero => simp
  | succ i ih => rw [Fin.partialProd_succ, ← mul_assoc, ← ih, mul_inv_cancel_left]

theorem πv_face_zero (m : ℕ) (v : Fin (m + 2) → G) (a : A) :
    πv Γ A m (fun j => v (Fin.succAbove 0 j)) a =
      Finsupp.single (fun i : Fin m => (ret Γ (v i.succ.castSucc))⁻¹ * ret Γ (v i.succ.succ))
        (A.ρ ((ret Γ (v (0 : Fin (m + 1)).castSucc))⁻¹ * ret Γ (v (0 : Fin (m + 1)).succ))⁻¹ (A.ρ (ret Γ (v 0))⁻¹ a)) := by
  simp only [πv, LinearMap.comp_apply, Finsupp.lsingle_apply, Fin.succAbove_zero, Fin.succ_castSucc]
  congr 1
  rw [← Module.End.mul_apply, ← map_mul]
  congr 2
  simp [mul_inv_rev]

theorem πv_face_succ (m : ℕ) (v : Fin (m + 2) → G) (j : Fin (m + 1)) (a : A) :
    πv Γ A m (fun k => v (j.succ.succAbove k)) a =
      Finsupp.single (j.contractNth (fun x y => x * y) (fun k : Fin (m + 1) => (ret Γ (v k.castSucc))⁻¹ * ret Γ (v k.succ)))
        (A.ρ (ret Γ (v 0))⁻¹ a) := by
  simp only [πv, LinearMap.comp_apply, Finsupp.lsingle_apply, Fin.succ_succAbove_zero]
  congr 1
  funext k
  rw [← Fin.inv_partialProd_mul_eq_contractNth, ← Fin.succ_succAbove_succ, ret_eq_mul_partialProd Γ v (j.succ.succAbove k.castSucc),
    ret_eq_mul_partialProd Γ v (j.succ.succAbove k.succ)]
  simp only [mul_inv_rev, mul_assoc, inv_mul_cancel_left]

theorem cob_πs (m : ℕ) (t : List G) :
    ArtinSoluble.Z.K.cob (πs Γ A m) t = (groupHomology.inhomogeneousChains.d A m).hom ∘ₗ πs Γ A (m + 1) t := by
  by_cases h : t.length = m + 2
  · obtain ⟨v, rfl⟩ := ArtinSoluble.Z.K.exists_ofFn h
    rw [ArtinSoluble.Z.K.cob_ofFn, πs_ofFn]
    simp_rw [πs_ofFn]
    ext a : 1
    rw [LinearMap.comp_apply, πv, LinearMap.comp_apply, Finsupp.lsingle_apply]
    erw [groupHomology.inhomogeneousChains.d_single]
    rw [Fin.sum_univ_succ, LinearMap.add_apply, LinearMap.sum_apply]
    congr 1
    · simp only [Fin.val_zero, pow_zero, one_smul]
      exact πv_face_zero Γ A m v a
    · refine Finset.sum_congr rfl fun j _ => ?_
      rw [LinearMap.smul_apply, πv_face_succ Γ A m v j a, Fin.val_succ, ← Int.cast_smul_eq_zsmul R]
      simp
  · have e : ArtinSoluble.Z.K.cob (πs Γ A m) t = ArtinSoluble.Z.K.cob (fun _ => 0) t :=
      ArtinSoluble.Z.K.cob_congr fun t' _ e => πs_of_ne Γ A m t' (by omega)
    rw [e, ArtinSoluble.Z.K.cob_zero, πs_of_ne Γ A (m + 1) t (by omega), LinearMap.comp_zero]

end Chains

end ArtinAllFieldsProofs.NeatLevelResolution.GeneralLinearFiniteHomology
