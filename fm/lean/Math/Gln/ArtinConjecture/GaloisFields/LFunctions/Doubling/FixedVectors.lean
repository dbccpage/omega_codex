import Gln.ArtinConjecture.GaloisFields.LFunctions.Doubling.SplitPlaceImplications
import Gln.ArtinConjecture.GaloisFields.LFunctions.GodementJacquetLocal.AbsoluteConvergence
import Gln.ArtinConjecture.GaloisFields.LFunctions.GodementJacquet.ZetaIntegralGL1
import Gln.ArtinConjecture.GaloisFields.HeckeAlgebras.ParahoricEigenline.BlockMatrices
import Gln.ArtinConjecture.GaloisFields.HeckeAlgebras.FlathDecomposition.LocalFixedSpaces
set_option autoImplicit false
open MeasureTheory Matrix LocalCorrespondence ArtinGalois.AutZ ArtinGalois.TDbl
open scoped Classical Topology
noncomputable section
namespace ArtinGaloisProofs.FixedVectorsInvariantFunctionals
variable {x : LF} {n : ℕ}

def fixSub {V : Type} [AddCommGroup V] [Module ℂ V] (π : Representation ℂ (x.G n) V) (v : V) : Subgroup (x.G n) where
  carrier := {g | π g v = v}
  one_mem' := by simp
  mul_mem' := fun {a b} ha hb => by
    simp only [Set.mem_ofPred_eq] at ha hb ⊢
    rw [map_mul, Module.End.mul_apply, hb, ha]
  inv_mem' := fun {a} ha => by
    simp only [Set.mem_ofPred_eq] at ha ⊢
    nth_rw 1 [← ha]
    rw [← Module.End.mul_apply, ← map_mul, inv_mul_cancel, map_one, Module.End.one_apply]

theorem fixSub_open (σ : Irr x n) (v : σ.V) : IsOpen (fixSub σ.π v : Set (x.G n)) := σ.smooth v

def inv' (σ : Irr x n) (U : Subgroup (x.G n)) : Submodule ℂ σ.V where
  carrier := {v | ∀ k ∈ U, σ.π k v = v}
  add_mem' := fun {a b} ha hb k hk => by rw [map_add, ha k hk, hb k hk]
  zero_mem' := fun k _ => map_zero _
  smul_mem' := fun c v hv k hk => by rw [map_smul, hv k hk]

theorem fd (σ : Irr x n) (U : Subgroup (x.G n)) (hU : IsOpen (U : Set (x.G n))) :
    FiniteDimensional ℂ (inv' σ U) := by
  obtain ⟨W, hW, h⟩ := (LocalHarmonicAnalysis.admissible_of_smooth_irreducible_GL x.v σ.π σ.smooth (ArtinGaloisProofs.FlathLocalFixedLines.irred (w := x.v) σ)).2 U hU
  exact Submodule.finiteDimensional_of_le (S₂ := W) fun y hy => h y hy

theorem exists_ne' (σ : Irr x n) : ∃ a : σ.V, a ≠ 0 := by
  have := (ArtinGaloisProofs.FlathLocalFixedLines.irred (w := x.v) σ).1
  exact exists_ne 0

variable {σ τ : Irr x n} {B : σ.V →ₗ[ℂ] τ.V →ₗ[ℂ] ℂ}

theorem inv_flip (hI : IsInvariantPairing σ τ B) : IsInvariantPairing τ σ B.flip := fun g a b => hI g b a

theorem flip_ne (hB : B ≠ 0) : B.flip ≠ 0 := fun h => hB (by
  ext a b
  exact DFunLike.congr_fun (DFunLike.congr_fun h b) a)

theorem move (hI : IsInvariantPairing σ τ B) (g : x.G n) (a : σ.V) (b : τ.V) : B a (τ.π g b) = B (σ.π g⁻¹ a) b := by
  rw [← hI g⁻¹ a (τ.π g b), ← Module.End.mul_apply, ← map_mul, inv_mul_cancel, map_one, Module.End.one_apply]

theorem nondeg (hI : IsInvariantPairing σ τ B) (hB : B ≠ 0) (A : σ.V) (h : ∀ w, B A w = 0) : A = 0 := by
  rcases (ArtinGaloisProofs.FlathLocalFixedLines.irred (w := x.v) σ).2 (LinearMap.ker B) (fun g ξ hξ => by
    rw [LinearMap.mem_ker] at hξ ⊢
    ext w
    have e := hI g ξ (τ.π g⁻¹ w)
    rw [← Module.End.mul_apply, ← map_mul, mul_inv_cancel, map_one, Module.End.one_apply] at e
    rw [e, hξ, LinearMap.zero_apply, LinearMap.zero_apply]) with e | e
  · exact (Submodule.eq_bot_iff _).1 e A (LinearMap.mem_ker.2 (LinearMap.ext h))
  · exact absurd (LinearMap.ker_eq_top.1 e) hB

theorem avg (τ : Irr x n) {U : Subgroup (x.G n)} (hc : IsCompact (U : Set (x.G n))) (w : τ.V) :
    ∃ S : Finset τ.V, S.Nonempty ∧ (∀ v ∈ S, ∃ k ∈ U, v = τ.π k w) ∧ ∑ v ∈ S, v ∈ inv' τ U := by
  have hf : ((fun k => τ.π k w) '' (U : Set (x.G n))).Finite := by
    have lc := ArtinGaloisProofs.LaurentPolynomialValue.orbit_lc τ w
    obtain ⟨t, ht⟩ := hc.elim_finite_subcover (fun v => (fun k => τ.π k w) ⁻¹' {v}) (fun v => lc.isOpen_fiber v)
      (fun k _ => Set.mem_iUnion.2 ⟨_, rfl⟩)
    refine t.finite_toSet.subset ?_
    rintro _ ⟨k, hk, rfl⟩
    obtain ⟨v, hv, e⟩ := Set.mem_iUnion₂.1 (ht hk)
    show τ.π k w ∈ (t : Set τ.V)
    rw [show τ.π k w = v from e]
    exact hv
  refine ⟨hf.toFinset, ⟨w, hf.mem_toFinset.2 ⟨1, U.one_mem, by simp⟩⟩,
    fun v hv => ?_, fun k hk => ?_⟩
  · obtain ⟨k, hk, e⟩ := hf.mem_toFinset.1 hv
    exact ⟨k, hk, e.symm⟩
  · rw [map_sum]
    refine Finset.sum_bij' (fun v _ => τ.π k v) (fun v _ => τ.π k⁻¹ v) ?_ ?_ ?_ ?_ ?_
    · intro v hv
      obtain ⟨k', hk', e⟩ := hf.mem_toFinset.1 hv
      exact hf.mem_toFinset.2 ⟨k * k', U.mul_mem hk hk', by simp [← e]⟩
    · intro v hv
      obtain ⟨k', hk', e⟩ := hf.mem_toFinset.1 hv
      exact hf.mem_toFinset.2 ⟨k⁻¹ * k', U.mul_mem (U.inv_mem hk) hk', by simp [← e]⟩
    · intro v _
      rw [← Module.End.mul_apply, ← map_mul, inv_mul_cancel, map_one, Module.End.one_apply]
    · intro v _
      rw [← Module.End.mul_apply, ← map_mul, mul_inv_cancel, map_one, Module.End.one_apply]
    · intro v _
      rfl

theorem pair_inj (hI : IsInvariantPairing σ τ B) (hB : B ≠ 0) {U : Subgroup (x.G n)} (hc : IsCompact (U : Set (x.G n)))
    (A : inv' σ U) (h : ∀ w : inv' τ U, B A w = 0) : A = 0 := by
  refine Subtype.ext (nondeg hI hB _ fun w => ?_)
  obtain ⟨S, hS, hk, hm⟩ := avg τ hc w
  have e := h ⟨_, hm⟩
  rw [map_sum, Finset.sum_congr rfl (g := fun _ => B A.1 w) (fun v hv => by
    obtain ⟨k, hkU, rfl⟩ := hk v hv
    rw [move hI, A.2 _ (U.inv_mem hkU)]), Finset.sum_const] at e
  exact (smul_eq_zero.1 e).resolve_left hS.card_pos.ne'

theorem repr_inv (hI : IsInvariantPairing σ τ B) (hB : B ≠ 0) {U : Subgroup (x.G n)} (ho : IsOpen (U : Set (x.G n)))
    (hc : IsCompact (U : Set (x.G n))) (l : τ.V →ₗ[ℂ] ℂ) (hl : ∀ k ∈ U, ∀ w, l (τ.π k w) = l w) :
    ∃ A : σ.V, ∀ w, B A w = l w := by
  have := fd σ U ho
  have := fd τ U ho
  let T : inv' σ U →ₗ[ℂ] Module.Dual ℂ (inv' τ U) := (B.compl₂ (inv' τ U).subtype).comp (inv' σ U).subtype
  let T' : inv' τ U →ₗ[ℂ] Module.Dual ℂ (inv' σ U) :=
    (B.flip.compl₂ (inv' σ U).subtype).comp (inv' τ U).subtype
  have iT : Function.Injective T := (injective_iff_map_eq_zero T).2 fun A h => pair_inj hI hB hc A
    fun w => DFunLike.congr_fun h w
  have iT' : Function.Injective T' := (injective_iff_map_eq_zero T').2 fun A h =>
    pair_inj (inv_flip hI) (flip_ne hB) hc A fun w => DFunLike.congr_fun h w
  have le1 := LinearMap.finrank_le_finrank_of_injective iT
  have le2 := LinearMap.finrank_le_finrank_of_injective iT'
  simp only [Subspace.dual_finrank_eq] at le1 le2
  have sj : Function.Surjective T :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (by
      rw [Subspace.dual_finrank_eq]; exact le_antisymm le1 le2)).1 iT
  obtain ⟨A, hA⟩ := sj (l.comp (inv' τ U).subtype)
  refine ⟨A, fun w => ?_⟩
  obtain ⟨S, hS, hk, hm⟩ := avg τ hc w
  have e : B A.1 (∑ v ∈ S, v) = l (∑ v ∈ S, v) := DFunLike.congr_fun hA ⟨_, hm⟩
  have eA : ∑ v ∈ S, B A.1 v = S.card • B A.1 w := by
    rw [← Finset.sum_const]
    refine Finset.sum_congr rfl fun v hv => ?_
    obtain ⟨k, hkU, rfl⟩ := hk v hv
    rw [move hI, A.2 _ (U.inv_mem hkU)]
  have el : ∑ v ∈ S, l v = S.card • l w := by
    rw [← Finset.sum_const]
    refine Finset.sum_congr rfl fun v hv => ?_
    obtain ⟨k, hkU, rfl⟩ := hk v hv
    exact hl k hkU w
  rw [map_sum, map_sum, eA, el, nsmul_eq_mul, nsmul_eq_mul] at e
  exact mul_left_cancel₀ (Nat.cast_ne_zero.2 hS.card_pos.ne') e

theorem isOpen_integralMaximalCompact : IsOpen ((RamanujanSelberg.KO x.v n : Subgroup (x.G n)) : Set (x.G n)) := by
  have : ((RamanujanSelberg.KO x.v n : Subgroup (x.G n)) : Set (x.G n)) =
      ⋂ a : Fin n, ⋂ b : Fin n, ((fun g : x.G n => g.val a b) ⁻¹' (x.v.adicCompletionIntegers x.F : Set x.K) ∩
        (fun g : x.G n => (g⁻¹).val a b) ⁻¹' (x.v.adicCompletionIntegers x.F : Set x.K)) := by
    ext g
    simp only [SetLike.mem_coe, ArtinGaloisProofs.f43.mem_integralGL_iff_hasIntegralEntries, Set.mem_iInter, Set.mem_inter_iff, Set.mem_preimage]
    exact ⟨fun h a b => ⟨h.1 a b, h.2 a b⟩, fun h => ⟨fun a b => (h a b).1, fun a b => (h a b).2⟩⟩
  rw [this]
  exact isOpen_iInter_of_finite fun a => isOpen_iInter_of_finite fun b =>
    ((Valued.isOpen_valuationSubring _).preimage (Units.continuous_val.matrix_elem a b)).inter
      ((Valued.isOpen_valuationSubring _).preimage (Units.continuous_coe_inv.matrix_elem a b))

abbrev characterDetKer (η : x.Kˣ →* ℂˣ) : Subgroup (x.G n) := (η.comp (GeneralLinearGroup.det : x.G n →* x.Kˣ)).ker

theorem tw_ker (σ ρ : Irr x n) {χ : x.Kˣ →* ℂˣ} (h : σ.IsDetCharacterTwist χ ρ) :
    IsOpen ((characterDetKer χ : Subgroup (x.G n)) : Set (x.G n)) := by
  obtain ⟨e, he⟩ := h
  obtain ⟨a, ha⟩ := exists_ne' σ
  refine Subgroup.isOpen_mono (H₁ := fixSub σ.π a ⊓ fixSub ρ.π (e a)) ?_
    ((fixSub_open σ a).inter (fixSub_open ρ (e a)))
  rintro g ⟨h1, h2⟩
  have e1 : σ.π g a = a := h1
  have e2 : ρ.π g (e a) = e a := h2
  rw [he, e1] at e2
  rw [MonoidHom.mem_ker]
  refine Units.ext ?_
  show (χ (GeneralLinearGroup.det g) : ℂ) = 1
  have h0 : e a ≠ 0 := fun h0 => ha (e.map_eq_zero_iff.1 h0)
  exact smul_left_injective ℂ h0 (e2.trans (one_smul ℂ _).symm)

def twist (τ : Irr x n) (η : x.Kˣ →* ℂˣ) (hη : IsOpen ((characterDetKer η : Subgroup (x.G n)) : Set (x.G n))) : Irr x n where
  V := τ.V
  π := { toFun := fun g => (η (GeneralLinearGroup.det g) : ℂ) • τ.π g
         map_one' := by simp
         map_mul' := fun g h => by
           rw [map_mul, map_mul, map_mul, Units.val_mul, smul_mul_smul_comm] }
  smooth := fun a => by
    have hop := (fixSub_open τ a).inter hη
    exact Subgroup.isOpen_mono (H₁ := fixSub τ.π a ⊓ characterDetKer η)
      (H₂ := fixSub (x := x) (n := n) { toFun := fun g => (η (GeneralLinearGroup.det g) : ℂ) • τ.π g
                                        map_one' := by simp
                                        map_mul' := fun g h => by
                                          rw [map_mul, map_mul, map_mul, Units.val_mul, smul_mul_smul_comm] } a)
      (fun g hg => by
        obtain ⟨h1, h2⟩ := hg
        have e1 : τ.π g a = a := h1
        have e2 : η (GeneralLinearGroup.det g) = 1 := h2
        show (η (GeneralLinearGroup.det g) : ℂ) • τ.π g a = a
        rw [e1, e2, Units.val_one, one_smul]) hop
  irr := by
    have := τ.irr
    refine (OrderIso.isSimpleOrder_iff (β := Subrepresentation τ.π) ?_).2 this
    exact
      { toFun := fun S => ⟨S.toSubmodule, fun g v hv => by
          have h : (η (GeneralLinearGroup.det g) : ℂ) • τ.π g v ∈ S.toSubmodule := S.apply_mem_toSubmodule g hv
          simpa using S.toSubmodule.smul_mem ((η (GeneralLinearGroup.det g) : ℂ))⁻¹ h⟩
        invFun := fun S => ⟨S.toSubmodule, fun g v hv => S.toSubmodule.smul_mem _ (S.apply_mem_toSubmodule g hv)⟩
        left_inv := fun S => rfl
        right_inv := fun S => rfl
        map_rel_iff' := Iff.rfl }

end ArtinGaloisProofs.FixedVectorsInvariantFunctionals
