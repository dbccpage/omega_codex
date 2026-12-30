import Gln.ArtinConjecture.GaloisFields.PadicGroups.PrincipalSeries.GenericFullInduced
import Gln.ArtinConjecture.GaloisFields.PadicGroups.JacquetEigenspace.FiniteDimensional
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option linter.unusedSectionVars false
open NumberField IsDedekindDomain Matrix
open scoped TensorProduct
noncomputable section
namespace ArtinGaloisProofs.FullInducedIsomorphism
open AutomorphicComparison (Rp GLv ParabolicInducedSpace)
open ArtinGalois.PrincipalSeriesJacquet ArtinGalois.ParahoricJacquetModule PiTensorProduct
variable {x : LocalCorrespondence.LF} {n : ℕ}

abbrev modelTorusCharacters (M : LocalCorrespondence.LocalFieldModel x) (C : Fin n → (x.Kˣ →* ℂˣ)) :
    ∀ i : Fin (AutomorphicRepresentationsGL.borel n).r, Rp (GLv ((AutomorphicRepresentationsGL.borel n).B i) M.pt.v) :=
  fun i => one ((C i).comp (LocalCorrespondence.LocalLanglandsTwistDual.cu M))

def principalSeriesWeight (C : Fin n → (x.Kˣ →* ℂˣ)) (b : GL (Fin n) x.K) : ℂ :=
  ∏ k, cK (C k) (b.val k k) * (‖b.val k k‖ : ℂ) ^ (((n : ℂ) - 1 - 2 * k) / 2)

theorem isOpen_and_equivariant_of_mem_principalSeries {C : Fin n → (x.Kˣ →* ℂˣ)} {f : GL (Fin n) x.K → ℂ} (hf : f ∈ PS C) :
    IsOpen {k : GL (Fin n) x.K | ∀ g, f (g * k) = f g} ∧
      ∀ b g, b.val.BlockTriangular id → f (b * g) = principalSeriesWeight C b * f g :=
  ⟨by convert ArtinGaloisProofs.JacquetEigenFiniteDim.isOpen_stabilizer_rr_of_mem_principalSeries C hf using 1; ext k; exact funext_iff.symm, fun b g h => ArtinGaloisProofs.JacquetEigenFiniteDim.law C hf b g h⟩

theorem one_map {ι : Type} [Fintype ι] (m : ι → ℂ) :
    tprod ℂ m = (∏ i, m i) • tprod ℂ (fun _ : ι => (1 : ℂ)) := by
  rw [← MultilinearMap.map_smul_univ]; simp

theorem act_map {M : LocalCorrespondence.LocalFieldModel x} (C : Fin n → (x.Kˣ →* ℂˣ)) (l : ∀ i, GLv ((AutomorphicRepresentationsGL.borel n).B i) M.pt.v)
    (t : ⨂[ℂ] i, (modelTorusCharacters M C i).Y) :
    PiTensorProduct.map (fun i => (modelTorusCharacters M C i).π (l i)) t =
      (∏ i : Fin (AutomorphicRepresentationsGL.borel n).r, (((C i).comp (LocalCorrespondence.LocalLanglandsTwistDual.cu M)) (GeneralLinearGroup.det (l i)) : ℂ)) • t := by
  have h : PiTensorProduct.map (fun i => (modelTorusCharacters M C i).π (l i)) =
      (∏ i : Fin (AutomorphicRepresentationsGL.borel n).r, (((C i).comp (LocalCorrespondence.LocalLanglandsTwistDual.cu M)) (GeneralLinearGroup.det (l i)) : ℂ)) • LinearMap.id := by
    refine PiTensorProduct.ext (MultilinearMap.ext fun m => ?_)
    simp only [LinearMap.compMultilinearMap_apply, LinearMap.smul_apply, LinearMap.id_apply, map_tprod]
    exact MultilinearMap.map_smul_univ (tprod ℂ) _ m
  exact LinearMap.congr_fun h t

theorem blk_det {F : Type} [CommRing F] (i : Fin (AutomorphicRepresentationsGL.borel n).r) (A : Matrix ((AutomorphicRepresentationsGL.borel n).B i) ((AutomorphicRepresentationsGL.borel n).B i) F) :
    A.det = A ⟨i, rfl⟩ ⟨i, rfl⟩ := by
  have : Subsingleton ((AutomorphicRepresentationsGL.borel n).B i) := ⟨fun a b => Subtype.ext (a.2.trans b.2.symm)⟩
  exact Matrix.det_eq_elem_of_subsingleton A ⟨i, rfl⟩

theorem rho_eq (i : Fin n) : (0 : ℂ) + (AutomorphicRepresentationsGL.borel n).rho i = ((n : ℂ) - 1 - 2 * (i.val : ℂ)) / 2 := by
  refine Eq.trans (congrArg ((0 : ℂ) + ·) (AutomorphicRepresentationsGL.Lc.rho_borel i)) ?_
  rw [AutomorphicRepresentationsGL.rhoB]
  ring

theorem modulus_mul_prod_character_eq_borelWeight {M : LocalCorrespondence.LocalFieldModel x} (C : Fin n → (x.Kˣ →* ℂˣ)) {l : ∀ i, GLv ((AutomorphicRepresentationsGL.borel n).B i) M.pt.v}
    {p : GLv (Fin n) M.pt.v} (e : (AutomorphicRepresentationsGL.borel n).HasLeviComponent l p) :
    (∏ i, (‖(l i).val.det‖ : ℂ) ^ ((0 : Fin (AutomorphicRepresentationsGL.borel n).r → ℂ) i + (AutomorphicRepresentationsGL.borel n).rho i)) *
      (∏ i : Fin (AutomorphicRepresentationsGL.borel n).r, (((C i).comp (LocalCorrespondence.LocalLanglandsTwistDual.cu M)) (GeneralLinearGroup.det (l i)) : ℂ)) = principalSeriesWeight C (AutomorphicRepresentationsGL.Ld.gm M.c p) := by
  have hd : ∀ i : Fin (AutomorphicRepresentationsGL.borel n).r, (l i).val.det = p.val i i := fun i =>
    (blk_det i (l i).val).trans (e.2 i ⟨i, rfl⟩ ⟨i, rfl⟩).symm
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun (i : Fin (AutomorphicRepresentationsGL.borel n).r) _ => ?_
  have hu : ((LocalCorrespondence.LocalLanglandsTwistDual.cu M (GeneralLinearGroup.det (l i)) : x.Kˣ) : x.K) = (AutomorphicRepresentationsGL.Ld.gm M.c p).val i i :=
    congrArg M.c (hd i)
  rw [← hu, mul_comm, cK, dif_pos (Units.ne_zero _)]
  congr 1
  · exact congrArg (fun u => ((C i u : ℂˣ) : ℂ)) (Units.ext rfl)
  · rw [show ‖((LocalCorrespondence.LocalLanglandsTwistDual.cu M (GeneralLinearGroup.det (l i)) : x.Kˣ) : x.K)‖ = ‖(l i).val.det‖ from M.tp.nrm _]
    congr 1
    exact rho_eq i

theorem blockTriangular_of_mem_borel {M : LocalCorrespondence.LocalFieldModel x} {l : ∀ i, GLv ((AutomorphicRepresentationsGL.borel n).B i) M.pt.v}
    {p : GLv (Fin n) M.pt.v} (e : (AutomorphicRepresentationsGL.borel n).HasLeviComponent l p) : (AutomorphicRepresentationsGL.Ld.gm M.c p).val.BlockTriangular id :=
  fun a b h => (congrArg M.c (e.1 a b h)).trans (map_zero M.c)

theorem exists_mem_borel_of_blockTriangular {M : LocalCorrespondence.LocalFieldModel x} {b : GL (Fin n) x.K} (h : b.val.BlockTriangular id) :
    ∃ l, (AutomorphicRepresentationsGL.borel n).HasLeviComponent l (AutomorphicRepresentationsGL.Ld.gm M.c.symm b : GLv (Fin n) M.pt.v) := by
  have hd : ∀ i : Fin n, b.val i i ≠ 0 := fun i h0 => b.det_ne_zero (by
    rw [Matrix.det_of_isUpperTriangular h]
    exact Finset.prod_eq_zero (Finset.mem_univ i) h0)
  refine ⟨fun i => GeneralLinearGroup.mkOfDetNeZero
    (Matrix.of fun a b' => (AutomorphicRepresentationsGL.Ld.gm M.c.symm b).val a.1 b'.1) ?_, fun a b' k => ?_, fun i a b' => rfl⟩
  · exact (blk_det i _).trans_ne ((map_ne_zero M.c.symm).2 (hd i))
  · exact (congrArg M.c.symm (h k)).trans (map_zero M.c.symm)

def base (M : LocalCorrespondence.LocalFieldModel x) (C : Fin n → (x.Kˣ →* ℂˣ)) : ⨂[ℂ] i, (modelTorusCharacters M C i).Y := tprod ℂ fun _ => (1 : ℂ)

def coord (M : LocalCorrespondence.LocalFieldModel x) (C : Fin n → (x.Kˣ →* ℂˣ)) : (⨂[ℂ] i, (modelTorusCharacters M C i).Y) →ₗ[ℂ] ℂ :=
  PiTensorProduct.lift (MultilinearMap.mkPiAlgebra ℂ _ ℂ)

theorem coord_base (M : LocalCorrespondence.LocalFieldModel x) (C : Fin n → (x.Kˣ →* ℂˣ)) : coord M C (base M C) = 1 :=
  (PiTensorProduct.lift.tprod _).trans ((MultilinearMap.mkPiAlgebra_apply _).trans (Finset.prod_eq_one fun _ _ => rfl))

theorem coord_smul (M : LocalCorrespondence.LocalFieldModel x) (C : Fin n → (x.Kˣ →* ℂˣ)) (t : ⨂[ℂ] i, (modelTorusCharacters M C i).Y) :
    coord M C t • base M C = t := by
  induction t using PiTensorProduct.induction_on with
  | smul_tprod c m =>
    rw [map_smul, smul_eq_mul, mul_smul]
    refine congrArg (c • ·) ?_
    exact Eq.trans (congrArg (· • base M C) (PiTensorProduct.lift.tprod m)) (one_map m).symm
  | add a b ha hb => rw [map_add, add_smul, ha, hb]

def toInd (M : LocalCorrespondence.LocalFieldModel x) (C : Fin n → (x.Kˣ →* ℂˣ)) :
    PS C →ₗ[ℂ] ParabolicInducedSpace (AutomorphicRepresentationsGL.borel n) (modelTorusCharacters M C) 0 where
  toFun f := ⟨fun g => f.1 (AutomorphicRepresentationsGL.Ld.gm M.c g) • base M C, AutomorphicComparison.mem_parabolicInducedSpace.2 ⟨by
    refine Subgroup.isOpen_of_mem_nhds
      { carrier := {k | SymplecticTransfer.rt k (fun g => f.1 (AutomorphicRepresentationsGL.Ld.gm M.c g) • base M C) = _}
        mul_mem' := fun {a b} ha hb => funext fun g => by
          have h1 := congrFun ha g
          have h2 := congrFun hb (g * a)
          simp only [SymplecticTransfer.rt] at h1 h2 ⊢
          rw [← mul_assoc, h2, h1]
        one_mem' := funext fun g => by simp [SymplecticTransfer.rt]
        inv_mem' := fun {a} ha => funext fun g => by
          have h1 := congrFun ha (g * a⁻¹)
          simp only [SymplecticTransfer.rt, inv_mul_cancel_right] at h1 ⊢
          exact h1.symm }
      (g := 1) (Filter.mem_of_superset
        (((isOpen_and_equivariant_of_mem_principalSeries f.2).1.preimage M.tp.gcont).mem_nhds (by simp)) fun k hk => funext fun g => ?_)
    simp only [SymplecticTransfer.rt, map_mul]
    rw [hk (AutomorphicRepresentationsGL.Ld.gm M.c g)], fun l p g e => by
    show f.1 (AutomorphicRepresentationsGL.Ld.gm M.c (p * g)) • base M C = _ • PiTensorProduct.map _ (f.1 (AutomorphicRepresentationsGL.Ld.gm M.c g) • base M C)
    rw [map_mul, (isOpen_and_equivariant_of_mem_principalSeries f.2).2 _ _ (blockTriangular_of_mem_borel e), ← modulus_mul_prod_character_eq_borelWeight C e]
    refine Eq.trans ?_ (congrArg (_ • ·) (act_map C l _).symm)
    rw [smul_smul, smul_smul, mul_assoc]⟩⟩
  map_add' f f' := Subtype.ext (funext fun g => add_smul _ _ _)
  map_smul' c f := Subtype.ext (funext fun g => mul_smul _ _ _)

theorem toInd_surj (M : LocalCorrespondence.LocalFieldModel x) (C : Fin n → (x.Kˣ →* ℂˣ)) : Function.Surjective (toInd M C) := by
  intro F
  let E := coord M C
  obtain ⟨hs, hl⟩ := AutomorphicComparison.mem_parabolicInducedSpace.1 F.2
  have hf : (fun g => E (F.1 (AutomorphicRepresentationsGL.Ld.gm M.c.symm g))) ∈ PS C := by
    refine Submodule.subset_span ⟨?_, fun b g hb => ?_⟩
    · refine Subgroup.isOpen_of_mem_nhds
        { carrier := {k | ∀ g, E (F.1 (AutomorphicRepresentationsGL.Ld.gm M.c.symm (g * k))) = E (F.1 (AutomorphicRepresentationsGL.Ld.gm M.c.symm g))}
          mul_mem' := fun {a b} ha hb g => by rw [← mul_assoc, hb, ha]
          one_mem' := fun g => by rw [mul_one]
          inv_mem' := fun {a} ha g => by rw [← ha (g * a⁻¹), inv_mul_cancel_right] }
        (g := 1) (Filter.mem_of_superset
          ((IsOpen.preimage M.tp.symm.gcont hs).mem_nhds (by simp)) fun k hk g => ?_)
      rw [map_mul]
      exact congrArg E (congrFun hk (AutomorphicRepresentationsGL.Ld.gm M.c.symm g))
    · obtain ⟨l, e⟩ := exists_mem_borel_of_blockTriangular (M := M) hb
      show E (F.1 (AutomorphicRepresentationsGL.Ld.gm M.c.symm (b * g))) = principalSeriesWeight C b * E (F.1 (AutomorphicRepresentationsGL.Ld.gm M.c.symm g))
      have h1 : E (F.1 (AutomorphicRepresentationsGL.Ld.gm M.c.symm b * AutomorphicRepresentationsGL.Ld.gm M.c.symm g)) =
          E (_ • (_ • F.1 (AutomorphicRepresentationsGL.Ld.gm M.c.symm g))) :=
        congrArg E ((hl l _ _ e).trans (congrArg (_ • ·) (act_map C l _)))
      rw [map_mul, h1, map_smul, map_smul, smul_eq_mul, smul_eq_mul, ← mul_assoc, modulus_mul_prod_character_eq_borelWeight C e, AutomorphicRepresentationsGL.Ld.gm_gm]
  refine ⟨⟨_, hf⟩, Subtype.ext (funext fun g => ?_)⟩
  show E (F.1 (AutomorphicRepresentationsGL.Ld.gm M.c.symm (AutomorphicRepresentationsGL.Ld.gm M.c g))) • _ = F.1 g
  have hgg : AutomorphicRepresentationsGL.Ld.gm M.c.symm (AutomorphicRepresentationsGL.Ld.gm M.c g) = g :=
    Units.ext (Matrix.ext fun a b => M.c.symm_apply_apply _)
  rw [hgg]
  exact coord_smul M C _

theorem toInd_inj (M : LocalCorrespondence.LocalFieldModel x) (C : Fin n → (x.Kˣ →* ℂˣ)) : Function.Injective (toInd M C) := by
  intro f f' h
  refine Subtype.ext (funext fun g => ?_)
  obtain ⟨g, rfl⟩ := AutomorphicRepresentationsGL.Ld.gm_surj (c := M.c) g
  have h1 : coord M C (f.1 (AutomorphicRepresentationsGL.Ld.gm M.c g) • base M C) = coord M C (f'.1 (AutomorphicRepresentationsGL.Ld.gm M.c g) • base M C) :=
    congrArg (coord M C) (congrFun (congrArg Subtype.val h) g)
  simpa [coord_base] using h1

end ArtinGaloisProofs.FullInducedIsomorphism
end
