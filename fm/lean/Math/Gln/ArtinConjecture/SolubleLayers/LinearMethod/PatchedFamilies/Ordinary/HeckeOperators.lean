import Gln.ArtinConjecture.GaloisFields.Statements.CochainOperators.NormalisedLeviOperators
import Gln.ArtinConjecture.GaloisFields.Statements.CohomologyComparison.HeckeOperators
import Gln.ArtinConjecture.GaloisFields.Families.ComparisonMap.UpOperators
import Gln.ArtinConjecture.GaloisFields.Families.LevelComparison.NebentypusKernelLevels
import Gln.ArtinConjecture.GaloisFields.HeckeAlgebras.OperatorsAtP.PartialOperators
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.PatchedFamilies.Ordinary.LatticeStability
namespace ArtinSoluble.L.PatchedFamilies.Ord
open Filter CategoryTheory ArtinGalois.Fam
open DworkFamily.St (Ql)
variable {J : ArtinGalois.Fam.Base} {D : ArtinGalois.Fam.Datum J} {c : ArtinGalois.Fam.Coef J} {W0 : BasicWeightData D} {n cc i : ℕ} {χ : Arith D} {f : AbstractLevelHeckeAlgebra D c n →+* Ql J.p}
  {φ : RamanujanSelberg.G D.K D.N → ℂ} {w : RamanujanSelberg.Pl D.K} {ϖ : w.adicCompletion D.K}

open ArtinGaloisProofs.UOperatorLatticeComparison
open ArtinGaloisProofs.DoubleCosetLeftReps (loc localComponent_loc_self localComponent_loc_of_ne)
open ArtinGaloisProofs.OperatorTransferNebentypus (levelSubgroup_mem mem_localFactor_iff_mem_localLevel)

theorem OrdinaryHeckeOperators.exists_diag (c1 : 1 ≤ cc) {g} (h : g ∈ BlockCongruenceSubgroup D w (D.N - 1) cc) :
    ∃ d ∈ BlockCongruenceSubgroup D w (D.N - 1) cc, (∀ t, Commute d t) ∧ ArtinGalois.Fam.lowerBlockDet D (D.N - 1) (g * d⁻¹) = 1 := by
  obtain ⟨o, b⟩ := mem_parahoric_iff_block_valuation_le.1 h
  have no {i j} (e : Valued.v (g.1 i j) = 1) : ¬ ArtinGaloisProofs.UOperatorLatticeComparison.Blk w i j := fun k => by have := cc_zero (e ▸ b i j k); omega
  have v : Valued.v (g.1 (lastIndex₂ D) (lastIndex₂ D)) = 1 := by
    obtain ⟨i, hi⟩ := row_unit o (lastIndex₂ D)
    obtain ⟨j, hj⟩ := col_unit o (lastIndex₂ D)
    by_cases s : Str D w
    · rwa [show i = lastIndex₂ D by simpa [ArtinGaloisProofs.UOperatorLatticeComparison.Blk, s] using no hi] at hi
    · rwa [show j = lastIndex₂ D by simpa [ArtinGaloisProofs.UOperatorLatticeComparison.Blk, s] using no hj] at hj
  have ne : g.1 (lastIndex₂ D) (lastIndex₂ D) ≠ 0 := fun z => by simp [z] at v
  obtain ⟨d, e, e'⟩ : ∃ d : GL (Fin D.N) _, d.1 = .diagonal (fun _ => g.1 (lastIndex₂ D) (lastIndex₂ D)) ∧
      d⁻¹.1 = .diagonal fun _ => (g.1 (lastIndex₂ D) (lastIndex₂ D))⁻¹ := ⟨(Units.mk0 _ ne).map (Matrix.scalar (Fin D.N)).toMonoidHom, rfl, rfl⟩
  refine ⟨d, mem_parahoric_iff_block_valuation_le.2 ⟨⟨fun i j => ?_, fun i j => ?_⟩, fun i j k => ?_⟩,
    fun t => .units_of_val (e ▸ Matrix.scalar_commute _ (Commute.all _) t.1), ?_⟩
  · rw [e, Matrix.diagonal_apply]; split_ifs <;> simp [v]
  · rw [e', Matrix.diagonal_apply]; split_ifs <;> simp [v]
  · rw [e, Matrix.diagonal_apply_ne _ (by rintro rfl; simp [ArtinGaloisProofs.UOperatorLatticeComparison.Blk] at k)]; simp
  · rw [lowerBlockDet_eq_last_entry, Units.val_mul, e', Matrix.mul_diagonal, mul_inv_cancel₀ ne]

theorem OrdinaryHeckeOperators.split {U Uw} (h : IsAdmissibleComparisonLevel W0 f cc U Uw) (c1 : 1 ≤ cc) (hw : D.LiesAbovePlaceSet₂ D.P w) {m t} (ht : IsLocAt D w m t) (u) (hu : u ∈ LevelSubgroup D n cc) :
    ∃ a ∈ U, invNebentypusAtPoint f a = 1 ∧ t⁻¹ * (a⁻¹ * u) * t ∈ LevelSubgroup D n cc := by
  have hg := (levelSubgroup_mem.1 hu w).2.1 hw
  obtain ⟨d, hd, comm, one⟩ := exists_diag c1 hg
  have mem {g} (k : g ∈ BlockCongruenceSubgroup D w (D.N - 1) cc) : loc w D.N g ∈ LevelSubgroup D n cc :=
    ArtinGaloisProofs.OperatorTransferNebentypus.loc_mem (w := w) (fun _ h => by rw [localComponent_loc_of_ne h]) (by rw [localComponent_loc_self]; exact lev_P hw k)
  have neb (x) (hx : IsLocAt D w (atW D w u * d⁻¹).1 x) : invNebentypusAtPoint f x = 1 := by
    refine (ArtinGaloisProofs.OperatorTransferNebentypus.invNebentypusAtPoint_congr₃ f (fun v _ => ?_) fun v k => ?_).trans
      (((mem_localFactor_iff_mem_localLevel h.1 h.2.1 w 1).1 (one_mem _)).2 1 ⟨by rw [map_one], fun _ _ => map_one _⟩)
    · rcases eq_or_ne v w with rfl | ne
      · rw [Units.ext hx.1, one, map_one, lowerBlockDet_eq_last_entry, Units.val_one, Matrix.one_apply_eq]
      · rw [hx.2 v ne, map_one]
    · rw [hx.2 v fun e => not_rn hw (e ▸ k), map_one]
  have := levelSubgroup_mem.1 (mul_mem (mem hg) (inv_mem (mem hd))) w
  rw [map_mul, map_inv, localComponent_loc_self, localComponent_loc_self] at this
  obtain ⟨a, ha, e, e'⟩ := loc_U' h.1 h.2.1 hw ((mem_localFactor_iff_mem_localLevel h.1 h.2.1 w _).2 ⟨this, neb⟩)
  refine ⟨a, ha, neb a ⟨congrArg _ e, e'⟩, levelSubgroup_mem.2 fun v => ?_⟩
  simp only [map_mul, map_inv]
  rcases eq_or_ne v w with rfl | ne
  · rw [e, mul_inv_rev, inv_mul_cancel_right, inv_inv, (comm _).symm.inv_mul_cancel]; exact lev_P hw hd
  · rw [e' v ne, ht.2 v ne, inv_one, one_mul, one_mul, mul_one]; exact levelSubgroup_mem.1 hu v

open Classical in
theorem op_phi (hyp : CmpHypS n χ f) (hf : EvF n χ φ f) (hw : D.LiesAbovePlaceSet₂ D.P w) (hp) : ∀ᶠ cc in atTop, ∀ U' Uw, IsAdmissibleComparisonLevel W0 f cc U' Uw →
    ∀ (M : Type) [AddCommGroup M] [Module (Ql J.p) M] (σ : Representation (Ql J.p) (GL (Fin D.N) D.K) M) k Φ, IsPhi W0 f cc U' σ k Φ →
    ∀ i ψ₀ ψ t, 0 < i → i < D.N → IsPartialUpOperator D _ (twistedLevelRepAtPoint₂ W0 f cc) w i ϖ
      (scAct D (DescendedBasicLattice c W0) (Ql J.p) (lowestWeightEigenvalueAt (basic D) ⟨w, hp⟩ i ϖ)⁻¹ (Classical.epsilon (IsPartialUniformiserDiagonal ⟨w, hp⟩ i ϖ))) ψ₀ →
    IsLocAt D w (.diagonal fun j => if j.1 < i then (if Str D w then ϖ else ϖ⁻¹) else 1) t → IsHeckeOperatorOverRing D U' σ t ψ →
    ψ₀ ≫ Φ = (lowestWeightEigenvalueAt (basic D) ⟨w, hp⟩ i ϖ)⁻¹ • (Φ ≫ ψ) := by
  filter_upwards [eventually_ge_atTop 1] with cc c1 U' Uw ok M _ _ σ k Φ hΦ i ψ0 ψ t _ _ ⟨hπ, h0⟩ ht hψ
  obtain ⟨hP, hU, hle, -, hT⟩ := id ok
  have h6 := ArtinGaloisProofs.LevelSubgroupCompactOpen.main D n cc
  obtain ⟨Rs, hR, hform, horb⟩ := ArtinGaloisProofs.OperatorTransferNebentypus.reps_transfer _ U' t _ hle (OrdinaryHeckeOperators.split ok c1 hw ht)
    (fun z hz hc => ArtinGaloisProofs.OperatorTransferNebentypus.conj_mem hP hU ht (ArtinGaloisProofs.PartialUOperatorExistence.partialOperatorDiagonal_ne_zero (i := i) (ArtinGaloisProofs.PartialUOperatorExistence.unif_ne hπ)) hz hc)
    ((repsEx_holds J D _ h6.2.1 h6.2.2 t).imp fun _ h => h.1)
  have hRt : ∀ x ∈ Rs, x * t⁻¹ ∈ LevelSubgroup D n cc := fun x hx => by
    obtain ⟨a, ha, -, rfl⟩ := hform x hx
    rw [mul_inv_cancel_right]; exact hle ha
  have hsum := h0 t ht Rs hR hRt
  have hz : IsPartialUniformiserDiagonal ⟨w, hp⟩ i ϖ (pPart D t) := ArtinGaloisProofs.PartialUOperatorExistence.isPartialUniformiserDiagonal_pPart hp ht
  have hzF := ArtinGaloisProofs.PartialUOperatorExistence.isPartialUniformiserDiagonal_unique (epsilon_spec ⟨_, hz⟩) hz
  have hpres := OrdLat.preserves (w := ⟨w, hp⟩) c W0 hπ hz
  refine Rep.hom_ext (DFunLike.ext _ _ fun x => ?_)
  apply Subtype.ext
  funext g
  apply k.injective
  apply Subtype.ext
  show ((k ((Φ.hom (ψ0.hom x)).1 g) : WeylModuleTensorSpan (WFb W0)) : AmbientWeightTensorSpace (WFb W0)) =
    k ((lowestWeightEigenvalueAt (basic D) ⟨w, hp⟩ i ϖ)⁻¹ • (ψ.hom (Φ.hom x)).1 g)
  refine (hΦ (ψ0.hom x) g).trans ?_
  rw [hψ (Φ.hom x) g, horb _ (fun y => (Φ.hom x).1 (g * y)) (fun u hu y => by
    show (Φ.hom x).1 (g * (y * u)) = (Φ.hom x).1 (g * y)
    rw [← mul_assoc]; exact (Φ.hom x).2 u hu (g * y))]
  rw [show (ψ0.hom x).1 g = _ from hsum x g, Finset.smul_sum, map_sum, map_sum, map_sum, AddSubmonoidClass.coe_finsetSum]
  refine Finset.sum_congr rfl fun y hy => ?_
  obtain ⟨a, ha, hneb, rfl⟩ := hform y hy
  rw [map_smul, Submodule.coe_smul, hΦ x (g * (a * t)), dif_pos (hRt _ hy), LinearMap.comp_apply, hzF,
    latticeBaseChangeMap_level_action hT, latticeBaseChangeMap_scaled_rep _ _ hpres]
  simp only [mul_inv_cancel_right, hneb, Units.val_one, one_smul, map_smul, ArtinGaloisProofs.LocalLevelHeckeOperator.pPart_mul, map_mul,
    Module.End.mul_apply]

end ArtinSoluble.L.PatchedFamilies.Ord
