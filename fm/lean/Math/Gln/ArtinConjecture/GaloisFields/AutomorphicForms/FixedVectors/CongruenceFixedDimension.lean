import Gln.ArtinConjecture.GaloisFields.Statements.FamilyComplexes.GaloisStableLevels
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.FixedVectors.SphericalLocalVectors
import Gln.ArtinConjecture.GaloisFields.HeckeAlgebras.FlathDecomposition.LocalFixedSpaces
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.LocalComponents.Existence02
set_option autoImplicit false
set_option maxHeartbeats 800000
open NumberField IsDedekindDomain Filter Topology
noncomputable section
namespace ArtinGaloisProofs.LocalFixedSpaceDimension
open ArtinGalois.Fam

variable {B : Base} {D : Datum B}

theorem valuation_toCompletion_ne_zero (w : RamanujanSelberg.Pl D.K) {x : 𝓞 D.F} (hx : x ≠ 0) : Valued.v (baseToCompletion (D := D) w (x : D.F)) ≠ 0 := by
  rw [Valuation.ne_zero_iff]
  intro h
  apply hx
  have h1 : IntermediateField.inclusion D.hFK (x : D.F) = 0 :=
    (map_eq_zero (algebraMap D.K (w.adicCompletion D.K))).1 h
  exact_mod_cast (IntermediateField.inclusion D.hFK).toRingHom.injective (h1.trans (map_zero _).symm)

theorem Ucg_mem_nhds (w : RamanujanSelberg.Pl D.K) : Ucg (D := D) w ∈ 𝓝 (1 : GL (Fin D.N) (w.adicCompletion D.K)) := by
  obtain ⟨x, hx, h0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot D.hnn
  let G := GL (Fin D.N) (w.adicCompletion D.K)
  let S : Set G := (⋂ i, ⋂ j, (fun k : G => k.val i j) ⁻¹' {z | Valued.v z ≤ 1}) ∩
    ((⋂ i, ⋂ j, (fun k : G => k⁻¹.val i j) ⁻¹' {z | Valued.v z ≤ 1}) ∩
    ⋂ i, ⋂ j, (fun k : G => k.val i j - if i = j then (1 : w.adicCompletion D.K) else 0) ⁻¹'
      {z | Valued.v z ≤ Valued.v (baseToCompletion (D := D) w (x : D.F))})
  have hc : ∀ i j, Continuous fun k : G => k.val i j := fun i j => Units.continuous_val.matrix_elem i j
  have hi : ∀ i j, Continuous fun k : G => k⁻¹.val i j := fun i j => (Units.continuous_val.comp continuous_inv).matrix_elem i j
  have h1 : IsOpen {z : w.adicCompletion D.K | Valued.v z ≤ 1} :=
    Valued.isOpen_valuationSubring (w.adicCompletion D.K)
  have hball : ∀ a : w.adicCompletion D.K, a ≠ 0 → IsOpen {z : w.adicCompletion D.K | Valued.v z ≤ Valued.v a} := by
    intro a ha
    have e : {z : w.adicCompletion D.K | Valued.v z ≤ Valued.v a} = (fun z => z / a) ⁻¹' {z | Valued.v z ≤ 1} := by
      ext z
      simp only [Set.mem_preimage, Set.mem_ofPred_eq, map_div₀]
      exact (div_le_one₀ (zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 ha))).symm
    rw [e]
    exact h1.preimage (continuous_id.div_const a)
  have hx0 : baseToCompletion (D := D) w (x : D.F) ≠ 0 := fun h => valuation_toCompletion_ne_zero w h0 (by rw [h, map_zero])
  have hS : IsOpen S := by
    refine IsOpen.inter ?_ (IsOpen.inter ?_ ?_) <;> refine isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite fun j => ?_
    · exact h1.preimage (hc i j)
    · exact h1.preimage (hi i j)
    · exact (hball _ hx0).preimage ((hc i j).sub continuous_const)
  refine Filter.mem_of_superset (hS.mem_nhds ?_) fun k hk => ?_
  rotate_left
  · simp only [S, Set.mem_inter_iff, Set.mem_iInter] at hk
    exact ⟨hk.1, hk.2.1, fun i j => ⟨x, hx, hk.2.2 i j⟩⟩
  simp only [S, Set.mem_inter_iff, Set.mem_iInter, Set.mem_preimage, Set.mem_ofPred_eq]
  refine ⟨fun i j => ?_, fun i j => ?_, fun i j => ?_⟩
  · rw [Units.val_one, Matrix.one_apply]; split_ifs <;> simp
  · rw [inv_one, Units.val_one, Matrix.one_apply]; split_ifs <;> simp
  · rw [Units.val_one, Matrix.one_apply, sub_self, map_zero]; exact zero_le

theorem cl_open (w : RamanujanSelberg.Pl D.K) :
    IsOpen (Subgroup.closure (Ucg (D := D) w) : Set (GL (Fin D.N) (w.adicCompletion D.K))) :=
  Subgroup.isOpen_of_mem_nhds _ (Filter.mem_of_superset (Ucg_mem_nhds w) Subgroup.subset_closure)

theorem fix_eq (w : RamanujanSelberg.Pl D.K) (σ : LocalCorrespondence.Irr (LocalCorrespondence.lf w) D.N) :
    FixedVectorsOfSet σ (Ucg (D := D) w) = ArtinGalois.CohomologicalHeckeSystems.Fix σ (Subgroup.closure (Ucg (D := D) w)) := by
  ext y
  rw [ArtinGaloisProofs.FlathLocalFixedLines.mem_fix]
  simp only [FixedVectorsOfSet, Submodule.mem_iInf, LinearMap.mem_ker, LinearMap.sub_apply, Module.End.one_apply, sub_eq_zero]
  refine ⟨fun h g hg => ?_, fun h g hg => h g (Subgroup.subset_closure hg)⟩
  induction hg using Subgroup.closure_induction with
  | mem g hg => exact h g hg
  | one => rw [map_one]; rfl
  | mul a b _ _ ha hb => rw [map_mul, Module.End.mul_apply, hb, ha]
  | inv a _ ha =>
    calc σ.π a⁻¹ y = σ.π a⁻¹ (σ.π a y) := by rw [ha]
      _ = y := by rw [← Module.End.mul_apply, ← map_mul, inv_mul_cancel, map_one, Module.End.one_apply]

theorem stab_cl (w : RamanujanSelberg.Pl D.K) (ψ : RamanujanSelberg.G D.K D.N → ℂ) (hf : ∀ k ∈ Ucg (D := D) w, ∀ g, ψ (g * RamanujanSelberg.finitePlaceEmbedding w k) = ψ g) :
    ∀ k ∈ Subgroup.closure (Ucg (D := D) w), ∀ g, ψ (g * RamanujanSelberg.finitePlaceEmbedding w k) = ψ g := by
  intro k hk
  induction hk using Subgroup.closure_induction with
  | mem k hk => exact hf k hk
  | one => intro g; rw [map_one, mul_one]
  | mul a b _ _ ha hb => intro g; rw [map_mul, ← mul_assoc, hb, ha]
  | inv a _ ha =>
    intro g
    have h := ha (g * RamanujanSelberg.finitePlaceEmbedding w a⁻¹)
    rw [mul_assoc, ← map_mul, inv_mul_cancel, map_one, mul_one] at h
    exact h.symm

theorem pos_dim (hn : 0 < D.N) {φ ψ : RamanujanSelberg.G D.K D.N → ℂ} (hc : RamanujanSelberg.IsCuspForm φ) (hs : ArtinGalois.Aut.Sph φ)
    (hψ : ψ ∈ ArtinGalois.Aut.SatakeSpan φ) (h0 : ψ ≠ 0) (w : RamanujanSelberg.Pl D.K) (σ : LocalCorrespondence.Irr (LocalCorrespondence.lf w) D.N) (hl : ArtinGalois.Aut.Loc w φ σ)
    (hf : ∀ k ∈ Ucg (D := D) w, ∀ g, ψ (g * RamanujanSelberg.finitePlaceEmbedding w k) = ψ g) :
    0 < Module.finrank ℂ (FixedVectorsOfSet σ (Ucg (D := D) w)) := by
  obtain ⟨π, -, hL⟩ := RamanujanSelberg.down D.K ⟨D.N, hn, φ, hc⟩
  have hψc : RamanujanSelberg.IsCuspForm ψ := (ArtinGalois.Fam.nonzeroMembersCuspidalSameSpace_holds D.K D.N φ hn ⟨hc, hs⟩ ψ hψ h0).1.1
  obtain ⟨y, y0, hy⟩ := ArtinGaloisProofs.FixedLocalEigenvectors.loc_vec hn hs hψ hψc π
    (fun v a h => ((RamanujanSelberg.linkedFormLocalComparison_holds RamanujanSelberg.hkL RamanujanSelberg.satakeLocalComponentProperties_holds D.K D.N φ π v hL).1 a h).2) w _ (cl_open w) (stab_cl w ψ hf)
  obtain ⟨E, hE⟩ := ArtinGaloisProofs.FlathLocalFixedLines.loc_link hn hl hL
  rw [fix_eq]
  have hfd := ArtinGaloisProofs.FlathLocalFixedLines.fd_fix σ _ (cl_open (D := D) w)
  have hmem : E.symm y ∈ ArtinGalois.CohomologicalHeckeSystems.Fix σ (Subgroup.closure (Ucg (D := D) w)) := by
    rw [ArtinGaloisProofs.FlathLocalFixedLines.mem_fix]
    intro g hg
    apply E.injective
    exact (hE g (E.symm y)).trans (by rw [E.apply_symm_apply]; exact hy g hg)
  exact Module.finrank_pos_iff_exists_ne_zero.2
    ⟨⟨_, hmem⟩, fun e => y0 (E.symm.injective ((congrArg Subtype.val e).trans (map_zero E.symm).symm))⟩

end ArtinGaloisProofs.LocalFixedSpaceDimension

theorem ArtinGalois.Fam.formDim_holds : ArtinGalois.Fam.FormDim := by
  unfold ArtinGalois.Fam.FormDim
  intro B D _ _ n χ φ hφ hs
  obtain ⟨hc, -, -, -, ⟨ψ, hψ, h0, hf⟩, -, -⟩ := hφ
  have hn : 0 < D.N := lt_of_le_of_lt (Nat.zero_le _) (ArtinGalois.Fam.lastIndex₂ D).2
  have hex : ∀ w : RamanujanSelberg.Pl D.K, ∃ σ, ArtinGalois.Aut.Loc w φ σ := fun w =>
    ArtinGaloisProofs.LocalComponentExistence₂.loc_ex ⟨D.N, hn, φ, hc⟩ hs w
  choose σ hσ using hex
  refine ⟨_, ?_, σ, hσ, rfl⟩
  refine finprod_induction (p := fun d : ℕ => 0 < d) Nat.one_pos (fun _ _ => Nat.mul_pos) fun w => ?_
  refine finprod_induction (p := fun d : ℕ => 0 < d) Nat.one_pos (fun _ _ => Nat.mul_pos) fun hw => ?_
  exact ArtinGaloisProofs.LocalFixedSpaceDimension.pos_dim hn hc hs hψ h0 w (σ w) (hσ w) (hf w hw)
