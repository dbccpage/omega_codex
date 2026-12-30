import Gln.Functoriality.SmallRank.HeckeAlgebras.TaylorWilesSystems.CharactersSeparatePoints
import Gln.Functoriality.SmallRank.GaloisRepresentations.Patching.LocalisedConstituents
set_option linter.unusedSectionVars false
namespace RankTwoModularityLifting
section
open scoped Matrix Classical NumberField Pointwise
open IsDedekindDomain IsLocalRing CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing _root_.TameTaylorWilesSystems.CommonEigenvectors
namespace LR.BaseLevelHeckeModules
open _root_.TameTaylorWilesSystems _root_.TameTaylorWilesSystems.TaylorWilesLevels
export _root_.TameTaylorWilesSystems.TaylorWilesLevels (residueMap_eq_zero_iff₅)
noncomputable section
namespace TaylorWilesLevelData₄
open _root_.TameTaylorWilesSystems.TaylorWilesLevels.TaylorWilesLevelData₃
variable {c : Ctx} (d : TaylorWilesLevelData₄ c)
lemma red_γ (k : c.κ) (C : Matrix (Fin (d.TaylorWilesLevelRank k)) (Fin c.dd) (PolarisedDeformation.DiamondGroupRing c.E d.q d.N))
    (hN : ∀ v : Fin c.dd → OE c.E, d.TrQ _ (cb (fun i => pf d.augmentationRingHom₃ (d.bA k i)) (C.map d.augmentationRingHom₃ *ᵥ v)) =
      cb (c.b0 k) (c.C0' k *ᵥ v)) (z : Fin c.dd → kl c.l) :
    d.TrQ _ (cb (fun i => pf d.groupRingReduction (d.bA k i)) (C.map d.groupRingReduction *ᵥ z)) = cb (A := kl c.l) c.γl z := by
  let f1 : (Fin c.dd → kl c.l) →ₗ[kl c.l] (c.Γ → c.ι → kl c.l) :=
    d.TrQ _ ∘ₗ cb (fun i => pf d.groupRingReduction (d.bA k i)) ∘ₗ Matrix.toLin' (C.map d.groupRingReduction)
  have : f1 = cb (A := kl c.l) c.γl := lin_eq_single _ _ fun i => by
    have e0 := congr_arg (pf (rs c.E)) (hN (Pi.single i 1))
    rw [d.map_levelTrace₂, pushforward_cb_mul, pushforward_cb_mul, single_map] at e0
    exact e0.trans (c.combination_residue_basisMatrix_mulVec k _)
  simpa [f1] using LinearMap.congr_fun this z
theorem Y_ex (e : ∀ k, Matrix (Fin (d.TaylorWilesLevelRank k)) (Fin (d.TaylorWilesLevelRank k)) (PolarisedDeformation.DiamondGroupRing c.E d.q d.N))
    (C : ∀ k, Matrix (Fin (d.TaylorWilesLevelRank k)) (Fin c.dd) (PolarisedDeformation.DiamondGroupRing c.E d.q d.N))
    (R : ∀ k, Matrix (Fin c.dd) (Fin (d.TaylorWilesLevelRank k)) (PolarisedDeformation.DiamondGroupRing c.E d.q d.N))
    (h1 : ∀ k, R k * C k = 1) (h2 : ∀ k, C k * R k = e k)
    (hL : ∀ k, Loc (maximalIdeal d.BB) (d.BaseChangedLevelOperators _ d.pB) (fun j => d.pB (d.alg (d.aQ j))) (d.BaseChangedLevelForms₂ k _ d.pB) =
      ↑(Submodule.map (cb fun i => pf d.pB (d.bA k i)) (LinearMap.range (Matrix.toLin' ((e k).map d.pB)))))
    (hN : ∀ k, ∀ v : Fin c.dd → OE c.E, d.TrQ _ (cb (fun i => pf d.augmentationRingHom₃ (d.bA k i)) ((C k).map d.augmentationRingHom₃ *ᵥ v)) =
      cb (c.b0 k) (c.C0' k *ᵥ v)) (k₁ k : c.κ) :
    ∃ Y : Matrix (Fin c.dd) (Fin c.dd) (PolarisedDeformation.DiamondGroupRing c.E d.q d.N), Y.map d.augmentationRingHom₃ = 1 ∧ ∀ v : Fin c.dd → d.BB,
      cb (fun i => pf d.pB (d.bA k i)) ((C k * Y).map d.pB *ᵥ v) =
        cb (fun i => pf d.pB (d.bA k₁ i)) ((C k₁).map d.pB *ᵥ v) := by
  have hLB : ∀ k, Loc (maximalIdeal d.BB) (d.BaseChangedLevelOperators _ d.pB) (fun j => d.pB (d.alg (d.aQ j))) (d.BaseChangedLevelForms₂ k _ d.pB) =
      ↑(Submodule.map (cb fun i => pf d.pB (d.bA k i)) (LinearMap.range (Matrix.toLin' ((C k).map d.pB)))) :=
    fun k => by rw [hL k, range_idempotent_map_eq_range_factor (h1 k) (h2 k) d.pB]
  have step : ∀ i : Fin c.dd, ∃ y : Fin c.dd → d.BB, cb (fun i => pf d.pB (d.bA k i)) ((C k).map d.pB *ᵥ y) =
      cb (fun i => pf d.pB (d.bA k₁ i)) ((C k₁).map d.pB *ᵥ Pi.single i 1) := fun i => by
    have m1 : cb (fun i => pf d.pB (d.bA k₁ i)) ((C k₁).map d.pB *ᵥ Pi.single i 1) ∈
        Loc (maximalIdeal d.BB) (d.BaseChangedLevelOperators _ d.pB) (fun j => d.pB (d.alg (d.aQ j))) (d.BaseChangedLevelForms₂ k₁ _ d.pB) := by
      rw [hLB k₁]
      exact ⟨_, ⟨Pi.single i 1, rfl⟩, rfl⟩
    rw [d.Sq_B k₁ k, hLB k] at m1
    obtain ⟨_, ⟨y, rfl⟩, h⟩ := m1
    exact ⟨y, h⟩
  choose y hy using step
  have hs : ∀ r i, ∃ a, d.pB a = y i r := fun r i => Ideal.Quotient.mk_surjective _
  choose Y2 hY2 using hs
  let Y3 : Matrix (Fin c.dd) (Fin c.dd) (PolarisedDeformation.DiamondGroupRing c.E d.q d.N) := Matrix.of Y2
  have hcol : ∀ i, Y3.map d.pB *ᵥ Pi.single i 1 = y i := fun i => by
    ext r; simp [Y3, Matrix.mulVec_single_one, hY2]
  have P : ∀ v : Fin c.dd → d.BB, cb (fun i => pf d.pB (d.bA k i)) ((C k).map d.pB *ᵥ (Y3.map d.pB *ᵥ v)) =
      cb (fun i => pf d.pB (d.bA k₁ i)) ((C k₁).map d.pB *ᵥ v) := by
    let f1 : (Fin c.dd → d.BB) →ₗ[d.BB] (c.Γ → c.ι → d.BB) :=
      cb (fun i => pf d.pB (d.bA k i)) ∘ₗ Matrix.toLin' ((C k).map d.pB) ∘ₗ Matrix.toLin' (Y3.map d.pB)
    let f2 : (Fin c.dd → d.BB) →ₗ[d.BB] (c.Γ → c.ι → d.BB) :=
      cb (fun i => pf d.pB (d.bA k₁ i)) ∘ₗ Matrix.toLin' ((C k₁).map d.pB)
    have : f1 = f2 := lin_eq_single _ _ fun i => by
      simp only [f1, f2, LinearMap.comp_apply, Matrix.toLin'_apply]
      rw [hcol, hy]
    intro v
    simpa [f1, f2] using LinearMap.congr_fun this v
  have hred : ∀ i, (fun j => d.rB (y i j)) = Pi.single i 1 := fun i => by
    have e0 := congr_arg (pf d.rB) (hy i)
    rw [pushforward_cb_mul, pushforward_cb_mul, single_map] at e0
    have e1 := congr_arg (d.TrQ (kl c.l)) e0
    have a1 := d.red_γ k (C k) (hN k) (fun j => d.rB (y i j))
    have a2 := d.red_γ k₁ (C k₁) (hN k₁) (Pi.single i 1)
    exact c.γl_inj k (a1.symm.trans (e1.trans a2))
  have hY1 : Y3.map d.groupRingReduction = 1 := Matrix.ext fun r i => by
    have := congr_fun (hred i) r
    have e2 : d.rB (y i r) = d.groupRingReduction (Y2 r i) := by rw [← hY2]; rfl
    rw [e2] at this
    simp only [Matrix.map_apply, Y3, Matrix.of_apply]
    rw [this, Matrix.one_apply, Pi.single_apply]
  let T : Matrix (Fin c.dd) (Fin c.dd) (OE c.E) := Y3.map d.augmentationRingHom₃ - 1
  have hT : ∀ r i, T r i ∈ maximalIdeal (OE c.E) := fun r i => by
    refine mem_lam.2 ((residueMap_eq_zero_iff₅ c.E _).1 ?_)
    have := congr_fun (congr_fun hY1 r) i
    simp only [T, Matrix.sub_apply, map_sub, Matrix.map_apply]
    have e3 : rs c.E (d.augmentationRingHom₃ (Y3 r i)) = d.groupRingReduction (Y3 r i) := rfl
    rw [e3]
    simp only [Matrix.map_apply] at this
    rw [this, sub_eq_zero]
    simp only [Matrix.one_apply]
    split_ifs <;> simp
  refine ⟨Y3 - T.map d.alg, Matrix.ext fun r i => ?_, fun v => ?_⟩
  · simp only [Matrix.map_apply, Matrix.sub_apply, map_sub]
    have : d.augmentationRingHom₃ (d.alg (T r i)) = T r i := congr_fun (congr_arg DFunLike.coe d.augmentationRingHom_comp_algebraMap) _
    rw [this]
    simp [T]
  · have e4 : (Y3 - T.map d.alg).map d.pB = Y3.map d.pB := Matrix.ext fun r i => by
      simp only [Matrix.map_apply, Matrix.sub_apply, map_sub]
      rw [Ideal.Quotient.eq_zero_iff_mem.2 (d.alg_lam _ (hT r i)), sub_zero]
    rw [Matrix.map_mul, e4, ← Matrix.mulVec_mulVec]
    exact P v
end TaylorWilesLevelData₄
end
end LR.BaseLevelHeckeModules
end
section
open scoped Matrix Classical NumberField Pointwise
open IsDedekindDomain IsLocalRing CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing _root_.TameTaylorWilesSystems.CommonEigenvectors
namespace LR.BaseLevelHeckeModules
open _root_.TameTaylorWilesSystems _root_.TameTaylorWilesSystems.TaylorWilesLevels
export _root_.TameTaylorWilesSystems.TaylorWilesLevels (mat mat_spec)
noncomputable section
namespace TaylorWilesLevelData₄
open _root_.TameTaylorWilesSystems.TaylorWilesLevels.TaylorWilesLevelData₃
variable {c : Ctx} (d : TaylorWilesLevelData₄ c)
lemma baseChangedLevelOperators_basis_mem_span (k : c.κ) (A' : Type) [CommRing A'] (φ : PolarisedDeformation.DiamondGroupRing c.E d.q d.N →+* A') (j : d.JT ⊕ Fin d.q)
    (i : Fin (d.TaylorWilesLevelRank k)) : d.BaseChangedLevelOperators A' φ j (pf φ (d.bA k i)) ∈
      Submodule.span A' (Set.range fun i => pf φ (d.bA k i)) := by
  rw [(d.levelBasis_baseChange_spec k A' φ).2]
  refine d.levelOperator_mem_levelForms₂ k A' _ _ (d.q2_adm φ) j _ ?_
  rw [← (d.levelBasis_baseChange_spec k A' φ).2]
  exact Submodule.subset_span ⟨i, rfl⟩
lemma Tw_span (k : c.κ) (A' : Type) [CommRing A'] (φ : PolarisedDeformation.DiamondGroupRing c.E d.q d.N →+* A') (j : d.JT)
    (i : Fin (d.TaylorWilesLevelRank k)) : c.SphericalHeckeEnd A' j.1.1.1 (pf φ (d.bA k i)) ∈
      Submodule.span A' (Set.range fun i => pf φ (d.bA k i)) := d.baseChangedLevelOperators_basis_mem_span k A' φ (.inl j) i
lemma mat_comm (k : c.κ) (j j' : d.JT ⊕ Fin d.q) :
    mat (d.bA k) (d.BaseChangedLevelOperators _ (RingHom.id _) j) * mat (d.bA k) (d.BaseChangedLevelOperators _ (RingHom.id _) j') =
      mat (d.bA k) (d.BaseChangedLevelOperators _ (RingHom.id _) j') * mat (d.bA k) (d.BaseChangedLevelOperators _ (RingHom.id _) j) := by
  have hb : LinearIndependent (PolarisedDeformation.DiamondGroupRing c.E d.q d.N) (d.bA k) := (d.levelBasis_baseChange_spec k _ (RingHom.id _)).1
  have hsp : Submodule.span (PolarisedDeformation.DiamondGroupRing c.E d.q d.N) (Set.range (d.bA k)) = d.BaseChangedLevelForms₂ k _ (RingHom.id _) :=
    (d.levelBasis_baseChange_spec k _ (RingHom.id _)).2
  have m1 : ∀ j i, d.BaseChangedLevelOperators _ (RingHom.id _) j (d.bA k i) ∈
      Submodule.span (PolarisedDeformation.DiamondGroupRing c.E d.q d.N) (Set.range (d.bA k)) := fun j i => d.baseChangedLevelOperators_basis_mem_span k _ (RingHom.id _) j i
  rw [← mat_mul (d.bA k) hb _ _ (m1 j) (m1 j'), ← mat_mul (d.bA k) hb _ _ (m1 j') (m1 j)]
  refine mat_congr (d.bA k) hb _ _ (fun i => ?_) (fun i => ?_)
  · rw [hsp]
    refine d.levelOperator_mem_levelForms₂ k _ _ _ (d.q2_adm (RingHom.id _)) j' _ (d.levelOperator_mem_levelForms₂ k _ _ _ (d.q2_adm (RingHom.id _)) j _ ?_)
    show _ ∈ d.BaseChangedLevelForms₂ k _ (RingHom.id _)
    rw [← hsp]; exact Submodule.subset_span ⟨i, rfl⟩
  · exact d.baseChangedLevelOperators_id_comm k j j' _ (by rw [← hsp]; exact Submodule.subset_span ⟨i, rfl⟩)
lemma mat_Tw_map (k : c.κ) (j : d.JT) (A' : Type) [CommRing A'] (φ : PolarisedDeformation.DiamondGroupRing c.E d.q d.N →+* A') :
    (mat (d.bA k) (c.SphericalHeckeEnd _ j.1.1.1)).map φ = mat (fun i => pf φ (d.bA k i)) (c.SphericalHeckeEnd A' j.1.1.1) :=
  (mat_map φ ⟨⟨pf φ, by ext; simp [pf]⟩, by intros; ext; simp [pf]⟩ (fun _ _ => by ext; simp [pf]) (d.bA k)
    (d.levelBasis_baseChange_spec k A' φ).1 (c.SphericalHeckeEnd _ j.1.1.1) (c.SphericalHeckeEnd A' j.1.1.1) (fun i => d.Tw_span k _ (RingHom.id _) j i)
    (fun i => (map_heckeOperator₂ φ _ _).symm)).symm
lemma M_act (k : c.κ) (j : d.JT) (A' : Type) [CommRing A'] (φ : PolarisedDeformation.DiamondGroupRing c.E d.q d.N →+* A')
    (C' : Matrix (Fin (d.TaylorWilesLevelRank k)) (Fin c.dd) (PolarisedDeformation.DiamondGroupRing c.E d.q d.N)) (M : Matrix (Fin c.dd) (Fin c.dd) (PolarisedDeformation.DiamondGroupRing c.E d.q d.N))
    (hCM : C' * M = mat (d.bA k) (c.SphericalHeckeEnd _ j.1.1.1) * C') (v : Fin c.dd → A') :
    cb (fun i => pf φ (d.bA k i)) (C'.map φ *ᵥ (M.map φ *ᵥ v)) =
      c.SphericalHeckeEnd A' j.1.1.1 (cb (fun i => pf φ (d.bA k i)) (C'.map φ *ᵥ v)) := by
  rw [Matrix.mulVec_mulVec, ← Matrix.map_mul, hCM, Matrix.map_mul, d.mat_Tw_map k j A' φ,
    ← Matrix.mulVec_mulVec, mat_spec _ _ (d.Tw_span k A' φ j)]
lemma aug_M (k : c.κ) (j : d.JT) (C' : Matrix (Fin (d.TaylorWilesLevelRank k)) (Fin c.dd) (PolarisedDeformation.DiamondGroupRing c.E d.q d.N))
    (M : Matrix (Fin c.dd) (Fin c.dd) (PolarisedDeformation.DiamondGroupRing c.E d.q d.N))
    (hCM : C' * M = mat (d.bA k) (c.SphericalHeckeEnd _ j.1.1.1) * C')
    (hN : ∀ v : Fin c.dd → OE c.E, d.TrQ _ (cb (fun i => pf d.augmentationRingHom₃ (d.bA k i)) (C'.map d.augmentationRingHom₃ *ᵥ v)) =
      cb (c.b0 k) (c.C0' k *ᵥ v)) : M.map d.augmentationRingHom₃ = c.LocalisedLatticeHeckeMatrix k j.1 := by
  refine Matrix.toLin'.injective (LinearMap.ext fun v => ?_)
  simp only [Matrix.toLin'_apply]
  have hb : LinearIndependent (OE c.E) (c.b0 k) := (c.b0_spec k _ (RingHom.id _)).1
  have hT : ∀ i, c.SphericalHeckeEnd (OE c.E) j.1.1.1 (c.b0 k i) ∈ Submodule.span (OE c.E) (Set.range (c.b0 k)) := fun i =>
    c.sphericalHeckeEnd_basis_mem_span k _ (RingHom.id _) j.1.2.1 i
  have e1 := hN (M.map d.augmentationRingHom₃ *ᵥ v)
  rw [d.M_act k j _ d.augmentationRingHom₃ C' M hCM v] at e1
  have e2 : d.TrQ _ (c.SphericalHeckeEnd (OE c.E) j.1.1.1 (cb (fun i => pf d.augmentationRingHom₃ (d.bA k i)) (C'.map d.augmentationRingHom₃ *ᵥ v))) =
      c.SphericalHeckeEnd (OE c.E) j.1.1.1 (d.TrQ _ (cb (fun i => pf d.augmentationRingHom₃ (d.bA k i)) (C'.map d.augmentationRingHom₃ *ᵥ v))) :=
    (LinearMap.congr_fun (d.commute_heckeOperator_levelTrace _ j).eq _).symm
  rw [e2, hN v, ← mat_spec (c.b0 k) _ hT] at e1
  have e3 : mat (c.b0 k) (c.SphericalHeckeEnd (OE c.E) j.1.1.1) *ᵥ (c.C0' k *ᵥ v) = c.C0' k *ᵥ (c.LocalisedLatticeHeckeMatrix k j.1 *ᵥ v) := by
    rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
    congr 1
    exact (c.incl_mul_heckeMatrix k j.1).symm
  rw [e3] at e1
  have e4 := cb_injective_of_linearIndependent _ hb e1
  exact (inj_C (c.latticeRow_mul_latticeCol_eq_one k) (RingHom.id _) (by simpa using e4)).symm
theorem qLoc (c : Ctx) (d : TaylorWilesLevelData₄ c) (hT : TraceMapBijective c d) : HasTaylorWilesLevelLattice c d := by
  choose e C R he h1 h2 hL hN using d.lat_ex hT
  have hLB := fun k => hL k d.BB d.pB d.isCompleteNoetherianLocal_coeffRing inferInstance
  choose Y hY1 hY2 using d.Y_ex e C R h1 h2 hLB hN c.k₀
  have hdet : ∀ k, IsUnit (Y k).det := fun k => by
    have := d.aug_local
    refine isUnit_of_map_unit d.augmentationRingHom₃ _ ?_
    rw [RingHom.map_det, RingHom.mapMatrix_apply, hY1 k]; simp
  have YZ := fun k => Matrix.mul_nonsing_inv (Y k) (hdet k)
  have ZY := fun k => Matrix.nonsing_inv_mul (Y k) (hdet k)
  have h1' : ∀ k, ((Y k)⁻¹ * R k) * (C k * Y k) = 1 := fun k => by
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc (R k), h1, Matrix.one_mul, ZY]
  have h2' : ∀ k, (C k * Y k) * ((Y k)⁻¹ * R k) = e k := fun k => by
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc (Y k), YZ, Matrix.one_mul, h2]
  have eC : ∀ k, e k * (C k * Y k) = C k * Y k := fun k => by
    rw [← h2' k, Matrix.mul_assoc, h1', Matrix.mul_one]
  have comm : ∀ k j, e k * mat (d.bA k) (d.BaseChangedLevelOperators _ (RingHom.id _) j) = mat (d.bA k) (d.BaseChangedLevelOperators _ (RingHom.id _) j) * e k :=
    fun k j => (Algebra.commute_of_mem_adjoin_of_forall_mem_commute (he k)
      (by rintro _ ⟨j', rfl⟩; exact d.mat_comm k j j')).symm.eq
  have hCM : ∀ k (j : d.JT), (C k * Y k) * ((Y k)⁻¹ * R k * mat (d.bA k) (c.SphericalHeckeEnd _ j.1.1.1) * (C k * Y k)) =
      mat (d.bA k) (c.SphericalHeckeEnd _ j.1.1.1) * (C k * Y k) := fun k j => by
    have e1 : mat (d.bA k) (c.SphericalHeckeEnd _ j.1.1.1) = mat (d.bA k) (d.BaseChangedLevelOperators _ (RingHom.id _) (.inl j)) := by
      rw [d.baseChangedLevelOperators_id]; rfl
    rw [e1]
    calc _ = ((C k * Y k) * ((Y k)⁻¹ * R k)) * mat (d.bA k) (d.BaseChangedLevelOperators _ (RingHom.id _) (.inl j)) * (C k * Y k) := by
          simp only [Matrix.mul_assoc]
      _ = mat (d.bA k) (d.BaseChangedLevelOperators _ (RingHom.id _) (.inl j)) * (e k * (C k * Y k)) := by
          rw [h2', comm, Matrix.mul_assoc]
      _ = _ := by rw [eC]
  have hN' : ∀ k, ∀ v : Fin c.dd → OE c.E, d.TrQ _ (cb (fun i => pf d.augmentationRingHom₃ (d.bA k i))
      ((C k * Y k).map d.augmentationRingHom₃ *ᵥ v)) = cb (c.b0 k) (c.C0' k *ᵥ v) := fun k v => by
    rw [Matrix.map_mul, hY1 k, Matrix.mul_one]; exact hN k v
  refine ⟨d.TaylorWilesLevelRank, d.bA, e, fun k => C k * Y k, fun k => (Y k)⁻¹ * R k, fun k A' _ φ => d.levelBasis_baseChange_spec k A' φ,
    fun k => ⟨h1' k, h2' k, ?_, ?_⟩, fun k A' _ _ φ a b => ?_, fun k j => ?_, fun k k' j r s => ?_⟩
  · rw [← h2' k, Matrix.mul_assoc, ← Matrix.mul_assoc _ (C k * Y k), h1', Matrix.one_mul]
  · have := he k
    rwa [d.baseChangedLevelOperators_id] at this
  · rw [← range_idempotent_map_eq_range_factor (h1' k) (h2' k) φ]
    exact hL k A' φ a b
  · exact d.aug_M k j _ _ (hCM k j) (hN' k)
  · have hbB := (d.levelBasis_baseChange_spec c.k₀ d.BB d.pB).1
    have inj : ∀ v v' : Fin c.dd → d.BB, cb (fun i => pf d.pB (d.bA c.k₀ i)) ((C c.k₀).map d.pB *ᵥ v) =
        cb (fun i => pf d.pB (d.bA c.k₀ i)) ((C c.k₀).map d.pB *ᵥ v') → v = v' := fun v v' h =>
      inj_C (h1 c.k₀) d.pB (by simpa only [Matrix.toLin'_apply] using cb_injective_of_linearIndependent _ hbB h)
    have act : ∀ k (v : Fin c.dd → d.BB),
        cb (fun i => pf d.pB (d.bA c.k₀ i)) ((C c.k₀).map d.pB *ᵥ
          (((Y k)⁻¹ * R k * mat (d.bA k) (c.SphericalHeckeEnd _ j.1.1.1) * (C k * Y k)).map d.pB *ᵥ v)) =
        c.SphericalHeckeEnd d.BB j.1.1.1 (cb (fun i => pf d.pB (d.bA c.k₀ i)) ((C c.k₀).map d.pB *ᵥ v)) := fun k v => by
      rw [← hY2 k, ← hY2 k v]
      exact d.M_act k j _ d.pB _ _ (hCM k j) v
    have eq : ((Y k)⁻¹ * R k * mat (d.bA k) (c.SphericalHeckeEnd _ j.1.1.1) * (C k * Y k)).map d.pB =
        ((Y k')⁻¹ * R k' * mat (d.bA k') (c.SphericalHeckeEnd _ j.1.1.1) * (C k' * Y k')).map d.pB := by
      refine Matrix.toLin'.injective (LinearMap.ext fun v => ?_)
      simp only [Matrix.toLin'_apply]
      exact inj _ _ ((act k v).trans (act k' v).symm)
    exact Ideal.Quotient.eq.1 (congr_fun (congr_fun eq r) s)
end TaylorWilesLevelData₄
end
end LR.BaseLevelHeckeModules
end
end RankTwoModularityLifting
