import Gln.Functoriality.SmallRank.GaloisRepresentations.TaylorWilesSystems.ResidualStatement
section
set_option linter.unusedSectionVars false
namespace AutomorphyLifting.E
section
open scoped Matrix Classical NumberField TensorProduct
open IsDedekindDomain IsLocalRing CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing
namespace LR.ResidualHeckeModules.ResidualTaylorWilesLattices
open _root_.TameTaylorWilesSystems _root_.TameTaylorWilesSystems.TaylorWilesLevels _root_.TameTaylorWilesSystems.TaylorWilesLevels.CharacterDecomposition₂
noncomputable section
structure Lat {c : Ctx} (d : ResidualTaylorWilesLevelData c) where
  DA : c.κ → ℕ
  bA : ∀ k, Fin (DA k) → c.Γ → c.ι → PolarisedDeformation.DiamondGroupRing c.E d.q d.N
  eQ : ∀ k, Matrix (Fin (DA k)) (Fin (DA k)) (PolarisedDeformation.DiamondGroupRing c.E d.q d.N)
  CQ : ∀ k, Matrix (Fin (DA k)) (Fin c.dd) (PolarisedDeformation.DiamondGroupRing c.E d.q d.N)
  RQ : ∀ k, Matrix (Fin c.dd) (Fin (DA k)) (PolarisedDeformation.DiamondGroupRing c.E d.q d.N)
  h1 : ∀ k (A' : Type) [CommRing A'] (φ : PolarisedDeformation.DiamondGroupRing c.E d.q d.N →+* A'),
    LinearIndependent A' (fun i => pf φ (bA k i)) ∧
    Submodule.span A' (Set.range fun i => pf φ (bA k i)) = d.ResidualTaylorWilesLevelForms k A' (φ.comp d.alg) (fun v j y => φ (d.χA v j y))
  h2 : ∀ k, RQ k * CQ k = 1 ∧ CQ k * RQ k = eQ k ∧ eQ k * eQ k = eQ k ∧
    eQ k ∈ Algebra.adjoin (PolarisedDeformation.DiamondGroupRing c.E d.q d.N) (Set.range fun j => mat (bA k) (d.OpQ _ d.alg d.χA j))
  h3 : ∀ k (A' : Type) [CommRing A'] [IsLocalRing A'] (φ : PolarisedDeformation.DiamondGroupRing c.E d.q d.N →+* A'), IsCompleteNoetherianLocal₇ A' → IsLocalHom φ →
    Loc (maximalIdeal A') (d.OpQ A' (φ.comp d.alg) fun v j y => φ (d.χA v j y)) (fun j => φ (d.alg (d.aQ j)))
      (d.ResidualTaylorWilesLevelForms k A' (φ.comp d.alg) fun v j y => φ (d.χA v j y)) =
      ↑(Submodule.map (cb fun i => pf φ (bA k i)) (LinearMap.range (Matrix.toLin' ((CQ k).map φ))))
  h4 : ∀ k (j : d.JT), (RQ k * mat (bA k) (c.UnramifiedHeckeOperator₂ _ j.1.1.1) * CQ k).map (PolarisedDeformation.aug c.E d.q d.N) = c.HeckeMatrixOnLocalisation k j.1
  h5 : ∀ k k' (j : d.JT) r s, (RQ k * mat (bA k) (c.UnramifiedHeckeOperator₂ _ j.1.1.1) * CQ k) r s -
    (RQ k' * mat (bA k') (c.UnramifiedHeckeOperator₂ _ j.1.1.1) * CQ k') r s ∈ PolarisedDeformation.maximalIdealExtension c.E (PolarisedDeformation.DiamondGroupRing c.E d.q d.N)
lemma lat_of {c : Ctx} {d : ResidualTaylorWilesLevelData c} (h : ResidualTaylorWilesLevelData.HasTaylorWilesFormsLattice c d) : Nonempty (Lat d) := by
  obtain ⟨DA, bA, eQ, CQ, RQ, h1, h2, h3, h4, h5⟩ := h
  exact ⟨⟨DA, bA, eQ, CQ, RQ, h1, h2, h3, h4, h5⟩⟩
namespace Lat
open _root_.TameTaylorWilesSystems.TaylorWilesLevels.CharacterDecomposition₂.Lat
variable {c : Ctx} {d : ResidualTaylorWilesLevelData c} (B : Lat d)
def pfA {A A' : Type} [CommRing A] [CommRing A'] (φ : A →+* A') : (c.Γ → c.ι → A) →+ (c.Γ → c.ι → A') where
  toFun := pf φ
  map_zero' := IntegralEigenvalues₂.mapCoeff_zero φ
  map_add' f g := by funext x i; simp [pf]
def TaylorWilesOperatorMatrix (k : c.κ) (j : d.JT ⊕ Fin d.q) : Matrix (Fin (B.DA k)) (Fin (B.DA k)) (PolarisedDeformation.DiamondGroupRing c.E d.q d.N) :=
  mat (B.bA k) (d.OpQ _ d.alg d.χA j)
lemma li (k : c.κ) : LinearIndependent (PolarisedDeformation.DiamondGroupRing c.E d.q d.N) (B.bA k) := (B.h1 k _ (RingHom.id _)).1
lemma span_eq (k : c.κ) : Submodule.span (PolarisedDeformation.DiamondGroupRing c.E d.q d.N) (Set.range (B.bA k)) = d.ResidualTaylorWilesLevelForms k _ d.alg d.χA :=
  (B.h1 k _ (RingHom.id _)).2
lemma levelOperator_basis_mem_span₃ (k : c.κ) (j : d.JT ⊕ Fin d.q) (i : Fin (B.DA k)) :
    d.OpQ _ d.alg d.χA j (B.bA k i) ∈ Submodule.span (PolarisedDeformation.DiamondGroupRing c.E d.q d.N) (Set.range (B.bA k)) := by
  rw [B.span_eq]
  refine d.levelOperator_mem_levelForms₃ k _ _ _ (d.q2_adm (RingHom.id _)) j _ ?_
  show B.bA k i ∈ d.ResidualTaylorWilesLevelForms k _ d.alg d.χA
  rw [← B.span_eq]
  exact Submodule.subset_span ⟨i, rfl⟩
lemma combination_taylorWilesOperatorMatrix_mulVec (k : c.κ) (j : d.JT ⊕ Fin d.q) {A' : Type} [CommRing A'] (φ : PolarisedDeformation.DiamondGroupRing c.E d.q d.N →+* A')
    (z : Fin (B.DA k) → A') :
    cb (fun i => pf φ (B.bA k i)) ((B.TaylorWilesOperatorMatrix k j).map φ *ᵥ z) =
      d.LevelOperatorsBaseChange A' φ j (cb (fun i => pf φ (B.bA k i)) z) := by
  have hc : ∀ i, d.LevelOperatorsBaseChange A' φ j (pfA φ (B.bA k i)) = pfA φ (d.OpQ _ d.alg d.χA j (B.bA k i)) := fun i =>
    (d.map_levelOperator₃ d.alg d.χA φ j _).symm
  have hm := mat_map φ (pfA (c := c) φ) (fun c' x => IntegralEigenvalues₂.pf_smul φ c' x) (B.bA k) (B.h1 k A' φ).1
    (d.OpQ _ d.alg d.χA j) (d.LevelOperatorsBaseChange A' φ j) (B.levelOperator_basis_mem_span₃ k j) hc
  have hO' : ∀ i, d.LevelOperatorsBaseChange A' φ j (pfA φ (B.bA k i)) ∈ Submodule.span A' (Set.range fun i => pfA (c := c) φ (B.bA k i)) := by
    intro i
    have e : Submodule.span A' (Set.range fun i => pfA (c := c) φ (B.bA k i)) = d.ResidualBaseChangedLevelForms k A' φ := (B.h1 k A' φ).2
    rw [e]
    refine d.levelOperator_mem_levelForms₃ k A' _ _ (d.q2_adm φ) j _ ?_
    rw [← show Submodule.span A' (Set.range fun i => pf φ (B.bA k i)) = _ from (B.h1 k A' φ).2]
    exact Submodule.subset_span ⟨i, rfl⟩
  have := mat_spec (fun i => pfA (c := c) φ (B.bA k i)) (d.LevelOperatorsBaseChange A' φ j) hO' z
  rw [hm] at this
  exact this
lemma taylorWilesOperatorMatrix_comm (k : c.κ) (j j' : d.JT ⊕ Fin d.q) : B.TaylorWilesOperatorMatrix k j * B.TaylorWilesOperatorMatrix k j' = B.TaylorWilesOperatorMatrix k j' * B.TaylorWilesOperatorMatrix k j := by
  have hs : ∀ j x, cb (B.bA k) (B.TaylorWilesOperatorMatrix k j *ᵥ x) = d.OpQ _ d.alg d.χA j (cb (B.bA k) x) := fun j x =>
    mat_spec _ _ (B.levelOperator_basis_mem_span₃ k j) x
  have hmem : ∀ x, cb (B.bA k) x ∈ d.ResidualBaseChangedLevelForms k _ (RingHom.id _) := fun x => by
    rw [d.Sq_id, ← B.span_eq, ← range_basisCombination]; exact ⟨x, rfl⟩
  apply Matrix.toLin'.injective
  refine LinearMap.ext fun x => cb_injective_of_linearIndependent _ (B.li k) ?_
  simp only [Matrix.toLin'_apply, ← Matrix.mulVec_mulVec, hs]
  have := d.levelOperatorsBaseChange_id_comm k j j' _ (hmem x)
  rw [d.levelOperatorsBaseChange_id] at this
  exact this
lemma e_comm (k : c.κ) (j : d.JT ⊕ Fin d.q) : B.eQ k * B.TaylorWilesOperatorMatrix k j = B.TaylorWilesOperatorMatrix k j * B.eQ k := by
  have h := (B.h2 k).2.2.2
  refine Algebra.adjoin_induction (p := fun y _ => y * B.TaylorWilesOperatorMatrix k j = B.TaylorWilesOperatorMatrix k j * y) ?_ ?_ ?_ ?_ h
  · rintro _ ⟨j', rfl⟩; exact B.taylorWilesOperatorMatrix_comm k j' j
  · intro r; exact (Algebra.commutes' r (B.TaylorWilesOperatorMatrix k j))
  · intro x y _ _ hx hy; rw [add_mul, mul_add, hx, hy]
  · intro x y _ _ hx hy; rw [mul_assoc, hy, ← mul_assoc, hx, mul_assoc]
lemma e_C (k : c.κ) : B.eQ k * B.CQ k = B.CQ k := by
  rw [← (B.h2 k).2.1, Matrix.mul_assoc, (B.h2 k).1, Matrix.mul_one]
lemma incl_mul_retract_mul_hecke_mul_incl (k : c.κ) (j : d.JT ⊕ Fin d.q) :
    B.CQ k * (B.RQ k * B.TaylorWilesOperatorMatrix k j * B.CQ k) = B.TaylorWilesOperatorMatrix k j * B.CQ k := by
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, (B.h2 k).2.1, B.e_comm k j, Matrix.mul_assoc, B.e_C k]
end Lat
end
end LR.ResidualHeckeModules.ResidualTaylorWilesLattices
end
section
open scoped Matrix Classical NumberField TensorProduct
open IsDedekindDomain IsLocalRing CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing
namespace LR.ResidualHeckeModules.ResidualTaylorWilesLattices
open _root_.TameTaylorWilesSystems _root_.TameTaylorWilesSystems.TaylorWilesLevels _root_.TameTaylorWilesSystems.TaylorWilesLevels.CharacterDecomposition₂
noncomputable section
namespace Lat
open _root_.TameTaylorWilesSystems.TaylorWilesLevels.CharacterDecomposition₂.Lat
variable {c : Ctx} {d : ResidualTaylorWilesLevelData c} (B : Lat d)
omit B in
lemma isLocalHom_residualAugmentation : IsLocalHom d.residualAugmentation₂ := ⟨fun x hx => by
  by_contra h
  have hm : x ∈ maximalIdeal (PolarisedDeformation.DiamondGroupRing c.E d.q d.N) := (mem_maximalIdeal _).2 h
  have h1 := (d.gr_max x).1 hm
  have h0 : d.residualAugmentation₂ x = 0 := by
    show rs c.E (PolarisedDeformation.aug c.E d.q d.N x) = 0
    rw [LocalLiftingRing.coefficientResidue_eq_residue_inclusion, ← map_zero (residue (Ol c.l)), ReducedTraces.res_eq_iff]
    show ‖((PolarisedDeformation.aug c.E d.q d.N x : OE c.E) : Ql c.l) - ((0 : Ol c.l) : Ql c.l)‖ < 1
    simpa using h1
  rw [h0] at hx
  exact not_isUnit_zero hx⟩
omit B in
lemma res_chr' (t : DiamondGroup c.l d.q d.N) (x : PolarisedDeformation.DiamondGroupRing c.E d.q d.N) :
    residue (Ol c.l) (chr c.E t x) = d.residualAugmentation₂ x := RingHom.congr_fun (res_chr c.E t) x
theorem eig_close (k : c.κ) (t : DiamondGroup c.l d.q d.N) (z : Fin (B.DA k) → Ql c.l)
    (hz : (B.eQ k).map (groupRingCharacterToField c.E t) *ᵥ z = z) (h0 : z ≠ 0) (j : d.JT ⊕ Fin d.q) (μ : Ql c.l)
    (he : (B.TaylorWilesOperatorMatrix k j).map (groupRingCharacterToField c.E t) *ᵥ z = μ • z) : ‖μ - (d.aQ j : Ql c.l)‖ < 1 := by
  obtain ⟨hRC, hCR, -, -⟩ := B.h2 k
  set v := (B.RQ k).map (groupRingCharacterToField c.E t) *ᵥ z with hv
  have hzv : (B.CQ k).map (groupRingCharacterToField c.E t) *ᵥ v = z := by
    rw [hv, Matrix.mulVec_mulVec, ← Matrix.map_mul, hCR, hz]
  have hv0 : v ≠ 0 := fun e => h0 (by rw [← hzv, e, Matrix.mulVec_zero])
  obtain ⟨s, vO, hs, hvO, i0, hi0⟩ := prim v hv0
  set zO := (B.CQ k).map (chr c.E t) *ᵥ vO with hzOd
  have hsub : ∀ {D D' : ℕ} (M : Matrix (Fin D) (Fin D') (PolarisedDeformation.DiamondGroupRing c.E d.q d.N)) (y : Fin D' → Ol c.l) (i : Fin D),
      ((M.map (chr c.E t) *ᵥ y) i : Ql c.l) = (M.map (groupRingCharacterToField c.E t) *ᵥ fun i => (y i : Ql c.l)) i := by
    intro D D' M y i
    exact RingHom.map_mulVec (Ol c.l).subtype (M.map (chr c.E t)) y i
  have hres : ∀ {D D' : ℕ} (M : Matrix (Fin D) (Fin D') (PolarisedDeformation.DiamondGroupRing c.E d.q d.N)) (y : Fin D' → Ol c.l) (i : Fin D),
      residue (Ol c.l) ((M.map (chr c.E t) *ᵥ y) i) = (M.map d.residualAugmentation₂ *ᵥ fun i => residue (Ol c.l) (y i)) i := by
    intro D D' M y i
    have h1 := RingHom.map_mulVec (residue (Ol c.l)) (M.map (chr c.E t)) y i
    have h2 : (M.map (chr c.E t)).map (residue (Ol c.l)) = M.map d.residualAugmentation₂ := by
      ext a b; exact res_chr' t _
    rw [h2] at h1
    exact h1
  have hzO : ∀ i, (zO i : Ql c.l) = s * z i := by
    intro i
    rw [hzOd, hsub]
    have : (fun i => (vO i : Ql c.l)) = s • v := funext fun i => hvO i
    rw [this, Matrix.mulVec_smul, hzv]; rfl
  set vb : Fin c.dd → kl c.l := fun i => residue (Ol c.l) (vO i) with hvb
  set zb : Fin (B.DA k) → kl c.l := fun i => residue (Ol c.l) (zO i) with hzb
  have hzbv : zb = (B.CQ k).map d.residualAugmentation₂ *ᵥ vb := funext fun i => hres _ _ i
  have hvbz : (B.RQ k).map d.residualAugmentation₂ *ᵥ zb = vb := by
    rw [hzbv, Matrix.mulVec_mulVec, ← Matrix.map_mul, hRC]
    simp
  have hzb0 : zb ≠ 0 := fun e => hi0 (by
    have h1 : vb = 0 := by rw [← hvbz, e, Matrix.mulVec_zero]
    exact congrFun h1 i0)
  obtain ⟨i1, hi1⟩ : ∃ i, zb i ≠ 0 := by
    by_contra hn; push Not at hn; exact hzb0 (funext hn)
  have hn1 : ‖(zO i1 : Ql c.l)‖ = 1 := by
    have h1 : ¬ ‖(zO i1 : Ql c.l)‖ < 1 := fun h => hi1 (res_iff.2 h)
    exact le_antisymm (mem_padicClosureIntegers_iff_norm_le_one₂.1 (zO i1).2) (not_lt.1 h1)
  have hT : ∀ i, (((B.TaylorWilesOperatorMatrix k j).map (chr c.E t) *ᵥ zO) i : Ql c.l) = μ * (zO i : Ql c.l) := by
    intro i
    rw [hsub]
    have : (fun i => (zO i : Ql c.l)) = s • z := funext fun i => hzO i
    rw [this, Matrix.mulVec_smul, he, smul_smul, mul_comm s μ, ← smul_smul, hzO i]
    rfl
  have hμ : ‖μ‖ ≤ 1 := by
    have h1 : ‖μ * (zO i1 : Ql c.l)‖ ≤ 1 := by
      rw [← hT i1]; exact mem_padicClosureIntegers_iff_norm_le_one₂.1 (Subtype.property _)
    rwa [norm_mul, hn1, mul_one] at h1
  let μO : Ol c.l := ⟨μ, mem_padicClosureIntegers_iff_norm_le_one₂.2 hμ⟩
  have hTO : (B.TaylorWilesOperatorMatrix k j).map (chr c.E t) *ᵥ zO = μO • zO := funext fun i => Subtype.ext (hT i)
  have hTb : (B.TaylorWilesOperatorMatrix k j).map d.residualAugmentation₂ *ᵥ zb = residue (Ol c.l) μO • zb := by
    funext i
    have := hres (B.TaylorWilesOperatorMatrix k j) zO i
    rw [hTO] at this
    rw [← this]
    simp [zb]
  have hli := (B.h1 k (kl c.l) d.residualAugmentation₂).1
  set y := cb (A := kl c.l) (fun i => pf d.residualAugmentation₂ (B.bA k i)) zb with hy
  have hy0 : y ≠ 0 := fun e => hzb0 (cb_injective_of_linearIndependent _ hli (by rw [← hy, e, map_zero]))
  have hO : d.LevelOperatorsBaseChange (kl c.l) d.residualAugmentation₂ j y = residue (Ol c.l) μO • y := by
    rw [hy, ← B.combination_taylorWilesOperatorMatrix_mulVec, hTb, map_smul]
  have hL : y ∈ Loc (maximalIdeal (kl c.l)) (d.OpQ (kl c.l) (d.residualAugmentation₂.comp d.alg) fun v j y => d.residualAugmentation₂ (d.χA v j y))
      (fun j => d.residualAugmentation₂ (d.alg (d.aQ j)))
      (d.ResidualTaylorWilesLevelForms k (kl c.l) (d.residualAugmentation₂.comp d.alg) fun v j y => d.residualAugmentation₂ (d.χA v j y)) := by
    rw [B.h3 k (kl c.l) d.residualAugmentation₂ (cl_field _) isLocalHom_residualAugmentation]
    exact ⟨zb, ⟨vb, by rw [Matrix.toLin'_apply, hzbv]⟩, rfl⟩
  obtain ⟨-, hn⟩ := (loc_field _ _ _ _).1 hL
  obtain ⟨n, hn⟩ := hn j
  have h2 := ResidualOperators₂.pow_eig _ (d.residualAugmentation₂ (d.alg (d.aQ j))) _ hO n
  have h3 : (residue (Ol c.l) μO - d.residualAugmentation₂ (d.alg (d.aQ j))) ^ n • y = 0 := h2.symm.trans hn
  have h4 : residue (Ol c.l) μO = d.residualAugmentation₂ (d.alg (d.aQ j)) := by
    rcases smul_eq_zero.1 h3 with h | h
    · exact sub_eq_zero.1 (by first | exact pow_eq_zero h | exact eq_zero_of_pow_eq_zero h)
    · exact absurd h hy0
  have h5 : d.residualAugmentation₂ (d.alg (d.aQ j)) = residue (Ol c.l) (coefficientRingInclusion₂ c.E (d.aQ j)) := by
    show rs c.E (PolarisedDeformation.aug c.E d.q d.N (algebraMap _ _ (d.aQ j))) = _
    rw [AlgHom.commutes]; rfl
  rw [h5, ReducedTraces.res_eq_iff] at h4
  exact h4
end Lat
end
end LR.ResidualHeckeModules.ResidualTaylorWilesLattices
end
end AutomorphyLifting.E
end
section
set_option linter.unusedSectionVars false
namespace AutomorphyLifting.E
section
open scoped Matrix Classical NumberField TensorProduct
open IsDedekindDomain IsLocalRing CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing
namespace LR.ResidualHeckeModules.ResidualTaylorWilesLattices
open _root_.TameTaylorWilesSystems _root_.TameTaylorWilesSystems.TaylorWilesLevels _root_.TameTaylorWilesSystems.TaylorWilesLevels.CharacterDecomposition₂
noncomputable section
namespace Lat
open _root_.TameTaylorWilesSystems.TaylorWilesLevels.CharacterDecomposition₂.Lat
variable {c : Ctx} {d : ResidualTaylorWilesLevelData c} (B : Lat d)
abbrev residualCharacterCombination (k : c.κ) (t : DiamondGroup c.l d.q d.N) : (Fin (B.DA k) → Ql c.l) →ₗ[Ql c.l] (c.Γ → c.ι → Ql c.l) :=
  cb fun i => pf (groupRingCharacterToField c.E t) (B.bA k i)
lemma characterCombination_injective₂ (k : c.κ) (t : DiamondGroup c.l d.q d.N) : Function.Injective (B.residualCharacterCombination k t) :=
  cb_injective_of_linearIndependent _ (B.h1 k _ _).1
lemma range_characterCombination_eq₂ (k : c.κ) (t : DiamondGroup c.l d.q d.N) :
    LinearMap.range (B.residualCharacterCombination k t) = d.ResidualBaseChangedLevelForms k (Ql c.l) (groupRingCharacterToField c.E t) :=
  (range_basisCombination _).trans (B.h1 k _ _).2
lemma characterCombination_taylorWilesOperatorMatrix_mulVec (k : c.κ) (t : DiamondGroup c.l d.q d.N) (j : d.JT ⊕ Fin d.q) (z : Fin (B.DA k) → Ql c.l) :
    B.residualCharacterCombination k t ((B.TaylorWilesOperatorMatrix k j).map (groupRingCharacterToField c.E t) *ᵥ z) = d.LevelOperatorsBaseChange (Ql c.l) (groupRingCharacterToField c.E t) j (B.residualCharacterCombination k t z) :=
  B.combination_taylorWilesOperatorMatrix_mulVec k j _ z
omit B in
lemma Sq_eq (k : c.κ) (t : DiamondGroup c.l d.q d.N) : d.ResidualBaseChangedLevelForms k (Ql c.l) (groupRingCharacterToField c.E t) =
    c.D.S c.Δ (fun g => (c.τ k g).map (↑)) d.TaylorWilesPlaceSet d.bQ (fun v j y => groupRingCharacterToField c.E t (d.χA v j y)) := by
  rw [ResidualTaylorWilesLevelData.ResidualBaseChangedLevelForms, ResidualTaylorWilesLevelData.ResidualTaylorWilesLevelForms, show (groupRingCharacterToField c.E t).comp d.alg = io c.E from groupRingCharacterToField_comp_algebraMap c.E t]
  rfl
omit B in
lemma levelOperator_mem_constituent₃ (k : c.κ) (t : DiamondGroup c.l d.q d.N) (j : d.JT ⊕ Fin d.q) (x : (c.𝒜 k).X) {f : c.Γ → c.ι → Ql c.l}
    (hf : f ∈ (c.𝒜 k).V x) : d.LevelOperatorsBaseChange (Ql c.l) (groupRingCharacterToField c.E t) j f ∈ (c.𝒜 k).V x := by
  rcases j with j | i
  · have : Finite (Kx j.1.1.1 c.a ⧸ cap (Kx j.1.1.1 c.a) (Kx j.1.1.1 c.a) (diagonalPowerOnSet (c.unif j.1.1.1) (firstS c.a 1))) :=
      (c.finIdx c.L j.1.1.1 c.a (fun _ => 0) (fun _ => 0) (diagonalPowerOnSet (c.unif j.1.1.1) (firstS c.a 1))).1
    exact HeckeOperatorCongruence.tr_sub c.D j.1.1.1 ((c.𝒜 k).V x) (fun h f hf => (c.𝒜 k).stab x j.1.1.1 j.1.2.1 h f hf)
      (Kx j.1.1.1 c.a) 1 (diagonalPowerOnSet (c.unif j.1.1.1) (firstS c.a 1)) hf
  · rw [ResidualTaylorWilesLevelData.LevelOperatorsBaseChange, d.levelOperator_inr₃, ResidualTaylorWilesLevelData.Vop, LinearMap.sum_apply]
    refine Submodule.sum_mem _ fun m _ => ?_
    rw [LinearMap.smul_apply]
    refine Submodule.smul_mem _ _ ?_
    have := (c.finIdx c.L (d.w i) c.a (d.bQ (d.w i)) (d.bQ (d.w i)) (diagonalPowerOnSet (d.ϖ (d.w i)) (lastIndices c.a m))).1
    exact HeckeOperatorCongruence.tr_sub c.D (d.w i) ((c.𝒜 k).V x) (fun h f hf => (c.𝒜 k).stab x (d.w i) (d.taylorWilesPlace_good₃ i) h f hf)
      (Par (d.w i) (d.bQ (d.w i))) _ (diagonalPowerOnSet (d.ϖ (d.w i)) (lastIndices c.a m)) hf
def ResidualCharacterEigenPiece (k : c.κ) (t : DiamondGroup c.l d.q d.N) (x : (c.𝒜 k).X) : Submodule (Ql c.l) (Fin (B.DA k) → Ql c.l) :=
  LinearMap.ker (Matrix.toLin' ((B.eQ k).map (groupRingCharacterToField c.E t)) - 1) ⊓ ((c.𝒜 k).V x).comap (B.residualCharacterCombination k t)
lemma mem_localisedPiece_iff₂ {k : c.κ} {t : DiamondGroup c.l d.q d.N} {x : (c.𝒜 k).X} {z : Fin (B.DA k) → Ql c.l} :
    z ∈ B.ResidualCharacterEigenPiece k t x ↔ (B.eQ k).map (groupRingCharacterToField c.E t) *ᵥ z = z ∧ B.residualCharacterCombination k t z ∈ (c.𝒜 k).V x := by
  rw [ResidualCharacterEigenPiece, Submodule.mem_inf, LinearMap.mem_ker, LinearMap.sub_apply, Matrix.toLin'_apply, Module.End.one_apply,
    sub_eq_zero, Submodule.mem_comap]
lemma adj_V (k : c.κ) (t : DiamondGroup c.l d.q d.N) (x : (c.𝒜 k).X) {y : Matrix (Fin (B.DA k)) (Fin (B.DA k)) (PolarisedDeformation.DiamondGroupRing c.E d.q d.N)}
    (hy : y ∈ Algebra.adjoin (PolarisedDeformation.DiamondGroupRing c.E d.q d.N) (Set.range fun j => mat (B.bA k) (d.OpQ _ d.alg d.χA j))) :
    ∀ z, B.residualCharacterCombination k t z ∈ (c.𝒜 k).V x → B.residualCharacterCombination k t (y.map (groupRingCharacterToField c.E t) *ᵥ z) ∈ (c.𝒜 k).V x :=
  adjoin_stable (groupRingCharacterToField c.E t) _ (((c.𝒜 k).V x).comap (B.residualCharacterCombination k t)) (by
    rintro _ ⟨j, rfl⟩ z hz
    show B.residualCharacterCombination k t ((B.TaylorWilesOperatorMatrix k j).map (groupRingCharacterToField c.E t) *ᵥ z) ∈ (c.𝒜 k).V x
    rw [B.characterCombination_taylorWilesOperatorMatrix_mulVec k t j z]
    exact levelOperator_mem_constituent₃ k t j x hz) hy
lemma e_idem (k : c.κ) (t : DiamondGroup c.l d.q d.N) :
    (B.eQ k).map (groupRingCharacterToField c.E t) * (B.eQ k).map (groupRingCharacterToField c.E t) = (B.eQ k).map (groupRingCharacterToField c.E t) := by
  rw [← Matrix.map_mul, (B.h2 k).2.2.1]
lemma e_range (k : c.κ) (t : DiamondGroup c.l d.q d.N) {z : Fin (B.DA k) → Ql c.l}
    (hz : z ∈ LinearMap.range (Matrix.toLin' ((B.CQ k).map (groupRingCharacterToField c.E t)))) :
    (B.eQ k).map (groupRingCharacterToField c.E t) *ᵥ z = z := by
  obtain ⟨u, rfl⟩ := hz
  rw [Matrix.toLin'_apply, Matrix.mulVec_mulVec, ← Matrix.map_mul, B.e_C]
lemma localisedPiece_le_range₂ (k : c.κ) (t : DiamondGroup c.l d.q d.N) (x : (c.𝒜 k).X) :
    B.ResidualCharacterEigenPiece k t x ≤ LinearMap.range (Matrix.toLin' ((B.CQ k).map (groupRingCharacterToField c.E t))) := by
  intro z hz
  refine ⟨(B.RQ k).map (groupRingCharacterToField c.E t) *ᵥ z, ?_⟩
  rw [Matrix.toLin'_apply, Matrix.mulVec_mulVec, ← Matrix.map_mul, (B.h2 k).2.1]
  exact (B.mem_localisedPiece_iff₂.1 hz).1
theorem top_pieces (k : c.κ) (t : DiamondGroup c.l d.q d.N) : ∃ s : Finset (c.𝒜 k).X,
    LinearMap.range (Matrix.toLin' ((B.CQ k).map (groupRingCharacterToField c.E t))) ≤ ⨆ x ∈ s, B.ResidualCharacterEigenPiece k t x := by
  have hfg : (d.ResidualBaseChangedLevelForms k (Ql c.l) (groupRingCharacterToField c.E t)).FG := by
    rw [← B.range_characterCombination_eq₂, LinearMap.range_eq_map]
    exact (Module.Finite.fg_top (R := Ql c.l) (M := Fin (B.DA k) → Ql c.l)).map _
  have hS : d.ResidualBaseChangedLevelForms k (Ql c.l) (groupRingCharacterToField c.E t) ≤ ⨆ x, (c.𝒜 k).V x ⊓ d.ResidualBaseChangedLevelForms k (Ql c.l) (groupRingCharacterToField c.E t) := by
    rw [Sq_eq]
    exact (c.𝒜 k).span _ _ _ (d.q2_adm (groupRingCharacterToField c.E t))
  obtain ⟨s, hs⟩ := exists_finset_le _ hfg _ hS
  refine ⟨s, fun z hz => ?_⟩
  have hez := B.e_range k t hz
  have h1 : B.residualCharacterCombination k t z ∈ ⨆ x ∈ s, (c.𝒜 k).V x ⊓ d.ResidualBaseChangedLevelForms k (Ql c.l) (groupRingCharacterToField c.E t) :=
    hs (by rw [← B.range_characterCombination_eq₂]; exact ⟨z, rfl⟩)
  rw [Submodule.mem_iSup_finset_iff_exists_sum] at h1
  obtain ⟨μ, hμ⟩ := h1
  have hz' : ∀ x, ∃ y, B.residualCharacterCombination k t y = μ x := fun x => by
    have h2 : (μ x : c.Γ → c.ι → Ql c.l) ∈ d.ResidualBaseChangedLevelForms k (Ql c.l) (groupRingCharacterToField c.E t) := (μ x).2.2
    have h3 : (μ x : c.Γ → c.ι → Ql c.l) ∈ LinearMap.range (B.residualCharacterCombination k t) := by
      rw [B.range_characterCombination_eq₂]; exact h2
    exact h3
  choose y hy using hz'
  have e1 : z = ∑ x ∈ s, y x := B.characterCombination_injective₂ k t (by rw [map_sum]; simp only [hy]; exact hμ.symm)
  have e2 : z = ∑ x ∈ s, (B.eQ k).map (groupRingCharacterToField c.E t) *ᵥ y x := by
    rw [← Matrix.mulVec_sum, ← e1, hez]
  rw [e2]
  refine Submodule.sum_mem _ fun x hx => ?_
  refine Submodule.mem_iSup_of_mem x (Submodule.mem_iSup_of_mem hx (B.mem_localisedPiece_iff₂.2 ⟨?_, ?_⟩))
  · rw [Matrix.mulVec_mulVec, B.e_idem]
  · exact B.adj_V k t x (B.h2 k).2.2.2 _ (by rw [hy]; exact (μ x).2.1)
def sS (k : c.κ) (t : DiamondGroup c.l d.q d.N) : Finset (c.𝒜 k).X := Classical.choose (B.top_pieces k t)
lemma range_le_biSup_localisedPiece₂ (k : c.κ) (t : DiamondGroup c.l d.q d.N) :
    LinearMap.range (Matrix.toLin' ((B.CQ k).map (groupRingCharacterToField c.E t))) ≤ ⨆ x ∈ B.sS k t, B.ResidualCharacterEigenPiece k t x :=
  Classical.choose_spec (B.top_pieces k t)
def TaylorWilesModulePoints (k : c.κ) : Type :=
  {p : DiamondGroup c.l d.q d.N × (c.𝒜 k).X // p.2 ∈ B.sS k p.1 ∧ B.ResidualCharacterEigenPiece k p.1 p.2 ≠ ⊥}
instance (k : c.κ) : Finite (B.TaylorWilesModulePoints k) :=
  Finite.of_injective (β := Σ t : DiamondGroup c.l d.q d.N, {x // x ∈ B.sS k t})
    (fun p => ⟨p.1.1, ⟨p.1.2, p.2.1⟩⟩) (by
      rintro ⟨⟨t, x⟩, h⟩ ⟨⟨t', x'⟩, h'⟩ e
      simp only [Sigma.mk.injEq] at e
      obtain ⟨rfl, e⟩ := e
      have := eq_of_heq e
      simp only [Subtype.mk.injEq] at this
      subst this
      rfl)
lemma range_le_iSup_taylorWilesModulePoints (k : c.κ) (t : DiamondGroup c.l d.q d.N) :
    LinearMap.range (Matrix.toLin' ((B.CQ k).map (groupRingCharacterToField c.E t))) ≤
      ⨆ p : {p : B.TaylorWilesModulePoints k // p.1.1 = t}, B.ResidualCharacterEigenPiece k p.1.1.1 p.1.1.2 := by
  refine (B.range_le_biSup_localisedPiece₂ k t).trans (iSup₂_le fun x hx => ?_)
  by_cases h : B.ResidualCharacterEigenPiece k t x = ⊥
  · rw [h]; exact bot_le
  · exact le_iSup (fun p : {p : B.TaylorWilesModulePoints k // p.1.1 = t} => B.ResidualCharacterEigenPiece k p.1.1.1 p.1.1.2) ⟨⟨(t, x), hx, h⟩, rfl⟩
end Lat
end
end LR.ResidualHeckeModules.ResidualTaylorWilesLattices
end
section
open scoped Matrix Classical NumberField TensorProduct
open IsDedekindDomain IsLocalRing CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing
namespace LR.ResidualHeckeModules.ResidualTaylorWilesLattices
open _root_.TameTaylorWilesSystems _root_.TameTaylorWilesSystems.TaylorWilesLevels _root_.TameTaylorWilesSystems.TaylorWilesLevels.CharacterDecomposition₂
noncomputable section
namespace Lat
open _root_.TameTaylorWilesSystems.TaylorWilesLevels.CharacterDecomposition₂.Lat
variable {c : Ctx} {d : ResidualTaylorWilesLevelData c} (B : Lat d)
lemma basisComb_mem_forms (k : c.κ) (t : DiamondGroup c.l d.q d.N) (z : Fin (B.DA k) → Ql c.l) :
    B.residualCharacterCombination k t z ∈ c.D.S c.Δ (fun g => (c.τ k g).map (↑)) d.TaylorWilesPlaceSet d.bQ (fun v j y => groupRingCharacterToField c.E t (d.χA v j y)) := by
  rw [← Sq_eq, ← B.range_characterCombination_eq₂]; exact ⟨z, rfl⟩
variable {B} {k : c.κ} {t : DiamondGroup c.l d.q d.N} {x : (c.𝒜 k).X} {z : Fin (B.DA k) → Ql c.l}
lemma characterCombination_mem_of_mem_localisedPiece₂ (hz : z ∈ B.ResidualCharacterEigenPiece k t x) : B.residualCharacterCombination k t z ∈ (c.𝒜 k).V x ⊓
    c.D.S c.Δ (fun g => (c.τ k g).map (↑)) d.TaylorWilesPlaceSet d.bQ (fun v j y => groupRingCharacterToField c.E t (d.χA v j y)) :=
  ⟨(B.mem_localisedPiece_iff₂.1 hz).2, B.basisComb_mem_forms k t z⟩
lemma T_eig (hz : z ∈ B.ResidualCharacterEigenPiece k t x) (j : d.JT) :
    (B.TaylorWilesOperatorMatrix k (.inl j)).map (groupRingCharacterToField c.E t) *ᵥ z = c.μ0 k x j.1 • z := by
  apply B.characterCombination_injective₂ k t
  rw [B.characterCombination_taylorWilesOperatorMatrix_mulVec, map_smul]
  exact CgE.eig c.D (c.𝒜 k) (d.q2_adm _) x j.1.2.1 j.2 j.1.2.2.1 (c.unif_spec _) j.1.2.2.2 (characterCombination_mem_of_mem_localisedPiece₂ hz)
lemma close_T (hz : z ∈ B.ResidualCharacterEigenPiece k t x) (h0 : z ≠ 0) (j : d.JT) :
    ‖c.μ0 k x j.1 - (c.a0 j.1 : Ql c.l)‖ < 1 :=
  B.eig_close k t z (B.mem_localisedPiece_iff₂.1 hz).1 h0 (.inl j) _ (T_eig hz j)
theorem congruent_of_mem_localisedPiece₂ (hz : z ∈ B.ResidualCharacterEigenPiece k t x) (h0 : z ≠ 0) : HasSameResidualTraces c.L c.ρb ((c.𝒜 k).r x) :=
  c.cg_of_close _ ((c.𝒜 k).cont x) d.TaylorWilesPlaceSet fun w P φ hw hP hap hφ =>
    c.res_trace_of_close _ ⟨(w, P, φ), hw, hP, hφ⟩ (close_T hz h0 ⟨⟨(w, P, φ), hw, hP, hφ⟩, hap⟩)
variable (B) in
theorem common (hne : B.ResidualCharacterEigenPiece k t x ≠ ⊥) : ∃ z ∈ B.ResidualCharacterEigenPiece k t x, z ≠ 0 ∧
    ∀ i, ∃ μ : Ql c.l, (B.TaylorWilesOperatorMatrix k (.inr i)).map (groupRingCharacterToField c.E t) *ᵥ z = μ • z := by
  have st : ∀ i : Fin d.q, ∀ z ∈ B.ResidualCharacterEigenPiece k t x,
      Matrix.toLin' ((B.TaylorWilesOperatorMatrix k (.inr i)).map (groupRingCharacterToField c.E t)) z ∈ B.ResidualCharacterEigenPiece k t x := by
    intro i z hz
    obtain ⟨h1, h2⟩ := B.mem_localisedPiece_iff₂.1 hz
    rw [Matrix.toLin'_apply]
    refine B.mem_localisedPiece_iff₂.2 ⟨?_, ?_⟩
    · rw [Matrix.mulVec_mulVec, ← Matrix.map_mul, B.e_comm, Matrix.map_mul, ← Matrix.mulVec_mulVec, h1]
    · rw [B.characterCombination_taylorWilesOperatorMatrix_mulVec]; exact levelOperator_mem_constituent₃ k t _ x h2
  let fo : Fin d.q → Module.End (Ql c.l) (B.ResidualCharacterEigenPiece k t x) := fun i => (Matrix.toLin' _).restrict (st i)
  have hc : ∀ i i', Commute (fo i) (fo i') := fun i i' => by
    refine LinearMap.ext fun v => Subtype.ext ?_
    show Matrix.toLin' ((B.TaylorWilesOperatorMatrix k (.inr i)).map (groupRingCharacterToField c.E t)) (Matrix.toLin' ((B.TaylorWilesOperatorMatrix k (.inr i')).map (groupRingCharacterToField c.E t)) v.1) =
      Matrix.toLin' ((B.TaylorWilesOperatorMatrix k (.inr i')).map (groupRingCharacterToField c.E t)) (Matrix.toLin' ((B.TaylorWilesOperatorMatrix k (.inr i)).map (groupRingCharacterToField c.E t)) v.1)
    simp only [Matrix.toLin'_apply, Matrix.mulVec_mulVec, ← Matrix.map_mul, B.taylorWilesOperatorMatrix_comm k (.inr i) (.inr i')]
  have : Nontrivial (B.ResidualCharacterEigenPiece k t x) := Submodule.nontrivial_iff_ne_bot.2 hne
  obtain ⟨v, hv0, hv⟩ := c.commonEig (Ql c.l) (B.ResidualCharacterEigenPiece k t x) (Fin d.q) fo hc inferInstance
  refine ⟨v, v.2, fun e => hv0 (Subtype.ext e), fun i => ?_⟩
  obtain ⟨s, hs⟩ := hv i
  refine ⟨s, ?_⟩
  have := congrArg Subtype.val hs
  rw [← Matrix.toLin'_apply]
  exact this
lemma iso_generic_conj₂ (X : GL (Fin c.a) (Ol c.l)) (r : Rep c.a (Ol c.l)) :
    AutomorphyLiftingStatement.Iso (Gal c.L) (gen (cj X r)) (gen r) := Ctx.generic_conj_iso _ _ _
theorem unramified_of_mem_localisedPiece₂ (hz : z ∈ B.ResidualCharacterEigenPiece k t x) (h0 : z ≠ 0) {P : Ideal Zb} (hP : P.IsMaximal)
    (hO : PolarisedDeformation.GreenbergWilesCohomology.Out c.F c.T P) (hS : ∀ i, ¬ Same c.F (d.Q.P i) P) : Unram c.L P ((c.𝒜 k).r x) := by
  by_cases hs : loc c.F P ≤ Gal c.L
  · obtain ⟨w, hw, hgd, hap⟩ := (d.galQ c.l c.a c.E c.F c.L c.T c.ρb d.q d.N d.Q c.res d.ok).2 P hP hO hS hs
    have hap' : ∀ w' ∈ d.TaylorWilesPlaceSet, Apart c.F w w' := fun w' h => by
      obtain ⟨i, rfl⟩ := d.mem_taylorWilesPlaceSet_iff.1 h
      exact hap i _ (d.taylorWilesPlace_under_prime₂ i)
    refine ((c.𝒜 k).sph x w P hgd hw ?_).1
    refine (Submodule.ne_bot_iff _).2 ⟨_, ⟨(characterCombination_mem_of_mem_localisedPiece₂ hz).1, ?_⟩, fun e => h0 (B.characterCombination_injective₂ k t (by rw [e, map_zero]))⟩
    exact CgE.S_le_Iso' c.D (c.𝒜 k) (d.q2_adm _) hgd hap' (characterCombination_mem_of_mem_localisedPiece₂ hz).2
  · exact (c.𝒜 k).inert x P hP hO hs
theorem piece (hTW : ResidualTaylorWilesLevelData.TaylorWilesForPiece c d) {τ : Fin d.q → G}
    (hτ : ∀ i, τ i ∈ Ine (d.Q.P i) ⊓ Gal c.L ∧ d.ℓ (d.w i) (rc (d.w i) (d.Q.P i) (τ i)) = 1)
    (hne : B.ResidualCharacterEigenPiece k t x ≠ ⊥) (X : GL (Fin c.a) (Ol c.l)) (hX : cj X ((c.𝒜 k).r x) ∈ Lifts (Gal c.L) c.ρb) :
    PolarisedDeformation.GPt c.F c.L c.T c.ρb d.Q.P (cj X ((c.𝒜 k).r x)) ∧ (∀ P ∈ c.T, c.S k P (cj X ((c.𝒜 k).r x))) ∧
    ∀ i, PolarisedDeformation.IsTaylorWilesConditionIntegral c.L (d.Q.P i) (d.Q.φ i) (d.Q.α i : Ql c.l) (cj X ((c.𝒜 k).r x)) (τ i) (groupRingCharacterToField c.E t (d.cyclicFactorGenerator i)) := by
  obtain ⟨z, hz, h0, hV⟩ := B.common hne
  have hf0 : B.residualCharacterCombination k t z ≠ 0 := fun e => h0 (B.characterCombination_injective₂ k t (by rw [e, map_zero]))
  refine ⟨⟨hX, fun s hs hsL g hg => ?_, fun P hP hO hS g hg => ?_⟩, fun P hP => ?_, fun i => ?_⟩
  · show _ * (gen (cj X _) _).val.trace = (gen (cj X _) _).val.trace
    rw [trace_generic_conj, trace_generic_conj]
    exact (c.𝒜 k).pol x s hs hsL g hg
  · have := unramified_of_mem_localisedPiece₂ hz h0 hP hO hS g hg
    simp [cj, this]
  · exact c.hS k x d.TaylorWilesPlaceSet d.bQ _ (d.q2_adm (groupRingCharacterToField c.E t))
      ((Submodule.ne_bot_iff _).2 ⟨_, characterCombination_mem_of_mem_localisedPiece₂ hz, hf0⟩) _ hX (iso_generic_conj₂ X _) P hP
  · refine hTW τ hτ k x (groupRingCharacterToField c.E t) (B.residualCharacterCombination k t z) (groupRingCharacterToField_comp_algebraMap c.E t) hf0 ?_ (fun j => close_T hz h0 j) ?_ _ hX
      (iso_generic_conj₂ X _) i
    · refine ⟨(characterCombination_mem_of_mem_localisedPiece₂ hz).1, ?_⟩
      show _ ∈ d.ResidualBaseChangedLevelForms k (Ql c.l) (groupRingCharacterToField c.E t)
      rw [← B.range_characterCombination_eq₂]; exact ⟨z, rfl⟩
    · intro i
      obtain ⟨μ, hμ⟩ := hV i
      refine ⟨μ, B.eig_close k t z (B.mem_localisedPiece_iff₂.1 hz).1 h0 (.inr i) μ hμ, 1, ?_⟩
      rw [pow_one, LinearMap.sub_apply, LinearMap.smul_apply, Module.End.one_apply, sub_eq_zero]
      have h1 := B.characterCombination_taylorWilesOperatorMatrix_mulVec k t (.inr i) z
      rw [hμ, map_smul] at h1
      exact h1.symm
end Lat
end
end LR.ResidualHeckeModules.ResidualTaylorWilesLattices
end
end AutomorphyLifting.E
end
