import Gln.Functoriality.SmallRank.HeckeAlgebras.TaylorWilesSystems.CharactersSeparatePoints
import Gln.Functoriality.SmallRank.HeckeAlgebras.TaylorWilesSystems.ResidualFormsOperators
section

open scoped Matrix Classical NumberField TensorProduct
open IsDedekindDomain IsLocalRing CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing

namespace TameTaylorWilesSystems.TaylorWilesLevels.CharacterDecomposition₂
noncomputable section

lemma prim {l : ℕ} [Fact l.Prime] {n : ℕ} (v : Fin n → Ql l) (h : v ≠ 0) :
    ∃ (s : Ql l) (vO : Fin n → Ol l), s ≠ 0 ∧ (∀ i, (vO i : Ql l) = s * v i) ∧
      ∃ i, residue (Ol l) (vO i) ≠ 0 := by
  obtain ⟨i1, hi1⟩ : ∃ i, v i ≠ 0 := by
    by_contra hn; push Not at hn; exact h (funext hn)
  obtain ⟨i0, -, hm⟩ := Finset.exists_max_image Finset.univ (fun i => ‖v i‖) ⟨i1, Finset.mem_univ _⟩
  have h0 : v i0 ≠ 0 := fun e => hi1 (norm_eq_zero.1 (le_antisymm (by
    have := hm i1 (Finset.mem_univ _); rwa [e, norm_zero] at this) (norm_nonneg _)))
  have hb : ∀ i, ‖(v i0)⁻¹ * v i‖ ≤ 1 := fun i => by
    rw [norm_mul, norm_inv, inv_mul_le_iff₀ (norm_pos_iff.2 h0), mul_one]
    exact hm i (Finset.mem_univ _)
  refine ⟨(v i0)⁻¹, fun i => ⟨(v i0)⁻¹ * v i, mem_padicClosureIntegers_iff_norm_le_one₂.2 (hb i)⟩, inv_ne_zero h0, fun _ => rfl, i0, ?_⟩
  have : (⟨(v i0)⁻¹ * v i0, mem_padicClosureIntegers_iff_norm_le_one₂.2 (hb i0)⟩ : Ol l) = 1 := Subtype.ext (inv_mul_cancel₀ h0)
  show residue (Ol l) (⟨(v i0)⁻¹ * v i0, mem_padicClosureIntegers_iff_norm_le_one₂.2 (hb i0)⟩ : Ol l) ≠ 0
  rw [this, map_one]
  exact one_ne_zero

namespace Lat
variable {c : Ctx} {d : TaylorWilesLevelData₃ c} (B : Lat d)

omit B in
lemma isLocalHom_groupRingReduction : IsLocalHom d.groupRingResidueMap := ⟨fun x hx => by
  by_contra h
  have hm : x ∈ maximalIdeal (PolarisedDeformation.DiamondGroupRing c.E d.q d.N) := (mem_maximalIdeal _).2 h
  have h1 := (d.gr_max x).1 hm
  have h0 : d.groupRingResidueMap x = 0 := by
    show rs c.E (PolarisedDeformation.aug c.E d.q d.N x) = 0
    rw [LocalLiftingRing.coefficientResidue_eq_residue_inclusion, ← map_zero (residue (Ol c.l)), ReducedTraces.res_eq_iff]
    show ‖((PolarisedDeformation.aug c.E d.q d.N x : OE c.E) : Ql c.l) - ((0 : Ol c.l) : Ql c.l)‖ < 1
    simpa using h1
  rw [h0] at hx
  exact not_isUnit_zero hx⟩

omit B in
lemma res_chr' (t : DiamondGroup c.l d.q d.N) (x : PolarisedDeformation.DiamondGroupRing c.E d.q d.N) :
    residue (Ol c.l) (chr c.E t x) = d.groupRingResidueMap x := RingHom.congr_fun (res_chr c.E t) x

theorem eig_close (k : c.κ) (t : DiamondGroup c.l d.q d.N) (z : Fin (B.DA k) → Ql c.l)
    (hz : (B.eQ k).map (groupRingCharacterToField c.E t) *ᵥ z = z) (h0 : z ≠ 0) (j : d.JT ⊕ Fin d.q) (μ : Ql c.l)
    (he : (B.LevelOperatorMatrix k j).map (groupRingCharacterToField c.E t) *ᵥ z = μ • z) : ‖μ - (d.aQ j : Ql c.l)‖ < 1 := by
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
      residue (Ol c.l) ((M.map (chr c.E t) *ᵥ y) i) = (M.map d.groupRingResidueMap *ᵥ fun i => residue (Ol c.l) (y i)) i := by
    intro D D' M y i
    have h1 := RingHom.map_mulVec (residue (Ol c.l)) (M.map (chr c.E t)) y i
    have h2 : (M.map (chr c.E t)).map (residue (Ol c.l)) = M.map d.groupRingResidueMap := by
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
  have hzbv : zb = (B.CQ k).map d.groupRingResidueMap *ᵥ vb := funext fun i => hres _ _ i
  have hvbz : (B.RQ k).map d.groupRingResidueMap *ᵥ zb = vb := by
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
  have hT : ∀ i, (((B.LevelOperatorMatrix k j).map (chr c.E t) *ᵥ zO) i : Ql c.l) = μ * (zO i : Ql c.l) := by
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
  have hTO : (B.LevelOperatorMatrix k j).map (chr c.E t) *ᵥ zO = μO • zO := funext fun i => Subtype.ext (hT i)
  have hTb : (B.LevelOperatorMatrix k j).map d.groupRingResidueMap *ᵥ zb = residue (Ol c.l) μO • zb := by
    funext i
    have := hres (B.LevelOperatorMatrix k j) zO i
    rw [hTO] at this
    rw [← this]
    simp [zb]
  have hli := (B.h1 k (kl c.l) d.groupRingResidueMap).1
  set y := cb (A := kl c.l) (fun i => pf d.groupRingResidueMap (B.bA k i)) zb with hy
  have hy0 : y ≠ 0 := fun e => hzb0 (cb_injective_of_linearIndependent _ hli (by rw [← hy, e, map_zero]))
  have hO : d.BaseChangedLevelOperator (kl c.l) d.groupRingResidueMap j y = residue (Ol c.l) μO • y := by
    rw [hy, ← B.levelOperatorMatrix_map_mulVec, hTb, map_smul]
  have hL : y ∈ Loc (maximalIdeal (kl c.l)) (d.OpQ (kl c.l) (d.groupRingResidueMap.comp d.alg) fun v j y => d.groupRingResidueMap (d.χA v j y))
      (fun j => d.groupRingResidueMap (d.alg (d.aQ j)))
      (d.TaylorWilesLevelForms k (kl c.l) (d.groupRingResidueMap.comp d.alg) fun v j y => d.groupRingResidueMap (d.χA v j y)) := by
    rw [B.h3 k (kl c.l) d.groupRingResidueMap (cl_field _) isLocalHom_groupRingReduction]
    exact ⟨zb, ⟨vb, by rw [Matrix.toLin'_apply, hzbv]⟩, rfl⟩
  obtain ⟨-, hn⟩ := (loc_field _ _ _ _).1 hL
  obtain ⟨n, hn⟩ := hn j
  have h2 := ResidualOperators₂.pow_eig _ (d.groupRingResidueMap (d.alg (d.aQ j))) _ hO n
  have h3 : (residue (Ol c.l) μO - d.groupRingResidueMap (d.alg (d.aQ j))) ^ n • y = 0 := h2.symm.trans hn
  have h4 : residue (Ol c.l) μO = d.groupRingResidueMap (d.alg (d.aQ j)) := by
    rcases smul_eq_zero.1 h3 with h | h
    · exact sub_eq_zero.1 (by first | exact pow_eq_zero h | exact eq_zero_of_pow_eq_zero h)
    · exact absurd h hy0
  have h5 : d.groupRingResidueMap (d.alg (d.aQ j)) = residue (Ol c.l) (coefficientRingInclusion₂ c.E (d.aQ j)) := by
    show rs c.E (PolarisedDeformation.aug c.E d.q d.N (algebraMap _ _ (d.aQ j))) = _
    rw [AlgHom.commutes]; rfl
  rw [h5, ReducedTraces.res_eq_iff] at h4
  exact h4

end Lat
end
end TameTaylorWilesSystems.TaylorWilesLevels.CharacterDecomposition₂
end
section

open scoped Matrix Classical NumberField TensorProduct
open IsDedekindDomain IsLocalRing CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing

namespace TameTaylorWilesSystems.TaylorWilesLevels.CharacterDecomposition₂
noncomputable section

lemma adjoin_stable {A K : Type} [CommRing A] [Field K] {n : ℕ} (φ : A →+* K)
    (S : Set (Matrix (Fin n) (Fin n) A)) (W : Submodule K (Fin n → K))
    (hS : ∀ y ∈ S, ∀ z ∈ W, y.map φ *ᵥ z ∈ W) {y : Matrix (Fin n) (Fin n) A}
    (hy : y ∈ Algebra.adjoin A S) : ∀ z ∈ W, y.map φ *ᵥ z ∈ W := by
  refine Algebra.adjoin_induction (p := fun y _ => ∀ z ∈ W, y.map φ *ᵥ z ∈ W) hS ?_ ?_ ?_ hy
  · intro r z hz
    have e : (algebraMap A (Matrix (Fin n) (Fin n) A) r).map φ = φ r • (1 : Matrix (Fin n) (Fin n) K) := by
      ext a b
      rw [Matrix.map_apply, Matrix.algebraMap_matrix_apply, Matrix.smul_apply, Matrix.one_apply]
      split_ifs <;> simp
    rw [e, Matrix.smul_mulVec, Matrix.one_mulVec]
    exact W.smul_mem _ hz
  · intro a b _ _ ha hb z hz
    rw [Matrix.map_add _ (map_add _), Matrix.add_mulVec]
    exact W.add_mem (ha z hz) (hb z hz)
  · intro a b _ _ ha hb z hz
    rw [Matrix.map_mul, ← Matrix.mulVec_mulVec]
    exact ha _ (hb z hz)

namespace Lat
variable {c : Ctx} {d : TaylorWilesLevelData₃ c} (B : Lat d)

abbrev coordinatesAtCharacter (k : c.κ) (t : DiamondGroup c.l d.q d.N) : (Fin (B.DA k) → Ql c.l) →ₗ[Ql c.l] (c.Γ → c.ι → Ql c.l) :=
  cb fun i => pf (groupRingCharacterToField c.E t) (B.bA k i)

lemma basisCombination_injective (k : c.κ) (t : DiamondGroup c.l d.q d.N) : Function.Injective (B.coordinatesAtCharacter k t) :=
  cb_injective_of_linearIndependent _ (B.h1 k _ _).1

lemma range_basisCombination₂ (k : c.κ) (t : DiamondGroup c.l d.q d.N) :
    LinearMap.range (B.coordinatesAtCharacter k t) = d.BaseChangedLevelForms k (Ql c.l) (groupRingCharacterToField c.E t) :=
  (range_basisCombination _).trans (B.h1 k _ _).2

lemma basisCombination_levelOperatorMatrix (k : c.κ) (t : DiamondGroup c.l d.q d.N) (j : d.JT ⊕ Fin d.q) (z : Fin (B.DA k) → Ql c.l) :
    B.coordinatesAtCharacter k t ((B.LevelOperatorMatrix k j).map (groupRingCharacterToField c.E t) *ᵥ z) = d.BaseChangedLevelOperator (Ql c.l) (groupRingCharacterToField c.E t) j (B.coordinatesAtCharacter k t z) :=
  B.levelOperatorMatrix_map_mulVec k j _ z

omit B in
lemma Sq_eq (k : c.κ) (t : DiamondGroup c.l d.q d.N) : d.BaseChangedLevelForms k (Ql c.l) (groupRingCharacterToField c.E t) =
    c.D.S c.Δ (fun g => (c.τ k g).map (↑)) d.TaylorWilesPlaces₄ d.bQ (fun v j y => groupRingCharacterToField c.E t (d.χA v j y)) := by
  rw [TaylorWilesLevelData₃.BaseChangedLevelForms, TaylorWilesLevelData₃.TaylorWilesLevelForms, show (groupRingCharacterToField c.E t).comp d.alg = io c.E from groupRingCharacterToField_comp_algebraMap c.E t]
  rfl

omit B in
lemma levelOperator_mem_constituent (k : c.κ) (t : DiamondGroup c.l d.q d.N) (j : d.JT ⊕ Fin d.q) (x : (c.𝒜 k).X) {f : c.Γ → c.ι → Ql c.l}
    (hf : f ∈ (c.𝒜 k).V x) : d.BaseChangedLevelOperator (Ql c.l) (groupRingCharacterToField c.E t) j f ∈ (c.𝒜 k).V x := by
  rcases j with j | i
  · have : Finite (Kx j.1.1.1 c.a ⧸ cap (Kx j.1.1.1 c.a) (Kx j.1.1.1 c.a) (diagonalPowerOnSet (c.unif j.1.1.1) (firstS c.a 1))) :=
      (c.finIdx c.L j.1.1.1 c.a (fun _ => 0) (fun _ => 0) (diagonalPowerOnSet (c.unif j.1.1.1) (firstS c.a 1))).1
    exact HeckeOperatorCongruence.tr_sub c.D j.1.1.1 ((c.𝒜 k).V x) (fun h f hf => (c.𝒜 k).stab x j.1.1.1 j.1.2.1 h f hf)
      (Kx j.1.1.1 c.a) 1 (diagonalPowerOnSet (c.unif j.1.1.1) (firstS c.a 1)) hf
  · rw [TaylorWilesLevelData₃.BaseChangedLevelOperator, d.levelOperator_inr, TaylorWilesLevelData₃.Vop, LinearMap.sum_apply]
    refine Submodule.sum_mem _ fun m _ => ?_
    rw [LinearMap.smul_apply]
    refine Submodule.smul_mem _ _ ?_
    have := (c.finIdx c.L (d.w i) c.a (d.bQ (d.w i)) (d.bQ (d.w i)) (diagonalPowerOnSet (d.ϖ (d.w i)) (lastIndices c.a m))).1
    exact HeckeOperatorCongruence.tr_sub c.D (d.w i) ((c.𝒜 k).V x) (fun h f hf => (c.𝒜 k).stab x (d.w i) (d.taylorWilesPlace_good i) h f hf)
      (Par (d.w i) (d.bQ (d.w i))) _ (diagonalPowerOnSet (d.ϖ (d.w i)) (lastIndices c.a m)) hf

def PieceAtCharacter (k : c.κ) (t : DiamondGroup c.l d.q d.N) (x : (c.𝒜 k).X) : Submodule (Ql c.l) (Fin (B.DA k) → Ql c.l) :=
  LinearMap.ker (Matrix.toLin' ((B.eQ k).map (groupRingCharacterToField c.E t)) - 1) ⊓ ((c.𝒜 k).V x).comap (B.coordinatesAtCharacter k t)

lemma mem_piece₂ {k : c.κ} {t : DiamondGroup c.l d.q d.N} {x : (c.𝒜 k).X} {z : Fin (B.DA k) → Ql c.l} :
    z ∈ B.PieceAtCharacter k t x ↔ (B.eQ k).map (groupRingCharacterToField c.E t) *ᵥ z = z ∧ B.coordinatesAtCharacter k t z ∈ (c.𝒜 k).V x := by
  rw [PieceAtCharacter, Submodule.mem_inf, LinearMap.mem_ker, LinearMap.sub_apply, Matrix.toLin'_apply, Module.End.one_apply,
    sub_eq_zero, Submodule.mem_comap]

lemma adj_V (k : c.κ) (t : DiamondGroup c.l d.q d.N) (x : (c.𝒜 k).X) {y : Matrix (Fin (B.DA k)) (Fin (B.DA k)) (PolarisedDeformation.DiamondGroupRing c.E d.q d.N)}
    (hy : y ∈ Algebra.adjoin (PolarisedDeformation.DiamondGroupRing c.E d.q d.N) (Set.range fun j => mat (B.bA k) (d.OpQ _ d.alg d.χA j))) :
    ∀ z, B.coordinatesAtCharacter k t z ∈ (c.𝒜 k).V x → B.coordinatesAtCharacter k t (y.map (groupRingCharacterToField c.E t) *ᵥ z) ∈ (c.𝒜 k).V x :=
  adjoin_stable (groupRingCharacterToField c.E t) _ (((c.𝒜 k).V x).comap (B.coordinatesAtCharacter k t)) (by
    rintro _ ⟨j, rfl⟩ z hz
    show B.coordinatesAtCharacter k t ((B.LevelOperatorMatrix k j).map (groupRingCharacterToField c.E t) *ᵥ z) ∈ (c.𝒜 k).V x
    rw [B.basisCombination_levelOperatorMatrix k t j z]
    exact levelOperator_mem_constituent k t j x hz) hy

lemma e_idem (k : c.κ) (t : DiamondGroup c.l d.q d.N) :
    (B.eQ k).map (groupRingCharacterToField c.E t) * (B.eQ k).map (groupRingCharacterToField c.E t) = (B.eQ k).map (groupRingCharacterToField c.E t) := by
  rw [← Matrix.map_mul, (B.h2 k).2.2.1]

lemma e_range (k : c.κ) (t : DiamondGroup c.l d.q d.N) {z : Fin (B.DA k) → Ql c.l}
    (hz : z ∈ LinearMap.range (Matrix.toLin' ((B.CQ k).map (groupRingCharacterToField c.E t)))) :
    (B.eQ k).map (groupRingCharacterToField c.E t) *ᵥ z = z := by
  obtain ⟨u, rfl⟩ := hz
  rw [Matrix.toLin'_apply, Matrix.mulVec_mulVec, ← Matrix.map_mul, B.e_C]

lemma piece_le_range (k : c.κ) (t : DiamondGroup c.l d.q d.N) (x : (c.𝒜 k).X) :
    B.PieceAtCharacter k t x ≤ LinearMap.range (Matrix.toLin' ((B.CQ k).map (groupRingCharacterToField c.E t))) := by
  intro z hz
  refine ⟨(B.RQ k).map (groupRingCharacterToField c.E t) *ᵥ z, ?_⟩
  rw [Matrix.toLin'_apply, Matrix.mulVec_mulVec, ← Matrix.map_mul, (B.h2 k).2.1]
  exact (B.mem_piece₂.1 hz).1

theorem top_pieces (k : c.κ) (t : DiamondGroup c.l d.q d.N) : ∃ s : Finset (c.𝒜 k).X,
    LinearMap.range (Matrix.toLin' ((B.CQ k).map (groupRingCharacterToField c.E t))) ≤ ⨆ x ∈ s, B.PieceAtCharacter k t x := by
  have hfg : (d.BaseChangedLevelForms k (Ql c.l) (groupRingCharacterToField c.E t)).FG := by
    rw [← B.range_basisCombination₂, LinearMap.range_eq_map]
    exact (Module.Finite.fg_top (R := Ql c.l) (M := Fin (B.DA k) → Ql c.l)).map _
  have hS : d.BaseChangedLevelForms k (Ql c.l) (groupRingCharacterToField c.E t) ≤ ⨆ x, (c.𝒜 k).V x ⊓ d.BaseChangedLevelForms k (Ql c.l) (groupRingCharacterToField c.E t) := by
    rw [Sq_eq]
    exact (c.𝒜 k).span _ _ _ (d.q2_adm (groupRingCharacterToField c.E t))
  obtain ⟨s, hs⟩ := exists_finset_le _ hfg _ hS
  refine ⟨s, fun z hz => ?_⟩
  have hez := B.e_range k t hz
  have h1 : B.coordinatesAtCharacter k t z ∈ ⨆ x ∈ s, (c.𝒜 k).V x ⊓ d.BaseChangedLevelForms k (Ql c.l) (groupRingCharacterToField c.E t) :=
    hs (by rw [← B.range_basisCombination₂]; exact ⟨z, rfl⟩)
  rw [Submodule.mem_iSup_finset_iff_exists_sum] at h1
  obtain ⟨μ, hμ⟩ := h1
  have hz' : ∀ x, ∃ y, B.coordinatesAtCharacter k t y = μ x := fun x => by
    have h2 : (μ x : c.Γ → c.ι → Ql c.l) ∈ d.BaseChangedLevelForms k (Ql c.l) (groupRingCharacterToField c.E t) := (μ x).2.2
    have h3 : (μ x : c.Γ → c.ι → Ql c.l) ∈ LinearMap.range (B.coordinatesAtCharacter k t) := by
      rw [B.range_basisCombination₂]; exact h2
    exact h3
  choose y hy using hz'
  have e1 : z = ∑ x ∈ s, y x := B.basisCombination_injective k t (by rw [map_sum]; simp only [hy]; exact hμ.symm)
  have e2 : z = ∑ x ∈ s, (B.eQ k).map (groupRingCharacterToField c.E t) *ᵥ y x := by
    rw [← Matrix.mulVec_sum, ← e1, hez]
  rw [e2]
  refine Submodule.sum_mem _ fun x hx => ?_
  refine Submodule.mem_iSup_of_mem x (Submodule.mem_iSup_of_mem hx (B.mem_piece₂.2 ⟨?_, ?_⟩))
  · rw [Matrix.mulVec_mulVec, B.e_idem]
  · exact B.adj_V k t x (B.h2 k).2.2.2 _ (by rw [hy]; exact (μ x).2.1)

def sS (k : c.κ) (t : DiamondGroup c.l d.q d.N) : Finset (c.𝒜 k).X := Classical.choose (B.top_pieces k t)
lemma range_le_iSup_piece (k : c.κ) (t : DiamondGroup c.l d.q d.N) :
    LinearMap.range (Matrix.toLin' ((B.CQ k).map (groupRingCharacterToField c.E t))) ≤ ⨆ x ∈ B.sS k t, B.PieceAtCharacter k t x :=
  Classical.choose_spec (B.top_pieces k t)

def HeckeModulePoints (k : c.κ) : Type :=
  {p : DiamondGroup c.l d.q d.N × (c.𝒜 k).X // p.2 ∈ B.sS k p.1 ∧ B.PieceAtCharacter k p.1 p.2 ≠ ⊥}

instance (k : c.κ) : Finite (B.HeckeModulePoints k) :=
  Finite.of_injective (β := Σ t : DiamondGroup c.l d.q d.N, {x // x ∈ B.sS k t})
    (fun p => ⟨p.1.1, ⟨p.1.2, p.2.1⟩⟩) (by
      rintro ⟨⟨t, x⟩, h⟩ ⟨⟨t', x'⟩, h'⟩ e
      simp only [Sigma.mk.injEq] at e
      obtain ⟨rfl, e⟩ := e
      have := eq_of_heq e
      simp only [Subtype.mk.injEq] at this
      subst this
      rfl)

lemma range_le_iSup_heckeModulePoints (k : c.κ) (t : DiamondGroup c.l d.q d.N) :
    LinearMap.range (Matrix.toLin' ((B.CQ k).map (groupRingCharacterToField c.E t))) ≤
      ⨆ p : {p : B.HeckeModulePoints k // p.1.1 = t}, B.PieceAtCharacter k p.1.1.1 p.1.1.2 := by
  refine (B.range_le_iSup_piece k t).trans (iSup₂_le fun x hx => ?_)
  by_cases h : B.PieceAtCharacter k t x = ⊥
  · rw [h]; exact bot_le
  · exact le_iSup (fun p : {p : B.HeckeModulePoints k // p.1.1 = t} => B.PieceAtCharacter k p.1.1.1 p.1.1.2) ⟨⟨(t, x), hx, h⟩, rfl⟩

end Lat
end
end TameTaylorWilesSystems.TaylorWilesLevels.CharacterDecomposition₂
end
