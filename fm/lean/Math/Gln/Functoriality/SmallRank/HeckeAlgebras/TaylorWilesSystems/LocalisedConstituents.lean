import Gln.Functoriality.SmallRank.HeckeAlgebras.TaylorWilesSystems.LocalisedEigenvalues
import Gln.Functoriality.SmallRank.HeckeAlgebras.TaylorWilesSystems.BaseLevelPolarisedLifts
import Gln.Functoriality.SmallRank.HeckeAlgebras.TaylorWilesSystems.BaseLevelHeckeMatrices
section

open scoped Matrix Classical NumberField TensorProduct
open IsDedekindDomain IsLocalRing CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing

namespace TameTaylorWilesSystems.TaylorWilesLevels.CharacterDecomposition₂
noncomputable section

namespace Lat
variable {c : Ctx} {d : TaylorWilesLevelData₃ c} (B : Lat d)

lemma basisComb_mem_forms (k : c.κ) (t : DiamondGroup c.l d.q d.N) (z : Fin (B.DA k) → Ql c.l) :
    B.coordinatesAtCharacter k t z ∈ c.D.S c.Δ (fun g => (c.τ k g).map (↑)) d.TaylorWilesPlaces₄ d.bQ (fun v j y => groupRingCharacterToField c.E t (d.χA v j y)) := by
  rw [← Sq_eq, ← B.range_basisCombination₂]; exact ⟨z, rfl⟩

variable {B} {k : c.κ} {t : DiamondGroup c.l d.q d.N} {x : (c.𝒜 k).X} {z : Fin (B.DA k) → Ql c.l}

lemma basisCombination_mem_of_mem_piece (hz : z ∈ B.PieceAtCharacter k t x) : B.coordinatesAtCharacter k t z ∈ (c.𝒜 k).V x ⊓
    c.D.S c.Δ (fun g => (c.τ k g).map (↑)) d.TaylorWilesPlaces₄ d.bQ (fun v j y => groupRingCharacterToField c.E t (d.χA v j y)) :=
  ⟨(B.mem_piece₂.1 hz).2, B.basisComb_mem_forms k t z⟩

lemma T_eig (hz : z ∈ B.PieceAtCharacter k t x) (j : d.JT) :
    (B.LevelOperatorMatrix k (.inl j)).map (groupRingCharacterToField c.E t) *ᵥ z = c.μ0 k x j.1 • z := by
  apply B.basisCombination_injective k t
  rw [B.basisCombination_levelOperatorMatrix, map_smul]
  exact SphericalAtGoodPlaces.eig c.D (c.𝒜 k) (d.q2_adm _) x j.1.2.1 j.2 j.1.2.2.1 (c.unif_spec _) j.1.2.2.2 (basisCombination_mem_of_mem_piece hz)

lemma close_T (hz : z ∈ B.PieceAtCharacter k t x) (h0 : z ≠ 0) (j : d.JT) :
    ‖c.μ0 k x j.1 - (c.a0 j.1 : Ql c.l)‖ < 1 :=
  B.eig_close k t z (B.mem_piece₂.1 hz).1 h0 (.inl j) _ (T_eig hz j)

theorem hasSameResidualTraces_of_mem_piece (hz : z ∈ B.PieceAtCharacter k t x) (h0 : z ≠ 0) : HasSameResidualTraces c.L c.ρb ((c.𝒜 k).r x) :=
  c.cg_of_close _ ((c.𝒜 k).cont x) d.TaylorWilesPlaces₄ fun w P φ hw hP hap hφ =>
    c.res_trace_of_close _ ⟨(w, P, φ), hw, hP, hφ⟩ (close_T hz h0 ⟨⟨(w, P, φ), hw, hP, hφ⟩, hap⟩)

variable (B) in
theorem common (hne : B.PieceAtCharacter k t x ≠ ⊥) : ∃ z ∈ B.PieceAtCharacter k t x, z ≠ 0 ∧
    ∀ i, ∃ μ : Ql c.l, (B.LevelOperatorMatrix k (.inr i)).map (groupRingCharacterToField c.E t) *ᵥ z = μ • z := by
  have st : ∀ i : Fin d.q, ∀ z ∈ B.PieceAtCharacter k t x,
      Matrix.toLin' ((B.LevelOperatorMatrix k (.inr i)).map (groupRingCharacterToField c.E t)) z ∈ B.PieceAtCharacter k t x := by
    intro i z hz
    obtain ⟨h1, h2⟩ := B.mem_piece₂.1 hz
    rw [Matrix.toLin'_apply]
    refine B.mem_piece₂.2 ⟨?_, ?_⟩
    · rw [Matrix.mulVec_mulVec, ← Matrix.map_mul, B.e_comm, Matrix.map_mul, ← Matrix.mulVec_mulVec, h1]
    · rw [B.basisCombination_levelOperatorMatrix]; exact levelOperator_mem_constituent k t _ x h2
  let fo : Fin d.q → Module.End (Ql c.l) (B.PieceAtCharacter k t x) := fun i => (Matrix.toLin' _).restrict (st i)
  have hc : ∀ i i', Commute (fo i) (fo i') := fun i i' => by
    refine LinearMap.ext fun v => Subtype.ext ?_
    show Matrix.toLin' ((B.LevelOperatorMatrix k (.inr i)).map (groupRingCharacterToField c.E t)) (Matrix.toLin' ((B.LevelOperatorMatrix k (.inr i')).map (groupRingCharacterToField c.E t)) v.1) =
      Matrix.toLin' ((B.LevelOperatorMatrix k (.inr i')).map (groupRingCharacterToField c.E t)) (Matrix.toLin' ((B.LevelOperatorMatrix k (.inr i)).map (groupRingCharacterToField c.E t)) v.1)
    simp only [Matrix.toLin'_apply, Matrix.mulVec_mulVec, ← Matrix.map_mul, B.levelOperatorMatrix_comm k (.inr i) (.inr i')]
  have : Nontrivial (B.PieceAtCharacter k t x) := Submodule.nontrivial_iff_ne_bot.2 hne
  obtain ⟨v, hv0, hv⟩ := c.commonEig (Ql c.l) (B.PieceAtCharacter k t x) (Fin d.q) fo hc inferInstance
  refine ⟨v, v.2, fun e => hv0 (Subtype.ext e), fun i => ?_⟩
  obtain ⟨s, hs⟩ := hv i
  refine ⟨s, ?_⟩
  have := congrArg Subtype.val hs
  rw [← Matrix.toLin'_apply]
  exact this

lemma generic_conj_iso_galois (X : GL (Fin c.a) (Ol c.l)) (r : Rep c.a (Ol c.l)) :
    AutomorphyLiftingStatement.Iso (Gal c.L) (gen (cj X r)) (gen r) := Ctx.generic_conj_iso _ _ _

theorem unramified_of_mem_piece (hz : z ∈ B.PieceAtCharacter k t x) (h0 : z ≠ 0) {P : Ideal Zb} (hP : P.IsMaximal)
    (hO : PolarisedDeformation.GreenbergWilesCohomology.Out c.F c.T P) (hS : ∀ i, ¬ Same c.F (d.Q.P i) P) : Unram c.L P ((c.𝒜 k).r x) := by
  by_cases hs : loc c.F P ≤ Gal c.L
  · obtain ⟨w, hw, hgd, hap⟩ := (d.galQ c.l c.a c.E c.F c.L c.T c.ρb d.q d.N d.Q c.res d.ok).2 P hP hO hS hs
    have hap' : ∀ w' ∈ d.TaylorWilesPlaces₄, Apart c.F w w' := fun w' h => by
      obtain ⟨i, rfl⟩ := d.mem_taylorWilesPlaces.1 h
      exact hap i _ (d.taylorWilesPlace_liesOver i)
    refine ((c.𝒜 k).sph x w P hgd hw ?_).1
    refine (Submodule.ne_bot_iff _).2 ⟨_, ⟨(basisCombination_mem_of_mem_piece hz).1, ?_⟩, fun e => h0 (B.basisCombination_injective k t (by rw [e, map_zero]))⟩
    exact SphericalAtGoodPlaces.S_le_Iso' c.D (c.𝒜 k) (d.q2_adm _) hgd hap' (basisCombination_mem_of_mem_piece hz).2
  · exact (c.𝒜 k).inert x P hP hO hs

theorem piece (hTW : TaylorWilesLevelData₃.TaylorWilesForPiece c d) {τ : Fin d.q → G}
    (hτ : ∀ i, τ i ∈ Ine (d.Q.P i) ⊓ Gal c.L ∧ d.ℓ (d.w i) (rc (d.w i) (d.Q.P i) (τ i)) = 1)
    (hne : B.PieceAtCharacter k t x ≠ ⊥) (X : GL (Fin c.a) (Ol c.l)) (hX : cj X ((c.𝒜 k).r x) ∈ Lifts (Gal c.L) c.ρb) :
    PolarisedDeformation.GPt c.F c.L c.T c.ρb d.Q.P (cj X ((c.𝒜 k).r x)) ∧ (∀ P ∈ c.T, c.S k P (cj X ((c.𝒜 k).r x))) ∧
    ∀ i, PolarisedDeformation.IsTaylorWilesConditionIntegral c.L (d.Q.P i) (d.Q.φ i) (d.Q.α i : Ql c.l) (cj X ((c.𝒜 k).r x)) (τ i) (groupRingCharacterToField c.E t (d.groupRingFactorGenerator i)) := by
  obtain ⟨z, hz, h0, hV⟩ := B.common hne
  have hf0 : B.coordinatesAtCharacter k t z ≠ 0 := fun e => h0 (B.basisCombination_injective k t (by rw [e, map_zero]))
  refine ⟨⟨hX, fun s hs hsL g hg => ?_, fun P hP hO hS g hg => ?_⟩, fun P hP => ?_, fun i => ?_⟩
  · show _ * (gen (cj X _) _).val.trace = (gen (cj X _) _).val.trace
    rw [trace_generic_conj, trace_generic_conj]
    exact (c.𝒜 k).pol x s hs hsL g hg
  · have := unramified_of_mem_piece hz h0 hP hO hS g hg
    simp [cj, this]
  · exact c.hS k x d.TaylorWilesPlaces₄ d.bQ _ (d.q2_adm (groupRingCharacterToField c.E t))
      ((Submodule.ne_bot_iff _).2 ⟨_, basisCombination_mem_of_mem_piece hz, hf0⟩) _ hX (generic_conj_iso_galois X _) P hP
  · refine hTW τ hτ k x (groupRingCharacterToField c.E t) (B.coordinatesAtCharacter k t z) (groupRingCharacterToField_comp_algebraMap c.E t) hf0 ?_ (fun j => close_T hz h0 j) ?_ _ hX
      (generic_conj_iso_galois X _) i
    · refine ⟨(basisCombination_mem_of_mem_piece hz).1, ?_⟩
      show _ ∈ d.BaseChangedLevelForms k (Ql c.l) (groupRingCharacterToField c.E t)
      rw [← B.range_basisCombination₂]; exact ⟨z, rfl⟩
    · intro i
      obtain ⟨μ, hμ⟩ := hV i
      refine ⟨μ, B.eig_close k t z (B.mem_piece₂.1 hz).1 h0 (.inr i) μ hμ, 1, ?_⟩
      rw [pow_one, LinearMap.sub_apply, LinearMap.smul_apply, Module.End.one_apply, sub_eq_zero]
      have h1 := B.basisCombination_levelOperatorMatrix k t (.inr i) z
      rw [hμ, map_smul] at h1
      exact h1.symm

end Lat
end
end TameTaylorWilesSystems.TaylorWilesLevels.CharacterDecomposition₂
end
section

open scoped Matrix Classical NumberField TensorProduct
open IsDedekindDomain IsLocalRing CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing

namespace TameTaylorWilesSystems.TaylorWilesLevels.CharacterDecomposition₂
noncomputable section

section dense
variable {c : Ctx} (d : TaylorWilesLevelData₃ c)

def GeometricFrobeniusAwayLevel : Set G := {g | ∃ j : d.JT, g = j.1.1.2.2⁻¹}

lemma Dn_sub : GeometricFrobeniusAwayLevel d ⊆ Gal c.L := by
  rintro _ ⟨j, rfl⟩; exact inv_mem (c.frob_gal j.1)

theorem Dn_dense : (Gal c.L : Set G) ⊆ closure (GeometricFrobeniusAwayLevel d) := by
  choose pw hpw hpm using fun w' : Pl c.L => ReducedTraces.exists_prime_mem w'
  exact c.splitDense c.F c.L c.T (d.TaylorWilesPlaces₄.image pw) (closure (GeometricFrobeniusAwayLevel d)) c.res.cm isClosed_closure
    fun w P φ hw hP hB hφ => subset_closure ⟨⟨⟨(w, P, φ), hw, hP, hφ⟩, fun w' hw' =>
      ReducedTraces.apart_of (hpm w') fun hmem =>
        hB (pw w') (Finset.mem_image_of_mem _ hw') (hpw w') ((ReducedTraces.natCast_mem_iff_of_over hP _).2 hmem)⟩, rfl⟩
end dense

lemma heckeMatrix_eq_of_frobenius_eq {c : Ctx} (k : c.κ) (j j' : c.J0) (h : j.1.2.2 = j'.1.2.2) : c.LocalisedHeckeMatrix₂ k j = c.LocalisedHeckeMatrix₂ k j' := by
  have hz : ∀ z ∈ ⨆ x : c.X0 k, c.BaseLevelPieceCoords k x.1,
      (c.T0 k j).map (io c.E) *ᵥ z = (c.T0 k j').map (io c.E) *ᵥ z := by
    intro z hz
    refine Submodule.iSup_induction (fun x : c.X0 k => c.BaseLevelPieceCoords k x.1)
      (motive := fun z => (c.T0 k j).map (io c.E) *ᵥ z = (c.T0 k j').map (io c.E) *ᵥ z) hz ?_ ?_ ?_
    · intro x z hz
      rw [c.mulVec_eq_smul_of_mem_baseLevelPieceCoords k x.1 z hz j, c.mulVec_eq_smul_of_mem_baseLevelPieceCoords k x.1 z hz j', Ctx.μ0, Ctx.μ0, h]
    · simp
    · intro a b ha hb; rw [Matrix.mulVec_add, Matrix.mulVec_add, ha, hb]
  have hC : (c.T0 k j * c.C0' k).map (io c.E) = (c.T0 k j' * c.C0' k).map (io c.E) := by
    apply Matrix.toLin'.injective
    refine LinearMap.ext fun v => ?_
    simp only [Matrix.toLin'_apply, Matrix.map_mul, ← Matrix.mulVec_mulVec]
    refine hz _ (c.range_le_iSup_baseLevelPieceCoords k ?_)
    rw [c.range_baseChange_inclusion]
    exact ⟨v, by rw [Matrix.toLin'_apply]⟩
  have hC' : c.T0 k j * c.C0' k = c.T0 k j' * c.C0' k :=
    Matrix.map_injective Subtype.val_injective hC
  rw [Ctx.LocalisedHeckeMatrix₂, Ctx.LocalisedHeckeMatrix₂, Matrix.mul_assoc, Matrix.mul_assoc, hC']

namespace Lat
variable {c : Ctx} {d : TaylorWilesLevelData₃ c} (B : Lat d)

def HeckeOperatorMatrixAt (k : c.κ) (g : G) : Matrix (Fin (B.DA k)) (Fin (B.DA k)) (PolarisedDeformation.DiamondGroupRing c.E d.q d.N) :=
  if h : ∃ j : d.JT, g = j.1.1.2.2⁻¹ then B.LevelOperatorMatrix k (.inl (Classical.choose h)) else 0

lemma heckeOperatorMatrixAt_of_exists (k : c.κ) {g : G} (h : ∃ j : d.JT, g = j.1.1.2.2⁻¹) :
    B.HeckeOperatorMatrixAt k g = B.LevelOperatorMatrix k (.inl (Classical.choose h)) := dif_pos h

lemma cg_X {k : c.κ} (p : B.HeckeModulePoints k) : HasSameResidualTraces c.L c.ρb ((c.𝒜 k).r p.1.2) := by
  obtain ⟨z, hz, h0, -⟩ := B.common p.2.2
  exact hasSameResidualTraces_of_mem_piece hz h0

def XlQ {k : c.κ} (p : B.HeckeModulePoints k) : GL (Fin c.a) (Ol c.l) :=
  Classical.choose (c.lift_of_cg _ ((c.𝒜 k).cont p.1.2) (B.cg_X p))
lemma conj_mem_lifts_heckeModulePoints {k : c.κ} (p : B.HeckeModulePoints k) : cj (B.XlQ p) ((c.𝒜 k).r p.1.2) ∈ Lifts (Gal c.L) c.ρb :=
  Classical.choose_spec (c.lift_of_cg _ ((c.𝒜 k).cont p.1.2) (B.cg_X p))
def rrQ {k : c.κ} (p : B.HeckeModulePoints k) : Rep c.a (Ol c.l) := cj (B.XlQ p) ((c.𝒜 k).r p.1.2)

theorem hm (k : c.κ) : ∃ (W : B.HeckeModulePoints k → Submodule (Ql c.l) (Ql c.l ⊗[OE c.E] (Fin c.dd → PolarisedDeformation.DiamondGroupRing c.E d.q d.N)))
      (t : G → Module.End (OE c.E) (Fin c.dd → PolarisedDeformation.DiamondGroupRing c.E d.q d.N)), (⨆ x, W x = ⊤) ∧ (∀ x, W x ≠ ⊥) ∧
      (∀ g ∈ Gal c.L, ∀ x, ∀ w ∈ W x, (t g).baseChange (Ql c.l) w = (gen (B.rrQ x) g).val.trace • w) ∧
      (∀ g ∈ GeometricFrobeniusAwayLevel d, t g = t₀m (B.CQ k) (B.RQ k) (B.HeckeOperatorMatrixAt k g)) ∧
      (∀ g ∈ Gal c.L, ∀ n : ℕ, ∃ U ∈ nhds g, ∀ g' ∈ U, g' ∈ Gal c.L → ∀ m, ∃ m',
        t g' m - t g m = ((c.l : OE c.E) ^ n) • m') ∧
      ∀ (x : B.HeckeModulePoints k) (y : PolarisedDeformation.DiamondGroupRing c.E d.q d.N), ∀ w ∈ W x,
        ((y • LinearMap.id : Module.End (OE c.E) (Fin c.dd → PolarisedDeformation.DiamondGroupRing c.E d.q d.N))).baseChange (Ql c.l) w =
          groupRingCharacterToField c.E x.1.1 y • w := by
  refine heckeModule_build c.hmext c.res.fd c.L (B.h2 k).1 (fun p : B.HeckeModulePoints k => p.1.1) (fun p => B.rrQ p)
    (fun p => (B.conj_mem_lifts_heckeModulePoints p).1) (fun p => B.PieceAtCharacter k p.1.1 p.1.2) (fun p => p.2.2) (fun p => B.piece_le_range k _ _)
    (B.range_le_iSup_heckeModulePoints k) (GeometricFrobeniusAwayLevel d) (Dn_sub d) (Dn_dense d) (B.HeckeOperatorMatrixAt k) ?_ ?_
  · rintro g h s
    have h' : ∃ j : d.JT, g = j.1.1.2.2⁻¹ := h
    rw [← Matrix.map_mul, ← Matrix.map_mul, B.heckeOperatorMatrixAt_of_exists k h', B.incl_mul_retract_mul_hecke_mul_incl]
  · rintro g h p z hz
    have h' : ∃ j : d.JT, g = j.1.1.2.2⁻¹ := h
    rw [B.heckeOperatorMatrixAt_of_exists k h', T_eig hz, rrQ, trace_generic_conj, Ctx.μ0, ← Classical.choose_spec h']

lemma t₀_apply (k : c.κ) {g : G} (h : ∃ j : d.JT, g = j.1.1.2.2⁻¹) (m : Fin c.dd → PolarisedDeformation.DiamondGroupRing c.E d.q d.N) :
    t₀m (B.CQ k) (B.RQ k) (B.HeckeOperatorMatrixAt k g) m =
      (B.RQ k * mat (B.bA k) (c.Tw _ (Classical.choose h).1.1.1) * B.CQ k) *ᵥ m := by
  rw [B.heckeOperatorMatrixAt_of_exists k h]; rfl

theorem aug_Dn (k : c.κ) {g : G} (hg : g ∈ GeometricFrobeniusAwayLevel d) (m : Fin c.dd → PolarisedDeformation.DiamondGroupRing c.E d.q d.N) :
    (fun j => PolarisedDeformation.aug c.E d.q d.N (t₀m (B.CQ k) (B.RQ k) (B.HeckeOperatorMatrixAt k g) m j)) =
      c.t0 k g fun j => PolarisedDeformation.aug c.E d.q d.N (m j) := by
  have h : ∃ j : d.JT, g = j.1.1.2.2⁻¹ := hg
  have h' : ∃ j : c.J0, g = j.1.2.2⁻¹ := ⟨(Classical.choose h).1, Classical.choose_spec h⟩
  rw [c.t0_Dn k g h', Ctx.t00, dif_pos h', B.t₀_apply k h, Matrix.toLin'_apply]
  have e : c.LocalisedHeckeMatrix₂ k (Classical.choose h') = c.LocalisedHeckeMatrix₂ k (Classical.choose h).1 :=
    heckeMatrix_eq_of_frobenius_eq k _ _ (inv_injective ((Classical.choose_spec h').symm.trans (Classical.choose_spec h)))
  rw [e, ← B.h4 k]
  funext i
  exact RingHom.map_mulVec (PolarisedDeformation.aug c.E d.q d.N).toRingHom _ m i

theorem cong_Dn (k k' : c.κ) {g : G} (hg : g ∈ GeometricFrobeniusAwayLevel d) (m : Fin c.dd → PolarisedDeformation.DiamondGroupRing c.E d.q d.N) (i : Fin c.dd) :
    t₀m (B.CQ k) (B.RQ k) (B.HeckeOperatorMatrixAt k g) m i - t₀m (B.CQ k') (B.RQ k') (B.HeckeOperatorMatrixAt k' g) m i ∈
      PolarisedDeformation.maximalIdealExtension c.E (PolarisedDeformation.DiamondGroupRing c.E d.q d.N) := by
  have h : ∃ j : d.JT, g = j.1.1.2.2⁻¹ := hg
  rw [B.t₀_apply k h, B.t₀_apply k' h]
  simp only [Matrix.mulVec, dotProduct]
  rw [← Finset.sum_sub_distrib]
  refine Ideal.sum_mem _ fun s _ => ?_
  rw [← sub_mul]
  exact Ideal.mul_mem_right _ _ (B.h5 k k' _ i s)

end Lat
end
end TameTaylorWilesSystems.TaylorWilesLevels.CharacterDecomposition₂
end
section

open scoped Matrix Classical NumberField TensorProduct
open IsDedekindDomain IsLocalRing CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing

namespace TameTaylorWilesSystems.TaylorWilesLevels.CharacterDecomposition₂
noncomputable section

section ext
variable {c : Ctx} {d : TaylorWilesLevelData₃ c}

lemma l_mem : algebraMap (OE c.E) (PolarisedDeformation.DiamondGroupRing c.E d.q d.N) (c.l : OE c.E) ∈ PolarisedDeformation.maximalIdealExtension c.E (PolarisedDeformation.DiamondGroupRing c.E d.q d.N) :=
  Ideal.subset_span ⟨c.l, by simpa using norm_l_lt, rfl⟩

theorem cong_ext (t t' : G → Module.End (OE c.E) (Fin c.dd → PolarisedDeformation.DiamondGroupRing c.E d.q d.N))
    (hD : ∀ g ∈ GeometricFrobeniusAwayLevel d, ∀ m i, t g m i - t' g m i ∈ PolarisedDeformation.maximalIdealExtension c.E (PolarisedDeformation.DiamondGroupRing c.E d.q d.N))
    (h1 : ∀ g ∈ Gal c.L, ∀ n : ℕ, ∃ U ∈ nhds g, ∀ g' ∈ U, g' ∈ Gal c.L → ∀ m, ∃ m',
      t g' m - t g m = ((c.l : OE c.E) ^ n) • m')
    (h2 : ∀ g ∈ Gal c.L, ∀ n : ℕ, ∃ U ∈ nhds g, ∀ g' ∈ U, g' ∈ Gal c.L → ∀ m, ∃ m',
      t' g' m - t' g m = ((c.l : OE c.E) ^ n) • m') {g : G} (hg : g ∈ Gal c.L) (m) (i) :
    t g m i - t' g m i ∈ PolarisedDeformation.maximalIdealExtension c.E (PolarisedDeformation.DiamondGroupRing c.E d.q d.N) := by
  obtain ⟨U, hU, e1⟩ := h1 g hg 1
  obtain ⟨U', hU', e2⟩ := h2 g hg 1
  obtain ⟨g', ⟨hgU, hgU'⟩, hgD⟩ := mem_closure_iff_nhds.1 (Dn_dense d hg) (U ∩ U') (Filter.inter_mem hU hU')
  obtain ⟨m1, f1⟩ := e1 g' hgU (Dn_sub d hgD) m
  obtain ⟨m2, f2⟩ := e2 g' hgU' (Dn_sub d hgD) m
  have g1 := congrFun f1 i
  have g2 := congrFun f2 i
  simp only [Pi.sub_apply, Pi.smul_apply, pow_one] at g1 g2
  have key : t g m i - t' g m i = (t g' m i - t' g' m i) -
      algebraMap (OE c.E) (PolarisedDeformation.DiamondGroupRing c.E d.q d.N) (c.l : OE c.E) * m1 i +
      algebraMap (OE c.E) (PolarisedDeformation.DiamondGroupRing c.E d.q d.N) (c.l : OE c.E) * m2 i := by
    rw [← Algebra.smul_def, ← Algebra.smul_def, ← g1, ← g2]; ring
  rw [key]
  exact add_mem (sub_mem (hD g' hgD m i) (Ideal.mul_mem_right _ _ l_mem)) (Ideal.mul_mem_right _ _ l_mem)

theorem aug_ext (k : c.κ) (t : G → Module.End (OE c.E) (Fin c.dd → PolarisedDeformation.DiamondGroupRing c.E d.q d.N))
    (hD : ∀ g ∈ GeometricFrobeniusAwayLevel d, ∀ m, (fun j => PolarisedDeformation.aug c.E d.q d.N (t g m j)) = c.t0 k g fun j => PolarisedDeformation.aug c.E d.q d.N (m j))
    (h1 : ∀ g ∈ Gal c.L, ∀ n : ℕ, ∃ U ∈ nhds g, ∀ g' ∈ U, g' ∈ Gal c.L → ∀ m, ∃ m',
      t g' m - t g m = ((c.l : OE c.E) ^ n) • m') {g : G} (hg : g ∈ Gal c.L) (m) :
    (fun j => PolarisedDeformation.aug c.E d.q d.N (t g m j)) = c.t0 k g fun j => PolarisedDeformation.aug c.E d.q d.N (m j) := by
  funext i
  set am : Fin c.dd → OE c.E := fun j => PolarisedDeformation.aug c.E d.q d.N (m j) with ham
  have hb : ∀ n : ℕ, ‖((PolarisedDeformation.aug c.E d.q d.N (t g m i) - c.t0 k g am i : OE c.E) : Ql c.l)‖ ≤ ‖(c.l : Ql c.l)‖ ^ n := by
    intro n
    obtain ⟨U, hU, e1⟩ := h1 g hg n
    obtain ⟨U', hU', e2⟩ := c.t0_cont k g hg n
    obtain ⟨g', ⟨hgU, hgU'⟩, hgD⟩ := mem_closure_iff_nhds.1 (Dn_dense d hg) (U ∩ U') (Filter.inter_mem hU hU')
    obtain ⟨m1, f1⟩ := e1 g' hgU (Dn_sub d hgD) m
    obtain ⟨m2, f2⟩ := e2 g' hgU' (Dn_sub d hgD) am
    have g1 := congrFun f1 i
    have g2 := congrFun f2 i
    have g3 := congrFun (hD g' hgD m) i
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at g1 g2 g3
    have g1' := congrArg (PolarisedDeformation.aug c.E d.q d.N) g1
    rw [map_sub, map_smul, smul_eq_mul] at g1'
    have key : PolarisedDeformation.aug c.E d.q d.N (t g m i) - c.t0 k g am i =
        (c.l : OE c.E) ^ n * (m2 i - PolarisedDeformation.aug c.E d.q d.N (m1 i)) := by
      rw [mul_sub, ← g1', ← g2, g3]; ring
    rw [key]
    have e : (((c.l : OE c.E) ^ n * (m2 i - PolarisedDeformation.aug c.E d.q d.N (m1 i)) : OE c.E) : Ql c.l) =
        (c.l : Ql c.l) ^ n * ((m2 i - PolarisedDeformation.aug c.E d.q d.N (m1 i) : OE c.E) : Ql c.l) := by
      push_cast; rfl
    rw [e, norm_mul, norm_pow]
    have h3 : ‖((m2 i - PolarisedDeformation.aug c.E d.q d.N (m1 i) : OE c.E) : Ql c.l)‖ ≤ 1 :=
      mem_padicClosureIntegers_iff_norm_le_one₂.1 (Subring.mem_inf.1 (m2 i - PolarisedDeformation.aug c.E d.q d.N (m1 i)).2).2
    exact mul_le_of_le_one_right (pow_nonneg (norm_nonneg _) _) h3
  have h0 := pow_small norm_l_lt hb (norm_nonneg _)
  have h1' : ((PolarisedDeformation.aug c.E d.q d.N (t g m i) - c.t0 k g am i : OE c.E) : Ql c.l) = 0 :=
    norm_eq_zero.1 (le_antisymm h0 (norm_nonneg _))
  exact sub_eq_zero.1 (Subtype.ext h1')
end ext

theorem heckeModule_of_taylorWilesForPiece {c : Ctx} {d : TaylorWilesLevelData₃ c} (hTW : TaylorWilesLevelData₃.TaylorWilesForPiece c d) (hT : TaylorWilesLevelData₃.TauEx c d) : TaylorWilesLevelData₃.HeckeModulesFromLattice c d := by
  intro hL
  obtain ⟨B⟩ := lat_of hL
  obtain ⟨τ, hτ⟩ := hT
  choose W t htop hne hact hDn hcont hdia using fun k => B.hm k
  let M : ∀ k, PolarisedDeformation.HeckeModule c.E (Gal c.L) c.a (Fin c.dd → PolarisedDeformation.DiamondGroupRing c.E d.q d.N) := fun k =>
    { X := B.HeckeModulePoints k, fin := inferInstance, r := fun p => B.rrQ p, W := W k, top := htop k, ne := hne k,
      t := t k, act := hact k }
  refine ⟨M, τ, fun i => (hτ i).1, fun k x => ?_, fun k g hg m => ?_, fun k k' g hg m j => ?_⟩
  · obtain ⟨h1, h2, h3⟩ := Lat.piece hTW hτ x.2.2 (B.XlQ x) (B.conj_mem_lifts_heckeModulePoints x)
    exact ⟨h1, h2, fun i => ⟨_, h3 i, fun w hw => hdia k x _ w hw⟩⟩
  · exact aug_ext k (t k) (fun g hg m => by rw [hDn k g hg]; exact B.aug_Dn k hg m) (hcont k) hg m
  · exact cong_ext (t k) (t k') (fun g hg m i => by
      rw [hDn k g hg, hDn k' g hg]; exact B.cong_Dn k k' hg m i) (hcont k) (hcont k') hg m j

end
end TameTaylorWilesSystems.TaylorWilesLevels.CharacterDecomposition₂
end
section

open scoped Matrix Classical NumberField Pointwise
open IsDedekindDomain IsLocalRing CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing

namespace TameTaylorWilesSystems.TaylorWilesLevels
noncomputable section

namespace TaylorWilesLevelData₃
variable {c : Ctx} (d : TaylorWilesLevelData₃ c)

lemma q3_ℓ_surj (i : Fin d.q) : ∃ y, Valued.v y = 1 ∧ d.ℓ (d.w i) y = 1 := by
  have hd : c.l ^ d.N ∣ Ideal.absNorm (d.w i).asIdeal - 1 :=
    (pow_dvd_pow _ (by omega)).trans (d.w_norm i)
  have e : d.ℓ (d.w i) = Classical.choose (c.tameLog c.L (d.w i) (c.l ^ d.N)
      (pow_pos (Fact.out : c.l.Prime).pos _) hd) := by
    simp only [ℓ, dif_pos hd]
  have := Classical.choose_spec (c.tameLog c.L (d.w i) (c.l ^ d.N) (pow_pos (Fact.out : c.l.Prime).pos _) hd)
  rw [e]
  exact this.2.2 1

theorem tauEx (c : Ctx) (d : TaylorWilesLevelData₃ c) : TauEx c d := by
  have h : ∀ i, ∃ τ : G, τ ∈ Ine (d.Q.P i) ⊓ Gal c.L ∧ d.ℓ (d.w i) (rc (d.w i) (d.Q.P i) τ) = 1 := by
    intro i
    obtain ⟨y, hy, hl⟩ := d.q3_ℓ_surj i
    have hy0 : y ≠ 0 := fun e => by rw [e, map_zero] at hy; exact zero_ne_one hy
    obtain ⟨g, hg, hr, hI, -⟩ := (c.rc c.L (d.w i) (d.Q.P i) (d.taylorWilesPlace_liesOver i)).2.1 (Units.mk0 y hy0)
    exact ⟨g, ⟨hI hy, hg.2⟩, by rw [hr]; exact hl⟩
  choose τ hτ using h
  exact ⟨τ, hτ⟩

end TaylorWilesLevelData₃
end
end TameTaylorWilesSystems.TaylorWilesLevels
end
