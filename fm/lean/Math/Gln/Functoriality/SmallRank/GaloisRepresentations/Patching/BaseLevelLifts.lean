import Gln.Functoriality.SmallRank.HeckeAlgebras.TaylorWilesSystems.BaseLevelPolarisedLifts
import Gln.Functoriality.SmallRank.HeckeAlgebras.TaylorWilesSystems.TaylorWilesPlaces
import Gln.Functoriality.SmallRank.HeckeAlgebras.TaylorWilesSystems.BaseLevelHeckeMatrices
import Gln.Functoriality.SmallRank.GaloisRepresentations.Patching.BaseLevelHeckeModules
set_option linter.unusedSectionVars false
namespace RankTwoModularityLifting
section
open scoped Matrix Classical NumberField Pointwise
open IsDedekindDomain IsLocalRing CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing
namespace LR.BaseLevelHeckeModules
open _root_.TameTaylorWilesSystems _root_.TameTaylorWilesSystems.TaylorWilesLevels
export _root_.TameTaylorWilesSystems (AlgebraicForms₃ rc)
export _root_.TameTaylorWilesSystems.TaylorWilesLevels (mat)
noncomputable section
namespace TaylorWilesLevelData₄
open _root_.TameTaylorWilesSystems.TaylorWilesLevels.TaylorWilesLevelData₃
variable {c : Ctx} (d : TaylorWilesLevelData₄ c)
def groupRingReduction : PolarisedDeformation.DiamondGroupRing c.E d.q d.N →+* kl c.l := (rs c.E).comp (PolarisedDeformation.aug c.E d.q d.N).toRingHom
def TrQ (A' : Type) [CommRing A'] : Module.End A' (c.Γ → c.ι → A') :=
  ((List.finRange d.q).map fun i =>
    hkR (c.D.tr (d.w i) A' c.ι) (Kx (d.w i) c.a) (Par (d.w i) (d.bQ (d.w i))) 1 1).prod
def LQk (k : c.κ) : Submodule (kl c.l) (c.Γ → c.ι → kl c.l) :=
  d.TaylorWilesLevelForms₂ k (kl c.l) (rs c.E) 1 ⊓ ⨅ j, (d.OpQ (kl c.l) (rs c.E) 1 j).maxGenEigenspace (rs c.E (d.aQ j))
def L0k (k : c.κ) : Submodule (kl c.l) (c.Γ → c.ι → kl c.l) :=
  AlgebraicForms₃ c.Δ c.U (fun g => (c.τ k g).map (rs c.E)) ⊓
    ⨅ j : d.JT, (c.SphericalHeckeEnd (kl c.l) j.1.1.1).maxGenEigenspace (rs c.E (c.a0 j.1))
def TraceMapBijective (c : Ctx) (d : TaylorWilesLevelData₄ c) : Prop := ∀ k, Set.BijOn (d.TrQ (kl c.l)) (d.LQk k) (d.L0k k)
def HasTaylorWilesLevelLattice (c : Ctx) (d : TaylorWilesLevelData₄ c) : Prop :=
  ∃ (DA : c.κ → ℕ) (bA : ∀ k, Fin (DA k) → c.Γ → c.ι → PolarisedDeformation.DiamondGroupRing c.E d.q d.N)
    (eQ : ∀ k, Matrix (Fin (DA k)) (Fin (DA k)) (PolarisedDeformation.DiamondGroupRing c.E d.q d.N))
    (CQ : ∀ k, Matrix (Fin (DA k)) (Fin c.dd) (PolarisedDeformation.DiamondGroupRing c.E d.q d.N))
    (RQ : ∀ k, Matrix (Fin c.dd) (Fin (DA k)) (PolarisedDeformation.DiamondGroupRing c.E d.q d.N)),
  (∀ k (A' : Type) [CommRing A'] (φ : PolarisedDeformation.DiamondGroupRing c.E d.q d.N →+* A'),
    LinearIndependent A' (fun i => pf φ (bA k i)) ∧
    Submodule.span A' (Set.range fun i => pf φ (bA k i)) = d.TaylorWilesLevelForms₂ k A' (φ.comp d.alg) (fun v j y => φ (d.χA v j y))) ∧
  (∀ k, RQ k * CQ k = 1 ∧ CQ k * RQ k = eQ k ∧ eQ k * eQ k = eQ k ∧
    eQ k ∈ Algebra.adjoin (PolarisedDeformation.DiamondGroupRing c.E d.q d.N) (Set.range fun j => mat (bA k) (d.OpQ _ d.alg d.χA j))) ∧
  (∀ k (A' : Type) [CommRing A'] [IsLocalRing A'] (φ : PolarisedDeformation.DiamondGroupRing c.E d.q d.N →+* A'), IsCompleteNoetherianLocal₇ A' → IsLocalHom φ →
    Loc (maximalIdeal A') (d.OpQ A' (φ.comp d.alg) fun v j y => φ (d.χA v j y)) (fun j => φ (d.alg (d.aQ j)))
      (d.TaylorWilesLevelForms₂ k A' (φ.comp d.alg) fun v j y => φ (d.χA v j y)) =
      ↑(Submodule.map (cb fun i => pf φ (bA k i)) (LinearMap.range (Matrix.toLin' ((CQ k).map φ))))) ∧
  (∀ k (j : d.JT), (RQ k * mat (bA k) (c.SphericalHeckeEnd _ j.1.1.1) * CQ k).map (PolarisedDeformation.aug c.E d.q d.N) = c.LocalisedLatticeHeckeMatrix k j.1) ∧
  ∀ k k' (j : d.JT) r s, (RQ k * mat (bA k) (c.SphericalHeckeEnd _ j.1.1.1) * CQ k) r s -
    (RQ k' * mat (bA k') (c.SphericalHeckeEnd _ j.1.1.1) * CQ k') r s ∈ PolarisedDeformation.maximalIdealExtension c.E (PolarisedDeformation.DiamondGroupRing c.E d.q d.N)
def TaylorWilesClause (c : Ctx) (d : TaylorWilesLevelData₄ c) : Prop :=
  ∃ (M : c.κ → PolarisedDeformation.HeckeModule c.E (Gal c.L) c.a (Fin c.dd → PolarisedDeformation.DiamondGroupRing c.E d.q d.N)) (τ : Fin d.q → G),
    (∀ i, τ i ∈ Ine (d.Q.P i) ⊓ Gal c.L) ∧
    (∀ k x, PolarisedDeformation.GPt c.F c.L c.T c.ρb d.Q.P ((M k).r x) ∧ (∀ P ∈ c.T, c.S k P ((M k).r x)) ∧ ∀ i, ∃ cst,
      PolarisedDeformation.IsTaylorWilesConditionIntegral c.L (d.Q.P i) (d.Q.φ i) (d.Q.α i : Ql c.l) ((M k).r x) (τ i) cst ∧
      ∀ w ∈ (M k).W x, (PolarisedDeformation.diamondGenerator c.E d.q d.N c.dd i).baseChange (Ql c.l) w = cst • w) ∧
    (∀ k, ∀ g ∈ Gal c.L, ∀ m, (fun j => PolarisedDeformation.aug c.E d.q d.N ((M k).t g m j)) =
      (c.M0 k).t g fun j => PolarisedDeformation.aug c.E d.q d.N (m j)) ∧
    ∀ k k', ∀ g ∈ Gal c.L, ∀ m j, (M k).t g m j - (M k').t g m j ∈ PolarisedDeformation.maximalIdealExtension c.E (PolarisedDeformation.DiamondGroupRing c.E d.q d.N)
def HeckeModulesAtTaylorWilesLevel (c : Ctx) (d : TaylorWilesLevelData₄ c) : Prop := HasTaylorWilesLevelLattice c d → TaylorWilesClause c d
end TaylorWilesLevelData₄
end
end LR.BaseLevelHeckeModules
end
section
open scoped Matrix Classical NumberField
open IsDedekindDomain IsLocalRing CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing
namespace LR.BaseLevelHeckeModules
open _root_.TameTaylorWilesSystems _root_.TameTaylorWilesSystems.TaylorWilesLevels
export _root_.TameTaylorWilesSystems (HasSameResidualTraces)
noncomputable section
namespace Ctx
open _root_.TameTaylorWilesSystems.TaylorWilesLevels.Ctx
variable (c : Ctx)
lemma pieceInCoordinates_ne_bot_iff (k : c.κ) (x : (c.𝒜 k).X) : c.PieceInCoordinates k x ≠ ⊥ ↔ c.P0 k x ≠ ⊥ := by
  rw [Submodule.ne_bot_iff, Submodule.ne_bot_iff]
  constructor
  · rintro ⟨z, hz, h0⟩
    exact ⟨_, hz, fun h => h0 (c.rationalCombination_injective k (by rw [h, map_zero]))⟩
  · rintro ⟨f, hf, h0⟩
    obtain ⟨z, rfl⟩ := c.P0_le k x hf
    exact ⟨z, hf, fun h => h0 (by rw [h, map_zero])⟩
lemma close_of_cg (k : c.κ) (x : (c.𝒜 k).X) (h : HasSameResidualTraces c.L c.ρb ((c.𝒜 k).r x)) (j : c.J0) :
    ‖c.μ0 k x j - (c.a0 j : Ql c.l)‖ < 1 := by
  have h1 := h _ (inv_mem (c.frob_gal j))
  rw [← c.a0_spec j, ReducedTraces.trace_red] at h1
  rw [μ0, ReducedTraces.trace_gen]
  exact (ReducedTraces.res_eq_iff _ ⟨(c.a0 j : Ql c.l), (c.a0 j).2.2⟩).1 h1
end Ctx
theorem baseLevelRankPos₄ (c : Ctx) : BaseLevelRankPos₃ c := by
  obtain ⟨k, x, ho, hcg⟩ := c.ex
  obtain ⟨z, hz, h0⟩ := (Submodule.ne_bot_iff _).1 ((c.pieceInCoordinates_ne_bot_iff k x).2 ho)
  have hfix := (c.pieces0 k).1 x (c.close_of_cg k x hcg) z hz
  show 0 < c.dd
  rw [← c.d0_eq k]
  by_contra hd
  have hd0 : c.d0 k = 0 := by omega
  have : IsEmpty (Fin (c.d0 k)) := by rw [hd0]; infer_instance
  have he : c.e0 k = 0 := by
    rw [← c.col_mul_row_eq_idempotent k]; ext i j; simp [Matrix.mul_apply]
  rw [he] at hfix
  apply h0
  rw [← hfix]
  ext i
  simp [Matrix.mulVec, dotProduct]
end
end LR.BaseLevelHeckeModules
end
section
open scoped Matrix Classical NumberField Pointwise
open IsDedekindDomain IsLocalRing CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing
namespace LR.BaseLevelHeckeModules
open _root_.TameTaylorWilesSystems _root_.TameTaylorWilesSystems.TaylorWilesLevels
export _root_.TameTaylorWilesSystems (Gd Pl)
export _root_.TameTaylorWilesSystems.TaylorWilesLevels (io trace_generic_conj)
noncomputable section
namespace Ctx
open _root_.TameTaylorWilesSystems.TaylorWilesLevels.Ctx
variable (c : Ctx)
lemma trace_basePointRep_eq (k : c.κ) (x : c.X0 k) (g : G) :
    (gen (c.rr k x) g).val.trace = (gen ((c.𝒜 k).r x.1) g).val.trace := trace_generic_conj _ _ _
lemma good_place_of_split {P : Ideal Zb} {w : Pl c.L} (hw : Ov w P) (hO : PolarisedDeformation.GreenbergWilesCohomology.Out c.F c.T P)
    (hs : loc c.F P ≤ Gal c.L) : Gd c.F c.T w := by
  intro P' hP'
  have hLF : Gal c.L ≤ Gal c.F := Gal_anti c.res.cm.le
  obtain ⟨s, hsL, rfl⟩ := (c.galConj c.L).1 w P P' hw hP'
  refine ⟨S1.out_same hO ⟨s, hLF hsL, rfl⟩, fun g hg => ?_⟩
  have hg1 : g • s • P = s • P := mem_Dec.1 (Subgroup.mem_inf.1 hg).1
  have h1 : s⁻¹ * g * s ∈ loc c.F P := by
    refine Subgroup.mem_inf.2 ⟨mem_Dec.2 ?_, mul_mem (mul_mem (inv_mem (hLF hsL)) (Subgroup.mem_inf.1 hg).2) (hLF hsL)⟩
    rw [mul_smul, mul_smul, hg1, inv_smul_smul]
  have := mul_mem (mul_mem hsL (hs h1)) (inv_mem hsL)
  simpa [mul_assoc] using this
lemma unram_r (k : c.κ) (x : c.X0 k) {P : Ideal Zb} (hP : P.IsMaximal) (hO : PolarisedDeformation.GreenbergWilesCohomology.Out c.F c.T P) :
    Unram c.L P ((c.𝒜 k).r x.1) := by
  by_cases hs : loc c.F P ≤ Gal c.L
  · obtain ⟨w, hw⟩ : ∃ w : Pl c.L, (PolarisedDeformation.pt c.L P hP).v = w := ⟨_, rfl⟩
    have hov : Ov w P := hw ▸ UnitaryFormTowers.liesOver_place₂ hP
    have hgd := c.good_place_of_split hov hO hs
    refine ((c.𝒜 k).sph x.1 w P hgd hov ?_).1
    obtain ⟨f, hf, h0⟩ := (Submodule.ne_bot_iff _).1 ((c.pieceInCoordinates_ne_bot_iff k x.1).1 (c.pieceInCoordinates_basePoint_ne_bot k x))
    refine (Submodule.ne_bot_iff _).2 ⟨f, ⟨hf.1, ?_⟩, h0⟩
    exact SphericalAtGoodPlaces.S_le_Iso' c.D (c.𝒜 k) (c.admissible_empty_trivial _) hgd (fun w' h => absurd h (Finset.notMem_empty w')) hf.2
  · exact (c.𝒜 k).inert x.1 P hP hO hs
end Ctx
theorem m0Base (c : Ctx) : M0Base c := by
  intro k (x : c.X0 k)
  refine ⟨c.basePointRep_mem_lifts k x, fun s hs hsL g hg => ?_, fun P hP hO _ g hg => ?_⟩
  · show _ * (gen (c.rr k x) _).val.trace = (gen (c.rr k x) _).val.trace
    rw [c.trace_basePointRep_eq k x, c.trace_basePointRep_eq k x]
    exact (c.𝒜 k).pol x.1 s hs hsL g hg
  · show c.rr k x g = 1
    have := c.unram_r k x hP hO g hg
    simp [Ctx.rr, cj, this]
theorem baseLevelOccurrence₃ (c : Ctx) : BaseLevelOccurrence c := by
  intro k
  refine ⟨fun z => ⟨z.1, (c.pieceInCoordinates_ne_bot_iff k z.1).1 (c.pieceInCoordinates_basePoint_ne_bot k z), Ctx.generic_conj_iso _ _ _⟩, fun x ho hcg => ?_⟩
  obtain ⟨z, hz, h0⟩ := (Submodule.ne_bot_iff _).1 ((c.pieceInCoordinates_ne_bot_iff k x).2 ho)
  have hfix := (c.pieces0 k).1 x (c.close_of_cg k x hcg) z hz
  have hr : z ∈ LinearMap.range (Matrix.toLin' ((c.e0 k).map (io c.E))) :=
    ⟨z, by rw [Matrix.toLin'_apply]; exact hfix⟩
  obtain ⟨y, hy, hμ⟩ := eig_in_pieces (fun j => Matrix.toLin' ((c.T0 k j).map (io c.E))) (c.PieceInCoordinates k) (c.μ0 k)
    (fun x z hz j => by rw [Matrix.toLin'_apply]; exact c.heckeMatrix_mulVec_of_mem_pieceInCoordinates k x z hz j) (c.μ0 k x) z h0
    (fun j => by rw [Matrix.toLin'_apply]; exact c.heckeMatrix_mulVec_of_mem_pieceInCoordinates k x z hz j) _ ((c.pieces0 k).2 hr)
  let y' : c.X0 k := ⟨y, hy⟩
  refine ⟨y', ?_⟩
  show AutomorphyLiftingStatement.Iso (Gal c.L) (gen (c.rr k y')) (gen ((c.𝒜 k).r x))
  have htr : Continuous fun M : Matrix (Fin c.a) (Fin c.a) (Ql c.l) => M.trace := continuous_id.matrix_trace
  have hE : Set.EqOn (fun g => (gen ((c.𝒜 k).r y) g).val.trace) (fun g => (gen ((c.𝒜 k).r x) g).val.trace)
      (Gal c.L : Set G) := by
    refine Set.EqOn.of_subset_closure (s := c.GoodGeometricFrobenii) ?_ (htr.comp_continuousOn ((c.𝒜 k).cont y).2)
      (htr.comp_continuousOn ((c.𝒜 k).cont x).2) c.goodGeometricFrobenii_subset_gal c.gal_subset_closure_goodGeometricFrobenii
    rintro _ ⟨j, rfl⟩
    exact hμ j
  have e : ∀ g ∈ Gal c.L, (gen (c.rr k y') g).val.trace = (gen ((c.𝒜 k).r x) g).val.trace := fun g hg => by
    rw [c.trace_basePointRep_eq k y']; exact hE hg
  have h1 : IsHom (Gal c.L) (gen (c.rr k y')) := by
    have := (c.basePointRep_mem_lifts k y').1
    exact this.1.gen
  have h2 : IsHom (Gal c.L) (gen ((c.𝒜 k).r x)) := ((c.𝒜 k).cont x).1.gen
  have i1 : Irr (Gal c.L) (gen (c.rr k y')) := c.irrGen c.l c.a (Gal c.L) c.ρb _ (c.basePointRep_mem_lifts k y') c.residualRep_irreducible₂
  exact brauer_nesbitt c.apos h1 h2 i1 (PolarisedDeformation.ka.irr_of_tr c.apos h2 h1 i1 fun g hg => (e g hg).symm) e
end
end LR.BaseLevelHeckeModules
end
section
open scoped Matrix Classical NumberField Pointwise
open IsDedekindDomain IsLocalRing CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing
namespace LR.BaseLevelHeckeModules
open _root_.TameTaylorWilesSystems _root_.TameTaylorWilesSystems.TaylorWilesLevels
export _root_.TameTaylorWilesSystems.TaylorWilesLevels (apart_of)
theorem galQ : GalQ := by
  intro l a _ E F L _ T ρb q N Q hR hQ
  have le : F ≤ L := hR.cm.le
  have : FiniteDimensional ℚ F := have := hR.cm.fd
    FiniteDimensional.of_injective (IntermediateField.inclusion le).toLinearMap
      (IntermediateField.inclusion le).injective
  have := nf F
  refine ⟨fun i => ?_, fun P hP ho hn hs => ?_⟩
  · have hP := hQ.max i
    have o : Ov (PolarisedDeformation.pt L _ hP).v (Q.P i) := (TameTaylorWilesSystems.UnitaryDatumConstruction₂.liesOver_iff_exists _ _).2 ⟨hP, rfl⟩
    have hs := (hQ.split i)
    have hsL : loc F (Q.P i) ≤ Gal L := hs.trans inf_le_left
    have hD : Q.φ i ∈ loc F (Q.P i) := ⟨frob_Dec (hQ.frob i), (hQ.frob i).1⟩
    have hf : IsFrob L (Q.P i) (Q.φ i) := TotallyRealAndCMFunctoriality.CharacterBounds.frob_up WeilDeligneTheory.weil le hP (hQ.frob i) (hsL hD)
    refine ⟨_, o, good_of_over_of_local_le le o (hQ.out i) hsL, hf, ?_, fun j hj w' o' =>
      apart_of le o o' fun s => hj (hQ.inj i j s).symm⟩
    have := dvd_of_frob (n := N + 2) (Fact.out : l.Prime) (hR.ell _ hP (hQ.out i)) hf (hs hD).2
    rw [Ideal.absNorm_apply, Submodule.cardQuot_apply]
    exact this
  · have o : Ov (PolarisedDeformation.pt L _ hP).v P := (TameTaylorWilesSystems.UnitaryDatumConstruction₂.liesOver_iff_exists _ _).2 ⟨hP, rfl⟩
    exact ⟨_, o, good_of_over_of_local_le le o ho hs, fun i w' o' =>
      apart_of le o o' fun s => hn i s.symm⟩
end LR.BaseLevelHeckeModules
end
section
open scoped Matrix Classical NumberField Pointwise
open IsDedekindDomain IsLocalRing CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing
namespace LR.BaseLevelHeckeModules
open _root_.TameTaylorWilesSystems _root_.TameTaylorWilesSystems.TaylorWilesLevels
export _root_.TameTaylorWilesSystems.TaylorWilesLevels (io)
export _root_.TameTaylorWilesSystems (rc)
noncomputable section
namespace TaylorWilesLevelData₄
open _root_.TameTaylorWilesSystems.TaylorWilesLevels.TaylorWilesLevelData₃
variable {c : Ctx} (d : TaylorWilesLevelData₄ c)
def groupRingFactorGenerator₂ (i : Fin d.q) : PolarisedDeformation.DiamondGroupRing c.E d.q d.N := AddMonoidAlgebra.single (Pi.single i 1) 1
def TaylorWilesForPiece (c : Ctx) (d : TaylorWilesLevelData₄ c) : Prop := ∀ (τ : Fin d.q → G),
  (∀ i, τ i ∈ Ine (d.Q.P i) ⊓ Gal c.L ∧ d.ℓ (d.w i) (rc (d.w i) (d.Q.P i) (τ i)) = 1) →
  ∀ k (x : (c.𝒜 k).X) (ψ : PolarisedDeformation.DiamondGroupRing c.E d.q d.N →+* Ql c.l) (f : c.Γ → c.ι → Ql c.l), ψ.comp d.alg = io c.E → f ≠ 0 →
  f ∈ (c.𝒜 k).V x ⊓ d.TaylorWilesLevelForms₂ k (Ql c.l) (ψ.comp d.alg) (fun v j y => ψ (d.χA v j y)) →
  (∀ j : d.JT, ‖(gen ((c.𝒜 k).r x) j.1.1.2.2⁻¹).val.trace - (c.a0 j.1 : Ql c.l)‖ < 1) →
  (∀ i, ∃ μ : Ql c.l, ‖μ - (d.xv i : Ql c.l)‖ < 1 ∧
    ∃ n : ℕ, ((d.Vop (Ql c.l) (ψ.comp d.alg) (fun v j y => ψ (d.χA v j y)) i - μ • 1) ^ n) f = 0) →
  ∀ σ ∈ Lifts (Gal c.L) c.ρb, AutomorphyLiftingStatement.Iso (Gal c.L) (gen σ) (gen ((c.𝒜 k).r x)) →
  ∀ i, PolarisedDeformation.IsTaylorWilesConditionIntegral c.L (d.Q.P i) (d.Q.φ i) (d.Q.α i : Ql c.l) σ (τ i) (ψ (d.groupRingFactorGenerator₂ i))
def TauEx (c : Ctx) (d : TaylorWilesLevelData₄ c) : Prop :=
  ∃ τ : Fin d.q → G, ∀ i, τ i ∈ Ine (d.Q.P i) ⊓ Gal c.L ∧ d.ℓ (d.w i) (rc (d.w i) (d.Q.P i) (τ i)) = 1
def TaylorWilesForPieceCases (c : Ctx) (d : TaylorWilesLevelData₄ c) (triv : Bool) : Prop := ∀ (τ : Fin d.q → G),
  (∀ i, τ i ∈ Ine (d.Q.P i) ⊓ Gal c.L ∧ d.ℓ (d.w i) (rc (d.w i) (d.Q.P i) (τ i)) = 1) →
  ∀ k (x : (c.𝒜 k).X) (ψ : PolarisedDeformation.DiamondGroupRing c.E d.q d.N →+* Ql c.l) (f : c.Γ → c.ι → Ql c.l), ψ.comp d.alg = io c.E → f ≠ 0 →
  f ∈ (c.𝒜 k).V x ⊓ d.TaylorWilesLevelForms₂ k (Ql c.l) (ψ.comp d.alg) (fun v j y => ψ (d.χA v j y)) →
  (∀ j : d.JT, ‖(gen ((c.𝒜 k).r x) j.1.1.2.2⁻¹).val.trace - (c.a0 j.1 : Ql c.l)‖ < 1) →
  (∀ i, ∃ μ : Ql c.l, ‖μ - (d.xv i : Ql c.l)‖ < 1 ∧
    ∃ n : ℕ, ((d.Vop (Ql c.l) (ψ.comp d.alg) (fun v j y => ψ (d.χA v j y)) i - μ • 1) ^ n) f = 0) →
  ∀ σ ∈ Lifts (Gal c.L) c.ρb, AutomorphyLiftingStatement.Iso (Gal c.L) (gen σ) (gen ((c.𝒜 k).r x)) →
  ∀ i, (ψ (d.groupRingFactorGenerator₂ i) = 1 ↔ triv = true) →
    PolarisedDeformation.IsTaylorWilesConditionIntegral c.L (d.Q.P i) (d.Q.φ i) (d.Q.α i : Ql c.l) σ (τ i) (ψ (d.groupRingFactorGenerator₂ i))
def TaylorWilesResidualStep (c : Ctx) (d : TaylorWilesLevelData₄ c) : Prop := ∀ k i, ∀ y ∈ d.LQk k,
  (∀ s ∈ lastIndices c.a (d.n i), ∃ M : ℕ,
    ((hkR (c.D.tr (d.w i) (kl c.l) c.ι) (IwahoriSubgroup₃ (d.w i) c.a) (IwahoriSubgroup₃ (d.w i) c.a) 1 (diagonalPowerOnSet (d.ϖ (d.w i)) {s}) -
      d.αb i • 1) ^ M) y = 0) ∧
  (hkR (c.D.tr (d.w i) (kl c.l) c.ι) (Kx (d.w i) c.a) (Par (d.w i) (d.bQ (d.w i))) 1 1 y = 0 → y = 0)
end TaylorWilesLevelData₄
end
end LR.BaseLevelHeckeModules
end
end RankTwoModularityLifting
