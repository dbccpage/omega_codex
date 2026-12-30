import Gln.Functoriality.SmallRank.EtaleCohomology.DworkFamilyAllRanks.JacobiAndGaussSums
import Gln.Functoriality.SmallRank.EtaleCohomology.DworkFamilyAllRanks.PowerSumsAndVanishing
section

open CharactersWithLocalConditions AutomorphyLiftingStatement
open scoped Classical
noncomputable section
namespace DworkFamily.DworkGeometryAllRanks
namespace SymmetrisedCharLattice
section sys
variable (l : ℕ) [Fact l.Prime] {M : ℕ} {W : Type} [AddCommGroup W] [Module (Ql l) W]

def CharacterProjector₂ (j : Qb →+* Ql l) (a : Fin (M + 1) → ℕ) (D : (Fin (M + 1) → Qb) → (W →ₗ[Ql l] W)) : W →ₗ[Ql l] W :=
  ((Nat.card (DiagonalRootsProdOne M) : Ql l))⁻¹ • ∑ᶠ (ξ : Fin (M + 1) → Qb) (_ : ξ ∈ DiagonalRootsProdOne M), diagonalCharValue l j a ξ • D ξ
def SumOverPowersAllRanks (n u : ℕ) (P : ZMod (M + 1) → (W →ₗ[Ql l] W)) : W →ₗ[Ql l] W :=
  ∑ m ∈ Finset.range n, P ((u : ZMod (M + 1)) ^ m)
def SymmetrisedEigenspace₂ (j : Qb →+* Ql l) (n u : ℕ) (D : (Fin (M + 1) → Qb) → (W →ₗ[Ql l] W)) (P : ZMod (M + 1) → (W →ₗ[Ql l] W)) :
    Submodule (Ql l) W := LinearMap.range (SumOverPowersAllRanks l n u P ∘ₗ CharacterProjector₂ l j (DworkFamily.labelNat (M + 1) n u) D)
def SymmetrisedEigenlattice₂ (j : Qb →+* Ql l) (n u : ℕ) (L : Submodule (Ol l) W) (D : (Fin (M + 1) → Qb) → (W →ₗ[Ql l] W))
    (P : ZMod (M + 1) → (W →ₗ[Ql l] W)) : Submodule (Ol l) W :=
  L ⊓ (SymmetrisedEigenspace₂ l j n u D P).restrictScalars (Ol l)

structure Sys (n u : ℕ) (L : Submodule (Ol l) W) (D : (Fin (M + 1) → Qb) → (W →ₗ[Ql l] W))
    (P : ZMod (M + 1) → (W →ₗ[Ql l] W)) : Prop where
  par : DworkFamily.IsDworkParameterAnyRank (M + 1) n u
  lN : ¬ l ∣ M + 1
  fd : FiniteDimensional (Ql l) W
  fg : L.FG
  span : Submodule.span (Ql l) (L : Set W) = ⊤
  D1 : D (fun _ => 1) = LinearMap.id
  Dm : ∀ ξ ∈ DiagonalRootsProdOne M, ∀ ξ' ∈ DiagonalRootsProdOne M, D (ξ * ξ') = D ξ ∘ₗ D ξ'
  DL : ∀ ξ ∈ DiagonalRootsProdOne M, ∀ v ∈ L, D ξ v ∈ L
  P1 : P 1 = LinearMap.id
  Pm : ∀ b b', DworkFamily.MemPowersMod (M + 1) n u b → DworkFamily.MemPowersMod (M + 1) n u b' → P (b * b') = P b ∘ₗ P b'
  PermMemAllRanks : ∀ b, DworkFamily.MemPowersMod (M + 1) n u b → ∀ v ∈ L, P b v ∈ L
  PD : ∀ b, DworkFamily.MemPowersMod (M + 1) n u b → ∀ ξ ∈ DiagonalRootsProdOne M, D ξ ∘ₗ P b = P b ∘ₗ D (fun k => ξ (pm M b k))
def Nrm (n u : ℕ) (D : (Fin (M + 1) → Qb) → (W →ₗ[Ql l] W)) (P : ZMod (M + 1) → (W →ₗ[Ql l] W)) (s : ZMod (M + 1))
    (G : W →ₗ[Ql l] W) : Prop :=
  (∀ b, DworkFamily.MemPowersMod (M + 1) n u b → G ∘ₗ P b = P b ∘ₗ G) ∧
    ∀ ξ ∈ DiagonalRootsProdOne M, G ∘ₗ D ξ = D (fun k => ξ k ^ s.val) ∘ₗ G
end sys
end SymmetrisedCharLattice

namespace T
open SymmetrisedCharLattice
def EigenProjectorBasicFacts : Prop := ∀ (l : ℕ) [Fact l.Prime] {M n u : ℕ} {W : Type} [AddCommGroup W] [Module (Ql l) W]
  {L : Submodule (Ol l) W} {D : (Fin (M + 1) → Qb) → (W →ₗ[Ql l] W)} {P : ZMod (M + 1) → (W →ₗ[Ql l] W)}
  (j : Qb →+* Ql l), Sys l n u L D P →
  let E := CharacterProjector₂ l j (DworkFamily.labelNat (M + 1) n u) D
  let S := SumOverPowersAllRanks l n u P
  E ∘ₗ E = E ∧ (∀ v ∈ L, E v ∈ L) ∧ (∀ ξ ∈ DiagonalRootsProdOne M, D ξ ∘ₗ E = (diagonalCharValue l j (DworkFamily.labelNat (M + 1) n u) ξ)⁻¹ • E) ∧
  (∀ v, E v = v → E (S v) = v) ∧
  (∀ v, v ∈ SymmetrisedEigenlattice₂ l j n u L D P ↔ ∃ w ∈ L, E w = w ∧ S w = v)
def SymmetrisedLatticeFree : Prop := ∀ (l : ℕ) [Fact l.Prime] {M n u : ℕ} {W : Type} [AddCommGroup W] [Module (Ql l) W]
  {L : Submodule (Ol l) W} {D : (Fin (M + 1) → Qb) → (W →ₗ[Ql l] W)} {P : ZMod (M + 1) → (W →ₗ[Ql l] W)}
  (j : Qb →+* Ql l), Sys l n u L D P →
  Nonempty (Module.Basis (Fin (Module.finrank (Ql l) (SymmetrisedEigenspace₂ l j n u D P))) (Ol l) (SymmetrisedEigenlattice₂ l j n u L D P)) ∧
  ∀ {m : ℕ} (b : Module.Basis (Fin m) (Ol l) (SymmetrisedEigenlattice₂ l j n u L D P)),
    LinearIndependent (Ql l) (fun i => (b i : W)) ∧
      Submodule.span (Ql l) (Set.range fun i => (b i : W)) = SymmetrisedEigenspace₂ l j n u D P
def SymmetrisedLatticeAutTrace : Prop := ∀ (l : ℕ) [Fact l.Prime] {M n u : ℕ} {W : Type} [AddCommGroup W] [Module (Ql l) W]
  {L : Submodule (Ol l) W} {D : (Fin (M + 1) → Qb) → (W →ₗ[Ql l] W)} {P : ZMod (M + 1) → (W →ₗ[Ql l] W)}
  (j : Qb →+* Ql l) (s s' : ZMod (M + 1)) (G G' : W →ₗ[Ql l] W), Sys l n u L D P → DworkFamily.MemPowersMod (M + 1) n u s → s * s' = 1 →
  Nrm l n u D P s G → Nrm l n u D P s' G' → G ∘ₗ G' = LinearMap.id → G' ∘ₗ G = LinearMap.id →
  (∀ v ∈ L, G v ∈ L) → (∀ v ∈ L, G' v ∈ L) →
  Stab l (SymmetrisedEigenlattice₂ l j n u L D P) G ∧
  ∀ {m : ℕ} (b : Module.Basis (Fin m) (Ol l) (SymmetrisedEigenlattice₂ l j n u L D P)),
    ((mxB l b G).val.map (algebraMap (Ol l) (Ql l))).trace =
      LinearMap.trace (Ql l) W (P s' ∘ₗ G ∘ₗ CharacterProjector₂ l j (DworkFamily.labelNat (M + 1) n u) D)
def LatticeMatrixMultiplicativity : Prop := ∀ (l : ℕ) [Fact l.Prime] {W W' : Type} [AddCommGroup W] [Module (Ql l) W] [AddCommGroup W']
  [Module (Ql l) W'] {L : Submodule (Ol l) W} {L' : Submodule (Ol l) W'} {m : ℕ}
  (b : Module.Basis (Fin m) (Ol l) L) (b' : Module.Basis (Fin m) (Ol l) L'),
  (∀ T T' : W →ₗ[Ql l] W, Stab l L T → Stab l L T' → mxB l b (T ∘ₗ T') = mxB l b T * mxB l b T') ∧
  mxB l b LinearMap.id = 1 ∧
  (∀ T, Stab l L T → ∀ i, T (b i : W) = ∑ k, (((mxB l b T).val k i : Ol l) : Ql l) • (b k : W)) ∧
  ∀ e : W ≃ₗ[Ql l] W', (∀ v, e v ∈ L' ↔ v ∈ L) → ∃ X : GL (Fin m) (Ol l), ∀ (T : W →ₗ[Ql l] W) (T' : W' →ₗ[Ql l] W'),
    Stab l L T → (∀ v, T' (e v) = e (T v)) → mxB l b' T' = X * mxB l b T * X⁻¹
end T
end DworkFamily.DworkGeometryAllRanks
end
end
section

open CategoryTheory Limits AlgebraicGeometry MvPolynomial EtaleCohomologyTheory.CoefficientVectorLinearForm CharactersWithLocalConditions AutomorphyLiftingStatement
open scoped Classical
noncomputable section
namespace DworkFamily.DworkGeometryAllRanks
attribute [local instance] MvPolynomial.gradedAlgebra
namespace T
open SymmetrisedCharLattice
def PullbackPreservesLattice₂ : Prop := ∀ (l : ℕ) [Fact l.Prime],
  (∀ (X : Scheme.{0}) (r : ℕ), pb l (𝟙 X) r = LinearMap.id) ∧
  (∀ {X Y Z : Scheme.{0}} (a : X ⟶ Y) (b : Y ⟶ Z) (r : ℕ), pb l (a ≫ b) r = pb l a r ∘ₗ pb l b r) ∧
  ∀ {X Y : Scheme.{0}} (f : X ⟶ Y) (r : ℕ) (v : V l Y r), v ∈ Lat l Y r → pb l f r v ∈ Lat l X r
def SubstitutionAutUnique : Prop := ∀ {R : Type} [CommRing R] {M : ℕ} {X : Scheme.{0}} (i : X ⟶ Proj (HomogeneousGrading₂ R M)) (ξ : Fin (M + 1) → R)
  (p : Equiv.Perm (Fin (M + 1))) (α : X ⟶ X), IsClosedImmersion i → IsSub i ξ p α → sm i ξ p = α
def DworkCohomologyIsSystem : Prop := ∀ (l : ℕ) [Fact l.Prime] {M n u : ℕ} (c τ : Qb) {X : Scheme.{0}} (i : X ⟶ Proj (HomogeneousGrading₂ Qb M)),
  1 ≤ M → DworkFamily.IsDworkParameterAnyRank (M + 1) n u → ¬ l ∣ M + 1 → c ≠ 0 → τ ^ (M + 1) ≠ c → Hyp M (dwF M c τ) i →
  UnitarySimilitudeShimura.SP (M - 1) (i ≫ ProjSpace.π Qb M) ∧ ∀ r,
    Sys l n u (Lat l X r) (fun ξ => pb l ((hAct i (RingHom.id Qb)).h ξ) r) (fun b => pb l ((hAct i (RingHom.id Qb)).p b) r)
def DworkFibreRankHyp (l : ℕ) [Fact l.Prime] {M : ℕ} (hM : 1 ≤ M) (n u : ℕ) (j : Qb →+* Ql l) : Prop :=
  ∀ c τ : Qb, c ≠ 0 → τ ^ (M + 1) ≠ c →
    Module.finrank (Ql l) (SymmetrisedEigenspaceAllRanks l (fA hM n u c τ) j (DworkFamily.labelNat (M + 1) n u) n u (M - 1)) = n ∧
    ∀ r, r ≠ M - 1 → Ech l (fA hM n u c τ) j (DworkFamily.labelNat (M + 1) n u) r = 0
end T
end DworkFamily.DworkGeometryAllRanks
end
end
section

open CategoryTheory Limits AlgebraicGeometry MvPolynomial EtaleCohomologyTheory.CoefficientVectorLinearForm CharactersWithLocalConditions AutomorphyLiftingStatement TensorProduct
open scoped Classical
noncomputable section
namespace DworkFamily.DworkGeometryAllRanks
attribute [local instance] MvPolynomial.gradedAlgebra
namespace CohomologyLatticePullback
open SymmetrisedCharLattice

section lat
variable (l : ℕ) [Fact l.Prime]

theorem cohomologyPullback_id₂ (X : Scheme.{0}) (r : ℕ) : pb l (𝟙 X) r = LinearMap.id := by
  unfold pb
  rw [(EtaleCohomologyTheory.weilCoh l).pull_id]
  exact LinearMap.baseChange_id

theorem cohomologyPullback_comp₂ {X Y Z : Scheme.{0}} (a : X ⟶ Y) (b : Y ⟶ Z) (r : ℕ) :
    pb l (a ≫ b) r = pb l a r ∘ₗ pb l b r := by
  unfold pb
  rw [(EtaleCohomologyTheory.weilCoh l).pull_comp, LinearMap.baseChange_comp]

def gen {X : Scheme.{0}} {r : ℕ} (t : EtaleCohomologyTheory.IntegralAdicCohomology l X r) : V l X r :=
  (1 : Ql l) ⊗ₜ[ℚ_[l]] (show (EtaleCohomologyTheory.W l).H X r from (1 : ℚ_[l]) ⊗ₜ[ℤ_[l]] t)

theorem exists_pullback_gen_eq_gen₂ {X Y : Scheme.{0}} (f : X ⟶ Y) (r : ℕ) (t : EtaleCohomologyTheory.IntegralAdicCohomology l Y r) :
    ∃ t' : EtaleCohomologyTheory.IntegralAdicCohomology l X r, pb l f r (gen l t) = gen l t' :=
  ⟨_, rfl⟩

theorem pullback_mem_lattice₂ {X Y : Scheme.{0}} (f : X ⟶ Y) (r : ℕ) (v : V l Y r) (hv : v ∈ Lat l Y r) :
    pb l f r v ∈ Lat l X r := by
  induction hv using Submodule.span_induction with
  | mem x h =>
    obtain ⟨t, rfl⟩ := h
    obtain ⟨t', e⟩ := exists_pullback_gen_eq_gen₂ l f r t
    exact e ▸ Submodule.subset_span ⟨t', rfl⟩
  | zero => rw [map_zero]; exact zero_mem _
  | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
  | smul a x _ hx =>
    have : pb l f r (a • x) = a • pb l f r x := map_smul (pb l f r) (a : Ql l) x
    rw [this]
    exact Submodule.smul_mem _ a hx
end lat

section sub
variable {R : Type} [CommRing R] {M : ℕ} {X : Scheme.{0}} {i : X ⟶ Proj (HomogeneousGrading₂ R M)}

theorem sub_uniq (hi : IsClosedImmersion i) {ξ : Fin (M + 1) → R} {p : Equiv.Perm (Fin (M + 1))} {α β : X ⟶ X}
    (h : IsSub i ξ p α) (h' : IsSub i ξ p β) : α = β := by
  refine ext_loc _ _ fun x => ?_
  obtain ⟨B, g, a, h1, h2, h3⟩ := HypersurfaceAutomorphismAnyRank.nb i x
  refine ⟨_, g, h1, h2, ?_⟩
  obtain ⟨φ, hφ⟩ := Spec.map_surjective (g ≫ i ≫ ProjSpace.π R M)
  have c := h.2.2 B g a φ h3 hφ.symm
  have c' := h'.2.2 B g a φ h3 hφ.symm
  have e : (g ≫ α ≫ i) ≫ ProjSpace.π R M = (g ≫ β ≫ i) ≫ ProjSpace.π R M := by
    simp only [Category.assoc, h.2.1, h'.2.1]
  have := IsHomogeneousCoords.uniq c c' e
  rw [← cancel_mono i]
  simpa only [Category.assoc] using this

theorem isSub_substitution_of_exists₂ {ξ : Fin (M + 1) → R} {p : Equiv.Perm (Fin (M + 1))} (h : ∃ α, IsSub i ξ p α) :
    IsSub i ξ p (sm i ξ p) := by
  unfold sm
  rw [dif_pos h]
  exact h.choose_spec

theorem sub_id : IsSub i (fun _ => 1) 1 (𝟙 X) := by
  refine ⟨inferInstance, by simp, fun B g a φ c e => ?_⟩
  simpa using c

theorem sub_comp {ξ ξ' : Fin (M + 1) → R} {p p' : Equiv.Perm (Fin (M + 1))} {α β : X ⟶ X}
    (h : IsSub i ξ p α) (h' : IsSub i ξ' p' β) :
    IsSub i (fun k => ξ' k * ξ (p' k)) (p * p') (α ≫ β) := by
  have := h.1
  have := h'.1
  refine ⟨inferInstance, ?_, fun B g a φ c e => ?_⟩
  · rw [Category.assoc, h'.2.1, h.2.1]
  · have c1 := h.2.2 B g a φ c e
    have e1 : (g ≫ α) ≫ i ≫ ProjSpace.π R M = Spec.map φ := by
      rw [Category.assoc, h.2.1, e]
    have c2 := h'.2.2 B (g ≫ α) _ φ (by simpa only [Category.assoc] using c1) e1
    have : (fun k => φ.hom (ξ' k * ξ (p' k)) * a ((p * p') k)) =
        fun k => φ.hom (ξ' k) * (φ.hom (ξ (p' k)) * a (p (p' k))) := by
      funext k
      simp only [map_mul, Equiv.Perm.mul_apply, mul_assoc]
    rw [this]
    simpa only [Category.assoc] using c2

theorem isSub_substitution_of_eval_eq {F : MvPolynomial (Fin (M + 1)) R} (h : Hyp M F i) (ξ : Fin (M + 1) → Rˣ)
    (p : Equiv.Perm (Fin (M + 1))) (v : Rˣ)
    (hv : ∀ (B : Type) [CommRing B] (φ : R →+* B) (a : Fin (M + 1) → B),
      eval₂Hom φ (fun k => φ (ξ k) * a (p k)) F = φ v * eval₂Hom φ a F) :
    IsSub i (fun k => ξ k) p (sm i (fun k => ξ k) p) := by
  obtain ⟨α, h1, h2, h3⟩ := aut R M F X i ξ p v h hv
  exact isSub_substitution_of_exists₂ ⟨α, h1, h2, h3⟩
end sub
end CohomologyLatticePullback

theorem auxiliary_property₂ : T.SubstitutionAutUnique := fun {_} _ {_} {_} i ξ p α hi h =>
  CohomologyLatticePullback.sub_uniq hi (CohomologyLatticePullback.isSub_substitution_of_exists₂ ⟨α, h⟩) h

theorem pullback_lattice_statement_allRanks : T.PullbackPreservesLattice₂ := fun l _ =>
  ⟨CohomologyLatticePullback.cohomologyPullback_id₂ l, CohomologyLatticePullback.cohomologyPullback_comp₂ l, CohomologyLatticePullback.pullback_mem_lattice₂ l⟩
end DworkFamily.DworkGeometryAllRanks
end
end
section

open CategoryTheory Limits AlgebraicGeometry MvPolynomial EtaleCohomologyTheory.CoefficientVectorLinearForm CharactersWithLocalConditions AutomorphyLiftingStatement TensorProduct
open scoped Classical
noncomputable section
namespace DworkFamily.DworkGeometryAllRanks
attribute [local instance] MvPolynomial.gradedAlgebra

theorem isSub_substitution_hypersurface₂ {R : Type} [CommRing R] {M : ℕ} {X : Scheme.{0}} {i : X ⟶ Proj (HomogeneousGrading₂ R M)}
    {F : MvPolynomial (Fin (M + 1)) R} (h : Hyp M F i) (ξ : Fin (M + 1) → Rˣ)
    (p : Equiv.Perm (Fin (M + 1))) (v : Rˣ)
    (hv : ∀ (B : Type) [CommRing B] (φ : R →+* B) (a : Fin (M + 1) → B),
      eval₂Hom φ (fun k => φ (ξ k) * a (p k)) F = φ v * eval₂Hom φ a F) :
    SymmetrisedCharLattice.IsSub i (fun k => ξ k) p (SymmetrisedCharLattice.sm i (fun k => ξ k) p) :=
  CohomologyLatticePullback.isSub_substitution_of_eval_eq h ξ p v hv

namespace CohomologyLatticePullback
open SymmetrisedCharLattice

section form
variable {R B : Type} [CommRing R] [CommRing B] {M : ℕ}

theorem eval_dworkForm_eq (φ : R →+* B) (c τ : R) (b : Fin (M + 1) → B) :
    eval₂Hom φ b (dwF M c τ) =
      ∑ k, φ (if k = 0 then c else 1) * b k ^ (M + 1) - φ (((M + 1 : ℕ) : R) * τ) * ∏ k, b k := by
  simp only [dwF, map_sub, map_sum, map_mul, map_pow, map_prod, eval₂Hom_C, eval₂Hom_X']

theorem eval_dworkForm_diagonal_substitution (c τ : R) (ξ : Fin (M + 1) → Rˣ) (h1 : ∀ k, (ξ k : R) ^ (M + 1) = 1) (h2 : ∏ k, (ξ k : R) = 1)
    (φ : R →+* B) (a : Fin (M + 1) → B) :
    eval₂Hom φ (fun k => φ (ξ k) * a ((1 : Equiv.Perm (Fin (M + 1))) k)) (dwF M c τ) =
      φ ((1 : Rˣ) : R) * eval₂Hom φ a (dwF M c τ) := by
  rw [eval_dworkForm_eq, eval_dworkForm_eq]
  simp only [Equiv.Perm.one_apply, Units.val_one, map_one, one_mul, mul_pow, Finset.prod_mul_distrib, ← map_pow, h1,
    ← map_prod, h2]

theorem eval_dworkForm_perm_substitution (c τ : R) (p : Equiv.Perm (Fin (M + 1))) (h0 : p 0 = 0) (φ : R →+* B) (a : Fin (M + 1) → B) :
    eval₂Hom φ (fun k => φ (((fun _ => 1 : Fin (M + 1) → Rˣ) k : Rˣ) : R) * a (p k)) (dwF M c τ) =
      φ ((1 : Rˣ) : R) * eval₂Hom φ a (dwF M c τ) := by
  rw [eval_dworkForm_eq, eval_dworkForm_eq]
  simp only [Units.val_one, map_one, one_mul]
  rw [Equiv.prod_comp p a]
  congr 1
  rw [← Equiv.sum_comp p (fun k => φ (if k = 0 then c else 1) * a k ^ (M + 1))]
  refine Finset.sum_congr rfl fun k _ => ?_
  have : p k = 0 ↔ k = 0 := ⟨fun e => p.injective (e.trans h0.symm), fun e => e ▸ h0⟩
  simp only [this]
end form

section perm
variable {M : ℕ}

theorem pm_one : pm M 1 = 1 := Equiv.ext fun k => (ZMod.finEquiv (M + 1)).injective (by
  rw [finEquiv_eq_natCast_val, finEquiv_eq_natCast_val, natCast_mulPerm_val isUnit_one, one_mul]
  rfl)

theorem mulPerm_mul₂ {b b' : ZMod (M + 1)} (hb : IsUnit b) (hb' : IsUnit b') : pm M (b * b') = pm M b * pm M b' :=
  Equiv.ext fun k => (ZMod.finEquiv (M + 1)).injective (by
    rw [finEquiv_eq_natCast_val, finEquiv_eq_natCast_val, Equiv.Perm.mul_apply, natCast_mulPerm_val (hb.mul hb'), natCast_mulPerm_val hb, natCast_mulPerm_val hb', mul_assoc])

theorem isUnit_of_memPowersMod_succ {n u : ℕ} {b : ZMod (M + 1)} (hp : DworkFamily.IsDworkParameterAnyRank (M + 1) n u) (h : DworkFamily.MemPowersMod (M + 1) n u b) : IsUnit b := by
  obtain ⟨j, _, rfl⟩ := h
  have : IsOfFinOrder (u : ZMod (M + 1)) := orderOf_pos_iff.1 (hp.ord ▸ hp.np.pos)
  exact this.isUnit.pow j

theorem one_mem : (fun _ => 1 : Fin (M + 1) → Qb) ∈ DiagonalRootsProdOne M := ⟨fun _ => one_pow _, Finset.prod_const_one⟩

theorem mul_mem_diagonalGroup₂ {ξ ξ' : Fin (M + 1) → Qb} (h : ξ ∈ DiagonalRootsProdOne M) (h' : ξ' ∈ DiagonalRootsProdOne M) : ξ * ξ' ∈ DiagonalRootsProdOne M :=
  ⟨fun k => by rw [Pi.mul_apply, mul_pow, h.1, h'.1, one_mul], by
    simp only [Pi.mul_apply, Finset.prod_mul_distrib, h.2, h'.2, one_mul]⟩

theorem comp_perm_mem_diagonalGroup₂ {ξ : Fin (M + 1) → Qb} (h : ξ ∈ DiagonalRootsProdOne M) (p : Equiv.Perm (Fin (M + 1))) :
    (fun k => ξ (p k)) ∈ DiagonalRootsProdOne M :=
  ⟨fun k => h.1 _, (Equiv.prod_comp p ξ).trans h.2⟩
end perm

section sub
variable {M : ℕ} {c τ : Qb} {X : Scheme.{0}} {i : X ⟶ Proj (HomogeneousGrading₂ Qb M)}

theorem sub_cast {ξ ξ' : Fin (M + 1) → Qb} {p p' : Equiv.Perm (Fin (M + 1))} {α : X ⟶ X} (h : IsSub i ξ p α)
    (e1 : ξ = ξ') (e2 : p = p') : IsSub i ξ' p' α := e1 ▸ e2 ▸ h

theorem sub_h (H : Hyp M (dwF M c τ) i) {ξ : Fin (M + 1) → Qb} (hξ : ξ ∈ DiagonalRootsProdOne M) :
    IsSub i ξ 1 ((hAct i (RingHom.id Qb)).h ξ) := by
  have h0 : ∀ k, ξ k ≠ 0 := fun k e => by
    have := hξ.1 k
    rw [e, zero_pow (Nat.succ_ne_zero _)] at this
    exact zero_ne_one this
  exact isSub_substitution_hypersurface₂ H (fun k => Units.mk0 (ξ k) (h0 k)) 1 1 fun B _ φ a =>
    eval_dworkForm_diagonal_substitution c τ _ (fun k => hξ.1 k) hξ.2 φ a

theorem sub_p (H : Hyp M (dwF M c τ) i) (b : ZMod (M + 1)) :
    IsSub i (fun _ => 1) (pm M b) ((hAct i (RingHom.id Qb)).p b) :=
  isSub_substitution_hypersurface₂ H (fun _ => 1) (pm M b) 1 fun B _ φ a => eval_dworkForm_perm_substitution c τ (pm M b) (mulPerm_zero₃ b) φ a
end sub

section lat
variable (l : ℕ) [Fact l.Prime] {X : Scheme.{0}} {r : ℕ}

theorem algebraMap_padicInt_mem_integers₃ (z : ℤ_[l]) : algebraMap ℚ_[l] (Ql l) (z : ℚ_[l]) ∈ Ol l := by
  refine (Valuation.mem_valuationSubring_iff _ _).2 ?_
  rw [PadicAlgCl.valuation_def]
  have : ‖algebraMap ℚ_[l] (Ql l) (z : ℚ_[l])‖ ≤ 1 :=
    (PadicAlgCl.norm_extends l (z : ℚ_[l])).trans_le (PadicInt.norm_le_one z)
  exact NNReal.coe_le_coe.1 (by simpa using this)

theorem pure_eq (s : Ql l) (q : ℚ_[l]) (t : EtaleCohomologyTheory.IntegralAdicCohomology l X r) :
    (s ⊗ₜ[ℚ_[l]] (show (EtaleCohomologyTheory.W l).H X r from q ⊗ₜ[ℤ_[l]] t) : V l X r) =
      (s * algebraMap ℚ_[l] (Ql l) q) • gen l t := by
  have e : (show (EtaleCohomologyTheory.W l).H X r from q ⊗ₜ[ℤ_[l]] t) =
      q • (show (EtaleCohomologyTheory.W l).H X r from (1 : ℚ_[l]) ⊗ₜ[ℤ_[l]] t) := by
    show q ⊗ₜ[ℤ_[l]] t = q • ((1 : ℚ_[l]) ⊗ₜ[ℤ_[l]] t)
    rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
  rw [e, ← TensorProduct.smul_tmul, gen, TensorProduct.smul_tmul', smul_eq_mul, mul_one, Algebra.smul_def, mul_comm]

theorem gen_smul (z : ℤ_[l]) (t : EtaleCohomologyTheory.IntegralAdicCohomology l X r) :
    gen l (z • t) = algebraMap ℚ_[l] (Ql l) (z : ℚ_[l]) • gen l t := by
  have e : (show (EtaleCohomologyTheory.W l).H X r from (1 : ℚ_[l]) ⊗ₜ[ℤ_[l]] (z • t)) =
      (show (EtaleCohomologyTheory.W l).H X r from (z : ℚ_[l]) ⊗ₜ[ℤ_[l]] t) := by
    show (1 : ℚ_[l]) ⊗ₜ[ℤ_[l]] (z • t) = (z : ℚ_[l]) ⊗ₜ[ℤ_[l]] t
    rw [← TensorProduct.smul_tmul, Algebra.smul_def, mul_one]
    rfl
  have := pure_eq l 1 (z : ℚ_[l]) t
  rw [one_mul] at this
  rw [← this, gen, e]

theorem gen_add (s t : EtaleCohomologyTheory.IntegralAdicCohomology l X r) : gen l (s + t) = gen l s + gen l t := by
  have e : (show (EtaleCohomologyTheory.W l).H X r from (1 : ℚ_[l]) ⊗ₜ[ℤ_[l]] (s + t)) =
      (show (EtaleCohomologyTheory.W l).H X r from (1 : ℚ_[l]) ⊗ₜ[ℤ_[l]] s) + (show (EtaleCohomologyTheory.W l).H X r from (1 : ℚ_[l]) ⊗ₜ[ℤ_[l]] t) :=
    TensorProduct.tmul_add _ _ _
  rw [gen, e, TensorProduct.tmul_add]
  rfl

theorem gen_zero : gen l (0 : EtaleCohomologyTheory.IntegralAdicCohomology l X r) = 0 := by
  have e : (show (EtaleCohomologyTheory.W l).H X r from (1 : ℚ_[l]) ⊗ₜ[ℤ_[l]] (0 : EtaleCohomologyTheory.IntegralAdicCohomology l X r)) = 0 := TensorProduct.tmul_zero _ _
  rw [gen, e, TensorProduct.tmul_zero]

theorem lat_gen (t : EtaleCohomologyTheory.IntegralAdicCohomology l X r) : gen l t ∈ Lat l X r := Submodule.subset_span ⟨t, rfl⟩

theorem lat_fg [Module.Finite ℤ_[l] (EtaleCohomologyTheory.IntegralAdicCohomology l X r)] : (Lat l X r).FG := by
  obtain ⟨S, hS⟩ := (Module.Finite.fg_top : (⊤ : Submodule ℤ_[l] (EtaleCohomologyTheory.IntegralAdicCohomology l X r)).FG)
  refine ⟨S.image (gen l), le_antisymm (Submodule.span_le.2 ?_) (Submodule.span_le.2 ?_)⟩
  · intro v hv
    obtain ⟨t, _, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hv)
    exact lat_gen l t
  · rintro v ⟨t, rfl⟩
    have ht : t ∈ Submodule.span ℤ_[l] (S : Set (EtaleCohomologyTheory.IntegralAdicCohomology l X r)) := hS ▸ Submodule.mem_top
    show gen l t ∈ _
    induction ht using Submodule.span_induction with
    | mem x h => exact Submodule.subset_span (Finset.mem_coe.2 (Finset.mem_image_of_mem _ (Finset.mem_coe.1 h)))
    | zero => rw [gen_zero]; exact zero_mem _
    | add x y _ _ hx hy => rw [gen_add]; exact add_mem hx hy
    | smul z x _ hx =>
      rw [gen_smul]
      exact Submodule.smul_mem _ (⟨_, algebraMap_padicInt_mem_integers₃ l z⟩ : Ol l) hx

theorem lat_span : Submodule.span (Ql l) (Lat l X r : Set (V l X r)) = ⊤ := by
  have key : ∀ (w : ℚ_[l] ⊗[ℤ_[l]] EtaleCohomologyTheory.IntegralAdicCohomology l X r) (s : Ql l),
      (s ⊗ₜ[ℚ_[l]] (show (EtaleCohomologyTheory.W l).H X r from w) : V l X r) ∈
        Submodule.span (Ql l) (Lat l X r : Set (V l X r)) := by
    intro w s
    induction w using TensorProduct.induction_on with
    | zero =>
      have e : (show (EtaleCohomologyTheory.W l).H X r from (0 : ℚ_[l] ⊗[ℤ_[l]] EtaleCohomologyTheory.IntegralAdicCohomology l X r)) = 0 := rfl
      rw [e, TensorProduct.tmul_zero]
      exact zero_mem _
    | tmul q t =>
      rw [pure_eq]
      exact Submodule.smul_mem _ _ (Submodule.subset_span (lat_gen l t))
    | add a b ha hb =>
      have e : (show (EtaleCohomologyTheory.W l).H X r from a + b) = (show (EtaleCohomologyTheory.W l).H X r from a) + (show (EtaleCohomologyTheory.W l).H X r from b) := rfl
      rw [e, TensorProduct.tmul_add]
      exact add_mem ha hb
  refine eq_top_iff.2 fun x _ => ?_
  induction x using TensorProduct.induction_on with
  | zero => exact zero_mem _
  | tmul s w => exact key w s
  | add a b ha hb => exact add_mem (ha trivial) (hb trivial)
end lat
end CohomologyLatticePullback

open SymmetrisedCharLattice CohomologyLatticePullback in
theorem dwork_cohomology_system_Qbar : T.DworkCohomologyIsSystem := by
  intro l _ M n u c τ X i hM hp hl hc hτ H
  have hu : IsUnit (((M + 1 : ℕ)) : Qb) := (Nat.cast_ne_zero.2 (Nat.succ_ne_zero M)).isUnit
  have hcr := (dworkFormJacobianCriterion_holds₂ Qb M hM).1 c τ
  have sp : UnitarySimilitudeShimura.SP (M - 1) (i ≫ ProjSpace.π Qb M) :=
    hypersurfaceSmoothProjective_holds₂ Qb M (M + 1) _ X i hM (Nat.succ_pos _) hcr.1 H (hcr.2 hu hc.isUnit (sub_ne_zero.2 hτ).isUnit)
  refine ⟨sp, fun r => ?_⟩
  have hT := (EtaleCohomologyTheory.allFin_of_smoothProper (l := l) sp).fg r
  have hF : Module.Finite ℚ_[l] ((EtaleCohomologyTheory.W l).H X r) := ((EtaleCohomologyTheory.weilCoh l).fin _ _ sp).1 r
  exact
  { par := hp
    lN := hl
    fd := Module.Finite.base_change ℚ_[l] (Ql l) _
    fg := lat_fg l
    span := lat_span l
    D1 := by
      rw [sub_uniq H.1 (sub_h H one_mem) sub_id]
      exact cohomologyPullback_id₂ l X r
    Dm := fun ξ hξ ξ' hξ' => by
      rw [← cohomologyPullback_comp₂]
      exact congrArg (pb l · r) (sub_uniq H.1 (sub_h H (mul_mem_diagonalGroup₂ hξ hξ'))
        (sub_cast (sub_comp (sub_h H hξ) (sub_h H hξ')) (funext fun k => mul_comm _ _) (mul_one _)))
    DL := fun ξ _ v hv => pullback_mem_lattice₂ l _ r v hv
    P1 := by
      have h := sub_p H (1 : ZMod (M + 1))
      rw [pm_one] at h
      rw [sub_uniq H.1 h sub_id]
      exact cohomologyPullback_id₂ l X r
    Pm := fun b b' hb hb' => by
      have ub := isUnit_of_memPowersMod_succ hp hb
      have ub' := isUnit_of_memPowersMod_succ hp hb'
      rw [← cohomologyPullback_comp₂]
      exact congrArg (pb l · r) (sub_uniq H.1 (sub_cast (sub_p H (b * b')) (funext fun k => (mul_one _).symm) (mulPerm_mul₂ ub ub'))
        (sub_comp (sub_p H b) (sub_p H b')))
    PermMemAllRanks := fun b _ v hv => pullback_mem_lattice₂ l _ r v hv
    PD := fun b hb ξ hξ => by
      rw [← cohomologyPullback_comp₂, ← cohomologyPullback_comp₂]
      exact congrArg (pb l · r) (sub_uniq H.1
        (sub_cast (sub_comp (sub_h H hξ) (sub_p H b)) rfl (one_mul _))
        (sub_cast (sub_comp (sub_p H b) (sub_h H (comp_perm_mem_diagonalGroup₂ hξ (pm M b))))
          (funext fun k => by simp) (mul_one _))) }
end DworkFamily.DworkGeometryAllRanks
end
end
section

open CategoryTheory Limits AlgebraicGeometry MvPolynomial EtaleCohomologyTheory.CoefficientVectorLinearForm CharactersWithLocalConditions AutomorphyLiftingStatement IsDedekindDomain
open scoped Classical
noncomputable section
namespace DworkFamily.DworkGeometryAllRanks
attribute [local instance] MvPolynomial.gradedAlgebra
namespace T
open SymmetrisedCharLattice
def FibreGaloisActionProperties : Prop := ∀ (l : ℕ) [Fact l.Prime] {M : ℕ} (hM : 1 ≤ M) (n u : ℕ) (c τ : Qb), DworkFamily.IsDworkParameterAnyRank (M + 1) n u →
  (∀ g ∈ Gal (k0 (M := M) n u c τ), ActsByPermSubstitution (iq hM n u c τ) (iq hM n u c τ) (g : Qb →+* Qb) (fun _ => 1) 1 (gm hM n u c τ g)) ∧
  (∀ g ∈ Gal (k0 (M := M) n u c τ), ∀ g' ∈ Gal (k0 (M := M) n u c τ),
    gm hM n u c τ (g * g') = gm hM n u c τ g ≫ gm hM n u c τ g') ∧
  gm hM n u c τ 1 = 𝟙 _ ∧
  ∀ g ∈ Gal (k0 (M := M) n u c τ), ∀ s, DworkFamily.ActsOnRootsOfUnityByPow (M + 1) g s → ∀ r, Nrm l n u
    (fun ξ => pb l ((fA hM n u c τ).h ξ) r) (fun b => pb l ((fA hM n u c τ).p b) r) s (pb l (gm hM n u c τ g) r)
def FibreScalingProperties : Prop := ∀ (l : ℕ) [Fact l.Prime] {M : ℕ} (hM : 1 ≤ M) (n u : ℕ) (c : Qb), DworkFamily.IsDworkParameterAnyRank (M + 1) n u → ∀ r,
  (∀ z : Qb, z ^ (M + 1) = 1 → Nrm l n u (fun ξ => pb l ((fA hM n u c 0).h ξ) r) (fun b => pb l ((fA hM n u c 0).p b) r) 1
    (pb l ((fA hM n u c 0).d z) r)) ∧
  pb l ((fA hM n u c 0).d 1) r = LinearMap.id ∧
  (∀ z z' : Qb, z ^ (M + 1) = 1 → z' ^ (M + 1) = 1 →
    pb l ((fA hM n u c 0).d (z * z')) r = pb l ((fA hM n u c 0).d z) r ∘ₗ pb l ((fA hM n u c 0).d z') r) ∧
  ∀ g ∈ Gal (k0 (M := M) n u c 0), ∀ z : Qb, z ^ (M + 1) = 1 →
    pb l (gm hM n u c 0 g) r ∘ₗ pb l ((fA hM n u c 0).d z) r = pb l ((fA hM n u c 0).d (g z)) r ∘ₗ pb l (gm hM n u c 0 g) r
def FibreScalingIsomorphism : Prop := ∀ {M : ℕ} (hM : 1 ≤ M) (n u : ℕ) (c τ lam : Qb), DworkFamily.IsDworkParameterAnyRank (M + 1) n u → c ≠ 0 → lam ≠ 0 →
  ∃ e : geometricDworkFibreAllRanks hM n u c τ ⟶ geometricDworkFibreAllRanks hM n u (c * lam ^ (M + 1)) (τ * lam), IsIso e ∧
    (∀ ξ ∈ DiagonalRootsProdOne M, e ≫ (fA hM n u (c * lam ^ (M + 1)) (τ * lam)).h ξ = (fA hM n u c τ).h ξ ≫ e) ∧
    (∀ b, IsUnit b → e ≫ (fA hM n u (c * lam ^ (M + 1)) (τ * lam)).p b = (fA hM n u c τ).p b ≫ e) ∧
    (∀ g ∈ Gal (k0 (M := M) n u c τ), g ∈ Gal (k0 (M := M) n u (c * lam ^ (M + 1)) (τ * lam)) → g lam = lam →
      gm hM n u c τ g ≫ e = e ≫ gm hM n u (c * lam ^ (M + 1)) (τ * lam) g) ∧
    (τ = 0 → ∀ z : Qb, z ^ (M + 1) = 1 →
      e ≫ (fA hM n u (c * lam ^ (M + 1)) (τ * lam)).d z = (fA hM n u c τ).d z ≫ e) ∧
    (τ = 0 → ∀ g ∈ Gal (k0 (M := M) n u c τ), g ∈ Gal (k0 (M := M) n u (c * lam ^ (M + 1)) (τ * lam)) →
      gm hM n u c τ g ≫ e =
        e ≫ (fA hM n u (c * lam ^ (M + 1)) (τ * lam)).d (lam / g lam) ≫ gm hM n u (c * lam ^ (M + 1)) (τ * lam) g)
def DworkSmoothModel : Prop := ∀ {M : ℕ} (hM : 1 ≤ M) (n u : ℕ) (k : Fld) [FiniteDimensional ℚ k] (c τ : Qb) (P : Ideal Zb)
  (cb τb : Zb ⧸ P), DworkFamily.K0 (M + 1) n u ≤ k → c ∈ k → τ ∈ k → P.IsMaximal → ((M + 1 : ℕ) : Zb) ∉ P →
  DworkFamily.Good (M + 1) P c τ cb τb →
  ∃ (w : HeightOneSpectrum (NumberField.RingOfIntegers k)) (v : UnitarySimilitudeShimura.Over k w) (X' : Scheme.{0})
    (i' : X' ⟶ Proj (HomogeneousGrading₂ (UnitarySimilitudeShimura.LocalizedIntegers w) M)) (c' τ' : UnitarySimilitudeShimura.LocalizedIntegers w)
    (e : UnitarySimilitudeShimura.bc (i' ≫ ProjSpace.π (UnitarySimilitudeShimura.LocalizedIntegers w) M) (UnitarySimilitudeShimura.LocalizedIntegers.toQ w) ⟶ geometricDworkFibreAllRanks hM n u c τ),
    v.P = P ∧ UnitarySimilitudeShimura.LocalizedIntegers.toQ w c' = c ∧ UnitarySimilitudeShimura.LocalizedIntegers.toQ w τ' = τ ∧ Hyp M (dwF M c' τ') i' ∧
    IsUnit c' ∧ IsUnit (τ' ^ (M + 1) - c') ∧ IsUnit ((M + 1 : ℕ) : UnitarySimilitudeShimura.LocalizedIntegers w) ∧
    UnitarySimilitudeShimura.SP (M - 1) (i' ≫ ProjSpace.π (UnitarySimilitudeShimura.LocalizedIntegers w) M) ∧ IsIso e ∧
    (∀ g ∈ Gal k, UnitarySimilitudeShimura.galMap (i' ≫ ProjSpace.π (UnitarySimilitudeShimura.LocalizedIntegers w) M) (UnitarySimilitudeShimura.LocalizedIntegers.toQ w) (g : Qb →+* Qb) ≫ e = e ≫ gm hM n u c τ g) ∧
    ∀ (ξ : Fin (M + 1) → (UnitarySimilitudeShimura.LocalizedIntegers w)ˣ) (α : X' ⟶ X') (hα : α ≫ i' ≫ ProjSpace.π (UnitarySimilitudeShimura.LocalizedIntegers w) M = i' ≫ ProjSpace.π (UnitarySimilitudeShimura.LocalizedIntegers w) M),
      ActsByPermSubstitution i' i' (RingHom.id _) (fun k => (ξ k : UnitarySimilitudeShimura.LocalizedIntegers w)) 1 α →
      (∀ k, UnitarySimilitudeShimura.LocalizedIntegers.toQ w (ξ k) ^ (M + 1) = 1) → τ * ∏ k, UnitarySimilitudeShimura.LocalizedIntegers.toQ w (ξ k) = τ →
      UnitarySimilitudeShimura.bcMap (UnitarySimilitudeShimura.LocalizedIntegers.toQ w) α hα ≫ e = e ≫ sm (iq hM n u c τ) (fun k => UnitarySimilitudeShimura.LocalizedIntegers.toQ w (ξ k)) 1
def SymmetrySystemTransport : Prop := ∀ (l : ℕ) [Fact l.Prime] {M n u : ℕ} {W W' : Type} [AddCommGroup W] [Module (Ql l) W]
  [AddCommGroup W'] [Module (Ql l) W'] {L : Submodule (Ol l) W} {L' : Submodule (Ol l) W'}
  {D : (Fin (M + 1) → Qb) → (W →ₗ[Ql l] W)} {P : ZMod (M + 1) → (W →ₗ[Ql l] W)}
  {D' : (Fin (M + 1) → Qb) → (W' →ₗ[Ql l] W')} {P' : ZMod (M + 1) → (W' →ₗ[Ql l] W')} (j : Qb →+* Ql l) (e : W ≃ₗ[Ql l] W'),
  (∀ v, e v ∈ L' ↔ v ∈ L) → (∀ ξ ∈ DiagonalRootsProdOne M, ∀ v, D' ξ (e v) = e (D ξ v)) →
  (∀ b, DworkFamily.MemPowersMod (M + 1) n u b → ∀ v, P' b (e v) = e (P b v)) →
  (∀ v, e v ∈ SymmetrisedEigenspace₂ l j n u D' P' ↔ v ∈ SymmetrisedEigenspace₂ l j n u D P) ∧ (∀ v, e v ∈ SymmetrisedEigenlattice₂ l j n u L' D' P' ↔ v ∈ SymmetrisedEigenlattice₂ l j n u L D P)
def DworkCohomologySystemOverField : Prop := ∀ (l : ℕ) [Fact l.Prime] {K : Type} [Field K] {M n u : ℕ} (θ : Qb →+* K) (c τ : K) {X : Scheme.{0}}
  (i : X ⟶ Proj (HomogeneousGrading₂ K M)), 1 ≤ M → DworkFamily.IsDworkParameterAnyRank (M + 1) n u → ¬ l ∣ M + 1 → Hyp M (dwF M c τ) i →
  ∀ r, Module.Finite ℤ_[l] (EtaleCohomologyTheory.IntegralAdicCohomology l X r) → FiniteDimensional ℚ_[l] ((EtaleCohomologyTheory.W l).H X r) →
    Sys l n u (Lat l X r) (fun ξ => pb l ((hAct i θ).h ξ) r) (fun b => pb l ((hAct i θ).p b) r)
end T
end DworkFamily.DworkGeometryAllRanks
end
end
section

open CategoryTheory Limits AlgebraicGeometry MvPolynomial EtaleCohomologyTheory.CoefficientVectorLinearForm CharactersWithLocalConditions AutomorphyLiftingStatement TensorProduct
open scoped Classical
noncomputable section
namespace DworkFamily.DworkGeometryAllRanks
attribute [local instance] MvPolynomial.gradedAlgebra
namespace EigenProjectorConjugation
open SymmetrisedCharLattice CohomologyLatticePullback

section lin
variable (l : ℕ) [Fact l.Prime] {M : ℕ} {W W' : Type} [AddCommGroup W] [Module (Ql l) W]
  [AddCommGroup W'] [Module (Ql l) W']

theorem conj_eigenProjector₂ (j : Qb →+* Ql l) (a : Fin (M + 1) → ℕ) {D : (Fin (M + 1) → Qb) → (W →ₗ[Ql l] W)}
    {D' : (Fin (M + 1) → Qb) → (W' →ₗ[Ql l] W')} (e : W ≃ₗ[Ql l] W')
    (h : ∀ ξ ∈ DiagonalRootsProdOne M, ∀ v, D' ξ (e v) = e (D ξ v)) : e.conj (CharacterProjector₂ l j a D) = CharacterProjector₂ l j a D' := by
  have hc : ∀ ξ ∈ DiagonalRootsProdOne M, e.conj (D ξ) = D' ξ := fun ξ hξ => LinearMap.ext fun w => by
    obtain ⟨v, rfl⟩ := e.surjective w
    simp [LinearEquiv.conj_apply, h ξ hξ]
  unfold CharacterProjector₂
  rw [map_smul]
  congr 1
  have h1 := e.conj.toAddEquiv.map_finsum (fun ξ => ∑ᶠ (_ : ξ ∈ DiagonalRootsProdOne M), diagonalCharValue l j a ξ • D ξ)
  refine h1.trans (finsum_congr fun ξ => ?_)
  have h2 := e.conj.toAddEquiv.map_finsum (fun (_ : ξ ∈ DiagonalRootsProdOne M) => diagonalCharValue l j a ξ • D ξ)
  refine Eq.trans h2 (finsum_congr fun hξ => ?_)
  show e.conj (diagonalCharValue l j a ξ • D ξ) = _
  rw [map_smul, hc ξ hξ]

theorem conj_symmetriser₂ {n u : ℕ} {P : ZMod (M + 1) → (W →ₗ[Ql l] W)} {P' : ZMod (M + 1) → (W' →ₗ[Ql l] W')}
    (e : W ≃ₗ[Ql l] W') (h : ∀ b, DworkFamily.MemPowersMod (M + 1) n u b → ∀ v, P' b (e v) = e (P b v)) :
    e.conj (SumOverPowersAllRanks l n u P) = SumOverPowersAllRanks l n u P' := by
  unfold SumOverPowersAllRanks
  rw [map_sum]
  refine Finset.sum_congr rfl fun m hm => LinearMap.ext fun w => ?_
  obtain ⟨v, rfl⟩ := e.surjective w
  simp [LinearEquiv.conj_apply, h _ ⟨m, Finset.mem_range.1 hm, rfl⟩]

theorem conj_app {A : W →ₗ[Ql l] W} {A' : W' →ₗ[Ql l] W'} {e : W ≃ₗ[Ql l] W'} (h : e.conj A = A') (v : W) :
    A' (e v) = e (A v) := by
  subst h
  simp [LinearEquiv.conj_apply]
end lin

section sub
variable {K : Type} [Field K] {M : ℕ} {θ : Qb →+* K} {c τ : K} {X : Scheme.{0}} {i : X ⟶ Proj (HomogeneousGrading₂ K M)}

theorem isSub_congr₂ {ξ ξ' : Fin (M + 1) → K} {p p' : Equiv.Perm (Fin (M + 1))} {α : X ⟶ X} (h : IsSub i ξ p α)
    (e1 : ξ = ξ') (e2 : p = p') : IsSub i ξ' p' α := e1 ▸ e2 ▸ h

theorem isSub_diagonalAction (H : Hyp M (dwF M c τ) i) {ξ : Fin (M + 1) → Qb} (hξ : ξ ∈ DiagonalRootsProdOne M) :
    IsSub i (fun k => θ (ξ k)) 1 ((hAct i θ).h ξ) := by
  have h1 : ∀ k, θ (ξ k) ^ (M + 1) = 1 := fun k => by rw [← map_pow, hξ.1, map_one]
  have h0 : ∀ k, θ (ξ k) ≠ 0 := fun k e => by
    have := h1 k
    rw [e, zero_pow (Nat.succ_ne_zero _)] at this
    exact zero_ne_one this
  exact isSub_substitution_hypersurface₂ H (fun k => Units.mk0 (θ (ξ k)) (h0 k)) 1 1 fun B _ φ a =>
    eval_dworkForm_diagonal_substitution c τ _ h1 (by
      show ∏ k, θ (ξ k) = 1
      rw [← map_prod, hξ.2, map_one]) φ a

theorem isSub_permAction (H : Hyp M (dwF M c τ) i) (b : ZMod (M + 1)) :
    IsSub i (fun _ => 1) (pm M b) ((hAct i θ).p b) :=
  isSub_substitution_hypersurface₂ H (fun _ => 1) (pm M b) 1 fun B _ φ a => eval_dworkForm_perm_substitution c τ (pm M b) (mulPerm_zero₃ b) φ a
end sub
end EigenProjectorConjugation

open SymmetrisedCharLattice EigenProjectorConjugation in
theorem symmetrySystemTransport_holds₂ : T.SymmetrySystemTransport := by
  intro l _ M n u W W' _ _ _ _ L L' D P D' P' j e hL hD hP
  have hE := conj_app l (conj_eigenProjector₂ l j (DworkFamily.labelNat (M + 1) n u) e hD)
  have hS := conj_app l (conj_symmetriser₂ l e hP)
  have key : ∀ v, e v ∈ SymmetrisedEigenspace₂ l j n u D' P' ↔ v ∈ SymmetrisedEigenspace₂ l j n u D P := fun v => by
    constructor
    · rintro ⟨w, hw⟩
      obtain ⟨w, rfl⟩ := e.surjective w
      refine ⟨w, e.injective ?_⟩
      rw [← hw]
      simp only [LinearMap.comp_apply, hE, hS]
    · rintro ⟨w, rfl⟩
      refine ⟨e w, ?_⟩
      simp only [LinearMap.comp_apply, hE, hS]
  refine ⟨key, fun v => ?_⟩
  show e v ∈ L' ∧ e v ∈ SymmetrisedEigenspace₂ l j n u D' P' ↔ v ∈ L ∧ v ∈ SymmetrisedEigenspace₂ l j n u D P
  rw [hL, key]

open SymmetrisedCharLattice CohomologyLatticePullback EigenProjectorConjugation in
theorem dwork_cohomology_system_field : T.DworkCohomologySystemOverField := by
  intro l _ K _ M n u θ c τ X i hM hp hl H r hT hF
  have hh : ∀ {ξ}, ξ ∈ DiagonalRootsProdOne M → IsSub i (fun k => θ (ξ k)) 1 ((hAct i θ).h ξ) := fun h => isSub_diagonalAction H h
  have hq : ∀ b, IsSub i (fun _ => 1) (pm M b) ((hAct i θ).p b) := fun b => isSub_permAction H b
  exact
  { par := hp
    lN := hl
    fd := Module.Finite.base_change ℚ_[l] (Ql l) _
    fg := lat_fg l
    span := lat_span l
    D1 := by
      have h : IsSub i (fun _ => 1) 1 ((hAct i θ).h fun _ => 1) :=
        isSub_congr₂ (hh one_mem) (funext fun _ => map_one θ) rfl
      rw [sub_uniq H.1 h sub_id]
      exact cohomologyPullback_id₂ l X r
    Dm := fun ξ hξ ξ' hξ' => by
      rw [← cohomologyPullback_comp₂]
      have h : IsSub i (fun k => θ ((ξ * ξ') k)) 1 ((hAct i θ).h ξ ≫ (hAct i θ).h ξ') :=
        isSub_congr₂ (sub_comp (hh hξ) (hh hξ')) (funext fun k => by simp [mul_comm]) (mul_one _)
      exact congrArg (pb l · r) (sub_uniq H.1 (hh (mul_mem_diagonalGroup₂ hξ hξ')) h)
    DL := fun ξ _ v hv => pullback_mem_lattice₂ l _ r v hv
    P1 := by
      have h := hq (1 : ZMod (M + 1))
      rw [pm_one] at h
      rw [sub_uniq H.1 h sub_id]
      exact cohomologyPullback_id₂ l X r
    Pm := fun b b' hb hb' => by
      have ub := isUnit_of_memPowersMod_succ hp hb
      have ub' := isUnit_of_memPowersMod_succ hp hb'
      rw [← cohomologyPullback_comp₂]
      have h : IsSub i (fun _ => 1) (pm M (b * b')) ((hAct i θ).p b ≫ (hAct i θ).p b') :=
        isSub_congr₂ (sub_comp (hq b) (hq b')) (funext fun k => by simp) (mulPerm_mul₂ ub ub').symm
      exact congrArg (pb l · r) (sub_uniq H.1 (hq (b * b')) h)
    PermMemAllRanks := fun b _ v hv => pullback_mem_lattice₂ l _ r v hv
    PD := fun b hb ξ hξ => by
      rw [← cohomologyPullback_comp₂, ← cohomologyPullback_comp₂]
      have h1 : IsSub i (fun k => θ (ξ (pm M b k))) (pm M b) ((hAct i θ).h ξ ≫ (hAct i θ).p b) :=
        isSub_congr₂ (sub_comp (hh hξ) (hq b)) (funext fun k => by simp) (one_mul _)
      have h2 : IsSub i (fun k => θ (ξ (pm M b k))) (pm M b)
          ((hAct i θ).p b ≫ (hAct i θ).h fun k => ξ (pm M b k)) :=
        isSub_congr₂ (sub_comp (hq b) (hh (comp_perm_mem_diagonalGroup₂ hξ (pm M b)))) (funext fun k => by simp) (mul_one _)
      exact congrArg (pb l · r) (sub_uniq H.1 h1 h2) }
end DworkFamily.DworkGeometryAllRanks
end
end
section
open CharactersWithLocalConditions AutomorphyLiftingStatement
open scoped Classical
noncomputable section
namespace DworkFamily.DworkGeometryAllRanks
namespace SymmetrisedLatticeStabiliser
open SymmetrisedCharLattice
variable (l : ℕ) [Fact l.Prime] {W W' : Type} [AddCommGroup W] [Module (Ql l) W] [AddCommGroup W']
  [Module (Ql l) W'] {L : Submodule (Ol l) W} {L' : Submodule (Ol l) W'} {m : ℕ}

theorem stab_comp {T T' : W →ₗ[Ql l] W} (h : Stab l L T) (h' : Stab l L T') : Stab l L (T ∘ₗ T') :=
  ⟨h.1.comp h'.1, fun v => (h.2 _).trans (h'.2 v)⟩
theorem stab_id : Stab l L (LinearMap.id : W →ₗ[Ql l] W) := ⟨Function.bijective_id, fun _ => Iff.rfl⟩

theorem latticeMatrix_val₂ (b : Module.Basis (Fin m) (Ol l) L) {T : W →ₗ[Ql l] W} (h : Stab l L T) :
    (mxB l b T).val = LinearMap.toMatrixAlgEquiv b (Stab.eqv l h : L →ₗ[Ol l] L) := by
  unfold mxB
  rw [dif_pos h]
  rfl

theorem eqv_apply {T : W →ₗ[Ql l] W} (h : Stab l L T) (x : L) : ((Stab.eqv l h x : L) : W) = T x := rfl

theorem latticeMatrix_comp₂ (b : Module.Basis (Fin m) (Ol l) L) {T T' : W →ₗ[Ql l] W} (h : Stab l L T) (h' : Stab l L T') :
    mxB l b (T ∘ₗ T') = mxB l b T * mxB l b T' := by
  refine Units.ext ?_
  rw [Units.val_mul, latticeMatrix_val₂ l b (stab_comp l h h'), latticeMatrix_val₂ l b h, latticeMatrix_val₂ l b h', ← map_mul]
  congr 1

theorem latticeMatrix_id₂ (b : Module.Basis (Fin m) (Ol l) L) : mxB l b LinearMap.id = 1 := by
  refine Units.ext ?_
  rw [latticeMatrix_val₂ l b (stab_id l), Units.val_one, ← map_one (LinearMap.toMatrixAlgEquiv b)]
  congr 1

theorem apply_basis_eq_sum_latticeMatrix₂ (b : Module.Basis (Fin m) (Ol l) L) {T : W →ₗ[Ql l] W} (h : Stab l L T) (i : Fin m) :
    T (b i : W) = ∑ k, (((mxB l b T).val k i : Ol l) : Ql l) • (b k : W) := by
  rw [latticeMatrix_val₂ l b h]
  have h2 := congrArg (Subtype.val) (b.sum_repr (Stab.eqv l h (b i)))
  rw [eqv_apply] at h2
  rw [← h2, Submodule.coe_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [LinearMap.toMatrixAlgEquiv_apply]
  rfl

def latE (e : W ≃ₗ[Ql l] W') (he : ∀ v, e v ∈ L' ↔ v ∈ L) : L ≃ₗ[Ol l] L' :=
  LinearEquiv.ofBijective
    (((e : W →ₗ[Ql l] W').restrictScalars (Ol l)).restrict fun v hv => (he v).2 hv)
    ⟨fun x y h => Subtype.ext (e.injective (congrArg Subtype.val h)), fun y =>
      ⟨⟨e.symm y, (he _).1 (by simp)⟩, Subtype.ext (by
        show e (e.symm y) = y
        simp)⟩⟩
theorem latticeEquiv_apply₂ (e : W ≃ₗ[Ql l] W') (he : ∀ v, e v ∈ L' ↔ v ∈ L) (x : L) :
    ((latE l e he x : L') : W') = e x := rfl

theorem stab_conj (e : W ≃ₗ[Ql l] W') (he : ∀ v, e v ∈ L' ↔ v ∈ L) {T : W →ₗ[Ql l] W} {T' : W' →ₗ[Ql l] W'}
    (h : Stab l L T) (hT : ∀ v, T' (e v) = e (T v)) : Stab l L' T' := by
  have h1 : ∀ v, T' v = e (T (e.symm v)) := fun v => by rw [← hT]; simp
  refine ⟨⟨fun x y hxy => ?_, fun y => ?_⟩, fun v => ?_⟩
  · rw [h1, h1] at hxy
    exact e.symm.injective (h.1.1 (e.injective hxy))
  · obtain ⟨x, hx⟩ := h.1.2 (e.symm y)
    exact ⟨e x, by rw [hT, hx]; simp⟩
  · rw [h1, he, h.2]
    conv_rhs => rw [← e.apply_symm_apply v, he]

theorem repr_equiv (b : Module.Basis (Fin m) (Ol l) L) (b' : Module.Basis (Fin m) (Ol l) L') (x : L) :
    b'.repr (b.equiv b' (Equiv.refl _) x) = b.repr x := by
  simp [Module.Basis.equiv]

theorem mat_transport (b : Module.Basis (Fin m) (Ol l) L) (b' : Module.Basis (Fin m) (Ol l) L')
    (f : L →ₗ[Ol l] L) :
    LinearMap.toMatrixAlgEquiv b' (((b.equiv b' (Equiv.refl _)) : L →ₗ[Ol l] L') ∘ₗ f ∘ₗ
      (((b.equiv b' (Equiv.refl _)).symm : L' ≃ₗ[Ol l] L) : L' →ₗ[Ol l] L)) = LinearMap.toMatrixAlgEquiv b f := by
  ext i k
  rw [LinearMap.toMatrixAlgEquiv_apply, LinearMap.toMatrixAlgEquiv_apply]
  have h : (b.equiv b' (Equiv.refl _)).symm (b' k) = b k := by
    rw [LinearEquiv.symm_apply_eq, Module.Basis.equiv_apply]
    rfl
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, h, repr_equiv]

theorem mat_units (b' : Module.Basis (Fin m) (Ol l) L') (g : L' ≃ₗ[Ol l] L') :
    ∃ X : GL (Fin m) (Ol l), X.val = LinearMap.toMatrixAlgEquiv b' (g : L' →ₗ[Ol l] L') ∧
      (X⁻¹).val = LinearMap.toMatrixAlgEquiv b' (g.symm : L' →ₗ[Ol l] L') := by
  refine ⟨⟨_, _, ?_, ?_⟩, rfl, rfl⟩
  · rw [← map_mul, ← map_one (LinearMap.toMatrixAlgEquiv b')]
    congr 1
    exact LinearMap.ext fun x => g.apply_symm_apply x
  · rw [← map_mul, ← map_one (LinearMap.toMatrixAlgEquiv b')]
    congr 1
    exact LinearMap.ext fun x => g.symm_apply_apply x
end SymmetrisedLatticeStabiliser

open SymmetrisedCharLattice SymmetrisedLatticeStabiliser in
theorem latticeMatrixMultiplicativity_holds₂ : T.LatticeMatrixMultiplicativity := by
  intro l _ W W' _ _ _ _ L L' m b b'
  refine ⟨fun T T' h h' => latticeMatrix_comp₂ l b h h', latticeMatrix_id₂ l b, fun T h i => apply_basis_eq_sum_latticeMatrix₂ l b h i, fun e he => ?_⟩
  obtain ⟨X, hX, hX'⟩ := mat_units l b' ((b.equiv b' (Equiv.refl _)).symm.trans (latE l e he))
  refine ⟨X, fun T T' h hT => ?_⟩
  have h' := stab_conj l e he h hT
  refine Units.ext ?_
  rw [Units.val_mul, Units.val_mul, hX, hX', latticeMatrix_val₂ l b' h', latticeMatrix_val₂ l b h, ← mat_transport l b b', ← map_mul,
    ← map_mul]
  congr 1
  refine LinearMap.ext fun x => Subtype.ext ?_
  obtain ⟨z, rfl⟩ := (latE l e he).surjective x
  generalize b.equiv b' (Equiv.refl _) = c
  have e1 : (c.symm ≪≫ₗ latE l e he).symm (latE l e he z) = c z := by
    rw [LinearEquiv.symm_apply_eq, LinearEquiv.trans_apply, c.symm_apply_apply]
  change T' ((latE l e he z : L') : W') = ((latE l e he (c.symm (c (Stab.eqv l h (c.symm
    ((c.symm ≪≫ₗ latE l e he).symm (latE l e he z)))))) : L') : W')
  rw [e1, c.symm_apply_apply, c.symm_apply_apply, latticeEquiv_apply₂, latticeEquiv_apply₂, eqv_apply, hT]
end DworkFamily.DworkGeometryAllRanks
end
end
section
open CharactersWithLocalConditions AutomorphyLiftingStatement
open scoped Classical
noncomputable section
namespace DworkFamily.DworkGeometryAllRanks
namespace SymmetrisedLatticeStabiliser
open SymmetrisedCharLattice
section grp
variable {M n u : ℕ}

theorem memPowersMod_pow_of_parX (p : DworkFamily.IsDworkParameterAnyRank (M + 1) n u) (i : ℕ) : DworkFamily.MemPowersMod (M + 1) n u ((u : ZMod (M + 1)) ^ i) :=
  ⟨i % n, Nat.mod_lt _ p.np.pos, by rw [← p.ord, pow_mod_orderOf]⟩
theorem memPowersMod_succ_mul (p : DworkFamily.IsDworkParameterAnyRank (M + 1) n u) {b b' : ZMod (M + 1)} (hb : DworkFamily.MemPowersMod (M + 1) n u b)
    (hb' : DworkFamily.MemPowersMod (M + 1) n u b') : DworkFamily.MemPowersMod (M + 1) n u (b * b') := by
  obtain ⟨i, -, rfl⟩ := hb
  obtain ⟨i', -, rfl⟩ := hb'
  rw [← pow_add]
  exact memPowersMod_pow_of_parX p _
theorem memPowersMod_of_mul_eq_one₂ (p : DworkFamily.IsDworkParameterAnyRank (M + 1) n u) {s s' : ZMod (M + 1)} (hs : DworkFamily.MemPowersMod (M + 1) n u s) (h : s * s' = 1) :
    DworkFamily.MemPowersMod (M + 1) n u s' := by
  obtain ⟨i, hi, rfl⟩ := hs
  have h1 : (u : ZMod (M + 1)) ^ (n - i) * (u : ZMod (M + 1)) ^ i = 1 := by
    rw [← pow_add, Nat.sub_add_cancel hi.le, ← p.ord, pow_orderOf_eq_one]
  have h2 : s' = (u : ZMod (M + 1)) ^ (n - i) := by
    calc s' = ((u : ZMod (M + 1)) ^ (n - i) * (u : ZMod (M + 1)) ^ i) * s' := by rw [h1, one_mul]
      _ = _ := by rw [mul_assoc, h, mul_one]
  rw [h2]
  exact memPowersMod_pow_of_parX p _

theorem mul_label_of_mul_eq_one (p : DworkFamily.IsDworkParameterAnyRank (M + 1) n u) {s s' : ZMod (M + 1)} (hs : DworkFamily.MemPowersMod (M + 1) n u s)
    (hs' : DworkFamily.MemPowersMod (M + 1) n u s') (h : s * s' = 1) (k : ZMod (M + 1)) :
    s' * DworkFamily.lab (M + 1) n u k = DworkFamily.lab (M + 1) n u (s' * k) := by
  have hk1 : k = s * (s' * k) := by rw [← mul_assoc, h, one_mul]
  unfold DworkFamily.lab
  by_cases hk : k = 0 ∨ DworkFamily.MemPowersMod (M + 1) n u k
  · have hk' : s' * k = 0 ∨ DworkFamily.MemPowersMod (M + 1) n u (s' * k) :=
      hk.imp (fun h0 => by rw [h0, mul_zero]) (memPowersMod_succ_mul p hs')
    rw [if_pos hk, if_pos hk', mul_zero]
  · have hk' : ¬ (s' * k = 0 ∨ DworkFamily.MemPowersMod (M + 1) n u (s' * k)) := fun h' =>
      hk (h'.imp (fun h0 => by rw [hk1, h0, mul_zero]) (fun h0 => by rw [hk1]; exact memPowersMod_succ_mul p hs h0))
    rw [if_neg hk, if_neg hk']

abbrev zc (k : Fin (M + 1)) : ZMod (M + 1) := (k.val : ZMod (M + 1))

theorem natCast_labelNat (k : Fin (M + 1)) : ((DworkFamily.labelNat (M + 1) n u k : ℕ) : ZMod (M + 1)) =
    DworkFamily.lab (M + 1) n u (zc k) := by
  unfold DworkFamily.labelNat
  rw [ZMod.natCast_zmod_val]

theorem cast_mulPerm_apply {b : ZMod (M + 1)} (h : IsUnit b) (k : Fin (M + 1)) :
    zc (pm M b k) = b * zc k := natCast_mulPerm_val h k

theorem pow_congr' {R : Type} [Monoid R] {N : ℕ} [NeZero N] {z : R} (hz : z ^ N = 1) {x y : ℕ}
    (h : (x : ZMod N) = y) : z ^ x = z ^ y := by
  have h1 := (ZMod.natCast_eq_natCast_iff' x y N).1 h
  rw [← Nat.div_add_mod x N, ← Nat.div_add_mod y N, pow_add, pow_add, pow_mul, pow_mul, hz, one_pow, one_pow, h1]

theorem hg_finite : (DiagonalRootsProdOne M).Finite := by
  have h : {z : Qb | z ^ (M + 1) = 1}.Finite := by
    refine (Polynomial.nthRootsFinset (M + 1) (1 : Qb)).finite_toSet.subset fun z hz => ?_
    simpa [Polynomial.mem_nthRootsFinset (Nat.succ_pos M)] using hz
  exact (Set.Finite.pi' fun _ => h).subset fun ξ hξ k => hξ.1 k

theorem hg_one : (fun _ => 1 : Fin (M + 1) → Qb) ∈ DiagonalRootsProdOne M := ⟨fun _ => one_pow _, by simp⟩

theorem hg_perm {ξ : Fin (M + 1) → Qb} (h : ξ ∈ DiagonalRootsProdOne M) (e : Equiv.Perm (Fin (M + 1))) :
    (fun k => ξ (e k)) ∈ DiagonalRootsProdOne M :=
  ⟨fun k => h.1 _, by rw [Equiv.prod_comp e ξ]; exact h.2⟩
theorem hg_pow {ξ : Fin (M + 1) → Qb} (h : ξ ∈ DiagonalRootsProdOne M) (c : ℕ) : (fun k => ξ k ^ c) ∈ DiagonalRootsProdOne M :=
  ⟨fun k => by rw [← pow_mul, mul_comm, pow_mul, h.1, one_pow], by rw [Finset.prod_pow, h.2, one_pow]⟩

theorem sum_shift {A : Type} [AddCommGroup A] (f : ℕ → A) (hf : ∀ m, f (m + n) = f m) (i : ℕ) :
    ∑ m ∈ Finset.range n, f (m + i) = ∑ m ∈ Finset.range n, f m := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [← ih]
    have h1 : ∑ m ∈ Finset.range (n + 1), f (m + i) = ∑ m ∈ Finset.range n, f (m + i) + f (n + i) :=
      Finset.sum_range_succ _ n
    have h2 : ∑ m ∈ Finset.range (n + 1), f (m + i) = ∑ m ∈ Finset.range n, f (m + 1 + i) + f (0 + i) :=
      Finset.sum_range_succ' _ n
    have h3 : f (n + i) = f (0 + i) := by rw [add_comm n i, hf, zero_add]
    rw [h1, h3] at h2
    have h4 := add_right_cancel h2
    rw [h4]
    exact Finset.sum_congr rfl fun m _ => by congr 1; ring
end grp

section chi
variable (l : ℕ) [Fact l.Prime] {M n u : ℕ} (j : Qb →+* Ql l)

theorem characterValue_perm_pow_invariant (p : DworkFamily.IsDworkParameterAnyRank (M + 1) n u) {s s' : ZMod (M + 1)} (hs : DworkFamily.MemPowersMod (M + 1) n u s)
    (hs' : DworkFamily.MemPowersMod (M + 1) n u s') (h : s * s' = 1) {ξ : Fin (M + 1) → Qb} (hξ : ξ ∈ DiagonalRootsProdOne M) :
    diagonalCharValue l j (DworkFamily.labelNat (M + 1) n u) (fun k => ξ (pm M s' k) ^ s'.val) = diagonalCharValue l j (DworkFamily.labelNat (M + 1) n u) ξ := by
  have hu : IsUnit s' := IsUnit.of_mul_eq_one _ (by rw [mul_comm]; exact h)
  unfold diagonalCharValue
  rw [← Equiv.prod_comp (pm M s') (fun k => j (ξ k) ^ DworkFamily.labelNat (M + 1) n u k)]
  refine Finset.prod_congr rfl fun k _ => ?_
  rw [map_pow, ← pow_mul]
  refine pow_congr' (N := M + 1) (by rw [← map_pow, hξ.1, map_one]) ?_
  rw [Nat.cast_mul, ZMod.natCast_zmod_val, natCast_labelNat, natCast_labelNat, mul_label_of_mul_eq_one p hs hs' h, cast_mulPerm_apply hu]

theorem characterValue_ne_zero (a : Fin (M + 1) → ℕ) {ξ : Fin (M + 1) → Qb} (hξ : ξ ∈ DiagonalRootsProdOne M) : diagonalCharValue l j a ξ ≠ 0 := by
  unfold diagonalCharValue
  refine Finset.prod_ne_zero_iff.2 fun k _ => pow_ne_zero _ fun h0 => ?_
  have h1 : ξ k = 0 := by simpa using h0
  have h2 := hξ.1 k
  rw [h1, zero_pow (Nat.succ_ne_zero M)] at h2
  exact zero_ne_one h2

variable {W : Type} [AddCommGroup W] [Module (Ql l) W]

theorem E_fix (a : Fin (M + 1) → ℕ) (D : (Fin (M + 1) → Qb) → (W →ₗ[Ql l] W)) {v : W}
    (hv : ∀ ξ ∈ DiagonalRootsProdOne M, D ξ v = (diagonalCharValue l j a ξ)⁻¹ • v) : CharacterProjector₂ l j a D v = v := by
  unfold CharacterProjector₂
  rw [finsum_mem_eq_finite_toFinset_sum _ hg_finite, LinearMap.smul_apply, LinearMap.sum_apply]
  have h1 : ∀ ξ ∈ (hg_finite (M := M)).toFinset, (diagonalCharValue l j a ξ • D ξ) v = v := fun ξ hξ => by
    have hξ' : ξ ∈ DiagonalRootsProdOne M := by simpa using hξ
    rw [LinearMap.smul_apply, hv ξ hξ', smul_smul, mul_inv_cancel₀ (characterValue_ne_zero l j a hξ'), one_smul]
  rw [Finset.sum_congr rfl h1, Finset.sum_const, ← Nat.cast_smul_eq_nsmul (Ql l), smul_smul,
    Nat.card_coe_set_eq, Set.ncard_eq_toFinset_card _ hg_finite]
  have h2 : (((hg_finite (M := M)).toFinset.card : ℕ) : Ql l) ≠ 0 := by
    refine Nat.cast_ne_zero.2 (Finset.card_ne_zero.2 ⟨fun _ => 1, ?_⟩)
    exact (Set.Finite.mem_toFinset _).2 hg_one
  rw [inv_mul_cancel₀ h2, one_smul]
end chi
end SymmetrisedLatticeStabiliser
end DworkFamily.DworkGeometryAllRanks
end
end
section
open CharactersWithLocalConditions AutomorphyLiftingStatement
open scoped Classical
noncomputable section
namespace DworkFamily.DworkGeometryAllRanks
namespace SymmetrisedLatticeStabiliser
open SymmetrisedCharLattice
section tr
variable {K W : Type} [Field K] [AddCommGroup W] [Module K W] [FiniteDimensional K W] {m : ℕ}

theorem trace_abs (E S T : W →ₗ[K] W) (b : Fin m → W) (c : Matrix (Fin m) (Fin m) K)
    (hEE : ∀ v, E (E v) = E v) (hES : ∀ v, E v = v → E (S v) = v)
    (hli : LinearIndependent K b) (hsp : Submodule.span K (Set.range b) = LinearMap.range (S ∘ₗ E))
    (hT : ∀ i, T (E (b i)) = ∑ k, c k i • E (b k)) (hSw : ∀ i, S (E (b i)) = b i) :
    c.trace = LinearMap.trace K W (T ∘ₗ E) := by
  let A : (Fin m → K) →ₗ[K] W := Fintype.linearCombination K fun i => E (b i)
  have hA : ∀ x, A x = ∑ i, x i • E (b i) := fun x => Fintype.linearCombination_apply K _ x
  let Bs := Module.Basis.span hli
  let φ : W →ₗ[K] Submodule.span K (Set.range b) :=
    (S ∘ₗ E).codRestrict _ fun v => by rw [hsp]; exact ⟨v, rfl⟩
  have hφ : ∀ v, (φ v : W) = S (E v) := fun v => rfl
  let B : W →ₗ[K] (Fin m → K) := Bs.equivFun.toLinearMap ∘ₗ φ
  have hBv : ∀ v, S (E v) = ∑ i, B v i • b i := fun v => by
    have h1 := congrArg Subtype.val (Bs.sum_equivFun (φ v))
    rw [Submodule.coe_sum] at h1
    rw [← hφ, ← h1]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Submodule.coe_smul, Module.Basis.span_apply]
    rfl
  have hEA : ∀ v, E v = A (B v) := fun v => by
    have h1 := congrArg E (hBv v)
    rw [hES _ (hEE v), map_sum] at h1
    rw [h1, hA]
    exact Finset.sum_congr rfl fun i _ => map_smul _ _ _
  have hBA : B ∘ₗ A = LinearMap.id := by
    refine LinearMap.ext fun x => ?_
    have h1 : φ (A x) = Bs.equivFun.symm x := by
      refine Subtype.ext ?_
      rw [hφ, hA, Module.Basis.equivFun_symm_apply, map_sum, map_sum, Submodule.coe_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_smul, map_smul, hEE, hSw, Submodule.coe_smul, Module.Basis.span_apply]
    show Bs.equivFun (φ (A x)) = x
    rw [h1, LinearEquiv.apply_symm_apply]
  have hTE : T ∘ₗ E = A ∘ₗ (c.toLin' ∘ₗ B) := by
    refine LinearMap.ext fun v => ?_
    have hC : ∀ (y : Fin m → K) k, (c.toLin' y) k = ∑ i, c k i * y i := fun y k => rfl
    show T (E v) = A (c.toLin' (B v))
    rw [hEA v, hA, hA, map_sum]
    simp only [map_smul, hT, hC, Finset.smul_sum, Finset.sum_smul, smul_smul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun i _ => ?_
    rw [mul_comm]
  rw [hTE, LinearMap.trace_comp_comm', LinearMap.comp_assoc, hBA, LinearMap.comp_id, Matrix.trace_toLin'_eq]
end tr

section main
variable (l : ℕ) [Fact l.Prime] {M n u : ℕ} {W : Type} [AddCommGroup W] [Module (Ql l) W]
  {L : Submodule (Ol l) W} {D : (Fin (M + 1) → Qb) → (W →ₗ[Ql l] W)} {P : ZMod (M + 1) → (W →ₗ[Ql l] W)}
  (j : Qb →+* Ql l)

theorem T_eig (hS : Sys l n u L D P)
    (hE3 : ∀ ξ ∈ DiagonalRootsProdOne M, D ξ ∘ₗ CharacterProjector₂ l j (DworkFamily.labelNat (M + 1) n u) D =
      (diagonalCharValue l j (DworkFamily.labelNat (M + 1) n u) ξ)⁻¹ • CharacterProjector₂ l j (DworkFamily.labelNat (M + 1) n u) D)
    {s s' : ZMod (M + 1)} (hs : DworkFamily.MemPowersMod (M + 1) n u s) (hss : s * s' = 1) {G : W →ₗ[Ql l] W}
    (hN : Nrm l n u D P s G) {w : W} (hw : CharacterProjector₂ l j (DworkFamily.labelNat (M + 1) n u) D w = w) :
    CharacterProjector₂ l j (DworkFamily.labelNat (M + 1) n u) D (P s' (G w)) = P s' (G w) := by
  have p := hS.par
  have hs' := memPowersMod_of_mul_eq_one₂ p hs hss
  refine E_fix l j _ D fun ξ hξ => ?_
  have hξ' : (fun k => ξ (pm M s' k)) ∈ DiagonalRootsProdOne M := hg_perm hξ (pm M s')
  have hζ : (fun k => ξ (pm M s' k) ^ s'.val) ∈ DiagonalRootsProdOne M := hg_pow hξ' _
  have h1 : D ξ (P s' (G w)) = P s' (D (fun k => ξ (pm M s' k)) (G w)) :=
    LinearMap.congr_fun (hS.PD s' hs' ξ hξ) (G w)
  have h2 : (fun k => (ξ (pm M s' k) ^ s'.val) ^ s.val) = fun k => ξ (pm M s' k) := by
    funext k
    rw [← pow_mul]
    conv_rhs => rw [← pow_one (ξ (pm M s' k))]
    refine pow_congr' (N := M + 1) (hξ.1 _) ?_
    rw [Nat.cast_mul, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val, mul_comm, hss, Nat.cast_one]
  have h3 : G (D (fun k => ξ (pm M s' k) ^ s'.val) w) = D (fun k => ξ (pm M s' k)) (G w) := by
    have := LinearMap.congr_fun (hN.2 _ hζ) w
    simp only [LinearMap.comp_apply] at this
    rw [h2] at this
    exact this
  have h4 : D (fun k => ξ (pm M s' k) ^ s'.val) w =
      (diagonalCharValue l j (DworkFamily.labelNat (M + 1) n u) (fun k => ξ (pm M s' k) ^ s'.val))⁻¹ • w := by
    have := LinearMap.congr_fun (hE3 _ hζ) w
    rw [LinearMap.comp_apply, hw, LinearMap.smul_apply, hw] at this
    exact this
  rw [h1, ← h3, h4, map_smul, map_smul, characterValue_perm_pow_invariant l j p hs hs' hss hξ]

theorem S_P (hS : Sys l n u L D P) {b : ZMod (M + 1)} (hb : DworkFamily.MemPowersMod (M + 1) n u b) (x : W) :
    SumOverPowersAllRanks l n u P (P b x) = SumOverPowersAllRanks l n u P x := by
  obtain ⟨i, -, rfl⟩ := hb
  have p := hS.par
  unfold SumOverPowersAllRanks
  rw [LinearMap.sum_apply, LinearMap.sum_apply]
  have h1 : ∀ m, P ((u : ZMod (M + 1)) ^ m) (P ((u : ZMod (M + 1)) ^ i) x) = P ((u : ZMod (M + 1)) ^ (m + i)) x :=
    fun m => by
      rw [pow_add, hS.Pm _ _ (memPowersMod_pow_of_parX p m) (memPowersMod_pow_of_parX p i)]
      rfl
  simp only [h1]
  refine sum_shift (fun m => P ((u : ZMod (M + 1)) ^ m) x) (fun m => ?_) i
  have h2 : (u : ZMod (M + 1)) ^ n = 1 := by rw [← p.ord, pow_orderOf_eq_one]
  simp only [pow_add, h2, mul_one]

theorem G_S (hS : Sys l n u L D P) {s : ZMod (M + 1)} {G : W →ₗ[Ql l] W} (hN : Nrm l n u D P s G) (x : W) :
    G (SumOverPowersAllRanks l n u P x) = SumOverPowersAllRanks l n u P (G x) := by
  unfold SumOverPowersAllRanks
  rw [LinearMap.sum_apply, LinearMap.sum_apply, map_sum]
  exact Finset.sum_congr rfl fun m _ => LinearMap.congr_fun (hN.1 _ (memPowersMod_pow_of_parX hS.par m)) x

theorem symmetrised_lattice_map_mem (hS : Sys l n u L D P)
    (hE3 : ∀ ξ ∈ DiagonalRootsProdOne M, D ξ ∘ₗ CharacterProjector₂ l j (DworkFamily.labelNat (M + 1) n u) D =
      (diagonalCharValue l j (DworkFamily.labelNat (M + 1) n u) ξ)⁻¹ • CharacterProjector₂ l j (DworkFamily.labelNat (M + 1) n u) D)
    (hE5 : ∀ v, v ∈ SymmetrisedEigenlattice₂ l j n u L D P ↔ ∃ w ∈ L, CharacterProjector₂ l j (DworkFamily.labelNat (M + 1) n u) D w = w ∧ SumOverPowersAllRanks l n u P w = v)
    {s s' : ZMod (M + 1)} (hs : DworkFamily.MemPowersMod (M + 1) n u s) (hss : s * s' = 1) {G : W →ₗ[Ql l] W}
    (hN : Nrm l n u D P s G) (hGL : ∀ v ∈ L, G v ∈ L) {v : W} (hv : v ∈ SymmetrisedEigenlattice₂ l j n u L D P) :
    G v ∈ SymmetrisedEigenlattice₂ l j n u L D P := by
  obtain ⟨w, hwL, hw, rfl⟩ := (hE5 v).1 hv
  have hs' := memPowersMod_of_mul_eq_one₂ hS.par hs hss
  exact (hE5 _).2 ⟨P s' (G w), hS.PermMemAllRanks s' hs' _ (hGL w hwL), T_eig l j hS hE3 hs hss hN hw,
    by rw [S_P l hS hs', G_S l hS hN]⟩
end main
end SymmetrisedLatticeStabiliser

open SymmetrisedCharLattice SymmetrisedLatticeStabiliser in
theorem symmetrisedLatticeAutTrace_of_free₂ (h1 : T.EigenProjectorBasicFacts) (h2 : T.SymmetrisedLatticeFree) : T.SymmetrisedLatticeAutTrace := by
  intro l _ M n u W _ _ L D P j s s' G G' hS hs hss hN hN' hGG' hG'G hGL hG'L
  obtain ⟨i1, i2, i3, i4, i5⟩ := h1 l j hS
  have p := hS.par
  have hs' := memPowersMod_of_mul_eq_one₂ p hs hss
  have hss' : s' * s = 1 := by rw [mul_comm]; exact hss
  have hc : ∀ v, G (G' v) = v := fun v => LinearMap.congr_fun hGG' v
  have hc' : ∀ v, G' (G v) = v := fun v => LinearMap.congr_fun hG'G v
  have hst : Stab l (SymmetrisedEigenlattice₂ l j n u L D P) G :=
    ⟨⟨fun x y h => by rw [← hc' x, ← hc' y, h], fun y => ⟨G' y, hc y⟩⟩, fun v =>
      ⟨fun h => by
        have := symmetrised_lattice_map_mem l j hS i3 i5 hs' hss' hN' hG'L h
        rwa [hc'] at this, symmetrised_lattice_map_mem l j hS i3 i5 hs hss hN hGL⟩⟩
  refine ⟨hst, fun {m} b => ?_⟩
  obtain ⟨hli, hsp⟩ := (h2 l j hS).2 b
  have := hS.fd
  have hEE : ∀ v, CharacterProjector₂ l j (DworkFamily.labelNat (M + 1) n u) D (CharacterProjector₂ l j (DworkFamily.labelNat (M + 1) n u) D v) =
      CharacterProjector₂ l j (DworkFamily.labelNat (M + 1) n u) D v := fun v => LinearMap.congr_fun i1 v
  have hw : ∀ i, ∃ w ∈ L, CharacterProjector₂ l j (DworkFamily.labelNat (M + 1) n u) D w = w ∧ SumOverPowersAllRanks l n u P w = (b i : W) :=
    fun i => (i5 _).1 (b i).2
  have hEb : ∀ i, SumOverPowersAllRanks l n u P (CharacterProjector₂ l j (DworkFamily.labelNat (M + 1) n u) D (b i : W)) = (b i : W) := fun i => by
    obtain ⟨w, -, hw1, hw2⟩ := hw i
    rw [← hw2, i4 w hw1]
  have hfix : ∀ i, CharacterProjector₂ l j (DworkFamily.labelNat (M + 1) n u) D (P s' (G (CharacterProjector₂ l j (DworkFamily.labelNat (M + 1) n u) D (b i : W)))) =
      P s' (G (CharacterProjector₂ l j (DworkFamily.labelNat (M + 1) n u) D (b i : W))) :=
    fun i => T_eig l j hS i3 hs hss hN (hEE _)
  refine trace_abs _ (SumOverPowersAllRanks l n u P) (P s' ∘ₗ G) (fun i => (b i : W)) _ hEE i4 hli hsp (fun i => ?_) hEb
  have h3 : P s' (G (CharacterProjector₂ l j (DworkFamily.labelNat (M + 1) n u) D (b i : W))) =
      CharacterProjector₂ l j (DworkFamily.labelNat (M + 1) n u) D (G (b i : W)) := by
    conv_rhs => rw [← hEb i, G_S l hS hN, ← S_P l hS hs', i4 _ (hfix i)]
  rw [LinearMap.comp_apply, h3, apply_basis_eq_sum_latticeMatrix₂ l b hst i, map_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [map_smul]
  rfl
end DworkFamily.DworkGeometryAllRanks
end
end
section

open CharactersWithLocalConditions AutomorphyLiftingStatement
open scoped Classical
noncomputable section
namespace DworkFamily.DworkGeometryAllRanks
namespace EigenProjectorAlgebra
open SymmetrisedCharLattice

section H
variable {M : ℕ}

theorem prim (M : ℕ) : ∃ ζ : Qb, IsPrimitiveRoot ζ (M + 1) :=
  HasEnoughRootsOfUnity.exists_primitiveRoot Qb (M + 1)

theorem H_ne {ξ : Fin (M + 1) → Qb} (h : ξ ∈ DiagonalRootsProdOne M) (k) : ξ k ≠ 0 := fun e => by
  have := h.1 k
  rw [e, zero_pow (Nat.succ_ne_zero _)] at this
  exact zero_ne_one this

theorem H_one : (1 : Fin (M + 1) → Qb) ∈ DiagonalRootsProdOne M := ⟨fun _ => by simp, by simp⟩

theorem H_mul {ξ ξ' : Fin (M + 1) → Qb} (h : ξ ∈ DiagonalRootsProdOne M) (h' : ξ' ∈ DiagonalRootsProdOne M) : ξ * ξ' ∈ DiagonalRootsProdOne M :=
  ⟨fun k => by rw [Pi.mul_apply, mul_pow, h.1, h'.1, one_mul], by
    simp only [Pi.mul_apply, Finset.prod_mul_distrib, h.2, h'.2, one_mul]⟩

theorem H_inv {ξ : Fin (M + 1) → Qb} (h : ξ ∈ DiagonalRootsProdOne M) : ξ⁻¹ ∈ DiagonalRootsProdOne M :=
  ⟨fun k => by rw [Pi.inv_apply, inv_pow, h.1, inv_one], by
    simp only [Pi.inv_apply, Finset.prod_inv_distrib, h.2, inv_one]⟩

theorem H_comp {ξ : Fin (M + 1) → Qb} (h : ξ ∈ DiagonalRootsProdOne M) (p : Equiv.Perm (Fin (M + 1))) :
    (fun k => ξ (p k)) ∈ DiagonalRootsProdOne M :=
  ⟨fun k => h.1 _, by rw [Equiv.prod_comp p ξ]; exact h.2⟩

abbrev T (M : ℕ) : Type := ↥(Polynomial.nthRootsFinset (M + 1) (1 : Qb))

theorem T_mem {z : Qb} : z ∈ Polynomial.nthRootsFinset (M + 1) (1 : Qb) ↔ z ^ (M + 1) = 1 :=
  Polynomial.mem_nthRootsFinset (Nat.succ_pos _) _

theorem T_card (M : ℕ) : Nat.card (T M) = M + 1 := by
  obtain ⟨ζ, hζ⟩ := prim M
  rw [Nat.card_eq_fintype_card, Fintype.card_coe, hζ.card_nthRootsFinset]

def Heq (M : ℕ) : DiagonalRootsProdOne M ≃ (Fin M → T M) where
  toFun ξ := fun i => ⟨ξ.1 i.succ, T_mem.2 (ξ.2.1 _)⟩
  invFun η := ⟨Fin.cons (∏ i, (η i : Qb))⁻¹ (fun i => (η i : Qb)), by
    have h1 : ∀ i, (η i : Qb) ^ (M + 1) = 1 := fun i => T_mem.1 (η i).2
    have h2 : ∀ i, (η i : Qb) ≠ 0 := fun i e => by
      have := h1 i
      rw [e, zero_pow (Nat.succ_ne_zero _)] at this
      exact zero_ne_one this
    refine ⟨fun k => ?_, ?_⟩
    · refine Fin.cases ?_ (fun i => ?_) k
      · simp only [Fin.cons_zero, inv_pow, ← Finset.prod_pow, h1, Finset.prod_const_one, inv_one]
      · simpa using h1 i
    · rw [Fin.prod_univ_succ]
      simp only [Fin.cons_zero, Fin.cons_succ]
      exact inv_mul_cancel₀ (Finset.prod_ne_zero_iff.2 fun i _ => h2 i)⟩
  left_inv ξ := by
    refine Subtype.ext (funext fun k => ?_)
    refine Fin.cases ?_ (fun i => ?_) k
    · have h := ξ.2.2
      rw [Fin.prod_univ_succ] at h
      simp only [Fin.cons_zero]
      exact (eq_inv_of_mul_eq_one_left h).symm
    · simp
  right_inv η := by
    funext i
    exact Subtype.ext (by simp)

instance finite_diagonal_symmetry_group (M : ℕ) : Finite (DiagonalRootsProdOne M) := Finite.of_equiv _ (Heq M).symm

theorem diagonalGroup_finite (M : ℕ) : (DiagonalRootsProdOne M).Finite := Set.toFinite _

theorem H_card (M : ℕ) : Nat.card (DiagonalRootsProdOne M) = (M + 1) ^ M := by
  rw [Nat.card_congr (Heq M), Nat.card_fun, T_card, Nat.card_eq_fintype_card, Fintype.card_fin]

def DiagonalGroupFinset (M : ℕ) : Finset (Fin (M + 1) → Qb) := (diagonalGroup_finite M).toFinset

theorem mem_HF {ξ : Fin (M + 1) → Qb} : ξ ∈ DiagonalGroupFinset M ↔ ξ ∈ DiagonalRootsProdOne M := Set.Finite.mem_toFinset _

theorem HF_card (M : ℕ) : (DiagonalGroupFinset M).card = Nat.card (DiagonalRootsProdOne M) := by
  rw [Nat.card_eq_card_finite_toFinset (diagonalGroup_finite M)]; rfl

theorem sum_mulL {X : Type*} [AddCommMonoid X] {ξ0 : Fin (M + 1) → Qb} (h0 : ξ0 ∈ DiagonalRootsProdOne M)
    (f : (Fin (M + 1) → Qb) → X) : ∑ ξ ∈ DiagonalGroupFinset M, f (ξ0 * ξ) = ∑ ξ ∈ DiagonalGroupFinset M, f ξ := by
  refine Finset.sum_nbij' (fun ξ => ξ0 * ξ) (fun ξ => ξ0⁻¹ * ξ) ?_ ?_ ?_ ?_ ?_
  · exact fun ξ h => mem_HF.2 (H_mul h0 (mem_HF.1 h))
  · exact fun ξ h => mem_HF.2 (H_mul (H_inv h0) (mem_HF.1 h))
  · intro ξ _
    funext k
    simp [H_ne h0 k]
  · intro ξ _
    funext k
    simp [H_ne h0 k]
  · exact fun _ _ => rfl

theorem sum_diagonalGroupFinset_comp_perm {X : Type*} [AddCommMonoid X] (p : Equiv.Perm (Fin (M + 1)))
    (f : (Fin (M + 1) → Qb) → X) : ∑ ξ ∈ DiagonalGroupFinset M, f (fun k => ξ (p k)) = ∑ ξ ∈ DiagonalGroupFinset M, f ξ := by
  refine Finset.sum_nbij' (fun ξ k => ξ (p k)) (fun ξ k => ξ (p.symm k)) ?_ ?_ ?_ ?_ ?_
  · exact fun ξ h => mem_HF.2 (H_comp (mem_HF.1 h) p)
  · exact fun ξ h => mem_HF.2 (H_comp (mem_HF.1 h) p.symm)
  · intro ξ _
    funext k
    simp
  · intro ξ _
    funext k
    simp
  · exact fun _ _ => rfl
end H

section chv
variable (l : ℕ) [Fact l.Prime] {M : ℕ} (j : Qb →+* Ql l) (a : Fin (M + 1) → ℕ)

theorem characterValue_mul₃ (ξ ξ' : Fin (M + 1) → Qb) : diagonalCharValue l j a (ξ * ξ') = diagonalCharValue l j a ξ * diagonalCharValue l j a ξ' := by
  simp only [diagonalCharValue, Pi.mul_apply, map_mul, mul_pow, Finset.prod_mul_distrib]

theorem characterValue_ne_zero_of_mem {ξ : Fin (M + 1) → Qb} (h : ξ ∈ DiagonalRootsProdOne M) : diagonalCharValue l j a ξ ≠ 0 :=
  Finset.prod_ne_zero_iff.2 fun k _ => pow_ne_zero _ ((map_ne_zero j).2 (H_ne h k))

theorem characterValue_comp_perm (p : Equiv.Perm (Fin (M + 1))) (ξ : Fin (M + 1) → Qb) :
    diagonalCharValue l j (fun k => a (p k)) (fun k => ξ (p k)) = diagonalCharValue l j a ξ :=
  Equiv.prod_comp p (fun k => j (ξ k) ^ a k)

theorem mem_integers_of_pow_succ_eq_one₂ {x : Ql l} {N : ℕ} (h : x ^ (N + 1) = 1) : x ∈ Ol l := by
  rcases (Ol l).mem_or_inv_mem x with h1 | h1
  · exact h1
  · have hx : x ≠ 0 := fun e => by
      rw [e, zero_pow (Nat.succ_ne_zero _)] at h
      exact zero_ne_one h
    have : x = x⁻¹ ^ N := by
      rw [inv_pow]
      refine eq_inv_of_mul_eq_one_left ?_
      rw [← pow_succ', h]
    rw [this]
    exact pow_mem h1 _

theorem characterValue_mem_integers {ξ : Fin (M + 1) → Qb} (h : ξ ∈ DiagonalRootsProdOne M) : diagonalCharValue l j a ξ ∈ Ol l :=
  prod_mem fun k _ => pow_mem (mem_integers_of_pow_succ_eq_one₂ l (N := M) (by rw [← map_pow, h.1, map_one])) _

theorem inv_card_diagonalGroup_mem_integers₂ (hl : ¬ l ∣ M + 1) : ((Nat.card (DiagonalRootsProdOne M) : Ql l))⁻¹ ∈ Ol l := by
  have h1 : ‖((M + 1 : ℕ) : Ql l)‖ = 1 := by
    have : ((M + 1 : ℕ) : Ql l) = algebraMap ℚ_[l] (Ql l) ((M + 1 : ℕ) : ℚ_[l]) := (map_natCast _ _).symm
    rw [this]
    refine (PadicAlgCl.norm_extends l _).trans ?_
    exact Padic.norm_natCast_eq_one_iff.2 ((Nat.Prime.coprime_iff_not_dvd Fact.out).2 hl)
  have h2 : ‖(((Nat.card (DiagonalRootsProdOne M) : ℕ) : Ql l))⁻¹‖ = 1 := by
    rw [H_card, norm_inv, Nat.cast_pow, norm_pow, h1, one_pow, inv_one]
  have h3 : (Valued.v : Valuation (Ql l) NNReal) (((Nat.card (DiagonalRootsProdOne M) : ℕ) : Ql l))⁻¹ = 1 := by
    rw [PadicAlgCl.valuation_def]
    exact NNReal.coe_injective (by simpa using h2)
  exact (Valuation.mem_valuationSubring_iff _ _).2 (le_of_eq h3)
end chv

section ops
variable {l : ℕ} [Fact l.Prime] {M : ℕ} {W : Type} [AddCommGroup W] [Module (Ql l) W]

theorem comp_sum' {ι : Type*} (s : Finset ι) (g : W →ₗ[Ql l] W) (f : ι → (W →ₗ[Ql l] W)) :
    g ∘ₗ ∑ i ∈ s, f i = ∑ i ∈ s, g ∘ₗ f i := by
  ext x
  simp [LinearMap.sum_apply]

theorem sum_comp' {ι : Type*} (s : Finset ι) (g : W →ₗ[Ql l] W) (f : ι → (W →ₗ[Ql l] W)) :
    (∑ i ∈ s, f i) ∘ₗ g = ∑ i ∈ s, f i ∘ₗ g := by
  ext x
  simp [LinearMap.sum_apply]

variable {D : (Fin (M + 1) → Qb) → (W →ₗ[Ql l] W)} (j : Qb →+* Ql l) (a : Fin (M + 1) → ℕ)

theorem eigenProjector_eq_sum (D : (Fin (M + 1) → Qb) → (W →ₗ[Ql l] W)) :
    CharacterProjector₂ l j a D = ((Nat.card (DiagonalRootsProdOne M) : Ql l))⁻¹ • ∑ ξ ∈ DiagonalGroupFinset M, diagonalCharValue l j a ξ • D ξ := by
  unfold CharacterProjector₂
  rw [finsum_mem_eq_finite_toFinset_sum _ (diagonalGroup_finite M)]
  rfl

variable (hD : ∀ ξ ∈ DiagonalRootsProdOne M, ∀ ξ' ∈ DiagonalRootsProdOne M, D (ξ * ξ') = D ξ ∘ₗ D ξ')
include hD

theorem action_comp_characterProjector {ξ0 : Fin (M + 1) → Qb} (h0 : ξ0 ∈ DiagonalRootsProdOne M) :
    D ξ0 ∘ₗ CharacterProjector₂ l j a D = (diagonalCharValue l j a ξ0)⁻¹ • CharacterProjector₂ l j a D := by
  rw [eigenProjector_eq_sum, LinearMap.comp_smul, smul_comm, comp_sum']
  congr 1
  rw [← sum_mulL h0 (fun ξ => diagonalCharValue l j a ξ • D ξ), Finset.smul_sum]
  refine Finset.sum_congr rfl fun ξ hξ => ?_
  rw [LinearMap.comp_smul, ← hD ξ0 h0 ξ (mem_HF.1 hξ), characterValue_mul₃, smul_smul,
    inv_mul_cancel_left₀ (characterValue_ne_zero_of_mem l j a h0)]

theorem characterProjector_comp_action {ξ0 : Fin (M + 1) → Qb} (h0 : ξ0 ∈ DiagonalRootsProdOne M) :
    CharacterProjector₂ l j a D ∘ₗ D ξ0 = (diagonalCharValue l j a ξ0)⁻¹ • CharacterProjector₂ l j a D := by
  rw [← action_comp_characterProjector j a hD h0, eigenProjector_eq_sum, LinearMap.smul_comp, LinearMap.comp_smul, sum_comp',
    comp_sum']
  congr 1
  refine Finset.sum_congr rfl fun ξ hξ => ?_
  rw [LinearMap.smul_comp, LinearMap.comp_smul, ← hD _ (mem_HF.1 hξ) _ h0, ← hD _ h0 _ (mem_HF.1 hξ),
    mul_comm]

theorem characterProjector_idempotent : CharacterProjector₂ l j a D ∘ₗ CharacterProjector₂ l j a D = CharacterProjector₂ l j a D := by
  have h1 : ∀ ξ ∈ DiagonalGroupFinset M, (diagonalCharValue l j a ξ • D ξ) ∘ₗ CharacterProjector₂ l j a D = CharacterProjector₂ l j a D := fun ξ hξ => by
    rw [LinearMap.smul_comp, action_comp_characterProjector j a hD (mem_HF.1 hξ), smul_smul, mul_inv_cancel₀ (characterValue_ne_zero_of_mem l j a (mem_HF.1 hξ)),
      one_smul]
  have hc : (Nat.card (DiagonalRootsProdOne M) : Ql l) ≠ 0 := by
    rw [H_card]
    exact_mod_cast pow_ne_zero _ (Nat.succ_ne_zero _)
  conv_lhs => enter [1]; rw [eigenProjector_eq_sum]
  rw [LinearMap.smul_comp, sum_comp', Finset.sum_congr rfl h1, Finset.sum_const, HF_card,
    ← Nat.cast_smul_eq_nsmul (Ql l), smul_smul, inv_mul_cancel₀ hc, one_smul]

theorem E_orth (a' : Fin (M + 1) → ℕ) {ξ0 : Fin (M + 1) → Qb} (h0 : ξ0 ∈ DiagonalRootsProdOne M)
    (hne : diagonalCharValue l j a' ξ0 ≠ diagonalCharValue l j a ξ0) : CharacterProjector₂ l j a' D ∘ₗ CharacterProjector₂ l j a D = 0 := by
  have h1 := congrArg (fun T => T ∘ₗ CharacterProjector₂ l j a D) (characterProjector_comp_action j a' hD h0)
  simp only [LinearMap.smul_comp, LinearMap.comp_assoc, action_comp_characterProjector j a hD h0, LinearMap.comp_smul] at h1
  have h2 : ((diagonalCharValue l j a ξ0)⁻¹ - (diagonalCharValue l j a' ξ0)⁻¹) • (CharacterProjector₂ l j a' D ∘ₗ CharacterProjector₂ l j a D) = 0 := by
    rw [sub_smul, h1, sub_self]
  refine (smul_eq_zero.1 h2).resolve_left fun e => hne ?_
  exact (inv_injective (sub_eq_zero.1 e)).symm
end ops

end EigenProjectorAlgebra
end DworkFamily.DworkGeometryAllRanks
end
end
section

open CharactersWithLocalConditions AutomorphyLiftingStatement
open scoped Classical
noncomputable section
namespace DworkFamily.DworkGeometryAllRanks
namespace EigenProjectorAlgebra
open SymmetrisedCharLattice

section lab
variable {M n u : ℕ}

theorem u_unit (h : DworkFamily.IsDworkParameterAnyRank (M + 1) n u) : IsUnit (u : ZMod (M + 1)) := by
  have : 0 < orderOf (u : ZMod (M + 1)) := by rw [h.ord]; exact h.np.pos
  exact (orderOf_pos_iff.1 this).isUnit

theorem natCast_val_mulPerm {b : ZMod (M + 1)} (hb : IsUnit b) (k : Fin (M + 1)) :
    (((pm M b k).val : ℕ) : ZMod (M + 1)) = b * ((k.val : ℕ) : ZMod (M + 1)) := by
  have e : ∀ x : ZMod (M + 1), ((ZMod.val x : ℕ) : ZMod (M + 1)) = x := ZMod.natCast_zmod_val
  have hp : pm M b = (Units.mulLeft hb.unit : Equiv.Perm (ZMod (M + 1))) := dif_pos hb
  have hk : pm M b k = (b * (show ZMod (M + 1) from k) : ZMod (M + 1)) :=
    congrArg (fun p : Equiv.Perm (Fin (M + 1)) => p k) hp
  rw [hk]
  show ((ZMod.val (b * (show ZMod (M + 1) from k)) : ℕ) : ZMod (M + 1)) =
    b * ((ZMod.val (show ZMod (M + 1) from k) : ℕ) : ZMod (M + 1))
  rw [e, e]

theorem memPowersMod_of_pow_mul₂ (h : DworkFamily.IsDworkParameterAnyRank (M + 1) n u) {m : ℕ} (hm : m < n) {κ : ZMod (M + 1)}
    (hA : DworkFamily.MemPowersMod (M + 1) n u ((u : ZMod (M + 1)) ^ m * κ)) : DworkFamily.MemPowersMod (M + 1) n u κ := by
  obtain ⟨i, -, e⟩ := hA
  have hn : (u : ZMod (M + 1)) ^ n = 1 := by rw [← h.ord]; exact pow_orderOf_eq_one _
  have h1 : κ = (u : ZMod (M + 1)) ^ (i + (n - m)) := by
    calc κ = (u : ZMod (M + 1)) ^ (n - m + m) * κ := by rw [Nat.sub_add_cancel hm.le, hn, one_mul]
      _ = (u : ZMod (M + 1)) ^ (n - m) * ((u : ZMod (M + 1)) ^ m * κ) := by rw [pow_add, mul_assoc]
      _ = _ := by rw [e, ← pow_add, Nat.add_comm (n - m) i]
  refine ⟨(i + (n - m)) % n, Nat.mod_lt _ h.np.pos, ?_⟩
  have h2 := pow_mod_orderOf (u : ZMod (M + 1)) (i + (n - m))
  rw [h.ord] at h2
  rw [h1, h2]

theorem exists_k (h : DworkFamily.IsDworkParameterAnyRank (M + 1) n u) : ∃ κ : ZMod (M + 1), κ ≠ 0 ∧ ¬ DworkFamily.MemPowersMod (M + 1) n u κ := by
  have : Fact (1 < M + 1) := ⟨by have := h.three; omega⟩
  exact ⟨-1, neg_ne_zero.mpr one_ne_zero, h.neg⟩

theorem labelNat_zero₂ : DworkFamily.labelNat (M + 1) n u 0 = 0 := by
  simp [DworkFamily.labelNat, DworkFamily.lab]

theorem labelNat_of_not_memPowersMod {k : Fin (M + 1)} (h0 : ((k.val : ℕ) : ZMod (M + 1)) ≠ 0)
    (hA : ¬ DworkFamily.MemPowersMod (M + 1) n u ((k.val : ℕ) : ZMod (M + 1))) :
    DworkFamily.labelNat (M + 1) n u k = ZMod.val ((k.val : ℕ) : ZMod (M + 1)) := by
  unfold DworkFamily.labelNat DworkFamily.lab
  rw [if_neg (by tauto)]

theorem ex_xi (l : ℕ) [Fact l.Prime] (j : Qb →+* Ql l) (h : DworkFamily.IsDworkParameterAnyRank (M + 1) n u) {m : ℕ} (hm0 : 0 < m) (hm : m < n) :
    ∃ ξ0 ∈ DiagonalRootsProdOne M, diagonalCharValue l j (fun k => DworkFamily.labelNat (M + 1) n u (pm M ((u : ZMod (M + 1)) ^ m) k)) ξ0 ≠
      diagonalCharValue l j (DworkFamily.labelNat (M + 1) n u) ξ0 := by
  have hF : Fact (1 < M + 1) := ⟨by have := h.three; omega⟩
  obtain ⟨κ, hk0, hkA, hku⟩ : ∃ κ : ZMod (M + 1), κ ≠ 0 ∧ ¬ DworkFamily.MemPowersMod (M + 1) n u κ ∧ IsUnit κ :=
    ⟨-1, neg_ne_zero.mpr one_ne_zero, h.neg, isUnit_one.neg⟩
  obtain ⟨ζ, hζ⟩ := prim M
  have hζ0 : ζ ≠ 0 := hζ.ne_zero (Nat.succ_ne_zero _)
  obtain ⟨k, hk⟩ : ∃ k : Fin (M + 1), ((k.val : ℕ) : ZMod (M + 1)) = κ := ⟨κ, ZMod.natCast_zmod_val κ⟩
  have hkne : k ≠ 0 := fun e => hk0 (by rw [← hk, e]; simp)
  have hb : IsUnit ((u : ZMod (M + 1)) ^ m) := (u_unit h).pow m
  set b := (u : ZMod (M + 1)) ^ m with hbd
  let ξ0 : Fin (M + 1) → Qb := fun i => if i = k then ζ else if i = 0 then ζ⁻¹ else 1
  have hx0 : ξ0 0 = ζ⁻¹ := by simp [ξ0, hkne.symm]
  have hxk : ξ0 k = ζ := by simp [ξ0]
  have hxo : ∀ i, i ≠ k → i ≠ 0 → ξ0 i = 1 := fun i h1 h2 => by simp [ξ0, h1, h2]
  have hmem : ξ0 ∈ DiagonalRootsProdOne M := by
    refine ⟨fun i => ?_, ?_⟩
    · by_cases h1 : i = k
      · rw [h1, hxk]; exact hζ.pow_eq_one
      · by_cases h2 : i = 0
        · rw [h2, hx0, inv_pow, hζ.pow_eq_one, inv_one]
        · rw [hxo i h1 h2, one_pow]
    · rw [Finset.prod_eq_mul k 0 hkne (fun i _ hi => hxo i hi.1 hi.2) (fun h => absurd (Finset.mem_univ _) h)
        (fun h => absurd (Finset.mem_univ _) h), hxk, hx0,
        mul_inv_cancel₀ hζ0]
  have hchv : ∀ a' : Fin (M + 1) → ℕ, a' 0 = 0 → diagonalCharValue l j a' ξ0 = j ζ ^ a' k := fun a' h0 => by
    unfold diagonalCharValue
    rw [Finset.prod_eq_single k, hxk]
    · intro i _ hi
      by_cases h2 : i = 0
      · rw [h2, h0, pow_zero]
      · rw [hxo i hi h2, map_one, one_pow]
    · simp
  have hp0 : pm M b 0 = 0 := by
    have := natCast_val_mulPerm hb 0
    simp only [Fin.val_zero, Nat.cast_zero, mul_zero] at this
    have h3 := (ZMod.natCast_eq_zero_iff _ _).1 this
    exact Fin.ext (Nat.eq_zero_of_dvd_of_lt h3 (pm M b 0).isLt)
  refine ⟨ξ0, hmem, ?_⟩
  rw [hchv _ (by simp only [hp0, labelNat_zero₂]), hchv _ labelNat_zero₂, labelNat_of_not_memPowersMod (k := k) (by rwa [hk]) (by rwa [hk])]
  have hbk : (((pm M b k).val : ℕ) : ZMod (M + 1)) = b * κ := by rw [natCast_val_mulPerm hb, hk]
  have hbk0 : b * κ ≠ 0 := fun e => hk0 ((hb.mul_right_eq_zero).1 e)
  rw [labelNat_of_not_memPowersMod (k := pm M b k) (by rw [hbk]; exact hbk0) (by rw [hbk]; exact fun e => hkA (memPowersMod_of_pow_mul₂ h hm e)), hbk, hk]
  intro e
  have e1 : ζ ^ ZMod.val (b * κ) = ζ ^ ZMod.val κ := by
    apply j.injective
    simpa only [map_pow] using e
  have e2 := hζ.pow_inj (ZMod.val_lt _) (ZMod.val_lt _) e1
  have e3 : b * κ = κ := ZMod.val_injective _ e2
  have e4 : (1 - b) * κ = 0 := by rw [sub_mul, one_mul, e3, sub_self]
  have e5 : (1 : ZMod (M + 1)) - b = 0 := (hku.mul_left_eq_zero).1 e4
  have e6 : (u : ZMod (M + 1)) ^ m = 1 := by rw [hbd] at e5; exact (sub_eq_zero.1 e5).symm
  exact pow_ne_one_of_lt_orderOf hm0.ne' (h.ord ▸ hm) e6
end lab

section sys
variable {l : ℕ} [Fact l.Prime] {M n u : ℕ} {W : Type} [AddCommGroup W] [Module (Ql l) W]
  {L : Submodule (Ol l) W} {D : (Fin (M + 1) → Qb) → (W →ₗ[Ql l] W)} {P : ZMod (M + 1) → (W →ₗ[Ql l] W)}
  (j : Qb →+* Ql l) (hs : Sys l n u L D P)
include hs

theorem characterProjector_comp_perm (a : Fin (M + 1) → ℕ) {b : ZMod (M + 1)} (hb : DworkFamily.MemPowersMod (M + 1) n u b) :
    CharacterProjector₂ l j a D ∘ₗ P b = P b ∘ₗ CharacterProjector₂ l j (fun k => a (pm M b k)) D := by
  rw [eigenProjector_eq_sum, eigenProjector_eq_sum, LinearMap.smul_comp, LinearMap.comp_smul, sum_comp', comp_sum']
  congr 1
  rw [← sum_diagonalGroupFinset_comp_perm (pm M b) (fun ξ => P b ∘ₗ (diagonalCharValue l j (fun k => a (pm M b k)) ξ • D ξ))]
  refine Finset.sum_congr rfl fun ξ hξ => ?_
  rw [LinearMap.smul_comp, LinearMap.comp_smul, characterValue_comp_perm, hs.PD b hb ξ (mem_HF.1 hξ)]

theorem characterProjector_symmetrise {v : W} (hv : CharacterProjector₂ l j (DworkFamily.labelNat (M + 1) n u) D v = v) :
    CharacterProjector₂ l j (DworkFamily.labelNat (M + 1) n u) D (SumOverPowersAllRanks l n u P v) = v := by
  have hn : 0 < n := hs.par.np.pos
  unfold SumOverPowersAllRanks
  rw [LinearMap.sum_apply, map_sum, Finset.sum_eq_single 0]
  · rw [pow_zero, hs.P1, LinearMap.id_apply, hv]
  · intro m hm hm0
    have hmn := Finset.mem_range.1 hm
    obtain ⟨ξ0, h0, hne⟩ := ex_xi l j hs.par (Nat.pos_of_ne_zero hm0) hmn
    have hz := E_orth j _ hs.Dm _ h0 hne
    have h1 := LinearMap.congr_fun (characterProjector_comp_perm j hs (DworkFamily.labelNat (M + 1) n u) (b := (u : ZMod (M + 1)) ^ m) ⟨m, hmn, rfl⟩) v
    rw [LinearMap.comp_apply, LinearMap.comp_apply] at h1
    rw [h1]
    conv_lhs => rw [← hv]
    have h2 := LinearMap.congr_fun hz v
    rw [LinearMap.comp_apply] at h2
    rw [h2]
    simp
  · intro h0
    exact absurd (Finset.mem_range.2 hn) h0

theorem eigenProjector_mem_lattice_allRanks {v : W} (a : Fin (M + 1) → ℕ) (hv : v ∈ L) : CharacterProjector₂ l j a D v ∈ L := by
  rw [eigenProjector_eq_sum, LinearMap.smul_apply, LinearMap.sum_apply]
  refine L.smul_mem (⟨_, inv_card_diagonalGroup_mem_integers₂ l hs.lN⟩ : Ol l) (L.sum_mem fun ξ hξ => ?_)
  exact L.smul_mem (⟨_, characterValue_mem_integers l j a (mem_HF.1 hξ)⟩ : Ol l) (hs.DL ξ (mem_HF.1 hξ) v hv)

omit j in
theorem SL {v : W} (hv : v ∈ L) : SumOverPowersAllRanks l n u P v ∈ L := by
  unfold SumOverPowersAllRanks
  rw [LinearMap.sum_apply]
  exact L.sum_mem fun m hm => hs.PermMemAllRanks _ ⟨m, Finset.mem_range.1 hm, rfl⟩ v hv

theorem mem_symmetrisedLattice_iff₂ (v : W) : v ∈ SymmetrisedEigenlattice₂ l j n u L D P ↔
    ∃ w ∈ L, CharacterProjector₂ l j (DworkFamily.labelNat (M + 1) n u) D w = w ∧ SumOverPowersAllRanks l n u P w = v := by
  have hEE := fun x => LinearMap.congr_fun (characterProjector_idempotent j (DworkFamily.labelNat (M + 1) n u) hs.Dm) x
  simp only [LinearMap.comp_apply] at hEE
  constructor
  · rintro ⟨hL, x, rfl⟩
    simp only [LinearMap.comp_apply] at hL ⊢
    refine ⟨_, eigenProjector_mem_lattice_allRanks j hs _ hL, hEE _, ?_⟩
    rw [characterProjector_symmetrise j hs (hEE x)]
  · rintro ⟨w, hw, hE, rfl⟩
    exact ⟨SL hs hw, w, by rw [LinearMap.comp_apply, hE]⟩
end sys

end EigenProjectorAlgebra
end DworkFamily.DworkGeometryAllRanks
end
end
