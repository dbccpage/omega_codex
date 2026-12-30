import Gln.Functoriality.SmallRank.GaloisRepresentations.DworkMonodromy.CharacterSums
import Gln.ForMathlib.Compatibility.MemLp
import Gln.Functoriality.SmallRank.EtaleCohomology.DworkFamily.DiagonalHypersurfaceVanishing
import Gln.Functoriality.SmallRank.EtaleCohomology.DworkFamily.SeparatingCharacter
import Gln.Functoriality.SmallRank.EtaleCohomology.DworkFamily.JacobiCount
import Gln.Functoriality.SmallRank.EtaleCohomology.WeilCohomology.Theorems
import Gln.Functoriality.SmallRank.PadicHodgeTheory.CrystallineComparison.Main
import Gln.Functoriality.SmallRank.EtaleCohomology.DworkFamily.FibreRepresentation
import Gln.Functoriality.SmallRank.EtaleCohomology.DworkFamily.LatticeAndSubstitutions
section
set_option linter.unusedSectionVars false
section
open CharactersWithLocalConditions AutomorphyLiftingStatement
open scoped Classical
noncomputable section
namespace DworkFamily.G
namespace DworkFibreRepresentation
section sys
variable (l : ℕ) [Fact l.Prime] {M : ℕ} {W : Type} [AddCommGroup W] [Module (Ql l) W]
structure Sys₂ (n u : ℕ) (L : Submodule (Ol l) W) (D : (Fin (M + 1) → Qb) → (W →ₗ[Ql l] W))
    (P : ZMod (M + 1) → (W →ₗ[Ql l] W)) : Prop where
  par : DworkFamily.Par₂ (M + 1) n u
  lN : ¬ l ∣ M + 1
  fd : FiniteDimensional (Ql l) W
  fg : L.FG
  span : Submodule.span (Ql l) (L : Set W) = ⊤
  D1 : D (fun _ => 1) = LinearMap.id
  Dm : ∀ ξ ∈ DiagonalProductOneGroup M, ∀ ξ' ∈ DiagonalProductOneGroup M, D (ξ * ξ') = D ξ ∘ₗ D ξ'
  DL : ∀ ξ ∈ DiagonalProductOneGroup M, ∀ v ∈ L, D ξ v ∈ L
  P1 : P 1 = LinearMap.id
  Pm : ∀ b b', DworkFamily.MemPowersMod (M + 1) n u b → DworkFamily.MemPowersMod (M + 1) n u b' → P (b * b') = P b ∘ₗ P b'
  PermMemRankTwo : ∀ b, DworkFamily.MemPowersMod (M + 1) n u b → ∀ v ∈ L, P b v ∈ L
  PD : ∀ b, DworkFamily.MemPowersMod (M + 1) n u b → ∀ ξ ∈ DiagonalProductOneGroup M, D ξ ∘ₗ P b = P b ∘ₗ D (fun k => ξ (pm M b k))
end sys
end DworkFibreRepresentation
namespace T
open DworkFibreRepresentation
def EigenProjectorBasicsInclRankTwo : Prop := ∀ (l : ℕ) [Fact l.Prime] {M n u : ℕ} {W : Type} [AddCommGroup W] [Module (Ql l) W]
  {L : Submodule (Ol l) W} {D : (Fin (M + 1) → Qb) → (W →ₗ[Ql l] W)} {P : ZMod (M + 1) → (W →ₗ[Ql l] W)}
  (j : Qb →+* Ql l), Sys₂ l n u L D P →
  let E := CharacterProjector l j (DworkFamily.labelNat (M + 1) n u) D
  let S := SumOverPowers l n u P
  E ∘ₗ E = E ∧ (∀ v ∈ L, E v ∈ L) ∧ (∀ ξ ∈ DiagonalProductOneGroup M, D ξ ∘ₗ E = (diagonalCharacterValue l j (DworkFamily.labelNat (M + 1) n u) ξ)⁻¹ • E) ∧
  (∀ v, E v = v → E (S v) = v) ∧
  (∀ v, v ∈ SymmetrisedEigenlattice l j n u L D P ↔ ∃ w ∈ L, E w = w ∧ S w = v)
def SymmetrisedLatticeFreeInclRankTwo : Prop := ∀ (l : ℕ) [Fact l.Prime] {M n u : ℕ} {W : Type} [AddCommGroup W] [Module (Ql l) W]
  {L : Submodule (Ol l) W} {D : (Fin (M + 1) → Qb) → (W →ₗ[Ql l] W)} {P : ZMod (M + 1) → (W →ₗ[Ql l] W)}
  (j : Qb →+* Ql l), Sys₂ l n u L D P →
  Nonempty (Module.Basis (Fin (Module.finrank (Ql l) (SymmetrisedEigenspace l j n u D P))) (Ol l) (SymmetrisedEigenlattice l j n u L D P)) ∧
  ∀ {m : ℕ} (b : Module.Basis (Fin m) (Ol l) (SymmetrisedEigenlattice l j n u L D P)),
    LinearIndependent (Ql l) (fun i => (b i : W)) ∧
      Submodule.span (Ql l) (Set.range fun i => (b i : W)) = SymmetrisedEigenspace l j n u D P
def SymmetrisedLatticeAutTraceInclRankTwo : Prop := ∀ (l : ℕ) [Fact l.Prime] {M n u : ℕ} {W : Type} [AddCommGroup W] [Module (Ql l) W]
  {L : Submodule (Ol l) W} {D : (Fin (M + 1) → Qb) → (W →ₗ[Ql l] W)} {P : ZMod (M + 1) → (W →ₗ[Ql l] W)}
  (j : Qb →+* Ql l) (s s' : ZMod (M + 1)) (G G' : W →ₗ[Ql l] W), Sys₂ l n u L D P → DworkFamily.MemPowersMod (M + 1) n u s → s * s' = 1 →
  Nrm l n u D P s G → Nrm l n u D P s' G' → G ∘ₗ G' = LinearMap.id → G' ∘ₗ G = LinearMap.id →
  (∀ v ∈ L, G v ∈ L) → (∀ v ∈ L, G' v ∈ L) →
  Stab l (SymmetrisedEigenlattice l j n u L D P) G ∧
  ∀ {m : ℕ} (b : Module.Basis (Fin m) (Ol l) (SymmetrisedEigenlattice l j n u L D P)),
    ((mxB l b G).val.map (algebraMap (Ol l) (Ql l))).trace =
      LinearMap.trace (Ql l) W (P s' ∘ₗ G ∘ₗ CharacterProjector l j (DworkFamily.labelNat (M + 1) n u) D)
end T
end DworkFamily.G
end
end
section
open CategoryTheory Limits AlgebraicGeometry MvPolynomial EtaleCohomologyTheory.CoefficientVectorLinearForm CharactersWithLocalConditions AutomorphyLiftingStatement
open scoped Classical
noncomputable section
namespace DworkFamily.G
attribute [local instance] MvPolynomial.gradedAlgebra
namespace T
open DworkFibreRepresentation
def DworkSystemQbarInclRankTwo : Prop := ∀ (l : ℕ) [Fact l.Prime] {M n u : ℕ} (c τ : Qb) {X : Scheme.{0}} (i : X ⟶ Proj (HomogeneousGrading₂ Qb M)),
  1 ≤ M → DworkFamily.Par₂ (M + 1) n u → ¬ l ∣ M + 1 → c ≠ 0 → τ ^ (M + 1) ≠ c → Hyp M (dwF M c τ) i →
  UnitarySimilitudeShimura.SP (M - 1) (i ≫ ProjSpace.π Qb M) ∧ ∀ r,
    Sys₂ l n u (Lat l X r) (fun ξ => pb l ((hAct i (RingHom.id Qb)).h ξ) r) (fun b => pb l ((hAct i (RingHom.id Qb)).p b) r)
end T
end DworkFamily.G
end
end
section
open CharactersWithLocalConditions AutomorphyLiftingStatement TensorProduct
open scoped Classical
noncomputable section
namespace DworkFamily.G
namespace T
open DworkFibreRepresentation
def PolarisationPairingInclRankTwo : Prop := ∀ (l : ℕ) [Fact l.Prime] {M n u : ℕ} {W : Type} [AddCommGroup W] [Module (Ql l) W]
  {L : Submodule (Ol l) W} {D : (Fin (M + 1) → Qb) → (W →ₗ[Ql l] W)} {P : ZMod (M + 1) → (W →ₗ[Ql l] W)}
  (j : Qb →+* Ql l) (B : W →ₗ[Ql l] W →ₗ[Ql l] Ql l) (a t t' : ZMod (M + 1)) (Gs Gs' G G' : W →ₗ[Ql l] W) (e : Ql l),
  Sys₂ l n u L D P → (∀ x, (∀ y, B x y = 0) → x = 0) → (∀ ξ ∈ DiagonalProductOneGroup M, ∀ x y, B (D ξ x) (D ξ y) = B x y) →
  (∀ b, DworkFamily.MemPowersMod (M + 1) n u b → ∀ x y, B (P b x) (P b y) = B x y) → DworkFamily.MemPowersMod (M + 1) n u a → DworkFamily.MemPowersMod (M + 1) n u t →
  t * t' = 1 → Nrm l n u D P (-a) Gs → Gs ∘ₗ Gs' = LinearMap.id → Gs' ∘ₗ Gs = LinearMap.id →
  Nrm l n u D P t G → G ∘ₗ G' = LinearMap.id → G' ∘ₗ G = LinearMap.id → (∀ x y, e * B (G x) (G y) = B x y) →
  e * LinearMap.trace (Ql l) W (P t' ∘ₗ (Gs ∘ₗ G ∘ₗ Gs') ∘ₗ CharacterProjector l j (DworkFamily.labelNat (M + 1) n u) D) =
    LinearMap.trace (Ql l) W (P t ∘ₗ G' ∘ₗ CharacterProjector l j (DworkFamily.labelNat (M + 1) n u) D)
def ResidualTracesCyclotomicInclRankTwo : Prop := ∀ (l : ℕ) [Fact l.Prime] {M n u : ℕ} {H : Type} [AddCommGroup H] [Module ℚ_[l] H]
  {L : Submodule (Ol l) (Ql l ⊗[ℚ_[l]] H)} (D₀ : (Fin (M + 1) → Qb) → Module.End ℚ_[l] H)
  (P₀ : ZMod (M + 1) → Module.End ℚ_[l] H) (j : Qb →+* Ql l) (s s' : ZMod (M + 1)) (G₀ G₀' : Module.End ℚ_[l] H)
  {m : ℕ} (b : Module.Basis (Fin m) (Ol l) (SymmetrisedEigenlattice l j n u L (fun ξ => (D₀ ξ).baseChange (Ql l))
    (fun b => (P₀ b).baseChange (Ql l)))) (f : ℕ),
  Sys₂ l n u L (fun ξ => (D₀ ξ).baseChange (Ql l)) (fun b => (P₀ b).baseChange (Ql l)) → DworkFamily.MemPowersMod (M + 1) n u s → s * s' = 1 →
  Nrm l n u (fun ξ => (D₀ ξ).baseChange (Ql l)) (fun b => (P₀ b).baseChange (Ql l)) s (G₀.baseChange (Ql l)) →
  Nrm l n u (fun ξ => (D₀ ξ).baseChange (Ql l)) (fun b => (P₀ b).baseChange (Ql l)) s' (G₀'.baseChange (Ql l)) →
  G₀ * G₀' = 1 → G₀' * G₀ = 1 → (∀ v ∈ L, G₀.baseChange (Ql l) v ∈ L) → (∀ v ∈ L, G₀'.baseChange (Ql l) v ∈ L) →
  l ^ f ≡ 1 [MOD M + 1] →
  ((mxB l b (G₀.baseChange (Ql l))).val.map (IsLocalRing.residue (Ol l))).trace ^ (l ^ f) =
    ((mxB l b (G₀.baseChange (Ql l))).val.map (IsLocalRing.residue (Ol l))).trace
def ScalingEigenbasisInclRankTwo : Prop := ∀ (l : ℕ) [Fact l.Prime] {M n u : ℕ} {W : Type} [AddCommGroup W] [Module (Ql l) W]
  {L : Submodule (Ol l) W} {D : (Fin (M + 1) → Qb) → (W →ₗ[Ql l] W)} {P : ZMod (M + 1) → (W →ₗ[Ql l] W)}
  (j : Qb →+* Ql l) (Z : Qb → (W →ₗ[Ql l] W)), Sys₂ l n u L D P →
  (∀ z : Qb, z ^ (M + 1) = 1 → Nrm l n u D P 1 (Z z)) → Z 1 = LinearMap.id →
  (∀ z z' : Qb, z ^ (M + 1) = 1 → z' ^ (M + 1) = 1 → Z (z * z') = Z z ∘ₗ Z z') →
  (∀ z : Qb, z ^ (M + 1) = 1 → ∀ v ∈ L, Z z v ∈ L) →
  Module.finrank (Ql l) (SymmetrisedEigenspace l j n u D P) = n →
  (∀ m < n, ∃ v ∈ SymmetrisedEigenspace l j n u D P, v ≠ 0 ∧ ∀ z : Qb, z ^ (M + 1) = 1 → Z z v = (j z ^ (((u : ZMod (M + 1)) ^ m).val)) • v) →
  ∃ b : Module.Basis (Fin n) (Ol l) (SymmetrisedEigenlattice l j n u L D P), ∀ z : Qb, z ^ (M + 1) = 1 → ∀ m : Fin n,
    Z z (b m : W) = (j z ^ (((u : ZMod (M + 1)) ^ m.val).val)) • (b m : W)
end T
end DworkFamily.G
end
end
section
open CategoryTheory Limits AlgebraicGeometry MvPolynomial EtaleCohomologyTheory.CoefficientVectorLinearForm CharactersWithLocalConditions AutomorphyLiftingStatement IsDedekindDomain
open scoped Classical
noncomputable section
namespace DworkFamily.G
attribute [local instance] MvPolynomial.gradedAlgebra
namespace T
open DworkFibreRepresentation
def CoefficientActionInclRankTwo : Prop := ∀ (l : ℕ) [Fact l.Prime] {M : ℕ} (hM : 1 ≤ M) (n u : ℕ) (c τ : Qb), DworkFamily.Par₂ (M + 1) n u →
  (∀ g ∈ Gal (k0 (M := M) n u c τ), ScalesAndPermutesCoordinates (iq hM n u c τ) (iq hM n u c τ) (g : Qb →+* Qb) (fun _ => 1) 1 (gm hM n u c τ g)) ∧
  (∀ g ∈ Gal (k0 (M := M) n u c τ), ∀ g' ∈ Gal (k0 (M := M) n u c τ),
    gm hM n u c τ (g * g') = gm hM n u c τ g ≫ gm hM n u c τ g') ∧
  gm hM n u c τ 1 = 𝟙 _ ∧
  ∀ g ∈ Gal (k0 (M := M) n u c τ), ∀ s, DworkFamily.ActsOnRootsOfUnityByPow (M + 1) g s → ∀ r, Nrm l n u
    (fun ξ => pb l ((fA hM n u c τ).h ξ) r) (fun b => pb l ((fA hM n u c τ).p b) r) s (pb l (gm hM n u c τ g) r)
def ZQ₂ : Prop := ∀ (l : ℕ) [Fact l.Prime] {M : ℕ} (hM : 1 ≤ M) (n u : ℕ) (c : Qb), DworkFamily.Par₂ (M + 1) n u → ∀ r,
  (∀ z : Qb, z ^ (M + 1) = 1 → Nrm l n u (fun ξ => pb l ((fA hM n u c 0).h ξ) r) (fun b => pb l ((fA hM n u c 0).p b) r) 1
    (pb l ((fA hM n u c 0).d z) r)) ∧
  pb l ((fA hM n u c 0).d 1) r = LinearMap.id ∧
  (∀ z z' : Qb, z ^ (M + 1) = 1 → z' ^ (M + 1) = 1 →
    pb l ((fA hM n u c 0).d (z * z')) r = pb l ((fA hM n u c 0).d z) r ∘ₗ pb l ((fA hM n u c 0).d z') r) ∧
  ∀ g ∈ Gal (k0 (M := M) n u c 0), ∀ z : Qb, z ^ (M + 1) = 1 →
    pb l (gm hM n u c 0 g) r ∘ₗ pb l ((fA hM n u c 0).d z) r = pb l ((fA hM n u c 0).d (g z)) r ∘ₗ pb l (gm hM n u c 0 g) r
def FibreScalingIsoInclRankTwo : Prop := ∀ {M : ℕ} (hM : 1 ≤ M) (n u : ℕ) (c τ lam : Qb), DworkFamily.Par₂ (M + 1) n u → c ≠ 0 → lam ≠ 0 →
  ∃ e : geometricDworkFibre hM n u c τ ⟶ geometricDworkFibre hM n u (c * lam ^ (M + 1)) (τ * lam), IsIso e ∧
    (∀ ξ ∈ DiagonalProductOneGroup M, e ≫ (fA hM n u (c * lam ^ (M + 1)) (τ * lam)).h ξ = (fA hM n u c τ).h ξ ≫ e) ∧
    (∀ b, IsUnit b → e ≫ (fA hM n u (c * lam ^ (M + 1)) (τ * lam)).p b = (fA hM n u c τ).p b ≫ e) ∧
    (∀ g ∈ Gal (k0 (M := M) n u c τ), g ∈ Gal (k0 (M := M) n u (c * lam ^ (M + 1)) (τ * lam)) → g lam = lam →
      gm hM n u c τ g ≫ e = e ≫ gm hM n u (c * lam ^ (M + 1)) (τ * lam) g) ∧
    (τ = 0 → ∀ z : Qb, z ^ (M + 1) = 1 →
      e ≫ (fA hM n u (c * lam ^ (M + 1)) (τ * lam)).d z = (fA hM n u c τ).d z ≫ e) ∧
    (τ = 0 → ∀ g ∈ Gal (k0 (M := M) n u c τ), g ∈ Gal (k0 (M := M) n u (c * lam ^ (M + 1)) (τ * lam)) →
      gm hM n u c τ g ≫ e =
        e ≫ (fA hM n u (c * lam ^ (M + 1)) (τ * lam)).d (lam / g lam) ≫ gm hM n u (c * lam ^ (M + 1)) (τ * lam) g)
def DworkSystemFieldInclRankTwo : Prop := ∀ (l : ℕ) [Fact l.Prime] {K : Type} [Field K] {M n u : ℕ} (θ : Qb →+* K) (c τ : K) {X : Scheme.{0}}
  (i : X ⟶ Proj (HomogeneousGrading₂ K M)), 1 ≤ M → DworkFamily.Par₂ (M + 1) n u → ¬ l ∣ M + 1 → Hyp M (dwF M c τ) i →
  ∀ r, Module.Finite ℤ_[l] (EtaleCohomologyTheory.IntegralAdicCohomology l X r) → FiniteDimensional ℚ_[l] ((EtaleCohomologyTheory.W l).H X r) →
    Sys₂ l n u (Lat l X r) (fun ξ => pb l ((hAct i θ).h ξ) r) (fun b => pb l ((hAct i θ).p b) r)
end T
end DworkFamily.G
end
end
section
open CharactersWithLocalConditions AutomorphyLiftingStatement
noncomputable section
namespace DworkFamily.G
namespace T
def BaseFieldActsThroughSubgroup : Prop := ∀ N n u : ℕ, DworkFamily.Par₂ N n u → ∀ g ∈ Gal (DworkFamily.K0 N n u), ∃ a, DworkFamily.MemPowersMod N n u a ∧ DworkFamily.ActsOnRootsOfUnityByPow N g a
end T
end DworkFamily.G
end
end
end
section
set_option linter.unusedSectionVars false
section
open CharactersWithLocalConditions AutomorphyLiftingStatement
open scoped Classical
noncomputable section
namespace DworkFamily.G
namespace DworkFibreLabels
open DworkFibreRepresentation
section lab
variable {M n u : ℕ}
theorem u_unit₂ (h : DworkFamily.Par₂ (M + 1) n u) : IsUnit (u : ZMod (M + 1)) := by
  have : 0 < orderOf (u : ZMod (M + 1)) := by rw [h.ord]; exact h.np.pos
  exact (orderOf_pos_iff.1 this).isUnit
theorem memPowersMod_of_pow_mul_rankTwo (h : DworkFamily.Par₂ (M + 1) n u) {m : ℕ} (hm : m < n) {κ : ZMod (M + 1)}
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
theorem exists_k₂ (h : DworkFamily.Par₂ (M + 1) n u) : ∃ κ : ZMod (M + 1), κ ≠ 0 ∧ ¬ DworkFamily.MemPowersMod (M + 1) n u κ := by
  by_contra hc
  push Not at hc
  have : Fact (1 < M + 1) := ⟨by have := h.three; omega⟩
  set S : Finset (ZMod (M + 1)) := (Finset.range n).image fun i => (u : ZMod (M + 1)) ^ i with hS
  have hcard : S.card = n := by
    rw [hS, Finset.card_image_of_injOn, Finset.card_range]
    intro x hx y hy e
    have := pow_injOn_Iio_orderOf (x := (u : ZMod (M + 1)))
    rw [h.ord] at this
    exact this (by simpa using hx) (by simpa using hy) e
  have h0 : (0 : ZMod (M + 1)) ∉ S := by
    intro h0
    obtain ⟨i, -, e⟩ := Finset.mem_image.1 h0
    exact ((u_unit₂ h).pow i).ne_zero e
  have hu : Finset.univ = insert (0 : ZMod (M + 1)) S := by
    ext κ
    simp only [Finset.mem_univ, Finset.mem_insert, true_iff]
    by_cases e : κ = 0
    · exact Or.inl e
    · obtain ⟨i, hi, e'⟩ := hc κ e
      exact Or.inr (Finset.mem_image.2 ⟨i, Finset.mem_range.2 hi, e'.symm⟩)
  have h2 := congrArg Finset.card hu
  rw [Finset.card_insert_of_notMem h0, hcard, Finset.card_univ, ZMod.card] at h2
  obtain ⟨x, hx⟩ := h.odd
  have := h.big
  omega
theorem ex_xi₂ (l : ℕ) [Fact l.Prime] (j : Qb →+* Ql l) (h : DworkFamily.Par₂ (M + 1) n u) {m : ℕ} (hm0 : 0 < m) (hm : m < n) :
    ∃ ξ0 ∈ DiagonalProductOneGroup M, diagonalCharacterValue l j (fun k => DworkFamily.labelNat (M + 1) n u (pm M ((u : ZMod (M + 1)) ^ m) k)) ξ0 ≠
      diagonalCharacterValue l j (DworkFamily.labelNat (M + 1) n u) ξ0 := by
  obtain ⟨κ, hk0, hkA⟩ := exists_k₂ h
  obtain ⟨ζ, hζ⟩ := prim M
  have hζ0 : ζ ≠ 0 := hζ.ne_zero (Nat.succ_ne_zero _)
  obtain ⟨k, hk⟩ : ∃ k : Fin (M + 1), ((k.val : ℕ) : ZMod (M + 1)) = κ := ⟨κ, ZMod.natCast_zmod_val κ⟩
  have hkne : k ≠ 0 := fun e => hk0 (by rw [← hk, e]; simp)
  have hb : IsUnit ((u : ZMod (M + 1)) ^ m) := (u_unit₂ h).pow m
  set b := (u : ZMod (M + 1)) ^ m with hbd
  let ξ0 : Fin (M + 1) → Qb := fun i => if i = k then ζ else if i = 0 then ζ⁻¹ else 1
  have hx0 : ξ0 0 = ζ⁻¹ := by simp [ξ0, hkne.symm]
  have hxk : ξ0 k = ζ := by simp [ξ0]
  have hxo : ∀ i, i ≠ k → i ≠ 0 → ξ0 i = 1 := fun i h1 h2 => by simp [ξ0, h1, h2]
  have hmem : ξ0 ∈ DiagonalProductOneGroup M := by
    refine ⟨fun i => ?_, ?_⟩
    · by_cases h1 : i = k
      · rw [h1, hxk]; exact hζ.pow_eq_one
      · by_cases h2 : i = 0
        · rw [h2, hx0, inv_pow, hζ.pow_eq_one, inv_one]
        · rw [hxo i h1 h2, one_pow]
    · rw [Finset.prod_eq_mul k 0 hkne (fun i _ hi => hxo i hi.1 hi.2) (fun h => absurd (Finset.mem_univ _) h)
        (fun h => absurd (Finset.mem_univ _) h), hxk, hx0,
        mul_inv_cancel₀ hζ0]
  have hchv : ∀ a' : Fin (M + 1) → ℕ, a' 0 = 0 → diagonalCharacterValue l j a' ξ0 = j ζ ^ a' k := fun a' h0 => by
    unfold diagonalCharacterValue
    rw [Finset.prod_eq_single k, hxk]
    · intro i _ hi
      by_cases h2 : i = 0
      · rw [h2, h0, pow_zero]
      · rw [hxo i hi h2, map_one, one_pow]
    · simp
  have hp0 : pm M b 0 = 0 := by
    have := mulPerm_val_cast hb 0
    simp only [Fin.val_zero, Nat.cast_zero, mul_zero] at this
    have h3 := (ZMod.natCast_eq_zero_iff _ _).1 this
    exact Fin.ext (Nat.eq_zero_of_dvd_of_lt h3 (pm M b 0).isLt)
  refine ⟨ξ0, hmem, ?_⟩
  rw [hchv _ (by simp only [hp0, labelNat_zero]), hchv _ labelNat_zero, labelNat_eq_val_of_not_memPowersMod (k := k) (by rwa [hk]) (by rwa [hk])]
  have hbk : (((pm M b k).val : ℕ) : ZMod (M + 1)) = b * κ := by rw [mulPerm_val_cast hb, hk]
  have hbk0 : b * κ ≠ 0 := fun e => hk0 ((hb.mul_right_eq_zero).1 e)
  rw [labelNat_eq_val_of_not_memPowersMod (k := pm M b k) (by rw [hbk]; exact hbk0) (by rw [hbk]; exact fun e => hkA (memPowersMod_of_pow_mul_rankTwo h hm e)), hbk, hk]
  intro e
  have e1 : ζ ^ ZMod.val (b * κ) = ζ ^ ZMod.val κ := by
    apply j.injective
    simpa only [map_pow] using e
  have e2 := hζ.pow_inj (ZMod.val_lt _) (ZMod.val_lt _) e1
  have e3 : b * κ = κ := ZMod.val_injective _ e2
  have e4 : (1 - b) * κ = 0 := by rw [sub_mul, one_mul, e3, sub_self]
  exact hk0 (((h.unit m hm0 hm).mul_right_eq_zero).1 e4)
end lab
section sys
variable {l : ℕ} [Fact l.Prime] {M n u : ℕ} {W : Type} [AddCommGroup W] [Module (Ql l) W]
  {L : Submodule (Ol l) W} {D : (Fin (M + 1) → Qb) → (W →ₗ[Ql l] W)} {P : ZMod (M + 1) → (W →ₗ[Ql l] W)}
  (j : Qb →+* Ql l) (hs : Sys₂ l n u L D P)
include hs
theorem EP₂ (a : Fin (M + 1) → ℕ) {b : ZMod (M + 1)} (hb : DworkFamily.MemPowersMod (M + 1) n u b) :
    CharacterProjector l j a D ∘ₗ P b = P b ∘ₗ CharacterProjector l j (fun k => a (pm M b k)) D := by
  rw [characterAverage_eq_smul_sum, characterAverage_eq_smul_sum, LinearMap.smul_comp, LinearMap.comp_smul, sum_comp', comp_sum']
  congr 1
  rw [← sum_diagonalProductOneFinset_comp_perm (pm M b) (fun ξ => P b ∘ₗ (diagonalCharacterValue l j (fun k => a (pm M b k)) ξ • D ξ))]
  refine Finset.sum_congr rfl fun ξ hξ => ?_
  rw [LinearMap.smul_comp, LinearMap.comp_smul, diagonalCharacter_comp_perm, hs.PD b hb ξ (mem_HF.1 hξ)]
theorem ES₂ {v : W} (hv : CharacterProjector l j (DworkFamily.labelNat (M + 1) n u) D v = v) :
    CharacterProjector l j (DworkFamily.labelNat (M + 1) n u) D (SumOverPowers l n u P v) = v := by
  have hn : 0 < n := hs.par.np.pos
  unfold SumOverPowers
  rw [LinearMap.sum_apply, map_sum, Finset.sum_eq_single 0]
  · rw [pow_zero, hs.P1, LinearMap.id_apply, hv]
  · intro m hm hm0
    have hmn := Finset.mem_range.1 hm
    obtain ⟨ξ0, h0, hne⟩ := ex_xi₂ l j hs.par (Nat.pos_of_ne_zero hm0) hmn
    have hz := E_orth j _ hs.Dm _ h0 hne
    have h1 := LinearMap.congr_fun (EP₂ j hs (DworkFamily.labelNat (M + 1) n u) (b := (u : ZMod (M + 1)) ^ m) ⟨m, hmn, rfl⟩) v
    rw [LinearMap.comp_apply, LinearMap.comp_apply] at h1
    rw [h1]
    conv_lhs => rw [← hv]
    have h2 := LinearMap.congr_fun hz v
    rw [LinearMap.comp_apply] at h2
    rw [h2]
    simp
  · intro h0
    exact absurd (Finset.mem_range.2 hn) h0
theorem EL₂ {v : W} (a : Fin (M + 1) → ℕ) (hv : v ∈ L) : CharacterProjector l j a D v ∈ L := by
  rw [characterAverage_eq_smul_sum, LinearMap.smul_apply, LinearMap.sum_apply]
  refine L.smul_mem (⟨_, inv_card_diagonalGroup_mem_integers l hs.lN⟩ : Ol l) (L.sum_mem fun ξ hξ => ?_)
  exact L.smul_mem (⟨_, diagonalCharacter_mem_integers l j a (mem_HF.1 hξ)⟩ : Ol l) (hs.DL ξ (mem_HF.1 hξ) v hv)
omit j in
theorem SL₂ {v : W} (hv : v ∈ L) : SumOverPowers l n u P v ∈ L := by
  unfold SumOverPowers
  rw [LinearMap.sum_apply]
  exact L.sum_mem fun m hm => hs.PermMemRankTwo _ ⟨m, Finset.mem_range.1 hm, rfl⟩ v hv
theorem mem_LSG_iff (v : W) : v ∈ SymmetrisedEigenlattice l j n u L D P ↔
    ∃ w ∈ L, CharacterProjector l j (DworkFamily.labelNat (M + 1) n u) D w = w ∧ SumOverPowers l n u P w = v := by
  have hEE := fun x => LinearMap.congr_fun (projector_idempotent j (DworkFamily.labelNat (M + 1) n u) hs.Dm) x
  simp only [LinearMap.comp_apply] at hEE
  constructor
  · rintro ⟨hL, x, rfl⟩
    simp only [LinearMap.comp_apply] at hL ⊢
    refine ⟨_, EL₂ j hs _ hL, hEE _, ?_⟩
    rw [ES₂ j hs (hEE x)]
  · rintro ⟨w, hw, hE, rfl⟩
    exact ⟨SL₂ hs hw, w, by rw [LinearMap.comp_apply, hE]⟩
end sys
end DworkFibreLabels
end DworkFamily.G
end
end
section
open CharactersWithLocalConditions AutomorphyLiftingStatement
open scoped Classical
noncomputable section
namespace DworkFamily.G
namespace DworkFibreLabels
open DworkFibreRepresentation
section sys
variable {l : ℕ} [Fact l.Prime] {M n u : ℕ} {W : Type} [AddCommGroup W] [Module (Ql l) W]
  {L : Submodule (Ol l) W} {D : (Fin (M + 1) → Qb) → (W →ₗ[Ql l] W)} {P : ZMod (M + 1) → (W →ₗ[Ql l] W)}
  (j : Qb →+* Ql l) (hs : Sys₂ l n u L D P)
include hs
theorem LSG_finitelyGenerated : (SymmetrisedEigenlattice l j n u L D P).FG := by
  have e : SymmetrisedEigenlattice l j n u L D P = ((L.map ((CharacterProjector l j (DworkFamily.labelNat (M + 1) n u) D).restrictScalars (Ol l))).map
      ((SumOverPowers l n u P).restrictScalars (Ol l))) := by
    have hEE := fun x => LinearMap.congr_fun (projector_idempotent j (DworkFamily.labelNat (M + 1) n u) hs.Dm) x
    simp only [LinearMap.comp_apply] at hEE
    ext v
    rw [mem_LSG_iff j hs]
    constructor
    · rintro ⟨w, hw, hE, rfl⟩
      exact ⟨w, ⟨w, hw, hE⟩, rfl⟩
    · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
      exact ⟨_, EL₂ j hs _ hx, hEE x, rfl⟩
  rw [e]
  exact (hs.fg.map _).map _
theorem lin2b₂ {m : ℕ} (b : Module.Basis (Fin m) (Ol l) (SymmetrisedEigenlattice l j n u L D P)) :
    LinearIndependent (Ql l) (fun i => (b i : W)) ∧
      Submodule.span (Ql l) (Set.range fun i => (b i : W)) = SymmetrisedEigenspace l j n u D P := by
  refine ⟨?_, le_antisymm ?_ ?_⟩
  · have h1 : LinearIndependent (Ol l) (fun i => (b i : W)) :=
      b.linearIndependent.map' (SymmetrisedEigenlattice l j n u L D P).subtype (Submodule.ker_subtype _)
    exact (LinearIndependent.iff_fractionRing (Ol l) (Ql l)).1 h1
  · refine Submodule.span_le.2 ?_
    rintro _ ⟨i, rfl⟩
    exact (b i).2.2
  · rintro _ ⟨y, rfl⟩
    set B := Submodule.span (Ql l) (Set.range fun i => (b i : W)) with hB
    have hL : ∀ x ∈ L, (SumOverPowers l n u P ∘ₗ CharacterProjector l j (DworkFamily.labelNat (M + 1) n u) D) x ∈ B := fun x hx => by
      have hEE := LinearMap.congr_fun (projector_idempotent j (DworkFamily.labelNat (M + 1) n u) hs.Dm) x
      rw [LinearMap.comp_apply] at hEE
      have h1 : (SumOverPowers l n u P ∘ₗ CharacterProjector l j (DworkFamily.labelNat (M + 1) n u) D) x ∈ SymmetrisedEigenlattice l j n u L D P :=
        (mem_LSG_iff j hs _).2 ⟨_, EL₂ j hs _ hx, hEE, rfl⟩
      have h2 := b.linearCombination_repr ⟨_, h1⟩
      have h3 := congrArg Subtype.val h2
      simp only [] at h3
      rw [← h3, Finsupp.linearCombination_apply, Finsupp.sum, Submodule.coe_sum]
      refine B.sum_mem fun i _ => ?_
      exact B.smul_mem ((b.repr ⟨_, h1⟩ i : Ol l) : Ql l) (Submodule.subset_span ⟨i, rfl⟩)
    have hT : (⊤ : Submodule (Ql l) W) ≤ B.comap (SumOverPowers l n u P ∘ₗ CharacterProjector l j (DworkFamily.labelNat (M + 1) n u) D) := by
      rw [← hs.span]
      exact Submodule.span_le.2 fun x hx => hL x hx
    exact hT Submodule.mem_top
theorem lin2a₂ : Nonempty (Module.Basis (Fin (Module.finrank (Ql l) (SymmetrisedEigenspace l j n u D P))) (Ol l) (SymmetrisedEigenlattice l j n u L D P)) := by
  have : Module.Finite (Ol l) (SymmetrisedEigenlattice l j n u L D P) := Module.Finite.iff_fg.2 (LSG_finitelyGenerated j hs)
  have : Module.Flat (Ol l) (SymmetrisedEigenlattice l j n u L D P) :=
    Module.Flat.flat_iff_torsion_eq_bot_of_isBezout.2 (tors_free _)
  have : Module.Free (Ol l) (SymmetrisedEigenlattice l j n u L D P) := Module.free_of_flat_of_isLocalRing
  let b0 := (Module.Free.chooseBasis (Ol l) (SymmetrisedEigenlattice l j n u L D P)).reindex
    (Fintype.equivFin (Module.Free.ChooseBasisIndex (Ol l) (SymmetrisedEigenlattice l j n u L D P)))
  obtain ⟨h1, h2⟩ := lin2b₂ j hs b0
  have h3 := finrank_span_eq_card h1
  rw [h2, Fintype.card_fin] at h3
  exact ⟨b0.reindex (finCongr h3.symm)⟩
end sys
end DworkFibreLabels
open DworkFibreRepresentation DworkFibreLabels in
theorem eigenProjectorBasicFacts_rankTwo : T.EigenProjectorBasicsInclRankTwo := by
  intro l _ M n u W _ _ L D P j hs E S
  exact ⟨projector_idempotent j _ hs.Dm, fun v hv => EL₂ j hs _ hv, fun ξ hξ => operator_comp_projector j _ hs.Dm hξ, fun v hv => ES₂ j hs hv,
    fun v => mem_LSG_iff j hs v⟩
open DworkFibreRepresentation DworkFibreLabels in
theorem symmetrisedLatticeFree_rankTwo : T.SymmetrisedLatticeFreeInclRankTwo := by
  intro l _ M n u W _ _ L D P j hs
  exact ⟨lin2a₂ j hs, fun b => lin2b₂ j hs b⟩
end DworkFamily.G
end
end
end
section

open CategoryTheory Limits AlgebraicGeometry MvPolynomial EtaleCohomologyTheory.CoefficientVectorLinearForm CharactersWithLocalConditions AutomorphyLiftingStatement NumberField IsDedekindDomain
open scoped Classical TensorProduct

noncomputable section
namespace DworkFamily.G
attribute [local instance] MvPolynomial.gradedAlgebra
namespace FermatDiagonalActionJacobiCount
variable {l : ℕ} [Fact l.Prime] {m M : ℕ} [NeZero m]

theorem over_ex (k : Fld) [FiniteDimensional ℚ k] (P : Ideal Zb) (hP : P.IsMaximal) :
    ∃ (w : HeightOneSpectrum (𝓞 k)) (v : UnitarySimilitudeShimura.Over k w), v.P = P := by
  haveI : NumberField k := { to_finiteDimensional := inferInstance }
  haveI : (P.under (𝓞 k)).IsMaximal := CompatibilityTheory.Ideal.isMaximal_comap_of_isIntegral_of_isMaximal P
  exact ⟨⟨P.under (𝓞 k), inferInstance, Ring.ne_bot_of_isMaximal_of_not_isField inferInstance
    (RingOfIntegers.not_isField k)⟩, ⟨P, hP, rfl⟩, rfl⟩

theorem toQ_fix {k : Fld} (w : HeightOneSpectrum (𝓞 k)) {g : G} (hg : g ∈ Gal k) :
    (g : Qb →+* Qb).comp (UnitarySimilitudeShimura.LocalizedIntegers.toQ w) = UnitarySimilitudeShimura.LocalizedIntegers.toQ w := by
  ext x
  exact hg ⟨_, (UnitarySimilitudeShimura.LocalizedIntegers.toK w x).2⟩

theorem alg_fix {k : Fld} {g : G} (hg : g ∈ Gal k) :
    (g : Qb →+* Qb).comp (algebraMap k Qb) = algebraMap k Qb := by
  ext x
  exact hg x

theorem m_unit {k : Fld} {w : HeightOneSpectrum (𝓞 k)} (v : UnitarySimilitudeShimura.Over k w) (hm : (m : Zb) ∉ v.P) :
    IsUnit (m : UnitarySimilitudeShimura.LocalizedIntegers w) := by
  have h : ((m : ℕ) : 𝓞 k) ∈ w.asIdeal.primeCompl := fun e => hm (by
    rw [v.ov] at e
    simpa using e)
  simpa using IsLocalization.map_units (M := w.asIdeal.primeCompl) (UnitarySimilitudeShimura.LocalizedIntegers w) ⟨_, h⟩

theorem subquotient_of_intertwining_equiv {V H : Type} [AddCommGroup V] [Module ℚ_[l] V] [AddCommGroup H] [Module ℚ_[l] H]
    (T : V ≃ₗ[ℚ_[l]] H) (Hs : Subgroup G) (ρ : G → Module.End ℚ_[l] V) (σ : G → Module.End ℚ_[l] H)
    (hint : ∀ g ∈ Hs, ∀ x, σ g (T x) = T (ρ g x)) {n : ℕ} (r : Rep n (Ql l)) :
    UnitarySimilitudeShimura.SubQ Hs ρ r → UnitarySimilitudeShimura.SubQ Hs σ r := by
  rintro ⟨A, π, hs, h⟩
  let L : (Ql l ⊗[ℚ_[l]] V) ≃ₗ[Ql l] (Ql l ⊗[ℚ_[l]] H) := LinearEquiv.baseChange ℚ_[l] (Ql l) V H T
  have hL : ∀ g ∈ Hs, ∀ x, (σ g).baseChange (Ql l) (L x) = L ((ρ g).baseChange (Ql l) x) := by
    intro g hg x
    induction x using TensorProduct.induction_on with
    | zero => simp
    | tmul a b => simp [L, LinearEquiv.baseChange, hint g hg]
    | add x y hx hy => simp only [map_add, hx, hy]
  refine ⟨A.map L.toLinearMap, π ∘ₗ (L.submoduleMap A).symm.toLinearMap, ?_, fun g hg x => ?_⟩
  · simpa using hs
  · obtain ⟨y, hy⟩ := (L.submoduleMap A).surjective x
    subst hy
    obtain ⟨h1, h2⟩ := h g hg y
    have e : (σ g).baseChange (Ql l) ((L.submoduleMap A y : A.map L.toLinearMap) : _) =
        L ((ρ g).baseChange (Ql l) y) := hL g hg _
    have mem : (σ g).baseChange (Ql l) ((L.submoduleMap A y : A.map L.toLinearMap) : _) ∈ A.map L.toLinearMap := by
      rw [e]; exact ⟨_, h1, rfl⟩
    refine ⟨mem, ?_⟩
    have e2 : (⟨_, mem⟩ : A.map L.toLinearMap) = L.submoduleMap A ⟨_, h1⟩ := Subtype.ext e
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply, e2, h2]

variable (D : FermatVarietyData m M)

namespace FermatVarietyData
theorem smoothProper_fQ (hM : 1 ≤ M) : UnitarySimilitudeShimura.SP (M - 1) D.fQ :=
  smoothProper_fermat (Nat.pos_of_ne_zero (NeZero.ne m)) hM (by simpa using (NeZero.ne m)) D.hQ

theorem f_cont (hM : 1 ≤ M) (k : Fld) [FiniteDimensional ℚ k] (i : ℕ) (x : ((EtaleCohomologyTheory.W l)).H D.BaseChangeToQbar₂ i)
    (u : Module.Dual ℚ_[l] (((EtaleCohomologyTheory.W l)).H D.BaseChangeToQbar₂ i)) :
    ContinuousOn (fun g => u (D.galoisCohomologyAction ((EtaleCohomologyTheory.W l)) (EtaleCohomologyTheory.weilCoh l) i g x)) (Gal k) := by
  obtain ⟨t⟩ := tw_ne D (algebraMap k Qb)
  have sp : UnitarySimilitudeShimura.SP (M - 1) t.fA := smoothProper_fermat (Nat.pos_of_ne_zero (NeZero.ne m)) hM
    (by simpa using (NeZero.ne m)) t.hA
  have := (EtaleCohomologyTheory.weilCoh l).cont k t.fA (M - 1) i sp (t.Tq _ (EtaleCohomologyTheory.weilCoh l) i x)
    (u ∘ₗ (t.Tq _ (EtaleCohomologyTheory.weilCoh l) i).symm.toLinearMap)
  refine this.congr fun g hg => ?_
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe]
  rw [FermatModelOver.gal_Tq_eq_Tq_galoisCohomologyAction _ _ t i g (alg_fix hg), LinearEquiv.symm_apply_apply]

theorem f_unr (hM : 1 ≤ M) (P : Ideal Zb) (k : Fld) [FiniteDimensional ℚ k] (hP : P.IsMaximal) (hl : (l : Zb) ∉ P)
    (hm : (m : Zb) ∉ P) (i : ℕ) (g : G) (hg : g ∈ Ine P ⊓ Gal k) : D.galoisCohomologyAction ((EtaleCohomologyTheory.W l)) (EtaleCohomologyTheory.weilCoh l) i g = 1 := by
  obtain ⟨w, v, rfl⟩ := over_ex k P hP
  obtain ⟨t⟩ := tw_ne D (UnitarySimilitudeShimura.LocalizedIntegers.toQ w)
  have sp : UnitarySimilitudeShimura.SP (M - 1) t.fA := smoothProper_fermat (Nat.pos_of_ne_zero (NeZero.ne m)) hM (m_unit v hm) t.hA
  have := (EtaleCohomologyTheory.weilCoh l).unr k w v t.fA (M - 1) i sp hl g hg
  ext x
  apply (t.Tq _ (EtaleCohomologyTheory.weilCoh l) i).injective
  rw [← FermatModelOver.gal_Tq_eq_Tq_galoisCohomologyAction _ _ t i g (toQ_fix w hg.2), this]
  rfl

theorem f_cris (hM : 1 ≤ M) (P : Ideal Zb) (k : Fld) [FiniteDimensional ℚ k] (hP : P.IsMaximal) (hl : (l : Zb) ∈ P)
    (hm : (m : Zb) ∉ P) (r : Rep 1 (Ol l)) (hr : IsRep (loc k P) r)
    (hs : UnitarySimilitudeShimura.SubQ (loc k P) (fun g => D.galoisCohomologyAction ((EtaleCohomologyTheory.W l)) (EtaleCohomologyTheory.weilCoh l) (M - 1) g) (gen r)) :
    TameTaylorWilesSystems.Box 1 (M - 1) k P r := by
  obtain ⟨w, v, rfl⟩ := over_ex k P hP
  obtain ⟨t⟩ := tw_ne D (UnitarySimilitudeShimura.LocalizedIntegers.toQ w)
  have sp : UnitarySimilitudeShimura.SP (M - 1) t.fA := smoothProper_fermat (Nat.pos_of_ne_zero (NeZero.ne m)) hM (m_unit v hm) t.hA
  have hC : ((EtaleCohomologyTheory.W l)).Cris := PerfectRingCohomology.cris' l _ (EtaleCohomologyTheory.weilCoh l) (EtaleCohomologyTheory.etIn l)
  have := hC k w v t.fA (M - 1) (M - 1) 1 r sp hl hr (subquotient_of_intertwining_equiv (t.Tq _ (EtaleCohomologyTheory.weilCoh l) (M - 1)) _ _ _
    (fun g hg x => FermatModelOver.gal_Tq_eq_Tq_galoisCohomologyAction _ _ t _ g (toQ_fix w (Subgroup.mem_inf.1 hg).2) x) _ hs)
  refine ⟨this.1, this.2.choose, this.2.choose_spec.1, fun j _ a ha => ?_⟩
  exact this.2.choose_spec.2 j a ha

theorem f_b (hM : 1 ≤ M) : ∃ b : ((EtaleCohomologyTheory.W l)).H D.BaseChangeToQbar₂ (M - 1) →ₗ[ℚ_[l]] ((EtaleCohomologyTheory.W l)).H D.BaseChangeToQbar₂ (M - 1) →ₗ[ℚ_[l]] ℚ_[l],
    (∀ x, (∀ y, b x y = 0) → x = 0) ∧
    (∀ ξ x y, b (D.rho ((EtaleCohomologyTheory.W l)) (EtaleCohomologyTheory.weilCoh l) (M - 1) ξ x) (D.rho ((EtaleCohomologyTheory.W l)) (EtaleCohomologyTheory.weilCoh l) (M - 1) ξ y) = b x y) ∧
    ∀ (g : G) x y, eps l g ^ (M - 1) * algebraMap ℚ_[l] (Ql l)
      (b (D.galoisCohomologyAction ((EtaleCohomologyTheory.W l)) (EtaleCohomologyTheory.weilCoh l) (M - 1) g x) (D.galoisCohomologyAction ((EtaleCohomologyTheory.W l)) (EtaleCohomologyTheory.weilCoh l) (M - 1) g y)) =
      algebraMap ℚ_[l] (Ql l) (b x y) := by
  have h2 : (M - 1) + (M - 1) = 2 * (M - 1) := by omega
  obtain ⟨b, b1, b2⟩ := EtaleCohomologyTheory.exists_pairing_pull_equivariant (l := l) (D.smoothProper_fQ hM) h2
  have sq : ∀ (g : G), IsPullback (D.gm g) D.fQ D.fQ (UnitarySimilitudeShimura.spectrumMap₂ (g : Qb →+* Qb)) := fun g => by
    have : IsIso (UnitarySimilitudeShimura.spectrumMap₂ (g : Qb →+* Qb)) := by
      refine ⟨UnitarySimilitudeShimura.spectrumMap₂ ((g⁻¹ : G) : Qb →+* Qb), ?_, ?_⟩ <;>
      · simp only [UnitarySimilitudeShimura.spectrumMap₂, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
        have e1 : ((g : Qb →+* Qb)).comp ((g⁻¹ : G) : Qb →+* Qb) = RingHom.id Qb := by ext x; simp
        have e2 : (((g⁻¹ : G) : Qb →+* Qb)).comp (g : Qb →+* Qb) = RingHom.id Qb := by ext x; simp
        simp [e1, e2]
    exact IsPullback.of_horiz_isIso ⟨D.gm_over g⟩
  refine ⟨b, b1, fun ξ x y => ?_, fun g x y => b2 g (D.gm g) (sq g) x y⟩
  have s1 : IsPullback (D.h ξ) D.fQ D.fQ (UnitarySimilitudeShimura.spectrumMap₂ ((1 : G) : Qb →+* Qb)) := by
    have e : UnitarySimilitudeShimura.spectrumMap₂ ((1 : G) : Qb →+* Qb) = 𝟙 _ := by
      have : ((1 : G) : Qb →+* Qb) = RingHom.id Qb := RingHom.ext fun _ => rfl
      rw [this]; simp [UnitarySimilitudeShimura.spectrumMap₂]
    rw [e]
    exact IsPullback.of_horiz_isIso ⟨by rw [h_over, Category.comp_id]⟩
  have := b2 1 (D.h ξ) s1 x y
  have e1 : eps l (1 : G) = 1 := by
    have e0 : AlgEquiv.toRingEquiv (1 : G) = 1 := rfl
    simp [eps, e0]
  rw [e1, one_pow, one_mul] at this
  exact (algebraMap ℚ_[l] (Ql l)).injective this
end FermatVarietyData
end FermatDiagonalActionJacobiCount
end DworkFamily.G
end
end
section

open CategoryTheory Limits AlgebraicGeometry MvPolynomial EtaleCohomologyTheory.CoefficientVectorLinearForm CharactersWithLocalConditions AutomorphyLiftingStatement TensorProduct NumberField IsDedekindDomain
open scoped Classical
noncomputable section
namespace DworkFamily.G
attribute [local instance] MvPolynomial.gradedAlgebra
namespace DworkGaloisStabiliser
open DworkFibreRepresentation
variable {l : ℕ} [Fact l.Prime] {M n u : ℕ} (hM : 1 ≤ M) (j : Qb →+* Ql l)

section basic
variable {k : Fld} {c τ : Qb}
theorem k0_le (hK : DworkFamily.K0 (M + 1) n u ≤ k) (hc : c ∈ k) (ht : τ ∈ k) : k0 (M := M) n u c τ ≤ k := by
  refine sup_le hK ?_
  rw [IntermediateField.adjoin_le_iff]
  rintro x (rfl | rfl)
  · exact hc
  · exact ht

theorem gal_le {k k' : Fld} (h : k ≤ k') : Gal k' ≤ Gal k :=
  fun _ hg => mem_Gal.2 fun x hx => mem_Gal.1 hg x (h hx)

theorem fd_le {k k' : Fld} (h : k ≤ k') [FiniteDimensional ℚ k'] : FiniteDimensional ℚ k :=
  FiniteDimensional.of_injective (IntermediateField.inclusion h).toLinearMap
    (IntermediateField.inclusion h).injective

theorem smoothProper_dwork_fibre (hc : c ≠ 0) (ht : τ ^ (M + 1) ≠ c) : UnitarySimilitudeShimura.SP (M - 1) (ff hM n u c τ) := by
  have u1 : IsUnit (((M + 1 : ℕ)) : k0 (M := M) n u c τ) := IsUnit.mk0 _ (Nat.cast_ne_zero.2 (by omega))
  have u2 : IsUnit (⟨c, c_mem n u c τ⟩ : k0 (M := M) n u c τ) :=
    IsUnit.mk0 _ fun e => hc (congrArg Subtype.val e)
  have u3 : IsUnit ((⟨τ, t_mem n u c τ⟩ : k0 (M := M) n u c τ) ^ (M + 1) - ⟨c, c_mem n u c τ⟩) :=
    IsUnit.mk0 _ fun e => ht (by
      have := congrArg Subtype.val e
      simpa [sub_eq_zero] using this)
  have := hypersurfaceSmoothProjective_holds _ M (M + 1) _ _ _ hM (Nat.succ_pos _) (((dworkFormJacobianCriterion_holds _ M hM).1 _ _).1) (dwH hM _ _)
    (((dworkFormJacobianCriterion_holds _ M hM).1 _ _).2 u1 u2 u3)
  exact this

theorem fin_H (h : Hy) (hP : DworkFamily.Par (M + 1) n u) (hl : ¬ l ∣ M + 1) (hc : c ≠ 0) (ht : τ ^ (M + 1) ≠ c) (r : ℕ) :
    FiniteDimensional ℚ_[l] ((EtaleCohomologyTheory.W l).H (geometricDworkFibre hM n u c τ) r) :=
  ((EtaleCohomologyTheory.weilCoh l).fin _ _ (h.sq l c τ (iq hM n u c τ) hM hP hl hc ht (iqH hM n u c τ)).1).1 r

theorem R_eq (h : Hy) (hP : DworkFamily.Par (M + 1) n u) (hl : ¬ l ∣ M + 1) (hD : T.SmoothDworkFibreRank l hM n u j) (hc : c ≠ 0)
    (ht : τ ^ (M + 1) ≠ c) : ∃ b : Module.Basis (Fin n) (Ol l) (LL hM j n u c τ),
      ∀ g, R l hM n u j c τ g = mxB l b (FibreGaloisOperator (l := l) hM n u c τ (M - 1) g) := by
  obtain ⟨b, hb⟩ := exists_basis_fm_eq_matrix hM j h hP hl hc ht (hD c τ hc ht).1
  exact ⟨b, fun g => by rw [DworkFibreRepresentation.R, if_pos ⟨hc, ht⟩, hb]⟩

theorem fibre_galois_action_mul (h : Hy) (hP : DworkFamily.Par (M + 1) n u) {g g' : G} (hg : g ∈ Gal (k0 (M := M) n u c τ))
    (hg' : g' ∈ Gal (k0 (M := M) n u c τ)) :
    FibreGaloisOperator (l := l) hM n u c τ (M - 1) (g * g') =
      FibreGaloisOperator (l := l) hM n u c τ (M - 1) g ∘ₗ FibreGaloisOperator (l := l) hM n u c τ (M - 1) g' := by
  rw [FibreGaloisOperator, FibreGaloisOperator, FibreGaloisOperator, ← (h.pl l).2.1, ← (h.gq l hM n u c τ hP).2.1 g hg g' hg']

theorem stab (h : Hy) (hP : DworkFamily.Par (M + 1) n u) (hl : ¬ l ∣ M + 1) (hc : c ≠ 0) (ht : τ ^ (M + 1) ≠ c) {g : G}
    (hg : g ∈ Gal (k0 (M := M) n u c τ)) : Stab l (LL hM j n u c τ) (FibreGaloisOperator (l := l) hM n u c τ (M - 1) g) := by
  obtain ⟨_, _, _, _, _, h1, _⟩ := gal_act hM j h hP hl hc ht hg
  exact h1
end basic

theorem subquotient_of_stable_lattice_basis {H : Type} [AddCommGroup H] [Module ℚ_[l] H] {L : Submodule (Ol l) (Ql l ⊗[ℚ_[l]] H)} {m : ℕ}
    (b : Module.Basis (Fin m) (Ol l) L) (Hs : Subgroup G) (ρ : G → Module.End ℚ_[l] H) (r : Rep m (Ol l))
    (hli : LinearIndependent (Ql l) fun i => (b i : Ql l ⊗[ℚ_[l]] H))
    (hf : ∀ g ∈ Hs, ∀ i, (ρ g).baseChange (Ql l) (b i : Ql l ⊗[ℚ_[l]] H) =
      ∑ k, (((r g).val k i : Ol l) : Ql l) • (b k : Ql l ⊗[ℚ_[l]] H)) : UnitarySimilitudeShimura.SubQ Hs ρ (gen r) := by
  let B := Module.Basis.span hli
  have hB : ∀ i, ((B i : _) : Ql l ⊗[ℚ_[l]] H) = b i := fun i => by
    rw [show B i = _ from Module.Basis.span_apply hli i]
  refine ⟨Submodule.span (Ql l) (Set.range fun i => (b i : Ql l ⊗[ℚ_[l]] H)), B.equivFun.toLinearMap,
    B.equivFun.surjective, fun g hg x => ?_⟩
  have hx : (x : Ql l ⊗[ℚ_[l]] H) = ∑ i, B.equivFun x i • (b i : Ql l ⊗[ℚ_[l]] H) := by
    have := congrArg Subtype.val (B.sum_equivFun x)
    simp only [Submodule.coe_sum, Submodule.coe_smul, hB] at this
    exact this.symm
  have e : (ρ g).baseChange (Ql l) x =
      ∑ k, ((gen r g).val.mulVec (B.equivFun x) k) • (b k : Ql l ⊗[ℚ_[l]] H) := by
    conv_lhs => rw [hx]
    simp only [map_sum, map_smul, hf g hg, Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← Finset.sum_smul]
    congr 1
    simp only [Matrix.mulVec, dotProduct]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [mul_comm]
    rfl
  have mem : (ρ g).baseChange (Ql l) x ∈ Submodule.span (Ql l) (Set.range fun i => (b i : Ql l ⊗[ℚ_[l]] H)) := by
    rw [e]
    exact sum_mem fun k _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, rfl⟩)
  refine ⟨mem, ?_⟩
  have e2 : (⟨_, mem⟩ : Submodule.span (Ql l) (Set.range fun i => (b i : Ql l ⊗[ℚ_[l]] H))) =
      B.equivFun.symm ((gen r g).val.mulVec (B.equivFun x)) := by
    apply Subtype.ext
    rw [Module.Basis.equivFun_symm_apply]
    simp only [Submodule.coe_sum, Submodule.coe_smul, hB]
    exact e
  rw [e2]
  exact LinearEquiv.apply_symm_apply _ _

def pe {X Y : Scheme.{0}} (e : X ⟶ Y) [IsIso e] (i : ℕ) : (EtaleCohomologyTheory.W l).H Y i ≃ₗ[ℚ_[l]] (EtaleCohomologyTheory.W l).H X i :=
  LinearEquiv.ofLinearMap ((EtaleCohomologyTheory.W l).pull e i) ((EtaleCohomologyTheory.W l).pull (inv e) i)
    (by rw [← (EtaleCohomologyTheory.weilCoh l).pull_comp, IsIso.hom_inv_id, (EtaleCohomologyTheory.weilCoh l).pull_id])
    (by rw [← (EtaleCohomologyTheory.weilCoh l).pull_comp, IsIso.inv_hom_id, (EtaleCohomologyTheory.weilCoh l).pull_id])

theorem pullbackEquiv_apply₂ {X Y : Scheme.{0}} (e : X ⟶ Y) [IsIso e] (i : ℕ) (x : (EtaleCohomologyTheory.W l).H Y i) :
    pe (l := l) e i x = (EtaleCohomologyTheory.W l).pull e i x := rfl

theorem pull_sq {X Y : Scheme.{0}} {e : X ⟶ Y} {a : X ⟶ X} {b : Y ⟶ Y} (s : a ≫ e = e ≫ b) (i : ℕ)
    (x : (EtaleCohomologyTheory.W l).H Y i) : (EtaleCohomologyTheory.W l).pull a i ((EtaleCohomologyTheory.W l).pull e i x) = (EtaleCohomologyTheory.W l).pull e i ((EtaleCohomologyTheory.W l).pull b i x) := by
  have := congrArg (fun t => (EtaleCohomologyTheory.W l).pull t i x) s
  simpa only [(EtaleCohomologyTheory.weilCoh l).pull_comp, LinearMap.comp_apply] using this
end DworkGaloisStabiliser
end DworkFamily.G
end
end
section

open CategoryTheory Limits AlgebraicGeometry MvPolynomial EtaleCohomologyTheory.CoefficientVectorLinearForm CharactersWithLocalConditions AutomorphyLiftingStatement TensorProduct NumberField IsDedekindDomain
open scoped Classical
noncomputable section
namespace DworkFamily.G
attribute [local instance] MvPolynomial.gradedAlgebra
open DworkFibreRepresentation DworkGaloisStabiliser
variable {l : ℕ} [Fact l.Prime] {M n u : ℕ} (hM : 1 ≤ M) (j : Qb →+* Ql l)

theorem DworkGaloisStabiliser.good_ne {P : Ideal Zb} {c τ : Qb} {cb τb : Zb ⧸ P} (hG : DworkFamily.Good (M + 1) P c τ cb τb) :
    c ≠ 0 ∧ τ ^ (M + 1) ≠ c := by
  obtain ⟨c', τ', rfl, rfl, h1, h2, -, -⟩ := hG
  refine ⟨fun e => h1 ?_, fun e => h2 ?_⟩
  · have : c' = 0 := Subtype.ext e
    rw [this]
    exact P.zero_mem
  · have : τ' ^ (M + 1) - c' = 0 := sub_eq_zero.2 (Subtype.ext ((map_pow (algebraMap Zb Qb) τ' (M + 1)).trans e))
    rw [this]
    exact P.zero_mem

theorem f_rep (h : Hy) (hP : DworkFamily.Par (M + 1) n u) (hl : ¬ l ∣ M + 1) (hD : T.SmoothDworkFibreRank l hM n u j) :
    T.DworkFibreIsRep l hM n u j := by
  intro k c τ hfd hK hc hτ hc0 ht
  have := hfd
  have hk := k0_le (M := M) (n := n) (u := u) hK hc hτ
  have hsub := gal_le hk
  have : FiniteDimensional ℚ (k0 (M := M) n u c τ) := fd_le hk
  have := fin_H (l := l) hM h hP hl hc0 ht (M - 1)
  obtain ⟨b, hb⟩ := R_eq hM j h hP hl hD hc0 ht
  refine ⟨fun a ha a' ha' => ?_, ?_⟩
  · rw [hb, hb, hb, fibre_galois_action_mul hM h hP (hsub ha) (hsub ha')]
    exact (h.l4 l b b).1 _ _ (stab hM j h hP hl hc0 ht (hsub ha)) (stab hM j h hP hl hc0 ht (hsub ha'))
  · have key := h.l5 l (H := (EtaleCohomologyTheory.W l).H (geometricDworkFibre hM n u c τ) (M - 1)) (Gal (k0 (M := M) n u c τ) : Set G)
      (fun g => (EtaleCohomologyTheory.W l).pull (gm hM n u c τ g) (M - 1)) (LL hM j n u c τ) b
      ((symmetrisedLatticeFree_holds l j (sys hM h hP hl hc0 ht (M - 1))).2 b).1
      (fun g hg => stab hM j h hP hl hc0 ht hg)
      (fun x v => (continuous_algebraMap ℚ_[l] (Ql l)).comp_continuousOn
        ((EtaleCohomologyTheory.weilCoh l).cont _ (ff hM n u c τ) (M - 1) (M - 1) (smoothProper_dwork_fibre hM hc0 ht) x v))
    refine (key.mono hsub).congr fun g _ => ?_
    show (Matrix.GeneralLinearGroup.map _ (DworkFibreRepresentation.R l hM n u j c τ g)).val = _
    rw [hb]
    rfl

theorem f_unr (h : Hy) (hP : DworkFamily.Par (M + 1) n u) (hl : ¬ l ∣ M + 1) (hD : T.SmoothDworkFibreRank l hM n u j) :
    T.DworkFibreUnramified l hM n u j := by
  intro k c τ P cb τb hfd hK hc hτ hPm hlP hN hG g hg
  have := hfd
  obtain ⟨hc0, ht⟩ := good_ne hG
  obtain ⟨b, hb⟩ := R_eq hM j h hP hl hD hc0 ht
  obtain ⟨w, v, X', i', c', τ', e, rfl, -, -, -, -, -, -, sp, hiso, hgal, -⟩ :=
    dwork_integral_model hM n u k c τ P cb τb hK hc hτ hPm hN hG
  have := hiso
  have h1 := (EtaleCohomologyTheory.weilCoh l).unr k w v _ (M - 1) (M - 1) sp hlP g hg
  have h2 : (EtaleCohomologyTheory.W l).pull (gm hM n u c τ g) (M - 1) = LinearMap.id := by
    refine LinearMap.ext fun x => ?_
    apply (pe (l := l) e (M - 1)).injective
    have h3 := pull_sq (l := l) (hgal g hg.2) (M - 1) x
    have h4 : (EtaleCohomologyTheory.W l).pull (UnitarySimilitudeShimura.galMap (i' ≫ ProjSpace.π (UnitarySimilitudeShimura.LocalizedIntegers w) M) (UnitarySimilitudeShimura.LocalizedIntegers.toQ w) (g : Qb →+* Qb)) (M - 1) = 1 := h1
    rw [h4] at h3
    exact h3.symm
  have h5 : FibreGaloisOperator (l := l) hM n u c τ (M - 1) g = LinearMap.id := by
    rw [FibreGaloisOperator, pb, h2, LinearMap.baseChange_id]
  rw [hb, h5]
  exact (h.l4 l b b).2.1

theorem f_cris (h : Hy) (hP : DworkFamily.Par (M + 1) n u) (hl : ¬ l ∣ M + 1) (hD : T.SmoothDworkFibreRank l hM n u j) :
    T.DworkFibreCrystalline l hM n u j := by
  intro k c τ P cb τb hfd hK hc hτ hPm hlP hN hG
  have := hfd
  obtain ⟨hc0, ht⟩ := good_ne hG
  obtain ⟨b, hb⟩ := R_eq hM j h hP hl hD hc0 ht
  have hsub := gal_le (k0_le (M := M) (n := n) (u := u) hK hc hτ)
  have hR := f_rep hM j h hP hl hD k c τ hfd hK hc hτ hc0 ht
  obtain ⟨w, v, X', i', c', τ', e, rfl, -, -, -, -, -, -, sp, hiso, hgal, -⟩ :=
    dwork_integral_model hM n u k c τ P cb τb hK hc hτ hPm hN hG
  have := hiso
  have hl' : loc k v.P ≤ Gal k := inf_le_right
  have hC : (EtaleCohomologyTheory.W l).Cris := PerfectRingCohomology.cris' l _ (EtaleCohomologyTheory.weilCoh l) (EtaleCohomologyTheory.etIn l)
  have s0 : UnitarySimilitudeShimura.SubQ (loc k v.P) (fun g => (EtaleCohomologyTheory.W l).pull (gm hM n u c τ g) (M - 1))
      (gen (DworkFibreRepresentation.R l hM n u j c τ)) :=
    subquotient_of_stable_lattice_basis b _ _ _ ((symmetrisedLatticeFree_holds l j (sys hM h hP hl hc0 ht (M - 1))).2 b).1 fun g hg i => by
      rw [hb g]
      exact (h.l4 l b b).2.2.1 _ (stab hM j h hP hl hc0 ht (hsub (hl' hg))) i
  have s1 := FermatDiagonalActionJacobiCount.subquotient_of_intertwining_equiv (pe (l := l) e (M - 1)) _ _
    ((EtaleCohomologyTheory.W l).gal (i' ≫ ProjSpace.π (UnitarySimilitudeShimura.LocalizedIntegers w) M) (UnitarySimilitudeShimura.LocalizedIntegers.toQ w) (M - 1))
    (fun g hg x => pull_sq (hgal g (hl' hg)) (M - 1) x) _ s0
  have := hC k w v _ (M - 1) (M - 1) n _ sp hlP
    ⟨fun x hx y hy => hR.1 x (hl' hx) y (hl' hy), hR.2.mono hl'⟩ s1
  have e2 : M + 1 - 2 = M - 1 := by omega
  rw [e2]
  exact ⟨this.1, this.2.choose, this.2.choose_spec.1, fun j' _ a ha => this.2.choose_spec.2 j' a ha⟩

theorem f_rat (h : Hy) (hP : DworkFamily.Par (M + 1) n u) (hl : ¬ l ∣ M + 1) (hD : T.SmoothDworkFibreRank l hM n u j) :
    T.DworkFibreRational l hM n u j := by
  intro k c τ hfd hK hc hτ hc0 ht g hg f hf
  have := hfd
  obtain ⟨b, hb⟩ := R_eq hM j h hP hl hD hc0 ht
  have hg0 := gal_le (k0_le (M := M) (n := n) (u := u) hK hc hτ) hg
  have hi := inv_mem hg0
  have hG := h.gq l hM n u c τ hP
  obtain ⟨s, s', hs, e, hO, -, -⟩ := gal_act hM j h hP hl hc0 ht hg0
  have hO' := actsOnRootsOfUnityByPow_inv hO e (show 1 < M + 1 by omega)
  have c1 : (EtaleCohomologyTheory.W l).pull (gm hM n u c τ g) (M - 1) * (EtaleCohomologyTheory.W l).pull (gm hM n u c τ g⁻¹) (M - 1) = 1 := by
    rw [Module.End.mul_eq_comp, ← (EtaleCohomologyTheory.weilCoh l).pull_comp, ← hG.2.1 g hg0 _ hi, mul_inv_cancel, hG.2.2.1,
      (EtaleCohomologyTheory.weilCoh l).pull_id]
    rfl
  have c2 : (EtaleCohomologyTheory.W l).pull (gm hM n u c τ g⁻¹) (M - 1) * (EtaleCohomologyTheory.W l).pull (gm hM n u c τ g) (M - 1) = 1 := by
    rw [Module.End.mul_eq_comp, ← (EtaleCohomologyTheory.weilCoh l).pull_comp, ← hG.2.1 _ hi g hg0, inv_mul_cancel, hG.2.2.1,
      (EtaleCohomologyTheory.weilCoh l).pull_id]
    rfl
  have key := DworkRationalTraces.reducedTraceCyclotomic_of_autTrace h.l3 l (H := (EtaleCohomologyTheory.W l).H (geometricDworkFibre hM n u c τ) (M - 1)) (L := Lat l _ (M - 1))
    (fun ξ => (EtaleCohomologyTheory.W l).pull ((fA hM n u c τ).h ξ) (M - 1)) (fun a => (EtaleCohomologyTheory.W l).pull ((fA hM n u c τ).p a) (M - 1))
    j s s' _ _ b f (sys hM h hP hl hc0 ht (M - 1)) hs e (hG.2.2.2 g hg0 s hO (M - 1)) (hG.2.2.2 _ hi s' hO' (M - 1))
    c1 c2 (fun v hv => (h.pl l).2.2 _ _ v hv) (fun v hv => (h.pl l).2.2 _ _ v hv) hf
  have e2 : (red (DworkFibreRepresentation.R l hM n u j c τ) g).val =
      (mxB l b (((EtaleCohomologyTheory.W l).pull (gm hM n u c τ g) (M - 1)).baseChange (Ql l))).val.map
        (IsLocalRing.residue (Ol l)) := by
    show (Matrix.GeneralLinearGroup.map _ (DworkFibreRepresentation.R l hM n u j c τ g)).val = _
    rw [hb]
    rfl
  rw [e2]
  exact key
end DworkFamily.G
end
end
section
set_option linter.unusedSectionVars false
section
open CharactersWithLocalConditions AutomorphyLiftingStatement Polynomial
open scoped NumberField
noncomputable section
namespace DworkFamily.G
namespace BaseFieldRootsOfUnity
theorem base_field_acts_through_subgroup : T.BaseFieldActsThroughSubgroup := by
  intro N n u hp g hg
  have h0 : 0 < N := by have := hp.three; omega
  have hn0 := hp.np.ne_zero
  have hun : (u : ZMod N) ^ n = 1 := by
    rw [← hp.ord]; exact pow_orderOf_eq_one _
  have hu : Nat.Coprime u N := (ZMod.isUnit_iff_coprime u N).1 (IsUnit.of_pow_eq_one hun hn0)
  obtain ⟨τ, hτ⟩ := exists_tau h0 hu
  have hfd := fd_cyc h0
  have hnor := normal_cyc N
  have hgal : IsGalois ℚ (AutomorphyLiftingStatement.cyc N) := {}
  let τL := τ.restrictNormal (AutomorphyLiftingStatement.cyc N)
  let σ := g.restrictNormal (AutomorphyLiftingStatement.cyc N)
  have hτL : ∀ (j : ℕ) (x : AutomorphyLiftingStatement.cyc N), (((τL ^ j) x : AutomorphyLiftingStatement.cyc N) : Qb) = (τ ^ j) (x : Qb) := by
    intro j x
    induction j with
    | zero => simp
    | succ j ih =>
      rw [pow_succ', AlgEquiv.mul_apply, pow_succ', AlgEquiv.mul_apply, ← ih]
      exact AlgEquiv.restrictNormal_commutes τ (AutomorphyLiftingStatement.cyc N) _
  have hσ : σ ∈ Subgroup.zpowers τL := by
    rw [← IntermediateField.fixingSubgroup_fixedField (Subgroup.zpowers τL)]
    refine (IntermediateField.mem_fixingSubgroup_iff _ _).2 fun x hx => ?_
    have h1 : τL x = x :=
      (IntermediateField.mem_fixedField_iff _ _).1 hx τL (Subgroup.mem_zpowers _)
    have h3 : ∀ j : ℕ, (τ ^ j) (x : Qb) = x := fun j => by
      rw [← hτL j x]
      congr 1
      induction j with
      | zero => simp
      | succ j ih => rw [pow_succ, AlgEquiv.mul_apply, h1, ih]
    have h4 : tr τ n (x : Qb) = (n : ℚ) • (x : Qb) := by
      rw [tr_apply, Finset.sum_congr rfl fun j _ => h3 j]
      simp [Nat.cast_smul_eq_nsmul]
    have h5 : (x : Qb) ∈ DworkFamily.K0 N n u := by
      have h6 := tr_mem (n := n) hτ (span_cyc x.2)
      rw [h4] at h6
      have h7 := SMulMemClass.smul_mem ((n : ℚ)⁻¹) h6
      rwa [smul_smul, inv_mul_cancel₀ (by exact_mod_cast hn0), one_smul] at h7
    refine Subtype.ext ?_
    exact (AlgEquiv.restrictNormal_commutes g (AutomorphyLiftingStatement.cyc N) x).trans (mem_Gal.1 hg _ h5)
  rw [← mem_powers_iff_mem_zpowers] at hσ
  obtain ⟨m, hm⟩ := hσ
  refine ⟨(u : ZMod N) ^ (m % n), ⟨m % n, Nat.mod_lt _ hp.np.pos, rfl⟩, fun z hz => ?_⟩
  have hzL : z ∈ AutomorphyLiftingStatement.cyc N := IntermediateField.subset_adjoin _ _ hz
  have e : g z = z ^ (u ^ m) := by
    have h1 := hτL m ⟨z, hzL⟩
    have h2 : τL ^ m = σ := hm
    rw [h2] at h1
    have h3 : (τ ^ m) z = z ^ (u ^ m) := tau_pow hτ m hz
    exact (AlgEquiv.restrictNormal_commutes g (AutomorphyLiftingStatement.cyc N) ⟨z, hzL⟩).symm.trans (h1.trans h3)
  rw [e]
  have : NeZero N := ⟨h0.ne'⟩
  refine pow_congr hz ((ZMod.natCast_eq_natCast_iff _ _ N).1 ?_)
  have h8 := pow_mod_orderOf (u : ZMod N) m
  rw [hp.ord] at h8
  rw [ZMod.natCast_zmod_val, h8, Nat.cast_pow]
end BaseFieldRootsOfUnity
end DworkFamily.G
end
end
section
noncomputable section
namespace DworkFamily.G
theorem base_field_acts_through_subgroup : T.BaseFieldActsThroughSubgroup := BaseFieldRootsOfUnity.base_field_acts_through_subgroup
end DworkFamily.G
end
end
section
open CategoryTheory Limits AlgebraicGeometry MvPolynomial EtaleCohomologyTheory.CoefficientVectorLinearForm CharactersWithLocalConditions AutomorphyLiftingStatement TensorProduct
open scoped Classical
noncomputable section
namespace DworkFamily.G
attribute [local instance] MvPolynomial.gradedAlgebra
namespace DworkFibreRepresentation
structure Hy₂ : Prop where
  l3 : T.SymmetrisedLatticeAutTraceInclRankTwo
  l4 : T.LatticeMatrixMultiplicativity
  l5 : T.LatticeMatrixContinuity
  sq : T.DworkSystemQbarInclRankTwo
  pl : T.PullbackPreservesLattice
  gq : T.CoefficientActionInclRankTwo
variable {l : ℕ} [Fact l.Prime] {M n u : ℕ} (hM : 1 ≤ M) (j : Qb →+* Ql l)
theorem exists_memPowersMod_mul_eq_one_rankTwo {N : ℕ} {a : ZMod N} (hP : DworkFamily.Par₂ N n u) (h : DworkFamily.MemPowersMod N n u a) :
    ∃ a', DworkFamily.MemPowersMod N n u a' ∧ a * a' = 1 := by
  obtain ⟨i, hi, rfl⟩ := h
  have e : (u : ZMod N) ^ n = 1 := by
    rw [← hP.ord]; exact pow_orderOf_eq_one _
  refine ⟨(u : ZMod N) ^ ((n - i) % n), ⟨_, Nat.mod_lt _ hP.np.pos, rfl⟩, ?_⟩
  rcases Nat.eq_zero_or_pos i with rfl | h0
  · simp
  · rw [Nat.mod_eq_of_lt (by omega), ← pow_add, show i + (n - i) = n by omega, e]
section fib
variable {c τ : Qb}
theorem sys₂ (h : Hy₂) (hP : DworkFamily.Par₂ (M + 1) n u) (hl : ¬ l ∣ M + 1) (hc : c ≠ 0) (ht : τ ^ (M + 1) ≠ c) (r : ℕ) :
    Sys₂ l n u (Lat l (geometricDworkFibre hM n u c τ) r) (FibreDiagonalOperators (l := l) hM n u c τ r) (FibrePermutationOperators (l := l) hM n u c τ r) :=
  (h.sq l c τ (iq hM n u c τ) hM hP hl hc ht (iqH hM n u c τ)).2 r
theorem exists_basis_fm_eq_mxB (h : Hy₂) (hP : DworkFamily.Par₂ (M + 1) n u) (hl : ¬ l ∣ M + 1) (hc : c ≠ 0) (ht : τ ^ (M + 1) ≠ c)
    (hr : Module.finrank (Ql l) (SymmetrisedEigenspace₃ l (fA hM n u c τ) j (DworkFamily.labelNat (M + 1) n u) n u (M - 1)) = n) :
    ∃ b : Module.Basis (Fin n) (Ol l) (LL hM j n u c τ), ∀ T, fm l hM n u j c τ T = mxB l b T := by
  have h2 := (symmetrisedLatticeFree_rankTwo l j (sys₂ hM h hP hl hc ht (M - 1))).1
  have hne : Nonempty (Module.Basis (Fin n) (Ol l) (SymmetrisedEigenlattice₃ l (fA hM n u c τ) j (DworkFamily.labelNat (M + 1) n u) n u (M - 1))) := by
    obtain ⟨b⟩ := h2
    have e : Module.finrank (Ql l) (SymmetrisedEigenspace l j n u (FibreDiagonalOperators (l := l) hM n u c τ (M - 1)) (FibrePermutationOperators (l := l) hM n u c τ (M - 1))) = n := hr
    rw [e] at b
    exact ⟨b⟩
  unfold fm mat mxO bs
  split_ifs with h1
  · exact ⟨h1.choose, fun T => rfl⟩
  · exact ⟨hne.some, fun T => rfl⟩
theorem gal_act₂ (h : Hy₂) (hP : DworkFamily.Par₂ (M + 1) n u) (hl : ¬ l ∣ M + 1) (hc : c ≠ 0) (ht : τ ^ (M + 1) ≠ c)
    {g : G} (hg : g ∈ Gal (k0 (M := M) n u c τ)) :
    ∃ s s', DworkFamily.MemPowersMod (M + 1) n u s ∧ s * s' = 1 ∧ DworkFamily.ActsOnRootsOfUnityByPow (M + 1) g s ∧
      Stab l (LL hM j n u c τ) (FibreGaloisOperator (l := l) hM n u c τ (M - 1) g) ∧
      ∀ {m : ℕ} (b : Module.Basis (Fin m) (Ol l) (LL hM j n u c τ)),
        ((mxB l b (FibreGaloisOperator (l := l) hM n u c τ (M - 1) g)).val.map (algebraMap (Ol l) (Ql l))).trace =
          LinearMap.trace (Ql l) _ (FibrePermutationOperators (l := l) hM n u c τ (M - 1) s' ∘ₗ FibreGaloisOperator (l := l) hM n u c τ (M - 1) g ∘ₗ
            CharacterProjector l j (DworkFamily.labelNat (M + 1) n u) (FibreDiagonalOperators (l := l) hM n u c τ (M - 1))) := by
  have hk : DworkFamily.K0 (M + 1) n u ≤ k0 (M := M) n u c τ := le_sup_left
  have hg0 : g ∈ Gal (DworkFamily.K0 (M + 1) n u) := mem_Gal.2 fun x hx => mem_Gal.1 hg x (hk hx)
  obtain ⟨s, hs, hO⟩ := base_field_acts_through_subgroup _ _ _ hP g hg0
  obtain ⟨s', hs', e⟩ := exists_memPowersMod_mul_eq_one_rankTwo hP hs
  have hN : 1 < M + 1 := by omega
  have hO' := actsOnRootsOfUnityByPow_inv hO e hN
  have hG := (h.gq l hM n u c τ hP)
  have hi : g⁻¹ ∈ Gal (k0 (M := M) n u c τ) := inv_mem hg
  have c1 : FibreGaloisOperator (l := l) hM n u c τ (M - 1) g ∘ₗ FibreGaloisOperator (l := l) hM n u c τ (M - 1) g⁻¹ = LinearMap.id := by
    rw [FibreGaloisOperator, FibreGaloisOperator, ← (h.pl l).2.1, ← hG.2.1 g hg _ hi, mul_inv_cancel, hG.2.2.1, (h.pl l).1]
  have c2 : FibreGaloisOperator (l := l) hM n u c τ (M - 1) g⁻¹ ∘ₗ FibreGaloisOperator (l := l) hM n u c τ (M - 1) g = LinearMap.id := by
    rw [FibreGaloisOperator, FibreGaloisOperator, ← (h.pl l).2.1, ← hG.2.1 _ hi g hg, inv_mul_cancel, hG.2.2.1, (h.pl l).1]
  have := h.l3 l j s s' _ _ (sys₂ hM h hP hl hc ht (M - 1)) hs e (hG.2.2.2 g hg s hO _) (hG.2.2.2 _ hi s' hO' _) c1 c2
    (fun v hv => (h.pl l).2.2 _ _ v hv) (fun v hv => (h.pl l).2.2 _ _ v hv)
  exact ⟨s, s', hs, e, hO, this.1, this.2⟩
end fib
end DworkFibreRepresentation
end DworkFamily.G
end
end
section
open CharactersWithLocalConditions AutomorphyLiftingStatement TensorProduct
open scoped Classical
noncomputable section
namespace DworkFamily.G
namespace DworkRationalTraces
open DworkFibreRepresentation IsLocalRing
theorem memPowersMod_inverse_rankTwo {N n u : ℕ} {s s' : ZMod N} (hp : DworkFamily.Par₂ N n u) (hs : DworkFamily.MemPowersMod N n u s) (h : s * s' = 1) :
    DworkFamily.MemPowersMod N n u s' := by
  obtain ⟨i, hi, rfl⟩ := hs
  have hn : (u : ZMod N) ^ n = 1 := by
    rw [← hp.ord]
    exact pow_orderOf_eq_one _
  rcases Nat.eq_zero_or_pos i with rfl | h0
  · exact ⟨0, hp.np.pos, by simpa using h⟩
  · refine ⟨n - i, by omega, ?_⟩
    have e : (u : ZMod N) ^ i * (u : ZMod N) ^ (n - i) = 1 := by
      rw [← pow_add, Nat.add_sub_cancel' hi.le, hn]
    calc s' = ((u : ZMod N) ^ i * (u : ZMod N) ^ (n - i)) * s' := by rw [e, one_mul]
      _ = ((u : ZMod N) ^ i * s') * (u : ZMod N) ^ (n - i) := by ring
      _ = _ := by rw [h, one_mul]
theorem lin7'₂ (h3 : T.SymmetrisedLatticeAutTraceInclRankTwo) : T.ResidualTracesCyclotomicInclRankTwo := by
  intro l _ M n u H _ _ L D₀ P₀ j s s' G₀ G₀' m b f sys₂ hs hss nG nG' e1 e2 hL hL' hf
  have : FiniteDimensional (Ql l) (Ql l ⊗[ℚ_[l]] H) := sys₂.fd
  have : Module.Finite ℚ_[l] H := Module.Finite.of_finite_tensorProduct_of_faithfullyFlat (Ql l)
  have hs' := memPowersMod_inverse_rankTwo sys₂.par hs hss
  have c1 : G₀.baseChange (Ql l) ∘ₗ G₀'.baseChange (Ql l) = LinearMap.id := by
    rw [← LinearMap.baseChange_comp]
    exact (congrArg (LinearMap.baseChange (Ql l)) e1).trans LinearMap.baseChange_id
  have c2 : G₀'.baseChange (Ql l) ∘ₗ G₀.baseChange (Ql l) = LinearMap.id := by
    rw [← LinearMap.baseChange_comp]
    exact (congrArg (LinearMap.baseChange (Ql l)) e2).trans LinearMap.baseChange_id
  have htr := (h3 l j s s' (G₀.baseChange (Ql l)) (G₀'.baseChange (Ql l)) sys₂ hs hss nG nG' c1 c2 hL hL').2 b
  rw [← LinearMap.comp_assoc, trace_comp_eigenProjector] at htr
  set X := (mxB l b (G₀.baseChange (Ql l))).val with hX
  have t1 : (X.map (algebraMap (Ol l) (Ql l))).trace = ((X.trace : Ol l) : Ql l) :=
    (AddMonoidHom.map_trace (algebraMap (Ol l) (Ql l)).toAddMonoidHom X).symm
  have t2 : (X.map (residue (Ol l))).trace = residue (Ol l) X.trace :=
    (AddMonoidHom.map_trace (residue (Ol l)).toAddMonoidHom X).symm
  rw [t2, ← mem_Fr]
  rw [t1] at htr
  have hin : ∀ (y : Ql l) (hy : y ∈ Ol l), (⟨y, hy⟩ : Ol l) ∈ Fr l f → y ∈ (Fr l f).map (Ol l).subtype :=
    fun y hy h => ⟨_, h, rfl⟩
  have hN0 : (Nat.card (DiagonalProductOneGroup M) : Ql l) ≠ 0 := by
    rw [DworkFibreLabels.H_card]
    exact_mod_cast pow_ne_zero _ (Nat.succ_ne_zero M)
  have hcard : ((Nat.card (DiagonalProductOneGroup M) : Ql l))⁻¹ ∈ (Fr l f).map (Ol l).subtype := by
    have hO := DworkFibreLabels.inv_card_diagonalGroup_mem_integers l (M := M) sys₂.lN
    refine hin _ hO (Fr_inv (x := ((Nat.card (DiagonalProductOneGroup M) : ℕ) : Ol l)) (Fr_of_res (map_natCast _ _)) ?_)
    refine Subtype.ext ?_
    change ((Nat.card (DiagonalProductOneGroup M) : ℕ) : Ql l) * ((Nat.card (DiagonalProductOneGroup M) : Ql l))⁻¹ = 1
    exact mul_inv_cancel₀ hN0
  have hchi : ∀ ξ ∈ DiagonalProductOneGroup M, diagonalCharacterValue l j (DworkFamily.labelNat (M + 1) n u) ξ ∈ (Fr l f).map (Ol l).subtype := by
    intro ξ hξ
    refine hin _ (DworkFibreLabels.diagonalCharacter_mem_integers l j _ hξ) (Fr_root hf (Subtype.ext ?_))
    change (diagonalCharacterValue l j (DworkFamily.labelNat (M + 1) n u) ξ) ^ (M + 1) = 1
    rw [diagonalCharacterValue, ← Finset.prod_pow]
    refine Finset.prod_eq_one fun k _ => ?_
    rw [pow_right_comm, ← map_pow, hξ.1 k, map_one, one_pow]
  have htau : ∀ ξ ∈ DiagonalProductOneGroup M, LinearMap.trace (Ql l) (Ql l ⊗[ℚ_[l]] H)
      (((P₀ s').baseChange (Ql l) ∘ₗ G₀.baseChange (Ql l)) ∘ₗ (D₀ ξ).baseChange (Ql l)) ∈ (Fr l f).map (Ol l).subtype := by
    intro ξ hξ
    have e : ((P₀ s').baseChange (Ql l) ∘ₗ G₀.baseChange (Ql l)) ∘ₗ (D₀ ξ).baseChange (Ql l) =
        ((P₀ s' ∘ₗ G₀) ∘ₗ D₀ ξ).baseChange (Ql l) := by
      rw [LinearMap.baseChange_comp, LinearMap.baseChange_comp]
    have hm := trace_mem L sys₂.fg sys₂.span
      (((P₀ s').baseChange (Ql l) ∘ₗ G₀.baseChange (Ql l)) ∘ₗ (D₀ ξ).baseChange (Ql l))
      (fun v hv => sys₂.PermMemRankTwo s' hs' _ (hL _ (sys₂.DL ξ hξ v hv)))
    rw [e, LinearMap.trace_baseChange] at hm ⊢
    exact hin _ hm (Fr_padic _ hm)
  have hmem : ((X.trace : Ol l) : Ql l) ∈ (Fr l f).map (Ol l).subtype := by
    rw [htr]
    refine mul_mem hcard (sum_mem fun ξ hξ => mul_mem (hchi ξ (DworkFibreLabels.mem_HF.1 hξ)) ?_)
    exact htau ξ (DworkFibreLabels.mem_HF.1 hξ)
  obtain ⟨y, hy, e⟩ := hmem
  rwa [← Subtype.ext (a1 := y) (a2 := X.trace) e]
end DworkRationalTraces
theorem reducedTraceCyclotomic_rankTwo (_h1 : T.EigenProjectorBasicsInclRankTwo) (_h2 : T.SymmetrisedLatticeFreeInclRankTwo) (h3 : T.SymmetrisedLatticeAutTraceInclRankTwo) (_h4 : T.LatticeMatrixMultiplicativity) : T.ResidualTracesCyclotomicInclRankTwo := DworkRationalTraces.lin7'₂ h3
end DworkFamily.G
end
end
section
open CategoryTheory Limits AlgebraicGeometry MvPolynomial EtaleCohomologyTheory.CoefficientVectorLinearForm CharactersWithLocalConditions AutomorphyLiftingStatement TensorProduct NumberField IsDedekindDomain
open scoped Classical
noncomputable section
namespace DworkFamily.G
attribute [local instance] MvPolynomial.gradedAlgebra
namespace DworkGaloisStabiliser
open DworkFibreRepresentation
variable {l : ℕ} [Fact l.Prime] {M n u : ℕ} (hM : 1 ≤ M) (j : Qb →+* Ql l)
section basic
variable {k : Fld} {c τ : Qb}
theorem fin_H₂ (h : Hy₂) (hP : DworkFamily.Par₂ (M + 1) n u) (hl : ¬ l ∣ M + 1) (hc : c ≠ 0) (ht : τ ^ (M + 1) ≠ c) (r : ℕ) :
    FiniteDimensional ℚ_[l] ((EtaleCohomologyTheory.W l).H (geometricDworkFibre hM n u c τ) r) :=
  ((EtaleCohomologyTheory.weilCoh l).fin _ _ (h.sq l c τ (iq hM n u c τ) hM hP hl hc ht (iqH hM n u c τ)).1).1 r
theorem R_eq₂ (h : Hy₂) (hP : DworkFamily.Par₂ (M + 1) n u) (hl : ¬ l ∣ M + 1) (hD : T.SmoothDworkFibreRank l hM n u j) (hc : c ≠ 0)
    (ht : τ ^ (M + 1) ≠ c) : ∃ b : Module.Basis (Fin n) (Ol l) (LL hM j n u c τ),
      ∀ g, R l hM n u j c τ g = mxB l b (FibreGaloisOperator (l := l) hM n u c τ (M - 1) g) := by
  obtain ⟨b, hb⟩ := exists_basis_fm_eq_mxB hM j h hP hl hc ht (hD c τ hc ht).1
  exact ⟨b, fun g => by rw [DworkFibreRepresentation.R, if_pos ⟨hc, ht⟩, hb]⟩
theorem Gg_map_mul_of_mem_Gal (h : Hy₂) (hP : DworkFamily.Par₂ (M + 1) n u) {g g' : G} (hg : g ∈ Gal (k0 (M := M) n u c τ))
    (hg' : g' ∈ Gal (k0 (M := M) n u c τ)) :
    FibreGaloisOperator (l := l) hM n u c τ (M - 1) (g * g') =
      FibreGaloisOperator (l := l) hM n u c τ (M - 1) g ∘ₗ FibreGaloisOperator (l := l) hM n u c τ (M - 1) g' := by
  rw [FibreGaloisOperator, FibreGaloisOperator, FibreGaloisOperator, ← (h.pl l).2.1, ← (h.gq l hM n u c τ hP).2.1 g hg g' hg']
theorem stab₂ (h : Hy₂) (hP : DworkFamily.Par₂ (M + 1) n u) (hl : ¬ l ∣ M + 1) (hc : c ≠ 0) (ht : τ ^ (M + 1) ≠ c) {g : G}
    (hg : g ∈ Gal (k0 (M := M) n u c τ)) : Stab l (LL hM j n u c τ) (FibreGaloisOperator (l := l) hM n u c τ (M - 1) g) := by
  obtain ⟨_, _, _, _, _, h1, _⟩ := gal_act₂ hM j h hP hl hc ht hg
  exact h1
end basic
end DworkGaloisStabiliser
end DworkFamily.G
end
end
end
section
set_option linter.unusedSectionVars false
section
open CategoryTheory Limits AlgebraicGeometry MvPolynomial EtaleCohomologyTheory.CoefficientVectorLinearForm CharactersWithLocalConditions AutomorphyLiftingStatement TensorProduct NumberField IsDedekindDomain
open scoped Classical
noncomputable section
namespace DworkFamily.G
attribute [local instance] MvPolynomial.gradedAlgebra
open DworkFibreRepresentation DworkGaloisStabiliser
variable {l : ℕ} [Fact l.Prime] {M n u : ℕ} (hM : 1 ≤ M) (j : Qb →+* Ql l)
theorem f_rep₂ (h : Hy₂) (hP : DworkFamily.Par₂ (M + 1) n u) (hl : ¬ l ∣ M + 1) (hD : T.SmoothDworkFibreRank l hM n u j) :
    T.DworkFibreIsRep l hM n u j := by
  intro k c τ hfd hK hc hτ hc0 ht
  have := hfd
  have hk := k0_le (M := M) (n := n) (u := u) hK hc hτ
  have hsub := gal_le hk
  have : FiniteDimensional ℚ (k0 (M := M) n u c τ) := fd_le hk
  have := fin_H₂ (l := l) hM h hP hl hc0 ht (M - 1)
  obtain ⟨b, hb⟩ := R_eq₂ hM j h hP hl hD hc0 ht
  refine ⟨fun a ha a' ha' => ?_, ?_⟩
  · rw [hb, hb, hb, Gg_map_mul_of_mem_Gal hM h hP (hsub ha) (hsub ha')]
    exact (h.l4 l b b).1 _ _ (stab₂ hM j h hP hl hc0 ht (hsub ha)) (stab₂ hM j h hP hl hc0 ht (hsub ha'))
  · have key := h.l5 l (H := (EtaleCohomologyTheory.W l).H (geometricDworkFibre hM n u c τ) (M - 1)) (Gal (k0 (M := M) n u c τ) : Set G)
      (fun g => (EtaleCohomologyTheory.W l).pull (gm hM n u c τ g) (M - 1)) (LL hM j n u c τ) b
      ((symmetrisedLatticeFree_rankTwo l j (sys₂ hM h hP hl hc0 ht (M - 1))).2 b).1
      (fun g hg => stab₂ hM j h hP hl hc0 ht hg)
      (fun x v => (continuous_algebraMap ℚ_[l] (Ql l)).comp_continuousOn
        ((EtaleCohomologyTheory.weilCoh l).cont _ (ff hM n u c τ) (M - 1) (M - 1) (smoothProper_dwork_fibre hM hc0 ht) x v))
    refine (key.mono hsub).congr fun g _ => ?_
    show (Matrix.GeneralLinearGroup.map _ (DworkFibreRepresentation.R l hM n u j c τ g)).val = _
    rw [hb]
    rfl
theorem f_unr₂ (h : Hy₂) (hP : DworkFamily.Par₂ (M + 1) n u) (hl : ¬ l ∣ M + 1) (hD : T.SmoothDworkFibreRank l hM n u j) :
    T.DworkFibreUnramified l hM n u j := by
  intro k c τ P cb τb hfd hK hc hτ hPm hlP hN hG g hg
  have := hfd
  obtain ⟨hc0, ht⟩ := good_ne hG
  obtain ⟨b, hb⟩ := R_eq₂ hM j h hP hl hD hc0 ht
  obtain ⟨w, v, X', i', c', τ', e, rfl, -, -, -, -, -, -, sp, hiso, hgal, -⟩ :=
    dwork_integral_model hM n u k c τ P cb τb hK hc hτ hPm hN hG
  have := hiso
  have h1 := (EtaleCohomologyTheory.weilCoh l).unr k w v _ (M - 1) (M - 1) sp hlP g hg
  have h2 : (EtaleCohomologyTheory.W l).pull (gm hM n u c τ g) (M - 1) = LinearMap.id := by
    refine LinearMap.ext fun x => ?_
    apply (pe (l := l) e (M - 1)).injective
    have h3 := pull_sq (l := l) (hgal g hg.2) (M - 1) x
    have h4 : (EtaleCohomologyTheory.W l).pull (UnitarySimilitudeShimura.galMap (i' ≫ ProjSpace.π (UnitarySimilitudeShimura.LocalizedIntegers w) M) (UnitarySimilitudeShimura.LocalizedIntegers.toQ w) (g : Qb →+* Qb)) (M - 1) = 1 := h1
    rw [h4] at h3
    exact h3.symm
  have h5 : FibreGaloisOperator (l := l) hM n u c τ (M - 1) g = LinearMap.id := by
    rw [FibreGaloisOperator, pb, h2, LinearMap.baseChange_id]
  rw [hb, h5]
  exact (h.l4 l b b).2.1
theorem f_cris₂ (h : Hy₂) (hP : DworkFamily.Par₂ (M + 1) n u) (hl : ¬ l ∣ M + 1) (hD : T.SmoothDworkFibreRank l hM n u j) :
    T.DworkFibreCrystalline l hM n u j := by
  intro k c τ P cb τb hfd hK hc hτ hPm hlP hN hG
  have := hfd
  obtain ⟨hc0, ht⟩ := good_ne hG
  obtain ⟨b, hb⟩ := R_eq₂ hM j h hP hl hD hc0 ht
  have hsub := gal_le (k0_le (M := M) (n := n) (u := u) hK hc hτ)
  have hR := f_rep₂ hM j h hP hl hD k c τ hfd hK hc hτ hc0 ht
  obtain ⟨w, v, X', i', c', τ', e, rfl, -, -, -, -, -, -, sp, hiso, hgal, -⟩ :=
    dwork_integral_model hM n u k c τ P cb τb hK hc hτ hPm hN hG
  have := hiso
  have hl' : loc k v.P ≤ Gal k := inf_le_right
  have hC : (EtaleCohomologyTheory.W l).Cris := PerfectRingCohomology.cris' l _ (EtaleCohomologyTheory.weilCoh l) (EtaleCohomologyTheory.etIn l)
  have s0 : UnitarySimilitudeShimura.SubQ (loc k v.P) (fun g => (EtaleCohomologyTheory.W l).pull (gm hM n u c τ g) (M - 1))
      (gen (DworkFibreRepresentation.R l hM n u j c τ)) :=
    subquotient_of_stable_lattice_basis b _ _ _ ((symmetrisedLatticeFree_rankTwo l j (sys₂ hM h hP hl hc0 ht (M - 1))).2 b).1 fun g hg i => by
      rw [hb g]
      exact (h.l4 l b b).2.2.1 _ (stab₂ hM j h hP hl hc0 ht (hsub (hl' hg))) i
  have s1 := FermatDiagonalActionJacobiCount.subquotient_of_intertwining_equiv (pe (l := l) e (M - 1)) _ _
    ((EtaleCohomologyTheory.W l).gal (i' ≫ ProjSpace.π (UnitarySimilitudeShimura.LocalizedIntegers w) M) (UnitarySimilitudeShimura.LocalizedIntegers.toQ w) (M - 1))
    (fun g hg x => pull_sq (hgal g (hl' hg)) (M - 1) x) _ s0
  have := hC k w v _ (M - 1) (M - 1) n _ sp hlP
    ⟨fun x hx y hy => hR.1 x (hl' hx) y (hl' hy), hR.2.mono hl'⟩ s1
  have e2 : M + 1 - 2 = M - 1 := by omega
  rw [e2]
  exact ⟨this.1, this.2.choose, this.2.choose_spec.1, fun j' _ a ha => this.2.choose_spec.2 j' a ha⟩
theorem f_rat₂ (h : Hy₂) (hP : DworkFamily.Par₂ (M + 1) n u) (hl : ¬ l ∣ M + 1) (hD : T.SmoothDworkFibreRank l hM n u j) :
    T.DworkFibreRational l hM n u j := by
  intro k c τ hfd hK hc hτ hc0 ht g hg f hf
  have := hfd
  obtain ⟨b, hb⟩ := R_eq₂ hM j h hP hl hD hc0 ht
  have hg0 := gal_le (k0_le (M := M) (n := n) (u := u) hK hc hτ) hg
  have hi := inv_mem hg0
  have hG := h.gq l hM n u c τ hP
  obtain ⟨s, s', hs, e, hO, -, -⟩ := gal_act₂ hM j h hP hl hc0 ht hg0
  have hO' := actsOnRootsOfUnityByPow_inv hO e (show 1 < M + 1 by omega)
  have c1 : (EtaleCohomologyTheory.W l).pull (gm hM n u c τ g) (M - 1) * (EtaleCohomologyTheory.W l).pull (gm hM n u c τ g⁻¹) (M - 1) = 1 := by
    rw [Module.End.mul_eq_comp, ← (EtaleCohomologyTheory.weilCoh l).pull_comp, ← hG.2.1 g hg0 _ hi, mul_inv_cancel, hG.2.2.1,
      (EtaleCohomologyTheory.weilCoh l).pull_id]
    rfl
  have c2 : (EtaleCohomologyTheory.W l).pull (gm hM n u c τ g⁻¹) (M - 1) * (EtaleCohomologyTheory.W l).pull (gm hM n u c τ g) (M - 1) = 1 := by
    rw [Module.End.mul_eq_comp, ← (EtaleCohomologyTheory.weilCoh l).pull_comp, ← hG.2.1 _ hi g hg0, inv_mul_cancel, hG.2.2.1,
      (EtaleCohomologyTheory.weilCoh l).pull_id]
    rfl
  have key := DworkRationalTraces.lin7'₂ h.l3 l (H := (EtaleCohomologyTheory.W l).H (geometricDworkFibre hM n u c τ) (M - 1)) (L := Lat l _ (M - 1))
    (fun ξ => (EtaleCohomologyTheory.W l).pull ((fA hM n u c τ).h ξ) (M - 1)) (fun a => (EtaleCohomologyTheory.W l).pull ((fA hM n u c τ).p a) (M - 1))
    j s s' _ _ b f (sys₂ hM h hP hl hc0 ht (M - 1)) hs e (hG.2.2.2 g hg0 s hO (M - 1)) (hG.2.2.2 _ hi s' hO' (M - 1))
    c1 c2 (fun v hv => (h.pl l).2.2 _ _ v hv) (fun v hv => (h.pl l).2.2 _ _ v hv) hf
  have e2 : (red (DworkFibreRepresentation.R l hM n u j c τ) g).val =
      (mxB l b (((EtaleCohomologyTheory.W l).pull (gm hM n u c τ g) (M - 1)).baseChange (Ql l))).val.map
        (IsLocalRing.residue (Ol l)) := by
    show (Matrix.GeneralLinearGroup.map _ (DworkFibreRepresentation.R l hM n u j c τ g)).val = _
    rw [hb]
    rfl
  rw [e2]
  exact key
end DworkFamily.G
end
end
section
open CategoryTheory Limits AlgebraicGeometry MvPolynomial EtaleCohomologyTheory.CoefficientVectorLinearForm CharactersWithLocalConditions AutomorphyLiftingStatement TensorProduct
open scoped Classical
noncomputable section
namespace DworkFamily.G
attribute [local instance] MvPolynomial.gradedAlgebra
namespace DworkPullbackFunctoriality
open DworkFibreRepresentation
section form
variable {R B : Type} [CommRing R] [CommRing B] {M : ℕ}
end form
section perm
variable {M : ℕ}
theorem unit_of_inA₂ {n u : ℕ} {b : ZMod (M + 1)} (hp : DworkFamily.Par₂ (M + 1) n u) (h : DworkFamily.MemPowersMod (M + 1) n u b) : IsUnit b := by
  obtain ⟨j, _, rfl⟩ := h
  have : IsOfFinOrder (u : ZMod (M + 1)) := orderOf_pos_iff.1 (hp.ord ▸ hp.np.pos)
  exact this.isUnit.pow j
end perm
section sub
variable {M : ℕ} {c τ : Qb} {X : Scheme.{0}} {i : X ⟶ Proj (HomogeneousGrading₂ Qb M)}
end sub
section lat
variable (l : ℕ) [Fact l.Prime] {X : Scheme.{0}} {r : ℕ}
end lat
end DworkPullbackFunctoriality
open DworkFibreRepresentation DworkPullbackFunctoriality in
theorem dwork_system_Qbar_incl_rank_two : T.DworkSystemQbarInclRankTwo := by
  intro l _ M n u c τ X i hM hp hl hc hτ H
  have hu : IsUnit (((M + 1 : ℕ)) : Qb) := (Nat.cast_ne_zero.2 (Nat.succ_ne_zero M)).isUnit
  have hcr := (dworkFormJacobianCriterion_holds Qb M hM).1 c τ
  have sp : UnitarySimilitudeShimura.SP (M - 1) (i ≫ ProjSpace.π Qb M) :=
    hypersurfaceSmoothProjective_holds Qb M (M + 1) _ X i hM (Nat.succ_pos _) hcr.1 H (hcr.2 hu hc.isUnit (sub_ne_zero.2 hτ).isUnit)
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
      exact cohomology_pullback_id l X r
    Dm := fun ξ hξ ξ' hξ' => by
      rw [← cohomology_pullback_comp]
      exact congrArg (pb l · r) (sub_uniq H.1 (sub_h H (mul_mem_diagonalGroup hξ hξ'))
        (sub_cast (sub_comp (sub_h H hξ) (sub_h H hξ')) (funext fun k => mul_comm _ _) (mul_one _)))
    DL := fun ξ _ v hv => pullback_mem_lattice l _ r v hv
    P1 := by
      have h := sub_p H (1 : ZMod (M + 1))
      rw [pm_one] at h
      rw [sub_uniq H.1 h sub_id]
      exact cohomology_pullback_id l X r
    Pm := fun b b' hb hb' => by
      have ub := unit_of_inA₂ hp hb
      have ub' := unit_of_inA₂ hp hb'
      rw [← cohomology_pullback_comp]
      exact congrArg (pb l · r) (sub_uniq H.1 (sub_cast (sub_p H (b * b')) (funext fun k => (mul_one _).symm) (mulPerm_mul ub ub'))
        (sub_comp (sub_p H b) (sub_p H b')))
    PermMemRankTwo := fun b _ v hv => pullback_mem_lattice l _ r v hv
    PD := fun b hb ξ hξ => by
      rw [← cohomology_pullback_comp, ← cohomology_pullback_comp]
      exact congrArg (pb l · r) (sub_uniq H.1
        (sub_cast (sub_comp (sub_h H hξ) (sub_p H b)) rfl (one_mul _))
        (sub_cast (sub_comp (sub_p H b) (sub_h H (comp_perm_mem_diagonalGroup hξ (pm M b))))
          (funext fun k => by simp) (mul_one _))) }
end DworkFamily.G
end
end
section
open CategoryTheory Limits AlgebraicGeometry MvPolynomial EtaleCohomologyTheory.CoefficientVectorLinearForm CharactersWithLocalConditions AutomorphyLiftingStatement
open scoped Classical
noncomputable section
namespace DworkFamily.G
attribute [local instance] MvPolynomial.gradedAlgebra
namespace DworkSubstitutionScaling
open DworkFibreRepresentation
section pb
variable (l : ℕ) [Fact l.Prime] (r : ℕ)
end pb
variable {M : ℕ}
variable (hM : 1 ≤ M) (n u : ℕ)
end DworkSubstitutionScaling
open DworkFibreRepresentation DworkSubstitutionScaling
theorem coefficient_action_incl_rank_two : T.CoefficientActionInclRankTwo := fun l _ {M} hM n u c τ _ =>
  ⟨fun _ hg => gm_e hM n u hg, fun _ hg _ hg' => gm_mul hM n u hg hg', gm_one hM n u,
    fun _ hg _ hs r => gm_nrm hM n u l hg hs r⟩
theorem zq₂ : T.ZQ₂ := fun l _ {M} hM n u c _ r => by
  have : Fact (1 < M + 1) := ⟨by omega⟩
  have t0 : ∀ z : Qb, (0 : Qb) * z = 0 := zero_mul
  refine ⟨fun z hz => ⟨fun b _ => pullback_comp_of_comm_sq l r (d_p hM n u hz (t0 z) b), fun ξ hξ => ?_⟩, ?_,
    fun z z' hz hz' => ?_, fun g hg z hz => pullback_comp_of_comm_sq l r (gm_d hM n u hg hz (t0 z) (t0 _))⟩
  · rw [show (fun k => ξ k ^ (1 : ZMod (M + 1)).val) = ξ by funext k; rw [ZMod.val_one, pow_one]]
    exact pullback_comp_of_comm_sq l r (d_h hM n u hz (t0 z) hξ)
  · rw [d_one]
    exact (pullback_lattice_statement l).1 _ r
  · rw [d_mul hM n u hz hz' (t0 z) (t0 z')]
    exact (pullback_lattice_statement l).2.1 _ _ r
end DworkFamily.G
end
end
section
open CategoryTheory Limits AlgebraicGeometry MvPolynomial EtaleCohomologyTheory.CoefficientVectorLinearForm CharactersWithLocalConditions AutomorphyLiftingStatement
open scoped Classical
noncomputable section
namespace DworkFamily.G
attribute [local instance] MvPolynomial.gradedAlgebra
namespace DworkSubstitutionScaling
open DworkFibreRepresentation
variable {M : ℕ}
variable (hM : 1 ≤ M) (n u : ℕ)
end DworkSubstitutionScaling
open DworkFibreRepresentation DworkSubstitutionScaling
theorem fibre_scaling_iso_incl_rank_two : T.FibreScalingIsoInclRankTwo := fun {M} hM n u c τ lam _ hc hl => by
  obtain ⟨e, he⟩ := sc_ex hM n u (c := c) (τ := τ) (c' := c * lam ^ (M + 1)) (τ' := τ * lam) (w := lam⁻¹)
    (inv_ne_zero hl) (by rw [inv_pow, mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ hl), mul_one])
    (mul_inv_cancel_right₀ hl τ)
  obtain ⟨e', he'⟩ := sc_ex hM n u (c := c * lam ^ (M + 1)) (τ := τ * lam) (c' := c) (τ' := τ) (w := lam) hl rfl rfl
  have i1 : e ≫ e' = 𝟙 _ := ScalesAndPermutesCoordinates.uniq (cg (ScalesAndPermutesCoordinates.comp he he') (RingHom.ext fun _ => rfl) (fun k => up_inv hl k)
    (mul_one _)) ScalesAndPermutesCoordinates.id'
  have i2 : e' ≫ e = 𝟙 _ := ScalesAndPermutesCoordinates.uniq (cg (ScalesAndPermutesCoordinates.comp he' he) (RingHom.ext fun _ => rfl) (fun k => by
    show up lam k * up lam⁻¹ k = 1
    rw [mul_comm]; exact up_inv hl k) (mul_one _)) ScalesAndPermutesCoordinates.id'
  refine ⟨e, ⟨e', i1, i2⟩, fun ξ hξ => ?_, fun b _ => ?_, fun g hg hg' hl' => ?_, fun h0 z hz => ?_,
    fun h0 g hg hg' => ?_⟩
  · exact ScalesAndPermutesCoordinates.uniq (ScalesAndPermutesCoordinates.comp he (h_e hM n u hξ))
      (cg (ScalesAndPermutesCoordinates.comp (h_e hM n u hξ) he) (RingHom.ext fun _ => rfl)
        (fun k => by simp only [Equiv.Perm.one_apply, RingHom.id_apply, mul_comm]) rfl)
  · exact ScalesAndPermutesCoordinates.uniq (ScalesAndPermutesCoordinates.comp he (p_e hM n u b))
      (cg (ScalesAndPermutesCoordinates.comp (p_e hM n u b) he) (RingHom.ext fun _ => rfl)
        (fun k => by simp only [Equiv.Perm.one_apply, RingHom.id_apply, mul_one, one_mul, up_mulPerm_qbar]) (by simp))
  · refine ScalesAndPermutesCoordinates.uniq (ScalesAndPermutesCoordinates.comp (gm_e hM n u hg) he)
      (cg (ScalesAndPermutesCoordinates.comp he (gm_e hM n u hg')) (RingHom.ext fun _ => rfl) (fun k => ?_) rfl)
    have := g_up (M := M) g lam⁻¹ k
    rw [map_inv₀, hl'] at this
    simp only [Equiv.Perm.one_apply, RingHom.id_apply, map_one, mul_one, one_mul]
    exact this.symm
  · have t1 : τ * z = τ := by rw [h0, zero_mul]
    have t2 : τ * lam * z = τ * lam := by rw [h0, zero_mul, zero_mul]
    exact ScalesAndPermutesCoordinates.uniq (ScalesAndPermutesCoordinates.comp he (d_e hM n u hz t2))
      (cg (ScalesAndPermutesCoordinates.comp (d_e hM n u hz t1) he) (RingHom.ext fun _ => rfl)
        (fun k => by simp only [Equiv.Perm.one_apply, RingHom.id_apply, mul_comm]) rfl)
  · have h1 : g c = c := mem_Gal.1 hg c (c_mem (M := M) n u c τ)
    have h2 : g (c * lam ^ (M + 1)) = c * lam ^ (M + 1) :=
      mem_Gal.1 hg' _ (c_mem (M := M) n u (c * lam ^ (M + 1)) (τ * lam))
    rw [map_mul, h1, map_pow] at h2
    have h3 : g lam ^ (M + 1) = lam ^ (M + 1) := mul_left_cancel₀ hc h2
    have gl : g lam ≠ 0 := fun e0 => hl ((map_eq_zero g).1 e0)
    have hw : (lam / g lam) ^ (M + 1) = 1 := by
      rw [div_pow, h3, div_self (pow_ne_zero _ hl)]
    have t2 : τ * lam * (lam / g lam) = τ * lam := by rw [h0, zero_mul, zero_mul]
    refine ScalesAndPermutesCoordinates.uniq (ScalesAndPermutesCoordinates.comp (gm_e hM n u hg) he)
      (cg (ScalesAndPermutesCoordinates.comp he (ScalesAndPermutesCoordinates.comp (d_e hM n u hw t2) (gm_e hM n u hg'))) (RingHom.ext fun _ => rfl)
        (fun k => ?_) (by simp))
    have e1 := g_up (M := M) g lam⁻¹ k
    simp only [mul_one, Equiv.Perm.one_apply, RingHom.id_apply, map_one, one_mul]
    show up lam⁻¹ k * up (lam / g lam) k = g (up lam⁻¹ k)
    rw [e1, up_mul, map_inv₀]
    have : lam⁻¹ * (lam / g lam) = (g lam)⁻¹ := by field_simp
    rw [this]
end DworkFamily.G
end
end
end
section
set_option linter.unusedSectionVars false
section
open CategoryTheory Limits AlgebraicGeometry MvPolynomial EtaleCohomologyTheory.CoefficientVectorLinearForm CharactersWithLocalConditions AutomorphyLiftingStatement TensorProduct
open scoped Classical
noncomputable section
namespace DworkFamily.G
attribute [local instance] MvPolynomial.gradedAlgebra
namespace DworkSystemOverField
open DworkFibreRepresentation DworkPullbackFunctoriality
section lin
variable (l : ℕ) [Fact l.Prime] {M : ℕ} {W W' : Type} [AddCommGroup W] [Module (Ql l) W]
  [AddCommGroup W'] [Module (Ql l) W']
end lin
section sub
variable {K : Type} [Field K] {M : ℕ} {θ : Qb →+* K} {c τ : K} {X : Scheme.{0}} {i : X ⟶ Proj (HomogeneousGrading₂ K M)}
end sub
end DworkSystemOverField
open DworkFibreRepresentation DworkPullbackFunctoriality DworkSystemOverField in
theorem dwork_system_field_incl_rank_two : T.DworkSystemFieldInclRankTwo := by
  intro l _ K _ M n u θ c τ X i hM hp hl H r hT hF
  have hh : ∀ {ξ}, ξ ∈ DiagonalProductOneGroup M → IsSub i (fun k => θ (ξ k)) 1 ((hAct i θ).h ξ) := fun h => isSub_diagonal_action H h
  have hq : ∀ b, IsSub i (fun _ => 1) (pm M b) ((hAct i θ).p b) := fun b => isSub_perm_action H b
  exact
  { par := hp
    lN := hl
    fd := Module.Finite.base_change ℚ_[l] (Ql l) _
    fg := lat_fg l
    span := lat_span l
    D1 := by
      have h : IsSub i (fun _ => 1) 1 ((hAct i θ).h fun _ => 1) :=
        isSub_congr (hh one_mem) (funext fun _ => map_one θ) rfl
      rw [sub_uniq H.1 h sub_id]
      exact cohomology_pullback_id l X r
    Dm := fun ξ hξ ξ' hξ' => by
      rw [← cohomology_pullback_comp]
      have h : IsSub i (fun k => θ ((ξ * ξ') k)) 1 ((hAct i θ).h ξ ≫ (hAct i θ).h ξ') :=
        isSub_congr (sub_comp (hh hξ) (hh hξ')) (funext fun k => by simp [mul_comm]) (mul_one _)
      exact congrArg (pb l · r) (sub_uniq H.1 (hh (mul_mem_diagonalGroup hξ hξ')) h)
    DL := fun ξ _ v hv => pullback_mem_lattice l _ r v hv
    P1 := by
      have h := hq (1 : ZMod (M + 1))
      rw [pm_one] at h
      rw [sub_uniq H.1 h sub_id]
      exact cohomology_pullback_id l X r
    Pm := fun b b' hb hb' => by
      have ub := unit_of_inA₂ hp hb
      have ub' := unit_of_inA₂ hp hb'
      rw [← cohomology_pullback_comp]
      have h : IsSub i (fun _ => 1) (pm M (b * b')) ((hAct i θ).p b ≫ (hAct i θ).p b') :=
        isSub_congr (sub_comp (hq b) (hq b')) (funext fun k => by simp) (mulPerm_mul ub ub').symm
      exact congrArg (pb l · r) (sub_uniq H.1 (hq (b * b')) h)
    PermMemRankTwo := fun b _ v hv => pullback_mem_lattice l _ r v hv
    PD := fun b hb ξ hξ => by
      rw [← cohomology_pullback_comp, ← cohomology_pullback_comp]
      have h1 : IsSub i (fun k => θ (ξ (pm M b k))) (pm M b) ((hAct i θ).h ξ ≫ (hAct i θ).p b) :=
        isSub_congr (sub_comp (hh hξ) (hq b)) (funext fun k => by simp) (one_mul _)
      have h2 : IsSub i (fun k => θ (ξ (pm M b k))) (pm M b)
          ((hAct i θ).p b ≫ (hAct i θ).h fun k => ξ (pm M b k)) :=
        isSub_congr (sub_comp (hq b) (hh (comp_perm_mem_diagonalGroup hξ (pm M b)))) (funext fun k => by simp) (mul_one _)
      exact congrArg (pb l · r) (sub_uniq H.1 h1 h2) }
end DworkFamily.G
end
end
section
open CategoryTheory Limits AlgebraicGeometry MvPolynomial EtaleCohomologyTheory.CoefficientVectorLinearForm CharactersWithLocalConditions AutomorphyLiftingStatement TensorProduct
open scoped Classical
noncomputable section
namespace DworkFamily.G
attribute [local instance] MvPolynomial.gradedAlgebra
namespace DworkFibreScalingIso
open DworkFibreRepresentation
variable {l : ℕ} [Fact l.Prime] {M n u : ℕ} (hM : 1 ≤ M) (j : Qb →+* Ql l)
def pullbackLinearEquiv (h : Hy₂) {X Y : Scheme.{0}} (e : X ⟶ Y) [IsIso e] (r : ℕ) : V l Y r ≃ₗ[Ql l] V l X r :=
  LinearEquiv.ofLinearMap (pb l e r) (pb l (inv e) r)
    (by rw [← (h.pl l).2.1, IsIso.hom_inv_id, (h.pl l).1])
    (by rw [← (h.pl l).2.1, IsIso.inv_hom_id, (h.pl l).1])
theorem pullbackEquiv_apply_rankTwo (h : Hy₂) {X Y : Scheme.{0}} (e : X ⟶ Y) [IsIso e] (r : ℕ) (v : V l Y r) :
    pullbackLinearEquiv (l := l) h e r v = pb l e r v := rfl
theorem pullbackEquiv_mem_lattice_rankTwo (h : Hy₂) {X Y : Scheme.{0}} (e : X ⟶ Y) [IsIso e] (r : ℕ) (v : V l Y r) :
    pullbackLinearEquiv (l := l) h e r v ∈ Lat l X r ↔ v ∈ Lat l Y r := by
  refine ⟨fun hv => ?_, fun hv => (h.pl l).2.2 e r v hv⟩
  have := (h.pl l).2.2 (inv e) r _ hv
  rwa [pullbackEquiv_apply_rankTwo, ← LinearMap.comp_apply, ← (h.pl l).2.1, IsIso.inv_hom_id, (h.pl l).1, LinearMap.id_apply] at this
theorem pullback_pullback_of_comm_square_rankTwo (h : Hy₂) {X Y Y' Z : Scheme.{0}} {a : X ⟶ Y} {b : Y ⟶ Z} {c : X ⟶ Y'} {d : Y' ⟶ Z} (e : a ≫ b = c ≫ d)
    (r : ℕ) (v : V l Z r) : pb l a r (pb l b r v) = pb l c r (pb l d r v) := by
  rw [← LinearMap.comp_apply, ← LinearMap.comp_apply, ← (h.pl l).2.1, ← (h.pl l).2.1, e]
section core
variable {c τ c' τ' : Qb}
theorem core₂ (h : Hy₂) (hP : DworkFamily.Par₂ (M + 1) n u) (hl : ¬ l ∣ M + 1)
    (hc : c ≠ 0) (ht : τ ^ (M + 1) ≠ c) (hc' : c' ≠ 0) (ht' : τ' ^ (M + 1) ≠ c')
    (hr : Module.finrank (Ql l) (SymmetrisedEigenspace₃ l (fA hM n u c τ) j (DworkFamily.labelNat (M + 1) n u) n u (M - 1)) = n)
    (hr' : Module.finrank (Ql l) (SymmetrisedEigenspace₃ l (fA hM n u c' τ') j (DworkFamily.labelNat (M + 1) n u) n u (M - 1)) = n)
    (e : geometricDworkFibre hM n u c τ ⟶ geometricDworkFibre hM n u c' τ') (he : IsIso e)
    (hh : ∀ ξ ∈ DiagonalProductOneGroup M, e ≫ (fA hM n u c' τ').h ξ = (fA hM n u c τ).h ξ ≫ e)
    (hp : ∀ b, IsUnit b → e ≫ (fA hM n u c' τ').p b = (fA hM n u c τ).p b ≫ e) :
    ∃ X : GL (Fin n) (Ol l), ∀ (T' : V l (geometricDworkFibre hM n u c' τ') (M - 1) →ₗ[Ql l] V l (geometricDworkFibre hM n u c' τ') (M - 1))
      (T : V l (geometricDworkFibre hM n u c τ) (M - 1) →ₗ[Ql l] V l (geometricDworkFibre hM n u c τ) (M - 1)),
      Stab l (LL hM j n u c' τ') T' → (∀ v, T (pb l e (M - 1) v) = pb l e (M - 1) (T' v)) →
      fm l hM n u j c τ T = X * fm l hM n u j c' τ' T' * X⁻¹ := by
  obtain ⟨b, hb⟩ := exists_basis_fm_eq_mxB hM j h hP hl hc ht hr
  obtain ⟨b', hb'⟩ := exists_basis_fm_eq_mxB hM j h hP hl hc' ht' hr'
  have h9 := symmetrySystemTransport_holds l (M := M) (n := n) (u := u) (L := Lat l (geometricDworkFibre hM n u c' τ') (M - 1))
    (L' := Lat l (geometricDworkFibre hM n u c τ) (M - 1)) (D := FibreDiagonalOperators (l := l) hM n u c' τ' (M - 1)) (P := FibrePermutationOperators (l := l) hM n u c' τ' (M - 1))
    (D' := FibreDiagonalOperators (l := l) hM n u c τ (M - 1)) (P' := FibrePermutationOperators (l := l) hM n u c τ (M - 1)) j (pullbackLinearEquiv h e (M - 1))
    (pullbackEquiv_mem_lattice_rankTwo h e _)
    (fun ξ hξ v => by
      exact pullback_pullback_of_comm_square_rankTwo h (hh ξ hξ).symm _ v)
    (fun b hb v => by
      obtain ⟨b2, -, e2⟩ := exists_memPowersMod_mul_eq_one_rankTwo hP hb
      have hu : IsUnit b := IsUnit.of_mul_eq_one _ e2
      exact pullback_pullback_of_comm_square_rankTwo h (hp b hu).symm _ v)
  obtain ⟨X, hX⟩ := (h.l4 l b' b).2.2.2 (pullbackLinearEquiv h e (M - 1)) h9.2
  refine ⟨X, fun T' T hT' hi => ?_⟩
  rw [hb, hb']
  exact hX T' T hT' hi
end core
theorem z_stab₂ (h : Hy₂) (hP : DworkFamily.Par₂ (M + 1) n u) (hl : ¬ l ∣ M + 1) {c : Qb} (hc : c ≠ 0) {z : Qb}
    (hz : z ^ (M + 1) = 1) : Stab l (LL hM j n u c 0) (pb l ((fA hM n u c 0).d z) (M - 1)) := by
  obtain ⟨q1, q2, q3, -⟩ := zq₂ l hM n u c hP (M - 1)
  have hz' : z⁻¹ ^ (M + 1) = 1 := by rw [inv_pow, hz, inv_one]
  have hz0 : z ≠ 0 := by
    rintro rfl
    rw [zero_pow (by omega)] at hz
    exact zero_ne_one hz
  have e1 : pb l ((fA hM n u c 0).d z) (M - 1) ∘ₗ pb l ((fA hM n u c 0).d z⁻¹) (M - 1) = LinearMap.id := by
    rw [← q3 _ _ hz hz', mul_inv_cancel₀ hz0, q2]
  have e2 : pb l ((fA hM n u c 0).d z⁻¹) (M - 1) ∘ₗ pb l ((fA hM n u c 0).d z) (M - 1) = LinearMap.id := by
    rw [← q3 _ _ hz' hz, inv_mul_cancel₀ hz0, q2]
  exact (h.l3 l j 1 1 _ _ (sys₂ hM h hP hl hc (zero_ne hc) (M - 1)) ⟨0, hP.np.pos, by simp⟩ (one_mul 1) (q1 z hz) (q1 _ hz')
    e1 e2 (fun v hv => (h.pl l).2.2 _ _ v hv) (fun v hv => (h.pl l).2.2 _ _ v hv)).1
theorem t_stab₂ (h : Hy₂) (hP : DworkFamily.Par₂ (M + 1) n u) (hl : ¬ l ∣ M + 1) {c : Qb} (hc : c ≠ 0) {z : Qb}
    (hz : z ^ (M + 1) = 1) {g : G} (hg : g ∈ Gal (k0 (M := M) n u c 0)) :
    Stab l (LL hM j n u c 0) (pb l ((fA hM n u c 0).d z) (M - 1) ∘ₗ pb l (gm hM n u c 0 g) (M - 1)) := by
  obtain ⟨_, _, _, _, _, st, _⟩ := gal_act₂ hM j h hP hl hc (zero_ne hc) hg
  exact stab_comp (z_stab₂ hM j h hP hl hc hz) st
theorem exists_equivariant_fibre_iso_incl_rank_two {c τ lam c' τ' : Qb} (e1 : c' = c * lam ^ (M + 1)) (e2 : τ' = τ * lam) (hP : DworkFamily.Par₂ (M + 1) n u)
    (hc : c ≠ 0) (hlam : lam ≠ 0) :
    ∃ e : geometricDworkFibre hM n u c τ ⟶ geometricDworkFibre hM n u c' τ', IsIso e ∧
      (∀ ξ ∈ DiagonalProductOneGroup M, e ≫ (fA hM n u c' τ').h ξ = (fA hM n u c τ).h ξ ≫ e) ∧
      (∀ b, IsUnit b → e ≫ (fA hM n u c' τ').p b = (fA hM n u c τ).p b ≫ e) ∧
      (∀ g ∈ Gal (k0 (M := M) n u c τ), g ∈ Gal (k0 (M := M) n u c' τ') → g lam = lam →
        gm hM n u c τ g ≫ e = e ≫ gm hM n u c' τ' g) ∧
      (τ = 0 → ∀ g ∈ Gal (k0 (M := M) n u c τ), g ∈ Gal (k0 (M := M) n u c' τ') →
        gm hM n u c τ g ≫ e = e ≫ (fA hM n u c' τ').d (lam / g lam) ≫ gm hM n u c' τ' g) := by
  subst e1 e2
  obtain ⟨e, a, b, p, d, -, f⟩ := fibre_scaling_iso_incl_rank_two hM n u c τ lam hP hc hlam
  exact ⟨e, a, b, p, d, f⟩
end DworkFibreScalingIso
end DworkFamily.G
end
end
section
open CategoryTheory Limits AlgebraicGeometry MvPolynomial EtaleCohomologyTheory.CoefficientVectorLinearForm CharactersWithLocalConditions AutomorphyLiftingStatement TensorProduct
open scoped Classical
noncomputable section
namespace DworkFamily.G
attribute [local instance] MvPolynomial.gradedAlgebra
open DworkFibreRepresentation DworkFibreScalingIso
variable {l : ℕ} [Fact l.Prime] {M n u : ℕ} {hM : 1 ≤ M} {j : Qb →+* Ql l}
theorem dwork_fibre_scaling_incl_rank_two (h : DworkFibreRepresentation.Hy₂) (hP : DworkFamily.Par₂ (M + 1) n u) (hl : ¬ l ∣ M + 1) (hD : T.SmoothDworkFibreRank l hM n u j) :
    T.DworkFibreScaling l hM n u j := by
  intro k c τ lam _ hK hc ht hlk h0
  have hcm : c * lam ^ (M + 1) ∈ k := mul_mem hc (pow_mem hlk _)
  have htm : τ * lam ∈ k := mul_mem ht hlk
  by_cases hs : c ≠ 0 ∧ τ ^ (M + 1) ≠ c
  · have hs' : c * lam ^ (M + 1) ≠ 0 ∧ (τ * lam) ^ (M + 1) ≠ c * lam ^ (M + 1) := by
      refine ⟨mul_ne_zero hs.1 (pow_ne_zero _ h0), fun e => hs.2 ?_⟩
      rw [mul_pow] at e
      exact mul_right_cancel₀ (pow_ne_zero _ h0) e
    obtain ⟨e, he, a1, a2, a3, -⟩ := exists_equivariant_fibre_iso_incl_rank_two hM rfl rfl hP hs.1 h0
    obtain ⟨X, hX⟩ := core₂ hM j h hP hl hs.1 hs.2 hs'.1 hs'.2 (hD _ _ hs.1 hs.2).1 (hD _ _ hs'.1 hs'.2).1 e he a1 a2
    refine ⟨X⁻¹, fun g hg => ?_⟩
    have g1 : g ∈ Gal (k0 (M := M) n u c τ) := gal_k0 hK hc ht hg
    have g2 : g ∈ Gal (k0 (M := M) n u (c * lam ^ (M + 1)) (τ * lam)) := gal_k0 hK hcm htm hg
    obtain ⟨_, _, _, _, _, st, _⟩ := gal_act₂ hM j h hP hl hs'.1 hs'.2 g2
    have := hX _ (pb l (gm hM n u c τ g) (M - 1)) st
      (fun v => pullback_pullback_of_comm_square_rankTwo h (a3 g g1 g2 (mem_Gal.1 hg lam hlk)) _ v)
    simp only [DworkFibreRepresentation.R, if_pos hs, if_pos hs']
    rw [this]
    group
  · have hs' : ¬ (c * lam ^ (M + 1) ≠ 0 ∧ (τ * lam) ^ (M + 1) ≠ c * lam ^ (M + 1)) := by
      rintro ⟨p, q⟩
      exact hs ⟨left_ne_zero_of_mul p, fun e => q (by rw [mul_pow, e])⟩
    refine ⟨1, fun g _ => ?_⟩
    simp only [DworkFibreRepresentation.R, if_neg hs, if_neg hs']
    simp
theorem dwork_zero_fibre_restrict_incl_rank_two (h : DworkFibreRepresentation.Hy₂) (hP : DworkFamily.Par₂ (M + 1) n u) (hl : ¬ l ∣ M + 1) (hD : T.SmoothDworkFibreRank l hM n u j) :
    T.ZeroFibreRestrictsToRep l hM n u j := by
  intro σ _
  have h1 : (1 : Qb) ≠ 0 ∧ (0 : Qb) ^ (M + 1) ≠ 1 := ⟨one_ne_zero, zero_ne one_ne_zero⟩
  simp only [DworkFibreRepresentation.V0, DworkFibreRepresentation.R, if_pos h1, inv_one]
  rw [(zq₂ l hM n u 1 hP (M - 1)).2.1, LinearMap.id_comp]
theorem f_v0mul₂ (h : DworkFibreRepresentation.Hy₂) (hP : DworkFamily.Par₂ (M + 1) n u) (hl : ¬ l ∣ M + 1) (hD : T.SmoothDworkFibreRank l hM n u j) :
    T.DworkZeroFibreMultiplicative l hM n u j := by
  intro σ σ' z z' hs hs' hz hz'
  have h1 : (1 : Qb) ≠ 0 := one_ne_zero
  have h0 : (0 : Qb) ^ (M + 1) ≠ 1 := zero_ne h1
  have g1 : σ ∈ Gal (k0 (M := M) n u 1 0) := gal_k0 le_rfl (one_mem _) (zero_mem _) hs
  have g2 : σ' ∈ Gal (k0 (M := M) n u 1 0) := gal_k0 le_rfl (one_mem _) (zero_mem _) hs'
  obtain ⟨b, hb⟩ := exists_basis_fm_eq_mxB hM j h hP hl h1 h0 (hD 1 0 h1 h0).1
  obtain ⟨-, -, q3, q4⟩ := zq₂ l hM n u 1 hP (M - 1)
  have hzi : z⁻¹ ^ (M + 1) = 1 := by rw [inv_pow, hz, inv_one]
  have hzi' : z'⁻¹ ^ (M + 1) = 1 := by rw [inv_pow, hz', inv_one]
  have hsz : (σ z'⁻¹) ^ (M + 1) = 1 := by rw [← map_pow, hzi', map_one]
  have e1 : pb l (gm hM n u 1 0 (σ * σ')) (M - 1) =
      pb l (gm hM n u 1 0 σ) (M - 1) ∘ₗ pb l (gm hM n u 1 0 σ') (M - 1) := by
    rw [(h.gq l hM n u 1 0 hP).2.1 σ g1 σ' g2, (h.pl l).2.1]
  have e2 : (z * σ z')⁻¹ = z⁻¹ * σ z'⁻¹ := by rw [mul_inv, map_inv₀]
  have key : pb l ((fA hM n u 1 0).d (z * σ z')⁻¹) (M - 1) ∘ₗ pb l (gm hM n u 1 0 (σ * σ')) (M - 1) =
      (pb l ((fA hM n u 1 0).d z⁻¹) (M - 1) ∘ₗ pb l (gm hM n u 1 0 σ) (M - 1)) ∘ₗ
        (pb l ((fA hM n u 1 0).d z'⁻¹) (M - 1) ∘ₗ pb l (gm hM n u 1 0 σ') (M - 1)) := by
    rw [e1, e2, q3 _ _ hzi hsz]
    refine LinearMap.ext fun v => ?_
    have e3 := LinearMap.congr_fun (q4 σ g1 _ hzi') (pb l (gm hM n u 1 0 σ') (M - 1) v)
    simp only [LinearMap.comp_apply] at e3 ⊢
    rw [e3]
  have m := (h.l4 l b b).1 _ _ (t_stab₂ hM j h hP hl h1 hzi g1) (t_stab₂ hM j h hP hl h1 hzi' g2)
  rw [← key, ← hb, ← hb, ← hb] at m
  exact m
theorem dwork_zero_fibre_compat_incl_rank_two (h : DworkFibreRepresentation.Hy₂) (hP : DworkFamily.Par₂ (M + 1) n u) (hl : ¬ l ∣ M + 1) (hD : T.SmoothDworkFibreRank l hM n u j) :
    T.ZeroFibreKummerTwistIso l hM n u j := by
  intro k c γ _ hK hc hγ hc0
  have h1 : (1 : Qb) ≠ 0 := one_ne_zero
  have h0 : (0 : Qb) ^ (M + 1) ≠ 1 := zero_ne h1
  have hγ0 : γ ≠ 0 := by
    rintro rfl
    rw [zero_pow (by omega)] at hγ
    exact hc0 hγ.symm
  obtain ⟨e, he, a1, a2, -, a6⟩ := exists_equivariant_fibre_iso_incl_rank_two (c := c) (τ := 0) (lam := γ⁻¹) (c' := 1) (τ' := 0) hM
    (by rw [inv_pow, hγ, mul_inv_cancel₀ hc0]) (zero_mul _).symm hP hc0 (inv_ne_zero hγ0)
  obtain ⟨X, hX⟩ := core₂ hM j h hP hl hc0 (zero_ne hc0) h1 h0 (hD _ _ hc0 (zero_ne hc0)).1 (hD 1 0 h1 h0).1 e he a1 a2
  refine ⟨X, fun g hg => ?_⟩
  have gc : g c = c := mem_Gal.1 hg c hc
  have g1 : g ∈ Gal (k0 (M := M) n u c 0) := gal_k0 hK hc (zero_mem _) hg
  have g2 : g ∈ Gal (k0 (M := M) n u 1 0) := gal_k0 hK (one_mem _) (zero_mem _) hg
  have hz : (γ / g γ) ^ (M + 1) = 1 := by
    rw [div_pow, ← map_pow, hγ, gc, div_self hc0]
  have hzi : (γ / g γ)⁻¹ ^ (M + 1) = 1 := by rw [inv_pow, hz, inv_one]
  have el : γ⁻¹ / g γ⁻¹ = (γ / g γ)⁻¹ := by rw [map_inv₀, inv_div_inv, inv_div]
  have := hX _ (pb l (gm hM n u c 0 g) (M - 1)) (t_stab₂ hM j h hP hl h1 hzi g2) (fun v => by
    have e3 := pullback_pullback_of_comm_square_rankTwo h (a6 rfl g g1 g2) (M - 1) v
    rw [el, (h.pl l).2.1] at e3
    exact e3)
  have hs : c ≠ 0 ∧ (0 : Qb) ^ (M + 1) ≠ c := ⟨hc0, zero_ne hc0⟩
  simp only [DworkFibreRepresentation.R, DworkFibreRepresentation.V0, if_pos hs]
  exact this
end DworkFamily.G
end
end
end
