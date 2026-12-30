import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.Zeta.FlippedTypes.LubinTateCovers.Defs
import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.ExplicitReciprocity.Covers.Statement
import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.Zeta.FlippedTypes.LubinTateCovers.ProductDisc
import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.Zeta.FlippedTypes.LubinTateCovers.InducedCover
noncomputable section
namespace ArtinSoluble.C.Zeta.Flip.LubinTateCoverComparison
open Rec Filter Topology Function
set_option linter.unusedSectionVars false
variable {p f : ℕ} [Fact p.Prime] {K₀ κ : Type} [NormedField K₀] [NormedAlgebra ℚ_[p] K₀] [FiniteDimensional ℚ_[p] K₀]
  [Field κ] [Fintype κ] [CharP κ p] {B : P.Boundary p ℂ_[p]} {d : Type} [Fintype d] [DecidableEq d]
variable {C : Rec.Cover p K₀ Unit} {τ₀ : Emb p K₀} {ξ : C.X} {ι : Type} [Fintype ι]

namespace LubinTatePeriod
open MvPolynomial hiding C
variable {Ψ : (d → K₀) → ℂ_[p]}

theorem ok (hξ : C.IsBase (fun _ => τ₀) ξ) (h : IsLocallyConstant Ψ ∧ HasCompactSupport Ψ) {g} (hg : g ∈ (C.D.power d).hol) :
    (C.D.power d).IsRationalFractionData (fun a x => C.q τ₀ (x a)) (fun (c : d → K₀) a => c a • ξ) Ψ g :=
  ⟨FamProd.zeros (Equiv.sigmaPUnit d).symm fun _ => hξ.zeros, h.1, h.2, Disc.hol_le_ratOn hg⟩

theorem mor_apply (R) (a : d) : (C.D.power d).IsMor C.D R (· a) := L.Loc.LocalModelAction.isMor_of_coordinates_eq (e := fun _ => a) fun _ _ => rfl

theorem mor_sum {X δ : Type} [Fintype δ] {D : Disc p δ X} {φ : d → X → C.X} (h : ∀ a, D.IsMor C.D (CompletedUnramifiedIntegers p K₀) (φ a)) (c : d → K₀) (a : d) :
    D.IsMor C.D (CompletedUnramifiedIntegers p K₀) fun x => ∑ a, c a • φ a x := by
  rw [← Finset.sum_fn]
  exact Finset.sum_induction_nonempty _ _ (fun _ _ a b => C.add_mor.comp (a.prod b)) ⟨a, by simp⟩ fun a _ => (C.smul_mor _).comp (h a)

variable (C τ₀ ξ Ψ)

abbrev PowerCoverDerivedFraction := (C.D.power d).dfrac (fun a x => C.q τ₀ (x a)) (fun (c : d → K₀) a => c a • ξ) Ψ
def num (s : d × Emb p K₀) : (d → C.X) → ℂ_[p] := if s.2 = τ₀ then 1 else (C.q s.2 ξ)⁻¹ • fun x => C.q s.2 (x s.1)
def pol (s : d × Emb p K₀) : MvPolynomial d ℂ_[p] := if s.2 = τ₀ then X s.1 else 1

def Pure (F : MvPolynomial (d × Emb p K₀) ℂ_[p]) (g : (d → C.X) → ℂ_[p]) (P : MvPolynomial d ℂ_[p]) : Prop := g ∈ (C.D.power d).hol ∧
  ∀ w, vec C τ₀ ξ Ψ (F * monomial w 1) = PowerCoverDerivedFraction C τ₀ ξ Ψ (g * aeval (num C τ₀ ξ) (monomial w (1 : ℂ_[p]))) (P * aeval (pol τ₀) (monomial w (1 : ℂ_[p])))

def pure : Submonoid (MvPolynomial (d × Emb p K₀) ℂ_[p] × ((d → C.X) → ℂ_[p]) × MvPolynomial d ℂ_[p]) where
  carrier := {t | ∀ F g P, Pure C τ₀ ξ Ψ F g P → Pure C τ₀ ξ Ψ (F * t.1) (g * t.2.1) (P * t.2.2)}
  one_mem' := by simp
  mul_mem' a b F g P h := by simpa [mul_assoc] using b _ _ _ (a F g P h)

variable {C τ₀ ξ Ψ}

theorem aeval_hol {X σ : Type} {D : Disc p d X} {f : σ → X → ℂ_[p]} (h : ∀ i, f i ∈ D.hol) (P : MvPolynomial σ ℂ_[p]) : aeval f P ∈ D.hol :=
  eval₂_mem (fun _ _ => Disc.ReciprocityFractions.cmem _) h

theorem num_hol (s) : num C τ₀ ξ s ∈ (C.D.power d).hol := by
  unfold num; split_ifs
  exacts [one_mem _, Disc.ReciprocityFractions.smul_mem_hol _ ((mor_apply _ _).comp_mem (Disc.holIn_mono le_top (C.q_mem _)))]

variable (hξ : C.IsBase (fun _ => τ₀) ξ) (h : IsLocallyConstant Ψ ∧ HasCompactSupport Ψ)
include hξ h

theorem vec_monomial (w) : vec C τ₀ ξ Ψ (monomial w 1) = PowerCoverDerivedFraction C τ₀ ξ Ψ (aeval (num C τ₀ ξ) (monomial w (1 : ℂ_[p]))) (aeval (pol τ₀) (monomial w (1 : ℂ_[p]))) := by
  have hol := LubinTatePeriod.aeval_hol (num_hol (C := C) (τ₀ := τ₀) (ξ := ξ)) (monomial w 1)
  rw [show aeval (pol τ₀) (monomial w (1 : ℂ_[p])) = monomial (Finsupp.equivFunOnFinite.symm fun a => w (a, τ₀)) 1 by
    simp [monomial_eq, pol, Fintype.prod_prod_type], PowerCoverDerivedFraction, Disc.dfrac_monomial, one_mul,
    Disc.FractionHypotheses.rationalFractionSymbol_eq (w := 1) ⟨(ok hξ h hol).zeros.pow (by simp), h.1, h.2, hol, one_mem _, by simp⟩ (by simp)]
  refine ((basisMonomials _ ℂ_[p]).constr_basis ℂ_[p] _ w).trans ?_
  congr 2
  funext x
  simp only [aeval_monomial, map_one, one_mul, Finsupp.prod_pow, Fintype.prod_prod_type, Finset.prod_apply]
  refine Finset.prod_congr rfl fun a _ => Finset.prod_subset_one_on_sdiff (by simp) ?_ ?_ <;> simp +contextual [num, div_eq_inv_mul]

theorem lin_mem (u : d → ℂ_[p]) (τ) :
    (∑ a, u a • X (a, τ), if τ = τ₀ then 1 else ∑ a, u a • num C τ₀ ξ (a, τ), if τ = τ₀ then ∑ a, u a • X a else 1) ∈ pure C τ₀ ξ Ψ := fun F g P ⟨hg, e⟩ => by
  have hs : ∀ s : Finset d, ∑ a ∈ s, u a • num C τ₀ ξ (a, τ) ∈ (C.D.power d).hol := fun s => sum_mem fun _ _ => Disc.ReciprocityFractions.smul_mem_hol _ (num_hol _)
  refine ⟨mul_mem hg (by dsimp only; split_ifs; exacts [one_mem _, hs _]), fun w => ?_⟩
  replace e := fun a => e (.single (a, τ) 1 + w)
  simp only [monomial_single_add, pow_one, map_mul, aeval_X, ← mul_assoc] at e
  simp only [Finset.mul_sum, Finset.sum_mul, map_sum, mul_smul_comm, smul_mul_assoc, map_smul, e]
  split_ifs with k
  · simp [k, num, pol, Finset.mul_sum, Finset.sum_mul]
  have o := fun {x} (hx : x ∈ (C.D.power d).hol) => ok hξ h (mul_mem (mul_mem hg hx) (LubinTatePeriod.aeval_hol (num_hol (τ₀ := τ₀) (ξ := ξ)) (monomial w 1)))
  simp only [pol, if_neg k, PowerCoverDerivedFraction]
  induction (Finset.univ : Finset d) using Finset.cons_induction with
  | empty => have := (o (one_mem _)).smul_right 0; simp_all
  | cons a s _ ih =>
    rw [Finset.sum_cons, Finset.sum_cons, ih, mul_add, add_mul, (o (Disc.ReciprocityFractions.smul_mem_hol _ (num_hol _))).add_right (o (hs _)), mul_smul_comm, smul_mul_assoc,
      (o (num_hol _)).smul_right]; rfl

end LubinTatePeriod

theorem vec_sum (hξ : C.IsBase (fun _ => τ₀) ξ) (a : ι → ℂ_[p]) (Ψ : ι → (d → K₀) → ℂ_[p])
    (h : ∀ i, IsLocallyConstant (Ψ i) ∧ HasCompactSupport (Ψ i)) : vec C τ₀ ξ (∑ i, a i • Ψ i) = ∑ i, a i • vec C τ₀ ξ (Ψ i) := by
  have h1 : ∀ i, IsLocallyConstant (a i • Ψ i) ∧ HasCompactSupport (a i • Ψ i) := fun i => ⟨(h i).1.comp (a i * ·), (h i).2.mul_left⟩
  have h2 := fun s : Finset ι => Finset.sum_induction (s := s) (fun i => a i • Ψ i) (fun Ψ => IsLocallyConstant Ψ ∧ HasCompactSupport Ψ)
    (fun _ _ a b => ⟨a.1.add b.1, a.2.add b.2⟩) ⟨.const 0, .zero⟩ fun i _ => h1 i
  refine (MvPolynomial.basisMonomials _ _).ext fun w => ?_
  have g := LubinTatePeriod.aeval_hol (LubinTatePeriod.num_hol (C := C) (τ₀ := τ₀) (ξ := ξ)) (.monomial w 1)
  simp only [MvPolynomial.coe_basisMonomials, LinearMap.sum_apply, LinearMap.smul_apply, LubinTatePeriod.vec_monomial hξ (h2 _), LubinTatePeriod.vec_monomial hξ (h _), LubinTatePeriod.PowerCoverDerivedFraction]
  induction (Finset.univ : Finset ι) using Finset.cons_induction with
  | empty => have := (LubinTatePeriod.ok hξ (h2 ∅) g).smul_left 0; simp only [zero_smul] at this; simp [this]
  | cons i s _ ih => rw [Finset.sum_cons, Finset.sum_cons, (LubinTatePeriod.ok hξ (h1 i) g).add_left (LubinTatePeriod.ok hξ (h2 s) g), (LubinTatePeriod.ok hξ (h i) g).smul_left, ← ih]; rfl

variable {K : ι → Type} [∀ i, NormedField (K i)] [∀ i, NormedAlgebra ℚ_[p] (K i)] [∀ i, FiniteDimensional ℚ_[p] (K i)]
  [∀ i, Algebra K₀ (K i)] [∀ i, IsScalarTower ℚ_[p] K₀ (K i)] {m : ι → ℕ} {b : ∀ i, Module.Basis (Fin (m i)) K₀ (K i)}

set_option maxHeartbeats 800000 in
theorem exists_prod (hξ : C.IsBase (fun _ => τ₀) ξ) (H : ∀ i, Induced C (b i)) (I : ∀ i, Fin (m i) → Emb p (K i))
    (base : ∀ i, (H i).G.IsBase (I i) ((H i).pt ξ)) (hI : ∀ i τ, τ ∈ Set.range (I i) ↔ res K₀ τ = τ₀)
    (ε : d ≃ Σ i, Fin (m i)) (γ : d → ∀ i, K i) (u : ∀ i, Emb p (K i) → d → ℂ_[p])
    (off : ∀ i τ a, res K₀ τ ≠ τ₀ → u i τ a = τ (γ a i))
    (dual : ∀ x y, ∑ a, I (ε x).1 (ε x).2 (γ a (ε x).1) * u (ε y).1 (I (ε y).1 (ε y).2) a = if x = y then 1 else 0) :
    ∃ R : (∀ i, Rec.Pole p (Fin (m i))) → M p d, (∀ a α, R a α ∈ CompletedUnramifiedIntegers p K₀) ∧
      ∀ (Ψ : ∀ i, K i → ℂ_[p]) (l : ∀ i, Emb p (K i) → ℤ), (∀ i, IsSchwartz (Ψ i)) → (∀ i τ, 1 ≤ l i τ ↔ res K₀ τ = τ₀) →
        HasSum (fun a => ((Matrix.of fun x a => I (ε x).1 (ε x).2 (γ a (ε x).1)).det *
          ∏ i, (∏ τ, (l i τ - 1).toNat.factorial * (if res K₀ τ = τ₀ then 1 else C.q (res K₀ τ) ξ) ^ l i τ) * (H i).G.frac (I i) ((H i).pt ξ) (Ψ i) (l i) (a i)) • R a)
          (vec C τ₀ ξ (fun c => ∏ i, Ψ i (∑ a, c a • γ a i))
            (∏ i, ∏ τ, (∑ a, u i τ a • MvPolynomial.X (a, res K₀ τ)) ^ ((l i τ - 1).toNat + (-l i τ).toNat))) := by
  set A : Matrix d d ℂ_[p] := .of fun x a => I (ε x).1 (ε x).2 (γ a (ε x).1)
  have AU : A * (.of fun a y => u (ε y).1 (I (ε y).1 (ε y).2) a) = 1 := Matrix.ext dual
  have A0 := Matrix.det_ne_zero_of_right_inverse AU
  have rI : ∀ i k, res K₀ (I i k) = τ₀ := fun i k => (hI i _).mp ⟨k, rfl⟩
  have inj : ∀ c : d → K₀, (∀ i, ∑ a, c a • γ a i = 0) → c = 0 := fun c h => funext fun a => (map_eq_zero τ₀).mp <|
    congrFun (Matrix.eq_zero_of_mulVec_eq_zero A0 (v := τ₀ ∘ c) (funext fun x => by
      simpa [← rI _ (ε x).2, res, A, Matrix.mulVec, dotProduct, Algebra.smul_def, mul_comm] using congrArg (I _ (ε x).2) (h _))) a
  let N : Matrix d d K₀ := .of fun x a => (b _).repr (γ a _) (ε x).2
  have N0 : N.det ≠ 0 := fun z => by
    obtain ⟨c, n, e⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr z
    exact n (inj c fun i => (b i).ext_elem fun k => (ε.surjective.forall (p := fun s => (b s.1).repr (∑ a, c a • γ a _) s.2 = (b s.1).repr 0 s.2)).mpr
      (fun x => by simpa [N, Matrix.mulVec, dotProduct, mul_comm] using congrFun e x) ⟨i, k⟩)
  let E := FamProd.disc (fun i => (H i).G.D) ε
  obtain ⟨φ, hφ⟩ : ∃ φ : (d → C.X) → ∀ i, (H i).G.X, ∀ x i, (H i).x (φ x i) = fun k => ∑ a, (b i).repr (γ a i) k • x a :=
    ⟨fun x i => (H i).x.symm _, fun _ _ => AddEquiv.apply_symm_apply _ _⟩
  have mor : (C.D.power d).IsMor E (CompletedUnramifiedIntegers p K₀) φ := fun x e => by
    simp only [E, FamProd.disc, Induced.T_eq, hφ]; exact LubinTatePeriod.mor_sum (LubinTatePeriod.mor_apply _) (N x) x () e
  have adic := mor.isAdic (ψ := fun y a => ∑ x, N⁻¹ a x • (H _).x (y _) (ε x).2)
    (fun a => LubinTatePeriod.mor_sum (D := E) (φ := fun x y => (H _).x (y _) (ε x).2) (fun x => L.Loc.LocalModelAction.isMor_of_coordinates_eq (e := fun _ => x) fun _ _ => ((H _).T_eq _ _).symm) _ a ())
    fun y => funext fun a => by
      simp only [hφ, Finset.smul_sum, smul_smul]
      rw [Finset.sum_comm]
      simp only [← Finset.sum_smul]
      change ∑ x, (N⁻¹ * N) a x • y x = _
      simp [N.nonsing_inv_mul N0.isUnit, Matrix.one_apply]
  have hq : ∀ x i τ, (H i).G.q τ (φ x i) = ∑ a, τ (γ a i) * C.q (res K₀ τ) (x a) := fun x i τ => by
    simp only [Induced.q_eq, hφ, Ind.q_sum, Finset.mul_sum]
    rw [Finset.sum_comm]; simp only [Ind.q_tmul]
  refine ⟨fun a => (C.D.power d).pull E φ (.single (FamProd.poles ε a)), fun a => adic.isOver mor _, fun Ψ l hΨ hl => ?_⟩
  have neg : ∀ {i τ}, res K₀ τ ≠ τ₀ → l i τ ≤ 0 := fun h => Int.lt_add_one_iff.mp (not_le.mp (mt (hl _ _).mp h))
  have fo := fun i => Cover.FractionHypotheses.toDisc (k := l i) ⟨base i, hΨ i, fun k => (hl _ _).mpr (rI i k), .inr fun τ h => neg (mt (hI i τ).mpr h)⟩
  have ok := FamProd.ok ε fo
  let s : (d → K₀) →ₗ[K₀] ∀ i, K i := .pi fun i => Fintype.linearCombination K₀ (γ · i)
  have emb := LinearMap.isClosedEmbedding_of_injective (f := s.restrictScalars ℚ_[p]) (LinearMap.ker_eq_bot'.mpr fun c h => inj c (congrFun h))
  set Ψ' : (d → K₀) → ℂ_[p] := fun c => ∏ i, Ψ i (∑ a, c a • γ a i)
  have sch : IsLocallyConstant Ψ' ∧ HasCompactSupport Ψ' := ⟨ok.smooth.comp_continuous emb.continuous, ok.compact.comp_isClosedEmbedding emb⟩
  let g : (d → C.X) → ℂ_[p] := fun x => ∏ i, (∏ τ, (H i).G.q τ ^ (-l i τ).toNat) (φ x i)
  have hg : g ∈ (C.D.power d).hol := adic.1.comp_mem ok.num
  have ro := LubinTatePeriod.ok hξ sch hg
  let n : d →₀ ℕ := Finsupp.equivFunOnFinite.symm fun x => (l _ (I _ (ε x).2) - 1).toNat
  have onI : ∀ {R : Type} [CommMonoid R] (F : ∀ i, Emb p (K i) → ℕ → R), (∀ i τ, F i τ 0 = 1) →
      ∏ i, ∏ τ, F i τ (l i τ - 1).toNat = ∏ x, F _ (I _ (ε x).2) (n x) := fun F h => by
    refine Eq.trans ?_ (ε.prod_comp fun s => F _ (I _ s.2) (l _ (I _ s.2) - 1).toNat).symm
    rw [Fintype.prod_sigma]
    exact Finset.prod_congr rfl fun i _ => (Fintype.prod_of_injective _ (base i).inj _ _
      (fun τ e => by rw [Int.toNat_of_nonpos (by have := neg (mt (hI i τ).mpr e); omega), h]) fun _ => rfl).symm
  have z : (C.D.power d).IsZeros (fun y x => (H _).G.q (I _ (ε y).2) (φ x _)) fun (c : d → K₀) a => c a • ξ := by
    simp only [hq, rI]
    refine { ro.zeros with mem := fun y => ?_, zero := fun y c => by simp [hξ.zeros.zero ()], near := fun ρ l U b t => ro.zeros.near ρ l U b fun a => ?_ }
    · rw [← Finset.sum_fn]; exact sum_mem fun a _ => Disc.ReciprocityFractions.smul_mem_hol _ (ro.zeros.mem a)
    convert tendsto_finset_sum .univ fun y _ => (t y).const_mul (A⁻¹ a y) using 2 with x
    · exact (congrFun (show A⁻¹.mulVec (A.mulVec fun a => C.q τ₀ (x a)) = fun a => C.q τ₀ (x a) by simp [A.nonsing_inv_mul A0.isUnit]) a).symm
    · simp
  have en : ∀ x, n x + 1 = (l _ (I _ (ε x).2)).toNat := fun x => by
    have := (hl _ _).mpr (rI _ (ε x).2)
    change (l _ (I _ (ε x).2) - 1).toNat + 1 = _; omega
  have den : ∀ i, ∏ τ ∈ (Finset.univ.image (I i))ᶜ, (H i).G.q τ ^ (l i τ).toNat = 1 := fun i => Finset.prod_eq_one fun τ h => by
    rw [Int.toNat_of_nonpos (neg (mt (hI i τ).mpr (by simpa using h))), pow_zero]
  have ok' := Disc.FractionHypotheses.mk (z.pow (k := fun x => (l _ (I _ (ε x).2)).toNat) fun x => en x ▸ Nat.succ_ne_zero _) sch.1 sch.2 hg (adic.1.comp_mem ok.den) (by simp only [den]; simp)
  have pull := (ok.pull_frac (s := s) adic (h' := ok') (funext fun c => funext fun i => (H i).x.injective (funext fun k => by
    simp only [comp_apply, hφ, Ind.x_smul_pt]
    simp [s, Fintype.linearCombination_apply, smul_smul, Finset.sum_smul, mul_comm]))).trans (ok'.rationalFractionSymbol_eq (g := g) (by simp only [den]; simp)).symm
  have val := FamProd.frac_apply ε fo
  generalize (FamProd.disc (fun i => (H i).G.D) ε).frac (V := ∀ i, K i) _ _ _ _ _ = α at val pull
  let c : ∀ i, Emb p (K i) → ℂ_[p] := fun i τ => (if res K₀ τ = τ₀ then 1 else C.q (res K₀ τ) ξ) ^ l i τ
  convert (((FamProd.poles ε).hasSum_iff.mpr α.hasSum_single).mapL ((C.D.power d).pull E φ)).const_smul
    ((∏ i, ∏ τ, c i τ) * (A.det * ∏ i, ∏ τ, ((l i τ - 1).toNat.factorial : ℂ_[p]))) using 1
  · funext a
    simp only [comp_apply, map_smul, smul_smul, val, Finset.prod_mul_distrib, Cover.frac, c]
    congr 1; ring
  have pure : ∏ i, ∏ τ, ((∑ a, u i τ a • MvPolynomial.X (a, res K₀ τ)) ^ ((l i τ - 1).toNat + (-l i τ).toNat),
      fun x => c i τ * (H i).G.q τ (φ x i) ^ (-l i τ).toNat, (∑ a, u i τ a • MvPolynomial.X a) ^ (l i τ - 1).toNat) ∈ LubinTatePeriod.pure C τ₀ ξ Ψ' :=
    prod_mem fun i _ => prod_mem fun τ _ => by
      convert pow_mem (LubinTatePeriod.lin_mem hξ sch (u i τ) (res K₀ τ)) ((l i τ - 1).toNat + (-l i τ).toNat) using 1
      refine Prod.ext rfl ?_
      by_cases h : res K₀ τ = τ₀
      · rw [show (-l i τ).toNat = 0 by have := (hl i τ).mpr h; omega]; simp [c, h]; rfl
      obtain ⟨k, e⟩ := Int.exists_eq_neg_ofNat (neg h)
      rw [show (l i τ - 1).toNat = 0 by omega]
      simp [c, h, e, funext_iff, LubinTatePeriod.num, hq, off i τ _ h, mul_left_comm _ (_⁻¹), ← Finset.mul_sum, mul_pow]
  have := (pure 1 1 1 ⟨one_mem _, by simpa only [one_mul] using LubinTatePeriod.vec_monomial hξ sch⟩).2 0
  simp only [MvPolynomial.monomial_zero', map_one, one_mul, mul_one, Prod.fst_prod, Prod.snd_prod] at this
  rw [this, pull, show (∏ i, ∏ τ, fun x => c i τ * (H i).G.q τ (φ x i) ^ (-l i τ).toNat) = (∏ i, ∏ τ, c i τ) • g by
      funext x; simp [g, Finset.prod_mul_distrib], LubinTatePeriod.PowerCoverDerivedFraction, ro.smul_right, LinearMap.smul_apply, ← ro.dfrac_linSubst _ A0,
    onI (fun i τ k => (∑ a, u i τ a • MvPolynomial.X (R := ℂ_[p]) a) ^ k) (by simp), onI (fun _ _ k => (k.factorial : ℂ_[p])) (by simp), mul_smul, mul_smul,
    show L.Loc.linSubst A.transpose _ = MvPolynomial.monomial n 1 from ?_, Disc.dfrac_monomial, one_mul]
  · congr 4; funext y x; simp [en, hq, rI, A]
  rw [MvPolynomial.monomial_eq, map_one, one_mul, Finsupp.prod_pow, map_prod]
  refine Finset.prod_congr rfl fun y _ => ?_
  simp only [L.Loc.linSubst, map_pow, map_sum, map_smul, MvPolynomial.aeval_X, Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  simp [← Finset.sum_smul, A, mul_comm (u _ _ _), dual]

end ArtinSoluble.C.Zeta.Flip.LubinTateCoverComparison
