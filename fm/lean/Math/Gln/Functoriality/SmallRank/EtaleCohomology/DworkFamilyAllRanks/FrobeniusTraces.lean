import Gln.Functoriality.SmallRank.EtaleCohomology.DworkFamilyAllRanks.SymmetrisedLattice
import Gln.Functoriality.SmallRank.EtaleCohomology.DworkFamilyAllRanks.JacobiAndGaussSums
import Gln.Functoriality.SmallRank.EtaleCohomology.DworkFamilyAllRanks.GenericFibreModel
import Gln.Functoriality.SmallRank.Statements.TensorProductLifting.Defs
import Gln.Functoriality.SmallRank.EtaleCohomology.DworkFamilyAllRanks.GaloisActionAndScalings
import Gln.Functoriality.SmallRank.EtaleCohomology.DworkFamilyAllRanks.ProjectiveHypersurfaces
import Gln.Functoriality.SmallRank.EtaleCohomology.WeilCohomology.EtalePropertiesLemmas
section

open CharactersWithLocalConditions AutomorphyLiftingStatement TensorProduct
open scoped Classical
noncomputable section
namespace DworkFamily.DworkGeometryAllRanks
namespace T
open SymmetrisedCharLattice
def LatticeMatrixContinuity : Prop := ∀ (l : ℕ) [Fact l.Prime] {H : Type} [AddCommGroup H] [Module ℚ_[l] H] [FiniteDimensional ℚ_[l] H]
  {Γ : Type} [TopologicalSpace Γ] (S : Set Γ) (ρ : Γ → Module.End ℚ_[l] H) (L : Submodule (Ol l) (Ql l ⊗[ℚ_[l]] H))
  {m : ℕ} (b : Module.Basis (Fin m) (Ol l) L),
  LinearIndependent (Ql l) (fun i => (b i : Ql l ⊗[ℚ_[l]] H)) →
  (∀ g ∈ S, Stab l L ((ρ g).baseChange (Ql l))) →
  (∀ x (u : Module.Dual ℚ_[l] H), ContinuousOn (fun g => algebraMap ℚ_[l] (Ql l) (u (ρ g x))) S) →
  ContinuousOn (fun g => (mxB l b ((ρ g).baseChange (Ql l))).val.map (algebraMap (Ol l) (Ql l))) S
def SymmetrisedLatticePolarisation : Prop := ∀ (l : ℕ) [Fact l.Prime] {M n u : ℕ} {W : Type} [AddCommGroup W] [Module (Ql l) W]
  {L : Submodule (Ol l) W} {D : (Fin (M + 1) → Qb) → (W →ₗ[Ql l] W)} {P : ZMod (M + 1) → (W →ₗ[Ql l] W)}
  (j : Qb →+* Ql l) (B : W →ₗ[Ql l] W →ₗ[Ql l] Ql l) (a t t' : ZMod (M + 1)) (Gs Gs' G G' : W →ₗ[Ql l] W) (e : Ql l),
  Sys l n u L D P → (∀ x, (∀ y, B x y = 0) → x = 0) → (∀ ξ ∈ DiagonalRootsProdOne M, ∀ x y, B (D ξ x) (D ξ y) = B x y) →
  (∀ b, DworkFamily.MemPowersMod (M + 1) n u b → ∀ x y, B (P b x) (P b y) = B x y) → DworkFamily.MemPowersMod (M + 1) n u a → DworkFamily.MemPowersMod (M + 1) n u t →
  t * t' = 1 → Nrm l n u D P (-a) Gs → Gs ∘ₗ Gs' = LinearMap.id → Gs' ∘ₗ Gs = LinearMap.id →
  Nrm l n u D P t G → G ∘ₗ G' = LinearMap.id → G' ∘ₗ G = LinearMap.id → (∀ x y, e * B (G x) (G y) = B x y) →
  e * LinearMap.trace (Ql l) W (P t' ∘ₗ (Gs ∘ₗ G ∘ₗ Gs') ∘ₗ CharacterProjector₂ l j (DworkFamily.labelNat (M + 1) n u) D) =
    LinearMap.trace (Ql l) W (P t ∘ₗ G' ∘ₗ CharacterProjector₂ l j (DworkFamily.labelNat (M + 1) n u) D)
def ReducedTraceCyclotomic : Prop := ∀ (l : ℕ) [Fact l.Prime] {M n u : ℕ} {H : Type} [AddCommGroup H] [Module ℚ_[l] H]
  {L : Submodule (Ol l) (Ql l ⊗[ℚ_[l]] H)} (D₀ : (Fin (M + 1) → Qb) → Module.End ℚ_[l] H)
  (P₀ : ZMod (M + 1) → Module.End ℚ_[l] H) (j : Qb →+* Ql l) (s s' : ZMod (M + 1)) (G₀ G₀' : Module.End ℚ_[l] H)
  {m : ℕ} (b : Module.Basis (Fin m) (Ol l) (SymmetrisedEigenlattice₂ l j n u L (fun ξ => (D₀ ξ).baseChange (Ql l))
    (fun b => (P₀ b).baseChange (Ql l)))) (f : ℕ),
  Sys l n u L (fun ξ => (D₀ ξ).baseChange (Ql l)) (fun b => (P₀ b).baseChange (Ql l)) → DworkFamily.MemPowersMod (M + 1) n u s → s * s' = 1 →
  Nrm l n u (fun ξ => (D₀ ξ).baseChange (Ql l)) (fun b => (P₀ b).baseChange (Ql l)) s (G₀.baseChange (Ql l)) →
  Nrm l n u (fun ξ => (D₀ ξ).baseChange (Ql l)) (fun b => (P₀ b).baseChange (Ql l)) s' (G₀'.baseChange (Ql l)) →
  G₀ * G₀' = 1 → G₀' * G₀ = 1 → (∀ v ∈ L, G₀.baseChange (Ql l) v ∈ L) → (∀ v ∈ L, G₀'.baseChange (Ql l) v ∈ L) →
  l ^ f ≡ 1 [MOD M + 1] →
  ((mxB l b (G₀.baseChange (Ql l))).val.map (IsLocalRing.residue (Ol l))).trace ^ (l ^ f) =
    ((mxB l b (G₀.baseChange (Ql l))).val.map (IsLocalRing.residue (Ol l))).trace
def SymmetrisedLatticeEigenbasis : Prop := ∀ (l : ℕ) [Fact l.Prime] {M n u : ℕ} {W : Type} [AddCommGroup W] [Module (Ql l) W]
  {L : Submodule (Ol l) W} {D : (Fin (M + 1) → Qb) → (W →ₗ[Ql l] W)} {P : ZMod (M + 1) → (W →ₗ[Ql l] W)}
  (j : Qb →+* Ql l) (Z : Qb → (W →ₗ[Ql l] W)), Sys l n u L D P →
  (∀ z : Qb, z ^ (M + 1) = 1 → Nrm l n u D P 1 (Z z)) → Z 1 = LinearMap.id →
  (∀ z z' : Qb, z ^ (M + 1) = 1 → z' ^ (M + 1) = 1 → Z (z * z') = Z z ∘ₗ Z z') →
  (∀ z : Qb, z ^ (M + 1) = 1 → ∀ v ∈ L, Z z v ∈ L) →
  Module.finrank (Ql l) (SymmetrisedEigenspace₂ l j n u D P) = n →
  (∀ m < n, ∃ v ∈ SymmetrisedEigenspace₂ l j n u D P, v ≠ 0 ∧ ∀ z : Qb, z ^ (M + 1) = 1 → Z z v = (j z ^ (((u : ZMod (M + 1)) ^ m).val)) • v) →
  ∃ b : Module.Basis (Fin n) (Ol l) (SymmetrisedEigenlattice₂ l j n u L D P), ∀ z : Qb, z ^ (M + 1) = 1 → ∀ m : Fin n,
    Z z (b m : W) = (j z ^ (((u : ZMod (M + 1)) ^ m.val).val)) • (b m : W)
end T
end DworkFamily.DworkGeometryAllRanks
end
end
section

open CharactersWithLocalConditions AutomorphyLiftingStatement TensorProduct
open scoped Classical
noncomputable section
namespace DworkFamily.DworkGeometryAllRanks
namespace MatrixContinuityTrace
open SymmetrisedCharLattice

section lin5
variable {l : ℕ} [Fact l.Prime] {H : Type} [AddCommGroup H] [Module ℚ_[l] H] [FiniteDimensional ℚ_[l] H]
  {Γ : Type} [TopologicalSpace Γ]

theorem func_expand (c : (Ql l ⊗[ℚ_[l]] H) →ₗ[Ql l] Ql l) (q : Ql l) (x : H) :
    c (q ⊗ₜ[ℚ_[l]] x) = q * ∑ s, algebraMap ℚ_[l] (Ql l) ((Module.finBasis ℚ_[l] H).coord s x) *
      c ((1 : Ql l) ⊗ₜ[ℚ_[l]] (Module.finBasis ℚ_[l] H) s) := by
  have e1 : q ⊗ₜ[ℚ_[l]] x = q • ((1 : Ql l) ⊗ₜ[ℚ_[l]] x) := by
    rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
  rw [e1, map_smul, smul_eq_mul]
  congr 1
  conv_lhs => rw [← (Module.finBasis ℚ_[l] H).sum_repr x]
  rw [TensorProduct.tmul_sum, map_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [TensorProduct.tmul_smul, ← algebraMap_smul (Ql l), map_smul, smul_eq_mul]
  rfl

theorem cont_func (S : Set Γ) (ρ : Γ → Module.End ℚ_[l] H)
    (hc : ∀ x (u : Module.Dual ℚ_[l] H), ContinuousOn (fun g => algebraMap ℚ_[l] (Ql l) (u (ρ g x))) S)
    (c : (Ql l ⊗[ℚ_[l]] H) →ₗ[Ql l] Ql l) (w : Ql l ⊗[ℚ_[l]] H) :
    ContinuousOn (fun g => c ((ρ g).baseChange (Ql l) w)) S := by
  induction w using TensorProduct.induction_on with
  | zero => simpa using continuousOn_const
  | add x y hx hy =>
    refine (hx.add hy).congr fun g _ => ?_
    simp only [map_add, Pi.add_apply]
  | tmul q h =>
    have e : ∀ g, c ((ρ g).baseChange (Ql l) (q ⊗ₜ[ℚ_[l]] h)) = q * ∑ s, algebraMap ℚ_[l] (Ql l)
        ((Module.finBasis ℚ_[l] H).coord s (ρ g h)) * c ((1 : Ql l) ⊗ₜ[ℚ_[l]] (Module.finBasis ℚ_[l] H) s) := fun g => by
      rw [LinearMap.baseChange_tmul, func_expand c]
    refine ContinuousOn.congr ?_ fun g _ => e g
    refine continuousOn_const.mul (continuousOn_finsetSum _ fun s _ => ?_)
    exact (hc h _).mul continuousOn_const
end lin5

theorem latticeMatrixContinuity_holds₃ : T.LatticeMatrixContinuity := by
  intro l _ H _ _ _ Γ _ S ρ L m b hb hst hc
  obtain ⟨g, hg⟩ := LinearMap.exists_leftInverse_of_injective (Fintype.linearCombination (Ql l) (fun i => (b i : Ql l ⊗[ℚ_[l]] H)))
    (LinearMap.ker_eq_bot.2 hb.fintypeLinearCombination_injective)
  have hcoord : ∀ (v : Fin m → Ql l) k, g (∑ i, v i • (b i : Ql l ⊗[ℚ_[l]] H)) k = v k := by
    intro v k
    have := LinearMap.congr_fun hg v
    simp only [LinearMap.comp_apply, Fintype.linearCombination_apply, LinearMap.id_apply] at this
    rw [this]
  refine continuousOn_pi.2 fun k => continuousOn_pi.2 fun i => ?_
  refine (cont_func S ρ hc ((LinearMap.proj k).comp g) (b i : Ql l ⊗[ℚ_[l]] H)).congr fun x hx => ?_
  have := SymmetrisedLatticeStabiliser.apply_basis_eq_sum_latticeMatrix₂ l b (hst x hx) i
  simp only [Matrix.map_apply, LinearMap.comp_apply, LinearMap.proj_apply]
  exact ((congrArg (fun w => g w k) this).trans
    (hcoord (fun k => (((mxB l b ((ρ x).baseChange (Ql l))).val k i : Ol l) : Ql l)) k)).symm

section tr
variable {l : ℕ} [Fact l.Prime] {W : Type} [AddCommGroup W] [Module (Ql l) W]

theorem aeval_restrict (L : Submodule (Ol l) W) (T : W →ₗ[Ql l] W) (hT : ∀ v ∈ L, T v ∈ L)
    (q : Polynomial (Ol l)) (v : L) :
    ((Polynomial.aeval (R := Ol l) (((T.restrictScalars (Ol l)).restrict hT : L →ₗ[Ol l] L) : Module.End (Ol l) L) q v : L) : W) =
      Polynomial.aeval T (q.map (algebraMap (Ol l) (Ql l))) (v : W) := by
  induction q using Polynomial.induction_on' generalizing v with
  | add p q hp hq => simp only [map_add, Polynomial.map_add, LinearMap.add_apply, Submodule.coe_add, hp, hq]
  | monomial n a =>
    have hp : ∀ (n : ℕ) (v : L), (((((T.restrictScalars (Ol l)).restrict hT : L →ₗ[Ol l] L) : Module.End (Ol l) L) ^ n) v : W) = (T ^ n) (v : W) := by
      intro n
      induction n with
      | zero => intro v; rfl
      | succ n ih =>
        intro v
        rw [pow_succ, pow_succ, Module.End.mul_apply, Module.End.mul_apply, ih]
        rfl
    rw [Polynomial.map_monomial, Polynomial.aeval_monomial, Polynomial.aeval_monomial]
    simp only [Module.End.mul_apply, Module.algebraMap_end_apply]
    rw [Submodule.coe_smul, hp]
    rfl

theorem eig_mem (L : Submodule (Ol l) W) (fg : L.FG) (span : Submodule.span (Ql l) (L : Set W) = ⊤)
    (T : W →ₗ[Ql l] W) (hT : ∀ v ∈ L, T v ∈ L) {μ : Ql l} {w : W} (h : Module.End.HasEigenvector T μ w) :
    μ ∈ Ol l := by
  have : Module.Finite (Ol l) L := Module.Finite.iff_fg.2 fg
  obtain ⟨p, hm, hp⟩ := LinearMap.exists_monic_and_aeval_eq_zero (Ol l)
    (((T.restrictScalars (Ol l)).restrict hT : L →ₗ[Ol l] L) : Module.End (Ol l) L)
  have h0 : Polynomial.aeval T (p.map (algebraMap (Ol l) (Ql l))) = 0 := by
    refine LinearMap.ext_on_range (v := fun v : L => (v : W)) ?_ ?_
    · simpa using span
    · intro v
      rw [← aeval_restrict L T hT, hp]
      simp
  have h1 := Module.End.aeval_apply_of_hasEigenvector h (p := p.map (algebraMap (Ol l) (Ql l)))
  rw [h0, LinearMap.zero_apply] at h1
  have h2 : (p.map (algebraMap (Ol l) (Ql l))).eval μ = 0 := by
    rcases smul_eq_zero.1 h1.symm with e | e
    · exact e
    · exact absurd e h.2
  have h3 : IsIntegral (Ol l) μ := ⟨p, hm, by rwa [Polynomial.eval_map] at h2⟩
  obtain ⟨y, hy⟩ := IsIntegrallyClosed.isIntegral_iff.1 h3
  rw [← hy]
  exact y.2

theorem trace_mem [FiniteDimensional (Ql l) W] (L : Submodule (Ol l) W) (fg : L.FG)
    (span : Submodule.span (Ql l) (L : Set W) = ⊤) (T : W →ₗ[Ql l] W) (hT : ∀ v ∈ L, T v ∈ L) :
    LinearMap.trace (Ql l) W T ∈ Ol l := by
  rw [Module.End.trace_eq_sum_roots_charpoly_of_splits (IsAlgClosed.splits _)]
  refine multiset_sum_mem _ fun μ hμ => ?_
  have h1 : Module.End.HasEigenvalue T μ :=
    (Module.End.hasEigenvalue_iff_isRoot_charpoly T μ).2 (Polynomial.isRoot_of_mem_roots hμ)
  obtain ⟨w, hw⟩ := h1.exists_hasEigenvector
  exact eig_mem L fg span T hT hw
end tr
end MatrixContinuityTrace
end DworkFamily.DworkGeometryAllRanks
end
end
section

open CharactersWithLocalConditions AutomorphyLiftingStatement TensorProduct
open scoped Classical
noncomputable section
namespace DworkFamily.DworkGeometryAllRanks
namespace MatrixContinuityTrace
open SymmetrisedCharLattice IsLocalRing

section res
variable (l : ℕ) [Fact l.Prime]

theorem mem_integers_iff_norm_le_one₁₆ (x : Ql l) : x ∈ Ol l ↔ ‖x‖ ≤ 1 := by
  rw [Valuation.mem_valuationSubring_iff, PadicAlgCl.valuation_def, ← NNReal.coe_le_coe]
  simp

theorem res_l : residue (Ol l) (l : Ol l) = 0 := by
  refine (residue_eq_zero_iff _).2 ((mem_maximalIdeal _).2 fun hu => ?_)
  obtain ⟨y, hy⟩ := hu.exists_right_inv
  have h1 : (l : Ql l) * (y : Ql l) = 1 := by
    have := congrArg (Subtype.val) hy
    simpa using this
  have h2 : ‖(l : Ql l)‖ < 1 := by
    have : (l : Ql l) = algebraMap ℚ_[l] (Ql l) (l : ℚ_[l]) := (map_natCast _ _).symm
    rw [this]
    refine (PadicAlgCl.norm_extends l _).trans_lt ?_
    exact Padic.norm_p_lt_one
  have h3 : ‖(y : Ql l)‖ ≤ 1 := (mem_integers_iff_norm_le_one₁₆ l _).1 y.2
  have h4 : ‖(l : Ql l)‖ * ‖(y : Ql l)‖ = 1 := by rw [← norm_mul, h1, norm_one]
  nlinarith [norm_nonneg (l : Ql l), norm_nonneg (y : Ql l)]

instance charP_kl : CharP (kl l) l :=
  (CharP.charP_iff_prime_eq_zero Fact.out).2 (by rw [← map_natCast (residue (Ol l)) l]; exact res_l l)

instance expChar_kl : ExpChar (kl l) l := ExpChar.prime Fact.out

def Fr (f : ℕ) : Subring (Ol l) :=
  RingHom.eqLocus ((iterateFrobenius (kl l) l f).comp (residue (Ol l))) (residue (Ol l))

variable {l} {f : ℕ}

theorem mem_Fr {x : Ol l} : x ∈ Fr l f ↔ residue (Ol l) x ^ (l ^ f) = residue (Ol l) x := by
  change (iterateFrobenius (kl l) l f) (residue (Ol l) x) = _ ↔ _
  rw [iterateFrobenius_def]

theorem Fr_of_res {x : Ol l} {n : ℕ} (h : residue (Ol l) x = n) : x ∈ Fr l f := by
  rw [mem_Fr, h, ← iterateFrobenius_def, map_natCast]

theorem Fr_inv {x y : Ol l} (hx : x ∈ Fr l f) (h : x * y = 1) : y ∈ Fr l f := by
  rw [mem_Fr] at hx ⊢
  have h1 : residue (Ol l) x * residue (Ol l) y = 1 := by rw [← map_mul, h, map_one]
  have h2 : residue (Ol l) x ≠ 0 := fun e => by
    rw [e, zero_mul] at h1
    exact zero_ne_one h1
  have h3 : residue (Ol l) x * residue (Ol l) y ^ (l ^ f) = residue (Ol l) x * residue (Ol l) y := by
    conv_lhs => rw [← hx]
    rw [← mul_pow, h1, one_pow]
  exact mul_left_cancel₀ h2 h3

theorem Fr_root {N : ℕ} (hf : l ^ f ≡ 1 [MOD N + 1]) {x : Ol l} (h : x ^ (N + 1) = 1) : x ∈ Fr l f := by
  have hl : 1 ≤ l ^ f := Nat.one_le_pow _ _ (Fact.out : l.Prime).pos
  obtain ⟨q, hq⟩ := (Nat.modEq_iff_dvd' hl).1 hf.symm
  have e : l ^ f = (N + 1) * q + 1 := by omega
  rw [mem_Fr, ← map_pow, e, pow_succ, pow_mul, h, one_pow, one_mul]

theorem Fr_padic (τ : ℚ_[l]) (h : algebraMap ℚ_[l] (Ql l) τ ∈ Ol l) :
    (⟨_, h⟩ : Ol l) ∈ Fr l f := by
  have hn : ‖τ‖ ≤ 1 := by
    have := (mem_integers_iff_norm_le_one₁₆ l _).1 h
    rwa [show ‖algebraMap ℚ_[l] (Ql l) τ‖ = ‖τ‖ from PadicAlgCl.norm_extends l _] at this
  obtain ⟨t, ht⟩ : ∃ t : ℤ_[l], (t : ℚ_[l]) = τ := ⟨⟨τ, hn⟩, rfl⟩
  have hm := PadicInt.sub_zmodRepr_mem t
  rw [PadicInt.maximalIdeal_eq_span_p, Ideal.mem_span_singleton] at hm
  obtain ⟨y, hy⟩ := hm
  have e0 : t = (PadicInt.zmodRepr t : ℕ) + (l : ℤ_[l]) * y := by linear_combination hy
  have e0' : τ = ((PadicInt.zmodRepr t : ℕ) : ℚ_[l]) + (l : ℚ_[l]) * (y : ℚ_[l]) := by
    rw [← ht]
    conv_lhs => rw [e0]
    simp
  have hyO : algebraMap ℚ_[l] (Ql l) (y : ℚ_[l]) ∈ Ol l := by
    refine (mem_integers_iff_norm_le_one₁₆ l _).2 ?_
    rw [show ‖algebraMap ℚ_[l] (Ql l) (y : ℚ_[l])‖ = ‖(y : ℚ_[l])‖ from PadicAlgCl.norm_extends l _]
    exact y.2
  have e1 : (⟨_, h⟩ : Ol l) = ((PadicInt.zmodRepr t : ℕ) : Ol l) + (l : Ol l) * ⟨_, hyO⟩ := by
    refine Subtype.ext ?_
    change algebraMap ℚ_[l] (Ql l) τ = _
    conv_lhs => rw [e0']
    simp
  refine Fr_of_res (n := PadicInt.zmodRepr t) ?_
  rw [e1, map_add, map_mul, res_l, zero_mul, add_zero, map_natCast]
end res
end MatrixContinuityTrace
end DworkFamily.DworkGeometryAllRanks
end
end
section

open CharactersWithLocalConditions AutomorphyLiftingStatement TensorProduct
open scoped Classical
noncomputable section
namespace DworkFamily.DworkGeometryAllRanks
namespace MatrixContinuityTrace
open SymmetrisedCharLattice IsLocalRing

theorem memPowersMod_of_mul_eq_one_of_parX {N n u : ℕ} {s s' : ZMod N} (hp : DworkFamily.IsDworkParameterAnyRank N n u) (hs : DworkFamily.MemPowersMod N n u s) (h : s * s' = 1) :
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

theorem trace_comp_eigenProjector₂ {l : ℕ} [Fact l.Prime] {M : ℕ} {W : Type} [AddCommGroup W] [Module (Ql l) W] (j : Qb →+* Ql l)
    (a : Fin (M + 1) → ℕ) (D : (Fin (M + 1) → Qb) → (W →ₗ[Ql l] W)) (A : W →ₗ[Ql l] W) :
    LinearMap.trace (Ql l) W (A ∘ₗ CharacterProjector₂ l j a D) = ((Nat.card (DiagonalRootsProdOne M) : Ql l))⁻¹ *
      ∑ ξ ∈ EigenProjectorAlgebra.DiagonalGroupFinset M, diagonalCharValue l j a ξ * LinearMap.trace (Ql l) W (A ∘ₗ D ξ) := by
  rw [EigenProjectorAlgebra.eigenProjector_eq_sum, LinearMap.comp_smul, map_smul, EigenProjectorAlgebra.comp_sum', map_sum, smul_eq_mul]
  congr 1
  refine Finset.sum_congr rfl fun ξ _ => ?_
  rw [LinearMap.comp_smul, map_smul, smul_eq_mul]

theorem reducedTraceCyclotomic_of_autTrace₂ (h3 : T.SymmetrisedLatticeAutTrace) : T.ReducedTraceCyclotomic := by
  intro l _ M n u H _ _ L D₀ P₀ j s s' G₀ G₀' m b f sys hs hss nG nG' e1 e2 hL hL' hf
  have : FiniteDimensional (Ql l) (Ql l ⊗[ℚ_[l]] H) := sys.fd
  have : Module.Finite ℚ_[l] H := Module.Finite.of_finite_tensorProduct_of_faithfullyFlat (Ql l)
  have hs' := memPowersMod_of_mul_eq_one_of_parX sys.par hs hss
  have c1 : G₀.baseChange (Ql l) ∘ₗ G₀'.baseChange (Ql l) = LinearMap.id := by
    rw [← LinearMap.baseChange_comp]
    exact (congrArg (LinearMap.baseChange (Ql l)) e1).trans LinearMap.baseChange_id
  have c2 : G₀'.baseChange (Ql l) ∘ₗ G₀.baseChange (Ql l) = LinearMap.id := by
    rw [← LinearMap.baseChange_comp]
    exact (congrArg (LinearMap.baseChange (Ql l)) e2).trans LinearMap.baseChange_id
  have htr := (h3 l j s s' (G₀.baseChange (Ql l)) (G₀'.baseChange (Ql l)) sys hs hss nG nG' c1 c2 hL hL').2 b
  rw [← LinearMap.comp_assoc, trace_comp_eigenProjector₂] at htr
  set X := (mxB l b (G₀.baseChange (Ql l))).val with hX
  have t1 : (X.map (algebraMap (Ol l) (Ql l))).trace = ((X.trace : Ol l) : Ql l) :=
    (AddMonoidHom.map_trace (algebraMap (Ol l) (Ql l)).toAddMonoidHom X).symm
  have t2 : (X.map (residue (Ol l))).trace = residue (Ol l) X.trace :=
    (AddMonoidHom.map_trace (residue (Ol l)).toAddMonoidHom X).symm
  rw [t2, ← mem_Fr]
  rw [t1] at htr
  have hin : ∀ (y : Ql l) (hy : y ∈ Ol l), (⟨y, hy⟩ : Ol l) ∈ Fr l f → y ∈ (Fr l f).map (Ol l).subtype :=
    fun y hy h => ⟨_, h, rfl⟩
  have hN0 : (Nat.card (DiagonalRootsProdOne M) : Ql l) ≠ 0 := by
    rw [EigenProjectorAlgebra.H_card]
    exact_mod_cast pow_ne_zero _ (Nat.succ_ne_zero M)
  have hcard : ((Nat.card (DiagonalRootsProdOne M) : Ql l))⁻¹ ∈ (Fr l f).map (Ol l).subtype := by
    have hO := EigenProjectorAlgebra.inv_card_diagonalGroup_mem_integers₂ l (M := M) sys.lN
    refine hin _ hO (Fr_inv (x := ((Nat.card (DiagonalRootsProdOne M) : ℕ) : Ol l)) (Fr_of_res (map_natCast _ _)) ?_)
    refine Subtype.ext ?_
    change ((Nat.card (DiagonalRootsProdOne M) : ℕ) : Ql l) * ((Nat.card (DiagonalRootsProdOne M) : Ql l))⁻¹ = 1
    exact mul_inv_cancel₀ hN0
  have hchi : ∀ ξ ∈ DiagonalRootsProdOne M, diagonalCharValue l j (DworkFamily.labelNat (M + 1) n u) ξ ∈ (Fr l f).map (Ol l).subtype := by
    intro ξ hξ
    refine hin _ (EigenProjectorAlgebra.characterValue_mem_integers l j _ hξ) (Fr_root hf (Subtype.ext ?_))
    change (diagonalCharValue l j (DworkFamily.labelNat (M + 1) n u) ξ) ^ (M + 1) = 1
    rw [diagonalCharValue, ← Finset.prod_pow]
    refine Finset.prod_eq_one fun k _ => ?_
    rw [pow_right_comm, ← map_pow, hξ.1 k, map_one, one_pow]
  have htau : ∀ ξ ∈ DiagonalRootsProdOne M, LinearMap.trace (Ql l) (Ql l ⊗[ℚ_[l]] H)
      (((P₀ s').baseChange (Ql l) ∘ₗ G₀.baseChange (Ql l)) ∘ₗ (D₀ ξ).baseChange (Ql l)) ∈ (Fr l f).map (Ol l).subtype := by
    intro ξ hξ
    have e : ((P₀ s').baseChange (Ql l) ∘ₗ G₀.baseChange (Ql l)) ∘ₗ (D₀ ξ).baseChange (Ql l) =
        ((P₀ s' ∘ₗ G₀) ∘ₗ D₀ ξ).baseChange (Ql l) := by
      rw [LinearMap.baseChange_comp, LinearMap.baseChange_comp]
    have hm := trace_mem L sys.fg sys.span
      (((P₀ s').baseChange (Ql l) ∘ₗ G₀.baseChange (Ql l)) ∘ₗ (D₀ ξ).baseChange (Ql l))
      (fun v hv => sys.PermMemAllRanks s' hs' _ (hL _ (sys.DL ξ hξ v hv)))
    rw [e, LinearMap.trace_baseChange] at hm ⊢
    exact hin _ hm (Fr_padic _ hm)
  have hmem : ((X.trace : Ol l) : Ql l) ∈ (Fr l f).map (Ol l).subtype := by
    rw [htr]
    refine mul_mem hcard (sum_mem fun ξ hξ => mul_mem (hchi ξ (EigenProjectorAlgebra.mem_HF.1 hξ)) ?_)
    exact htau ξ (EigenProjectorAlgebra.mem_HF.1 hξ)
  obtain ⟨y, hy, e⟩ := hmem
  rwa [← Subtype.ext (a1 := y) (a2 := X.trace) e]
end MatrixContinuityTrace

theorem lattice_matrix_continuity : T.LatticeMatrixContinuity := MatrixContinuityTrace.latticeMatrixContinuity_holds₃

theorem reducedTraceCyclotomic_of_lattice_facts (_h1 : T.EigenProjectorBasicFacts) (_h2 : T.SymmetrisedLatticeFree) (h3 : T.SymmetrisedLatticeAutTrace) (_h4 : T.LatticeMatrixMultiplicativity) : T.ReducedTraceCyclotomic := MatrixContinuityTrace.reducedTraceCyclotomic_of_autTrace₂ h3
end DworkFamily.DworkGeometryAllRanks

end
end
section

open CategoryTheory Limits AlgebraicGeometry MvPolynomial EtaleCohomologyTheory.CoefficientVectorLinearForm CharactersWithLocalConditions AutomorphyLiftingStatement TensorProduct
open scoped Classical
noncomputable section
namespace DworkFamily.DworkGeometryAllRanks
attribute [local instance] MvPolynomial.gradedAlgebra
namespace SymmetrisedCharLattice

structure Hy : Prop where
  l3 : T.SymmetrisedLatticeAutTrace
  l4 : T.LatticeMatrixMultiplicativity
  l5 : T.LatticeMatrixContinuity
  sq : T.DworkCohomologyIsSystem
  pl : T.PullbackPreservesLattice₂
  gq : T.FibreGaloisActionProperties

abbrev FibreDiagonalOperator {l : ℕ} [Fact l.Prime] {M : ℕ} (hM : 1 ≤ M) (n u : ℕ) (c τ : Qb) (r : ℕ) :
    (Fin (M + 1) → Qb) → (V l (geometricDworkFibreAllRanks hM n u c τ) r →ₗ[Ql l] V l (geometricDworkFibreAllRanks hM n u c τ) r) :=
  fun ξ => pb l ((fA hM n u c τ).h ξ) r
abbrev FibrePermutationOperator {l : ℕ} [Fact l.Prime] {M : ℕ} (hM : 1 ≤ M) (n u : ℕ) (c τ : Qb) (r : ℕ) :
    ZMod (M + 1) → (V l (geometricDworkFibreAllRanks hM n u c τ) r →ₗ[Ql l] V l (geometricDworkFibreAllRanks hM n u c τ) r) :=
  fun b => pb l ((fA hM n u c τ).p b) r
abbrev FibreGaloisOperator₂ {l : ℕ} [Fact l.Prime] {M : ℕ} (hM : 1 ≤ M) (n u : ℕ) (c τ : Qb) (r : ℕ) (g : G) :
    V l (geometricDworkFibreAllRanks hM n u c τ) r →ₗ[Ql l] V l (geometricDworkFibreAllRanks hM n u c τ) r := pb l (gm hM n u c τ g) r
abbrev LL {l : ℕ} [Fact l.Prime] {M : ℕ} (hM : 1 ≤ M) (j : Qb →+* Ql l) (n u : ℕ) (c τ : Qb) :
    Submodule (Ol l) (V l (geometricDworkFibreAllRanks hM n u c τ) (M - 1)) :=
  SymmetrisedEigenlattice₂ l j n u (Lat l _ (M - 1)) (FibreDiagonalOperator hM n u c τ (M - 1)) (FibrePermutationOperator hM n u c τ (M - 1))

variable {l : ℕ} [Fact l.Prime] {M n u : ℕ} (hM : 1 ≤ M) (j : Qb →+* Ql l)

theorem actsOnRootsOfUnityByPow_inv₃ {N : ℕ} {g : G} {a a' : ZMod N} (h : DworkFamily.ActsOnRootsOfUnityByPow N g a) (e : a * a' = 1) (hN : 1 < N) : DworkFamily.ActsOnRootsOfUnityByPow N g⁻¹ a' := by
  intro z hz
  have hy : (g⁻¹ z) ^ N = 1 := by rw [← map_pow, hz, map_one]
  have h1 : g (g⁻¹ z) = z := by simp
  have h2 := h _ hy
  rw [h1] at h2
  generalize g⁻¹ z = y at hy h2 ⊢
  have e2 : (a.val * a'.val) % N = 1 := by
    have : ((a.val * a'.val : ℕ) : ZMod N) = 1 := by
      have : NeZero N := ⟨by omega⟩
      simp [e]
    have h3 := congrArg ZMod.val this
    rw [ZMod.val_natCast, ZMod.val_one_eq_one_mod, Nat.mod_eq_of_lt hN] at h3
    exact h3
  rw [h2, ← pow_mul, pow_eq_pow_mod _ hy, e2, pow_one]

theorem exists_memPowersMod_right_inv {N : ℕ} {a : ZMod N} (hP : DworkFamily.IsDworkParameterAnyRank N n u) (h : DworkFamily.MemPowersMod N n u a) :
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
theorem sys (h : Hy) (hP : DworkFamily.IsDworkParameterAnyRank (M + 1) n u) (hl : ¬ l ∣ M + 1) (hc : c ≠ 0) (ht : τ ^ (M + 1) ≠ c) (r : ℕ) :
    Sys l n u (Lat l (geometricDworkFibreAllRanks hM n u c τ) r) (FibreDiagonalOperator (l := l) hM n u c τ r) (FibrePermutationOperator (l := l) hM n u c τ r) :=
  (h.sq l c τ (iq hM n u c τ) hM hP hl hc ht (iqH hM n u c τ)).2 r

theorem exists_basis_fibreMatrix_eq_latticeMatrix (h : Hy) (hP : DworkFamily.IsDworkParameterAnyRank (M + 1) n u) (hl : ¬ l ∣ M + 1) (hc : c ≠ 0) (ht : τ ^ (M + 1) ≠ c)
    (hr : Module.finrank (Ql l) (SymmetrisedEigenspaceAllRanks l (fA hM n u c τ) j (DworkFamily.labelNat (M + 1) n u) n u (M - 1)) = n) :
    ∃ b : Module.Basis (Fin n) (Ol l) (LL hM j n u c τ), ∀ T, fm l hM n u j c τ T = mxB l b T := by
  have h2 := (symmetrisedLatticeFree_holds₂ l j (sys hM h hP hl hc ht (M - 1))).1
  have hne : Nonempty (Module.Basis (Fin n) (Ol l) (SymmetrisedEigenlatticeAllRanks l (fA hM n u c τ) j (DworkFamily.labelNat (M + 1) n u) n u (M - 1))) := by
    obtain ⟨b⟩ := h2
    have e : Module.finrank (Ql l) (SymmetrisedEigenspace₂ l j n u (FibreDiagonalOperator (l := l) hM n u c τ (M - 1)) (FibrePermutationOperator (l := l) hM n u c τ (M - 1))) = n := hr
    rw [e] at b
    exact ⟨b⟩
  unfold fm mat mxO bs
  split_ifs with h1
  · exact ⟨h1.choose, fun T => rfl⟩
  · exact ⟨hne.some, fun T => rfl⟩

theorem gal_act (h : Hy) (hP : DworkFamily.IsDworkParameterAnyRank (M + 1) n u) (hl : ¬ l ∣ M + 1) (hc : c ≠ 0) (ht : τ ^ (M + 1) ≠ c)
    {g : G} (hg : g ∈ Gal (k0 (M := M) n u c τ)) :
    ∃ s s', DworkFamily.MemPowersMod (M + 1) n u s ∧ s * s' = 1 ∧ DworkFamily.ActsOnRootsOfUnityByPow (M + 1) g s ∧
      Stab l (LL hM j n u c τ) (FibreGaloisOperator₂ (l := l) hM n u c τ (M - 1) g) ∧
      ∀ {m : ℕ} (b : Module.Basis (Fin m) (Ol l) (LL hM j n u c τ)),
        ((mxB l b (FibreGaloisOperator₂ (l := l) hM n u c τ (M - 1) g)).val.map (algebraMap (Ol l) (Ql l))).trace =
          LinearMap.trace (Ql l) _ (FibrePermutationOperator (l := l) hM n u c τ (M - 1) s' ∘ₗ FibreGaloisOperator₂ (l := l) hM n u c τ (M - 1) g ∘ₗ
            CharacterProjector₂ l j (DworkFamily.labelNat (M + 1) n u) (FibreDiagonalOperator (l := l) hM n u c τ (M - 1))) := by
  have hk : DworkFamily.K0 (M + 1) n u ≤ k0 (M := M) n u c τ := le_sup_left
  have hg0 : g ∈ Gal (DworkFamily.K0 (M + 1) n u) := mem_Gal.2 fun x hx => mem_Gal.1 hg x (hk hx)
  obtain ⟨s, hs, hO⟩ := k0a _ _ _ hP g hg0
  obtain ⟨s', hs', e⟩ := exists_memPowersMod_right_inv hP hs
  have hN : 1 < M + 1 := by omega
  have hO' := actsOnRootsOfUnityByPow_inv₃ hO e hN
  have hG := (h.gq l hM n u c τ hP)
  have hi : g⁻¹ ∈ Gal (k0 (M := M) n u c τ) := inv_mem hg
  have c1 : FibreGaloisOperator₂ (l := l) hM n u c τ (M - 1) g ∘ₗ FibreGaloisOperator₂ (l := l) hM n u c τ (M - 1) g⁻¹ = LinearMap.id := by
    rw [FibreGaloisOperator₂, FibreGaloisOperator₂, ← (h.pl l).2.1, ← hG.2.1 g hg _ hi, mul_inv_cancel, hG.2.2.1, (h.pl l).1]
  have c2 : FibreGaloisOperator₂ (l := l) hM n u c τ (M - 1) g⁻¹ ∘ₗ FibreGaloisOperator₂ (l := l) hM n u c τ (M - 1) g = LinearMap.id := by
    rw [FibreGaloisOperator₂, FibreGaloisOperator₂, ← (h.pl l).2.1, ← hG.2.1 _ hi g hg, inv_mul_cancel, hG.2.2.1, (h.pl l).1]
  have := h.l3 l j s s' _ _ (sys hM h hP hl hc ht (M - 1)) hs e (hG.2.2.2 g hg s hO _) (hG.2.2.2 _ hi s' hO' _) c1 c2
    (fun v hv => (h.pl l).2.2 _ _ v hv) (fun v hv => (h.pl l).2.2 _ _ v hv)
  exact ⟨s, s', hs, e, hO, this.1, this.2⟩
end fib
end SymmetrisedCharLattice
end DworkFamily.DworkGeometryAllRanks
end
end
section

open CharactersWithLocalConditions AutomorphyLiftingStatement
open scoped Classical
noncomputable section
namespace DworkFamily.DworkGeometryAllRanks
namespace FermatTraceFormula
open SymmetrisedCharLattice

theorem prim {N : ℕ} (hN : 0 < N) : ∃ z : Qb, IsPrimitiveRoot z N := by
  have : NeZero ((N : ℕ) : Qb) := ⟨by exact_mod_cast hN.ne'⟩
  have : NeZero N := ⟨hN.ne'⟩
  exact HasEnoughRootsOfUnity.exists_primitiveRoot Qb N

theorem val_mul_pow {K : Type} [CommMonoid K] {N : ℕ} [NeZero N] {y : K} (hy : y ^ N = 1) (a b : ZMod N) :
    y ^ (a.val * b.val) = y ^ (a * b).val := by
  rw [ZMod.val_mul, pow_eq_pow_mod _ hy]

theorem val_add_pow {K : Type} [CommMonoid K] {N : ℕ} [NeZero N] {y : K} (hy : y ^ N = 1) (a b : ZMod N) :
    y ^ a.val * y ^ b.val = y ^ (a + b).val := by
  rw [ZMod.val_add, ← pow_add, pow_eq_pow_mod _ hy]

theorem val_inj {K : Type} [CommMonoid K] {N : ℕ} [NeZero N] {y : K} (hy : IsPrimitiveRoot y N) {a b : ZMod N}
    (e : y ^ a.val = y ^ b.val) : a = b :=
  ZMod.val_injective N (hy.pow_inj (ZMod.val_lt a) (ZMod.val_lt b) e)

theorem pow_inj' {N n u : ℕ} (hP : DworkFamily.IsDworkParameterAnyRank N n u) {i i' : ℕ} (hi : i < n) (hi' : i' < n)
    (e : (u : ZMod N) ^ i = (u : ZMod N) ^ i') : i = i' := by
  have h0 : 0 < orderOf (u : ZMod N) := by rw [hP.ord]; exact hP.np.pos
  have hf : IsOfFinOrder (u : ZMod N) := orderOf_pos_iff.1 h0
  obtain ⟨U, hU⟩ := hf.isUnit
  have ho : orderOf U = n := by rw [← orderOf_units, hU, hP.ord]
  have e' : U ^ i = U ^ i' := Units.ext (by simpa [hU] using e)
  exact pow_injOn_Iio_orderOf (by simpa [ho] using hi) (by simpa [ho] using hi') e'

theorem unit_col {R : Type} [CommRing R] {n : ℕ} (A : GL (Fin n) R) (k₀ q : Fin n)
    (h : ∀ k, k ≠ k₀ → A.val k q = 0) : IsUnit (A.val k₀ q) := by
  have e : (A⁻¹ * A).val q q = 1 := by simp
  rw [Units.val_mul, Matrix.mul_apply, Finset.sum_eq_single k₀ (fun k _ hk => by rw [h k hk, mul_zero]) (by simp)] at e
  exact IsUnit.of_mul_eq_one _ (by rw [mul_comm]; exact e)

section ab
variable {l : ℕ} [Fact l.Prime] {W : Type} [AddCommGroup W] [Module (Ql l) W] {L : Submodule (Ol l) W}

structure Ab (j : Qb →+* Ql l) (N n u : ℕ) (k k' : Fld) (b : Module.Basis (Fin n) (Ol l) L)
    (Op : G → (W →ₗ[Ql l] W)) (Z : Qb → (W →ₗ[Ql l] W)) : Prop where
  h4 : T.LatticeMatrixMultiplicativity
  par : DworkFamily.IsDworkParameterAnyRank N n u
  li : ∀ b' : Module.Basis (Fin n) (Ol l) L, LinearIndependent (Ql l) (fun i => (b' i : W))
  eig : ∀ z : Qb, z ^ N = 1 → ∀ m : Fin n, Z z (b m : W) = (j z ^ ((u : ZMod N) ^ m.val).val) • (b m : W)
  mul : ∀ g ∈ Gal k, ∀ g' ∈ Gal k, Op (g * g') = Op g ∘ₗ Op g'
  st : ∀ g ∈ Gal k, Stab l L (Op g)
  tz : ∀ g ∈ Gal k, ∀ z : Qb, z ^ N = 1 → Op g ∘ₗ Z z = Z (g z) ∘ₗ Op g
  om : ∀ g ∈ Gal k, ∃ s, DworkFamily.MemPowersMod N n u s ∧ DworkFamily.ActsOnRootsOfUnityByPow N g s
  fix : ∀ g, g ∈ Gal k' ↔ g ∈ Gal k ∧ ∀ z : Qb, z ^ N = 1 → g z = z

theorem coef_eq {n : ℕ} {v : Fin n → W} (li : LinearIndependent (Ql l) v) {c d : Fin n → Ql l}
    (e : ∑ k, c k • v k = ∑ k, d k • v k) (k : Fin n) : c k = d k := by
  have h := Fintype.linearIndependent_iff.1 li (fun k => c k - d k)
    (by simp only [sub_smul, Finset.sum_sub_distrib, e, sub_self]) k
  exact sub_eq_zero.1 h

variable {j : Qb →+* Ql l} {N n u : ℕ} {k k' : Fld} {b : Module.Basis (Fin n) (Ol l) L}
  {Op : G → (W →ₗ[Ql l] W)} {Z : Qb → (W →ₗ[Ql l] W)}

theorem Ab.N1 (A : Ab j N n u k k' b Op Z) : 1 < N := by have := A.par.three; omega

theorem Ab.col (A : Ab j N n u k k' b Op Z) {g : G} (hg : g ∈ Gal k) {s : ZMod N} (hs : DworkFamily.ActsOnRootsOfUnityByPow N g s) (q i : Fin n)
    (h : s * (u : ZMod N) ^ i.val ≠ (u : ZMod N) ^ q.val) : (mxB l b (Op g)).val i q = 0 := by
  have hN := A.N1
  have : NeZero N := ⟨by omega⟩
  obtain ⟨z, hz⟩ := prim (N := N) (by omega)
  have hz1 : z ^ N = 1 := hz.pow_eq_one
  have hgz : (g z) ^ N = 1 := by rw [← map_pow, hz1, map_one]
  have ex := ((A.h4 l b b).2.2.1 (Op g) (A.st g hg) q)
  have e1 := LinearMap.congr_fun (A.tz g hg z hz1) (b q : W)
  simp only [LinearMap.comp_apply] at e1
  rw [A.eig z hz1 q, map_smul, ex, map_sum, Finset.smul_sum] at e1
  simp only [map_smul, A.eig _ hgz, smul_smul] at e1
  have e2 := coef_eq (A.li b) e1 i
  have hy : IsPrimitiveRoot (j z) N := hz.map_of_injective j.injective
  have hy1 := hy.pow_eq_one
  by_contra hne
  have hne' : (((mxB l b (Op g)).val i q : Ol l) : Ql l) ≠ 0 := fun e => hne (Subtype.ext e)
  rw [mul_comm (j z ^ _)] at e2
  have e3 := mul_left_cancel₀ hne' e2
  rw [hs z hz1, map_pow, ← pow_mul, val_mul_pow hy1] at e3
  exact h (val_inj hy e3).symm

theorem Ab.apply_basis_eq_unit_smul_basis (A : Ab j N n u k k' b Op Z) {g : G} (hg : g ∈ Gal k) {s : ZMod N} (hs : DworkFamily.ActsOnRootsOfUnityByPow N g s) (hu : IsUnit s)
    (q k₀ : Fin n) (h : s * (u : ZMod N) ^ k₀.val = (u : ZMod N) ^ q.val) :
    ∃ t : (Ol l)ˣ, (t : Ol l) = (mxB l b (Op g)).val k₀ q ∧ Op g (b q : W) = ((t : Ol l) : Ql l) • (b k₀ : W) := by
  have hz : ∀ i, i ≠ k₀ → (mxB l b (Op g)).val i q = 0 := fun i hi => A.col hg hs q i fun e => hi (Fin.ext
    (pow_inj' A.par i.2 k₀.2 (hu.mul_left_cancel (e.trans h.symm))))
  obtain ⟨t, ht⟩ := unit_col _ k₀ q hz
  refine ⟨t, ht, ?_⟩
  rw [(A.h4 l b b).2.2.1 (Op g) (A.st g hg) q, Finset.sum_eq_single k₀ (fun i _ hi => by rw [hz i hi]; simp) (by simp), ht]

theorem actsOnRootsOfUnityByPow_one_of_fixes {N : ℕ} (hN : 1 < N) {g : G} (h : ∀ z : Qb, z ^ N = 1 → g z = z) : DworkFamily.ActsOnRootsOfUnityByPow N g 1 := fun z hz => by
  have : Fact (1 < N) := ⟨hN⟩
  rw [ZMod.val_one, pow_one, h z hz]

theorem Ab.char (A : Ab j N n u k k' b Op Z) (i0 : Fin n) : ∃ θ : G → (Ol l)ˣ, ∀ g ∈ Gal k',
    (θ g : Ol l) = (mxB l b (Op g)).val i0 i0 ∧ Op g (b i0 : W) = ((θ g : Ol l) : Ql l) • (b i0 : W) := by
  have : ∀ g, ∃ t : (Ol l)ˣ, g ∈ Gal k' →
      (t : Ol l) = (mxB l b (Op g)).val i0 i0 ∧ Op g (b i0 : W) = ((t : Ol l) : Ql l) • (b i0 : W) := by
    intro g
    by_cases hg : g ∈ Gal k'
    · obtain ⟨h1, h2⟩ := (A.fix g).1 hg
      obtain ⟨t, ht⟩ := A.apply_basis_eq_unit_smul_basis h1 (actsOnRootsOfUnityByPow_one_of_fixes A.N1 h2) isUnit_one i0 i0 (one_mul _)
      exact ⟨t, fun _ => ht⟩
    · exact ⟨1, fun h => absurd h hg⟩
  choose θ hθ using this
  exact ⟨θ, hθ⟩

theorem Ab.char_mul (A : Ab j N n u k k' b Op Z) {i0 : Fin n} {θ : G → (Ol l)ˣ}
    (hθ : ∀ g ∈ Gal k', Op g (b i0 : W) = ((θ g : Ol l) : Ql l) • (b i0 : W)) {g g' : G} (hg : g ∈ Gal k')
    (hg' : g' ∈ Gal k') : θ (g * g') = θ g * θ g' := by
  have h1 := ((A.fix g).1 hg).1
  have h2 := ((A.fix g').1 hg').1
  have hne : (b i0 : W) ≠ 0 := (A.li b).ne_zero i0
  have e := hθ _ (mul_mem hg hg')
  rw [A.mul g h1 g' h2, LinearMap.comp_apply, hθ g' hg', map_smul, hθ g hg, smul_smul] at e
  refine Units.ext (Subtype.ext ?_)
  have := smul_left_injective (Ql l) hne e
  rw [Units.val_mul]
  simpa [mul_comm] using this.symm

theorem Ab.ind (A : Ab j N n u k k' b Op Z) (i0 : Fin n) (h0 : i0.val = 0) {θ : G → (Ol l)ˣ}
    (hθ : ∀ g ∈ Gal k', Op g (b i0 : W) = ((θ g : Ol l) : Ql l) • (b i0 : W))
    (σ : Fin n → G) (hσ : ∀ i, σ i ∈ Gal k ∧ DworkFamily.ActsOnRootsOfUnityByPow N (σ i) ((u : ZMod N) ^ i.val)) :
    ∃ Wm : AutomorphyLiftingStatement.Rep n (Ol l), TensorProductLifting.IsInd k k' σ θ Wm ∧ Iso (Gal k) Wm (fun g => mxB l b (Op g)) := by
  have hN := A.N1
  have : NeZero N := ⟨by omega⟩
  have hP := A.par
  have hin : ∀ i : Fin n, DworkFamily.MemPowersMod N n u ((u : ZMod N) ^ i.val) := fun i => ⟨i.val, i.2, rfl⟩
  have hun : ∀ i : Fin n, IsUnit ((u : ZMod N) ^ i.val) := fun i => by
    obtain ⟨a, _, e⟩ := exists_memPowersMod_right_inv hP (hin i)
    exact IsUnit.of_mul_eq_one _ e
  have hpi : ∀ i : Fin n, ∃ p : Fin n, (u : ZMod N) ^ i.val * (u : ZMod N) ^ p.val = 1 := fun i => by
    obtain ⟨a, ⟨m, hm, rfl⟩, e⟩ := exists_memPowersMod_right_inv hP (hin i)
    exact ⟨⟨m, hm⟩, e⟩
  choose π hπ using hpi
  have hinj : Function.Injective π := fun a a' e => by
    have h1 := hπ a
    have h2 := hπ a'
    rw [← e] at h2
    have h3 : (u : ZMod N) ^ a.val = (u : ZMod N) ^ a'.val := by
      calc (u : ZMod N) ^ a.val = (u : ZMod N) ^ a.val * ((u : ZMod N) ^ a'.val * (u : ZMod N) ^ (π a).val) := by rw [h2, mul_one]
        _ = (u : ZMod N) ^ a'.val * ((u : ZMod N) ^ a.val * (u : ZMod N) ^ (π a).val) := by ring
        _ = _ := by rw [h1, mul_one]
    exact Fin.ext (pow_inj' hP a.2 a'.2 h3)
  let πe : Fin n ≃ Fin n := Equiv.ofBijective π (Finite.injective_iff_bijective.1 hinj)
  have hcol : ∀ i : Fin n, ∃ t : (Ol l)ˣ, Op (σ i) (b i0 : W) = ((t : Ol l) : Ql l) • (b (π i) : W) := fun i => by
    obtain ⟨t, -, ht⟩ := A.apply_basis_eq_unit_smul_basis (hσ i).1 (hσ i).2 (hun i) i0 (π i) (by rw [hπ i, h0, pow_zero])
    exact ⟨t, ht⟩
  choose t ht using hcol
  let B : Module.Basis (Fin n) (Ol l) L := (b.reindex πe.symm).unitsSMul t
  have hB : ∀ i, (B i : W) = Op (σ i) (b i0 : W) := fun i => by
    rw [ht i]
    have : B i = t i • b (π i) := by
      simp only [B, Module.Basis.unitsSMul_apply, Module.Basis.reindex_apply, Equiv.symm_symm]
      rfl
    rw [this]
    rfl
  refine ⟨fun g => mxB l B (Op g), fun g hg i i' => ?_, ?_⟩
  ·
    have hy : g * σ i' ∈ Gal k := mul_mem hg (hσ i').1
    obtain ⟨s, ⟨a, ha, rfl⟩, hs⟩ := A.om _ hy
    let i₀ : Fin n := ⟨a, ha⟩
    have hx : (σ i₀)⁻¹ * g * σ i' ∈ Gal k' := by
      refine (A.fix _).2 ⟨mul_mem (mul_mem (inv_mem (hσ i₀).1) hg) (hσ i').1, fun z hz => ?_⟩
      have e1 : (g * σ i') z = σ i₀ z := by rw [hs z hz, (hσ i₀).2 z hz]
      rw [mul_assoc, AlgEquiv.mul_apply, e1]
      simp
    have hxk := ((A.fix _).1 hx).1
    have e1 : Op g (B i' : W) = ((θ ((σ i₀)⁻¹ * g * σ i') : Ol l) : Ql l) • (B i₀ : W) := by
      have e2 : Op (g * σ i') = Op (σ i₀) ∘ₗ Op ((σ i₀)⁻¹ * g * σ i') := by
        rw [← A.mul _ (hσ i₀).1 _ hxk]
        congr 1
        group
      have e3 := LinearMap.congr_fun e2 (b i0 : W)
      rw [A.mul _ hg _ (hσ i').1] at e3
      simp only [LinearMap.comp_apply] at e3
      rw [hB, hB, e3, hθ _ hx, map_smul]
    have e4 := (A.h4 l B B).2.2.1 (Op g) (A.st g hg) i'
    have e5 : ∑ m, (((mxB l B (Op g)).val m i' : Ol l) : Ql l) • (B m : W) =
        ∑ m, (if m = i₀ then ((θ ((σ i₀)⁻¹ * g * σ i') : Ol l) : Ql l) else 0) • (B m : W) := by
      rw [← e4, e1]
      simp
    have e6 := coef_eq (A.li B) e5 i
    by_cases hi : i = i₀
    · subst hi
      rw [if_pos hx]
      simp only [if_true] at e6
      exact Subtype.ext e6
    · rw [if_neg hi] at e6
      rw [if_neg, show ((mxB l B (Op g)).val i i' : Ol l) = 0 from Subtype.ext e6]
      intro hc
      obtain ⟨z, hz⟩ := prim (N := N) (by omega)
      have hz1 := hz.pow_eq_one
      have e7 := ((A.fix _).1 hc).2 z hz1
      have e8 : (g * σ i') z = σ i z := by
        rw [mul_assoc, AlgEquiv.mul_apply] at e7
        have := congrArg (σ i) e7
        simpa using this
      rw [hs z hz1, (hσ i).2 z hz1] at e8
      exact hi (Fin.ext (pow_inj' hP ha i.2 (val_inj hz e8)).symm)
  · obtain ⟨X, hX⟩ := (A.h4 l B b).2.2.2 (LinearEquiv.refl _ _) (fun v => Iff.rfl)
    exact ⟨X, fun g hg => hX (Op g) (Op g) (A.st g hg) fun v => rfl⟩
end ab
end FermatTraceFormula
end DworkFamily.DworkGeometryAllRanks
end
end
section

open CategoryTheory Limits AlgebraicGeometry MvPolynomial EtaleCohomologyTheory.CoefficientVectorLinearForm CharactersWithLocalConditions AutomorphyLiftingStatement TensorProduct
open scoped Classical
noncomputable section
namespace DworkFamily.DworkGeometryAllRanks
attribute [local instance] MvPolynomial.gradedAlgebra
namespace DworkFibreIsomorphism
open SymmetrisedCharLattice

variable {l : ℕ} [Fact l.Prime] {M n u : ℕ} (hM : 1 ≤ M) (j : Qb →+* Ql l)

theorem stab_comp {W : Type} [AddCommGroup W] [Module (Ql l) W] {L : Submodule (Ol l) W} {S T : W →ₗ[Ql l] W}
    (hS : Stab l L S) (hT : Stab l L T) : Stab l L (S ∘ₗ T) :=
  ⟨hS.1.comp hT.1, fun v => by
    rw [LinearMap.comp_apply, hS.2, hT.2]⟩

def pbE (h : Hy) {X Y : Scheme.{0}} (e : X ⟶ Y) [IsIso e] (r : ℕ) : V l Y r ≃ₗ[Ql l] V l X r :=
  LinearEquiv.ofLinearMap (pb l e r) (pb l (inv e) r)
    (by rw [← (h.pl l).2.1, IsIso.hom_inv_id, (h.pl l).1])
    (by rw [← (h.pl l).2.1, IsIso.inv_hom_id, (h.pl l).1])

theorem pullbackEquiv_apply (h : Hy) {X Y : Scheme.{0}} (e : X ⟶ Y) [IsIso e] (r : ℕ) (v : V l Y r) :
    pbE (l := l) h e r v = pb l e r v := rfl

theorem pullbackEquiv_mem_lattice (h : Hy) {X Y : Scheme.{0}} (e : X ⟶ Y) [IsIso e] (r : ℕ) (v : V l Y r) :
    pbE (l := l) h e r v ∈ Lat l X r ↔ v ∈ Lat l Y r := by
  refine ⟨fun hv => ?_, fun hv => (h.pl l).2.2 e r v hv⟩
  have := (h.pl l).2.2 (inv e) r _ hv
  rwa [pullbackEquiv_apply, ← LinearMap.comp_apply, ← (h.pl l).2.1, IsIso.inv_hom_id, (h.pl l).1, LinearMap.id_apply] at this

theorem pullback_pullback_eq_of_comp_eq (h : Hy) {X Y Y' Z : Scheme.{0}} {a : X ⟶ Y} {b : Y ⟶ Z} {c : X ⟶ Y'} {d : Y' ⟶ Z} (e : a ≫ b = c ≫ d)
    (r : ℕ) (v : V l Z r) : pb l a r (pb l b r v) = pb l c r (pb l d r v) := by
  rw [← LinearMap.comp_apply, ← LinearMap.comp_apply, ← (h.pl l).2.1, ← (h.pl l).2.1, e]

section core
variable {c τ c' τ' : Qb}
theorem core (h : Hy) (hP : DworkFamily.IsDworkParameterAnyRank (M + 1) n u) (hl : ¬ l ∣ M + 1)
    (hc : c ≠ 0) (ht : τ ^ (M + 1) ≠ c) (hc' : c' ≠ 0) (ht' : τ' ^ (M + 1) ≠ c')
    (hr : Module.finrank (Ql l) (SymmetrisedEigenspaceAllRanks l (fA hM n u c τ) j (DworkFamily.labelNat (M + 1) n u) n u (M - 1)) = n)
    (hr' : Module.finrank (Ql l) (SymmetrisedEigenspaceAllRanks l (fA hM n u c' τ') j (DworkFamily.labelNat (M + 1) n u) n u (M - 1)) = n)
    (e : geometricDworkFibreAllRanks hM n u c τ ⟶ geometricDworkFibreAllRanks hM n u c' τ') (he : IsIso e)
    (hh : ∀ ξ ∈ DiagonalRootsProdOne M, e ≫ (fA hM n u c' τ').h ξ = (fA hM n u c τ).h ξ ≫ e)
    (hp : ∀ b, IsUnit b → e ≫ (fA hM n u c' τ').p b = (fA hM n u c τ).p b ≫ e) :
    ∃ X : GL (Fin n) (Ol l), ∀ (T' : V l (geometricDworkFibreAllRanks hM n u c' τ') (M - 1) →ₗ[Ql l] V l (geometricDworkFibreAllRanks hM n u c' τ') (M - 1))
      (T : V l (geometricDworkFibreAllRanks hM n u c τ) (M - 1) →ₗ[Ql l] V l (geometricDworkFibreAllRanks hM n u c τ) (M - 1)),
      Stab l (LL hM j n u c' τ') T' → (∀ v, T (pb l e (M - 1) v) = pb l e (M - 1) (T' v)) →
      fm l hM n u j c τ T = X * fm l hM n u j c' τ' T' * X⁻¹ := by
  obtain ⟨b, hb⟩ := exists_basis_fibreMatrix_eq_latticeMatrix hM j h hP hl hc ht hr
  obtain ⟨b', hb'⟩ := exists_basis_fibreMatrix_eq_latticeMatrix hM j h hP hl hc' ht' hr'
  have h9 := symmetrySystemTransport_holds₂ l (M := M) (n := n) (u := u) (L := Lat l (geometricDworkFibreAllRanks hM n u c' τ') (M - 1))
    (L' := Lat l (geometricDworkFibreAllRanks hM n u c τ) (M - 1)) (D := FibreDiagonalOperator (l := l) hM n u c' τ' (M - 1)) (P := FibrePermutationOperator (l := l) hM n u c' τ' (M - 1))
    (D' := FibreDiagonalOperator (l := l) hM n u c τ (M - 1)) (P' := FibrePermutationOperator (l := l) hM n u c τ (M - 1)) j (pbE h e (M - 1))
    (pullbackEquiv_mem_lattice h e _)
    (fun ξ hξ v => by
      exact pullback_pullback_eq_of_comp_eq h (hh ξ hξ).symm _ v)
    (fun b hb v => by
      obtain ⟨b2, -, e2⟩ := exists_memPowersMod_right_inv hP hb
      have hu : IsUnit b := IsUnit.of_mul_eq_one _ e2
      exact pullback_pullback_eq_of_comp_eq h (hp b hu).symm _ v)
  obtain ⟨X, hX⟩ := (h.l4 l b' b).2.2.2 (pbE h e (M - 1)) h9.2
  refine ⟨X, fun T' T hT' hi => ?_⟩
  rw [hb, hb']
  exact hX T' T hT' hi
end core

theorem gal_k0 {k : Fld} {c τ : Qb} (hK : DworkFamily.K0 (M + 1) n u ≤ k) (hc : c ∈ k) (ht : τ ∈ k) {g : G} (hg : g ∈ Gal k) :
    g ∈ Gal (k0 (M := M) n u c τ) := by
  have hle : k0 (M := M) n u c τ ≤ k := sup_le hK (IntermediateField.adjoin_le_iff.2 (by
    rintro x (rfl | rfl)
    · exact hc
    · exact ht))
  exact mem_Gal.2 fun x hx => mem_Gal.1 hg x (hle hx)

theorem zero_ne {c : Qb} (hc : c ≠ 0) : (0 : Qb) ^ (M + 1) ≠ c := by
  rw [zero_pow (by omega)]
  exact hc.symm

theorem z_stab (h : Hy) (hP : DworkFamily.IsDworkParameterAnyRank (M + 1) n u) (hl : ¬ l ∣ M + 1) {c : Qb} (hc : c ≠ 0) {z : Qb}
    (hz : z ^ (M + 1) = 1) : Stab l (LL hM j n u c 0) (pb l ((fA hM n u c 0).d z) (M - 1)) := by
  obtain ⟨q1, q2, q3, -⟩ := zq l hM n u c hP (M - 1)
  have hz' : z⁻¹ ^ (M + 1) = 1 := by rw [inv_pow, hz, inv_one]
  have hz0 : z ≠ 0 := by
    rintro rfl
    rw [zero_pow (by omega)] at hz
    exact zero_ne_one hz
  have e1 : pb l ((fA hM n u c 0).d z) (M - 1) ∘ₗ pb l ((fA hM n u c 0).d z⁻¹) (M - 1) = LinearMap.id := by
    rw [← q3 _ _ hz hz', mul_inv_cancel₀ hz0, q2]
  have e2 : pb l ((fA hM n u c 0).d z⁻¹) (M - 1) ∘ₗ pb l ((fA hM n u c 0).d z) (M - 1) = LinearMap.id := by
    rw [← q3 _ _ hz' hz, inv_mul_cancel₀ hz0, q2]
  exact (h.l3 l j 1 1 _ _ (sys hM h hP hl hc (zero_ne hc) (M - 1)) ⟨0, hP.np.pos, by simp⟩ (one_mul 1) (q1 z hz) (q1 _ hz')
    e1 e2 (fun v hv => (h.pl l).2.2 _ _ v hv) (fun v hv => (h.pl l).2.2 _ _ v hv)).1

theorem t_stab (h : Hy) (hP : DworkFamily.IsDworkParameterAnyRank (M + 1) n u) (hl : ¬ l ∣ M + 1) {c : Qb} (hc : c ≠ 0) {z : Qb}
    (hz : z ^ (M + 1) = 1) {g : G} (hg : g ∈ Gal (k0 (M := M) n u c 0)) :
    Stab l (LL hM j n u c 0) (pb l ((fA hM n u c 0).d z) (M - 1) ∘ₗ pb l (gm hM n u c 0 g) (M - 1)) := by
  obtain ⟨_, _, _, _, _, st, _⟩ := gal_act hM j h hP hl hc (zero_ne hc) hg
  exact stab_comp (z_stab hM j h hP hl hc hz) st

theorem fiso' {c τ lam c' τ' : Qb} (e1 : c' = c * lam ^ (M + 1)) (e2 : τ' = τ * lam) (hP : DworkFamily.IsDworkParameterAnyRank (M + 1) n u)
    (hc : c ≠ 0) (hlam : lam ≠ 0) :
    ∃ e : geometricDworkFibreAllRanks hM n u c τ ⟶ geometricDworkFibreAllRanks hM n u c' τ', IsIso e ∧
      (∀ ξ ∈ DiagonalRootsProdOne M, e ≫ (fA hM n u c' τ').h ξ = (fA hM n u c τ).h ξ ≫ e) ∧
      (∀ b, IsUnit b → e ≫ (fA hM n u c' τ').p b = (fA hM n u c τ).p b ≫ e) ∧
      (∀ g ∈ Gal (k0 (M := M) n u c τ), g ∈ Gal (k0 (M := M) n u c' τ') → g lam = lam →
        gm hM n u c τ g ≫ e = e ≫ gm hM n u c' τ' g) ∧
      (τ = 0 → ∀ g ∈ Gal (k0 (M := M) n u c τ), g ∈ Gal (k0 (M := M) n u c' τ') →
        gm hM n u c τ g ≫ e = e ≫ (fA hM n u c' τ').d (lam / g lam) ≫ gm hM n u c' τ' g) := by
  subst e1 e2
  obtain ⟨e, a, b, p, d, -, f⟩ := dworkFibreScalingIso_holds₂ hM n u c τ lam hP hc hlam
  exact ⟨e, a, b, p, d, f⟩

end DworkFibreIsomorphism
end DworkFamily.DworkGeometryAllRanks
end
end
section

open CategoryTheory Limits AlgebraicGeometry MvPolynomial EtaleCohomologyTheory.CoefficientVectorLinearForm CharactersWithLocalConditions AutomorphyLiftingStatement TensorProduct
open scoped Classical
noncomputable section
namespace DworkFamily.DworkGeometryAllRanks
attribute [local instance] MvPolynomial.gradedAlgebra
open SymmetrisedCharLattice DworkFibreIsomorphism

variable {l : ℕ} [Fact l.Prime] {M n u : ℕ} {hM : 1 ≤ M} {j : Qb →+* Ql l}

theorem dwork_fibre_scaling_iso (h : SymmetrisedCharLattice.Hy) (hP : DworkFamily.IsDworkParameterAnyRank (M + 1) n u) (hl : ¬ l ∣ M + 1) (hD : T.DworkFibreRankHyp l hM n u j) :
    T.DworkFibreScaling l hM n u j := by
  intro k c τ lam _ hK hc ht hlk h0
  have hcm : c * lam ^ (M + 1) ∈ k := mul_mem hc (pow_mem hlk _)
  have htm : τ * lam ∈ k := mul_mem ht hlk
  by_cases hs : c ≠ 0 ∧ τ ^ (M + 1) ≠ c
  · have hs' : c * lam ^ (M + 1) ≠ 0 ∧ (τ * lam) ^ (M + 1) ≠ c * lam ^ (M + 1) := by
      refine ⟨mul_ne_zero hs.1 (pow_ne_zero _ h0), fun e => hs.2 ?_⟩
      rw [mul_pow] at e
      exact mul_right_cancel₀ (pow_ne_zero _ h0) e
    obtain ⟨e, he, a1, a2, a3, -⟩ := fiso' hM rfl rfl hP hs.1 h0
    obtain ⟨X, hX⟩ := core hM j h hP hl hs.1 hs.2 hs'.1 hs'.2 (hD _ _ hs.1 hs.2).1 (hD _ _ hs'.1 hs'.2).1 e he a1 a2
    refine ⟨X⁻¹, fun g hg => ?_⟩
    have g1 : g ∈ Gal (k0 (M := M) n u c τ) := gal_k0 hK hc ht hg
    have g2 : g ∈ Gal (k0 (M := M) n u (c * lam ^ (M + 1)) (τ * lam)) := gal_k0 hK hcm htm hg
    obtain ⟨_, _, _, _, _, st, _⟩ := gal_act hM j h hP hl hs'.1 hs'.2 g2
    have := hX _ (pb l (gm hM n u c τ g) (M - 1)) st
      (fun v => pullback_pullback_eq_of_comp_eq h (a3 g g1 g2 (mem_Gal.1 hg lam hlk)) _ v)
    simp only [SymmetrisedCharLattice.R, if_pos hs, if_pos hs']
    rw [this]
    group
  · have hs' : ¬ (c * lam ^ (M + 1) ≠ 0 ∧ (τ * lam) ^ (M + 1) ≠ c * lam ^ (M + 1)) := by
      rintro ⟨p, q⟩
      exact hs ⟨left_ne_zero_of_mul p, fun e => q (by rw [mul_pow, e])⟩
    refine ⟨1, fun g _ => ?_⟩
    simp only [SymmetrisedCharLattice.R, if_neg hs, if_neg hs']
    simp

theorem dworkZeroFibreAgreesWithRep_of_rank (h : SymmetrisedCharLattice.Hy) (hP : DworkFamily.IsDworkParameterAnyRank (M + 1) n u) (hl : ¬ l ∣ M + 1) (hD : T.DworkFibreRankHyp l hM n u j) :
    T.DworkZeroFibreAgreesWithRep l hM n u j := by
  intro σ _
  have h1 : (1 : Qb) ≠ 0 ∧ (0 : Qb) ^ (M + 1) ≠ 1 := ⟨one_ne_zero, zero_ne one_ne_zero⟩
  simp only [SymmetrisedCharLattice.V0, SymmetrisedCharLattice.R, if_pos h1, inv_one]
  rw [(zq l hM n u 1 hP (M - 1)).2.1, LinearMap.id_comp]

theorem dworkZeroFibreMultiplicative_of_rank₂ (h : SymmetrisedCharLattice.Hy) (hP : DworkFamily.IsDworkParameterAnyRank (M + 1) n u) (hl : ¬ l ∣ M + 1) (hD : T.DworkFibreRankHyp l hM n u j) :
    T.DworkZeroFibreMultiplicative l hM n u j := by
  intro σ σ' z z' hs hs' hz hz'
  have h1 : (1 : Qb) ≠ 0 := one_ne_zero
  have h0 : (0 : Qb) ^ (M + 1) ≠ 1 := zero_ne h1
  have g1 : σ ∈ Gal (k0 (M := M) n u 1 0) := gal_k0 le_rfl (one_mem _) (zero_mem _) hs
  have g2 : σ' ∈ Gal (k0 (M := M) n u 1 0) := gal_k0 le_rfl (one_mem _) (zero_mem _) hs'
  obtain ⟨b, hb⟩ := exists_basis_fibreMatrix_eq_latticeMatrix hM j h hP hl h1 h0 (hD 1 0 h1 h0).1
  obtain ⟨-, -, q3, q4⟩ := zq l hM n u 1 hP (M - 1)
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
  have m := (h.l4 l b b).1 _ _ (t_stab hM j h hP hl h1 hzi g1) (t_stab hM j h hP hl h1 hzi' g2)
  rw [← key, ← hb, ← hb, ← hb] at m
  exact m

theorem dworkZeroFibreTwistIso_of_rank (h : SymmetrisedCharLattice.Hy) (hP : DworkFamily.IsDworkParameterAnyRank (M + 1) n u) (hl : ¬ l ∣ M + 1) (hD : T.DworkFibreRankHyp l hM n u j) :
    T.DworkZeroFibreTwistIso l hM n u j := by
  intro k c γ _ hK hc hγ hc0
  have h1 : (1 : Qb) ≠ 0 := one_ne_zero
  have h0 : (0 : Qb) ^ (M + 1) ≠ 1 := zero_ne h1
  have hγ0 : γ ≠ 0 := by
    rintro rfl
    rw [zero_pow (by omega)] at hγ
    exact hc0 hγ.symm
  obtain ⟨e, he, a1, a2, -, a6⟩ := fiso' (c := c) (τ := 0) (lam := γ⁻¹) (c' := 1) (τ' := 0) hM
    (by rw [inv_pow, hγ, mul_inv_cancel₀ hc0]) (zero_mul _).symm hP hc0 (inv_ne_zero hγ0)
  obtain ⟨X, hX⟩ := core hM j h hP hl hc0 (zero_ne hc0) h1 h0 (hD _ _ hc0 (zero_ne hc0)).1 (hD 1 0 h1 h0).1 e he a1 a2
  refine ⟨X, fun g hg => ?_⟩
  have gc : g c = c := mem_Gal.1 hg c hc
  have g1 : g ∈ Gal (k0 (M := M) n u c 0) := gal_k0 hK hc (zero_mem _) hg
  have g2 : g ∈ Gal (k0 (M := M) n u 1 0) := gal_k0 hK (one_mem _) (zero_mem _) hg
  have hz : (γ / g γ) ^ (M + 1) = 1 := by
    rw [div_pow, ← map_pow, hγ, gc, div_self hc0]
  have hzi : (γ / g γ)⁻¹ ^ (M + 1) = 1 := by rw [inv_pow, hz, inv_one]
  have el : γ⁻¹ / g γ⁻¹ = (γ / g γ)⁻¹ := by rw [map_inv₀, inv_div_inv, inv_div]
  have := hX _ (pb l (gm hM n u c 0 g) (M - 1)) (t_stab hM j h hP hl h1 hzi g2) (fun v => by
    have e3 := pullback_pullback_eq_of_comp_eq h (a6 rfl g g1 g2) (M - 1) v
    rw [el, (h.pl l).2.1] at e3
    exact e3)
  have hs : c ≠ 0 ∧ (0 : Qb) ^ (M + 1) ≠ c := ⟨hc0, zero_ne hc0⟩
  simp only [SymmetrisedCharLattice.R, SymmetrisedCharLattice.V0, if_pos hs]
  exact this
end DworkFamily.DworkGeometryAllRanks
end
end
section

open CategoryTheory Limits AlgebraicGeometry MvPolynomial EtaleCohomologyTheory.CoefficientVectorLinearForm CharactersWithLocalConditions AutomorphyLiftingStatement TensorProduct
open scoped Classical
noncomputable section
namespace DworkFamily.DworkGeometryAllRanks
attribute [local instance] MvPolynomial.gradedAlgebra
namespace FibreTraceBaseChange
open SymmetrisedCharLattice FibreGaloisScaling

section lin
variable {K A H : Type} [Field K] [Field A] [Algebra K A] [AddCommGroup H] [Module K H]

theorem finiteDimensional_of_baseChange₂ [FiniteDimensional A (A ⊗[K] H)] : FiniteDimensional K H := by
  let e := Module.Basis.ofVectorSpace K H
  have : Finite (Module.Basis.ofVectorSpaceIndex K H) :=
    Module.Finite.finite_basis (Algebra.TensorProduct.basis A e)
  exact Module.Finite.of_basis e

theorem right_rep [FiniteDimensional K H] (b : LinearMap.BilinForm K H) (hb : ∀ x, (∀ y, b x y = 0) → x = 0)
    (φ : Module.Dual K H) : ∃ y, ∀ x, φ x = b x y := by
  have inj : Function.Injective (show H →ₗ[K] Module.Dual K H from b) := by
    intro x y e
    refine sub_eq_zero.1 (hb _ fun z => ?_)
    have : b x z = b y z := LinearMap.congr_fun e z
    rw [map_sub, LinearMap.sub_apply, this, sub_self]
  obtain ⟨ψ, hψ⟩ := LinearMap.dualMap_surjective_of_injective inj φ
  refine ⟨(Module.evalEquiv K H).symm ψ, fun x => ?_⟩
  rw [← hψ, LinearMap.dualMap_apply]
  have := (Module.evalEquiv K H).apply_symm_apply ψ
  conv_lhs => rw [← this]
  rfl

theorem baseChange_nondegenerate [FiniteDimensional K H] (b : LinearMap.BilinForm K H) (hb : ∀ x, (∀ y, b x y = 0) → x = 0)
    (x : A ⊗[K] H) (hx : ∀ y, b.baseChange A x y = 0) : x = 0 := by
  let e := Module.finBasis K H
  let eB := Algebra.TensorProduct.basis A e
  have key : ∀ i, eB.repr x i = 0 := fun i => by
    obtain ⟨y, hy⟩ := right_rep b hb (e.coord i)
    have c : eB.coord i = LinearMap.flip (LinearMap.BilinForm.baseChange A b) (1 ⊗ₜ y) := eB.ext fun k => by
      rw [Module.Basis.coord_apply, Module.Basis.repr_self, LinearMap.flip_apply, Algebra.TensorProduct.basis_apply,
        LinearMap.BilinForm.baseChange_tmul, ← hy, Module.Basis.coord_apply, Module.Basis.repr_self]
      by_cases h : k = i
      · simp [h]
      · simp [Finsupp.single_apply, h]
    have := LinearMap.congr_fun c x
    rw [Module.Basis.coord_apply, LinearMap.flip_apply, hx] at this
    exact this
  have : eB.repr x = 0 := Finsupp.ext key
  simpa using this

theorem baseChange_form_scaled_invariant (b : LinearMap.BilinForm K H) (T : H →ₗ[K] H) (e : A)
    (h : ∀ x y, e * algebraMap K A (b (T x) (T y)) = algebraMap K A (b x y)) (x y : A ⊗[K] H) :
    e * b.baseChange A (T.baseChange A x) (T.baseChange A y) = b.baseChange A x y := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | add x x' hx hx' => simp only [map_add, LinearMap.add_apply, mul_add, hx, hx']
  | tmul a v =>
    induction y using TensorProduct.induction_on with
    | zero => simp
    | add y y' hy hy' => simp only [map_add, mul_add, hy, hy']
    | tmul a' w =>
      simp only [LinearMap.baseChange_tmul, LinearMap.BilinForm.baseChange_tmul, Algebra.smul_def]
      rw [← h v w]
      ring
end lin

section geo
variable {M : ℕ} (hM : 1 ≤ M) (n u : ℕ) {c τ : Qb}

theorem exists_isIso_galois_substitution (s : G) (hc : s c = c) (ht : s τ = τ) : ∃ α, IsIso α ∧
    ActsByPermSubstitution (iq hM n u c τ) (iq hM n u c τ) (s : Qb →+* Qb) (fun _ => 1) 1 α := by
  obtain ⟨α, h1, h2, h3⟩ := exists_semilinear_aut Qb M (dwF M c τ) _ (iq hM n u c τ) s.toRingEquiv (fun _ => 1) 1 1 (iqH hM n u c τ) (by
    intro B _ φ a
    have e : MvPolynomial.map s.toRingEquiv.toRingHom (dwF M c τ) = dwF M c τ := by
      rw [map_dworkForm₂]
      congr 1
    simp only [Units.val_one, map_one, one_mul, Equiv.Perm.one_apply]
    rw [coe_eval₂Hom, coe_eval₂Hom, ← eval₂_map, e])
  refine ⟨α, h1, h2, fun B g a φ c' e => ?_⟩
  simpa using h3 B g a φ c' e

theorem exists_galois_substitution_inverse_pair (s : G) (hc : s c = c) (ht : s τ = τ) : ∃ α β,
    ActsByPermSubstitution (iq hM n u c τ) (iq hM n u c τ) (s : Qb →+* Qb) (fun _ => 1) 1 α ∧
    ActsByPermSubstitution (iq hM n u c τ) (iq hM n u c τ) ((s⁻¹ : G) : Qb →+* Qb) (fun _ => 1) 1 β ∧ α ≫ β = 𝟙 _ ∧ β ≫ α = 𝟙 _ := by
  obtain ⟨α, -, hα⟩ := exists_isIso_galois_substitution hM n u s hc ht
  have hc' : (s⁻¹ : G) c = c := by
    conv_lhs => rw [← hc]
    simp
  have ht' : (s⁻¹ : G) τ = τ := by
    conv_lhs => rw [← ht]
    simp
  obtain ⟨β, -, hβ⟩ := exists_isIso_galois_substitution hM n u s⁻¹ hc' ht'
  refine ⟨α, β, hα, hβ, ?_, ?_⟩
  · exact ActsByPermSubstitution.uniq (cg (ActsByPermSubstitution.comp hα hβ) (RingHom.ext fun x => by simp) (fun k => by simp) (by simp)) ActsByPermSubstitution.id'
  · exact ActsByPermSubstitution.uniq (cg (ActsByPermSubstitution.comp hβ hα) (RingHom.ext fun x => by simp) (fun k => by simp) (by simp)) ActsByPermSubstitution.id'

theorem semilinear_comm_permAction {ψ : Qb →+* Qb} {α : geometricDworkFibreAllRanks hM n u c τ ⟶ geometricDworkFibreAllRanks hM n u c τ}
    (h : ActsByPermSubstitution (iq hM n u c τ) (iq hM n u c τ) ψ (fun _ => 1) 1 α) (b : ZMod (M + 1)) :
    α ≫ (fA hM n u c τ).p b = (fA hM n u c τ).p b ≫ α :=
  ActsByPermSubstitution.uniq (ActsByPermSubstitution.comp h (p_e hM n u b))
    (cg (ActsByPermSubstitution.comp (p_e hM n u b) h) (RingHom.ext fun _ => rfl) (fun k => by simp) (by simp))

theorem semilinear_comm_diagonalAction {ψ : Qb →+* Qb} {α : geometricDworkFibreAllRanks hM n u c τ ⟶ geometricDworkFibreAllRanks hM n u c τ}
    (h : ActsByPermSubstitution (iq hM n u c τ) (iq hM n u c τ) ψ (fun _ => 1) 1 α) {ξ ξ' : Fin (M + 1) → Qb} (hξ : ξ ∈ DiagonalRootsProdOne M)
    (hξ' : ξ' ∈ DiagonalRootsProdOne M) (hx : ∀ k, ψ (ξ k) = ξ' k) :
    α ≫ (fA hM n u c τ).h ξ = (fA hM n u c τ).h ξ' ≫ α :=
  ActsByPermSubstitution.uniq (ActsByPermSubstitution.comp h (h_e hM n u hξ))
    (cg (ActsByPermSubstitution.comp (h_e hM n u hξ') h) (RingHom.ext fun _ => rfl)
      (fun k => by simpa using (hx k).symm) (by simp))

theorem galois_substitution_conj {s g : G} {α β : geometricDworkFibreAllRanks hM n u c τ ⟶ geometricDworkFibreAllRanks hM n u c τ}
    (hα : ActsByPermSubstitution (iq hM n u c τ) (iq hM n u c τ) (s : Qb →+* Qb) (fun _ => 1) 1 α)
    (hβ : ActsByPermSubstitution (iq hM n u c τ) (iq hM n u c τ) ((s⁻¹ : G) : Qb →+* Qb) (fun _ => 1) 1 β)
    (hg : g ∈ Gal (k0 (M := M) n u c τ)) (hx : s * g * s⁻¹ ∈ Gal (k0 (M := M) n u c τ)) :
    gm hM n u c τ (s * g * s⁻¹) = α ≫ gm hM n u c τ g ≫ β :=
  ActsByPermSubstitution.uniq (gm_e hM n u hx)
    (cg (ActsByPermSubstitution.comp hα (ActsByPermSubstitution.comp (gm_e hM n u hg) hβ)) (RingHom.ext fun _ => rfl) (fun k => by simp) (by simp))

theorem isIso_specMap_galois₂ (g : G) : IsIso (UnitarySimilitudeShimura.spectrumMap₂ (g : Qb →+* Qb)) := by
  refine ⟨UnitarySimilitudeShimura.spectrumMap₂ ((g⁻¹ : G) : Qb →+* Qb), ?_, ?_⟩ <;>
  · simp only [UnitarySimilitudeShimura.spectrumMap₂, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
    have e1 : ((g : Qb →+* Qb)).comp ((g⁻¹ : G) : Qb →+* Qb) = RingHom.id Qb := by ext x; simp
    have e2 : (((g⁻¹ : G) : Qb →+* Qb)).comp (g : Qb →+* Qb) = RingHom.id Qb := by ext x; simp
    simp [e1, e2]

theorem sq_of {g : G} {γ : geometricDworkFibreAllRanks hM n u c τ ⟶ geometricDworkFibreAllRanks hM n u c τ} (hi : IsIso γ) {ξ : Fin (M + 1) → Qb}
    {p : Equiv.Perm (Fin (M + 1))} (h : ActsByPermSubstitution (iq hM n u c τ) (iq hM n u c τ) (g : Qb →+* Qb) ξ p γ) :
    IsPullback γ (iq hM n u c τ ≫ ProjSpace.π Qb M) (iq hM n u c τ ≫ ProjSpace.π Qb M) (UnitarySimilitudeShimura.spectrumMap₂ (g : Qb →+* Qb)) := by
  have := isIso_specMap_galois₂ g
  exact IsPullback.of_horiz_isIso ⟨by simpa only [Category.assoc] using h.1⟩

theorem eps_one (l : ℕ) [Fact l.Prime] : eps l (1 : G) = 1 := by
  have e0 : AlgEquiv.toRingEquiv (1 : G) = 1 := rfl
  simp [eps, e0]

theorem pairing (l : ℕ) [Fact l.Prime] (h : Hy) (hP : DworkFamily.IsDworkParameterAnyRank (M + 1) n u) (hl : ¬ l ∣ M + 1) (hc : c ≠ 0)
    (ht : τ ^ (M + 1) ≠ c) :
    ∃ B : V l (geometricDworkFibreAllRanks hM n u c τ) (M - 1) →ₗ[Ql l] V l (geometricDworkFibreAllRanks hM n u c τ) (M - 1) →ₗ[Ql l] Ql l,
      (∀ x, (∀ y, B x y = 0) → x = 0) ∧
      (∀ ξ ∈ DiagonalRootsProdOne M, ∀ x y, B (FibreDiagonalOperator hM n u c τ (M - 1) ξ x) (FibreDiagonalOperator hM n u c τ (M - 1) ξ y) = B x y) ∧
      (∀ b x y, B (FibrePermutationOperator hM n u c τ (M - 1) b x) (FibrePermutationOperator hM n u c τ (M - 1) b y) = B x y) ∧
      ∀ g ∈ Gal (k0 (M := M) n u c τ), ∀ x y,
        eps l g ^ (M - 1) * B (FibreGaloisOperator₂ hM n u c τ (M - 1) g x) (FibreGaloisOperator₂ hM n u c τ (M - 1) g y) = B x y := by
  have hS := sys (l := l) hM h hP hl hc ht (M - 1)
  have : FiniteDimensional (Ql l) (Ql l ⊗[ℚ_[l]] (EtaleCohomologyTheory.W l).H (geometricDworkFibreAllRanks hM n u c τ) (M - 1)) := hS.fd
  have : FiniteDimensional ℚ_[l] ((EtaleCohomologyTheory.W l).H (geometricDworkFibreAllRanks hM n u c τ) (M - 1)) := finiteDimensional_of_baseChange₂ (A := Ql l)
  have sp := (h.sq l c τ (iq hM n u c τ) hM hP hl hc ht (iqH hM n u c τ)).1
  obtain ⟨b, b1, b2⟩ := EtaleCohomologyTheory.exists_pairing_pull_equivariant (l := l) sp (i := M - 1) (j := M - 1) (by omega)
  have one : ∀ {γ : geometricDworkFibreAllRanks hM n u c τ ⟶ geometricDworkFibreAllRanks hM n u c τ} (_ : IsIso γ) {ξ : Fin (M + 1) → Qb}
      {p : Equiv.Perm (Fin (M + 1))} (_ : ActsByPermSubstitution (iq hM n u c τ) (iq hM n u c τ) (RingHom.id Qb) ξ p γ) (x y),
      LinearMap.BilinForm.baseChange (Ql l) b (pb l γ (M - 1) x) (pb l γ (M - 1) y) =
        LinearMap.BilinForm.baseChange (Ql l) b x y := by
    intro γ hi ξ p hγ x y
    have e := baseChange_form_scaled_invariant (A := Ql l) b ((EtaleCohomologyTheory.W l).pull γ (M - 1)) (eps l (1 : G) ^ (M - 1))
      (b2 1 γ (sq_of hM n u hi (cg hγ (RingHom.ext fun _ => rfl) (fun _ => rfl) rfl))) x y
    rw [eps_one, one_pow, one_mul] at e
    exact e
  refine ⟨LinearMap.BilinForm.baseChange (Ql l) b, baseChange_nondegenerate b b1, fun ξ hξ x y => ?_, fun β x y => ?_, fun g hg x y => ?_⟩
  · exact one (isSub_iff.1 (isSub_substitution_dworkForm (iqH hM n u c τ) ξ 1 rfl hξ.1 (by rw [hξ.2, mul_one]))).1 (h_e hM n u hξ) x y
  · exact one (isSub_iff.1 (isSub_substitution_dworkForm (iqH hM n u c τ) (fun _ => 1) (pm M β) (mulPerm_zero₃ β) (fun _ => one_pow _)
      (by simp))).1 (p_e hM n u β) x y
  · have hi : IsIso (gm hM n u c τ g) := ⟨gm hM n u c τ g⁻¹, by
      rw [← gm_mul hM n u hg (inv_mem hg), mul_inv_cancel, gm_one], by
      rw [← gm_mul hM n u (inv_mem hg) hg, inv_mul_cancel, gm_one]⟩
    exact baseChange_form_scaled_invariant (A := Ql l) b _ _ (b2 g _ (sq_of hM n u hi (gm_e hM n u hg))) x y
end geo
end FibreTraceBaseChange
end DworkFamily.DworkGeometryAllRanks
end
end
section

open CategoryTheory Limits AlgebraicGeometry MvPolynomial EtaleCohomologyTheory.CoefficientVectorLinearForm CharactersWithLocalConditions AutomorphyLiftingStatement TensorProduct
open scoped Classical
noncomputable section
namespace DworkFamily.DworkGeometryAllRanks
attribute [local instance] MvPolynomial.gradedAlgebra
namespace FibreTraceBaseChange
open SymmetrisedCharLattice FibreGaloisScaling

theorem actsOnRootsOfUnityByPow_unique_of_one_lt₂ {N : ℕ} (hN : 1 < N) {g : G} {a b : ZMod N} (h : DworkFamily.ActsOnRootsOfUnityByPow N g a) (h' : DworkFamily.ActsOnRootsOfUnityByPow N g b) : a = b := by
  have : NeZero N := ⟨by omega⟩
  have : NeZero ((N : ℕ) : Qb) := ⟨Nat.cast_ne_zero.2 (by omega)⟩
  obtain ⟨z, hz⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot Qb N
  have e := (h z hz.pow_eq_one).symm.trans (h' z hz.pow_eq_one)
  exact ZMod.val_injective N (hz.pow_inj (ZMod.val_lt a) (ZMod.val_lt b) e)

theorem actsOnRootsOfUnityByPow_conj₂ {N : ℕ} {s g : G} {t : ZMod N} (h : DworkFamily.ActsOnRootsOfUnityByPow N g t) : DworkFamily.ActsOnRootsOfUnityByPow N (s * g * s⁻¹) t := by
  intro z hz
  have hy : ((s⁻¹ : G) z) ^ N = 1 := by rw [← map_pow, hz, map_one]
  change s (g ((s⁻¹ : G) z)) = _
  rw [h _ hy, map_pow]
  simp

variable {l : ℕ} [Fact l.Prime] {M n u : ℕ} (hM : 1 ≤ M) (j : Qb →+* Ql l) {c τ : Qb}

theorem tr_eq (h : Hy) (hP : DworkFamily.IsDworkParameterAnyRank (M + 1) n u) (hl : ¬ l ∣ M + 1) (hc : c ≠ 0) (ht : τ ^ (M + 1) ≠ c)
    {g : G} (hg : g ∈ Gal (k0 (M := M) n u c τ)) {t t' : ZMod (M + 1)} (hO : DworkFamily.ActsOnRootsOfUnityByPow (M + 1) g t) (e : t * t' = 1)
    {m : ℕ} (b : Module.Basis (Fin m) (Ol l) (LL hM j n u c τ)) :
    ((mxB l b (FibreGaloisOperator₂ (l := l) hM n u c τ (M - 1) g)).val.map (algebraMap (Ol l) (Ql l))).trace =
      LinearMap.trace (Ql l) _ (FibrePermutationOperator (l := l) hM n u c τ (M - 1) t' ∘ₗ FibreGaloisOperator₂ (l := l) hM n u c τ (M - 1) g ∘ₗ
        CharacterProjector₂ l j (DworkFamily.labelNat (M + 1) n u) (FibreDiagonalOperator (l := l) hM n u c τ (M - 1))) := by
  obtain ⟨s, s', -, e', hO', -, hT⟩ := gal_act hM j h hP hl hc ht hg
  obtain rfl := actsOnRootsOfUnityByPow_unique_of_one_lt₂ (by omega) hO hO'
  obtain rfl : t' = s' := by linear_combination s' * e - t' * e'
  exact hT b

theorem gen_tr (hc : c ≠ 0) (ht : τ ^ (M + 1) ≠ c) {b : Module.Basis (Fin n) (Ol l) (LL hM j n u c τ)}
    (hb : ∀ T, fm l hM n u j c τ T = mxB l b T) (g : G) :
    (gen (SymmetrisedCharLattice.R l hM n u j c τ) g).val.trace =
      ((mxB l b (FibreGaloisOperator₂ (l := l) hM n u c τ (M - 1) g)).val.map (algebraMap (Ol l) (Ql l))).trace := by
  have e : SymmetrisedCharLattice.R l hM n u j c τ g = mxB l b (FibreGaloisOperator₂ (l := l) hM n u c τ (M - 1) g) := by
    rw [SymmetrisedCharLattice.R, if_pos ⟨hc, ht⟩, hb]
  simp only [gen]
  rw [e]
  rfl
end FibreTraceBaseChange
open SymmetrisedCharLattice FibreGaloisScaling FibreTraceBaseChange

theorem f_pol {l : ℕ} [Fact l.Prime] {M n u : ℕ} (hM : 1 ≤ M) (j : Qb →+* Ql l) (h : SymmetrisedCharLattice.Hy)
    (hP : DworkFamily.IsDworkParameterAnyRank (M + 1) n u) (hl : ¬ l ∣ M + 1) (hD : T.DworkFibreRankHyp l hM n u j) (h6 : T.SymmetrisedLatticePolarisation) : T.DworkFibrePolarised l hM n u j := by
  intro k c τ _ hK hCM hcF htF hc ht hA s hs hn g hg
  have mono : ∀ {A B : Fld}, A ≤ B → Gal B ≤ Gal A := fun e g hg => mem_Gal.2 fun x hx => mem_Gal.1 hg x (e hx)
  have hle := hCM.le
  have hk0 : k0 (M := M) n u c τ ≤ k := sup_le hK (IntermediateField.adjoin_le_iff.2 (by
    rintro x (rfl | rfl)
    · exact hle hcF
    · exact hle htF))
  have hgF : g ∈ Gal (PolarisedDeformation.kp k) := mono hle hg
  have hxk : s * g * s⁻¹ ∈ Gal k := by
    by_contra hx
    have hxF : s * g * s⁻¹ ∈ Gal (PolarisedDeformation.kp k) := mul_mem (mul_mem hs hgF) (inv_mem hs)
    have a1 := hCM.two s hs _ hxF hn hx
    have a2 := hCM.two s hs s hs hn hn
    apply hn
    have e : s = (s * (s * g * s⁻¹))⁻¹ * ((s * s) * g) := by group
    rw [e]
    exact mul_mem (inv_mem a1) (mul_mem a2 hg)
  have hg0 := mono hk0 hg
  have hx0 := mono hk0 hxk
  obtain ⟨a, ha, hOa⟩ := hA s hs hn
  obtain ⟨α, β, hα, hβ, e1, e2⟩ := exists_galois_substitution_inverse_pair hM n u s (mem_Gal.1 hs c hcF) (mem_Gal.1 hs τ htF)
  obtain ⟨B, B1, B2, B3, B4⟩ := pairing hM n u l h hP hl hc ht
  obtain ⟨b, hb⟩ := exists_basis_fibreMatrix_eq_latticeMatrix hM j h hP hl hc ht (hD c τ hc ht).1
  have hK0 : DworkFamily.K0 (M + 1) n u ≤ k0 (M := M) n u c τ := le_sup_left
  obtain ⟨t, htA, hO⟩ := k0a _ _ _ hP g (mono hK0 hg0)
  obtain ⟨t', -, et⟩ := exists_memPowersMod_right_inv hP htA
  have hN : 1 < M + 1 := by omega
  have hO' := actsOnRootsOfUnityByPow_inv₃ hO et hN
  have hi : g⁻¹ ∈ Gal (k0 (M := M) n u c τ) := inv_mem hg0
  have idl : ∀ {γ δ : geometricDworkFibreAllRanks hM n u c τ ⟶ geometricDworkFibreAllRanks hM n u c τ}, γ ≫ δ = 𝟙 _ →
      pb l γ (M - 1) ∘ₗ pb l δ (M - 1) = LinearMap.id := fun e => by
    rw [← (h.pl l).2.1, e, (h.pl l).1]
  have c1 := idl (γ := gm hM n u c τ g) (δ := gm hM n u c τ g⁻¹)
    (by rw [← gm_mul hM n u hg0 hi, mul_inv_cancel, gm_one])
  have c2 := idl (γ := gm hM n u c τ g⁻¹) (δ := gm hM n u c τ g)
    (by rw [← gm_mul hM n u hi hg0, inv_mul_cancel, gm_one])
  have nrm : Nrm l n u (FibreDiagonalOperator hM n u c τ (M - 1)) (FibrePermutationOperator hM n u c τ (M - 1)) (-a) (pb l α (M - 1)) :=
    ⟨fun b' _ => pullback_comp_of_comm_sq l _ (semilinear_comm_permAction hM n u hα b'),
      fun ξ hξ => pullback_comp_of_comm_sq l _ (semilinear_comm_diagonalAction hM n u hα hξ (pow_mem_Hg hξ _) fun k => hOa _ (hξ.1 k))⟩
  have L := h6 l j B a t t' (pb l α (M - 1)) (pb l β (M - 1)) (FibreGaloisOperator₂ hM n u c τ (M - 1) g)
    (FibreGaloisOperator₂ hM n u c τ (M - 1) g⁻¹) (eps l g ^ (M - 1)) (sys hM h hP hl hc ht (M - 1)) B1 B2 (fun b' _ => B3 b') ha htA et
    nrm (idl e1) (idl e2) (gm_nrm hM n u l hg0 hO _) c1 c2 (B4 g hg0)
  have eG : FibreGaloisOperator₂ (l := l) hM n u c τ (M - 1) (s * g * s⁻¹) =
      pb l α (M - 1) ∘ₗ FibreGaloisOperator₂ (l := l) hM n u c τ (M - 1) g ∘ₗ pb l β (M - 1) := by
    rw [FibreGaloisOperator₂, FibreGaloisOperator₂, galois_substitution_conj hM n u hα hβ hg0 hx0, (h.pl l).2.1, (h.pl l).2.1]
  rw [show M + 1 - 2 = M - 1 by omega, gen_tr hM j hc ht hb, gen_tr hM j hc ht hb,
    tr_eq hM j h hP hl hc ht hx0 (actsOnRootsOfUnityByPow_conj₂ hO) et, tr_eq hM j h hP hl hc ht hi hO' (by rw [mul_comm, et]), eG]
  exact L
end DworkFamily.DworkGeometryAllRanks

end
end
section

open CategoryTheory Limits AlgebraicGeometry MvPolynomial EtaleCohomologyTheory.CoefficientVectorLinearForm CharactersWithLocalConditions AutomorphyLiftingStatement TensorProduct
open scoped Classical
noncomputable section
namespace DworkFamily.DworkGeometryAllRanks
namespace FibreTracePointCount
open SymmetrisedCharLattice EigenProjectorAlgebra CyclotomicTraceField

section
variable {l : ℕ} [Fact l.Prime] {M n u : ℕ} (hM : 1 ≤ M) (j : Qb →+* Ql l) {c τ : Qb}

abbrev tau (hM : 1 ≤ M) (n u : ℕ) (l : ℕ) [Fact l.Prime] (c τ : Qb) (g : G) (i : ℕ) (ξ : Fin (M + 1) → Qb) : ℚ_[l] :=
  LinearMap.trace ℚ_[l] _ ((EtaleCohomologyTheory.W l).pull (sm (iq hM n u c τ) ξ 1) i * (EtaleCohomologyTheory.W l).pull (gm hM n u c τ g) i)

theorem tr_gen (h : Hy) (hP : DworkFamily.IsDworkParameterAnyRank (M + 1) n u) (hl : ¬ l ∣ M + 1) (hD : T.DworkFibreRankHyp l hM n u j) (hc : c ≠ 0)
    (ht : τ ^ (M + 1) ≠ c) {g : G} (hg : g ∈ Gal (k0 (M := M) n u c τ)) (hO : DworkFamily.ActsOnRootsOfUnityByPow (M + 1) g 1) :
    (gen (SymmetrisedCharLattice.R l hM n u j c τ) g).val.trace = LinearMap.trace (Ql l) _ (FibreGaloisOperator₂ (l := l) hM n u c τ (M - 1) g ∘ₗ
      CharacterProjector₂ l j (DworkFamily.labelNat (M + 1) n u) (FibreDiagonalOperator (l := l) hM n u c τ (M - 1))) := by
  obtain ⟨b, hb⟩ := exists_basis_fibreMatrix_eq_latticeMatrix hM j h hP hl hc ht (hD c τ hc ht).1
  have hG := h.gq l hM n u c τ hP
  have hN : 1 < M + 1 := by omega
  have hO' : DworkFamily.ActsOnRootsOfUnityByPow (M + 1) g⁻¹ 1 := actsOnRootsOfUnityByPow_inv₃ hO (mul_one 1) hN
  have hi : g⁻¹ ∈ Gal (k0 (M := M) n u c τ) := inv_mem hg
  have c1 : FibreGaloisOperator₂ (l := l) hM n u c τ (M - 1) g ∘ₗ FibreGaloisOperator₂ (l := l) hM n u c τ (M - 1) g⁻¹ = LinearMap.id := by
    rw [FibreGaloisOperator₂, FibreGaloisOperator₂, ← (h.pl l).2.1, ← hG.2.1 g hg _ hi, mul_inv_cancel, hG.2.2.1, (h.pl l).1]
  have c2 : FibreGaloisOperator₂ (l := l) hM n u c τ (M - 1) g⁻¹ ∘ₗ FibreGaloisOperator₂ (l := l) hM n u c τ (M - 1) g = LinearMap.id := by
    rw [FibreGaloisOperator₂, FibreGaloisOperator₂, ← (h.pl l).2.1, ← hG.2.1 _ hi g hg, inv_mul_cancel, hG.2.2.1, (h.pl l).1]
  have hs : DworkFamily.MemPowersMod (M + 1) n u 1 := ⟨0, hP.np.pos, by simp⟩
  have sy := sys (l := l) hM h hP hl hc ht (M - 1)
  have key := (h.l3 l j 1 1 _ _ sy hs (mul_one 1) (hG.2.2.2 g hg 1 hO _) (hG.2.2.2 _ hi 1 hO' _) c1 c2
    (fun v hv => (h.pl l).2.2 _ _ v hv) (fun v hv => (h.pl l).2.2 _ _ v hv)).2 b
  have e1 : (gen (SymmetrisedCharLattice.R l hM n u j c τ) g).val.trace =
      ((mxB l b (FibreGaloisOperator₂ (l := l) hM n u c τ (M - 1) g)).val.map (algebraMap (Ol l) (Ql l))).trace := by
    unfold gen SymmetrisedCharLattice.R
    rw [if_pos ⟨hc, ht⟩, hb]
    rfl
  rw [e1, key, sy.P1, LinearMap.id_comp]

theorem tr_i {i : ℕ} (hf : Module.Finite ℚ_[l] ((EtaleCohomologyTheory.W l).H (geometricDworkFibreAllRanks hM n u c τ) i)) (g : G) (a : Fin (M + 1) → ℕ) :
    LinearMap.trace (Ql l) _ (FibreGaloisOperator₂ (l := l) hM n u c τ i g ∘ₗ CharacterProjector₂ l j a (FibreDiagonalOperator (l := l) hM n u c τ i)) =
      ((Nat.card (DiagonalRootsProdOne M) : Ql l))⁻¹ * ∑ ξ ∈ DiagonalGroupFinset M, diagonalCharValue l j a ξ * algebraMap ℚ_[l] (Ql l) (tau hM n u l c τ g i ξ) := by
  rw [MatrixContinuityTrace.trace_comp_eigenProjector₂]
  congr 1
  refine Finset.sum_congr rfl fun ξ _ => ?_
  congr 1
  rw [LinearMap.trace_comp_comm']
  change LinearMap.trace (Ql l) _ (((EtaleCohomologyTheory.W l).pull (sm (iq hM n u c τ) ξ 1) i).baseChange (Ql l) ∘ₗ
    ((EtaleCohomologyTheory.W l).pull (gm hM n u c τ g) i).baseChange (Ql l)) = _
  rw [← LinearMap.baseChange_comp, LinearMap.trace_baseChange]
  rfl

theorem tr_mid (h : Hy) (hP : DworkFamily.IsDworkParameterAnyRank (M + 1) n u) (hl : ¬ l ∣ M + 1) (hD : T.DworkFibreRankHyp l hM n u j) (hc : c ≠ 0)
    (ht : τ ^ (M + 1) ≠ c) (g : G) :
    (-1 : Ql l) ^ (M - 1) * LinearMap.trace (Ql l) _ (FibreGaloisOperator₂ (l := l) hM n u c τ (M - 1) g ∘ₗ
      CharacterProjector₂ l j (DworkFamily.labelNat (M + 1) n u) (FibreDiagonalOperator (l := l) hM n u c τ (M - 1))) =
    ((Nat.card (DiagonalRootsProdOne M) : Ql l))⁻¹ * ∑ ξ ∈ DiagonalGroupFinset M, diagonalCharValue l j (DworkFamily.labelNat (M + 1) n u) ξ *
      ∑ i ∈ Finset.range (2 * (M - 1) + 1), (-1 : Ql l) ^ i * algebraMap ℚ_[l] (Ql l) (tau hM n u l c τ g i ξ) := by
  have hf : ∀ i, Module.Finite ℚ_[l] ((EtaleCohomologyTheory.W l).H (geometricDworkFibreAllRanks hM n u c τ) i) := fun i => by
    have : FiniteDimensional (Ql l) (Ql l ⊗[ℚ_[l]] (EtaleCohomologyTheory.W l).H (geometricDworkFibreAllRanks hM n u c τ) i) := (sys (l := l) hM h hP hl hc ht i).fd
    exact Module.Finite.of_finite_tensorProduct_of_faithfullyFlat (Ql l)
  have e : ∑ i ∈ Finset.range (2 * (M - 1) + 1), (-1 : Ql l) ^ i * LinearMap.trace (Ql l) _
      (FibreGaloisOperator₂ (l := l) hM n u c τ i g ∘ₗ CharacterProjector₂ l j (DworkFamily.labelNat (M + 1) n u) (FibreDiagonalOperator (l := l) hM n u c τ i)) =
      (-1 : Ql l) ^ (M - 1) * LinearMap.trace (Ql l) _ (FibreGaloisOperator₂ (l := l) hM n u c τ (M - 1) g ∘ₗ
        CharacterProjector₂ l j (DworkFamily.labelNat (M + 1) n u) (FibreDiagonalOperator (l := l) hM n u c τ (M - 1))) := by
    refine Finset.sum_eq_single (M - 1) (fun i _ hi => ?_) (fun hn => ?_)
    · have e0 : CharacterProjector₂ l j (DworkFamily.labelNat (M + 1) n u) (FibreDiagonalOperator (l := l) hM n u c τ i) = 0 := (hD c τ hc ht).2 i hi
      rw [e0, LinearMap.comp_zero, map_zero, mul_zero]
    · exact absurd (Finset.mem_range.2 (by omega)) hn
  rw [← e, Finset.sum_congr rfl fun i _ => by rw [tr_i hM j (hf i)]]
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun ξ _ => Finset.sum_congr rfl fun i _ => ?_
  ring
end
end FibreTracePointCount

end DworkFamily.DworkGeometryAllRanks
end
end
section

open CategoryTheory Limits AlgebraicGeometry MvPolynomial EtaleCohomologyTheory.CoefficientVectorLinearForm CharactersWithLocalConditions AutomorphyLiftingStatement TensorProduct
open scoped Classical
noncomputable section
namespace DworkFamily.DworkGeometryAllRanks
open SymmetrisedCharLattice EigenProjectorAlgebra CyclotomicTraceField FibreTracePointCount

variable {l : ℕ} [Fact l.Prime] {M n u : ℕ} (hM : 1 ≤ M) (j : Qb →+* Ql l)

theorem f_frob (h : SymmetrisedCharLattice.Hy) (hP : DworkFamily.IsDworkParameterAnyRank (M + 1) n u) (hl : ¬ l ∣ M + 1) (hD : T.DworkFibreRankHyp l hM n u j) (hq : T.DworkLefschetzNumber) :
    T.DworkFibreFrobenius l hM n u j := by
  intro k c τ P cb τb φ r hk hK hck hτk hPm hlP hNP hGd hF hr hQ
  have hc : c ≠ 0 ∧ τ ^ (M + 1) ≠ c := by
    obtain ⟨c', τ', e1, e2, h1, h2, -, -⟩ := hGd
    constructor
    · rintro rfl
      refine h1 ?_
      have : c' = 0 := NumberField.RingOfIntegers.ext e1
      rw [this]; exact P.zero_mem
    · intro e
      refine h2 ?_
      have : τ' ^ (M + 1) - c' = 0 := by
        rw [sub_eq_zero]
        refine NumberField.RingOfIntegers.ext ?_
        change algebraMap Zb Qb _ = algebraMap Zb Qb _
        rw [map_pow]
        change (τ' : Qb) ^ (M + 1) = (c' : Qb)
        rw [e1, e2, e]
      rw [this]; exact P.zero_mem
  obtain ⟨hc0, ht⟩ := hc
  obtain ⟨s, r', hs, hr', rfl, hF', hq'⟩ := frk (M + 1) k P φ r (Nat.succ_pos M) hk hPm hNP hF hr hQ
  have hfc := fd_cyc (Nat.succ_pos M)
  have hk' : FiniteDimensional ℚ (k ⊔ AutomorphyLiftingStatement.cyc (M + 1) : Fld) := inferInstance
  have e0 : φ⁻¹ ^ (s * r') = (φ ^ s)⁻¹ ^ r' := by rw [pow_mul, inv_pow]
  have hQ' : GaloisComparison.qq k P ^ (s * r') = GaloisComparison.qq (k ⊔ AutomorphyLiftingStatement.cyc (M + 1)) P ^ r' := by rw [hq', pow_mul]
  have hgk : (φ ^ s)⁻¹ ^ r' ∈ Gal (k ⊔ AutomorphyLiftingStatement.cyc (M + 1)) := pow_mem (inv_mem hF'.1) r'
  have hk0 : k0 (M := M) n u c τ ≤ k ⊔ AutomorphyLiftingStatement.cyc (M + 1) := by
    refine sup_le (hK.trans le_sup_left) ?_
    rw [IntermediateField.adjoin_le_iff]
    rintro x (rfl | rfl)
    · exact (le_sup_left : k ≤ _) hck
    · exact (le_sup_left : k ≤ _) hτk
  have hg0 : (φ ^ s)⁻¹ ^ r' ∈ Gal (k0 (M := M) n u c τ) := mem_Gal.2 fun x hx => mem_Gal.1 hgk x (hk0 hx)
  have hO : DworkFamily.ActsOnRootsOfUnityByPow (M + 1) ((φ ^ s)⁻¹ ^ r') 1 := by
    intro z hz
    have : Fact (1 < M + 1) := ⟨by have := hP.three; omega⟩
    rw [ZMod.val_one, pow_one]
    exact mem_Gal.1 hgk z ((le_sup_right : AutomorphyLiftingStatement.cyc (M + 1) ≤ _) (IntermediateField.subset_adjoin _ _ hz))
  have hQ2 : 1 < GaloisComparison.qq (k ⊔ AutomorphyLiftingStatement.cyc (M + 1)) P ^ r' := Nat.one_lt_pow hr'.ne' (one_lt_residueCard₉ _ P)
  have hQ0 : ((GaloisComparison.qq (k ⊔ AutomorphyLiftingStatement.cyc (M + 1)) P ^ r' : ℕ) : Ql l) - 1 ≠ 0 := by
    rw [sub_ne_zero]
    exact_mod_cast hQ2.ne'
  have hS : ∀ ξ ∈ DiagonalGroupFinset M, (∑ i ∈ Finset.range (2 * (M - 1) + 1), (-1 : Ql l) ^ i *
      algebraMap ℚ_[l] (Ql l) (tau hM n u l c τ ((φ ^ s)⁻¹ ^ r') i ξ)) *
      (((GaloisComparison.qq (k ⊔ AutomorphyLiftingStatement.cyc (M + 1)) P ^ r' : ℕ) : Ql l) - 1) =
      (Nat.card {x : Fin (M + 1) → Zb ⧸ P // x ≠ 0 ∧ DworkFamily.dw (M + 1) cb τb x = 0 ∧
        ∀ i, x i ^ (GaloisComparison.qq (k ⊔ AutomorphyLiftingStatement.cyc (M + 1)) P ^ r') = Ideal.Quotient.mk P (et M ξ i) * x i} : Ql l) := by
    intro ξ hξ
    have hm := mem_HF.1 hξ
    have := hq l hM n u (k ⊔ AutomorphyLiftingStatement.cyc (M + 1)) c τ P cb τb (φ ^ s) r' ξ (et M ξ) hk'
      (hK.trans le_sup_left) le_sup_right ((le_sup_left : k ≤ _) hck) ((le_sup_left : k ≤ _) hτk) hPm hlP hNP hGd hF' hr'
      (hQ' ▸ hQ) hm.1 (by rw [hm.2, mul_one]) (fun i => by rw [(et_spec hm i).1, inv_mul_cancel₀ (H_ne hm i)])
    have e := congrArg (algebraMap ℚ_[l] (Ql l)) this
    simpa only [map_mul, map_sum, map_pow, map_neg, map_one, map_sub, map_natCast] using e
  rw [e0, tr_gen hM j h hP hl hD hc0 ht hg0 hO, hQ', cnt_eq l hNP j n u cb τb]
  have hm := tr_mid hM j h hP hl hD hc0 ht ((φ ^ s)⁻¹ ^ r')
  have e2 : M + 1 - 2 = M - 1 := by omega
  have e3 : ((-1 : Ql l) ^ (M - 1)) * (-1 : Ql l) ^ (M - 1) = 1 := by
    rw [← mul_pow]; simp
  rw [e2]
  have hne : ((-1 : Ql l) ^ (M - 1)) ≠ 0 := pow_ne_zero _ (by simp)
  apply mul_left_cancel₀ hne
  rw [hm, ← mul_assoc, e3, one_mul, mul_inv, mul_assoc]
  congr 1
  rw [inv_mul_eq_div, eq_div_iff hQ0, Finset.sum_mul]
  refine Finset.sum_congr rfl fun ξ hξ => ?_
  rw [mul_assoc, hS ξ hξ]

end DworkFamily.DworkGeometryAllRanks

end
end
