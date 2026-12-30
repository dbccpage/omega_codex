import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.ExplicitReciprocity.Families.Operators
import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.ExplicitReciprocity.PolarParts.ResidueFormula
import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.ExplicitReciprocity.Covers.TateModules
import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.ExplicitReciprocity.MultiplicativeGroup.Main
noncomputable section
namespace ArtinSoluble.C.Rec
open Ops Function
variable {p : ℕ} [Fact p.Prime] {K : Type} [NormedField K] [NormedAlgebra ℚ_[p] K] [FiniteDimensional ℚ_[p] K]
  {𝒢 : Type} [CommGroup 𝒢] [TopologicalSpace 𝒢] [IsFiniteZpModule p 𝒢] {U : Unif p K} {N : ℕ}

structure Cover.IsForm {ι : Type} [Fintype ι] [DecidableEq ι] (G : Cover p K ι) (U : Unif p K) (art : Kˣ →ₜ* 𝒢)
    (ν : Char p 𝒢 → M p ι →L[ℂ_[p]] ℂ_[p]) : Prop where
  mem : ∀ α, IsFam (CompletedUnramifiedIntegers p K) α → (fun χ => ν χ (α χ)) ∈ iwasawaFunctionRing₂ 𝒢 (CompletedUnramifiedIntegers p K)
  cob : ∀ χ, ∀ α ∈ G.cob U (χ.on art U.π), ν χ α = 0

def Char.Pos (χ : Char p 𝒢) (art : Kˣ →ₜ* 𝒢) (k : Emb p K → ℤ) : Prop := HasIntegerWeights (χ.on art) k ∧ ∀ τ, 1 ≤ k τ

namespace Tower
variable (T : Tower U N) (z : P.Roots p) {art : Kˣ →ₜ* 𝒢} {j : ℕ}

def vec (h : j ≤ N) (I : Fin (j + 1) → Emb p K) : (T.G j h).X := T.prod j h (T.exists_bases.choose ∘ I)

theorem isBase_vec (h : j ≤ N) {I} (hI : Injective I) : (T.G j h).IsBase I (T.vec h I) := T.exists_bases.choose_spec j h I hI

theorem isBase_leg (σ : Emb p K) : (T.G 0 N.zero_le).IsBase (fun _ => σ) (T.vec N.zero_le fun _ => σ) :=
  T.isBase_vec _ fun _ _ _ => by omega

theorem vec_succ (h : j < N) (I i) :
    (T.mul j h).map (T.vec N.zero_le fun _ => I i) (T.vec h.le (I ∘ Fin.succAbove i)) = T.vec (j := j + 1) h I := by
  rw [vec, vec, vec, T.prod_succ j h _ i, T.prod_zero]; rfl

def F (h : j ≤ N) (χ : K → ℂ_[p]) (k : Emb p K → ℤ) (I : Fin (j + 1) → Emb p K) : M p (Fin (j + 1)) :=
  (T.G j h).F z I (T.vec h I) χ k

variable (art) in
def leg (μ : Char p 𝒢 → M p (Fin 1) →L[ℂ_[p]] ℂ_[p]) (χ : Char p 𝒢) (k : Emb p K → ℤ) (σ : Emb p K) : ℂ_[p] :=
  μ χ (T.F z N.zero_le (χ.on art) k fun _ => σ)

theorem exists_step (h : j < N) {μ : Char p 𝒢 → M p (Fin 1) →L[ℂ_[p]] ℂ_[p]} (hμ : (T.G 0 N.zero_le).IsForm U art μ) :
    ∃ f : Char p 𝒢 → M p (Fin (j + 2)) →L[ℂ_[p]] M p (Fin (j + 1)),
      (∀ α, IsFam (CompletedUnramifiedIntegers p K) α → IsFam (CompletedUnramifiedIntegers p K) fun χ => f χ (α χ)) ∧
      (∀ χ, ∀ α ∈ (T.G (j + 1) h).cob U (χ.on art U.π), f χ α ∈ (T.G j h.le).cob U (χ.on art U.π)) ∧
      ∀ χ k, χ.Pos art k → ∀ I, Injective I → f χ (T.F z (j := j + 1) h (χ.on art) k I) -
        ∑ i : Fin (j + 2), ((-1) ^ (i : ℕ) * T.leg z art μ χ k (I i)) • T.F z h.le (χ.on art) k (I ∘ i.succAbove) ∈
          (T.G j h.le).cob U (χ.on art U.π) := by
  obtain ⟨ι, h1, h2, h3⟩ := (T.mul j h).exists_iota (T.isShift T.pos) (T.isShift h) fun _ => T.rad_unit
  have hs {κ : Type} (a : Pole p κ) : IsFam (CompletedUnramifiedIntegers p K) fun _ : Char p 𝒢 => M.single a := fun b => iwasawaFunctionRing₂.const_mem (Symb.single_mem _ a b)
  choose c hc using fun χ => exists_contr (Fin (j + 1)) (μ χ) fun a => iwasawaFunctionRing₂.norm_le (hμ.mem _ (hs a)) χ
  have t1 := ((T.G 0 N.zero_le).isAdic U.ne).pull_tmul ((T.G j h.le).isAdic one_ne_zero)
  have t2 := ((T.G 0 N.zero_le).isAdic one_ne_zero).pull_tmul ((T.G j h.le).isAdic U.ne)
  simp only [← Cover.act.eq_1, Cover.act_one, ContinuousLinearMap.one_apply] at t1 t2
  generalize Disc.pull (ι := Fin 1 ⊕ Fin (j + 1)) (p := p) _ _ (Prod.map (U.π • ·) ((1 : K) • ·) : (T.G 0 N.zero_le).X × (T.G j h.le).X → _) = S at h2 h3 t1
  generalize Disc.pull (ι := Fin 1 ⊕ Fin (j + 1)) (p := p) _ _ _ = S' at h2 h3 t2
  have ne (χ : Char p 𝒢) : χ.on art U.π ≠ 0 := (map_ne_zero _).2 U.ne
  have e1 (χ) : ∀ β, c χ (S β) = (χ.on art U.π)⁻¹ • c χ β := Symb.clm_ext (c χ ∘L S) ((χ.on art U.π)⁻¹ • c χ) fun a => by
    have := hμ.cob χ _ ((mem_cob _ U).2 ⟨.single (Symb.poleEquiv a).1, rfl⟩)
    rw [map_sub, map_smul, sub_eq_zero] at this
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.smul_apply]
    rw [single_eq, t1, hc, hc, ← this, smul_assoc, inv_smul_smul₀ (ne χ)]
  have e2 (χ) : ∀ β, c χ (S' β) = (T.G j h.le).act U.π (c χ β) := Symb.clm_ext (c χ ∘L S') ((T.G j h.le).act U.π ∘L c χ) fun a => by
    simp only [ContinuousLinearMap.comp_apply]
    rw [single_eq, t2, hc, hc, map_smul]
  have key (χ) {β} (hβ : β ∈ closure (Set.range (S - S'))) : c χ β ∈ (T.G j h.le).cob U (χ.on art U.π) := by
    refine (isClosed_cob _ U (norm_on χ art U.ne)).closure_subset (map_mem_closure (c χ).continuous hβ ?_)
    rintro _ ⟨β, rfl⟩
    rw [SetLike.mem_coe, ContinuousLinearMap.sub_apply, map_sub, e1, e2, sub_mem_comm_iff, mem_cob]
    exact ⟨(χ.on art U.π)⁻¹ • c χ β, by rw [map_smul, smul_inv_smul₀ (ne χ)]⟩
  refine ⟨fun χ => c χ ∘L ι, fun α hα => op_mem c (fun a => ?_) (over_mem h1 hα), fun χ α hα => ?_, fun χ k hχ I hI => ?_⟩
  · simp only [single_eq, hc]; exact smul_mem (hμ.mem _ (hs _)) (hs _)
  · obtain ⟨β, rfl⟩ := (mem_cob _ U).1 hα
    have := Submodule.smul_mem _ (χ.on art U.π) (key χ (h2 β))
    rw [map_sub, smul_sub, e1, smul_inv_smul₀ (ne χ)] at this
    rwa [map_sub, map_smul]
  · have hy (i : Fin (j + 2)) := T.isBase_vec h.le (hI.comp (Fin.succAbove_right_injective (p := i)))
    have := Submodule.smul_mem _ (∏ τ, (T.G (j + 1) h).per z (T.vec (j := j + 1) h I) τ ^ k τ)
      (key χ (h3 I _ _ _ (T.isBase_vec (j := j + 1) h hI) (fun i => T.isBase_leg _) hy (T.vec_succ h I) _ k hχ.1 hχ.2))
    rw [map_sub, smul_sub, map_sum, Finset.smul_sum] at this
    rw [F, Cover.F, map_smul]
    refine (congrArg (_ - · ∈ _) (Finset.sum_congr rfl fun i _ => ?_)).mp this
    have per (τ) := (T.mul j h).per_map z (τ := τ) ((ne_or_eq (I i) τ).imp (fun e => (T.isBase_leg (I i)).ne τ fun h => e h.choose_spec)
      fun e => (hy i).ne τ fun ⟨l, h⟩ => Fin.succAbove_ne i l (hI (h.trans e.symm)))
    rw [T.vec_succ] at per
    simp only [map_smul, hc, leg, F, Cover.F, smul_smul, per, mul_zpow, Finset.prod_mul_distrib, smul_eq_mul]
    congr 1; ring

theorem exists_form (h : j ≤ N) (μ : Fin (j + 1) → Char p 𝒢 → M p (Fin 1) →L[ℂ_[p]] ℂ_[p])
    (hμ : ∀ l, (T.G 0 N.zero_le).IsForm U art (μ l)) : ∃ ν, (T.G j h).IsForm U art ν ∧ ∀ χ k, χ.Pos art k → ∀ I, Injective I →
      ν χ (T.F z h (χ.on art) k I) = (Matrix.of fun i l => T.leg z art (μ l) χ k (I i)).det := by
  induction j with
  | zero =>
    refine ⟨μ 0, hμ 0, fun χ k _ I _ => Eq.trans ?_ (Matrix.det_fin_one _).symm⟩
    exact congrArg (fun I => μ 0 χ (T.F z h (χ.on art) k I)) (funext fun i => congrArg I (by omega))
  | succ j ih =>
    obtain ⟨ν, hν, e⟩ := ih (Nat.le_of_succ_le h) (μ ∘ Fin.succ) fun _ => hμ _
    obtain ⟨f, f1, f2, f3⟩ := T.exists_step z h (hμ 0)
    refine ⟨fun χ => ν χ ∘L f χ, ⟨fun α hα => hν.mem _ (f1 α hα), fun χ α hα => hν.cob χ _ (f2 χ α hα)⟩, fun χ k hχ I hI => ?_⟩
    have := hν.cob χ _ (f3 χ k hχ I hI)
    rw [map_sub, sub_eq_zero, map_sum] at this
    rw [Matrix.det_succ_column_zero]
    exact this.trans (Finset.sum_congr rfl fun i _ => by rw [map_smul, e χ k hχ _ (hI.comp Fin.succAbove_right_injective)]; rfl)

variable (art) in
theorem exists_gen {I : Fin (N + 1) → Emb p K} (hI : Injective I) : ∃ C ∈ CompletedUnramifiedField p K, ‖C‖ * rootDisc p K = 1 ∧
    ∃ gen, IsFam (CompletedUnramifiedIntegers p K) gen ∧ ∀ (χ : Char p 𝒢) k, χ.Pos art k →
      gen χ - (C * gammaStar z U (χ.on art) k) • T.F z le_rfl (χ.on art) k I ∈ (T.G N le_rfl).cob U (χ.on art U.π) := by
  obtain ⟨v, v0, v1, hv⟩ := T.isMult.exists_psi z
  have hb := T.isMult.isBase hI v0 v1
  obtain ⟨gen, C, hg, hW, hC, H⟩ := T.isMult.exists_gen U hb hv art
  obtain ⟨a, ha⟩ := exists_change U z art hb (T.isBase_vec le_rfl hI)
  refine ⟨C, hW, hC, _, smul_mem (iwasawaFunctionRing₂.toC_mem_iwasawa a) hg, fun χ k hχ => ?_⟩
  convert sub_mem (Submodule.smul_mem _ (χ.toC a) (H χ k hχ.1 hχ.2))
    (Submodule.smul_mem _ (C * gammaStar z U (χ.on art) k) (ha χ k hχ.1 fun _ => hχ.2 _)) using 1
  simp only [F, Cover.F, T.isMult.per hv]
  module

end Tower
end ArtinSoluble.C.Rec
