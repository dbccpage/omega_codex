import Mathlib
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.SymmetricEigenSections.SimilarTranslates

namespace PadicSections.G.Uniqueness₄

open PadicSections.G.ThetaVarieties PadicSections.G.ZarhinThetaJacobians PadicSections.G.Lemmas₅

def Core : Prop :=
  ∀ (p : ℕ) (K k Ω : Type) [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
    [IsScalarTower K k Ω], p.Prime → IsUniversalDomain p K k Ω → ∀ (h : ℕ) (T : ThetaVarietyData K Ω), T.IsThetaVariety p k h →
  ∀ (l m : ℕ) (W : AddSubgroup T.M), l.Prime → l ≠ p → 1 ≤ m → IsStableMaximalIsotropic T (l ^ (2 * m)) W →
  ∀ (A : T.M) (g f' : T.M → Ω), T.IsFixedOverSubfield (k0 K k Ω) A →
    g ∈ T.Sec (k0 K k Ω) (l ^ (2 * m)) (l ^ (2 * m) • A) →
    f' ∈ T.Sec (k0 K k Ω) (l ^ (2 * m)) (l ^ (2 * m) • A) → g ≠ 0 → f' ≠ 0 →
    (∀ w ∈ W, ∃ a : Ω, T.Tr (l ^ (2 * m)) w g = a • g) →
    (∀ w ∈ W, ∃ a : Ω, T.Tr (l ^ (2 * m)) w f' = a • f') →
    ∃ b ∈ T.TorsionPreimageSubgroup (l ^ (2 * m)), ∃ c : Ω, f' = c • T.Tr (l ^ (2 * m)) b g

section
variable {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] {T : ThetaVarietyData K Ω}

theorem chix_add_right (y X d : T.M) : T.χx y (X + d) = T.χx y X * T.χx y d := by
  unfold ThetaVarietyData.χx
  split_ifs with hy
  · simp [ThetaVarietyData.χv, map_add, toMul_add]
  · simp

theorem sim_congr {f g f2 g2 : T.M → Ω} (h : Sim f g) (e1 : f = f2) (e2 : g = g2) : Sim f2 g2 := by
  subst e1; subst e2; exact h

theorem chix_eq_coe_toMul_chi {y : T.M} (hy : y ∈ T.Λ) (X : T.M) :
    T.χx y X = ((Additive.toMul (T.χ ⟨y, hy⟩ X) : Ωˣ) : Ω) := by
  simp [ThetaVarietyData.χx, ThetaVarietyData.χv, hy]

end

theorem c2_of (hS0c : S0c) (hS1 : S1) (hS2 : S2) (hCore : Core) : PadicSections.G.Statements₈.C2 := by
  intro p K k Ω _ _ _ _ _ _ _ hp hU h T hT l m W β f hl hlp hm hSy hMi β' f' hSy'
  have hC1 := PadicSections.G.SimilarTranslates.c1_of hS1 hS2 p K k Ω hp hU h T hT l m W β f hl hlp hm hSy hMi
  obtain ⟨hβ, hβl, hf, hf0, heig, hsym⟩ := hSy
  obtain ⟨hβ', hβl', hf', hf0', heig', hsym'⟩ := hSy'
  have hν2 : 2 ≤ l ^ (2 * m) := two_le_pow hl hm
  have hL : IsAlgClosedFiniteTrdeg (k0 K k Ω) := (c0_of p K k Ω hp hU).1
  set ν := l ^ (2 * m) with hνdef
  set d := β' - β with hd
  have hdF : T.IsFixedOverSubfield (k0 K k Ω) d := galoisFixed_sub _ hβ' hβ
  have hg : (fun X => f (X + d)) ∈ T.Sec (k0 K k Ω) ν (ν • β') := by
    have := ((hS0c p K k Ω hp hU h T hT (k0 K k Ω) hL).1 ν (ν • β) d f hν2 (galoisFixed_nsmul₂ _ hβ _) hdF hf).1
    have e : ν • β + ν • d = ν • β' := by rw [hd, smul_sub]; abel
    rwa [e] at this
  have hg0 : (fun X => f (X + d)) ≠ 0 := by
    intro h0
    apply hf0
    funext Y
    have := congrFun h0 (Y - d)
    simpa using this
  have hgeig : ∀ w ∈ W, ∃ a : Ω, T.Tr ν w (fun X => f (X + d)) = a • fun X => f (X + d) := by
    intro w hw
    obtain ⟨a, ha⟩ := heig w hw
    refine ⟨a * T.χx (ν • w) d, funext fun X => ?_⟩
    have hX := congrFun ha (X + d)
    simp only [ThetaVarietyData.Tr, Pi.smul_apply, smul_eq_mul] at hX ⊢
    rw [chix_add_right] at hX
    have h1 := chix_ne_zero₂ (T := T) (ν • w) X
    have h2 := chix_ne_zero₂ (T := T) (ν • w) d
    rw [div_eq_iff (mul_ne_zero h1 h2)] at hX
    rw [div_eq_iff h1, show X + w + d = X + d + w by abel, hX]
    ring
  obtain ⟨b, hb, c, hc⟩ := hCore p K k Ω hp hU h T hT l m W hl hlp hm hMi β' _ f' hβ' hg hf' hg0 hf0'
    hgeig heig'
  have hc0 : c ≠ 0 := by
    rintro rfl
    apply hf0'
    rw [hc, zero_smul]
  have hbΛ : ν • b ∈ T.Λ := hb
  set t := d + b with ht
  have hS : Sim (fun X => f (X + t)) f' := by
    refine ⟨Units.mk0 c hc0, -T.χ ⟨ν • b, hbΛ⟩, fun X => ?_⟩
    rw [hc]
    simp only [Pi.smul_apply, smul_eq_mul, ThetaVarietyData.Tr, AddMonoidHom.neg_apply, toMul_neg,
      Units.val_inv_eq_inv_val, Units.val_mk0]
    rw [chix_eq_coe_toMul_chi hbΛ X, ht, show X + (d + b) = X + b + d by abel]
    field_simp
  refine ⟨t, ?_, ?_, hS⟩
  ·
    have s1 : Sim (fun X => f (X + t)) (fun X => f (-X + t)) := by
      have a1 := sim_trans hS hsym'
      have a2 := sim_symm (sim_neg hS)
      exact sim_trans a1 (sim_congr a2 rfl (by funext X; simp))
    have s2 : Sim (fun X => f (-X + t)) (fun X => f (X - t)) := by
      have a3 := sim_symm (sim_add hsym (-t))
      exact sim_congr a3 (by funext X; congr 1; abel) (by funext X; simp [sub_eq_add_neg])
    have s3 := sim_add (sim_trans s1 s2) t
    have s4 : Sim (fun X => f (X + 2 • t)) f :=
      sim_congr s3 (by funext X; congr 1; rw [two_nsmul]; abel) (by funext X; congr 1; abel)
    exact (hC1 (2 • t)).1 (sim_symm s4)
  · show (l * ν) • t ∈ T.Λ
    have e : (l * ν) • t = (l * ν) • β' - (l * ν) • β + l • (ν • b) := by
      rw [ht, hd, smul_add, smul_sub, mul_nsmul', mul_nsmul', mul_nsmul']
    rw [e]
    refine T.Λ.add_mem (T.Λ.sub_mem hβl' hβl) ?_
    exact T.Λ.nsmul_mem hbΛ l

end PadicSections.G.Uniqueness₄
