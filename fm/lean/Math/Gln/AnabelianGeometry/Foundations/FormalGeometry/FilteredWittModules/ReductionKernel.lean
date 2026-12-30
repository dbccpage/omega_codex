import Gln.AnabelianGeometry.Foundations.FormalGeometry.FilteredWittModules.StablePart
import Gln.AnabelianGeometry.Foundations.FormalGeometry.FilteredWittModules.FiltrationBounds

noncomputable section

namespace PadicSections
namespace G
namespace ReductionKernel₂

open TruncatedWittModel HzMdG PsiSemilinearData WordOperators FiltrationBounds StablePart₂

variable {W : Type} [CommRing W] {p : W} {ι : Type} [Fintype ι] {q : ℕ} [NeZero q]

theorem ps_smul (G : Geo W p ι q) (hA : G.IsGeometricModel) (κ : ℕ) (c : PowerQuotientRing W p (κ + 1)) (x : G.A (κ + 1)) :
    G.Ps κ (c • x) = TruncatedWittModel.red W p κ c • G.Ps κ x := by
  have hA' := hA
  obtain ⟨-, -, -, -, h5, -⟩ := hA
  rw [ps_eq G hA', ps_eq G hA', Algebra.smul_def, map_mul, h5, ← Algebra.smul_def]
  exact (psiL G hA' κ).map_smul _ _

theorem red_mk_pow_eq_zero (κ : ℕ) :
    TruncatedWittModel.red W p κ (Ideal.Quotient.mk (Ideal.span {p ^ (κ + 1)}) (p ^ κ)) = 0 := by
  unfold TruncatedWittModel.red
  rw [Ideal.Quotient.factor_mk]
  exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self _)

theorem exists_eq_prime_pow_smul_mem_stable (G : Geo W p ι q) (hq : 2 ≤ q) (hart : ∀ κ, IsArtinianRing (PowerQuotientRing W p κ)) (hA : G.IsGeometricModel)
    (κ : ℕ) (u : List (ι → Fin q)) (hu : u ≠ []) :
    Set.MapsTo (G.Ps κ) (StabOn (tw G (κ + 1) u) (G.F (κ + 1) (G.N (κ + 1))) : Set (G.A (κ + 1)))
      (StabOn (tw G κ u) (G.F κ (G.N κ)) : Set (G.A κ)) ∧
    Set.SurjOn (G.Ps κ) (StabOn (tw G (κ + 1) u) (G.F (κ + 1) (G.N (κ + 1))) : Set (G.A (κ + 1)))
      (StabOn (tw G κ u) (G.F κ (G.N κ)) : Set (G.A κ)) ∧
    ∀ x ∈ StabOn (tw G (κ + 1) u) (G.F (κ + 1) (G.N (κ + 1))), G.Ps κ x = 0 ↔
      ∃ y ∈ StabOn (tw G (κ + 1) u) (G.F (κ + 1) (G.N (κ + 1))),
        x = (Ideal.Quotient.mk (Ideal.span {p ^ (κ + 1)}) (p ^ κ) : PowerQuotientRing W p (κ + 1)) • y := by
  have hA' := hA
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, h13, h14, h15, -, h17, -⟩ := hA
  have := hart κ
  have := hart (κ + 1)
  have hfin : ∀ k m, Module.Finite (PowerQuotientRing W p k) (G.F k m) := fun k m => (h13 k m).2.1
  obtain ⟨u0, d, rfl⟩ : ∃ u0 d, u = u0 ++ [d] :=
    ⟨u.dropLast, u.getLast hu, (List.dropLast_append_getLast hu).symm⟩
  set f := psiL G hA' κ with hfdef
  set g := LinearMap.mulLeft (PowerQuotientRing W p κ) (hp G κ d) * tw G κ u0 with hgdef
  have hT : tw G κ (u0 ++ [d]) = f * g := by
    rw [tw_concat, T_eq G hA', hgdef, mul_assoc]
  have hR : ∀ x, G.red κ (tw G (κ + 1) (u0 ++ [d]) x) = (g * f) (G.red κ x) := by
    intro x; rw [red_tw G hA']; rfl
  have hPs : ∀ x, G.Ps κ x = f (G.red κ x) := fun x => ps_eq G hA' κ x
  obtain ⟨C, hC⟩ := h17 κ
  obtain ⟨c, hc⟩ := hp_good G hA' κ d
  set b := G.N κ + G.N (κ + 1) + c + 2 * C with hb
  have hf : ∀ x ∈ G.F κ (b + c), f x ∈ G.F κ b := by
    intro x hx
    have h1 := hC (b + c) x hx
    have h2 : (b + c) / q ≤ (b + c) / 2 := Nat.div_le_div_left hq (by norm_num)
    exact fmono G hA' κ (by omega) h1
  have hg : ∀ x ∈ G.F κ b, g x ∈ G.F κ (b + c) := by
    intro x hx
    exact hc b _ (tw_pres G hA' κ b (by omega) u0 x hx)
  have SW := swapOn f g (G.F κ (b + c)) (G.F κ b) hf hg
  have hS : StabOn (tw G κ (u0 ++ [d])) (G.F κ (G.N κ)) = StabOn (f * g) (G.F κ b) := by
    rw [← hT]
    refine indep _ _ _ (b - G.N κ) (fmono G hA' κ (by omega)) ?_
    rintro _ ⟨x, hx, rfl⟩
    exact tw_pow G hA' κ _ hu (b - G.N κ) x (by rwa [Nat.add_sub_cancel' (by omega)])
  have hS' : StabOn (tw G (κ + 1) (u0 ++ [d])) (G.F (κ + 1) (G.N (κ + 1))) =
      StabOn (tw G (κ + 1) (u0 ++ [d])) (G.F (κ + 1) (b + c)) := by
    refine indep _ _ _ (b + c - G.N (κ + 1)) (fmono G hA' (κ + 1) (by omega)) ?_
    rintro _ ⟨x, hx, rfl⟩
    exact tw_pow G hA' (κ + 1) _ hu _ x (by rwa [Nat.add_sub_cancel' (by omega)])
  have hin : ∀ x ∈ G.F (κ + 1) (b + c), G.red κ x ∈ G.F κ (b + c) := by
    intro x hx
    have : G.red κ x ∈ (G.F κ (b + c)).toAddSubgroup := by
      rw [← h14 κ (b + c)]; exact ⟨x, hx, rfl⟩
    exact this
  have hon : ∀ y ∈ G.F κ (b + c), ∃ x ∈ G.F (κ + 1) (b + c), G.red κ x = y := by
    intro y hy
    have : y ∈ (G.F κ (b + c)).toAddSubgroup := hy
    rw [← h14 κ (b + c)] at this
    obtain ⟨x, hx, hxy⟩ := this
    exact ⟨x, hx, hxy⟩
  have IM := image (tw G (κ + 1) (u0 ++ [d])) (G.F (κ + 1) (b + c))
    (fun x hx => tw_pres G hA' (κ + 1) (b + c) (by omega) _ x hx)
    (g * f) (G.F κ (b + c)) (G.red κ) hR hin hon
  rw [hS, hS']
  refine ⟨?_, ?_, ?_⟩
  · intro x hx
    rw [SetLike.mem_coe, hPs]
    exact SW.1 _ (IM.1 x hx)
  · intro y hy
    obtain ⟨z, hz, rfl⟩ := SW.2.1 y hy
    obtain ⟨x, hx, rfl⟩ := IM.2 z hz
    exact ⟨x, hx, hPs x⟩
  · intro x hx
    constructor
    · intro h0
      rw [hPs] at h0
      have hr : G.red κ x = 0 := SW.2.2 _ (IM.1 x hx) h0
      have hxF := stabOn_le _ _ hx
      obtain ⟨b', hb', hxb⟩ := h15 κ (b + c) x hxF hr
      rw [← Algebra.smul_def] at hxb
      exact kern _ _ (fun x hx => tw_pres G hA' (κ + 1) (b + c) (by omega) _ x hx) _ x b' hx hb' hxb
    · rintro ⟨y, -, rfl⟩
      rw [ps_smul G hA', red_mk_pow_eq_zero, zero_smul]

end ReductionKernel₂
end G
end PadicSections
