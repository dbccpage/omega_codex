import Gln.AnabelianGeometry.Foundations.FinitenessOfRationalPoints.RankThreeCocycle.TwistedCocycleSymbols

namespace PadicSections
namespace B
namespace DigitInduction

open BracketStrictness

theorem coprime_pow {p : ℕ} [Fact p.Prime] (n : ℕ) (b : ℤ) (hb : ¬ (p : ℤ) ∣ b) :
    IsCoprime ((p : ℤ) ^ n) b := by
  have hp : Prime (p : ℤ) := Nat.prime_iff_prime_int.1 (Fact.out)
  exact ((Irreducible.coprime_iff_not_dvd hp.irreducible).2 hb).pow_left

theorem vec_apply_x {p w₁ : ℕ} (Λ : WeightedWordData p w₁) (u : Fin 3 → ℤ) (k : Fin 3) :
    vec Λ.x u [Λ.x k] = u k := by
  classical
  simp only [vec, Finsupp.finsetSum_apply, Finsupp.single_apply, List.cons.injEq, and_true,
    Λ.x_inj.eq_iff]
  simp

theorem vec_P {p w₁ : ℕ} (Λ : WeightedWordData p w₁) (u : Fin 3 → ℤ) : vec Λ.x u ∈ Λ.P :=
  AddSubgroup.sum_mem _ fun k _ => Λ.P_T _ _

theorem wt_le {p w₁ : ℕ} (Λ : WeightedWordData p w₁) (wmax : ℕ) (hw : ∀ e, Λ.wt e ≤ wmax) : w₁ ≤ wmax := by
  have := hw (Λ.x 0); rw [Λ.x_wt] at this; exact this

theorem wordWeight_single_x {p w₁ : ℕ} (Λ : WeightedWordData p w₁) (k : Fin 3) : wordWeight Λ.wt [Λ.x k] = w₁ := by
  simp [wordWeight, Λ.x_wt]

section Test
variable {p : ℕ} [Fact p.Prime] {w₁ r v j i i₁ wmax : ℕ} {Λ : WeightedWordData p w₁} {F : Type} [Group F]
  {Φ : WordSymbolFiltration Λ r F} {δ : WordDerivationPair Λ r} {G : Type} [Group G] {α : G →* MulAut F}

theorem test (hsm : PrimePowSmulWeightShift) (had : BracketRaisesWeight) (hst : BracketWeightStrict) (hn : RankThreeNumericalBounds p w₁ r v j i i₁)
    (hwm : ∀ e, Λ.wt e ≤ wmax) (s : PencilAction Φ δ v j G α) (c : G → F) (N k d : ℕ)
    (hN : v + r + wmax ≤ N) (hk : k < r - i) (hd : 2 ≤ d) (hF : IsCocycleNormalForm Φ s i N k c)
    (hH : ∀ g, HighIn p Λ.wt (d + 1) (N + k + 1) (Φ.sg N (c g))) (g : G) (hg : s.Test g) :
    ∃ f' ∈ Φ.S (N - v + k),
      (∀ e, 2 ≤ e → prj e (Φ.sg N (c g) - δ.D v j (s.u g) (s.a g) (Φ.sg (N - v) f')) ∈
        Fil p Λ.wt (N + k + 1)) ∧
      (∀ e, d ≤ e → prj e (Φ.sg (N - v) f') ∈ Fil p Λ.wt (N - v + k + 1)) := by
  have hv := hn.hv
  have hnw := hn.hw
  have hni := hn.hi
  have hw1 := wt_le Λ wmax hwm
  obtain ⟨μ, f, hfS, hμ, hform⟩ := hF.2.1 g hg
  obtain ⟨k0, hk0⟩ := hg.1
  set m := N - v with hm
  clear_value m
  have hmv : m + v = N := by omega
  have hmw : w₁ ≤ m := by omega
  set u := s.u g with hu
  set a := s.a g with ha
  set h := Φ.sg m f + μ • vec Λ.x u with hh
  have hhP : h ∈ Λ.P :=
    AddSubgroup.add_mem _ (Φ.symbol_mem_P m hmw f hfS) (AddSubgroup.zsmul_mem _ (vec_P Λ u) μ)
  have hhF : h ∈ Fil p Λ.wt (m - i) := by
    refine AddSubgroup.add_mem _ (fil_anti (by omega) (Φ.auxElement_mem m hmw f hfS)) ?_
    exact vec_fil _ _ _ (by rw [show m - i - w₁ = m - w₁ - i by omega]; exact hμ)
  obtain ⟨A, B, hAB⟩ := coprime_pow (p := p) N (u k0) hk0
  set lam := h [Λ.x k0] * B with hlam
  set h' := h - lam • vec Λ.x u with hh'
  have hx' : h' [Λ.x k0] = h [Λ.x k0] * A * (p : ℤ) ^ N := by
    rw [hh', Finsupp.sub_apply, Finsupp.smul_apply, vec_apply_x, smul_eq_mul, hlam]
    linear_combination (-(h [Λ.x k0])) * hAB
  have hh'P : h' ∈ Λ.P := AddSubgroup.sub_mem _ hhP (AddSubgroup.zsmul_mem _ (vec_P Λ u) lam)
  have hh'F : h' ∈ Fil p Λ.wt (m - i) := by
    refine AddSubgroup.sub_mem _ hhF (vec_fil _ _ _ ?_)
    have := hhF [Λ.x k0]
    rw [wordWeight_single_x] at this
    exact dvd_mul_of_dvd_left this _
  have hDe : ∀ e, 2 ≤ e → prj e (δ.D v j u a h') = prj e (δ.D v j u a h) := by
    intro e he
    obtain ⟨e', rfl⟩ : ∃ e', e = e' + 1 := ⟨e - 1, by omega⟩
    rw [hh', D_sub, prj_sub, prj_D_vec δ v j u a e' (by omega), sub_zero]
  have hdiff : ∀ e, prj e (Φ.sg N (c g) - δ.D v j u a h) ∈ Fil p Λ.wt (N + k + 1) :=
    fun e => prj_fil e (fil_anti (by omega) hform)
  have hDh : ∀ e, 2 ≤ e → prj e (δ.D v j u a h) ∈ Fil p Λ.wt (N + k) := by
    intro e he
    have := AddSubgroup.sub_mem _ (hF.2.2 g e he) (fil_anti (by omega) (hdiff e))
    rwa [← prj_sub, sub_sub_cancel] at this
  have hDh1 : ∀ e, d + 1 ≤ e → prj e (δ.D v j u a h) ∈ Fil p Λ.wt (N + k + 1) := by
    intro e he
    have := AddSubgroup.sub_mem _ (hH g e he) (hdiff e)
    rwa [← prj_sub, sub_sub_cancel] at this
  have hh'k : h' ∈ Fil p Λ.wt (m + k) := by
    refine raise_to hsm hst δ v j hv u a k0 hk0 (m - i) (m + k) (by omega) h' hh'P hh'F ?_ ?_
    · rw [hx']; exact dvd_mul_of_dvd_right (pow_dvd_pow (p : ℤ) (show m + k - w₁ ≤ N by omega)) _
    · intro e he; rw [hDe e he, show m + k + v = N + k by omega]; exact hDh e he
  have hh'top : ∀ e, d ≤ e → prj e h' ∈ Fil p Λ.wt (m + k + 1) := by
    refine desc hsm hst δ v j hv u a k0 hk0 (m + k) d (by omega) h' hh'P hh'k ?_ ?_
    · rw [hx']; exact dvd_mul_of_dvd_right (pow_dvd_pow (p : ℤ) (show m + k + 1 - w₁ ≤ N by omega)) _
    · intro e he
      rw [hDe e (by omega), show m + k + v + 1 = N + k + 1 by omega]; exact hDh1 e he
  have hml : (p : ℤ) ^ (m - w₁) ∣ μ - lam := by
    have h1 : h' - Φ.sg m f = (μ - lam) • vec Λ.x u := by
      rw [hh', hh, sub_smul]; abel
    have h2 : h' - Φ.sg m f ∈ Fil p Λ.wt m :=
      AddSubgroup.sub_mem _ (fil_anti (by omega) hh'k) (Φ.auxElement_mem m hmw f hfS)
    rw [h1] at h2
    have h3 := h2 [Λ.x k0]
    rw [Finsupp.smul_apply, vec_apply_x, smul_eq_mul, wordWeight_single_x] at h3
    exact (coprime_pow (m - w₁) (u k0) hk0).dvd_of_dvd_mul_right h3
  obtain ⟨f₁, hf₁S, hf₁⟩ := Φ.pow u m hmw (μ - lam) hml
  have hf'S : f * f₁ ∈ Φ.S m := Subgroup.mul_mem _ hfS hf₁S
  have hclose : Φ.sg m (f * f₁) - h' ∈ Fil p Λ.wt (m + r) := by
    have e1 := Φ.symbolMul m hmw f hfS f₁ hf₁S
    have := AddSubgroup.add_mem _ e1 hf₁
    convert this using 1
    rw [hh', hh, sub_smul]; abel
  have hf'k : f * f₁ ∈ Φ.S (m + k) := by
    refine (Φ.auxiliary_compat m (m + k) hmw (by omega) (by omega) _ hf'S).1 ?_
    have := AddSubgroup.add_mem _ (fil_anti (by omega) hclose) hh'k
    rwa [sub_add_cancel] at this
  refine ⟨f * f₁, hf'k, ?_, ?_⟩
  · intro e he
    have t1 := hdiff e
    have t2 : prj e (δ.D v j u a h - δ.D v j u a h') = 0 := by
      rw [prj_sub, hDe e he, sub_self]
    have t3 : prj e (δ.D v j u a h' - δ.D v j u a (Φ.sg m (f * f₁))) ∈ Fil p Λ.wt (N + k + 1) := by
      rw [← D_sub]
      refine prj_fil e (fil_anti (by omega) (D_fil hsm had δ v j hv u a (m + r) _ ?_))
      have := AddSubgroup.neg_mem _ hclose
      rwa [neg_sub] at this
    have := AddSubgroup.add_mem _ (AddSubgroup.add_mem _ t1 (t2 ▸ AddSubgroup.zero_mem _)) t3
    rw [← prj_add, ← prj_add] at this
    convert this using 2
    abel
  · intro e he
    have := AddSubgroup.add_mem _ (prj_fil e (fil_anti (by omega) hclose)) (hh'top e he)
    rwa [← prj_add, sub_add_cancel] at this

end Test

end DigitInduction
end B
end PadicSections
