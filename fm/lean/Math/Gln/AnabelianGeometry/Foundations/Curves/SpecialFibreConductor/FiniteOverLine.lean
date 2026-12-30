import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.SpecialFibreConductor.RiemannRochUniformizer
import Gln.AnabelianGeometry.Foundations.Curves.Curves.RiemannRoch.LargeDegree
import Gln.AnabelianGeometry.Foundations.Curves.ExactForms.LaurentExpansion
noncomputable section
open Classical IntermediateField Polynomial
namespace PadicSections.G.LocalCurveModels
open PadicSections.B
namespace ZeroSetFiniteness
section Q
variable {κ L : Type} [Field κ] [Field L] [Algebra κ L]
def pdiv (E : HDiv κ L) : HDiv κ L := E.mapRange (fun n => max (-n) 0) (by simp)
theorem pdiv_apply (E : HDiv κ L) (V : HPlace κ L) : pdiv E V = max (-(E V)) 0 := by
  unfold pdiv; exact Finsupp.mapRange_apply
theorem valuation_uniformizer_zpow_antitone {V : HPlace κ L} {s : L} (hs : IsUnif V s) {m n : ℤ} (h : m ≤ n) :
    V.1.valuation s ^ n ≤ V.1.valuation s ^ m :=
  zpow_le_zpow_right_of_le_one₀ (zero_lt_iff.2 (valuation_ne_zero_of_isUnif₄ hs)) hs.1.le h
theorem one_lt_valuation_uniformizer_zpow {V : HPlace κ L} {s : L} (hs : IsUnif V s) {k : ℤ} (hk : k < 0) : 1 < V.1.valuation s ^ k := by
  have h0 : V.1.valuation s ≠ 0 := valuation_ne_zero_of_isUnif₄ hs
  have h1 : 1 < V.1.valuation s ^ (-1 : ℤ) := by
    rw [zpow_neg_one]
    by_contra hle; push Not at hle
    have : V.1.valuation s * (V.1.valuation s)⁻¹ ≤ V.1.valuation s * 1 := mul_le_mul' (le_refl _) hle
    rw [mul_inv_cancel₀ h0, mul_one] at this
    exact absurd hs.1 (not_lt.2 this)
  exact lt_of_lt_of_le h1 (valuation_uniformizer_zpow_antitone hs (by omega))
theorem mem_riemannRochSpace_iff₇ {D : HDiv κ L} {f : L} :
    f ∈ LSp D ↔ ∀ V s, IsUnif V s → V.1.valuation f ≤ V.1.valuation s ^ (-(D V)) := by
  rw [mem_riemannRochSpace_iff_inL₃]; rfl
end Q
section P
variable {κ L : Type} [Field κ] [Field L] [Algebra κ L] [IsAlgClosed κ] (hF : IsFunField κ L)
include hF
theorem nf_pure {x : L} (hx : ∀ c : κ, x ≠ algebraMap κ L c) :
    ∃ (N : ℕ) (f : Fin N → L), (∀ s (W : HPlace κ L), x ∈ W.1 → f s ∈ W.1) ∧
      ∀ y : L, (∀ W : HPlace κ L, x ∈ W.1 → y ∈ W.1) → ∃ p : Fin N → Polynomial κ, y = ∑ s, aeval x (p s) * f s := by
  obtain ⟨g, hg⟩ := (PadicSections.V.CBaseT_base κ L hF).1
  have hdeg1 := (PadicSections.V.CBaseT_base κ L hF).2.2.2.2.2.1
  have hx0 : x ≠ 0 := by simpa using hx 0
  obtain ⟨E, hE⟩ := (PadicSections.V.CBaseT_base κ L hF).2.2.1 x hx0
  set Dx := pdiv E with hDx
  have hDnn : ∀ V, 0 ≤ Dx V := fun V => by rw [pdiv_apply]; exact le_max_right _ _
  have hreg : ∀ V : HPlace κ L, x ∈ V.1 → Dx V = 0 := by
    intro V hV
    obtain ⟨s, hs⟩ := unif_ex hF V
    have h1 := vle hV
    rw [hE V s hs] at h1
    have : 0 ≤ E V := by
      by_contra hlt; push Not at hlt; exact absurd h1 (not_le.2 (one_lt_valuation_uniformizer_zpow hs hlt))
    rw [pdiv_apply]; omega
  have hpole : ∀ V : HPlace κ L, x ∉ V.1 → 1 ≤ Dx V := by
    intro V hV
    obtain ⟨s, hs⟩ := unif_ex hF V
    have : E V < 0 := by
      by_contra hle; push Not at hle
      exact hV ((V.1.valuation_le_one_iff _).1 (by rw [hE V s hs]; exact valuation_uniformizer_zpow_le_one₂ hF hs hle))
    rw [pdiv_apply]; omega
  have hxle : ∀ V s, IsUnif V s → V.1.valuation x ≤ V.1.valuation s ^ (-(Dx V)) := by
    intro V s hs; rw [hE V s hs]; exact valuation_uniformizer_zpow_antitone hs (by rw [pdiv_apply]; omega)
  obtain ⟨P0, hP0⟩ := pole_ex hF hx
  have hd : 1 ≤ Dx.deg := by
    have hmem : P0 ∈ Dx.support := Finsupp.mem_support_iff.2 (by have := hpole P0 hP0; omega)
    unfold HDiv.deg Finsupp.sum
    calc (1 : ℤ) ≤ Dx P0 * (P0.deg : ℤ) := by rw [hdeg1]; simpa using hpole P0 hP0
      _ ≤ _ := Finset.single_le_sum (f := fun V => Dx V * (V.deg : ℤ))
          (fun V _ => by rw [hdeg1]; simpa using hDnn V) hmem
  set d := Dx.deg
  let LD : ℕ → Submodule κ L := fun k => LSp ((k : ℤ) • Dx)
  have hLD : ∀ k y, y ∈ LD k ↔ ∀ V s, IsUnif V s → V.1.valuation y ≤ V.1.valuation s ^ (-((k : ℤ) * Dx V)) := by
    intro k y; simp only [LD, mem_riemannRochSpace_iff₇, Finsupp.smul_apply, smul_eq_mul]
  have hfd : ∀ k, FiniteDimensional κ (LD k) := fun k => (hg.1 _).1
  have hdegk : ∀ k : ℕ, ((k : ℤ) • Dx).deg = k * d := fun k => by
    show (degHom κ L) ((k : ℤ) • Dx) = _; rw [map_zsmul, smul_eq_mul]; rfl
  have hdim : ∀ k : ℕ, 2 * g ≤ k → (Module.finrank κ (LD k) : ℤ) = k * d + 1 - g := by
    intro k hk
    have := PadicSections.K.riemann_roch_large_degree κ L hF g hg ((k : ℤ) • Dx) (by rw [hdegk]; nlinarith)
    rw [this, hdegk]
  let φ : L →ₗ[κ] L := LinearMap.mulLeft κ x
  have hφi : Function.Injective φ := fun a c h => mul_left_cancel₀ hx0 h
  have hmono : ∀ k, LD k ≤ LD (k + 1) := by
    intro k y hy
    rw [hLD] at hy ⊢
    intro V s hs
    exact le_trans (hy V s hs) (valuation_uniformizer_zpow_antitone hs (by have := hDnn V; push_cast; nlinarith))
  have hxL : ∀ k, (LD k).map φ ≤ LD (k + 1) := by
    rintro k _ ⟨z, hz, rfl⟩
    rw [SetLike.mem_coe, hLD] at hz
    rw [hLD]
    intro V s hs
    have h0 : V.1.valuation s ≠ 0 := valuation_ne_zero_of_isUnif₄ hs
    simp only [φ, LinearMap.mulLeft_apply, map_mul]
    calc V.1.valuation x * V.1.valuation z ≤ V.1.valuation s ^ (-(Dx V)) * V.1.valuation s ^ (-((k : ℤ) * Dx V)) :=
          mul_le_mul' (hxle V s hs) (hz V s hs)
      _ = _ := by rw [← zpow_add₀ h0]; congr 1; push_cast; ring
  have hint : ∀ k, LD (k + 1) ⊓ (LD (k + 1)).map φ ≤ (LD k).map φ := by
    rintro k y ⟨hy1, ⟨z, hz, rfl⟩⟩
    refine ⟨z, ?_, rfl⟩
    rw [SetLike.mem_coe, hLD] at hz ⊢
    rw [SetLike.mem_coe, hLD] at hy1
    intro V s hs
    by_cases hxV : x ∈ V.1
    · rw [hreg V hxV]; simpa [hreg V hxV] using hz V s hs
    · have h0 : V.1.valuation s ≠ 0 := valuation_ne_zero_of_isUnif₄ hs
      have hy := hy1 V s hs
      simp only [φ, LinearMap.mulLeft_apply, map_mul, hE V s hs] at hy
      have hEV : E V = -(Dx V) := by have := hpole V hxV; rw [pdiv_apply] at this ⊢; omega
      rw [hEV] at hy
      have hpos : 0 < V.1.valuation s ^ (-(Dx V)) := zero_lt_iff.2 (zpow_ne_zero _ h0)
      have e : V.1.valuation s ^ (-(((k + 1 : ℕ) : ℤ) * Dx V)) = V.1.valuation s ^ (-(Dx V)) * V.1.valuation s ^ (-((k : ℤ) * Dx V)) := by
        rw [← zpow_add₀ h0]; congr 1; push_cast; ring
      rw [e] at hy
      have ha0 : V.1.valuation s ^ (-(Dx V)) ≠ 0 := zpow_ne_zero _ h0
      calc V.1.valuation z = (V.1.valuation s ^ (-(Dx V)))⁻¹ * (V.1.valuation s ^ (-(Dx V)) * V.1.valuation z) := by
            rw [inv_mul_cancel_left₀ ha0]
        _ ≤ (V.1.valuation s ^ (-(Dx V)))⁻¹ * (V.1.valuation s ^ (-(Dx V)) * V.1.valuation s ^ (-((k : ℤ) * Dx V))) :=
            mul_le_mul' (le_refl _) hy
        _ = _ := inv_mul_cancel_left₀ ha0 _
  have hstep : ∀ k : ℕ, 2 * g ≤ k → LD (k + 2) = LD (k + 1) ⊔ (LD (k + 1)).map φ := by
    intro k hk
    have := hfd (k + 1); have := hfd k
    have hmapdim : ∀ j, Module.finrank κ ((LD j).map φ) = Module.finrank κ (LD j) := fun j =>
      (LinearEquiv.finrank_eq (Submodule.equivMapOfInjective φ hφi (LD j))).symm
    have hinter : LD (k + 1) ⊓ (LD (k + 1)).map φ = (LD k).map φ :=
      le_antisymm (hint k) (le_inf (hxL k) (Submodule.map_mono (hmono k)))
    have hsum := Submodule.finrank_sup_add_finrank_inf_eq (LD (k + 1)) ((LD (k + 1)).map φ)
    rw [hinter, hmapdim, hmapdim] at hsum
    have h1 := hdim (k + 1) (by omega)
    have h2 := hdim k hk
    have h3 := hdim (k + 2) (by omega)
    refine (Submodule.eq_of_le_of_finrank_eq (sup_le (le_trans (hmono (k + 1)) (le_refl _)) (hxL (k + 1))) ?_).symm
    have : (Module.finrank κ ↥(LD (k + 1) ⊔ Submodule.map φ (LD (k + 1))) : ℤ) = Module.finrank κ (LD (k + 2)) := by
      have hs' : (Module.finrank κ ↥(LD (k + 1) ⊔ Submodule.map φ (LD (k + 1))) : ℤ) + Module.finrank κ (LD k) =
          Module.finrank κ (LD (k + 1)) + Module.finrank κ (LD (k + 1)) := by exact_mod_cast hsum
      rw [h3]; rw [h1, h2] at hs'; push_cast at hs' ⊢; linarith
    exact_mod_cast this
  set n0 := 2 * g + 1 with hn0
  have := hfd n0
  let B := Module.finBasis κ (LD n0)
  refine ⟨Module.finrank κ (LD n0), fun s => (B s : L), ?_, ?_⟩
  · intro s W hW
    have hm := (hLD n0 _).1 (B s).2
    obtain ⟨t, ht⟩ := unif_ex hF W
    apply (W.1.valuation_le_one_iff _).1
    simpa [hreg W hW] using hm W t ht
  ·
    have hrep0 : ∀ y ∈ LD n0, ∃ p : Fin (Module.finrank κ (LD n0)) → Polynomial κ, y = ∑ s, aeval x (p s) * (B s : L) := by
      intro y hy
      refine ⟨fun s => C (B.repr ⟨y, hy⟩ s), ?_⟩
      have h := congrArg Subtype.val (B.sum_repr ⟨y, hy⟩)
      simp only [Submodule.coe_sum, Submodule.coe_smul] at h
      conv_lhs => rw [← h]
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [aeval_C, Algebra.smul_def]
    have hadd : ∀ j k, LD k ≤ LD (k + j) := by
      intro j
      induction j with
      | zero => intro k; exact le_refl _
      | succ j ih => intro k; exact le_trans (ih k) (hmono _)
    have hle : ∀ k, k ≤ n0 → LD k ≤ LD n0 := by
      intro k hk
      have := hadd (n0 - k) k
      rwa [Nat.add_sub_cancel' hk] at this
    have hall : ∀ k, ∀ y ∈ LD k, ∃ p : Fin (Module.finrank κ (LD n0)) → Polynomial κ, y = ∑ s, aeval x (p s) * (B s : L) := by
      intro k
      induction k using Nat.strong_induction_on with
      | _ k ih =>
        intro y hy
        by_cases hk : k ≤ n0
        · exact hrep0 y (hle k hk hy)
        · obtain ⟨j, rfl⟩ : ∃ j, k = j + 2 := ⟨k - 2, by omega⟩
          rw [hstep j (by omega), Submodule.mem_sup] at hy
          obtain ⟨y1, hy1, y2, ⟨z, hz, rfl⟩, rfl⟩ := hy
          obtain ⟨p1, hp1⟩ := ih (j + 1) (by omega) y1 hy1
          obtain ⟨p2, hp2⟩ := ih (j + 1) (by omega) z hz
          refine ⟨fun s => p1 s + X * p2 s, ?_⟩
          simp only [φ, LinearMap.mulLeft_apply, hp1, hp2, Finset.mul_sum, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun s _ => ?_
          rw [map_add, map_mul, aeval_X]; ring
    intro y hy
    by_cases hy0 : y = 0
    · exact ⟨0, by simp [hy0]⟩
    obtain ⟨Ey, hEy⟩ := (PadicSections.V.CBaseT_base κ L hF).2.2.1 y hy0
    refine hall (Dx.support.sup fun V => (-(Ey V)).toNat) y ((hLD _ _).2 fun V s hs => ?_)
    by_cases hxV : x ∈ V.1
    · rw [hreg V hxV]; simpa using vle (hy V hxV)
    · have h1 := hpole V hxV
      have hmem : V ∈ Dx.support := Finsupp.mem_support_iff.2 (by omega)
      have hk : (-(Ey V)).toNat ≤ Dx.support.sup fun V => (-(Ey V)).toNat := Finset.le_sup (f := fun V => (-(Ey V)).toNat) hmem
      rw [hEy V s hs]
      apply valuation_uniformizer_zpow_antitone hs
      have : ((Dx.support.sup fun V => (-(Ey V)).toNat : ℕ) : ℤ) ≥ -(Ey V) := by
        have := Int.self_le_toNat (-(Ey V)); omega
      nlinarith
end P
end ZeroSetFiniteness
theorem componentsFiniteOverLine_holds : ComponentsFiniteOverLine := by
  intro l _ Ω κ F _ _ _ _ b M u hu i
  have := ZeroSetFiniteness.residueField_isAlgClosed_of_constants b
  exact ZeroSetFiniteness.nf_pure (M.rd i).1 fun c h => ZeroSetFiniteness.aeval_red_ne_zero M hu i (X_sub_C_ne_zero c)
    (by rw [map_sub, aeval_X, aeval_C, h, sub_self])
end PadicSections.G.LocalCurveModels
