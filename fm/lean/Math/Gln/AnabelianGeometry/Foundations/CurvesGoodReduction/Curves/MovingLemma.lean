import Mathlib
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.CurveStatements.BasicProperties
import Gln.AnabelianGeometry.Foundations.Curves.Curves.HyperellipticRiemannRoch.Spaces

universe u

namespace PadicSections
namespace V

open B

section Lemmas

variable {k F : Type u} [Field k] [Field F] [Algebra k F]

theorem riemannRochSpace_eq_riemannRochSubspace₂ (D : HDiv k F) : LSp D = PadicSections.K.RiemannRochSubspace₂.RiemannRochSpace₃ D :=
  Submodule.span_eq (PadicSections.K.RiemannRochSubspace₂.RiemannRochSpace₃ D)

theorem CPMove_mem (D : HDiv k F) (f : F) : f ∈ LSp D ↔ InL D f := by
  rw [riemannRochSpace_eq_riemannRochSubspace₂]; rfl

theorem CPMove_mul_mem {B Y : HDiv k F} {f h : F} (hf : InL B f) (hh : InL Y h) :
    InL (Y + B) (f * h) := by
  intro V t ht
  rw [map_mul, Finsupp.add_apply, neg_add, zpow_add₀ (Voc_unif_ne_zero V ht), mul_comm]
  exact mul_le_mul' (hh V t ht) (hf V t ht)

noncomputable def CPMove_mulMap {B : HDiv k F} (f : F) (hf : InL B f) (Y : HDiv k F) :
    LSp Y →ₗ[k] LSp (Y + B) where
  toFun h := ⟨f * h, (CPMove_mem _ _).2 (CPMove_mul_mem hf ((CPMove_mem _ _).1 h.2))⟩
  map_add' a b := by ext; simp [mul_add]
  map_smul' c a := by ext; simp

theorem CPMove_le {g : ℤ} (hg : IsGenus k F g) {B Y Z : HDiv k F} {f : F} (hf : InL B f)
    (hf0 : f ≠ 0) (hZ : Y + B = Z) :
    Module.finrank k (LSp Y) ≤ Module.finrank k (LSp Z) := by
  subst hZ
  have := (hg.1 (Y + B)).1
  refine LinearMap.finrank_le_finrank_of_injective (f := CPMove_mulMap f hf Y) ?_
  intro a b hab
  have h := congrArg Subtype.val hab
  simp only [CPMove_mulMap, LinearMap.coe_mk, AddHom.coe_mk] at h
  exact Subtype.ext (mul_left_cancel₀ hf0 h)

theorem CPMove_deg_add (D E : HDiv k F) : HDiv.deg (D + E) = HDiv.deg D + HDiv.deg E := by
  unfold HDiv.deg
  exact Finsupp.sum_add_index' (fun _ => zero_mul _) (fun _ _ _ => add_mul _ _ _)

theorem CPMove_deg_sub (D E : HDiv k F) : HDiv.deg (D - E) = HDiv.deg D - HDiv.deg E := by
  have := CPMove_deg_add (D - E) E
  rw [sub_add_cancel] at this
  omega

theorem CPMove_deg_single (V : HPlace k F) (n : ℤ) :
    HDiv.deg (Finsupp.single V n) = n * (V.deg : ℤ) := by
  unfold HDiv.deg
  exact Finsupp.sum_single_index (zero_mul _)

theorem CPMove_deg_zero : HDiv.deg (0 : HDiv k F) = 0 := by
  unfold HDiv.deg; simp

theorem CPMove_vanish {g : ℕ} (hg : IsGenus k F g) {K : HDiv k F}
    (hK : ∀ D : HDiv k F, (Module.finrank k (LSp D) : ℤ) - Module.finrank k (LSp (K - D)) =
      HDiv.deg D + 1 - g)
    {B : HDiv k F} (hB : HDiv.deg B < 0) {f : F} (hf : InL B f) : f = 0 := by
  by_contra hf0
  have h1 := CPMove_le hg hf hf0 (zero_add B)
  have h2 := CPMove_le hg hf hf0 (sub_add_cancel K B)
  have h3 := hK B
  have h4 := hK 0
  rw [sub_zero, CPMove_deg_zero] at h4
  omega

end Lemmas

end V
end PadicSections

namespace PadicSections
namespace V

open B

theorem CPMove_gen : MovingLemmaOfRiemannRoch.{u} := by
  classical
  intro hBase hRR k F _ _ _ _ hFF D S
  obtain ⟨⟨g, hg⟩, -, hDiv, -, hInf, hDeg1, -⟩ := hBase k F hFF
  obtain ⟨K, hK⟩ := hRR k F hFF g hg
  rcases S.eq_empty_or_nonempty with hS | ⟨V0, hV0⟩
  · refine ⟨1, 0, one_ne_zero, fun V t _ => by simp, ?_⟩
    intro V hV; simp [hS] at hV
  obtain ⟨P, hP⟩ := Infinite.exists_notMem_finset S
  set m : ℤ := ((HDiv.deg K - HDiv.deg D + 2).toNat : ℤ) with hm
  set A : HDiv k F := D + Finsupp.single P m with hA
  have hdegA : HDiv.deg A = HDiv.deg D + m := by
    rw [hA, CPMove_deg_add, CPMove_deg_single, hDeg1]; simp
  have hm2 : HDiv.deg K - HDiv.deg D + 2 ≤ m := by rw [hm]; omega
  have hvan : ∀ B : HDiv k F, HDiv.deg B < 0 → Module.finrank k (LSp B) = 0 := by
    intro B hB
    have : LSp B = ⊥ := (Submodule.eq_bot_iff _).2 fun f hf =>
      CPMove_vanish hg hK hB ((CPMove_mem _ _).1 hf)
    rw [this, finrank_bot]
  have hlt : ∀ V ∈ S, ¬ LSp A ≤ LSp (A - Finsupp.single V 1) := by
    intro V _ hle
    have e1 := hK A
    have e2 := hK (A - Finsupp.single V 1)
    rw [hvan (K - A) (by rw [CPMove_deg_sub]; omega)] at e1
    rw [hvan (K - (A - Finsupp.single V 1))
      (by rw [CPMove_deg_sub, CPMove_deg_sub, CPMove_deg_single, hDeg1]; omega)] at e2
    rw [CPMove_deg_sub, CPMove_deg_single, hDeg1] at e2
    have := (hg.1 (A - Finsupp.single V 1)).1
    have := Submodule.finrank_mono hle
    omega
  let q : S → Submodule k (LSp A) := fun V => (LSp (A - Finsupp.single V.1 1)).comap (LSp A).subtype
  have hq : ∀ V, q V ≠ ⊤ := by
    intro V htop
    apply hlt V.1 V.2
    intro f hf
    have : (⟨f, hf⟩ : LSp A) ∈ q V := htop ▸ Submodule.mem_top
    exact this
  obtain ⟨x, hx⟩ : ∃ x : LSp A, ∀ V : S, x ∉ q V := by
    by_contra hc
    push Not at hc
    obtain ⟨V, hV⟩ := Subspace.exists_eq_top_of_iUnion_eq_univ (p := q)
      (Set.eq_univ_of_forall fun x => Set.mem_iUnion.2 (hc x))
    exact hq V hV
  have hxA : InL A (x : F) := (CPMove_mem _ _).1 x.2
  have hxV : ∀ V ∈ S, ¬ InL (A - Finsupp.single V 1) (x : F) := fun V hV h =>
    hx ⟨V, hV⟩ ((CPMove_mem _ _).2 h)
  have hx0 : (x : F) ≠ 0 := by
    intro h0
    apply hxV V0 hV0
    rw [h0]; intro V t _; simp
  obtain ⟨E, hE⟩ := hDiv (x : F) hx0
  refine ⟨x, E, hx0, hE, ?_⟩
  intro V hV
  have hPV : P ≠ V := fun h => hP (h ▸ hV)
  have hAV : A V = D V := by
    rw [hA, Finsupp.add_apply, Finsupp.single_apply, if_neg hPV, add_zero]
  have hn := hxV V hV
  simp only [InL, not_forall, not_le] at hn
  obtain ⟨V', t, ht, hlt'⟩ := hn
  by_cases hVV : V' = V
  · subst hVV
    have hpos := PadicSections.K.RiemannRochSubspace₂.unif_val_pos V' ht
    have h1 := hxA V' t ht
    rw [hE V' t ht, hAV] at h1
    rw [hE V' t ht, Finsupp.sub_apply, hAV, Finsupp.single_eq_same] at hlt'
    rw [Finsupp.add_apply]
    have a1 : -(D V') ≤ E V' := by
      by_contra hc
      push Not at hc
      exact absurd h1 (not_le.2 (zpow_lt_zpow_right_of_lt_one₀ hpos ht.1 hc))
    have a2 : E V' < -(D V' - 1) := by
      by_contra hc
      push Not at hc
      exact absurd hlt' (not_lt.2 (zpow_le_zpow_right_of_le_one₀ hpos ht.1.le hc))
    omega
  · exfalso
    have h1 := hxA V' t ht
    rw [Finsupp.sub_apply, Finsupp.single_apply, if_neg (Ne.symm hVV), sub_zero] at hlt'
    exact absurd h1 (not_le.2 hlt')

theorem CPMove_main : MovingLemmaOfRiemannRoch.{0} := CPMove_gen

end V
end PadicSections
