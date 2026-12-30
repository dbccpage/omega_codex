import Mathlib
import Gln.AnabelianGeometry.Foundations.PadicHodgeTheory.FrobeniusLifts.ApproximateHomomorphism
import Gln.AnabelianGeometry.Foundations.RigidGeometry.CoefficientLifting.ClassOfPower
import Gln.AnabelianGeometry.Foundations.RigidGeometry.OneUnitClasses.CompatibleSystems
noncomputable section
open Filter
namespace PadicSections.G.LocalCurveModels
open PadicSections.B PadicSections.G.SectionDatumSenTheory

section C1lA
variable {r : ℕ} {O S S' K K' : Type} [NormedCommRing O] [NormedCommRing S] [NormedCommRing S']
  [NormedCommRing K] [NormedCommRing K'] {D : PolarGapData r O}

theorem co_c_mul (L : Lr r S K) (t : S) (z : K) (j : Fin (r + 1)) (n : ℤ) : L.co (L.c t * z) j n = t * L.co z j n := by
  have h := L.mu (L.c t) z j n
  have e : (fun i => L.co (L.c t) j i * L.co z j (n - i)) = fun i => if i = 0 then t * L.co z j n else 0 := by
    funext i; rw [L.cs]; split_ifs with hi
    · subst hi; simp
    · simp
  rw [e] at h
  exact h.unique (hasSum_ite_eq 0 _)

theorem map_mem_smallClasses {l : ℕ} (C : PolarGapLaurentChart D S K) (C' : PolarGapLaurentChart D S' K') (s : S → S') {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ : ρ < 1)
    (hs : IsApproximateHom s ρ) (ψ : C.toCe.Z l →+ C'.toCe.Z l) (h : C.LiftsCoefficientMap C' s ρ ψ) (x : C.toCe.Z l) (n : ℕ)
    (hx : C.toCe.at x n ∈ C.toCe.G ρ) : C'.toCe.at (ψ x) n ∈ C'.toCe.G ρ := by
  have := C.ul.1
  have := C'.ul.1
  have := C.um.1
  obtain ⟨z, -, hz1, hzρ, hg⟩ := (mem_filtration_iff_normalForm C.toCe ρ hρ0 _).1 hx
  have hu : U1 (1 + z) := oneUnit_one_add C.toCe hz1
  have key := h x n (1 + z) 1 hu hg (fun j i => ?_)
  · rwa [unitClass_one, sub_zero] at key
  · rw [boundedLaurent_coeff_one₂, map_add, Pi.add_apply, Pi.add_apply, boundedLaurent_coeff_one₂]
    have hw : ‖C.co z j i‖ ≤ ρ := (boundedLaurent_norm_coeff_le C.toLr z j i).trans hzρ
    have hw1 : ‖C.co z j i‖ ≤ 1 := hw.trans hρ.le
    have h1S : ‖(1 : S)‖ ≤ 1 := C.ul.2.2
    split_ifs with hi
    · 
      have e : (1 : S') - s (1 + C.co z j i) = -((s (1 + C.co z j i) - s 1 - s (C.co z j i)) + (s 1 - 1) + s (C.co z j i)) := by ring
      rw [e, norm_neg]
      refine ultrametric_norm_add_le₅ (ultrametric_norm_add_le₅ ((hs.2 1 _ h1S hw1).2.1) hs.1) ?_
      exact approximateHom_norm_le hs hw hρ.le le_rfl
    · rw [zero_add, zero_sub, norm_neg]
      exact approximateHom_norm_le hs hw hρ.le le_rfl

theorem ct_of_lf {l : ℕ} (C : PolarGapLaurentChart D S K) (C' : PolarGapLaurentChart D S' K') (s : S → S') {ρ : ℝ} (hρ0 : 0 < ρ) (hρ : ρ < 1)
    (hs : IsApproximateHom s ρ) (ψ : C.toCe.Z l →+ C'.toCe.Z l) (h : C.LiftsCoefficientMap C' s ρ ψ) : C.toCe.IsRadiusContinuous C'.toCe ψ :=
  ⟨ρ, hρ0, ρ, hρ, fun x n hx => map_mem_smallClasses C C' s hρ0.le hρ hs ψ h x n hx⟩

theorem nearHom_of_ringHom (T : S →+* S') (hT : ∀ x, ‖T x‖ ≤ ‖x‖) {ρ : ℝ} (hρ : 0 ≤ ρ) : IsApproximateHom T ρ := by
  refine ⟨by simp [hρ], fun x y hx hy => ⟨(hT x).trans (le_max_left _ _), by simp [hρ], by simp [hρ]⟩⟩


theorem nearHom_comp {S'' : Type} [NormedCommRing S''] [IsUltrametricDist S'] [IsUltrametricDist S'']
    (h1 : ‖(1 : S')‖ ≤ 1) {s : S → S'} {s' : S' → S''} {ρ : ℝ} (hρ1 : ρ ≤ 1)
    (hs : IsApproximateHom s ρ) (hs' : IsApproximateHom s' ρ) : IsApproximateHom (s' ∘ s) ρ := by
  refine ⟨?_, fun x y hx hy => ?_⟩
  · have e : (s' ∘ s) 1 - 1 = (s' (s 1) - s' 1) + (s' 1 - 1) := by simp
    rw [e]; exact ultrametric_norm_add_le₅ (approximateHom_norm_sub_le_of_near hs' hρ1 h1 hs.1) hs'.1
  · have hsx := approximateHom_norm_le_one₂ hs hρ1 hx
    have hsy := approximateHom_norm_le_one₂ hs hρ1 hy
    have hxy1 : ‖s x + s y‖ ≤ 1 := ultrametric_norm_add_le₅ hsx hsy
    have hxy2 : ‖s x * s y‖ ≤ 1 := (norm_mul_le _ _).trans (by nlinarith [norm_nonneg (s x), norm_nonneg (s y)])
    obtain ⟨a1, a2, a3⟩ := hs.2 x y hx hy
    obtain ⟨b1, b2, b3⟩ := hs'.2 (s x) (s y) hsx hsy
    refine ⟨?_, ?_, ?_⟩
    · exact b1.trans (max_le (a1.trans (le_refl _)) (le_max_right _ _))
    · have e : (s' ∘ s) (x + y) - (s' ∘ s) x - (s' ∘ s) y = (s' (s (x + y)) - s' (s x + s y)) + (s' (s x + s y) - s' (s x) - s' (s y)) := by simp only [Function.comp]; ring
      rw [e]
      refine ultrametric_norm_add_le₅ (approximateHom_norm_sub_le_of_near hs' hρ1 hxy1 ?_) b2
      have : s (x + y) - (s x + s y) = s (x + y) - s x - s y := by ring
      rw [this]; exact a2
    · have e : (s' ∘ s) (x * y) - (s' ∘ s) x * (s' ∘ s) y = (s' (s (x * y)) - s' (s x * s y)) + (s' (s x * s y) - s' (s x) * s' (s y)) := by simp only [Function.comp]; ring
      rw [e]
      exact ultrametric_norm_add_le₅ (approximateHom_norm_sub_le_of_near hs' hρ1 hxy2 a3) b3

theorem norm_const_le₂ (L : Lr r S K) (t : S) : ‖L.c t‖ ≤ ‖t‖ := by
  refine boundedLaurent_norm_le_of_coeff L (norm_nonneg t) fun j i => ?_
  rw [L.cs]; split_ifs <;> simp

theorem norm_natCast_lt_one_of_Lr (L : Lr r S K) {l : ℕ} (hl : ‖(l : S)‖ < 1) : ‖(l : K)‖ < 1 := by
  have e : (l : K) = L.c (l : S) := (map_natCast L.c l).symm
  rw [e]; exact (norm_const_le₂ L _).trans_lt hl

theorem ql_of_norm_natCast_mul (hL3 : L3) (C : PolarGapLaurentChart D S K) {l : ℕ} (hl : l.Prime) (t : S) (ht : (l : S) * t = 1)
    (hn : ∀ x : S, ‖(l : S) * x‖ = ‖x‖ / l) : C.toCe.IsScaledPrimeInvertible l := by
  obtain ⟨-, h2, -, -⟩ := hL3 r O S K D C
  have hl0 : (0 : ℝ) < l := by exact_mod_cast hl.pos
  refine ⟨hl, ⟨C.c t, (h2 t 1).1, (h2 t 1).2.1, ?_⟩, fun x => ?_⟩
  · rw [← map_natCast C.c l, ← map_mul, ht, map_one]
  · have hco : ∀ j i, C.co ((l : K) * x) j i = (l : S) * C.co x j i := by
      intro j i; rw [← map_natCast C.c l]; exact co_c_mul C.toLr _ x j i
    apply le_antisymm
    · refine boundedLaurent_norm_le_of_coeff C.toLr (div_nonneg (norm_nonneg _) hl0.le) fun j i => ?_
      rw [hco, hn]; exact div_le_div_of_nonneg_right (boundedLaurent_norm_coeff_le C.toLr x j i) hl0.le
    · rw [div_le_iff₀ hl0]
      refine boundedLaurent_norm_le_of_coeff C.toLr (by positivity) fun j i => ?_
      have := boundedLaurent_norm_coeff_le C.toLr ((l : K) * x) j i
      rw [hco, hn, div_le_iff₀ hl0] at this; exact this

end C1lA
end PadicSections.G.LocalCurveModels
