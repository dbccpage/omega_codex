import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.MarkedGroups.UnramifiedCharacterSplitting

noncomputable section

namespace PadicSections
namespace G
namespace UnramifiedCharacterExistence₃

open QuotientSectionOrbits CharacterValueAtPlace PlaceRepresentativeSums UnramifiedCharacterSplitting

variable {l : ℕ} (D : SdDatum l)

theorem chars (hl : l.Prime) {m : ℕ} (hm : 0 < m)
    (hrk : ∀ H : Subgroup (DatumQuotientGroup D), IsOpen (H : Set (DatumQuotientGroup D)) → CgD l H (1 + H.index * m))
    (N : Subgroup (DatumQuotientGroup D)) [N.Normal] (hN : IsOpen (N : Set (DatumQuotientGroup D)))
    (x₁ : Option (Fin D.r) × D.E) :
    ∃ χ : N →* Multiplicative (ZMod l), IsOpen (χ.ker : Set N) ∧ χ ≠ 1 ∧ val D N χ x₁ = 0 := by
  have hfac : Fact l.Prime := ⟨hl⟩
  have hcard0 := hrk N hN
  unfold CgD CgChar at hcard0
  let T := {f : N →* Multiplicative (ZMod l) // IsOpen ((f.ker : Subgroup N) : Set N)}
  have hcard : Nat.card T = l ^ (1 + N.index * m) := hcard0
  have hidx : 1 ≤ N.index := by
    have := fin D N hN
    exact Nat.one_le_iff_ne_zero.2 Subgroup.index_ne_zero_of_finite
  have hl2 : 2 ≤ l := hl.two_le
  have norms_le_uniformBound : l < l ^ (1 + N.index * m) := by
    have h2 : 2 ≤ 1 + N.index * m := by nlinarith
    calc l < l ^ 2 := by nlinarith
      _ ≤ l ^ (1 + N.index * m) := Nat.pow_le_pow_right (by omega) h2
  have hfin : Finite T := Nat.finite_of_card_ne_zero (by rw [hcard]; positivity)
  let Φ : T → ZMod l := fun χ => val D N χ.1 x₁
  have hninj : ¬ Function.Injective Φ := by
    intro hinj
    have := Nat.card_le_card_of_injective Φ hinj
    rw [hcard, Nat.card_zmod] at this
    omega
  obtain ⟨a, b, hab, hne⟩ : ∃ a b, Φ a = Φ b ∧ a ≠ b := by
    by_contra h; push Not at h
    exact hninj (fun a b hab => h a b hab)
  refine ⟨a.1 / b.1, ?_, ?_, ?_⟩
  · apply Subgroup.isOpen_mono (H₁ := a.1.ker ⊓ b.1.ker)
    · intro x hx
      rw [Subgroup.mem_inf] at hx
      rw [MonoidHom.mem_ker, MonoidHom.div_apply, (MonoidHom.mem_ker).1 hx.1,
        (MonoidHom.mem_ker).1 hx.2, div_one]
    · exact a.2.inter b.2
  · intro h
    apply hne
    apply Subtype.ext
    exact div_eq_one.1 h
  · rw [val_div]; exact sub_eq_zero.2 hab

theorem two (hl : l.Prime) {m : ℕ} (hm : 0 < m)
    (hrk : ∀ H : Subgroup (DatumQuotientGroup D), IsOpen (H : Set (DatumQuotientGroup D)) → CgD l H (1 + H.index * m))
    (N : Subgroup (DatumQuotientGroup D)) [N.Normal] (hN : IsOpen (N : Set (DatumQuotientGroup D)))
    (x₁ : Option (Fin D.r) × D.E) :
    ∃ N' : Subgroup (DatumQuotientGroup D), N'.Normal ∧ IsOpen (N' : Set (DatumQuotientGroup D)) ∧ N' ≤ N ∧
      ∃ n : D.E, QuotientGroup.mk' (sdJ D) n ∈ N ∧
        ¬ definesSamePlace (sdGen D) (N'.comap (QuotientGroup.mk' (sdJ D))) x₁ (x₁.1, n * x₁.2) := by
  obtain ⟨χ, hχo, hχ1, hv⟩ := chars D hl hm hrk N hN x₁
  exact split D N hN x₁ χ hχo hχ1 hv

theorem three (hl : l.Prime) {m : ℕ} (hm : 0 < m)
    (hrk : ∀ H : Subgroup (DatumQuotientGroup D), IsOpen (H : Set (DatumQuotientGroup D)) → CgD l H (1 + H.index * m))
    (N : Subgroup (DatumQuotientGroup D)) [N.Normal] (hN : IsOpen (N : Set (DatumQuotientGroup D)))
    (x₁ x₂ : Option (Fin D.r) × D.E)
    (h12 : ¬ definesSamePlace (sdGen D) (N.comap (QuotientGroup.mk' (sdJ D))) x₁ x₂) :
    ∃ N' : Subgroup (DatumQuotientGroup D), N'.Normal ∧ IsOpen (N' : Set (DatumQuotientGroup D)) ∧ N' ≤ N ∧
      ∃ x₃ : Option (Fin D.r) × D.E, x₃.1 = x₁.1 ∧
        ¬ definesSamePlace (sdGen D) (N'.comap (QuotientGroup.mk' (sdJ D))) x₁ x₂ ∧
        ¬ definesSamePlace (sdGen D) (N'.comap (QuotientGroup.mk' (sdJ D))) x₁ x₃ ∧
        ¬ definesSamePlace (sdGen D) (N'.comap (QuotientGroup.mk' (sdJ D))) x₂ x₃ := by
  obtain ⟨N', hN'n, hN'o, hle, n, hn, hsp⟩ := two D hl hm hrk N hN x₁
  refine ⟨N', hN'n, hN'o, hle, (x₁.1, n * x₁.2), rfl,
    fun h => h12 (definesSamePlace_mono D hle h), hsp, fun h => ?_⟩
  have h13 : definesSamePlace (sdGen D) (N.comap (QuotientGroup.mk' (sdJ D))) x₁ (x₁.1, n * x₁.2) :=
    ⟨rfl, n, hn, 1, Subgroup.one_mem _, by simp⟩
  exact h12 (definesSamePlace_trans D N h13 (definesSamePlace_comap_symm D N (definesSamePlace_mono D hle h)))

end UnramifiedCharacterExistence₃
end G
end PadicSections

end
