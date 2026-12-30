import Mathlib
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.TranslationStabilizer.FieldEnlargement
import Gln.AnabelianGeometry.Foundations.Curves.CurveWithForm.PlaceDivisors

noncomputable section

open Classical

namespace PadicSections.G.SpecializationLiftBaseField

open PadicSections.G.ThetaVarieties

variable {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω]
variable {p : ℕ} {k : Type} [Field k] [Algebra K k] [Algebra k Ω] [IsScalarTower K k Ω] {h : ℕ}

theorem exists_rational_lift_torsionQuotient (hDv : Dv) (hp : p.Prime) (hU : IsUniversalDomain p K k Ω) (T : ThetaVarietyData K Ω) (hT : T.IsThetaVariety p k h)
    (m : ℕ) (hm : ¬ p ∣ m) :
    ∃ b : T.TorsionQuotient m → T.M,
      (∀ x, ∃ hb : b x ∈ T.TorsionPreimageSubgroup m, (QuotientAddGroup.mk (⟨b x, hb⟩ : T.TorsionPreimageSubgroup m) : T.TorsionQuotient m) = x) ∧
      ∀ x, T.IsFixedOverSubfield (k0 K k Ω) (b x) := by
  obtain ⟨-, -, hfl⟩ := hDv p K k Ω hp hU h T hT m hm
  have hk0 : IsAlgClosedFiniteTrdeg (k0 K k Ω) := (c0_of p K k Ω hp hU).1
  have H : ∀ x : T.TorsionQuotient m, ∃ B : T.M, ∃ hB : B ∈ T.TorsionPreimageSubgroup m,
      (QuotientAddGroup.mk (⟨B, hB⟩ : T.TorsionPreimageSubgroup m) : T.TorsionQuotient m) = x ∧ T.IsFixedOverSubfield (k0 K k Ω) B := by
    intro x
    obtain ⟨y, hy, hfx⟩ := hT.o6b _ hk0 ((Quotient.out x : T.TorsionPreimageSubgroup m) : T.M)
      (hfl _ (Quotient.out x).2)
    have hmem : ((Quotient.out x : T.TorsionPreimageSubgroup m) : T.M) + y ∈ T.TorsionPreimageSubgroup m :=
      (T.TorsionPreimageSubgroup m).add_mem (Quotient.out x).2 (T.Λ.nsmul_mem hy m)
    refine ⟨_, hmem, ?_, hfx⟩
    have e : (QuotientAddGroup.mk (Quotient.out x) : T.TorsionQuotient m) = x := QuotientAddGroup.out_eq' x
    refine Eq.trans (QuotientAddGroup.eq.2 ?_) e
    rw [AddSubgroup.mem_addSubgroupOf]
    simpa using T.Λ.neg_mem hy
  choose b hb hbx hbk using H
  exact ⟨b, fun x => ⟨hb x, hbx x⟩, hbk⟩

theorem specializesTo_unique₂ {s : Sp Ω} {a b b' : Ω} (h1 : s.SpecializesTo₂ a b) (h2 : s.SpecializesTo₂ a b') : b = b' := by
  obtain ⟨h1, e1⟩ := h1
  obtain ⟨h2, e2⟩ := h2
  rw [← e1, ← e2]

theorem exists_rationalPoint_ne_zero (hSx0 : PlaceDivisorThirteenthStatement) (hS0b : S0b) (hp : p.Prime) (hU : IsUniversalDomain p K k Ω) (T : ThetaVarietyData K Ω)
    (hT : T.IsThetaVariety p k h) {N : ℕ} {A0 : T.M} (hN : 2 ≤ N) (hA0 : T.IsFixedOverSubfield (k0 K k Ω) A0)
    {G : T.M → Ω} (hG : G ∈ T.Sec (k0 K k Ω) N A0) {ι : Type} [Fintype ι] (φ : ι → T.M → Ω)
    (hφ : ∀ i, φ i ∈ T.Sec (k0 K k Ω) N A0) (hcov : ∀ Y, T.IsFixedOverSubfield (k0 K k Ω) Y → ∃ i, φ i Y ≠ 0)
    {X : T.M} (hX : G X ≠ 0) : ∃ Y, T.IsFixedOverSubfield (k0 K k Ω) Y ∧ G Y ≠ 0 := by
  have hk0 : IsAlgClosedFiniteTrdeg (k0 K k Ω) := (c0_of p K k Ω hp hU).1
  have : IsAlgClosed (k0 K k Ω) := hk0.1
  have hinf : ((k0 K k Ω : IntermediateField K Ω) : Set Ω).Infinite :=
    Set.infinite_coe_iff.mp (inferInstance : Infinite (k0 K k Ω))
  set S : Finset Ω := (Finset.univ.filter (fun i => φ i X ≠ 0)).image (fun i => G X / φ i X)
  have h0S : (0 : Ω) ∉ S := by
    simp only [S, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, not_exists,
      not_and]
    intro i hi e
    exact div_ne_zero hX hi e
  obtain ⟨s, hsOv, -, hsS, hsres⟩ := hSx0 p K k Ω hp hU (k0 K k Ω) (k0 K k Ω) 0 Fin.elim0 S hk0
    le_rfl hinf (algebraicIndependent_empty_type) h0S
  have hY : T.IsFixedOverSubfield (k0 K k Ω) (T.red s X) := (hT.o8 s hsOv).2 X _ hk0 hsres
  refine ⟨_, hY, ?_⟩
  obtain ⟨i, hi⟩ := hcov _ hY
  have bS := hS0b p K k Ω hp hU h T hT _ hk0 N A0 (φ i) hN hA0 (hφ i)
  have hiX : φ i X ≠ 0 := fun h0 => hi (bS.2.2.1 s X hsOv h0)
  have gS := hS0b p K k Ω hp hU h T hT _ hk0 N A0 G hN hA0 hG
  have r := (gS.2.2.2 (φ i) (hφ i)).2 s X hsOv hi
  obtain ⟨b, hb0, hb⟩ := hsS (G X / φ i X) (by
    simp only [S, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨i, hiX, rfl⟩)
  simp only [Pi.div_apply] at r
  have e := specializesTo_unique₂ r hb
  intro hG0
  rw [hG0, zero_div] at e
  exact hb0 e.symm

end PadicSections.G.SpecializationLiftBaseField
