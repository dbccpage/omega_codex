import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.ReductionOfForms.WellDefined

noncomputable section

namespace PadicSections
namespace G
namespace Z

open PadicSections.Z

open B V

theorem goodRed_red_sub₂ {E : Type} [Field E] {O : ValuationSubring E} {F : Type} [Field F]
    [Algebra E F] {Fb : Type} [Field Fb] [Algebra (IsLocalRing.ResidueField O) Fb]
    (G : GoodRed E O F Fb) {a b : F} (ha : a ∈ G.A) (hb : b ∈ G.A) :
    G.red (a - b) = G.red a - G.red b := by
  have h := RFwdBase_red_add G (G.A.sub_mem ha hb) hb
  rw [sub_add_cancel] at h
  rw [h, add_sub_cancel_right]

theorem goodRed_red_zero {E : Type} [Field E] {O : ValuationSubring E} {F : Type} [Field F]
    [Algebra E F] {Fb : Type} [Field Fb] [Algebra (IsLocalRing.ResidueField O) Fb]
    (G : GoodRed E O F Fb) : G.red 0 = 0 := by
  rw [Defs_red_mem G G.A.zero_mem]
  exact map_zero G.res

theorem derivation_induces_derivation_on_reduction : RFwdCut_InduceG := by
  intro E _ O F _ _ Fb _ _ G de hde
  classical
  let lift : Fb → G.A := Function.surjInv G.res_surj
  have hlift : ∀ y, G.res (lift y) = y := Function.surjInv_eq G.res_surj
  let f : Fb → Fb := fun y => G.red (de (lift y : F))
  have hwd : ∀ a : G.A, f (G.res a) = G.red (de a) := by
    intro a
    have hsub : G.res (lift (G.res a) - a) = 0 := by rw [map_sub, hlift, sub_self]
    have hlt := (G.res_eq_zero _).1 hsub
    have hmem : (lift (G.res a) : F) - a ∈ G.A := G.A.sub_mem (lift _).2 a.2
    have hm := RFwdBase_der_max G de hde hmem (by simpa using hlt)
    have hz := (RFwdBase_red_eq_zero G (hde _ hmem)).2 hm
    rw [map_sub, goodRed_red_sub₂ G (hde _ (lift _).2) (hde _ a.2), sub_eq_zero] at hz
    exact hz
  have hadd : ∀ y z, f (y + z) = f y + f z := by
    intro y z
    obtain ⟨a, rfl⟩ := G.res_surj y
    obtain ⟨b, rfl⟩ := G.res_surj z
    rw [← map_add, hwd, hwd, hwd]
    change G.red (de ((a : F) + b)) = _
    rw [map_add,
      RFwdBase_red_add G (hde _ a.2) (hde _ b.2)]
  have hsmul : ∀ (c : IsLocalRing.ResidueField O) (y : Fb), f (c • y) = c • f y := by
    intro c y
    obtain ⟨a, rfl⟩ := G.res_surj y
    obtain ⟨c0, rfl⟩ := IsLocalRing.residue_surjective c
    have hc0 : algebraMap E F (c0 : E) ∈ G.A := (G.int_iff _).2 c0.2
    have hk := G.res_const (c0 : E) c0.2
    rw [Algebra.smul_def, Algebra.smul_def, ← hk, ← map_mul, hwd]
    have e1 : ((⟨algebraMap E F (c0 : E), hc0⟩ * a : G.A) : F) = (c0 : E) • (a : F) := by
      rw [Algebra.smul_def]; rfl
    rw [e1, de.map_smul, Algebra.smul_def, RFwdBase_red_mul G hc0 (hde _ a.2), hwd,
      Defs_red_mem G hc0]
  have h1 : f 1 = 0 := by
    rw [← map_one G.res, hwd]
    change G.red (de (1 : F)) = 0
    rw [Derivation.map_one_eq_zero,
      goodRed_red_zero]
  have hleib : ∀ y z, f (y * z) = y • f z + z • f y := by
    intro y z
    obtain ⟨a, rfl⟩ := G.res_surj y
    obtain ⟨b, rfl⟩ := G.res_surj z
    rw [← map_mul, hwd, hwd, hwd]
    change G.red (de ((a : F) * b)) = _
    rw [Derivation.leibniz, smul_eq_mul,
      smul_eq_mul, smul_eq_mul, smul_eq_mul,
      RFwdBase_red_add G (G.A.mul_mem _ _ a.2 (hde _ b.2)) (G.A.mul_mem _ _ b.2 (hde _ a.2)),
      RFwdBase_red_mul G a.2 (hde _ b.2), RFwdBase_red_mul G b.2 (hde _ a.2),
      Defs_red_mem G a.2, Defs_red_mem G b.2]
  let deb : Derivation (IsLocalRing.ResidueField O) Fb Fb :=
    { toFun := f
      map_add' := hadd
      map_smul' := hsmul
      map_one_eq_zero' := h1
      leibniz' := hleib }
  refine ⟨deb, ?_⟩
  intro a ha
  have := hwd ⟨a, ha⟩
  rw [Defs_red_mem G ha]
  exact this

end Z
end G
end PadicSections
