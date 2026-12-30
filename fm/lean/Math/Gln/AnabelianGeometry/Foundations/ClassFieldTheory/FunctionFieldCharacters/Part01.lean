import Gln.AnabelianGeometry.Foundations.ClassFieldTheory.FunctionFieldCharacters.LocalIdele
import Gln.AnabelianGeometry.Foundations.ClassFieldTheory.ArtinSchreierCharacter.GaloisCharacter
import Gln.AnabelianGeometry.Foundations.ClassFieldTheory.TameDescent.DegreeCharacter

noncomputable section
open scoped Classical

namespace PadicSections
namespace G
namespace FunctionFieldLFunctionRoots₂

open FunctionFieldLFunctionRoots

theorem cFzOf : CFzOf := by
  intro hB L a hL l p _ hp hlp ka K _ _ hcp _ _ hK pi hpi M x0 ch hx0 hdeg hHe hT0
  obtain ⟨hfz, hHl⟩ := hL ka K
  obtain ⟨p', Z, φ, y, ζ, c₀, hp', hlp', hch', hfin', hFF', hZs, hZM, hZ3, hev, hAd, hAc, hHk⟩ :=
    ((hHl l).1 M ch).1 hHe.2
  have hpp : p = p' := CharP.eq ka hcp hch'
  subst hpp
  clear hch'
  have : Fact p.Prime := ⟨hp⟩
  have : CharP K p := charP_of_injective_algebraMap (algebraMap ka K).injective p
  have : CharP (HE.Cl K) p := charP_of_injective_algebraMap (algebraMap K (HE.Cl K)).injective p
  have hdiv : ∀ x, ch x = c₀ x * (ch / c₀) x := fun x => by
    rw [MonoidHom.div_apply, mul_div_cancel]
  obtain ⟨n, hn, hnχ⟩ := hHk.1
  set χ := ch / c₀ with hχdef
  set c := χ (piE pi (Finsupp.single x0 1)) with hcdef
  have hf : 0 < orderOf c := orderOf_pos_iff.2 (isOfFinOrder_iff_pow_eq_one.2 ⟨n, hn, hnχ _⟩)
  set δ := ideleDegreeChar hK pi hpi c with hδdef
  have hx0' : x0 ∉ M \ Z := fun h => hx0 (Finset.mem_sdiff.1 h).1
  have hχ' : IsHecke (M \ Z) (χ * δ) := by
    refine ⟨⟨n * orderOf c, Nat.mul_pos hn hf, fun x => ?_⟩, fun x hx => ?_, fun x hU hM => ?_⟩
    · rw [MonoidHom.mul_apply, mul_pow, pow_mul, hnχ x, one_pow, one_mul, mul_comm, pow_mul,
        ideleDegreeChar_pow c (pow_orderOf_eq_one c) x, one_pow]
    · obtain ⟨b, hb⟩ := hx
      rw [MonoidHom.mul_apply, hHk.2.1 x ⟨b, hb⟩, ideleDegreeChar_cst c hb, one_mul]
    · rw [MonoidHom.mul_apply, hHk.2.2 x hU hM, ideleDegreeChar_allU c hU, one_mul]
  have hTχ' : TrivAt x0 (χ * δ) := by
    intro x hx
    obtain ⟨k, u, hu, hu0, rfl⟩ := local_idele_eq_uniformizer_pow_mul_unit hK hpi x0 x hx
    have h1 : (χ * δ) (piE pi (Finsupp.single x0 1)) = 1 := by
      rw [MonoidHom.mul_apply, ideleDegreeChar_pi, hdeg, ← hcdef, Nat.cast_one, zpow_neg, zpow_one,
        mul_inv_cancel]
    have h2 : (χ * δ) u = 1 := by
      rw [MonoidHom.mul_apply, hHk.2.2 u hu (fun v hv => by
        rw [hu0 v (fun h => hx0' (h ▸ hv))]; simp), ideleDegreeChar_allU c hu, one_mul]
    rw [map_mul, map_zpow, h1, h2, one_zpow, one_mul]
  obtain ⟨et1, -, -, hG1, -⟩ := hB l p hp hlp ka K hK pi hpi (M \ Z) x0 (χ * δ) hx0' hdeg hχ' hTχ'
  obtain ⟨et0, -, h0open, h0in, h0fr⟩ :=
    existsDegreeCharacter_holds l p hp ka K hK (orderOf c) hf c⁻¹ (orderOf_inv c)
  have hy := hAd.2.2.2.1
  have hζp : ζ ^ p = 1 := hAd.2.2.2.2.pow_eq_one
  have hZv : ∀ v, v ∉ Z → ((a - 1) • fD Z : B.HDiv ka K) v = 0 := by
    intro v hv
    rw [Finsupp.smul_apply]
    have : fD Z v = 0 := by
      unfold FunctionFieldLFunctionRoots.fD
      rw [Finsupp.finsetSum_apply]
      simp [Finsupp.single_apply, hv]
    rw [this, smul_zero]
  refine ⟨artinSchreierChar p φ y hy ζ hζp * et1 * et0⁻¹, ?_, ?_, ?_⟩
  · refine Subgroup.isOpen_mono (H₁ := (artinSchreierChar p φ y hy ζ hζp).ker ⊓ et1.ker ⊓ et0.ker) ?_ ?_
    · intro g hg
      simp only [Subgroup.mem_inf, MonoidHom.mem_ker] at hg ⊢
      rw [MonoidHom.mul_apply, MonoidHom.mul_apply, MonoidHom.inv_apply, hg.1.1, hg.1.2, hg.2]
      simp
    · rw [Subgroup.coe_inf, Subgroup.coe_inf]
      exact (artinSchreierChar_open.inter hG1.1).inter h0open
  · intro w hw hM i hi
    have hφw : algebraMap K (HE.Cl K) φ ∈ w := by
      by_cases hb : HE.below w = ⊤
      · have : φ ∈ HE.below w := hb ▸ ValuationSubring.mem_top φ
        exact this
      · have hka : ∀ c' : ka, algebraMap ka K c' ∈ HE.below w := by
          intro c'
          have := Fintype.ofFinite ka
          refine mem_valuationSubring_of_pow_eq_self₆ (HE.below w) (N := Fintype.card ka) (Fintype.one_lt_card) ?_
          rw [← map_pow, FiniteField.pow_card]
        set v : B.HPlace ka K := ⟨HE.below w, hka, hb⟩
        have hvZ : v ∉ Z := fun h => hM v (hZM h) rfl
        have hO := ((hAd.2.2.1 v).1) (pi v : K) (hpi v)
        rw [hZv v hvZ, neg_zero, zpow_zero] at hO
        have : φ ∈ v.1 := (ValuationSubring.valuation_le_one_iff _ _).1 hO
        exact this
    have hyw := artinSchreierChar_int hp.two_le hy w hφw
    rw [MonoidHom.mul_apply, MonoidHom.mul_apply, MonoidHom.inv_apply, artinSchreierChar_inert w hyw i hi,
      hG1.2.1 w hw (fun x hx => hM x (Finset.mem_sdiff.1 hx).1) i hi, h0in w hw i hi]
    simp
  · intro x hxM g hg
    have hxZ : x ∉ Z := fun h => hxM (hZM h)
    have hx' : x ∉ M \ Z := fun h => hxM (Finset.mem_sdiff.1 h).1
    set m := (artinSchreierShift p φ y hy g).val
    have hgy : g y = y + (m : HE.Cl K) := by
      rw [artinSchreierShift_spec p φ y hy g, ← map_natCast (ZMod.castHom (dvd_refl p) (HE.Cl K)),
        ZMod.natCast_zmod_val]
    have hη : artinSchreierChar p φ y hy ζ hζp g = ζ ^ m := artinSchreierChar_ap g m hgy
    have hc0 : c₀ (piE pi (Finsupp.single x 1)) = ζ ^ m := by
      refine hAc.2.2 x (hZv x hxZ) g hg m hgy _ (fun V t ht => ?_) (fun v hv => ?_)
      · rw [pi_ap, Units.val_zpow_eq_zpow_val, map_zpow₀,
          le_antisymm (ht.2 _ (hpi V).1) ((hpi V).2 _ ht.1)]
      · show ((pi v ^ (Finsupp.single x (1 : ℤ) v) : Kˣ) : K) = 1
        rw [Finsupp.single_eq_of_ne hv, zpow_zero, Units.val_one]
    rw [MonoidHom.mul_apply, MonoidHom.mul_apply, MonoidHom.inv_apply, hη, hG1.2.2 x hx' g hg,
      h0fr x g hg, MonoidHom.mul_apply, ideleDegreeChar_pi, hdiv, hc0, inv_pow, inv_inv, zpow_neg,
      zpow_natCast]
    group

end FunctionFieldLFunctionRoots₂
end G
end PadicSections
