import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.KummerCharacters.CharacterExtension

noncomputable section
open scoped Classical

namespace PadicSections
namespace G
namespace FunctionFieldLFunctionRoots₂

open FunctionFieldLFunctionRoots

def GaloisCharOfClosedFieldChar : Prop := ∀ (ka K k : Type) [Field ka] [Finite ka] [Field K] [Algebra ka K] [Field k] [IsAlgClosed k] [Algebra ka k], B.IsFunField ka K →
  ∀ (pi : B.HPlace ka K → Kˣ), (∀ V, B.IsUnif V (pi V : K)) → ∀ (M : Finset (B.HPlace ka K)) (χ : Ide ka K →* kˣ), IsHecke M χ → (∃ x0 ∉ M, x0.deg = 1) →
    ∃ η : HE.GK K →* kˣ, GalOf pi M χ η

theorem exists_injective_rootsOfUnity_padicAlgCl {k : Type} [Field k] (l : ℕ) [Fact l.Prime] (n : ℕ) (hn : 0 < n) :
    ∃ j : rootsOfUnity n k →* (PadicAlgCl l)ˣ, Function.Injective j := by
  have : NeZero n := ⟨hn.ne'⟩
  set m := Nat.card (rootsOfUnity n k)
  have hm : 0 < m := Nat.card_pos
  have : NeZero m := ⟨hm.ne'⟩
  have : NeZero (m : PadicAlgCl l) := ⟨by exact_mod_cast hm.ne'⟩
  have hc : Nat.card (rootsOfUnity m (PadicAlgCl l)) = m := HasEnoughRootsOfUnity.natCard_rootsOfUnity _ m
  let ι := mulEquivOfCyclicCardEq (G := rootsOfUnity n k) (G' := rootsOfUnity m (PadicAlgCl l)) hc.symm
  exact ⟨(rootsOfUnity m (PadicAlgCl l)).subtype.comp ι.toMonoidHom,
    (Subgroup.subtype_injective _).comp ι.injective⟩

theorem galoisCharOfClosedFieldChar_conditional (hB : FunctionFieldLFunctionRoots.HeckeCharacterHasGaloisCharacter) : GaloisCharOfClosedFieldChar := by
  intro ka K k _ _ _ _ _ _ _ hK pi hpi M χ hχ hx
  obtain ⟨x0, hx0M, hx0d⟩ := hx
  obtain ⟨p, hcp⟩ := CharP.exists ka
  have hp : p.Prime := (CharP.char_is_prime_or_zero ka p).resolve_right (CharP.char_ne_zero_of_finite ka p)
  obtain ⟨l, hl1, hl⟩ := Nat.exists_infinite_primes (p + 1)
  have : Fact l.Prime := ⟨hl⟩
  have hlp : l ≠ p := by omega
  obtain ⟨n, hn0, hnχ⟩ := hχ.1
  obtain ⟨j, hj⟩ := exists_injective_rootsOfUnity_padicAlgCl (k := k) l n hn0
  let χ' : Ide ka K →* rootsOfUnity n k := χ.codRestrict (rootsOfUnity n k) (fun x => (mem_rootsOfUnity _ _).2 (hnχ x))
  let χl : Ide ka K →* (PadicAlgCl l)ˣ := j.comp χ'
  have key : ∀ x, χ x = 1 → χl x = 1 := by
    intro x hx
    have : χ' x = 1 := Subtype.ext hx
    simp only [χl, MonoidHom.comp_apply, this, map_one]
  have hln : ∀ x, χl x ^ n = 1 := fun x => by rw [← map_pow]; exact key _ (by rw [map_pow]; exact hnχ x)
  have hHk : IsHecke M χl := ⟨⟨n, hn0, hln⟩,
    fun x hx => key x (hχ.2.1 x hx), fun x hU hM' => key x (hχ.2.2 x hU hM')⟩
  set c := χl (piE pi (Finsupp.single x0 1)) with hcdef
  have hf : 0 < orderOf c := orderOf_pos_iff.2 (isOfFinOrder_iff_pow_eq_one.2 ⟨n, hn0, hln _⟩)
  set δ := ideleDegreeChar hK pi hpi c with hδdef
  have hχ' : IsHecke M (χl * δ) := by
    refine ⟨⟨n * orderOf c, Nat.mul_pos hn0 hf, fun x => ?_⟩, fun x hx => ?_, fun x hU hM => ?_⟩
    · rw [MonoidHom.mul_apply, mul_pow, pow_mul, hln x, one_pow, one_mul, mul_comm, pow_mul,
        ideleDegreeChar_pow c (pow_orderOf_eq_one c) x, one_pow]
    · obtain ⟨b, hb⟩ := hx
      rw [MonoidHom.mul_apply, hHk.2.1 x ⟨b, hb⟩, ideleDegreeChar_cst c hb, one_mul]
    · rw [MonoidHom.mul_apply, hHk.2.2 x hU hM, ideleDegreeChar_allU c hU, one_mul]
  have hTχ' : TrivAt x0 (χl * δ) := by
    intro x hx
    obtain ⟨k', u, hu, hu0, rfl⟩ := local_idele_eq_uniformizer_pow_mul_unit hK hpi x0 x hx
    have h1 : (χl * δ) (piE pi (Finsupp.single x0 1)) = 1 := by
      rw [MonoidHom.mul_apply, ideleDegreeChar_pi, hx0d, ← hcdef, Nat.cast_one, zpow_neg, zpow_one,
        mul_inv_cancel]
    have h2 : (χl * δ) u = 1 := by
      rw [MonoidHom.mul_apply, hHk.2.2 u hu (fun v hv => by
        rw [hu0 v (fun h => hx0M (h ▸ hv))]; simp), ideleDegreeChar_allU c hu, one_mul]
    rw [map_mul, map_zpow, h1, h2, one_zpow, one_mul]
  obtain ⟨et1, -, -, hG1, -⟩ := hB l p hp hlp ka K hK pi hpi M x0 (χl * δ) hx0M hx0d hχ' hTχ'
  obtain ⟨et0, -, h0open, h0in, h0fr⟩ :=
    existsDegreeCharacter_holds l p hp ka K hK (orderOf c) hf c⁻¹ (orderOf_inv c)
  obtain ⟨θ, hθ⟩ := exists_monoidHom_units_leftInverse_of_injective (rootsOfUnity n k) j hj
  let et := et1 * et0⁻¹
  have hetk : et1.ker ⊓ et0.ker ≤ et.ker := by
    intro g hg
    simp only [Subgroup.mem_inf, MonoidHom.mem_ker] at hg ⊢
    simp [et, hg.1, hg.2]
  refine ⟨θ.comp et, ?_, ?_, ?_⟩
  · refine Subgroup.isOpen_mono (H₁ := et1.ker ⊓ et0.ker) (fun g hg => ?_) ?_
    · have := hetk hg
      simp only [MonoidHom.mem_ker] at this ⊢
      rw [MonoidHom.comp_apply, this, map_one]
    · rw [Subgroup.coe_inf]
      exact hG1.1.inter h0open
  · intro w hw hM i hi
    rw [MonoidHom.comp_apply]
    have : et i = 1 := by
      simp [et, hG1.2.1 w hw hM i hi, h0in w hw i hi]
    rw [this, map_one]
  · intro x hxM g hg
    have he : et g = χl (piE pi (Finsupp.single x 1)) := by
      simp only [et, MonoidHom.mul_apply, MonoidHom.inv_apply, hG1.2.2 x hxM g hg, h0fr x g hg,
        inv_pow, inv_inv]
      rw [hδdef, ideleDegreeChar_pi, zpow_neg, zpow_natCast]
      group
    rw [MonoidHom.comp_apply, he]
    show θ (j (χ' _)) = _
    rw [hθ]
    rfl

end FunctionFieldLFunctionRoots₂
end G
end PadicSections
