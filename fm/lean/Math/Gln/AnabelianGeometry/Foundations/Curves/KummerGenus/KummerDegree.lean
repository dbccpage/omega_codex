import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.KummerGenus.Generators
import Gln.AnabelianGeometry.Foundations.Curves.KummerGenus.TowerLemmas
import Gln.AnabelianGeometry.Foundations.Curves.KummerGenus.ChainLayers
import Gln.AnabelianGeometry.Foundations.Curves.KummerGenus.KummerDescent
import Gln.AnabelianGeometry.Foundations.Curves.KummerGenus.KummerDegreeLemmas

noncomputable section

namespace PadicSections
namespace G

open IntermediateField

theorem exists_mul_prod_pow_mem_pow_of_root_mem_layer {L M : Type} [Field L] [Field M] [Algebra L M] {l : ℕ} (hl : l.Prime)
    (N : IntermediateField L M) (ζ : N) (hζ : IsPrimitiveRoot ζ l) {m : ℕ} (y : Fin m → M)
    (f : Fin m → Nˣ) (hy : ∀ i, y i ^ l = ((f i : N) : M)) (hind : IsIndependentModPowers l f) :
    ∀ i ≤ m, N.relfinrank (kummerLayer N y i) = l ^ i ∧
      ∀ (a : Nˣ) (u : M), u ∈ kummerLayer N y i → u ^ l = ((a : N) : M) →
        ∃ c : Fin m → ℕ, (∀ j : Fin m, i ≤ (j : ℕ) → c j = 0) ∧ a * ∏ j, f j ^ c j ∈ twPow N l := by
  have hNle : ∀ j, N ≤ kummerLayer N y j := fun j => le_sup_left
  have hζM : IsPrimitiveRoot ((ζ : N) : M) l := hζ.map_of_injective N.val.injective
  intro i
  induction i with
  | zero =>
    intro _
    refine ⟨by rw [kummerLayer_zero, relfinrank_self, pow_zero], ?_⟩
    intro a u hu hua
    rw [kummerLayer_zero] at hu
    refine ⟨0, fun _ _ => rfl, ?_⟩
    simp only [Pi.zero_apply, pow_zero, Finset.prod_const_one, mul_one]
    have hu0 : (⟨u, hu⟩ : N) ≠ 0 := by
      intro h
      have h' : u = 0 := congrArg Subtype.val h
      rw [h', zero_pow hl.ne_zero] at hua
      exact a.ne_zero (Subtype.ext hua.symm)
    refine ⟨Units.mk0 _ hu0, ?_⟩
    apply Units.ext
    apply Subtype.ext
    change ((⟨u, hu⟩ : N) ^ l : M) = ((a : N) : M)
    exact hua
  | succ i ih =>
    intro hi
    obtain ⟨hdegi, hrep⟩ := ih (by omega)
    have him : i < m := by omega
    let ii : Fin m := ⟨i, him⟩
    have hsucc := kummerLayer_succ N y i him
    have hζi : ((ζ : N) : M) ∈ kummerLayer N y i := hNle i ζ.2
    have hwK : y ii ^ l ∈ kummerLayer N y i := by rw [hy]; exact hNle i (f ii : N).2
    have hdl : (kummerLayer N y i).relfinrank (kummerLayer N y (i + 1)) = l := by
      rw [hsucc]
      rcases relfinrank_adjoin_root_eq_one_or_prime hl (kummerLayer N y i) hζM hζi hwK with h | h
      · exfalso
        have hle := relfinrank_eq_one_iff.1 h
        have hw : y ii ∈ kummerLayer N y i := hle (subset_adjoin L _ (Or.inr rfl))
        obtain ⟨c, hc0, hc⟩ := hrep (f ii) (y ii) hw (hy ii)
        have h2 := hind (fun j => c j + if j = ii then 1 else 0) (by
          rw [prod_pow_add_ite, pow_one, mul_comm]; exact hc) ii
        simp only [hc0 ii (le_refl _), zero_add] at h2
        exact hl.one_lt.ne' (Nat.dvd_one.1 h2)
      · exact h
    refine ⟨?_, ?_⟩
    · rw [← relfinrank_mul_relfinrank (hNle i) (kummerLayer_le_succ N y i), hdegi, hdl, pow_succ]
    · intro a u hu hua
      have hu0 : u ≠ 0 := by
        intro h
        rw [h, zero_pow hl.ne_zero] at hua
        exact a.ne_zero (Subtype.ext hua.symm)
      have hfr : Module.finrank (kummerLayer N y i) (adjoin (kummerLayer N y i) {y ii}) = l := by
        rw [← relfinrank_adjoin_union_eq_finrank_adjoin, ← hsucc]; exact hdl
      have hu' : u ∈ adjoin (kummerLayer N y i) {y ii} := by
        have : u ∈ (adjoin (kummerLayer N y i) {y ii}).restrictScalars L := by
          rw [restrictScalars_adjoin, ← hsucc]; exact hu
        exact this
      have hζi' : IsPrimitiveRoot (⟨(ζ : M), hζi⟩ : kummerLayer N y i) l :=
        IsPrimitiveRoot.of_map_of_injective (f := (kummerLayer N y i).val) hζM
          (kummerLayer N y i).val.injective
      obtain ⟨k, hk, c, huc⟩ := exists_eq_mul_pow_of_pow_eq_algebraMap (K := kummerLayer N y i) hl hζi'
        (b := ⟨y ii ^ l, hwK⟩) rfl hfr hu' hu0 (a := ⟨((a : N) : M), hNle i (a : N).2⟩) hua
      let a' : Nˣ := a * (f ii)⁻¹ ^ k
      have hfi0 : ((f ii : N) : M) ≠ 0 := by
        intro h; exact (f ii).ne_zero (Subtype.ext h)
      have hcl : ((c : kummerLayer N y i) : M) ^ l = ((a' : N) : M) := by
        have e1 : ((a' : N) : M) = ((a : N) : M) * (((f ii : N) : M)⁻¹) ^ k := by
          simp [a']
        rw [e1, ← hua, huc, mul_pow, ← pow_mul, mul_comm k l, pow_mul, hy ii, inv_pow,
          mul_inv_cancel_right₀ (pow_ne_zero _ hfi0)]
        rfl
      obtain ⟨c0, hc00, hc0⟩ := hrep a' _ c.2 hcl
      refine ⟨fun j => c0 j + if j = ii then (l - k) else 0, ?_, ?_⟩
      · intro j hj
        have h1 : c0 j = 0 := hc00 j (by omega)
        have h2 : j ≠ ii := by
          intro h; rw [h] at hj; change i + 1 ≤ i at hj; omega
        simp [h1, h2]
      · rw [prod_pow_add_ite]
        have hl' : f ii ^ l = f ii ^ k * f ii ^ (l - k) := by rw [← pow_add]; congr 1; omega
        have heq : a * ((∏ j, f j ^ c0 j) * f ii ^ (l - k)) = (a' * ∏ j, f j ^ c0 j) * f ii ^ l := by
          rw [hl']
          simp only [a', inv_pow]
          have : (a * (f ii ^ k)⁻¹ * ∏ j, f j ^ c0 j) * (f ii ^ k * f ii ^ (l - k)) =
              a * ((∏ j, f j ^ c0 j) * f ii ^ (l - k)) * ((f ii ^ k)⁻¹ * f ii ^ k) := by ac_rfl
          rw [this, inv_mul_cancel, mul_one]
        rw [heq]
        exact (twPow N l).mul_mem hc0 (pow_mem_twPow l (f ii))

theorem kummerDegreeOfIndependent_holds : KummerDegreeOfIndependent := by
  intro L M _ _ _ l hl N ζ hζ m y f hy hind
  exact (exists_mul_prod_pow_mem_pow_of_root_mem_layer hl N ζ hζ y f hy hind m le_rfl).1

end G
end PadicSections
