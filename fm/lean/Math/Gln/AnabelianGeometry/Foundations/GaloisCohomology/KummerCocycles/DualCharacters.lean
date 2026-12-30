import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.KummerCharacters.Abelianization

noncomputable section

namespace PadicSections
namespace G
namespace PuncturedLineFrobeniusOrbits

open B HR GenusZeroPrimeToP

def InertiaGeneratorsAbelianization : Prop :=
  ∀ (k' : Type) [Field k'] [IsAlgClosed k'] (l n : ℕ) (a : Fin n → Option k'), l.Prime → (l : k') ≠ 0 →
    3 ≤ n → HR.PtNorm a → ∀ x : Fin n → HR.MarkedLineGaloisGroup l a,
    (∀ i, ∃ W : towerPlace k' (RatFunc k') (AlgebraicClosure (RatFunc k')) l (HR.ptS a),
      twOverSet k' (RatFunc k') {V | HR.OverPt (a i) V} _ W.1 ∧
      (Subgroup.zpowers (x i)).topologicalClosure = twStab W) →
    ∀ c : ℕ, 1 ≤ c →
      (∃ δ : Fin n → (HR.MarkedLineGaloisGroup l a →* Multiplicative (ZMod (l ^ c))), (∀ i, Continuous (δ i)) ∧
        ∀ i m : Fin n, i.1 ≠ 2 → m.1 ≠ 2 →
          δ i (x m) = Multiplicative.ofAdd (if i = m then (1 : ZMod (l ^ c)) else 0)) ∧
      ∀ χ χ' : HR.MarkedLineGaloisGroup l a →* Multiplicative (ZMod (l ^ c)), Continuous χ → Continuous χ' →
        (∀ m : Fin n, m.1 ≠ 2 → χ (x m) = χ' (x m)) → χ = χ'

open ContinuousDualCharacters in
theorem inertiaGeneratorsAbelianization_holds : InertiaGeneratorsAbelianization := by
  intro k' _ _ l n a hl hlk hn hP x hx c hc
  have : Fact l.Prime := ⟨hl⟩
  obtain ⟨ζ, r, ch, hζ, -, hr, -, hact, -, hcomb, hin⟩ := kummerCharactersOfPuncturedLine_holds k' l hlk n hn a hP
  choose W hW hWx using hx
  have hxW : ∀ m, x m ∈ twStab (W m) := fun m => by
    rw [← hWx m]; exact Subgroup.le_topologicalClosure _ (Subgroup.mem_zpowers _)
  choose e he1 he2 he3 using fun m => hin m (W m) (hW m) (x m) (hxW m)
  have heU : ∀ m, IsUnit (e m) := fun m => (he3 m).mpr (hWx m)
  have hval : ∀ (i : {i : Fin n // i.1 ≠ 2}) (m : Fin n), m.1 ≠ 2 →
      Multiplicative.toAdd (ch i (x m)) = if i.1 = m then e m else 0 := by
    intro i m hm
    rw [he1 m i]; simp [hm]
  have hn2 : 2 < n := by omega
  have hfin : ∀ j : {i : Fin n // i.1 ≠ 2}, ∃ cj, a j.1 = some cj := by
    intro j
    apply Option.ne_none_iff_exists'.mp
    intro h
    have h2 : a ⟨2, hn2⟩ = none := ((hP.2 ⟨2, hn2⟩).2.2 rfl)
    exact j.2 (congrArg Fin.val (hP.1 (h.trans h2.symm)))
  have H1 : ∀ χ : HR.MarkedLineGaloisGroup l a →* Multiplicative (ZMod l), IsOpen (χ.ker : Set (HR.MarkedLineGaloisGroup l a)) →
      (∀ g, (∃ m : Fin n, m.1 ≠ 2 ∧ g = x m) → χ g = 1) → χ = 1 := by
    intro χ hχ hk
    obtain ⟨v, hv⟩ := hcomb χ hχ
    have hv0 : ∀ j, v j = 0 := by
      intro j
      have h1 := hv (x j.1)
      rw [hk _ ⟨j.1, j.2, rfl⟩, toAdd_one] at h1
      have h2 : ∀ i, v i * PadicInt.toZMod (Multiplicative.toAdd (ch i (x j.1))) =
          if i = j then v j * PadicInt.toZMod (e j.1) else 0 := by
        intro i
        rw [hval i j.1 j.2]
        by_cases h : i = j
        · subst h; simp
        · have h' : i.1 ≠ j.1 := fun h' => h (Subtype.ext h')
          simp [h, h']
      simp only [h2, Finset.sum_ite_eq', Finset.mem_univ, if_true] at h1
      have hu : IsUnit (PadicInt.toZMod (e j.1)) := (heU j.1).map _
      exact hu.mul_left_eq_zero.mp h1.symm
    ext σ
    apply Multiplicative.toAdd.injective
    rw [hv σ]
    simp [hv0]
  let chx : Fin n → (HR.MarkedLineGaloisGroup l a →* Multiplicative ℤ_[l]) := fun i =>
    if h : i.1 ≠ 2 then ch ⟨i, h⟩ else 1
  let δ : Fin n → (HR.MarkedLineGaloisGroup l a →* Multiplicative (ZMod (l ^ c))) := fun i =>
    mkC c (chx i) (PadicInt.toZModPow c (e i))⁻¹
  refine ⟨⟨δ, ?_, ?_⟩, ?_⟩
  · intro i
    apply cont_of_ker
    by_cases hi : i.1 ≠ 2
    · obtain ⟨ci, hci⟩ := hfin ⟨i, hi⟩
      have ho := KummerCharacterContinuity.isOpen_ker_kummer_toZModPow (hζ c) (r ⟨i, hi⟩ c) ci (hr ⟨i, hi⟩ ci hci c) (ch ⟨i, hi⟩)
        (fun σ => hact ⟨i, hi⟩ σ c)
      have hu : IsUnit (PadicInt.toZModPow c (e i)) := (heU i).map _
      have hinv := ZMod.mul_inv_of_unit _ hu
      have : ((δ i).ker : Set (HR.MarkedLineGaloisGroup l a)) =
          {σ : HR.MarkedLineGaloisGroup l a | PadicInt.toZModPow c (Multiplicative.toAdd (ch ⟨i, hi⟩ σ)) = 0} := by
        ext σ
        simp only [SetLike.mem_coe, MonoidHom.mem_ker, Set.mem_ofPred_eq]
        rw [← Multiplicative.toAdd.injective.eq_iff, toAdd_one]
        show PadicInt.toZModPow c (Multiplicative.toAdd (chx i σ)) * (PadicInt.toZModPow c (e i))⁻¹ = 0 ↔ _
        simp only [chx, dif_pos hi]
        constructor
        · intro h0
          calc PadicInt.toZModPow c (Multiplicative.toAdd (ch ⟨i, hi⟩ σ))
              = PadicInt.toZModPow c (Multiplicative.toAdd (ch ⟨i, hi⟩ σ)) *
                  (PadicInt.toZModPow c (e i))⁻¹ * PadicInt.toZModPow c (e i) := by
                rw [mul_assoc, mul_comm _ (PadicInt.toZModPow c (e i)), hinv, mul_one]
            _ = 0 := by rw [h0, zero_mul]
        · intro h0; rw [h0, zero_mul]
      rw [this]; exact ho
    · have : (δ i).ker = ⊤ := by
        rw [eq_top_iff]
        intro σ _
        rw [MonoidHom.mem_ker]
        apply Multiplicative.toAdd.injective
        show PadicInt.toZModPow c (Multiplicative.toAdd (chx i σ)) * (PadicInt.toZModPow c (e i))⁻¹ = 0
        simp only [chx, dif_neg hi, MonoidHom.one_apply, toAdd_one, map_zero, zero_mul]
      rw [this]; exact isOpen_univ
  · intro i m hi hm
    apply Multiplicative.toAdd.injective
    show PadicInt.toZModPow c (Multiplicative.toAdd (chx i (x m))) * (PadicInt.toZModPow c (e i))⁻¹ = _
    simp only [chx, dif_pos hi]
    rw [hval ⟨i, hi⟩ m hm, toAdd_ofAdd]
    by_cases h : i = m
    · subst h
      simp only [if_true]
      exact ZMod.mul_inv_of_unit _ ((heU i).map _)
    · have h' : ¬ ((⟨i, hi⟩ : {i : Fin n // i.1 ≠ 2}).1 = m) := h
      simp [h']
  · intro χ χ' hχ hχ' hagree
    have hψ := lift_one l hl (fun g => ∃ m : Fin n, m.1 ≠ 2 ∧ g = x m) H1 c (χ * χ'⁻¹)
      (ker_open _ (hχ.mul hχ'.inv))
      (by
        rintro g ⟨m, hm, rfl⟩
        rw [MonoidHom.mul_apply, MonoidHom.inv_apply, hagree m hm, mul_inv_cancel])
    ext σ
    have := congrArg (fun f : HR.MarkedLineGaloisGroup l a →* Multiplicative (ZMod (l ^ c)) => f σ) hψ
    simp only [MonoidHom.mul_apply, MonoidHom.inv_apply, MonoidHom.one_apply] at this
    have h2 := congrArg Multiplicative.toAdd this
    rw [toAdd_mul, toAdd_inv, toAdd_one, ← sub_eq_add_neg, sub_eq_zero] at h2
    exact Multiplicative.toAdd.injective h2


end PuncturedLineFrobeniusOrbits
end G
end PadicSections
