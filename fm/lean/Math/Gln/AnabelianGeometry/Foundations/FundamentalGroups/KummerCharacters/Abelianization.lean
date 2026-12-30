import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.KummerCharacters.Statement02
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.KummerCharacters.Main
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.GenusZeroUniqueness.KummerCharacterContinuity

noncomputable section

namespace PadicSections
namespace G
namespace GenusZeroPrimeToP

open B HR

namespace ContinuousDualCharacters

theorem cont_of_ker {G H : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [Group H]
    [TopologicalSpace H] [DiscreteTopology H] (f : G →* H) (h : IsOpen (f.ker : Set G)) :
    Continuous f := by
  rw [continuous_discrete_rng]
  intro b
  by_cases hb : ∃ a, f a = b
  · obtain ⟨a, rfl⟩ := hb
    have : f ⁻¹' {f a} = (fun x => a⁻¹ * x) ⁻¹' (f.ker : Set G) := by
      ext x
      simp only [Set.mem_preimage, Set.mem_singleton_iff, SetLike.mem_coe, MonoidHom.mem_ker,
        map_mul, map_inv, inv_mul_eq_one]
      exact eq_comm
    rw [this]; exact h.preimage (continuous_const.mul continuous_id)
  · have : f ⁻¹' {b} = ∅ := by
      ext x; simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_empty_iff_false, iff_false]
      exact fun hx => hb ⟨x, hx⟩
    rw [this]; exact isOpen_empty

theorem ker_open {G H : Type} [Group G] [TopologicalSpace G] [Group H]
    [TopologicalSpace H] [DiscreteTopology H] (f : G →* H) (hf : Continuous f) :
    IsOpen (f.ker : Set G) := by
  have : (f.ker : Set G) = f ⁻¹' {1} := by ext x; simp [MonoidHom.mem_ker]
  rw [this]; exact (isOpen_discrete _).preimage hf

theorem lift_one {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] (l : ℕ)
    (hl : l.Prime) (P : G → Prop)
    (H1 : ∀ χ : G →* Multiplicative (ZMod l), IsOpen (χ.ker : Set G) → (∀ g, P g → χ g = 1) → χ = 1)
    (c : ℕ) (ψ : G →* Multiplicative (ZMod (l ^ c))) (hψ : IsOpen (ψ.ker : Set G))
    (hP : ∀ g, P g → ψ g = 1) : ψ = 1 := by
  have : NeZero (l ^ c) := ⟨pow_ne_zero _ hl.ne_zero⟩
  have key : ∀ k, k ≤ c → ∀ σ, l ^ k ∣ (Multiplicative.toAdd (ψ σ)).val := by
    intro k
    induction k with
    | zero => intro _ σ; simp
    | succ k ih =>
      intro hk
      choose A hA using ih (by omega)
      have hlk : 0 < l ^ k := pow_pos hl.pos k
      have hc : l ^ c = l ^ k * l ^ (c - k) := by rw [← pow_add]; congr 1; omega
      have hdvd : l ∣ l ^ (c - k) := dvd_pow_self l (by omega)
      have hA0 : ∀ σ, ψ σ = 1 → A σ = 0 := by
        intro σ hσ
        have h1 := hA σ
        rw [hσ, toAdd_one, ZMod.val_zero] at h1
        rcases Nat.mul_eq_zero.mp h1.symm with h | h
        · exact absurd h hlk.ne'
        · exact h
      let χ : G →* Multiplicative (ZMod l) :=
        { toFun := fun σ => Multiplicative.ofAdd ((A σ : ℕ) : ZMod l)
          map_one' := by
            rw [hA0 1 (map_one ψ)]; simp
          map_mul' := by
            intro σ τ
            apply Multiplicative.toAdd.injective
            simp only [toAdd_ofAdd, toAdd_mul]
            have h1 := hA (σ * τ)
            rw [map_mul, toAdd_mul, ZMod.val_add, hA σ, hA τ, ← mul_add, hc,
              Nat.mul_mod_mul_left] at h1
            have h2 : A (σ * τ) = (A σ + A τ) % l ^ (c - k) :=
              (Nat.eq_of_mul_eq_mul_left hlk h1).symm
            rw [h2]
            have h3 := (ZMod.natCast_eq_natCast_iff' ((A σ + A τ) % l ^ (c - k)) (A σ + A τ) l).mpr
                (Nat.mod_mod_of_dvd _ hdvd)
            rw [h3]; push_cast; ring }
      have hχv : ∀ σ, Multiplicative.toAdd (χ σ) = ((A σ : ℕ) : ZMod l) := fun σ => rfl
      have hle : ψ.ker ≤ χ.ker := by
        intro σ hσ
        rw [MonoidHom.mem_ker] at hσ ⊢
        apply Multiplicative.toAdd.injective
        rw [hχv, hA0 σ hσ, toAdd_one, Nat.cast_zero]
      have hχ : χ = 1 := H1 χ (Subgroup.isOpen_mono hle hψ) (fun g hg => hle (hP g hg))
      intro σ
      have h1 : Multiplicative.toAdd (χ σ) = 0 := by rw [hχ]; rfl
      rw [hχv, ZMod.natCast_eq_zero_iff] at h1
      rw [hA σ, pow_succ]
      exact Nat.mul_dvd_mul_left _ h1
  ext σ
  have h1 := key c le_rfl σ
  have h2 : (Multiplicative.toAdd (ψ σ)).val = 0 := Nat.eq_zero_of_dvd_of_lt h1 (ZMod.val_lt _)
  rw [ZMod.val_eq_zero] at h2
  show ψ σ = 1
  apply Multiplicative.toAdd.injective
  rw [h2]; rfl

variable {G : Type} [Group G] {l : ℕ} [Fact l.Prime]

def mkC (c : ℕ) (φ : G →* Multiplicative ℤ_[l]) (t : ZMod (l ^ c)) :
    G →* Multiplicative (ZMod (l ^ c)) where
  toFun σ := Multiplicative.ofAdd (PadicInt.toZModPow c (Multiplicative.toAdd (φ σ)) * t)
  map_one' := by simp
  map_mul' := by
    intro σ τ
    apply Multiplicative.toAdd.injective
    simp only [map_mul, toAdd_mul, toAdd_ofAdd, map_add]
    ring

theorem mkC_apply (c : ℕ) (φ : G →* Multiplicative ℤ_[l]) (t : ZMod (l ^ c)) (σ : G) :
    Multiplicative.toAdd (mkC c φ t σ) = PadicInt.toZModPow c (Multiplicative.toAdd (φ σ)) * t := rfl

end ContinuousDualCharacters

open ContinuousDualCharacters in
theorem dualCharactersModPrimePower_holds : DualCharactersModPrimePower := by
  intro K _ l n a hl hlk hn hP x hx c hc
  have : Fact l.Prime := ⟨hl⟩
  obtain ⟨ζ, r, ch, hζ, -, hr, -, hact, -, hcomb, hin⟩ := kummerCharactersOfPuncturedLine_holds (HE.Cl K) l hlk n hn a hP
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

end GenusZeroPrimeToP
end G
end PadicSections
