import Mathlib
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GaussFields.AlmostPurity.Structure.Statement

namespace AbsoluteGrothendieck.GaussFields.AlmostPurity₂

open Polynomial Classical

theorem exists_radical_of_isPGroup_galois {N F : Type*} [Field N] [Field F] [Algebra F N] [FiniteDimensional F N]
    [IsGalois F N] (p : ℕ) [hp : Fact p.Prime] (hG : IsPGroup p (N ≃ₐ[F] N))
    (h1 : Module.finrank F N ≠ 1) (ζ : F) (hζ : IsPrimitiveRoot ζ p) :
    ∃ y : N, y ^ p ∈ Set.range (algebraMap F N) ∧ y ∉ Set.range (algebraMap F N) := by
  obtain ⟨n, hn⟩ := hG.exists_card_eq
  have hn0 : n ≠ 0 := by
    rintro rfl
    apply h1
    rw [← IsGalois.card_aut_eq_finrank, hn, pow_zero]
  obtain ⟨H, hH⟩ := Sylow.exists_subgroup_card_pow_prime (G := N ≃ₐ[F] N) p (n := n - 1)
    (by rw [hn]; exact pow_dvd_pow p (Nat.sub_le n 1))
  have hidx : H.index = p := by
    have h := H.card_mul_index
    rw [hH, hn] at h
    have h' : p ^ (n - 1) * H.index = p ^ (n - 1) * p := by
      rw [h, ← pow_succ, Nat.sub_add_cancel (Nat.pos_of_ne_zero hn0)]
    exact Nat.eq_of_mul_eq_mul_left (pow_pos hp.out.pos _) h'
  have hnorm : H.Normal := Subgroup.normal_of_index_eq_minFac_card (by
    rw [hidx, hn, Nat.Prime.pow_minFac hp.out hn0])
  set M := IntermediateField.fixedField H
  have hcardM : Nat.card (M ≃ₐ[F] M) = p := by
    rw [← Nat.card_congr (IsGalois.normalAutEquivQuotient H).toEquiv, ← Subgroup.index, hidx]
  have hfrM : Module.finrank F M = p := by
    rw [← IsGalois.card_aut_eq_finrank, hcardM]
  have : IsCyclic (M ≃ₐ[F] M) := isCyclic_of_prime_card hcardM
  have hK : (primitiveRoots (Module.finrank F M) F).Nonempty := by
    rw [hfrM]
    exact ⟨ζ, (mem_primitiveRoots hp.out.pos).mpr hζ⟩
  obtain ⟨α, ⟨c, hc⟩, htop⟩ := exists_root_adjoin_eq_top_of_isCyclic F M hK
  refine ⟨(α : N), ⟨c, ?_⟩, ?_⟩
  · rw [← hfrM]
    have := congrArg (fun z : M => (z : N)) hc
    simpa using this
  · rintro ⟨d, hd⟩
    have hα : α = algebraMap F M d := Subtype.ext (by simpa using hd.symm)
    have hbot : IntermediateField.adjoin F {α} = ⊥ := by
      rw [IntermediateField.adjoin_simple_eq_bot_iff, IntermediateField.mem_bot, hα]
      exact ⟨d, rfl⟩
    rw [hbot] at htop
    have := IntermediateField.bot_eq_top_iff_finrank_eq_one.mp htop
    rw [hfrM] at this
    exact hp.out.one_lt.ne' this

theorem exists_isRadicalTower_of_isPGroup {N : Type} [Field N] (p : ℕ) [hp : Fact p.Prime] :
    ∀ (n : ℕ) (L : Subfield N) [FiniteDimensional L N] [IsGalois L N],
      Module.finrank L N = n → IsPGroup p (N ≃ₐ[L] N) → (∃ ζ ∈ L, IsPrimitiveRoot ζ p) →
      ∃ (r : ℕ) (F : ℕ → Subfield N) (y : ℕ → N), isRadicalTower p L r F y := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro L _ _ hn hG hζex
  obtain ⟨ζ, hζL, hζ⟩ := hζex
  by_cases h1 : Module.finrank L N = 1
  · have htop : L = ⊤ := by
      ext x
      simp only [Subfield.mem_top, iff_true]
      have hbt : (⊥ : IntermediateField L N) = ⊤ :=
        IntermediateField.bot_eq_top_iff_finrank_eq_one.mpr h1
      have hx : x ∈ (⊥ : IntermediateField L N) := hbt ▸ IntermediateField.mem_top
      rw [IntermediateField.mem_bot] at hx
      obtain ⟨c, rfl⟩ := hx
      exact c.2
    exact ⟨0, fun _ => L, fun _ => 0, rfl, htop,
      fun j _ => ⟨le_rfl, inferInstance, inferInstance⟩,
      fun j hj => absurd hj (Nat.not_lt_zero _)⟩
  · have hζ' : IsPrimitiveRoot (⟨ζ, hζL⟩ : L) p :=
      IsPrimitiveRoot.of_map_of_injective (f := L.subtype) hζ Subtype.val_injective
    obtain ⟨y, ⟨c, hc⟩, hy⟩ := exists_radical_of_isPGroup_galois (F := L) p hG h1 _ hζ'
    set E := IntermediateField.adjoin L {y} with hEdef
    set L' : Subfield N := E.toSubfield with hL'def
    have : FiniteDimensional L' N := inferInstanceAs (FiniteDimensional E N)
    have : IsGalois L' N := inferInstanceAs (IsGalois E N)
    have hLL' : L ≤ L' := fun x hx => E.algebraMap_mem ⟨x, hx⟩
    have hmul := Module.finrank_mul_finrank L E N
    have hE1 : Module.finrank L E ≠ 1 := by
      rw [Ne, IntermediateField.finrank_eq_one_iff, IntermediateField.adjoin_simple_eq_bot_iff,
        IntermediateField.mem_bot]
      rintro ⟨d, hd⟩
      exact hy ⟨d, hd⟩
    have hEpos : 0 < Module.finrank L E := Module.finrank_pos
    have hNpos : 0 < Module.finrank E N := Module.finrank_pos
    have hfr : Module.finrank L' N < n := by
      show Module.finrank E N < n
      rw [← hn, ← hmul]
      calc Module.finrank E N = 1 * Module.finrank E N := (one_mul _).symm
        _ < Module.finrank L E * Module.finrank E N :=
          Nat.mul_lt_mul_of_pos_right (by omega) hNpos
    have hG' : IsPGroup p (N ≃ₐ[L'] N) := by
      show IsPGroup p (N ≃ₐ[E] N)
      obtain ⟨k, hk⟩ := hG.exists_card_eq
      apply IsPGroup.of_card_dvd_pow (n := k)
      rw [IsGalois.card_aut_eq_finrank, ← hk, IsGalois.card_aut_eq_finrank, ← hmul]
      exact Dvd.intro_left _ rfl
    obtain ⟨r, F, y', h0, hFtop, hall, hstep⟩ := ih _ hfr L' rfl hG' ⟨ζ, hLL' hζL, hζ⟩
    refine ⟨r + 1, fun j => match j with | 0 => L | j + 1 => F j,
      fun j => match j with | 0 => y | j + 1 => y' j, rfl, hFtop, ?_, ?_⟩
    · intro j hj
      match j with
      | 0 => exact ⟨le_rfl, inferInstance, inferInstance⟩
      | j + 1 =>
        obtain ⟨a, b, d⟩ := hall j (by omega)
        exact ⟨hLL'.trans (h0 ▸ a), b, d⟩
    · intro j hj
      match j with
      | 0 =>
        refine ⟨?_, ?_, ?_⟩
        · show y ^ p ∈ L
          rw [← hc]
          exact c.2
        · show y ∉ L
          intro hyL
          exact hy ⟨⟨y, hyL⟩, rfl⟩
        · show ((IntermediateField.adjoin L {y} : IntermediateField L N) : Set N) = (F 0 : Set N)
          rw [h0]
          rfl
      | j + 1 => exact hstep j (by omega)

theorem pGroupKummerTowerExists_thm : pGroupKummerTowerExists := by
  intro N _ p _ L _ _ hG hζ
  exact exists_isRadicalTower_of_isPGroup p _ L rfl hG hζ

end AbsoluteGrothendieck.GaussFields.AlmostPurity₂
