import Gln.AutomorphicForms.GeneralLinear.ConverseTheoremPreliminaries.SimpleSupercuspidalTypes

namespace GeneralLinearForms.Proofs₂.EchelonForm

open Finset Module

theorem sum_lt {K : Type} [NormedField K] [IsUltrametricDist K] {ι : Type} (s : Finset ι) (f : ι → K)
    (R : ℝ) (hR : 0 < R) (h : ∀ i ∈ s, ‖f i‖ < R) : ‖∑ i ∈ s, f i‖ < R := by
  rcases s.eq_empty_or_nonempty with rfl | hs
  · simpa using hR
  · obtain ⟨i, hi, hle⟩ := IsUltrametricDist.exists_norm_finsetSum_le_of_nonempty hs f
    exact hle.trans_lt (h i hi)

def Lead {K : Type} [NormedField K] {m : ℕ} (w : Fin m → ℝ) (V : Submodule K (Fin m → K)) (a : Fin m) : Prop :=
  ∃ x ∈ V, x a = 1 ∧ ∀ b ≠ a, ‖x b‖ * w b < w a

theorem lead_of {K : Type} [NormedField K] {m : ℕ} (w : Fin m → ℝ) (V : Submodule K (Fin m → K))
    (hw : ∀ a, 0 < w a) (hg : ∀ a b (s t : K), s ≠ 0 → ‖s‖ * w a = ‖t‖ * w b → a = b)
    (x : Fin m → K) (hxV : x ∈ V) (hx : x ≠ 0) :
    ∃ a, Lead w V a ∧ x a ≠ 0 ∧ ∀ b ≠ a, ‖x b‖ * w b < ‖x a‖ * w a := by
  obtain ⟨b0, hb0⟩ := Function.ne_iff.1 hx
  obtain ⟨a, -, ha⟩ := exists_max_image univ (fun b => ‖x b‖ * w b) ⟨b0, mem_univ _⟩
  have hpos : 0 < ‖x b0‖ * w b0 := mul_pos (norm_pos_iff.2 hb0) (hw b0)
  have hxa : x a ≠ 0 := by
    intro h
    have := ha b0 (mem_univ _)
    simp [h] at this
    linarith
  have hlt : ∀ b ≠ a, ‖x b‖ * w b < ‖x a‖ * w a := by
    intro b hb
    refine lt_of_le_of_ne (ha b (mem_univ _)) ?_
    intro he
    exact hb (hg a b (x a) (x b) hxa he.symm).symm
  refine ⟨a, ⟨(x a)⁻¹ • x, V.smul_mem _ hxV, ?_, ?_⟩, hxa, hlt⟩
  · simp [hxa]
  · intro b hb
    have hn : 0 < ‖x a‖ := norm_pos_iff.2 hxa
    have h1 := hlt b hb
    simp only [Pi.smul_apply, smul_eq_mul, norm_mul, norm_inv]
    rw [mul_assoc, inv_mul_lt_iff₀ hn]
    exact h1

theorem main : GeneralLinearForms.ConverseTheoremPreliminaries.UltrametricEchelonForm := by
  classical
  intro K _ _ m w V hw hg
  set I : Finset (Fin m) := univ.filter (fun a => Lead w V a) with hI
  have hX : ∀ a : I, ∃ x ∈ V, x a = 1 ∧ ∀ b ≠ (a : Fin m), ‖x b‖ * w b < w a :=
    fun a => (mem_filter.1 a.2).2
  choose X hXV hX1 hXl using hX
  let r : V →ₗ[K] (I → K) :=
    { toFun := fun x i => (x : Fin m → K) i
      map_add' := by intros; rfl
      map_smul' := by intros; rfl }
  have rinj : Function.Injective r := by
    refine (injective_iff_map_eq_zero r).2 ?_
    intro x hx
    by_contra h
    obtain ⟨a, ha, hxa, -⟩ := lead_of w V hw hg x.1 x.2 (fun h' => h (Subtype.ext h'))
    exact hxa (congr_fun hx ⟨a, mem_filter.2 ⟨mem_univ _, ha⟩⟩)
  let Y : I → V := fun a => ⟨X a, hXV a⟩
  have hli : LinearIndependent K Y := by
    rw [Fintype.linearIndependent_iff]
    intro g hg0 i
    by_contra hgi
    obtain ⟨a0, -, ha0⟩ := exists_max_image univ (fun a : I => ‖g a‖ * w a) ⟨i, mem_univ _⟩
    have hpos : 0 < ‖g a0‖ * w a0 :=
      lt_of_lt_of_le (mul_pos (norm_pos_iff.2 hgi) (hw i)) (ha0 i (mem_univ _))
    have hga0 : g a0 ≠ 0 := by intro h; simp [h] at hpos
    have hc := congr_arg (fun v : V => (v : Fin m → K) a0) hg0
    simp only [Submodule.coe_sum, Submodule.coe_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
      Submodule.coe_zero, Pi.zero_apply, Y] at hc
    rw [← add_sum_erase _ _ (mem_univ a0), hX1 a0, mul_one] at hc
    have hS : ‖∑ a ∈ univ.erase a0, g a * X a a0‖ < ‖g a0‖ := by
      refine sum_lt _ _ _ (norm_pos_iff.2 hga0) ?_
      intro a ha
      have hne : (a0 : Fin m) ≠ a := fun h => (ne_of_mem_erase ha) (Subtype.ext h.symm)
      by_cases hga : g a = 0
      · simpa [hga] using norm_pos_iff.2 hga0
      · rw [norm_mul]
        have h1 : ‖g a‖ * (‖X a a0‖ * w a0) < ‖g a‖ * w a :=
          mul_lt_mul_of_pos_left (hXl a a0 hne) (norm_pos_iff.2 hga)
        have h2 := ha0 a (mem_univ _)
        have h3 : ‖g a‖ * ‖X a a0‖ * w a0 < ‖g a0‖ * w a0 := by rw [mul_assoc]; linarith
        exact lt_of_mul_lt_mul_right h3 (hw a0).le
    have : g a0 = -∑ a ∈ univ.erase a0, g a * X a a0 := eq_neg_of_add_eq_zero_left hc
    rw [this, norm_neg] at hS
    exact lt_irrefl _ hS
  have h1 : I.card ≤ finrank K V := by simpa using hli.fintype_card_le_finrank
  have h2 : finrank K V ≤ I.card := by simpa using LinearMap.finrank_le_finrank_of_injective rinj
  have rsurj : Function.Surjective r :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (by simp; omega)).1 rinj
  choose e he using fun c : I => rsurj (Pi.single c 1)
  have hEI : ∀ (c : I) (a : Fin m) (h : a ∈ I), (e c : Fin m → K) a = if a = (c : Fin m) then 1 else 0 := by
    intro c a h
    have := congr_fun (he c) ⟨a, h⟩
    change (e c : Fin m → K) a = _ at this
    rw [this, Pi.single_apply]
    simp [Subtype.ext_iff]
  have hE : ∀ (c : I) (b : Fin m), b ≠ (c : Fin m) → ‖(e c : Fin m → K) b‖ * w b < w c := by
    intro c b hb
    have hc1 : (e c : Fin m → K) c = 1 := by rw [hEI c c c.2]; simp
    have hne : (e c : Fin m → K) ≠ 0 := fun h => by simp [h] at hc1
    obtain ⟨a, ha, hea, hlt⟩ := lead_of w V hw hg _ (e c).2 hne
    have haI : a ∈ I := mem_filter.2 ⟨mem_univ _, ha⟩
    have hac : a = (c : Fin m) := by
      by_contra hac; exact hea (by rw [hEI c a haI, if_neg hac])
    subst hac
    simpa [hc1] using hlt b hb
  have hexp : ∀ x : V, x = ∑ c : I, (x : Fin m → K) c • e c := by
    intro x
    apply rinj
    funext d
    rw [map_sum]
    simp only [map_smul, he, Finset.sum_apply, Pi.smul_apply, Pi.single_apply, smul_eq_mul, mul_ite,
      mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, if_true]
    rfl
  refine ⟨I, by omega, fun a ha => (mem_filter.1 ha).2, ?_⟩
  intro b hb
  have key : ∀ c : I, (fun a => if h : a ∈ I then -((e ⟨a, h⟩ : Fin m → K) b) else if a = b then 1 else 0) ⬝ᵥ
      (e c : Fin m → K) = 0 := by
    intro c
    simp only [dotProduct]
    have hpt : ∀ a, (if h : a ∈ I then -((e ⟨a, h⟩ : Fin m → K) b) else if a = b then 1 else 0) * (e c : Fin m → K) a
        = (if a = (c : Fin m) then -((e c : Fin m → K) b) else 0) + (if a = b then (e c : Fin m → K) b else 0) := by
      intro a
      by_cases haI : a ∈ I
      · have hab : a ≠ b := fun h => hb (h ▸ haI)
        rw [dif_pos haI, hEI c a haI, if_neg hab, add_zero]
        by_cases hac : a = c
        · have hc' : (⟨a, haI⟩ : I) = c := Subtype.ext hac
          rw [if_pos hac, if_pos hac, mul_one, hc']
        · rw [if_neg hac, if_neg hac, mul_zero]
      · rw [dif_neg haI]
        have hac : a ≠ (c : Fin m) := fun h => haI (h ▸ c.2)
        rw [if_neg hac, zero_add]
        by_cases hab : a = b
        · subst hab; rw [if_pos rfl, if_pos rfl, one_mul]
        · rw [if_neg hab, if_neg hab, zero_mul]
    rw [Finset.sum_congr rfl (fun a _ => hpt a)]
    simp [Finset.sum_add_distrib]
  refine ⟨fun a => if h : a ∈ I then -((e ⟨a, h⟩ : Fin m → K) b) else if a = b then 1 else 0, ?_, by simp [hb], ?_⟩
  · intro x hx
    have hx' : x = ∑ c : I, x c • (e c : Fin m → K) := by
      have := congr_arg Subtype.val (hexp ⟨x, hx⟩)
      simpa [Submodule.coe_sum] using this
    rw [hx', dotProduct_sum]
    refine Finset.sum_eq_zero (fun c _ => ?_)
    rw [dotProduct_smul, key c, smul_zero]
  · intro a hab
    by_cases haI : a ∈ I
    · simp only [dif_pos haI, norm_neg]
      exact hE ⟨a, haI⟩ b (Ne.symm hab)
    · simp [haI, hab]
      exact hw a

end GeneralLinearForms.Proofs₂.EchelonForm
