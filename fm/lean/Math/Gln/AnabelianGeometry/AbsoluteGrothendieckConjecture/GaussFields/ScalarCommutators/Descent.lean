import Mathlib
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GaussFields.ScalarCommutators.DescentStatement

namespace AbsoluteGrothendieck.GaussFields.ScalarCommutators

theorem mem_rationalSubspace_iff {L C : Type*} [Field L] [Field C] [Algebra L C] {d : ℕ}
    {W : Submodule C (Fin d → C)} {u : Fin d → L} :
    u ∈ rationalSubspace d W ↔ (fun i => algebraMap L C (u i)) ∈ W := Iff.rfl

theorem card_support_lt_of_subset_of_not_mem {C : Type*} [Zero C] [DecidableEq C] {d : ℕ} {a v : Fin d → C} {j : Fin d}
    (hsub : ∀ k, a k ≠ 0 → v k ≠ 0) (haj : a j = 0) (hvj : v j ≠ 0) :
    (Finset.univ.filter (fun k => a k ≠ 0)).card <
      (Finset.univ.filter (fun k => v k ≠ 0)).card := by
  apply Finset.card_lt_card
  rw [Finset.ssubset_iff_of_subset]
  · exact ⟨j, by simp [hvj], by simp [haj]⟩
  · intro k hk
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
    exact hsub k hk

theorem le_span_rationalSubspace_of_stable {L C H : Type*} [Field L] [Field C] [Algebra L C] [Group H]
    (ρ : H →* (C ≃+* C))
    (hL : ∀ z : C, (∀ h : H, ρ h z = z) → z ∈ Set.range (algebraMap L C))
    {d : ℕ} (W : Submodule C (Fin d → C))
    (hW : ∀ (h : H) (v : Fin d → C), v ∈ W → (fun i => ρ h (v i)) ∈ W) :
    W ≤ Submodule.span C ((fun (u : Fin d → L) (i : Fin d) => algebraMap L C (u i)) ''
          ((rationalSubspace (L := L) d W : Submodule L (Fin d → L)) : Set (Fin d → L))) := by
  classical
  set S := Submodule.span C ((fun (u : Fin d → L) (i : Fin d) => algebraMap L C (u i)) ''
          ((rationalSubspace (L := L) d W : Submodule L (Fin d → L)) : Set (Fin d → L))) with hS
  suffices key : ∀ n : ℕ, ∀ v ∈ W,
      (Finset.univ.filter (fun k => v k ≠ 0)).card ≤ n → v ∈ S by
    intro v hv
    exact key _ v hv le_rfl
  intro n
  induction n with
  | zero =>
    intro v _ hcard
    have hv0 : v = 0 := by
      funext k
      by_contra hk
      have hk' : k ∈ Finset.univ.filter (fun k => v k ≠ 0) := by simpa using hk
      have := Finset.card_pos.mpr ⟨k, hk'⟩
      omega
    rw [hv0]; exact S.zero_mem
  | succ n ih =>
    intro v hv hcard
    by_cases hv0 : v = 0
    · rw [hv0]; exact S.zero_mem
    obtain ⟨i, hi⟩ : ∃ i, v i ≠ 0 := by
      by_contra hne
      push Not at hne
      exact hv0 (funext hne)
    set u : Fin d → C := (v i)⁻¹ • v with hu
    have huW : u ∈ W := W.smul_mem _ hv
    have hui : u i = 1 := by simp [hu, hi]
    have hvu : v = v i • u := by
      rw [hu, smul_smul, mul_inv_cancel₀ hi, one_smul]
    by_cases hfix : ∀ h : H, (fun j => ρ h (u j)) = u
    · have hr : ∀ j, ∃ r : L, algebraMap L C r = u j := fun j =>
        hL (u j) (fun h => congrFun (hfix h) j)
      choose r hr using hr
      have hru : (fun j => algebraMap L C (r j)) = u := funext hr
      have hrW : r ∈ rationalSubspace (L := L) d W := by
        rw [mem_rationalSubspace_iff, hru]; exact huW
      have huS : u ∈ S := Submodule.subset_span ⟨r, hrW, hru⟩
      rw [hvu]; exact S.smul_mem _ huS
    · push Not at hfix
      obtain ⟨h, hh⟩ := hfix
      set w : Fin d → C := (fun j => ρ h (u j)) - u with hw
      have hwW : w ∈ W := W.sub_mem (hW h u huW) huW
      have hwne : w ≠ 0 := sub_ne_zero.mpr hh
      have hwi : w i = 0 := by simp [hw, hui]
      have hwsupp : ∀ k, w k ≠ 0 → v k ≠ 0 := by
        intro k hk h0
        apply hk
        have huk : u k = 0 := by simp [hu, h0]
        simp [hw, huk]
      have hwS : w ∈ S := ih w hwW (by
        have := card_support_lt_of_subset_of_not_mem hwsupp hwi hi
        omega)
      obtain ⟨j, hj⟩ : ∃ j, w j ≠ 0 := by
        by_contra hne; push Not at hne; exact hwne (funext hne)
      set v' : Fin d → C := v - (v j / w j) • w with hv'
      have hv'W : v' ∈ W := W.sub_mem hv (W.smul_mem _ hwW)
      have hv'j : v' j = 0 := by
        rw [hv']
        simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
        rw [div_mul_cancel₀ _ hj, sub_self]
      have hv'supp : ∀ k, v' k ≠ 0 → v k ≠ 0 := by
        intro k hk h0
        apply hk
        have hwk : w k = 0 := by
          by_contra hwk; exact hwsupp k hwk h0
        simp [hv', h0, hwk]
      have hv'S : v' ∈ S := ih v' hv'W (by
        have := card_support_lt_of_subset_of_not_mem hv'supp hv'j (hwsupp j hj)
        omega)
      have hvv : v = v' + (v j / w j) • w := by rw [hv']; abel
      rw [hvv]; exact S.add_mem hv'S (S.smul_mem _ hwS)

theorem finrank_rationalSubspace_eq {L C H : Type*} [Field L] [Field C] [Algebra L C] [Group H]
    (ρ : H →* (C ≃+* C))
    (hfixL : ∀ (h : H) (x : L), ρ h (algebraMap L C x) = algebraMap L C x)
    (hL : ∀ z : C, (∀ h : H, ρ h z = z) → z ∈ Set.range (algebraMap L C))
    {d : ℕ} (W : Submodule C (Fin d → C))
    (hspan : Submodule.span C ((fun (u : Fin d → L) (i : Fin d) => algebraMap L C (u i)) ''
          ((rationalSubspace (L := L) d W : Submodule L (Fin d → L)) : Set (Fin d → L))) = W) :
    Module.finrank L (rationalSubspace (L := L) d W) = Module.finrank C W := by
  set WL := rationalSubspace (L := L) d W with hWL
  set m := Module.finrank L WL with hm
  let b : Module.Basis (Fin m) L WL := Module.finBasis L WL
  let F : Fin m → (Fin d → C) := fun k i => algebraMap L C ((b k : Fin d → L) i)
  have hFW : ∀ k, F k ∈ W := fun k => (b k).2
  have hspanF : Submodule.span C (Set.range F) = W := by
    apply le_antisymm
    · rw [Submodule.span_le]; rintro _ ⟨k, rfl⟩; exact hFW k
    · rw [← hspan, Submodule.span_le]
      rintro _ ⟨x, hx, rfl⟩
      have hx' : (⟨x, hx⟩ : WL) = ∑ k, (b.repr ⟨x, hx⟩ k) • b k := (b.sum_repr _).symm
      have hxv : x = ∑ k, (b.repr ⟨x, hx⟩ k) • (b k : Fin d → L) := by
        have h1 := congrArg Subtype.val hx'
        rw [Submodule.coe_sum] at h1
        simp only [Submodule.coe_smul] at h1
        exact h1
      have hfx : (fun i => algebraMap L C (x i)) =
          ∑ k, (algebraMap L C (b.repr ⟨x, hx⟩ k)) • F k := by
        conv_lhs => rw [hxv]
        funext i
        simp [F, Finset.sum_apply, map_sum, Algebra.smul_def]
      show (fun i => algebraMap L C (x i)) ∈ Submodule.span C (Set.range F)
      rw [hfx]
      exact Submodule.sum_mem _ fun k _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, rfl⟩)
  have hind : LinearIndependent C F := by
    rw [Fintype.linearIndependent_iff]
    by_contra hcon
    push Not at hcon
    obtain ⟨g, hg, k0, hk0⟩ := hcon
    let K : Submodule C (Fin m → C) := LinearMap.ker (Fintype.linearCombination C F)
    have hmemK : ∀ c : Fin m → C, c ∈ K ↔ ∑ k, c k • F k = 0 := by
      intro c; simp [K, Fintype.linearCombination_apply]
    have hKst : ∀ (h : H) (c : Fin m → C), c ∈ K → (fun k => ρ h (c k)) ∈ K := by
      intro h c hc
      rw [hmemK] at hc ⊢
      funext i
      have hci := congrArg (fun x => ρ h (x i)) hc
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, map_sum, map_mul,
        Pi.zero_apply, map_zero] at hci ⊢
      simpa [F, hfixL] using hci
    have hKspan := le_span_rationalSubspace_of_stable ρ hL K hKst
    have hgK : g ∈ K := (hmemK g).2 hg
    obtain ⟨u, hu, hune⟩ : ∃ u ∈ rationalSubspace (L := L) m K, u ≠ 0 := by
      by_contra hno
      push Not at hno
      have hKbot : K ≤ ⊥ := by
        refine hKspan.trans ?_
        rw [Submodule.span_le]
        rintro _ ⟨u, hu, rfl⟩
        have hu0 : u = 0 := hno u hu
        subst hu0
        rw [SetLike.mem_coe, Submodule.mem_bot]
        funext i
        simp
      have hg0 := hKbot hgK
      rw [Submodule.mem_bot] at hg0
      exact hk0 (by rw [hg0]; rfl)
    rw [mem_rationalSubspace_iff, hmemK] at hu
    have hsum : ∑ k, u k • b k = 0 := by
      apply Subtype.ext
      funext i
      have hi := congrFun hu i
      apply (algebraMap L C).injective
      simpa [Submodule.coe_sum, Finset.sum_apply, map_sum, map_mul, F, Algebra.smul_def] using hi
    have hz := (Fintype.linearIndependent_iff.1 b.linearIndependent) u hsum
    exact hune (funext hz)
  have hfin := finrank_span_eq_card hind
  rw [hspanF, Fintype.card_fin] at hfin
  exact hfin.symm

theorem Desc_thm : stableSubspaceGaloisDescent := by
  intro d L C H _ _ _ _ ρ hfixL hL W hW
  have hspan : Submodule.span C ((fun (u : Fin d → L) (i : Fin d) => algebraMap L C (u i)) ''
      ((rationalSubspace (L := L) d W : Submodule L (Fin d → L)) : Set (Fin d → L))) = W := by
    refine le_antisymm ?_ (le_span_rationalSubspace_of_stable ρ hL W hW)
    rw [Submodule.span_le]
    rintro _ ⟨u, hu, rfl⟩
    exact hu
  exact ⟨hspan, finrank_rationalSubspace_eq ρ hfixL hL W hspan⟩

end AbsoluteGrothendieck.GaussFields.ScalarCommutators
