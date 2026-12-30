import Gln.ArtinConjecture.GaloisFields.PadicGroups.BruhatDecomposition.Uniqueness
set_option autoImplicit false
open scoped Classical Pointwise
noncomputable section
namespace ArtinGaloisProofs.bruhat
open ArtinGalois.CyclicBaseChangeInputs
variable {x : LocalCorrespondence.LF} {n : ℕ}

def Iso (M : Matrix (Fin n) (Fin n) x.K) (b : Fin n) : Prop :=
  ∃ a, M a b ≠ 0 ∧ (∀ a', a' ≠ a → M a' b = 0) ∧ ∀ b', b' ≠ b → M a b' = 0

lemma elem_mem (i : ℕ) {C : Matrix (Fin n) (Fin n) x.K} (hC : C * C = 0)
    (hint : IsIntegralMatrix₁₀ C) (hlow : ∀ a b, b < a → Valued.v (C a b) < 1) :
    ∃ L : GL (Fin n) x.K, L.val = 1 - C ∧ L ∈ J1 i := by
  let L : GL (Fin n) x.K := ⟨1 - C, 1 + C, by rw [sub_mul, one_mul, mul_add, mul_one, hC]; abel,
    by rw [add_mul, one_mul, mul_sub, mul_one, hC]; abel⟩
  have h1 : IsIntegralMatrix₁₀ (1 : Matrix (Fin n) (Fin n) x.K) := by
    intro a b
    by_cases h : a = b <;> simp [Matrix.one_apply, h]
  refine ⟨L, rfl, mem_maximalCompact_iff₅.2 ⟨?_, le_antisymm (valued_det_le_one_of_isIntegralMatrix ?_) ?_⟩, ?_⟩
  · exact fun a b => (Valuation.map_sub _ _ _).trans (max_le (h1 a b) (hint a b))
  · exact fun a b => (Valuation.map_sub _ _ _).trans (max_le (h1 a b) (hint a b))
  · have h2 : Valued.v (L⁻¹).val.det ≤ 1 :=
      valued_det_le_one_of_isIntegralMatrix fun a b => (Valuation.map_add _ _ _).trans (max_le (h1 a b) (hint a b))
    have h3 : (1 : WithZero (Multiplicative ℤ)) = Valued.v L.val.det * Valued.v (L⁻¹).val.det := by
      rw [← map_mul, ← Matrix.det_mul, Units.mul_inv]
      simp
    rw [h3]
    exact mul_le_of_le_one_right' h2
  · intro a b ha hb
    have hab : b < a := Fin.lt_def.2 (lt_of_lt_of_le hb ha)
    show Valued.v ((1 - C) a b) < 1
    rw [Matrix.sub_apply, Matrix.one_apply_ne (ne_of_gt hab), zero_sub, Valuation.map_neg]
    exact hlow a b hab

lemma mono_case {ϖ : x.Kˣ} (hϖ : RamanujanSelberg.Unif x.v ϖ) (i : ℕ) (g : GL (Fin n) x.K) (h : ∀ b, Iso g.val b) :
    ∃ y u, Mono ϖ y ∧ u ∈ J1 i ∧ g = y * u := by
  choose r hr0 hrc hrr using h
  have hinj : Function.Injective r := by
    intro a b hab
    by_contra hne
    exact hr0 a (hab ▸ hrr b a hne)
  let s : Equiv.Perm (Fin n) := Equiv.ofBijective r (Finite.injective_iff_bijective.1 hinj)
  let e : Fin n → ℤ := fun b => -WithZero.log (Valued.v (g.val (r b) b))
  let z : Fin n → x.Kˣ := fun b => Units.mk0 (g.val (r b) b) (hr0 b) / ϖ ^ e b
  have hz : ∀ b, Valued.v (z b : x.K) = 1 := by
    intro b
    simp only [z, Units.val_div_eq_div_val, Units.val_mk0, map_div₀, valued_uniformiser_zpow₂ hϖ, e, neg_neg]
    rw [WithZero.exp_log (by simpa using hr0 b), div_self (by simpa using hr0 b)]
  refine ⟨gm ϖ s e, diagonalGL₂ z, mono_gm _ _ _, ⟨mem_maximalCompact_iff₅.2 ⟨?_, ?_⟩, ?_⟩, ?_⟩
  · intro a b
    by_cases h : a = b <;> simp [diagonalGL₂, Matrix.diagonal, h, hz]
  · simp [diagonalGL₂, Matrix.det_diagonal, map_prod, hz]
  · intro a b ha hb
    have : a ≠ b := by rintro rfl; exact absurd hb (not_lt.2 ha)
    simp [diagonalGL₂, Matrix.diagonal, this]
  · apply Units.ext
    refine Matrix.ext fun a b => ?_
    show g.val a b = (mat ϖ s e * Matrix.diagonal fun c => (z c : x.K)) a b
    rw [Matrix.mul_diagonal, mat]
    by_cases h : a = r b
    · subst h
      rw [if_pos (show s b = r b from rfl)]
      simp only [z, Units.val_div_eq_div_val, Units.val_mk0]
      field_simp
    · rw [if_neg (show s b ≠ a from fun e' => h e'.symm), zero_mul, hrc b a h]

lemma step {ϖ : x.Kˣ} (hϖ : RamanujanSelberg.Unif x.v ϖ) (i j : ℕ) (g : GL (Fin n) x.K) (hN : ∃ b, ¬ Iso g.val b) :
    ∃ L R : GL (Fin n) x.K, L ∈ J1 j ∧ R ∈ J1 i ∧
      (∀ b, Iso g.val b → Iso (L * g * R).val b) ∧ ∃ b, ¬ Iso g.val b ∧ Iso (L * g * R).val b := by
  set M := g.val with hM
  let N := Finset.univ.filter fun b => ¬ Iso M b
  obtain ⟨b0, hb0⟩ := hN
  obtain ⟨p, hp, hpmax⟩ := Finset.exists_max_image ((Finset.univ : Finset (Fin n)) ×ˢ N)
    (fun q => Valued.v (M q.1 q.2)) ⟨(b0, b0), by simp [N, hb0]⟩
  set m := Valued.v (M p.1 p.2) with hm
  have hmax : ∀ a b, ¬ Iso M b → Valued.v (M a b) ≤ m := fun a b hb => hpmax (a, b) (by simp [N, hb])
  obtain ⟨a, ha, hamax⟩ := Finset.exists_max_image
    (Finset.univ.filter fun a => ∃ b ∈ N, Valued.v (M a b) = m) id
    ⟨p.1, by simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact ⟨p.2, (Finset.mem_product.1 hp).2, rfl⟩⟩
  obtain ⟨b1, hb1N, hb1⟩ := (Finset.mem_filter.1 ha).2
  obtain ⟨b, hb, hbmin⟩ := Finset.exists_min_image (N.filter fun b => Valued.v (M a b) = m) id
    ⟨b1, Finset.mem_filter.2 ⟨hb1N, hb1⟩⟩
  obtain ⟨hbN, hbm⟩ := Finset.mem_filter.1 hb
  have hbI : ¬ Iso M b := (Finset.mem_filter.1 hbN).2
  have hm0 : m ≠ 0 := by
    intro h0
    have hcol : ∀ a', M a' b = 0 := fun a' => by
      have := hmax a' b hbI
      rw [h0] at this
      exact (Valuation.zero_iff _).1 (le_antisymm this zero_le)
    have : M.det = 0 := Matrix.det_eq_zero_of_column_eq_zero b hcol
    exact (Matrix.GeneralLinearGroup.det g).ne_zero this
  have hab0 : M a b ≠ 0 := fun h => hm0 (by rw [← hbm, h, map_zero])
  have hiso : ∀ b', Iso M b' → M a b' = 0 := by
    rintro b' ⟨a0, _, hc, hr⟩
    refine hc a ?_
    rintro rfl
    exact hab0 (hr b fun e => hbI (e ▸ ⟨a, by assumption, hc, hr⟩))
  have hrow : ∀ b', Valued.v (M a b') ≤ m := fun b' =>
    if h : Iso M b' then by simp [hiso b' h] else hmax a b' h
  have hrow' : ∀ b', b' < b → Valued.v (M a b') < m := by
    intro b' hlt
    refine lt_of_le_of_ne (hrow b') fun he => ?_
    have : ¬ Iso M b' := fun h => hm0 (by rw [← he, hiso b' h, map_zero])
    exact not_le.2 hlt (hbmin b' (by simp [N, this, he]))
  have hcol' : ∀ a', a < a' → Valued.v (M a' b) < m := by
    intro a' hlt
    refine lt_of_le_of_ne (hmax a' b hbI) fun he => ?_
    exact not_le.2 hlt (hamax a' (Finset.mem_filter.2 ⟨Finset.mem_univ _, b, hbN, he⟩))
  have hmpos : 0 < m := zero_lt_iff.2 hm0
  let c : Fin n → x.K := fun a' => if a' = a then 0 else M a' b / M a b
  let d : Fin n → x.K := fun b' => if b' = b then 0 else M a b' / M a b
  let C : Matrix (Fin n) (Fin n) x.K := Matrix.of fun a' a'' => if a'' = a then c a' else 0
  let D : Matrix (Fin n) (Fin n) x.K := Matrix.of fun b'' b' => if b'' = b then d b' else 0
  obtain ⟨L, hL, hLm⟩ := elem_mem (C := C) j
    (Matrix.ext fun u w => by
      rw [Matrix.mul_apply, Matrix.zero_apply]
      exact Finset.sum_eq_zero fun z _ => by by_cases hz : z = a <;> simp [C, c, hz])
    (fun u w => by
      by_cases h1 : w = a <;> by_cases h2 : u = a <;> simp [C, c, h1, h2, hbm]
      exact (div_le_one₀ hmpos).2 (hmax u b hbI))
    (fun u w hlt => by
      by_cases h1 : w = a <;> by_cases h2 : u = a <;> simp [C, c, h1, h2, hbm]
      exact (div_lt_one₀ hmpos).2 (hcol' u (h1 ▸ hlt)))
  obtain ⟨R, hR, hRm⟩ := elem_mem (C := D) i
    (Matrix.ext fun u w => by
      rw [Matrix.mul_apply, Matrix.zero_apply]
      exact Finset.sum_eq_zero fun z _ => by by_cases hz : z = b <;> simp [D, d, hz])
    (fun u w => by
      by_cases h1 : u = b <;> by_cases h2 : w = b <;> simp [D, d, h1, h2, hbm]
      exact (div_le_one₀ hmpos).2 (hrow w))
    (fun u w hlt => by
      by_cases h1 : u = b <;> by_cases h2 : w = b <;> simp [D, d, h1, h2, hbm]
      exact (div_lt_one₀ hmpos).2 (hrow' w (h1 ▸ hlt)))
  have hval : ∀ u w, (L * g * R).val u w = (M u w - c u * M a w) - (M u b - c u * M a b) * d w := by
    intro u w
    rw [Units.val_mul, Units.val_mul, hL, hR, ← hM]
    have hCM : ∀ u w, (C * M) u w = c u * M a w := fun u w => by simp [C, Matrix.mul_apply, ite_mul]
    have hXD : ∀ (X : Matrix (Fin n) (Fin n) x.K) u w, (X * D) u w = X u b * d w :=
      fun X u w => by simp [D, Matrix.mul_apply, mul_ite]
    rw [mul_sub, mul_one, Matrix.sub_apply, hXD, sub_mul, one_mul, Matrix.sub_apply, Matrix.sub_apply, hCM, hCM]
  refine ⟨L, R, hLm, hRm, ?_, b, hbI, a, ?_, ?_, ?_⟩
  · rintro b' ⟨a0, h0, hc, hr⟩
    have hbb : b ≠ b' := fun e => hbI (e ▸ ⟨a0, h0, hc, hr⟩)
    have h1 : M a b' = 0 := hiso b' ⟨a0, h0, hc, hr⟩
    have h2 : M a0 b = 0 := hr b hbb
    refine ⟨a0, ?_, fun u hu => ?_, fun w hw => ?_⟩ <;> rw [hval]
    · simpa [d, c, h1, h2] using h0
    · simp [d, h1, hc u hu]
    · simp [c, h2, hr w hw]
  · rw [hval]; simpa [c, d] using hab0
  · intro u hu
    rw [hval]
    simp [c, d, hu, hab0]
  · intro w hw
    rw [hval]
    simp [c, d, hw]
    field_simp
    ring

lemma decomp {ϖ : x.Kˣ} (hϖ : RamanujanSelberg.Unif x.v ϖ) (i j : ℕ) : ∀ (k : ℕ) (g : GL (Fin n) x.K),
    (Finset.univ.filter fun b => ¬ Iso g.val b).card ≤ k →
      ∃ y u u', Mono ϖ y ∧ u ∈ J1 i ∧ u' ∈ J1 j ∧ g = u' * y * u := by
  intro k
  induction k with
  | zero =>
    intro g hg
    have hall : ∀ b, Iso g.val b := fun b => by
      by_contra h
      have : b ∈ Finset.univ.filter fun b => ¬ Iso g.val b := by simp [h]
      simp [Finset.card_eq_zero.1 (Nat.le_zero.1 hg)] at this
    obtain ⟨y, u, hy, hu, rfl⟩ := mono_case hϖ i g hall
    exact ⟨y, u, 1, hy, hu, (CongruenceLevelSubgroup₄ hϖ j).one_mem, by rw [one_mul]⟩
  | succ k ih =>
    intro g hg
    by_cases hN : ∃ b, ¬ Iso g.val b
    · obtain ⟨L, R, hL, hR, hkeep, b, hb, hb'⟩ := step hϖ i j g hN
      have hlt : (Finset.univ.filter fun c => ¬ Iso (L * g * R).val c).card <
          (Finset.univ.filter fun c => ¬ Iso g.val c).card := by
        refine Finset.card_lt_card ((Finset.ssubset_iff_of_subset ?_).2 ⟨b, by simp [hb], by simpa using hb'⟩)
        intro c
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact fun h h' => h (hkeep c h')
      obtain ⟨y, u, u', hy, hu, hu', he⟩ := ih (L * g * R) (by omega)
      refine ⟨y, u * R⁻¹, L⁻¹ * u', hy, (CongruenceLevelSubgroup₄ hϖ i).mul_mem hu ((CongruenceLevelSubgroup₄ hϖ i).inv_mem hR),
        (CongruenceLevelSubgroup₄ hϖ j).mul_mem ((CongruenceLevelSubgroup₄ hϖ j).inv_mem hL) hu', ?_⟩
      calc g = L⁻¹ * (L * g * R) * R⁻¹ := by group
        _ = _ := by rw [he]; group
    · push Not at hN
      refine ih g ?_
      rw [Finset.filter_false_of_mem fun c _ => not_not.2 (hN c)]
      simp

end ArtinGaloisProofs.bruhat

theorem ArtinGalois.CyclicBaseChangeInputs.bruhat_holds : ArtinGalois.CyclicBaseChangeInputs.Bruhat := by
  intro x n i ϖ hϖ J J' hJ hJ'
  obtain ⟨a, rfl⟩ : ∃ a, J = ArtinGalois.CyclicBaseChangeInputs.J1 (x := x) (n := n) a := by
    rcases hJ with rfl | rfl
    exacts [⟨0, ArtinGaloisProofs.bruhat.J1_zero.symm⟩, ⟨i, rfl⟩]
  obtain ⟨b, rfl⟩ : ∃ b, J' = ArtinGalois.CyclicBaseChangeInputs.J1 (x := x) (n := n) b := by
    rcases hJ' with rfl | rfl
    exacts [⟨0, ArtinGaloisProofs.bruhat.J1_zero.symm⟩, ⟨i, rfl⟩]
  refine ⟨fun g => ArtinGaloisProofs.bruhat.decomp hϖ a b _ g le_rfl, fun y y' hy hy' => ⟨?_, ?_⟩⟩
  · rintro ⟨u, u', hu, hu', he⟩
    exact ArtinGaloisProofs.bruhat.uniq hϖ a b hy hy' hu hu' he
  · rintro ⟨u, u', hu, hu', _, _, he⟩
    exact ⟨u, u', hu, hu', he⟩
