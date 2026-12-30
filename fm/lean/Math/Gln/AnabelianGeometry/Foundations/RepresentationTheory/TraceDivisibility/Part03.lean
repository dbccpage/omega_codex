import Gln.AnabelianGeometry.Foundations.Statements.FunctionFieldLanglands.DegreeCharacters
noncomputable section
open Classical
namespace PadicSections.G.FunctionFieldLanglands.TraceDivisibilityCharacters

private theorem e1 {K : Type} [Field K] (F : Kˣ →₀ K)
    (h : ∀ j, 1 ≤ j → Finsupp.linearCombination K (fun x : Kˣ => (x : K) ^ j) F = 0) : F = 0 := by
  have hli := (linearIndependent_monoidHom (Multiplicative ℕ) K).comp
    (fun x : Kˣ => powersHom K (x : K)) (fun x y hxy => Units.ext ((powersHom K).injective hxy))
  rw [linearIndependent_iff'] at hli
  ext x
  by_cases hx : x ∈ F.support
  · have := hli F.support (fun x => F x * x) (by
      funext n
      have := h (n.toAdd + 1) (by omega)
      rw [Finsupp.linearCombination_apply, Finsupp.sum] at this
      simp only [Finset.sum_apply, Function.comp, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at this ⊢
      rw [← this]
      refine Finset.sum_congr rfl fun y _ => ?_
      simp [pow_succ]; ring) x hx
    simpa using this
  · simpa using hx

theorem k3_holds : K3 := by
  intro K _ _ Γ φ a d N De P la A _ _ ht hg hid
  set L := Subgroup.closure (Set.range la) with hL
  let B : Kˣ → Prop := fun x => ∃ w : Γ × L, x = φ w.1 * w.2
  let al : Kˣ → K := fun x => if h : B x then ((h.choose.1.1 ^ a * h.choose.2.1 : Kˣ) : K) else 0
  let be : Kˣ → Kˣ := fun x => if h : B x then h.choose.1.1 ^ d else 1
  have key : ∀ (j : ℕ) (u : Γ) (l : L), al (φ u * l) * (be (φ u * l) : K) ^ j = ((u.1 ^ (a + d * j) * l.1 : Kˣ) : K) := by
    intro j u l
    have hB : B (φ u * l) := ⟨(u, l), rfl⟩
    simp only [al, be, dif_pos hB]
    have hs := hB.choose_spec
    generalize hB.choose = w at hs
    obtain ⟨u', l'⟩ := w
    have h1 : φ (u / u') = (l' / l : L) := by
      rw [map_div]; push_cast; rw [div_eq_div_iff_mul_eq_mul, hs, mul_comm]
    obtain ⟨h2, h3⟩ := ht _ (hg _ (h1 ▸ (l' / l).2))
    have h2' : u.1 ^ d = u'.1 ^ d := by
      have := congrArg Subtype.val h2
      push_cast at this
      rwa [div_pow, div_eq_one] at this
    have h3' : u.1 ^ a * l.1 = u'.1 ^ a * l'.1 := by
      rw [h1] at h3; push_cast at h3
      rw [div_pow, div_eq_div_iff_mul_eq_mul] at h3
      rw [← h3, mul_comm]
    rw [← Units.val_pow_eq_pow_val, ← Units.val_mul]
    congr 1
    rw [← h3', ← h2', pow_add, pow_mul, mul_right_comm]
  have key2 : ∀ (j : ℕ) (u : Γ) (x : Kˣ), al (φ u * x) * (be (φ u * x) : K) ^ j = (u.1 : K) ^ (a + d * j) * (al x * (be x : K) ^ j) := by
    intro j u x
    by_cases hx : B x
    · obtain ⟨⟨u', l⟩, rfl⟩ := hx
      rw [← mul_assoc, ← map_mul, key, key]; push_cast; rw [mul_pow]; ring
    · have : ¬ B (φ u * x) := by
        rintro ⟨⟨u', l⟩, h⟩
        exact hx ⟨(u⁻¹ * u', l), by rw [map_mul, map_inv, mul_assoc, ← h]; simp⟩
      simp [al, hx, this]
  let F : Kˣ →₀ K := (De.sum fun u c => (A.map fun x => Finsupp.single (φ u * x) c).sum) -
    ∑ i, (P i).sum fun u c => Finsupp.single (φ u * la i) c
  have hF : ∀ θ : Kˣ → K, Finsupp.linearCombination K θ F =
      (De.sum fun u c => (A.map fun x => c * θ (φ u * x)).sum) - ∑ i, (P i).sum fun u c => c * θ (φ u * la i) := by
    intro θ
    simp [F, Finsupp.sum, map_sum, map_multiset_sum, Function.comp_def]
  have F0 : F = 0 := by
    refine e1 F fun j hj => ?_
    have := hid j hj
    rw [hF, sub_eq_zero]
    convert this using 1
    · rw [Finsupp.sum_mul]
      refine Finsupp.sum_congr fun u _ => ?_
      rw [← Multiset.sum_map_mul_left]
      simp [mul_pow, mul_assoc]
    · refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finsupp.mul_sum]
      refine Finsupp.sum_congr fun u _ => ?_
      simp [mul_pow]; ring
  refine ⟨(A.map fun x => Finsupp.single (be x) (al x)).sum, fun j => ?_⟩
  have h := hF fun x => al x * (be x : K) ^ j
  rw [F0, map_zero, eq_comm, sub_eq_zero] at h
  have hm : ((A.map fun x => Finsupp.single (be x) (al x)).sum).sum (fun x c => c * (x : K) ^ j) =
      (A.map fun x => al x * (be x : K) ^ j).sum := by
    change Finsupp.linearCombination K (fun x : Kˣ => (x : K) ^ j) _ = _
    simp [map_multiset_sum, Function.comp_def]
  rw [hm]
  convert h.symm using 1
  · refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finsupp.mul_sum]
    refine Finsupp.sum_congr fun u _ => ?_
    rw [key j u ⟨la i, Subgroup.subset_closure ⟨i, rfl⟩⟩]; push_cast; ring
  · rw [Finsupp.sum_mul]
    refine Finsupp.sum_congr fun u _ => ?_
    rw [← Multiset.sum_map_mul_left]
    simp only [key2, mul_assoc]
end PadicSections.G.FunctionFieldLanglands.TraceDivisibilityCharacters
