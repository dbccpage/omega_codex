import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.InvariantCentralSubgroup.BracketNorms.SubspaceCoverings
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.InvariantCentralSubgroup.BracketNorms.ProductForms

namespace AbsoluteGrothendieck.ProLSurfaceCentralSubgroup
noncomputable section
variable (l : ℕ) [Fact l.Prime]

section
variable {P : Type} [Group P] {E : Type} [AddCommGroup E] [Module (ZMod l) E]

theorem representation_eigenvalue_ne_zero (ρ : Representation (ZMod l) P E) {a : E} (ha : a ≠ 0) {π : P} {c : ZMod l}
    (h : ρ π a = c • a) : c ≠ 0 := by
  rintro rfl
  apply ha
  have h1 : ρ π⁻¹ (ρ π a) = a := by
    rw [← Module.End.mul_apply, ← map_mul, inv_mul_cancel, map_one, Module.End.one_apply]
  rw [← h1, h, zero_smul, map_zero]

def scalarActingSubgroup₂ (ρ : Representation (ZMod l) P E) (W : Submodule (ZMod l) E) {a : E} (haW : a ∈ W)
    (ha : a ≠ 0) : Subgroup P where
  carrier := {π : P | ∃ c : ZMod l, ∀ w ∈ W, ρ π w = c • w}
  one_mem' := ⟨1, fun w _ => by simp⟩
  mul_mem' := by
    rintro π σ ⟨c, hc⟩ ⟨c', hc'⟩
    refine ⟨c' * c, fun w hw => ?_⟩
    rw [map_mul, Module.End.mul_apply, hc' w hw, map_smul, hc w hw, smul_smul]
  inv_mem' := by
    rintro π ⟨c, hc⟩
    have h0 := representation_eigenvalue_ne_zero l ρ ha (hc a haW)
    refine ⟨c⁻¹, fun w hw => ?_⟩
    have h1 : ρ π⁻¹ (ρ π w) = w := by
      rw [← Module.End.mul_apply, ← map_mul, inv_mul_cancel, map_one, Module.End.one_apply]
    rw [hc w hw, map_smul] at h1
    conv_rhs => rw [← h1]
    rw [smul_smul, inv_mul_cancel₀ h0, one_smul]
end

theorem iteratedBracketNorms_of_prefixCutAlongLinearForm (hPar : SecondAuxiliaryStatement l) : IteratedBracketNorms l := by
  intro P _ _ hP R
  classical
  refine ⟨(R + Fintype.card P) + Fintype.card (P × ZMod l) * Fintype.card (P × ZMod l), ?_⟩
  intro Y wt hw d E _ _ ρ em hem hd W e heW he j hj hlj
  obtain ⟨W', h1, hfin, hr, a, haW, hav⟩ := exists_submodule_finrank_ge_avoiding_subspaces l
    (fun k : P × ZMod l => LinearMap.ker (ρ k.1 - k.2 • LinearMap.id)) _ e he
  have hW : W' ≤ W := h1.trans (Submodule.span_le.2 (by rintro _ ⟨i, rfl⟩; exact heW i))
  have hmem : ∀ (π : P) (c : ZMod l) (w : E),
      w ∈ LinearMap.ker (ρ π - c • (LinearMap.id : E →ₗ[ZMod l] E)) ↔ ρ π w = c • w := by
    intro π c w
    rw [LinearMap.mem_ker, LinearMap.sub_apply, sub_eq_zero]
    rfl
  have hPpos : 0 < Fintype.card P := Fintype.card_pos
  have ha : a ≠ 0 := by
    rintro rfl
    rcases hav (1, 0) with h | h
    · have hb : W' = ⊥ := by
        rw [eq_bot_iff]
        intro w hw'
        simpa using (hmem 1 0 w).1 (h hw')
      rw [hb, finrank_bot] at hr
      omega
    · exact h (zero_mem _)
  let P1 := scalarActingSubgroup₂ l ρ W' haW ha
  have hη : ∀ π : P, ∃ η : E →ₗ[ZMod l] ZMod l, η a = 1 ∧ (π ∉ P1 → η (ρ π a) = 0) := by
    intro π
    by_cases hπ : π ∈ P1
    · obtain ⟨η, h⟩ := exists_linearForm_eq_of_linearIndependent l (v := fun _ : Unit => a) (by simpa using ha) (fun _ => 1)
      exact ⟨η, h (), fun h' => absurd hπ h'⟩
    · have hi : LinearIndependent (ZMod l) ![a, ρ π a] := by
        rw [LinearIndependent.pair_iff' ha]
        intro c hc
        rcases hav (π, c) with h | h
        · exact hπ ⟨c, fun w hw' => (hmem π c w).1 (h hw')⟩
        · exact h ((hmem π c a).2 hc.symm)
      obtain ⟨η, h⟩ := exists_linearForm_eq_of_linearIndependent l hi ![1, 0]
      exact ⟨η, h 0, fun _ => h 1⟩
  choose η hη1 hη2 using hη
  haveI : Module.Finite (ZMod l) (Submodule.span (ZMod l) (Set.range fun π : P => ρ π a)) :=
    Module.Finite.span_of_finite _ (Set.finite_range _)
  have hU : Module.finrank (ZMod l) (Submodule.span (ZMod l) (Set.range fun π : P => ρ π a)) ≤
      Fintype.card P := finrank_range_le_card _
  obtain ⟨b, ζ, hb, hζ0, hζ⟩ := exists_dual_family_vanishing_on_submodule l W'
    (Submodule.span (ZMod l) (Set.range fun π : P => ρ π a)) R (by omega)
  obtain ⟨g, hg⟩ := em.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 hem)
  have hg' : ∀ x : E, g (em x) = x := fun x => LinearMap.congr_fun hg x
  let σ : ℕ → P := fun i =>
    if h : i < Fintype.card P then (Fintype.equivFin P).symm ⟨i, h⟩ else 1
  have hσ : ∀ π : P, ∃ i : ℕ, i < j ∧ σ i = π := by
    intro π
    have h := (Fintype.equivFin P π).2
    rw [Nat.card_eq_fintype_card] at hj
    exact ⟨Fintype.equivFin P π, by omega, by simp [σ, h]⟩
  let φ : Fin R → ℕ → (T l Y →ₗ[ZMod l] ZMod l) := fun s i =>
    (if i = j then ζ s else η (σ i)).comp g
  have hφj : ∀ (s : Fin R) (x : E), φ s j (em x) = ζ s x := by
    intro s x
    simp [φ, hg']
  have hφi : ∀ (s : Fin R) (i : ℕ) (x : E), i < j → φ s i (em x) = η (σ i) x := by
    intro s i x hi
    simp [φ, hg', hi.ne]
  choose Ψ hΨ using fun s : Fin R => exists_form_iterate_bracket_eq_prod l hPar Y wt hw d j (φ s)
  have hterm : ∀ (s t : Fin R) (π : P), Ψ s ((br (em (ρ π a)))^[j] (em (ρ π (b t)))) =
      if π ∈ P1 then (if s = t then 1 else 0) else 0 := by
    intro s t π
    rw [hΨ s _ (hd _) _ (hd _) (by rw [hφj]; exact hζ0 s _ (Submodule.subset_span ⟨π, rfl⟩)),
      hφj, Finset.prod_congr rfl fun i hi => hφi s i _ (Finset.mem_range.1 hi)]
    by_cases hπ : π ∈ P1
    · rw [if_pos hπ]
      obtain ⟨c, hc⟩ := hπ
      have h0 := representation_eigenvalue_ne_zero l ρ ha (hc a haW)
      obtain ⟨k, hk⟩ := hlj
      have hc1 : c ^ (j + 1) = 1 := by
        rw [hk, pow_mul, ZMod.pow_card_sub_one_eq_one h0, one_pow]
      rw [hc a haW, hc _ (hb t)]
      simp only [map_smul, hη1, smul_eq_mul, mul_one, Finset.prod_const, Finset.card_range]
      rw [← mul_assoc, ← pow_succ, hc1, one_mul, hζ]
    · rw [if_neg hπ]
      obtain ⟨i, hi, hi'⟩ := hσ π
      rw [Finset.prod_eq_zero (Finset.mem_range.2 hi) (by rw [hi']; exact hη2 π hπ), zero_mul]
  have hc : ((Finset.univ.filter fun π : P => π ∈ P1).card : ZMod l) ≠ 0 := by
    rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card, Ne, ZMod.natCast_eq_zero_iff]
    exact fun h => hP (h.trans (Subgroup.card_subgroup_dvd_card P1))
  have hsum : ∀ s t : Fin R, Ψ s (∑ π : P, (br (em (ρ π a)))^[j] (em (ρ π (b t)))) =
      if s = t then ((Finset.univ.filter fun π : P => π ∈ P1).card : ZMod l) else 0 := by
    intro s t
    rw [map_sum, Finset.sum_congr rfl fun π _ => hterm s t π, ← Finset.sum_filter,
      Finset.sum_const]
    split_ifs <;> simp
  refine ⟨a, hW haW, b, fun t => hW (hb t), ?_⟩
  rw [Fintype.linearIndependent_iff]
  intro c hc0 s
  have h2 := congrArg (Ψ s) hc0
  rw [map_sum, map_zero, Finset.sum_congr rfl fun t _ => by rw [map_smul, hsum]] at h2
  simp only [smul_eq_mul, mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, if_true] at h2
  exact (mul_eq_zero.1 h2).resolve_right hc

end
end AbsoluteGrothendieck.ProLSurfaceCentralSubgroup
