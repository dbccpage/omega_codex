import Gln.AutomorphicForms.GeneralLinear.SeparatingHeckeCharacters.ConjugatePlaces

noncomputable section
namespace GeneralLinearForms.Proofs₂.HeckeCharacterAvoidance

theorem uniq {G : Type} [CommGroup G] (a b : G) (h : ¬ IsOfFinOrder a ∨ ¬ IsOfFinOrder b) {n m : ℕ}
    (hn : IsOfFinOrder (a * b ^ n)) (hm : IsOfFinOrder (a * b ^ m)) (hnm : n < m) : False := by
  have hb : IsOfFinOrder b := by
    have e : b ^ (m - n) = (a * b ^ m) * (a * b ^ n)⁻¹ := by
      rw [eq_comm, mul_inv_eq_iff_eq_mul]
      have : b ^ m = b ^ (m - n) * b ^ n := by rw [← pow_add, Nat.sub_add_cancel hnm.le]
      rw [this, mul_left_comm]
    have : IsOfFinOrder (b ^ (m - n)) := by rw [e]; exact hm.mul hn.inv
    exact this.of_pow (by omega)
  have ha : IsOfFinOrder a := by
    rw [← mul_inv_cancel_right a (b ^ n)]; exact hn.mul hb.pow.inv
  tauto

theorem avoidG {Γ G ι : Type} [CommGroup Γ] [CommGroup G] (s : Finset ι) (φ : ι → Γ →* G)
    (h : ∀ i ∈ s, ∃ γ, ¬ IsOfFinOrder (φ i γ)) : ∃ γ, ∀ i ∈ s, ¬ IsOfFinOrder (φ i γ) := by
  classical
  revert h
  induction s using Finset.induction_on with
  | empty => intro _; exact ⟨1, by simp⟩
  | insert j s hj ih =>
    intro h
    obtain ⟨γ, hγ⟩ := ih (fun i hi => h i (Finset.mem_insert_of_mem hi))
    obtain ⟨ν, hν⟩ := h j (Finset.mem_insert_self j s)
    let N : ι → Set ℕ := fun i => {n | IsOfFinOrder (φ i (γ * ν ^ n))}
    have hsub : ∀ i ∈ insert j s, (N i).Subsingleton := by
      intro i hi n hn m hm
      have hor : ¬ IsOfFinOrder (φ i γ) ∨ ¬ IsOfFinOrder (φ i ν) := by
        rcases Finset.mem_insert.mp hi with rfl | hi
        · exact Or.inr hν
        · exact Or.inl (hγ i hi)
      simp only [N, Set.mem_ofPred_eq, map_mul, map_pow] at hn hm
      rcases lt_trichotomy n m with h' | h' | h'
      · exact (uniq _ _ hor hn hm h').elim
      · exact h'
      · exact (uniq _ _ hor hm hn h').elim
    have hfin : (⋃ i ∈ ((insert j s : Finset ι) : Set ι), N i).Finite :=
      (insert j s).finite_toSet.biUnion fun i hi => (hsub i (Finset.mem_coe.mp hi)).finite
    obtain ⟨n, hn⟩ := hfin.exists_notMem
    exact ⟨γ * ν ^ n, fun i hi h' => hn (Set.mem_biUnion (Finset.mem_coe.mpr hi) h')⟩

theorem main : GeneralLinearForms.Hk.St_avoid := by
  intro Γ ι _ s φ h
  have e : ∀ i x, IsOfFinOrder (φ i x) ↔ IsOfFinOrder ((φ i).toHomUnits x) := fun i x =>
    by rw [← Units.isOfFinOrder_val, MonoidHom.coe_toHomUnits]
  obtain ⟨γ, hγ⟩ := avoidG s (fun i => (φ i).toHomUnits) (fun i hi => by
    obtain ⟨γ, hγ⟩ := h i hi; exact ⟨γ, fun h' => hγ ((e i γ).mpr h')⟩)
  exact ⟨γ, fun i hi h' => hγ i hi ((e i γ).mp h')⟩

end GeneralLinearForms.Proofs₂.HeckeCharacterAvoidance
