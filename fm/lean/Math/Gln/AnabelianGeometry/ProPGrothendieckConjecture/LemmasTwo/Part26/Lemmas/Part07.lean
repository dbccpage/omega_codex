import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part26.Lemmas.Part06

noncomputable section
namespace ProPGrothendieck.MotivicMarkedExtensions.T1
open Filter Topology Multiplicative AbsoluteGrothendieck.CuspedSurfaceGroupWeights.CuspDistribution
theorem heisenberg_central_commutator_eq_one {l : ℕ} (c : ZMod l) (x : kap_Heis l) : (⟨0, 0, c⟩ : kap_Heis l) * x * (⟨0, 0, c⟩ : kap_Heis l)⁻¹ * x⁻¹ = 1 := by
  simp only [kap_t_heis_mul, kap_t_heis_inv, kap_t_heis_one]
  ext <;> simp
variable {P : Type} [Group P] [TopologicalSpace P] [IsTopologicalGroup P]
namespace ramifiedLayerSetting
variable {p l : ℕ} {D I : Subgroup P} {U : OpenNormalSubgroup P} (h : ramifiedLayerSetting p l D I U) {n m : ℕ} {a b : Fin n → P} {a' b' : Fin m → U.toSubgroup}
include h
theorem kap (sP : IsProPSurfaceGroup l a b) (sU : IsProPSurfaceGroup l a' b') (nm : n < m) : ∃ κ : U.toSubgroup →* Multiplicative (ZMod l), Continuous κ ∧ κ ≠ 1 ∧ ∀ u : U.toSubgroup, u.1 ∈ D → κ u = 1 := by
  have := Fact.mk h.hl
  choose mk c ma mb using fun x : (Fin m → ZMod l) × (Fin m → ZMod l) => exists_continuous_character_of_generator_values sU x.1 x.2
  choose r cr er using fun x => h.ex (c x)
  obtain ⟨x, y, ne, e⟩ := Fintype.exists_ne_map_eq_of_card_lt (fun x => ((fun i => (r x (a i)).toAdd, fun i => (r x (b i)).toAdd) : (Fin n → ZMod l) × (Fin n → ZMod l))) (by
    simp only [Fintype.card_prod, Fintype.card_pi, Finset.prod_const, Finset.card_univ, Fintype.card_fin, ZMod.card]
    exact Nat.mul_lt_mul'' (Nat.pow_lt_pow_right h.hl.one_lt nm) (Nat.pow_lt_pow_right h.hl.one_lt nm))
  have rr : r x = r y := continuous_character_ext_generators sP (cr x) (cr y) (fun i => toAdd.injective (congrFun (congrArg Prod.fst e) i)) fun i => toAdd.injective (congrFun (congrArg Prod.snd e) i)
  refine ⟨mk x / mk y, (c x).div' (c y), fun q => ne ?_, fun u m => ?_⟩
  · have : mk x = mk y := div_eq_one.1 q
    exact Prod.ext (funext fun i => by rw [← ma x i, this, ma y i]) (funext fun i => by rw [← mb x i, this, mb y i])
  · rw [MonoidHom.div_apply, ← er x u m, ← er y u m, rr, div_self']
theorem pair (sP : IsProPSurfaceGroup l a b) (sU : IsProPSurfaceGroup l a' b') (nm : n < m) : ∃ (β α : U.toSubgroup →* Multiplicative (ZMod l)) (β' γ : P →* Multiplicative (ZMod l)), Continuous β ∧ Continuous α ∧ Continuous β' ∧ Continuous γ ∧
    (∀ u : U.toSubgroup, u.1 ∈ D → β' u = β u) ∧ (∀ u : U.toSubgroup, u.1 ∈ D → γ u = α u) ∧ surfaceCupForm a' b' β α = 0 ∧ surfaceCupForm a b β' γ ≠ 0 := by
  have := Fact.mk h.hl
  obtain ⟨κ, cκ, κ1, κD⟩ := h.kap sP sU nm
  obtain ⟨β, β', cβ, cβ', eβ, β1, oβ⟩ : ∃ (β : U.toSubgroup →* Multiplicative (ZMod l)) (β' : P →* Multiplicative (ZMod l)), Continuous β ∧ Continuous β' ∧ (∀ u : U.toSubgroup, u.1 ∈ D → β' u = β u) ∧ β' ≠ 1 ∧ surfaceCupForm a' b' κ β ≠ 0 := by
    obtain ⟨ε, cε, oε⟩ := om_form_nondegenerate sU cκ κ1
    obtain ⟨ε', cε', eε⟩ := h.ex cε
    by_cases e1 : ε' = 1
    · obtain ⟨δ, cδ, δa, -⟩ := exists_continuous_character_of_generator_values sP (fun _ => 1) 0
      have δ1 : δ ≠ 1 := fun q => by
        have := δa ⟨0, by have := sP.1; omega⟩
        rw [q] at this
        exact zero_ne_one this
      have cρ : Continuous (δ.comp U.toSubgroup.subtype) := cδ.comp continuous_subtype_val
      by_cases o : surfaceCupForm a' b' κ (δ.comp U.toSubgroup.subtype) = 0
      · exact ⟨ε * δ.comp U.toSubgroup.subtype, δ, cε.mul cρ, cδ, fun u m => by rw [MonoidHom.mul_apply, ← eε u m, e1, MonoidHom.one_apply, one_mul]; rfl, δ1, by rw [om_form_mul_right, o, add_zero]; exact oε⟩
      · exact ⟨_, δ, cρ, cδ, fun _ _ => rfl, δ1, o⟩
    · exact ⟨ε, ε', cε, cε', eε, e1, oε⟩
  obtain ⟨γ, cγ, oγ⟩ := om_form_nondegenerate sP cβ' β1
  have cρ : Continuous (γ.comp U.toSubgroup.subtype) := cγ.comp continuous_subtype_val
  have o2 : surfaceCupForm a' b' β κ ≠ 0 := by rw [om_form_antisymm]; exact neg_ne_zero.2 oβ
  refine ⟨β, γ.comp U.toSubgroup.subtype * κ ^ (-surfaceCupForm a' b' β (γ.comp U.toSubgroup.subtype) / surfaceCupForm a' b' β κ).val, β', γ, cβ, cρ.mul (cκ.pow _), cβ', cγ, eβ,
    fun u m => by rw [MonoidHom.mul_apply, MonoidHom.pow_apply, κD u m, one_pow, mul_one]; rfl, ?_, oγ⟩
  rw [om_form_mul_right, om_form_pow_right, ZMod.natCast_zmod_val, div_mul_cancel₀ _ o2, add_neg_cancel]
theorem nz (sP : IsProPSurfaceGroup l a b) {β α : U.toSubgroup →* Multiplicative (ZMod l)} {β' γ : P →* Multiplicative (ZMod l)} (cβ' : Continuous β') (cγ : Continuous γ) (eβ : ∀ u : U.toSubgroup, u.1 ∈ D → β' u = β u)
    (eγ : ∀ u : U.toSubgroup, u.1 ∈ D → γ u = α u) (oγ : surfaceCupForm a b β' γ ≠ 0) {φ : U.toSubgroup →* kap_Heis l} (pa : heisenbergFirstCoord₃.comp φ = β) (pb : heisenbergSecondCoord₂.comp φ = α) (V : OpenNormalSubgroup P) (i : ¬ p ∣ V.toSubgroup.index) :
    ∃ z : U.toSubgroup, z.1 ∈ D ∧ z.1 ∈ V.toSubgroup ∧ φ z ≠ 1 := by
  by_contra H
  push Not at H
  choose d dD dV using h.onU V i
  have wd : ∀ (x : P) (e : U.toSubgroup), e.1 ∈ D → x * e.1⁻¹ ∈ V.toSubgroup → φ (d x) = φ e := fun x e eD eV => by
    have : φ (d x * e⁻¹) = 1 := H _ (D.mul_mem (dD x) (D.inv_mem eD)) (by
      have := V.toSubgroup.mul_mem (V.toSubgroup.inv_mem (dV x)) eV
      simpa [mul_assoc] using this)
    rwa [map_mul, map_inv, mul_inv_eq_one] at this
  let ψ : P →* kap_Heis l := .mk' (fun x => φ (d x)) fun x y => by
    rw [← map_mul]
    exact wd _ _ (D.mul_mem (dD x) (dD y)) (by
      have := V.toSubgroup.mul_mem ((inferInstance : V.toSubgroup.Normal).conj_mem _ (dV y) x) (dV x)
      simpa [mul_assoc] using this)
  have ψD : ∀ u : U.toSubgroup, u.1 ∈ D → ψ u = φ u := fun u m => wd _ _ m (by simp [V.toSubgroup.one_mem])
  have lc : IsLocallyConstant ψ := isLocallyConstant_of_open_le_ker₂ ψ V.isOpen fun x hx => (wd x 1 D.one_mem (by simpa using hx)).trans (map_one φ)
  have e1 : heisenbergFirstCoord₃.comp ψ = β' := h.un (lc.comp heisenbergFirstCoord₃).continuous cβ' fun u m => by rw [eβ u m, ← pa]; exact congrArg heisenbergFirstCoord₃ (ψD u m)
  have e2 : heisenbergSecondCoord₂.comp ψ = γ := h.un (lc.comp heisenbergSecondCoord₂).continuous cγ fun u m => by rw [eγ u m, ← pb]; exact congrArg heisenbergSecondCoord₂ (ψD u m)
  exact oγ (by rw [← e1, ← e2]; exact surfaceCupForm_heisenberg_eq_zero sP.2.1 ψ)
end ramifiedLayerSetting
end ProPGrothendieck.MotivicMarkedExtensions.T1
