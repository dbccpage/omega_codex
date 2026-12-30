import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProfiniteSurfaceGroup.CuspValues.RelatorGenerators

namespace AbsoluteGrothendieck.ProfiniteSurfaceGroupLocal.CuspValues
open Classical AbsoluteGrothendieck.CuspedSurfaceGroupWeights
noncomputable section

section
variable {X A : Type} [AddCommGroup A] {g n : ℕ} [DecidableEq X]

def relatorDifferenceSubgroup (s : surfaceGeneratorIndex₂ g n → Equiv.Perm X) (Z : AddSubgroup (surfaceGeneratorIndex₂ g n → X → A)) : Subgroup (Equiv.Perm X) where
  carrier := {γ | ∀ (y : X) (c0 : A), (Pi.single y c0 - Pi.single (γ y) c0 : X → A) ∈ Z.map (relatorAddHom s)}
  one_mem' := by intro y c0; simp
  mul_mem' {γ γ'} h h' := by
    intro y c0
    have := (Z.map (relatorAddHom s)).add_mem (h' y c0) (h (γ' y) c0)
    simpa [Equiv.Perm.mul_apply] using this
  inv_mem' {γ} h := by
    intro y c0
    have := (Z.map (relatorAddHom s)).neg_mem (h (γ⁻¹ y) c0)
    simpa using this

theorem perm_mul_inv_apply (a b : Equiv.Perm X) (u : X) : (a * b)⁻¹ u = b⁻¹ (a⁻¹ u) := by
  rw [mul_inv_rev]; rfl

theorem perm_mul_mul_inv_apply (a b c : Equiv.Perm X) (u : X) : (a * b * c)⁻¹ u = c⁻¹ (b⁻¹ (a⁻¹ u)) := by
  rw [mul_inv_rev, mul_inv_rev]; rfl

theorem exists_relatorFunction_eq_of_sum_eq_zero [Fintype X] (s : surfaceGeneratorIndex₂ g n → Equiv.Perm X) (Z : AddSubgroup (surfaceGeneratorIndex₂ g n → X → A))
    (hZa : ∀ (i : Fin g) (δ : X → A), Pi.single (Sum.inl i) δ ∈ Z)
    (hZb : ∀ (i : Fin g) (δ : X → A), Pi.single (Sum.inr (Sum.inl i)) δ ∈ Z)
    (hZx : ∀ (c : Fin n) (v : X) (c0 : A), Pi.single (Sum.inr (Sum.inr c))
      (Pi.single v c0 - Pi.single (s (Sum.inr (Sum.inr c)) v) c0 : X → A) ∈ Z)
    (hT : ∀ K : Subgroup (Equiv.Perm X), (∀ i : Fin g, s (Sum.inl i) ∈ K) → (∀ i : Fin g, s (Sum.inr (Sum.inl i)) ∈ K) →
      (∀ c : Fin n, s (Sum.inr (Sum.inr c)) ∈ K) → ∀ y y' : X, ∃ γ ∈ K, γ y = y')
    (x0 : X) (h : X → A) (hh : ∑ v : X, h v = 0) : ∃ z ∈ Z, relatorFunction s z = h := by
  set K := relatorDifferenceSubgroup s Z with hK
  have ha : ∀ i, commutatorPartialProd s i * (s (Sum.inl i) * s (Sum.inr (Sum.inl i)) * (s (Sum.inl i))⁻¹) *
      (commutatorPartialProd s i)⁻¹ ∈ K := by
    intro i y c0
    refine AddSubgroup.mem_map.2 ⟨_, hZa i (Pi.single ((commutatorPartialProd s i)⁻¹ y) c0), ?_⟩
    rw [relatorHom_apply]
    apply eq_single_sub_single_conj
    intro w
    rw [relatorFunction_single_inl, ← single_apply_perm_inv (s (Sum.inl i) * s (Sum.inr (Sum.inl i)) * (s (Sum.inl i))⁻¹), perm_mul_mul_inv_apply, inv_inv]
  have hb : ∀ i, commutatorPartialProd s i * (s (Sum.inl i) * s (Sum.inr (Sum.inl i)) * (s (Sum.inl i))⁻¹ *
      (s (Sum.inr (Sum.inl i)))⁻¹ * (s (Sum.inl i))⁻¹) * (commutatorPartialProd s i)⁻¹ ∈ K := by
    intro i
    have hm : (commutatorPartialProd s i * s (Sum.inl i)) * (s (Sum.inr (Sum.inl i)) * (s (Sum.inl i))⁻¹ *
        (s (Sum.inr (Sum.inl i)))⁻¹) * (commutatorPartialProd s i * s (Sum.inl i))⁻¹ ∈ K := by
      intro y c0
      refine AddSubgroup.mem_map.2 ⟨_, hZb i (Pi.single ((commutatorPartialProd s i * s (Sum.inl i))⁻¹ y) c0), ?_⟩
      rw [relatorHom_apply]
      apply eq_single_sub_single_conj
      intro w
      rw [relatorFunction_single_inr_inl, ← single_apply_perm_inv (s (Sum.inr (Sum.inl i)) * (s (Sum.inl i))⁻¹ * (s (Sum.inr (Sum.inl i)))⁻¹),
        perm_mul_mul_inv_apply, inv_inv, inv_inv]
      simp only [perm_mul_inv_apply]
    convert hm using 1
    group
  have hab := mem_of_partialProd_commutator_conj_mem K (fun i => s (Sum.inl i)) (fun i => s (Sum.inr (Sum.inl i))) ha hb
  have hQ : (List.ofFn (permCommutator s)).prod ∈ K := by
    apply Subgroup.list_prod_mem
    intro e he
    obtain ⟨j, rfl⟩ := List.mem_ofFn.1 he
    obtain ⟨h1, h2⟩ := hab j
    exact K.mul_mem (K.mul_mem (K.mul_mem h1 h2) (K.inv_mem h1)) (K.inv_mem h2)
  have hx : ∀ c, cuspPartialProd s c * s (Sum.inr (Sum.inr c)) * (cuspPartialProd s c)⁻¹ ∈ K := by
    intro c y c0
    refine AddSubgroup.mem_map.2 ⟨_, hZx c ((cuspPartialProd s c)⁻¹ y) c0, ?_⟩
    rw [relatorHom_apply]
    apply eq_single_sub_single_conj
    intro w
    rw [relatorFunction_single_inr_inr, Pi.sub_apply]
  have hxx := mem_of_conj_partialProd_mem K _ hQ (fun c => s (Sum.inr (Sum.inr c))) hx
  have hT' := hT K (fun i => (hab i).1) (fun i => (hab i).2) hxx
  have hmem : ∀ y, (Pi.single y (h y) - Pi.single x0 (h y) : X → A) ∈ Z.map (relatorAddHom s) := by
    intro y
    obtain ⟨γ, hγ, hγy⟩ := hT' y x0
    have := hγ y (h y)
    rwa [hγy] at this
  have hsum : h = ∑ y, (Pi.single y (h y) - Pi.single x0 (h y) : X → A) := by
    funext u
    simp only [Finset.sum_apply, Pi.sub_apply, Finset.sum_sub_distrib, Pi.single_apply]
    by_cases hu : u = x0
    · subst hu; simp [hh]
    · simp [hu]
  have hm : h ∈ Z.map (relatorAddHom s) := by
    rw [hsum]; exact AddSubgroup.sum_mem _ (fun y _ => hmem y)
  obtain ⟨z, hz, e⟩ := AddSubgroup.mem_map.1 hm
  exact ⟨z, hz, e⟩

end
end
end AbsoluteGrothendieck.ProfiniteSurfaceGroupLocal.CuspValues
