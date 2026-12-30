import Gln.AnabelianGeometry.ProPReciprocityLaw.Density.Closure
import Gln.AnabelianGeometry.ProPReciprocityLaw.Density.Gram

set_option autoImplicit false

namespace MainClauses.AnabelianReciprocity.ProP.Density

variable {p g : ℕ} [Fact p.Prime] {P : Type} [Group P] [TopologicalSpace P] [IsTopologicalGroup P]

theorem Closure.fixesClass_of_conj_mul {α : MulAut P} {γ y : P}
    (h : FixesClass (MulAut.conj γ * α) y) : FixesClass α y := by
  simpa [FixesClass, commutatorElement_def, mul_assoc] using mul_mem ((commutator P).le_topologicalClosure
    (Subgroup.commutator_mem_commutator (Subgroup.mem_top (α y)) (Subgroup.mem_top γ))) h

variable [CompactSpace P] [TotallyDisconnectedSpace P]

theorem Closure.exists_linearIndependent (hP : IsProSurfaceGroup p g P) {n : ℕ} (hn : n ≤ 2 * g) :
    ∃ l : Fin n → P → PadicAlgCl p, LinearIndependent (PadicAlgCl p) l ∧
      ∀ i, Continuous (l i) ∧ ∀ x y, l i (x * y) = l i x + l i y := by
  obtain ⟨a, b, h⟩ := hP.exists_presentation
  have fox : foxRelation (1 : Character p P) a b = 0 := LinearMap.ext fun _ => by simp [foxRelation_apply]
  obtain ⟨l, hl⟩ := exists_linearIndependent_of_le_finrank (R := PadicAlgCl p)
      (M := crossedHoms (1 : Character p P)) (n := n) <| by
    rw [← LinearMap.finrank_range_of_inj (generatorValues_injective hP.1 h),
      range_generatorValues hP.1 h (by simp), fox, LinearMap.ker_zero]
    simpa [two_mul] using hn
  exact ⟨_, hl.map' _ (Submodule.ker_subtype _),
    fun i => ⟨(l i).2.1, fun x y => by simpa using (l i).2.2 x y⟩⟩

theorem bigAtCharacter [T2Space P] (density : LocalDensity p) {X : Curve p (PadicAlgCl p) P}
    (deep : IsDeep X g) : BigAtCharacter X g := by
  have := deep.six_le
  obtain ⟨C, _, _, _, e, he⟩ := Closure.exists_fieldCurve X.F (AlgebraicClosure X.E)
  obtain ⟨h, quotient, hh⟩ := Closure.exists_restriction he deep.surface.1
  obtain ⟨S, finite, hS⟩ := Closure.exists_eq_conj_mul_aut he hh quotient.surjective
  obtain ⟨ψ, hψ, ne, kills, big⟩ := density P C h S finite quotient
    (mt (Closure.isHyperelliptic_of_algEquiv e.symm) deep.not_hyperelliptic)
    (Closure.exists_linearIndependent deep.surface (by omega))
  obtain ⟨t, ht, ne, ker, gram⟩ := exists_hasGram deep.surface (by omega) hψ ne (N' := torelli X)
    (fun α ⟨⟨σ, _, eq⟩, tor⟩ => ⟨eq ▸ X.continuous_aut _, tor⟩)
    (by
      rintro κ ⟨⟨σ, hκ⟩, tor⟩
      obtain ⟨hσ, γ, rfl⟩ := hS σ κ hκ
      exact ⟨γ, _, ⟨⟨σ, hσ, rfl⟩, fun y => Closure.fixesClass_of_conj_mul (tor y)⟩, rfl⟩) big
  exact ⟨t, ht, ne, fun y hy => ker y (kills y fun m hm => hy m (Closure.isWeightOne he hh hm)), gram⟩

end MainClauses.AnabelianReciprocity.ProP.Density
