import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.InvariantCentralSubgroup.IntermediateStatements

namespace AbsoluteGrothendieck.ProLSurfaceCentralSubgroup
noncomputable section
variable (l : ℕ) [Fact l.Prime]

theorem finite_locallyConstant_hom_zmod {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] (hG : Tfg G) :
    Finite {t : G →* Multiplicative (ZMod l) // IsLocallyConstant t} := by
  obtain ⟨S, hS, hd⟩ := hG
  have : NeZero l := ⟨(Fact.out : l.Prime).ne_zero⟩
  have : Finite S := hS
  refine Finite.of_injective (fun t => fun s : S => t.1 s.1) ?_
  intro t t' h
  have h1 : Subgroup.closure S ≤ t.1.eqLocus t'.1 := by
    rw [Subgroup.closure_le]
    intro s hs
    exact congrFun h ⟨s, hs⟩
  have h2 : IsClosed (t.1.eqLocus t'.1 : Set G) := by
    have h3 := (t.2.prodMk t'.2) {y | y.1 = y.2}ᶜ
    rw [Set.preimage_compl, isOpen_compl_iff] at h3
    exact h3
  have h4 := Subgroup.topologicalClosure_minimal _ h1 h2
  rw [hd] at h4
  exact Subtype.ext (MonoidHom.ext fun x => h4 (Subgroup.mem_top x))

theorem exists_normal_not_dvd_index_acts_trivially (p : ℕ) [Fact p.Prime] (hlp : l ≠ p) {G Φ : Type} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [Group Φ] (act : Φ →* MulAut G) (hG : Tfg G)
    (hc : ∀ π : Φ, Continuous (act π))
    (hp : ∀ (π : Φ) (t : G →* Multiplicative (ZMod l)), IsLocallyConstant t →
      ∃ j : ℕ, ∀ x : G, t (act (π ^ p ^ j) x) = t x) :
    ∃ N : Subgroup Φ, N.Normal ∧ ¬ l ∣ N.index ∧ ∀ π ∈ N, Tr l (act π).toMonoidHom := by
  let H := {t : G →* Multiplicative (ZMod l) // IsLocallyConstant t}
  have : Finite H := finite_locallyConstant_hom_zmod l hG
  let _ : MulAction Φ H :=
    { smul := fun π t => ⟨t.1.comp (act π⁻¹).toMonoidHom, t.2.comp_continuous (hc π⁻¹)⟩
      one_smul := fun t => Subtype.ext (MonoidHom.ext fun x => by
        show t.1 (act 1⁻¹ x) = t.1 x
        simp)
      mul_smul := fun a b t => Subtype.ext (MonoidHom.ext fun x => by
        show t.1 (act (a * b)⁻¹ x) = t.1 (act b⁻¹ (act a⁻¹ x))
        simp) }
  have hsm : ∀ (π : Φ) (t : H) (x : G), (π • t).1 x = t.1 (act π⁻¹ x) := fun π t x => rfl
  let σ : Φ →* Equiv.Perm H := MulAction.toPermHom Φ H
  have hpg : IsPGroup p σ.range := by
    rintro ⟨_, π, rfl⟩
    choose j hj using fun t : H => hp π⁻¹ t.1 t.2
    obtain ⟨k, hk⟩ := (Set.finite_range j).bddAbove
    refine ⟨k, Subtype.ext ?_⟩
    show σ π ^ p ^ k = 1
    rw [← map_pow]
    refine Equiv.ext fun t => ?_
    show π ^ p ^ k • t = t
    have h1 : π ^ p ^ j t ∈ MulAction.stabilizer Φ t := by
      refine Subtype.ext (MonoidHom.ext fun x => ?_)
      rw [hsm, ← inv_pow]
      exact hj t x
    obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le (hk ⟨t, rfl⟩)
    rw [hm, pow_add, pow_mul]
    exact pow_mem h1 _
  refine ⟨σ.ker, inferInstance, ?_, fun π hπ t ht x => ?_⟩
  · obtain ⟨n, hn⟩ := IsPGroup.iff_card.1 hpg
    rw [Subgroup.index_ker, hn]
    intro h
    exact hlp ((Nat.prime_dvd_prime_iff_eq Fact.out Fact.out).1 ((Fact.out : l.Prime).dvd_of_dvd_pow h))
  · have h1 : σ π⁻¹ = 1 := inv_mem hπ
    have h2 : π⁻¹ • (⟨t, ht⟩ : H) = ⟨t, ht⟩ := congrArg (fun e : Equiv.Perm H => e ⟨t, ht⟩) h1
    have h3 := hsm π⁻¹ ⟨t, ht⟩ x
    rw [h2, inv_inv] at h3
    exact h3.symm

end
end AbsoluteGrothendieck.ProLSurfaceCentralSubgroup
