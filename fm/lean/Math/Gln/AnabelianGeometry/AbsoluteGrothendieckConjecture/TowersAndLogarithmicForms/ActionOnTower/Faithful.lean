import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TowersAndLogarithmicForms.ActionOnTower.Compatibility
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.DeterminantFactorization.SurfaceGroupStatements

namespace AbsoluteGrothendieck.CrossedProductTowers.E3
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.L0
noncomputable section
variable {p : ℕ} [Fact p.Prime] {X : Ctx p} {A : Arith X}

theorem isSurfaceGroup_geometric (X : Ctx p) : AbsoluteGrothendieck.DeterminantFactorization.IsProPSurfaceGroup₂ p X.F := ⟨X.hyp.1.2.2.1, Or.inr ⟨X.g, X.n, X.α, X.β, X.x, X.hyp.2.1⟩⟩

theorem eq_one_of_pow_eq_one_surface (hGi : AbsoluteGrothendieck.DeterminantFactorization.SurfaceSubgroupFirstProperty p) (X : Ctx p) {y : X.F} {k : ℕ} (hk : 0 < k) (h : y ^ k = 1) :
    y = 1 := by
  by_contra hy
  exact (hGi X.F (isSurfaceGroup_geometric X) y hy).1 k hk h

theorem e3_pow_mem {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
    {D : Subgroup G} (hD : IsOpen (D : Set G)) (k : G) : ∃ n : ℕ, 0 < n ∧ k ^ n ∈ D := by
  have := Subgroup.quotient_finite_of_isOpen D hD
  obtain ⟨i, j, hij, he⟩ := Finite.exists_ne_map_eq_of_infinite (fun n : ℕ => (QuotientGroup.mk (k ^ n) : G ⧸ D))
  have key : ∀ a b : ℕ, a < b → (QuotientGroup.mk (k ^ a) : G ⧸ D) = QuotientGroup.mk (k ^ b) →
      ∃ n : ℕ, 0 < n ∧ k ^ n ∈ D := by
    intro a b hab he
    refine ⟨b - a, Nat.sub_pos_of_lt hab, ?_⟩
    have h2 := QuotientGroup.eq.1 he
    have h3 : (k ^ a)⁻¹ * k ^ b = k ^ (b - a) := by
      rw [inv_mul_eq_iff_eq_mul, ← pow_add, Nat.add_sub_cancel' hab.le]
    rwa [h3] at h2
  rcases lt_or_gt_of_ne hij with h | h
  · exact key i j h he
  · exact key j i h he.symm

theorem e3_faith (H : e3_Hyp X A) (hGi : AbsoluteGrothendieck.DeterminantFactorization.SurfaceSubgroupFirstProperty p) (h81 : BranchedTowerGroupIsOpen A) (T : Pre A) (hT : T.Tower)
    (hB : T.Br) : Function.Injective (e3_act H T hT hB) := by
  rw [injective_iff_map_eq_one]
  intro f hf
  have hid : ∀ z, e3_ψ H T hT hB f z = z := fun z => by
    rw [← e3_act_apply, hf]; rfl
  have hσ : ∀ s : Qb p, galoisComponent₂ f s = s := fun s => by
    apply (algebraMap (Qb p) T.KK).injective
    rw [← (e3_ψ_good H T hT hB f).1, hid]
  have hr : f.right = 1 := by
    apply Subtype.ext
    exact AlgEquiv.ext hσ
  have hf' : f = SemidirectProduct.inl f.left := by
    conv_lhs => rw [← SemidirectProduct.inl_left_mul_inr_right f, hr, map_one, mul_one]
  set d := f.left
  obtain ⟨n, hn, hdn⟩ := e3_pow_mem (h81 T hT hB) d
  have hE : SemidirectProduct.inl (d ^ n) ∈ T.E := hdn
  have h1 : T.act ⟨_, hE⟩ = 1 := by
    ext z
    have k := congrArg (fun φ : T.KK →+* T.KK => φ z) (e3_nat H T hT hB ⟨_, hE⟩)
    simp only at k
    change T.act ⟨_, hE⟩ z = z
    have k' : T.act ⟨_, hE⟩ z = e3_ψ H T hT hB (SemidirectProduct.inl (d ^ n)) z := k.symm
    rw [k', ← e3_act_apply, map_pow, ← hf', map_pow, hf, one_pow]; rfl
  have h2 : (⟨_, hE⟩ : T.E) = 1 := T.faith (h1.trans (map_one _).symm)
  have h3 : d ^ n = 1 := e3_inl_inj (by
    have := congrArg Subtype.val h2
    simpa using this)
  rw [hf', eq_one_of_pow_eq_one_surface hGi X hn h3, map_one]

end
end AbsoluteGrothendieck.CrossedProductTowers.E3
