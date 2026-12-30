import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.VersalDeformation.Defs
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.DeterminantWildPart
open ArtinAllFields ArtinAllFields.EF ArtinAllFields.EF.EveryFieldAutomorphy ArtinSoluble ArtinSoluble.L ArtinAllFields.Gal IsLocalRing ArtinAllFieldsProofs.EventuallyVersal
open ArtinAllFields.EF.RankInduction₂ (WildPrime TamePrime far)

theorem desc_loc {p : ℕ} [Fact p.Prime] {E₁ : ImagQuad p} {F : Fld E₁} {L : Type} [CommRing L] [CA.IsCNL L]
    (hp : (p : L) ∈ maximalIdeal L) (v : F.Prime) (ψ : Dec v → L) (mul : ∀ g h, ψ (g * h) = ψ g * ψ h)
    (mem : ∀ g, ψ g - 1 ∈ maximalIdeal L) (cont : ∀ k : ℕ, ∀ᶠ g in nhds (1 : Dec v), ψ g - 1 ∈ maximalIdeal L ^ k)
    (tors : ∀ g : Dec v, (g : F.G) ∈ Tors v → ψ g = 1) :
    ∃ ψ' : v.H →* L, (∀ h, ψ' h - 1 ∈ maximalIdeal L) ∧ (∀ h, IsOfFinOrder h → ψ' h = 1) ∧
      ∀ g : Dec v, ψ' (cl v.D Set.univ ((g : F.G) : 𝔾 p)) = ψ g := by
  have u : ∀ g, IsUnit (ψ g) := fun g => by
    by_contra hu
    have h2 := (maximalIdeal L).sub_mem ((mem_maximalIdeal _).2 hu) (mem g)
    rw [sub_sub_cancel] at h2
    exact (mem_maximalIdeal _).1 h2 isUnit_one
  have one : ψ 1 = 1 := (u 1).mul_left_cancel (by rw [← mul, one_mul, mul_one])
  let e : v.D →* Dec v :=
    { toFun := fun x => ⟨⟨x.1, x.2.2⟩, x.2.1⟩
      map_one' := rfl
      map_mul' := fun _ _ => rfl }
  have econt : Continuous e := (continuous_subtype_val.subtype_mk fun x => x.2.2).subtype_mk _
  let φ : v.D →* L :=
    { toFun := fun x => ψ (e x)
      map_one' := by rw [map_one, one]
      map_mul' := fun x y => by rw [map_mul, mul] }
  let U : ℕ → Subgroup v.D := fun k =>
    ((Units.map (Ideal.Quotient.mk (maximalIdeal L ^ k)).toMonoidHom).comp φ.toHomUnits).ker
  have hU : ∀ k (x : v.D), x ∈ U k ↔ φ x - 1 ∈ maximalIdeal L ^ k := fun k x => by
    rw [← Ideal.Quotient.eq, map_one]
    simp [U, MonoidHom.mem_ker, Units.ext_iff]
  have op : ∀ k, IsOpen (U k : Set v.D) := fun k => by
    refine Subgroup.isOpen_of_mem_nhds _ (g := 1) ?_
    have h := (econt.tendsto 1).eventually ((map_one e).symm ▸ cont k)
    exact h.mono fun x hx => (hU k x).2 hx
  have pw : ∀ k, ∀ a : L, a - 1 ∈ maximalIdeal L → a ^ p ^ k - 1 ∈ maximalIdeal L ^ k := by
    intro k a ha
    induction k with
    | zero => simp
    | succ k ih =>
      have h1 : a ^ p ^ k - 1 ∈ maximalIdeal L := by
        have := sub_dvd_pow_sub_pow a 1 (p ^ k)
        rw [one_pow] at this
        exact Ideal.mem_of_dvd _ this ha
      have hs : (∑ i ∈ Finset.range p, (a ^ p ^ k) ^ i) ∈ maximalIdeal L := by
        rw [← residue_eq_zero_iff] at hp h1 ⊢
        rw [map_sub, map_one, sub_eq_zero] at h1
        simp only [map_sum, map_pow, map_natCast] at hp h1 ⊢
        simp [h1, hp]
      rw [pow_succ p k, pow_mul, ← geom_sum_mul (a ^ p ^ k) p, pow_succ' (maximalIdeal L)]
      exact Ideal.mul_mem_mul hs ih
  have kl : ∀ x ∈ clKer v.D Set.univ, φ x = 1 := fun x hx => by
    rw [← sub_eq_zero]
    refine IsHausdorff.haus (I := maximalIdeal L) inferInstance _ fun k => ?_
    rw [SModEq.zero, smul_eq_mul, Ideal.mul_top]
    refine (hU k x).1 (Subgroup.mem_sInf.1 hx (U k) ⟨op k, ?_, ⟨k, fun g => ?_⟩, fun w hw => (hw trivial).elim⟩)
    · exact Abelianization.commutator_subset_ker _
    · rw [hU, map_pow]
      exact pw k _ (mem _)
  refine ⟨QuotientGroup.lift (clKer v.D Set.univ) φ fun x hx => kl x hx, ?_, ?_, ?_⟩
  · rintro ⟨x⟩
    exact mem _
  · rintro ⟨x⟩ hx
    refine tors (e x) ⟨(e x).2, ?_⟩
    have hcl : cl v.D Set.univ ((e x : F.G) : 𝔾 p) = toCl v.D Set.univ x := dif_pos x.2
    rw [hcl]
    exact hx
  · intro g
    have hm : ((g : F.G) : 𝔾 p) ∈ v.D := ⟨g.2, (g : F.G).2⟩
    rw [cl, dif_pos hm]
    rfl

end ArtinAllFieldsProofs.DeterminantWildPart
