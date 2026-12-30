import Gln.ArtinConjecture.GaloisFields.GaloisCohomology.InductiveLift.LocalLiftsAboveP
set_option autoImplicit false
open scoped Matrix Classical Pointwise
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing ArtinGalois.Lift ArtinGalois.Newton
noncomputable section
namespace ArtinGaloisProofs.LiftingIterationStep

section same
variable {F : Fld}

theorem same_refl (P : Ideal Zb) : Same F P P := ⟨1, one_mem _, (one_smul _ _).symm⟩

theorem same_symm {P P' : Ideal Zb} (h : Same F P P') : Same F P' P := by
  obtain ⟨g, hg, rfl⟩ := h
  exact ⟨g⁻¹, inv_mem hg, (inv_smul_smul g P).symm⟩

theorem same_trans {P P' P'' : Ideal Zb} (h : Same F P P') (h' : Same F P' P'') : Same F P P'' := by
  obtain ⟨g, hg, rfl⟩ := h
  obtain ⟨g', hg', rfl⟩ := h'
  exact ⟨g' * g, mul_mem hg' hg, (mul_smul g' g P).symm⟩

theorem isMaximal_smul_of_isMaximal (g : G) {P : Ideal Zb} (h : P.IsMaximal) : (g • P).IsMaximal :=
  Ideal.map_isMaximal_of_equiv (MulSemiringAction.toRingEquiv G Zb g)

theorem natCast_mem_smul_ideal (g : G) {P : Ideal Zb} {p : ℕ} (h : (p : Zb) ∈ P) : (p : Zb) ∈ g • P := by
  have := Ideal.smul_mem_pointwise_smul g _ P h
  have e : g • (p : Zb) = p := by
    have := map_natCast (MulSemiringAction.toRingHom G Zb g) p
    rwa [MulSemiringAction.toRingHom_apply] at this
  rwa [e] at this

end same

section reps
variable {p : ℕ} [Fact p.Prime] (S : NewtonLiftingData p)

theorem same_std {P : Ideal Zb} (hP : P.IsMaximal) (hp : (p : Zb) ∈ P) :
    ∃ P₀ ∈ S.V, ∃ g ∈ Gal (kF S.δ S.F₀), Same S.F (g • P₀) P := by
  obtain ⟨d, hd0, hd⟩ := S.mod.ok.im
  obtain ⟨P₀, hP₀, g, hg, rfl⟩ := S.pl.cov P hP hp
  by_cases hgd : g S.δ = S.δ
  · exact ⟨P₀, hP₀, g, mem_gal_adjoinField_iff.2 ⟨hg, hgd⟩, same_refl _⟩
  · obtain ⟨c, hc, hcd⟩ := exists_move (not_mem_tr S.mod.ok.tr hd0 hd)
    have hg' : c⁻¹ * g ∈ Gal S.F₀ := (Gal _).mul_mem ((Gal _).inv_mem (gal_anti S.le hc)) hg
    have hgd' : (c⁻¹ * g) S.δ = S.δ := by
      rw [AlgEquiv.mul_apply, (sq_rat hd g).resolve_left hgd, map_neg, inv_move hd hcd, neg_neg]
    refine ⟨P₀, hP₀, c⁻¹ * g, mem_gal_adjoinField_iff.2 ⟨hg', hgd'⟩, c, hc, ?_⟩
    rw [smul_smul, mul_inv_cancel_left]

theorem fin_reps : ∃ T : Finset (Ideal Zb), (∀ P' ∈ T, ∃ P₀ ∈ S.V, ∃ g ∈ Gal (kF S.δ S.F₀), P' = g • P₀) ∧
    ∀ P₀ ∈ S.V, ∀ g ∈ Gal (kF S.δ S.F₀), ∃ P' ∈ T, Same S.F P' (g • P₀) := by
  have hfd : FiniteDimensional ℚ S.F := S.mod.ok.tr.1
  have hU : IsOpen ((Gal S.F : Subgroup G) : Set G) := IntermediateField.fixingSubgroup_isOpen S.F
  have := Subgroup.quotient_finite_of_isOpen (Gal S.F) hU
  have := Fintype.ofFinite (G ⧸ Gal S.F)
  let pick : G ⧸ Gal S.F → G := fun q =>
    if h : ∃ g ∈ Gal (kF S.δ S.F₀), g * q.out ∈ Gal S.F then h.choose else 1
  have hpick : ∀ q, pick q ∈ Gal (kF S.δ S.F₀) := by
    intro q; simp only [pick]; split_ifs with h
    · exact h.choose_spec.1
    · exact one_mem _
  refine ⟨(Finset.univ ×ˢ S.V).image (fun x => pick x.1 • x.2), ?_, ?_⟩
  · intro P' hP'
    obtain ⟨⟨q, P₀⟩, hx, rfl⟩ := Finset.mem_image.1 hP'
    exact ⟨P₀, (Finset.mem_product.1 hx).2, pick q, hpick q, rfl⟩
  · intro P₀ hP₀ g hg
    let q : G ⧸ Gal S.F := QuotientGroup.mk g⁻¹
    have hq : g * q.out ∈ Gal S.F := by
      have := inv_mem (QuotientGroup.eq.1 (QuotientGroup.out_eq' q))
      simpa [q, mul_inv_rev] using this
    have hex : ∃ g ∈ Gal (kF S.δ S.F₀), g * q.out ∈ Gal S.F := ⟨g, hg, hq⟩
    have hp1 : pick q * q.out ∈ Gal S.F := by
      simp only [pick, dif_pos hex]; exact hex.choose_spec.2
    refine ⟨pick q • P₀, Finset.mem_image.2 ⟨⟨q, P₀⟩, Finset.mem_product.2 ⟨Finset.mem_univ _, hP₀⟩, rfl⟩,
      (g * q.out) * (pick q * q.out)⁻¹, mul_mem hq (inv_mem hp1), ?_⟩
    rw [smul_smul]; congr 1; group

theorem places_V : ∃ V' : Finset (Ideal Zb), PlP p S.F V' ∧
    (∀ P' ∈ V', ∃ P₀ ∈ S.V, ∃ g ∈ Gal (kF S.δ S.F₀), P' = g • P₀) ∧
    ∀ P : Ideal Zb, P.IsMaximal → (p : Zb) ∈ P → ∃ P' ∈ V', Same S.F P' P := by
  obtain ⟨T, hT1, hT2⟩ := fin_reps S
  let rep : Ideal Zb → Ideal Zb := fun P => Classical.epsilon (fun Q => Q ∈ T ∧ Same S.F Q P)
  have hrep : ∀ P ∈ T, rep P ∈ T ∧ Same S.F (rep P) P := fun P hP =>
    Classical.epsilon_spec (p := fun Q => Q ∈ T ∧ Same S.F Q P) ⟨P, hP, same_refl P⟩
  have hrep_eq : ∀ P P', Same S.F P P' → rep P = rep P' := by
    intro P P' h
    simp only [rep]; congr 1; funext Q; apply propext
    exact and_congr Iff.rfl ⟨fun h1 => same_trans h1 h, fun h1 => same_trans h1 (same_symm h)⟩
  have hform : ∀ P' ∈ T.image rep, ∃ P₀ ∈ S.V, ∃ g ∈ Gal (kF S.δ S.F₀), P' = g • P₀ := by
    intro P' hP'
    obtain ⟨P, hP, rfl⟩ := Finset.mem_image.1 hP'
    exact hT1 _ (hrep P hP).1
  refine ⟨T.image rep, ⟨fun P' hP' => ?_, fun P1 h1 P2 h2 h12 => ?_⟩, hform, fun P hP hp => ?_⟩
  · obtain ⟨P₀, hP₀, g, -, rfl⟩ := hform P' hP'
    exact ⟨isMaximal_smul_of_isMaximal g (S.pl.max P₀ hP₀).1, natCast_mem_smul_ideal g (S.pl.max P₀ hP₀).2⟩
  · obtain ⟨Pa, ha, rfl⟩ := Finset.mem_image.1 h1
    obtain ⟨Pb, hb, rfl⟩ := Finset.mem_image.1 h2
    exact hrep_eq _ _ (same_trans (same_symm (hrep Pa ha).2) (same_trans h12 (hrep Pb hb).2))
  · obtain ⟨P₀, hP₀, g, hg, hs⟩ := same_std S hP hp
    obtain ⟨P', hP', hs'⟩ := hT2 P₀ hP₀ g hg
    exact ⟨rep P', Finset.mem_image_of_mem _ hP', same_trans (hrep P' hP').2 (same_trans hs' hs)⟩

end reps
end ArtinGaloisProofs.LiftingIterationStep
