import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.LiftsInTowers.SecondStatement
set_option autoImplicit false
open DworkFamily.St ArtinGalois.Data ArtinGalois.Lift ArtinGalois.BMid ArtinGalois.AutomorphyLiftingGlobalData ArtinGalois.Loc
open scoped Pointwise NumberField Classical Topology
noncomputable section
namespace ArtinGaloisProofs.B3pre2

def LiftsConnectedAboveP : Prop := ∀ (p : ℕ) [Fact p.Prime] (d1 : I1) (d2 : I2 d1) (d3 : I3 p d1 d2) (d4 : I4 d3) (d5 : I5 d4)
  (d6 : I6 d5) (d7 : I7 d6) (d8 : I8 d7) (d9 : I9 d8) (E : LocalLiftingRing.Cf p) (r₀ r₁ : AbsGaloisRat → GL (Fin p) (LocalLiftingRing.OE E)),
  d6.Claims → d8.Claims → d9.Claims → Lifts d9 E r₀ r₁ →
  ∀ P : Ideal Zb, P.IsMaximal → (p : Zb) ∈ P → LieOverSamePlace d2.E P d3.P →
    Approx (kF (ArtinGalois.Data.sq (-(d2.q1 : ℚ))) d9.F) P (LocalLiftingRing.push (ArtinGalois.Lift.toPadicAlgClosure E) r₀) (LocalLiftingRing.push (ArtinGalois.Lift.toPadicAlgClosure E) r₁) ∧
    RepAt (kF (ArtinGalois.Data.sq (-(d2.q1 : ℚ))) d9.F) P (LocalLiftingRing.push (ArtinGalois.Lift.toPadicAlgClosure E) r₀) ∧
    RepAt (kF (ArtinGalois.Data.sq (-(d2.q1 : ℚ))) d9.F) P (LocalLiftingRing.push (ArtinGalois.Lift.toPadicAlgClosure E) r₁)

theorem normal_conj {K : Fld} [Normal ℚ K] (g : AbsGaloisRat) {h : AbsGaloisRat} (hh : h ∈ Gal K) : g * h * g⁻¹ ∈ Gal K := by
  refine mem_gal.2 fun x hx => ?_
  have hx' : g⁻¹ x ∈ K := by
    have := (IntermediateField.normal_iff_forall_map_le'.1 ‹Normal ℚ K›) g⁻¹
    exact this ⟨x, hx, rfl⟩
  simp only [AlgEquiv.mul_apply]
  rw [mem_gal.1 hh _ hx']
  exact g.apply_symm_apply x

theorem closure_ex {K : Fld} (hK : FiniteDimensional ℚ K) : ∃ K' : Fld, FiniteDimensional ℚ K' ∧ Normal ℚ K' ∧ K ≤ K' :=
  ⟨IntermediateField.normalClosure ℚ K Qb, normalClosure.is_finiteDimensional ℚ K Qb,
    normalClosure.normal ℚ K Qb, IntermediateField.le_normalClosure K⟩

theorem nhds_ex {U : Set AbsGaloisRat} (hU : U ∈ 𝓝 (1 : AbsGaloisRat)) :
    ∃ K : Fld, FiniteDimensional ℚ K ∧ Normal ℚ K ∧ ((Gal K : Subgroup AbsGaloisRat) : Set AbsGaloisRat) ⊆ U := by
  obtain ⟨K, h1, h2, h3⟩ := (krullTopology_mem_nhds_one_iff_of_normal ℚ Qb U).1 hU
  exact ⟨K, h1, h2, h3⟩

theorem reps (F : Fld) (hF : FiniteDimensional ℚ F) (P₀ : Ideal Zb) [P₀.IsMaximal] {l : ℕ} (hl : l.Prime)
    (hl0 : (l : Zb) ∈ P₀) :
    ∃ W : Finset (Ideal Zb), (∀ P ∈ W, P.IsMaximal ∧ ∃ τ : AbsGaloisRat, P = τ • P₀) ∧
      (∀ P ∈ W, ∀ P' ∈ W, LieOverSamePlace F P P' → P = P') ∧
      ∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∈ P → ∃ P1 ∈ W, AutomorphyLiftingStatement.Same F P1 P := by
  haveI := Fact.mk hl
  let f : AbsGaloisRat → (F →ₐ[ℚ] Qb) := fun σ => (σ⁻¹ : AbsGaloisRat).toAlgHom.comp F.val
  have : Finite (F →ₐ[ℚ] Qb) := inferInstance
  have hfin : (Set.range f).Finite := Set.toFinite _
  let σe : (F →ₐ[ℚ] Qb) → AbsGaloisRat := fun e => if h : ∃ σ, f σ = e then Classical.choose h else 1
  have hσe : ∀ τ, f (σe (f τ)) = f τ := fun τ => by
    have h : ∃ σ, f σ = f τ := ⟨τ, rfl⟩
    have e : σe (f τ) = Classical.choose h := dif_pos h
    rw [e]; exact Classical.choose_spec h
  let W0 : Finset (Ideal Zb) := hfin.toFinset.image fun e => σe e • P₀
  have hW0 : ∀ P ∈ W0, P.IsMaximal ∧ ∃ τ : AbsGaloisRat, P = τ • P₀ := by
    intro P hP
    obtain ⟨e, -, rfl⟩ := Finset.mem_image.1 hP
    exact ⟨smul_max' _ P₀, _, rfl⟩
  have key1 : ∀ τ : AbsGaloisRat, ∃ P1 ∈ W0, AutomorphyLiftingStatement.Same F P1 (τ • P₀) := by
    intro τ
    refine ⟨σe (f τ) • P₀, Finset.mem_image.2 ⟨f τ, (Set.Finite.mem_toFinset hfin).2 ⟨τ, rfl⟩, rfl⟩,
      τ * (σe (f τ))⁻¹, mem_gal.2 fun x hx => ?_, ?_⟩
    · have := congrArg (fun φ : F →ₐ[ℚ] Qb => φ ⟨x, hx⟩) (hσe τ)
      simp only [f] at this
      change τ ((σe (f τ))⁻¹ x) = x
      have e2 : (σe (f τ))⁻¹ x = τ⁻¹ x := this
      rw [e2]; exact τ.apply_symm_apply x
    · rw [← mul_smul, inv_mul_cancel_right]
  let rep : Ideal Zb → Ideal Zb := fun P =>
    Classical.epsilon fun P' => P' ∈ W0 ∧ P'.under (𝓞 F) = P.under (𝓞 F)
  have hrep : ∀ P ∈ W0, rep P ∈ W0 ∧ (rep P).under (𝓞 F) = P.under (𝓞 F) := fun P hP =>
    Classical.epsilon_spec (p := fun P' => P' ∈ W0 ∧ P'.under (𝓞 F) = P.under (𝓞 F)) ⟨P, hP, rfl⟩
  have hrep_eq : ∀ P P' : Ideal Zb, P.under (𝓞 F) = P'.under (𝓞 F) → rep P = rep P' := by
    intro P P' h; simp only [rep, h]
  refine ⟨W0.image rep, fun P hP => ?_, fun P hP P' hP' hs => ?_, fun P hP hlP => ?_⟩
  · obtain ⟨P1, hP1, rfl⟩ := Finset.mem_image.1 hP
    exact hW0 _ (hrep P1 hP1).1
  · obtain ⟨P1, hP1, rfl⟩ := Finset.mem_image.1 hP
    obtain ⟨P2, hP2, rfl⟩ := Finset.mem_image.1 hP'
    apply hrep_eq
    unfold LieOverSamePlace at hs
    rw [← (hrep P1 hP1).2, ← (hrep P2 hP2).2, hs]
  · obtain ⟨τ, rfl⟩ := conj_all (p := l) P P₀ hlP hl0
    obtain ⟨P1, hP1, hs⟩ := key1 τ
    refine ⟨rep P1, Finset.mem_image.2 ⟨P1, hP1, rfl⟩, same_trans ?_ hs⟩
    have := (hW0 _ (hrep P1 hP1).1).1
    have := (hW0 _ hP1).1
    exact same_of_samePl (hrep P1 hP1).2

end ArtinGaloisProofs.B3pre2
