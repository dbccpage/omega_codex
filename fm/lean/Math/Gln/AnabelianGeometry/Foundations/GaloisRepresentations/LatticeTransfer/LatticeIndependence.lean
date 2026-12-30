import Mathlib
import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.LatticeTransfer.StableLiftStatement
import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.LatticeTransfer.IndependenceRestriction
import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.LatticeTransfer.FiniteDimensionalSpan
import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.EquivariantMapCount.MatrixRingMap
noncomputable section
open Classical Filter Matrix Polynomial
namespace PadicSections.G.LocalCurveModels
open PadicSections.B PadicSections.G.SectionDatumSenTheory
open ArtinSchreierPicard (Val IsPrincipalDivisorOf Ac OnK PicardTorsionBasis Fx)

set_option maxHeartbeats 1000000 in
set_option synthInstance.maxHeartbeats 400000 in
theorem transferLatticeIndependent_of_stableLift (hU4 : U4) (hDa : EquivariantMapCountData) (hLf : StableLiftStatement) : TransferLatticeIndependent := by
  intro l f r _ k ρ R Ω κ F B _ _ _ _ _ _ _ P b a ε E Y M τ S X k₀ T φ θ ζ ζ' g hGc hSc hRs ι hIc
    F' _ _ M' τ' r' S' X' T' φ' N n g' ψ hGc' hN hRs' hW hDj hCm hsup hψ hLa ι' hIc'
  obtain ⟨U0, io, hWU, hst, hIo, hinj⟩ := hLf l f r k ρ R Ω κ F B P b a ε E Y M τ S X k₀ T φ θ ζ ζ' g hGc hSc hRs
    ι hIc F' M' τ' r' S' X' T' φ' N n g' ψ hGc' hN hRs' hW hDj hCm hsup hψ hLa
  have hV : Vp T φ θ ≠ ⊥ := by
    intro hV
    apply hW
    have h0 : ∀ i, ψ i = 0 := fun i => LinearMap.ext fun x => by
      have hx0 : x = 0 := Subtype.ext ((Submodule.eq_bot_iff _).1 hV x.1 x.2)
      rw [hx0, map_zero, LinearMap.zero_apply]
    have htop : (⊤ : Submodule ℚ_[l] (Vp T' φ' (N * θ))) = ⊥ := by
      rw [← hsup]; simp only [h0, LinearMap.range_zero, iSup_bot]
    refine (Submodule.eq_bot_iff _).2 (fun w hw => ?_)
    have hm : (⟨w, hw⟩ : Vp T' φ' (N * θ)) ∈ (⊥ : Submodule ℚ_[l] (Vp T' φ' (N * θ))) := by
      rw [← htop]; exact Submodule.mem_top
    exact congrArg Subtype.val ((Submodule.mem_bot _).1 hm)
  haveI : Nontrivial (Vp T φ θ) := Submodule.nontrivial_iff_ne_bot.2 hV
  obtain ⟨p, gE, s, Tu, m, n', hdeg, hirr, hp0, -⟩ := hDa l f r k ρ R Ω κ F B P b a ε E Y M τ S X k₀ T φ θ ζ ζ' g
    hGc hSc hRs (Vp T φ θ) (fun v => ⟨fun hv => ⟨hv, fun n => (hIc ⟨v, hv⟩ n).fst⟩, fun h => h.1⟩) ι g hIc hRs
  have hA : aeval (g none) (minpoly ℚ_[l] θ) = 0 := by
    apply LinearMap.ext; intro v; apply Subtype.ext
    rw [coe_aeval_eq_aeval_of_agree (mq T φ) (g none) (fun v => (hRs v).1), LinearMap.zero_apply, Submodule.coe_zero]
    exact LinearMap.mem_ker.1 v.2
  obtain ⟨Q, c, hc, hQ⟩ := exists_int_polynomial_eq_minpoly_mul_C θ N hN (g none) hA p hdeg hirr hp0

  obtain ⟨-, -, -, -, nB, u, u', NB, hBl⟩ := hGc'
  have hBl1 : ∃ NB', NB' ≠ 0 ∧ IsRationalDualBasisFamily (n := nB) M' k τ' a u u' NB' := by
    by_cases h : ∃ _ : Fin M'.n, True
    · obtain ⟨i, -⟩ := h; exact ⟨NB, (hBl i).1.1.ne', hBl⟩
    · exact ⟨1, one_ne_zero, fun i => absurd ⟨i, trivial⟩ h⟩
  obtain ⟨NB', hNB', hBl'⟩ := hBl1
  obtain ⟨-, -, -, J, J', -, -, hIdLa, hLaJ⟩ := hU4 l f r' k ρ R Ω κ F' B P b a ε E Y M' τ' S' X' nB u u' NB' hBl'
  have hfdLa := finiteDimensional_span_lattice_of_factors (InducedHomLattice X' E) NB' hNB' J J' {1, Y.I 0, Y.I 1, Y.I 0 * Y.I 1} (Set.toFinite _)
    (fun j hj => (hLaJ j hj).1) (fun j hj => (hLaJ j hj).2.2.2)
  obtain ⟨fo, hfo⟩ : ∃ fo : (S'.Z →ₗ[ℚ_[l]] E.toSv.Z) →ₗ[ℚ_[l]] (U0 →ₗ[ℚ_[l]] E.toSv.Z), ∀ j, fo j = j ∘ₗ io :=
    ⟨LinearMap.lcomp ℚ_[l] E.toSv.Z io, fun j => rfl⟩
  obtain ⟨L, hL⟩ : ∃ L : AddSubgroup (U0 →ₗ[ℚ_[l]] E.toSv.Z), L = AddSubgroup.closure {x | ∃ j ∈ InducedHomLattice X' E, x = fo j} :=
    ⟨_, rfl⟩
  have hIdL : PreservesLinearIndependence l L := hL ▸ linearIndependence_image_of_injOn_span (InducedHomLattice X' E) fo hIdLa (fun j hj hj0 => hinj j hj (by rw [← hfo]; exact hj0))
  have hfdL : FiniteDimensional ℚ_[l] (Submodule.span ℚ_[l] (L : Set (U0 →ₗ[ℚ_[l]] E.toSv.Z))) := by
    have hle : Submodule.span ℚ_[l] (L : Set (U0 →ₗ[ℚ_[l]] E.toSv.Z)) ≤
        (Submodule.span ℚ_[l] (InducedHomLattice X' E : Set (S'.Z →ₗ[ℚ_[l]] E.toSv.Z))).map fo := by
      rw [Submodule.span_le]
      intro x hx
      have hcl : L ≤ ((Submodule.span ℚ_[l] (InducedHomLattice X' E : Set (S'.Z →ₗ[ℚ_[l]] E.toSv.Z))).map fo).toAddSubgroup := by
        rw [hL, AddSubgroup.closure_le]
        rintro w ⟨j, hj, rfl⟩
        exact ⟨j, Submodule.subset_span hj, rfl⟩
      exact hcl hx
    exact Submodule.finiteDimensional_of_le hle

  obtain ⟨A, hAv⟩ : ∃ A : Module.End ℚ_[l] U0, ∀ v : U0, (A v).1 = mq T' φ' v.1 :=
    ⟨(mq T' φ').restrict hst, fun v => rfl⟩
  obtain ⟨κ0, hκv⟩ : ∃ κ0 : Vp T' φ' (N * θ) →ₗ[ℚ_[l]] U0, ∀ v, (κ0 v).1 = v.1 :=
    ⟨Submodule.inclusion hWU, fun v => rfl⟩
  have hQc : ∀ x, aeval (mq T' φ') (Q.map (Int.castRingHom ℚ_[l])) x =
      c • aeval (mq T' φ') (minpoly ℚ_[l] ((N : ℂ_[l]) * θ)) x := by
    intro x
    rw [hQ, map_mul, aeval_C, Module.End.mul_apply, Module.algebraMap_end_apply, map_smul]
  have hker : ∀ v : U0, v ∈ LinearMap.ker (aeval A (Q.map (Int.castRingHom ℚ_[l]))) ↔ v.1 ∈ Vp T' φ' (N * θ) := by
    intro v
    rw [LinearMap.mem_ker, ← Subtype.coe_inj, coe_aeval_eq_aeval_of_agree (mq T' φ') A hAv, hQc, Submodule.coe_zero,
      smul_eq_zero, or_iff_right hc]
    exact LinearMap.mem_ker.symm
  have hκ : LinearMap.range κ0 = LinearMap.ker (aeval A (Q.map (Int.castRingHom ℚ_[l]))) := by
    ext v
    rw [hker]
    constructor
    · rintro ⟨w, rfl⟩; rw [hκv]; exact w.2
    · intro hv; exact ⟨⟨v.1, hv⟩, Subtype.ext (hκv _)⟩
  have hD : Disjoint (LinearMap.ker (aeval A (Q.map (Int.castRingHom ℚ_[l]))))
      (LinearMap.range (aeval A (Q.map (Int.castRingHom ℚ_[l])))) := by
    rw [Submodule.disjoint_def]
    intro v hv1 hv2
    have h1 := (hker v).1 hv1
    obtain ⟨w, hw⟩ := hv2
    have h2 : v.1 ∈ LinearMap.range (aeval (mq T' φ') (minpoly ℚ_[l] ((N : ℂ_[l]) * θ))) := by
      refine ⟨c • w.1, ?_⟩
      rw [map_smul, ← hQc, ← coe_aeval_eq_aeval_of_agree (mq T' φ') A hAv, hw]
    exact Subtype.ext ((Submodule.disjoint_def.1 hDj) _ h1 h2)

  have hgen : ∀ jj ∈ InducedHomLattice X' E, IsInSaturation L (fo jj ∘ₗ A) := by
    intro jj hjj
    obtain ⟨j', hj', N', hN', hrel⟩ := hLa jj hjj
    refine ⟨N', hN', ?_⟩
    have e : N' • (fo jj ∘ₗ A) = fo j' := by
      apply LinearMap.ext; intro v
      have hy := hIo v
      have hz : X'.PicardSequenceMapsTo (φ' ∘ fun n => T'.b ((((l : ℚ_[l]) ^ n)⁻¹) • v.1)) (io (A v)) := by
        have h := hIo (A v)
        have hf : (φ' ∘ fun n => T'.b ((((l : ℚ_[l]) ^ n)⁻¹) • v.1)) =
            fun n => T'.b ((((l : ℚ_[l]) ^ n)⁻¹) • (A v).1) := by
          funext n
          rw [Function.comp_apply, PadicSections.G.EquivariantMatrixRingMap.spec T' φ', map_smul, hAv]
        rw [hf]; exact h
      have e1 : (N' • (fo jj ∘ₗ A)) v = N' • jj (io (A v)) :=
        (LinearMap.smul_apply N' (fo jj ∘ₗ A) v).trans (congrArg (fun w => N' • w)
          ((LinearMap.comp_apply (fo jj) A v).trans
            ((LinearMap.congr_fun (hfo jj) (A v)).trans (LinearMap.comp_apply jj io (A v)))))
      have e2 : fo j' v = j' (io v) := (LinearMap.congr_fun (hfo j') v).trans (LinearMap.comp_apply j' io v)
      refine e1.trans (Eq.trans ?_ e2.symm)
      rw [hrel _ _ _ hy hz]
    rw [e, hL]
    exact AddSubgroup.subset_closure ⟨j', hj', rfl⟩
  have ha : ∀ j ∈ L, IsInSaturation L (j ∘ₗ A) := by
    intro j hj
    rw [hL] at hj
    induction hj using AddSubgroup.closure_induction with
    | mem x hx => obtain ⟨jj, hjj, rfl⟩ := hx; exact hgen jj hjj
    | zero => exact ⟨1, one_ne_zero, by rw [LinearMap.zero_comp A, smul_zero]; exact L.zero_mem⟩
    | add x y _ _ hx hy => rw [LinearMap.add_comp A y x]; exact isInSaturation_linearMap_add hx hy
    | neg x _ hx =>
      obtain ⟨M0, hM0, hM0x⟩ := hx
      exact ⟨M0, hM0, by rw [LinearMap.neg_comp A x, smul_neg]; exact L.neg_mem hM0x⟩
  have hfin := linearIndependence_restriction_of_range_eq_ker A Q κ0 L hκ hD hIdL hfdL ha
  have hι : ι' = io ∘ₗ κ0 := lift_unique_of_Ic X' T' ι' (io ∘ₗ κ0) hIc'
    (fun v => by have h := hIo (κ0 v); simp only [hκv] at h; exact h)
  subst hι
  have hLv : MapSubgroupAlongEmbedding X' E (io ∘ₗ κ0) = AddSubgroup.closure {x | ∃ j ∈ L, x = j ∘ₗ κ0} := by
    unfold MapSubgroupAlongEmbedding
    apply le_antisymm
    · rw [AddSubgroup.closure_le]
      rintro x ⟨j', hj', rfl⟩
      exact AddSubgroup.subset_closure ⟨fo j', (by rw [hL]; exact AddSubgroup.subset_closure ⟨j', hj', rfl⟩),
        by rw [hfo j', LinearMap.comp_assoc κ0 io j']⟩
    · rw [AddSubgroup.closure_le]
      rintro x ⟨j, hj, rfl⟩
      rw [hL] at hj
      induction hj using AddSubgroup.closure_induction with
      | mem x hx =>
        obtain ⟨jj, hjj, rfl⟩ := hx
        exact AddSubgroup.subset_closure ⟨jj, hjj, by rw [hfo jj, LinearMap.comp_assoc κ0 io jj]⟩
      | zero => exact Set.mem_of_eq_of_mem (LinearMap.zero_comp κ0) (SetLike.mem_coe.2 (AddSubgroup.zero_mem _))
      | add x y _ _ hx hy =>
        exact Set.mem_of_eq_of_mem (LinearMap.add_comp κ0 y x)
          (SetLike.mem_coe.2 (AddSubgroup.add_mem _ (SetLike.mem_coe.1 hx) (SetLike.mem_coe.1 hy)))
      | neg x _ hx =>
        exact Set.mem_of_eq_of_mem (LinearMap.neg_comp κ0 x)
          (SetLike.mem_coe.2 (AddSubgroup.neg_mem _ (SetLike.mem_coe.1 hx)))
  rw [hLv]
  exact hfin

end PadicSections.G.LocalCurveModels
