import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.LeafFromCurves.FreeWittModules.WittVectorMaps

namespace AbsoluteGrothendieck.TiltCurvesLeaf

open AbsoluteGrothendieck.GaussFields.H1 Module

noncomputable section

instance instValuationRingClosedUnitBall {K : Type} [NontriviallyNormedField K] [IsUltrametricDist K] :
    ValuationRing (ultrametricClosedUnitBallSubring K) where
  cond' a b := by
    by_cases hab : ‖(b : K)‖ ≤ ‖(a : K)‖
    · by_cases ha : (a : K) = 0
      · have hb : (b : K) = 0 := by
          rw [ha, norm_zero] at hab; exact norm_le_zero_iff.1 hab
        refine ⟨0, Or.inl (Subtype.ext ?_)⟩
        show (a : K) * 0 = b
        rw [mul_zero, hb]
      · refine ⟨⟨(b : K) / (a : K), ?_⟩, Or.inl (Subtype.ext ?_)⟩
        · rw [mem_closedUnitBallSubring_iff_norm_le_one, norm_div]; exact div_le_one_of_le₀ hab (norm_nonneg _)
        · show (a : K) * ((b : K) / (a : K)) = b
          field_simp
    · push Not at hab
      have hb : (b : K) ≠ 0 := by
        intro h0; rw [h0, norm_zero] at hab; exact absurd hab (not_lt.2 (norm_nonneg _))
      refine ⟨⟨(a : K) / (b : K), ?_⟩, Or.inr (Subtype.ext ?_)⟩
      · rw [mem_closedUnitBallSubring_iff_norm_le_one, norm_div]; exact div_le_one_of_le₀ hab.le (norm_nonneg _)
      · show (b : K) * ((a : K) / (b : K)) = a
        field_simp

theorem exists_basis_adapted_to_submodule {R : Type} [CommRing R] [IsDomain R] [ValuationRing R] (h : ℕ)
    (Kk : Submodule R (Fin h → R))
    (htf : ∀ (c : R) (w : Fin h → R), c ≠ 0 → c • w ∈ Kk → w ∈ Kk) :
    ∃ (ι1 ι2 : Type) (_ : Fintype ι1) (_ : Fintype ι2) (B : Basis (ι1 ⊕ ι2) R (Fin h → R)),
      ∀ x : Fin h → R, x ∈ Kk ↔ ∀ i : ι2, B.repr x (Sum.inr i) = 0 := by
  classical
  have htor : Submodule.torsion R ((Fin h → R) ⧸ Kk) = ⊥ := by
    rw [eq_bot_iff]
    intro x hx
    obtain ⟨w, rfl⟩ := Submodule.Quotient.mk_surjective Kk x
    obtain ⟨a, ha⟩ := (Submodule.mem_torsion_iff _).1 hx
    rw [Submodule.mem_bot, Submodule.Quotient.mk_eq_zero]
    rw [Submonoid.smul_def, ← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero] at ha
    exact htf _ w (nonZeroDivisors.ne_zero a.2) ha
  have : Module.Flat R ((Fin h → R) ⧸ Kk) :=
    (Module.Flat.flat_iff_torsion_eq_bot_of_isBezout).2 htor
  have : Module.Free R ((Fin h → R) ⧸ Kk) := Module.free_of_flat_of_isLocalRing
  obtain ⟨σ, hσ⟩ := Module.projective_lifting_property Kk.mkQ LinearMap.id
    (Submodule.Quotient.mk_surjective Kk)
  let π : (Fin h → R) →ₗ[R] Kk := (LinearMap.id - σ ∘ₗ Kk.mkQ).codRestrict Kk (fun x => by
      show x - σ (Kk.mkQ x) ∈ Kk
      rw [← Submodule.Quotient.mk_eq_zero, Submodule.Quotient.mk_sub]
      have h1 : Submodule.Quotient.mk (p := Kk) (σ (Kk.mkQ x)) = Kk.mkQ x :=
        LinearMap.congr_fun hσ (Kk.mkQ x)
      rw [h1]
      exact sub_self _)
  have hπ : ∀ x : Kk, π x = x := fun x => by
    apply Subtype.ext
    show (x : Fin h → R) - σ (Kk.mkQ x) = x
    have h0 : Kk.mkQ (x : Fin h → R) = 0 := (Submodule.Quotient.mk_eq_zero Kk).2 x.2
    rw [h0, map_zero, sub_zero]
  have hc : IsCompl Kk (LinearMap.ker π) := LinearMap.isCompl_of_proj hπ
  have : Module.Free R (LinearMap.ker π) :=
    Module.Free.of_equiv (Submodule.quotientEquivOfIsCompl Kk _ hc)
  have : Module.Finite R (LinearMap.ker π) :=
    Module.Finite.equiv (Submodule.quotientEquivOfIsCompl Kk _ hc)
  have : Module.Finite R Kk := Module.Finite.equiv (Submodule.quotientEquivOfIsCompl _ Kk hc.symm)
  have htK : Submodule.torsion R Kk = ⊥ := by
    rw [eq_bot_iff]
    intro x hx
    obtain ⟨a, ha⟩ := (Submodule.mem_torsion_iff _).1 hx
    rw [Submodule.mem_bot]
    rw [Submonoid.smul_def] at ha
    exact (smul_eq_zero.1 ha).resolve_left (nonZeroDivisors.ne_zero a.2)
  have : Module.Flat R Kk := (Module.Flat.flat_iff_torsion_eq_bot_of_isBezout).2 htK
  have : Module.Free R Kk := Module.free_of_flat_of_isLocalRing
  let b1 := Module.Free.chooseBasis R Kk
  let b2 := Module.Free.chooseBasis R (LinearMap.ker π)
  refine ⟨_, _, inferInstance, inferInstance,
    (b1.prod b2).map (Submodule.prodEquivOfIsCompl Kk _ hc), fun x => ?_⟩
  simp only [Basis.map_repr, LinearEquiv.trans_apply, Basis.prod_repr_inr]
  refine (Submodule.prodEquivOfIsCompl_symm_apply_snd_eq_zero Kk _ hc (x := x)).symm.trans ?_
  constructor
  · intro h0 i
    rw [h0]
    simp
  · intro h0
    apply b2.repr.injective
    ext i
    simpa using h0 i

end

end AbsoluteGrothendieck.TiltCurvesLeaf
