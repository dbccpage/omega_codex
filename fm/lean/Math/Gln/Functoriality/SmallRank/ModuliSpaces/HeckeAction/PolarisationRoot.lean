import Gln.Functoriality.SmallRank.ModuliSpaces.HeckeAction.IsogenyPullback
import Gln.Functoriality.SmallRank.ModuliSpaces.HeckeAction.Polarisation
import Gln.Functoriality.SmallRank.Statements.UnitaryShimuraVariety.AbelianSchemes
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.AbelianVarieties.RiemannForm.LevelPairingTensor
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.AbelianVarieties.RiemannForm.LevelPairingKernel
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.AbelianVarieties.PolarisationKernel.MemIffTranslationIsoAlgClosed
import Gln.Functoriality.SmallRank.ModuliSpaces.PELModuli.Defs
section
open CategoryTheory AlgebraicGeometry NumberField
noncomputable section
namespace UnitaryShimuraModels
open AbS
namespace LevelGroupActionPolarization

theorem polRoot_of (hCl : ClCalc) (hRoot : Root) (hRos : RosatiCalculus) (hK : WeilPairingDeterminesKernel) (hPC : PairCl)
    (hPD : PairDesc) (hPT : PullbackTensorPower) : PolRoot := by
  intro k _ _ D Ω _ _ _ X i N η s ζ hs hN hRosN hPosN hlin hker hsur hζ hw
  have hC := hCl Ω D.g D.g X X
  have hKN := hK k D Ω X N η s ζ hs hN hker hsur hζ hw
  obtain ⟨M₀, hM₀, hNM₀⟩ := (hRoot Ω D.g X).1 N s hN hs (fun x hx => (hKN x).2 hx)
  have hRC := hRos Ω D.g X D.O i
  have hRosM₀ : Ros X i M₀ := (hRC.2.1 M₀ s hM₀ hs).1 (hRC.1 N _ hN (Cl.invertible_tensorPower hM₀ s) hNM₀ hRosN)
  obtain ⟨M', hM', hM₀M', hnrm⟩ :=
    (hRC.2.2.2.2 (D.a : D.O) D.t₀ D.a.2 D.odd D.a_tr).2.2 M₀ hM₀ hRosM₀
  have hRosM' := hRC.1 M₀ M' hM₀ hM' hM₀M' hRosM₀
  have hNM' : SameCl X N (tp M' s) := hC.1.trans (x := ⟨N, hN⟩) (y := ⟨_, Cl.invertible_tensorPower hM₀ s⟩)
    (z := ⟨_, Cl.invertible_tensorPower hM' s⟩) hNM₀ ((hC.2.2.2.1 M₀ M' s hM₀ hM' hs).2 hM₀M')
  have hw' : ∀ (r : ℕ) (y y' : D.V), 0 < r → r • y ∈ D.Λ → r • y' ∈ D.Λ →
      RiemannForm.IsLevelPairingValue X.f X.L M' r (η y) (η y')
        (ζ (Multiplicative.ofAdd (D.ψ ((1 * r) • y) y')) : Ωˣ) := by
    intro r y y' hr hy hy'
    have e1 : s • η ((s : ℚ)⁻¹ • y) = η y := by rw [← map_nsmul, nsmul_inv D s hs]
    have e2 : s • η ((s : ℚ)⁻¹ • y') = η y' := by rw [← map_nsmul, nsmul_inv D s hs]
    have m1 : (r * s) • ((s : ℚ)⁻¹ • y) ∈ D.Λ := by rw [← smul_smul, nsmul_inv D s hs]; exact hy
    have m2 : (r * s) • ((s : ℚ)⁻¹ • y') ∈ D.Λ := by rw [← smul_smul, nsmul_inv D s hs]; exact hy'
    have hv : D.ψ ((s * (r * s)) • ((s : ℚ)⁻¹ • y)) ((s : ℚ)⁻¹ • y') = D.ψ ((1 * r) • y) y' := by
      rw [show s * (r * s) = s * r * s by ring, ← smul_smul (s * r) s, nsmul_inv D s hs, ← smul_smul,
        ← psi_move, nsmul_inv D s hs, one_mul]
    rw [← e1, ← e2, ← hv]
    exact hPD Ω D.g X M' r s _ _ _ hM' hr hs (by rw [← map_nsmul, (hker _).2 m1])
      (by rw [← map_nsmul, (hker _).2 m2]) (hPC Ω D.g X N (tp M' s) (r * s) _ _ _ hN (Cl.invertible_tensorPower hM' s) hNM' (Nat.mul_pos hr hs)
        (by rw [← map_nsmul, (hker _).2 m1]) (by rw [← map_nsmul, (hker _).2 m2])
        (hw _ _ _ (Nat.mul_pos hr hs) m1 m2))
  have hKEq1 := (hRoot Ω D.g X).2.1 M' 1 hM' one_pos (hK k D Ω X M' η 1 ζ one_pos hM' hker hsur hζ hw')
  have hKEqN := (hRoot Ω D.g X).2.1 N s hN hs hKN
  have hPos' := ((hRoot Ω D.g X).2.2 N M' s s hN hM' hs hs hKEqN hNM').1 hPosN
  refine ⟨M', hM', hKEq1, hnrm, hRosM', hPos', fun g' Y φ => ?_, ζ, hζ, hw'⟩
  have hY := hCl Ω g' g' Y Y
  have h6 : SameCl Y (pb (Hom.m φ) (tp M' s)) (pb (Hom.m φ) N) :=
    (hCl Ω g' D.g Y X).2.2.2.2.2.1 φ _ _ (Cl.invertible_tensorPower hM' s) hN
      (hC.1.symm (x := ⟨N, hN⟩) (y := ⟨_, Cl.invertible_tensorPower hM' s⟩) hNM')
  obtain ⟨e⟩ := hPT _ _ (Hom.m φ) M' s hM'
  have h7 : SameCl Y (tp (pb (Hom.m φ) M') s) (pb (Hom.m φ) (tp M' s)) :=
    hY.2.1 _ _ (Cl.invertible_tensorPower (Cl.invertible_pullback _ hM') s) (Cl.invertible_pullback _ (Cl.invertible_tensorPower hM' s)) (Cl.locIso_of_iso Y.f ⟨e.symm⟩)
  exact hY.1.trans (x := ⟨_, Cl.invertible_tensorPower (Cl.invertible_pullback _ hM') s⟩) (y := ⟨_, Cl.invertible_pullback _ (Cl.invertible_tensorPower hM' s)⟩)
    (z := ⟨_, Cl.invertible_pullback _ hN⟩) h7 h6

end LevelGroupActionPolarization
end UnitaryShimuraModels
end
end
section
open CategoryTheory AlgebraicGeometry
noncomputable section
namespace UnitaryShimuraModels
namespace LevelGroupActionPolarization
open Cl

theorem pullbackTensorPower_holds : PullbackTensorPower := fun A B f M n h => by
  refine (cl_eq (h := invertible_pullback f (invertible_tensorPower h n)) (h' := invertible_tensorPower (invertible_pullback f h) n)).1 ?_
  rw [cl_pullback₂ f (invertible_tensorPower h n), cl_tensorPower h n (invertible_tensorPower h n), map_nsmul, ← cl_pullback₂ f h (invertible_pullback f h),
    cl_tensorPower (invertible_pullback f h) n]

end LevelGroupActionPolarization
end UnitaryShimuraModels
end
end
section
open CategoryTheory AlgebraicGeometry GoodReductionJacobian MonoidalCategory
noncomputable section
namespace UnitaryShimuraModels
open AbS
namespace LevelGroupActionPolarization
open Cl

theorem pairCl_holds : PairCl := by
  intro Ω _ _ _ g X M M' r x x' c hM hM' hS hr hx hx' hW
  have hP : Inv (Scheme.Modules.dual M ⊗ M') := inv_tensor (inv_dual hM) hM'
  have hclP : cl _ hP = cl M' hM' - cl M hM := by
    rw [cl_tensor (inv_dual hM) hM', cl_dual hM]; abel
  have e : Nonempty (M' ≅ M ⊗ (Scheme.Modules.dual M ⊗ M')) :=
    (cl_eq (h := hM') (h' := inv_tensor hM hP)).1 (by rw [cl_tensor hM hP, hclP]; abel)
  have hInK : MemPolarisationKernel X (Scheme.Modules.dual M ⊗ M') x' := by
    rw [inK_iff_pairing_eq_zero hP]
    intro T ψ y
    rw [hclP, bil_sub, ((sameCl_iff hM hM').1 hS _ _ y _), sub_self]
  have hr' : (r : Ω) ≠ 0 := Nat.cast_ne_zero.2 hr.ne'
  have ht : ∀ z : X.P Ω, r • z = 0 → r • (RelativeGroupLaw.AlgPoints.ofPoint z : X.L.AlgPoints X.comm Ω) = 0 :=
    fun z hz => RelativeGroupLaw.AlgPoints.toPoint_injective (by
      rw [RelativeGroupLaw.AlgPoints.toPoint_nsmul]; exact hz)
  have hiso := (Polarisation.memKernel_iff_nonempty_pullback_translation_iso_of_isAlgClosed Ω X.f X.L X.comm
    _ hP (RelativeGroupLaw.AlgPoints.ofPoint x')).1 hInK
  have hW1 := (RiemannForm.forall_isLevelPairingValue_one_iff_nonempty_pullback_translation_iso Ω X.f X.L X.comm
    X.bundle _ hP g X.dim r hr' _ (ht x' hx')).2 hiso _ (ht x hx)
  have := RiemannForm.isLevelPairingValue_mul_of_iso_tensor Ω X.f X.L X.comm X.bundle M hM _ hP M' e r hr'
    _ _ (ht x hx) (ht x' hx') c 1 hW hW1
  rwa [mul_one] at this

end LevelGroupActionPolarization
end UnitaryShimuraModels
end
end
section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
noncomputable section
namespace UnitaryShimuraModels
namespace ShimuraModelExistence

theorem qproj_closedImmersion_comp {R : Type} [CommRing R] {X M : SmallScheme₄} (c : X ⟶ M) (π : M ⟶ Sp R) [IsClosedImmersion c]
    (h : IsFiniteOverQuasiProjective π) : IsFiniteOverQuasiProjective (c ≫ π) := by
  obtain ⟨m, N, h, j, hf, hj, hq, e⟩ := h
  exact ⟨m, N, c ≫ h, j, inferInstance, hj, hq, by rw [Category.assoc, e]⟩

theorem factor_closed {A : Type} [CommRing A] [IsDomain A] {X M : SmallScheme₄} (c : X ⟶ M) [IsClosedImmersion c]
    (y : Sp A ⟶ M) (z : Sp (FractionRing A) ⟶ X) (hz : z ≫ c = spm (algebraMap A (FractionRing A)) ≫ y) :
    ∃ y' : Sp A ⟶ X, y' ≫ c = y := by
  have hs : IsClosedImmersion (pullback.snd c y) := inferInstance
  obtain ⟨I, e, he⟩ := IsClosedImmersion.Spec_iff.1 hs
  have hw : pullback.lift z (spm (algebraMap A (FractionRing A))) hz ≫ pullback.snd c y =
      spm (algebraMap A (FractionRing A)) := pullback.lift_snd _ _ _
  rw [he] at hw
  have hp := Spec.map_preimage (pullback.lift z (spm (algebraMap A (FractionRing A))) hz ≫ e.hom)
  have key : CommRingCat.ofHom (algebraMap A (FractionRing A)) = CommRingCat.ofHom (Ideal.Quotient.mk I) ≫
      Spec.preimage (pullback.lift z (spm (algebraMap A (FractionRing A))) hz ≫ e.hom) := by
    apply Spec.map_injective
    rw [Spec.map_comp, hp, Category.assoc]; exact hw.symm
  have hI : I = ⊥ := by
    rw [eq_bot_iff]; intro a ha
    have h1 := congrArg (fun f => f.hom a) key
    simp only [CommRingCat.hom_comp, CommRingCat.hom_ofHom, RingHom.comp_apply,
      Ideal.Quotient.eq_zero_iff_mem.2 ha, map_zero] at h1
    exact (Submodule.mem_bot _).2 (IsFractionRing.injective A (FractionRing A) (by rw [h1, map_zero]))
  have hiso : IsIso (pullback.snd c y) := by
    rw [he]; subst hI
    have hb : Function.Bijective (Ideal.Quotient.mk (⊥ : Ideal (CommRingCat.of A))) :=
      ⟨(RingHom.injective_iff_ker_eq_bot _).2 (Ideal.mk_ker), Ideal.Quotient.mk_surjective⟩
    have : IsIso (CommRingCat.ofHom (Ideal.Quotient.mk (⊥ : Ideal (CommRingCat.of A)))) :=
      (ConcreteCategory.isIso_iff_bijective _).2 hb
    infer_instance
  exact ⟨inv (pullback.snd c y) ≫ pullback.fst c y, by
    rw [Category.assoc, pullback.condition, IsIso.inv_hom_id_assoc]⟩

end ShimuraModelExistence
end UnitaryShimuraModels
end
end
