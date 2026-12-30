import Gln.Functoriality.SmallRank.AbelianVarieties.AbelianSurfaces.WeilBound
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.Schemes.Frobenius
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.Frames.Pullback
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.Frames.TensorPower
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.Frames.ExistsFrame
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.ModuleTensor.TensorPowerSectionSmul
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.Frames.IsomorphismOfFramePairs
open CategoryTheory Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian
open GoodReductionJacobian.RelativeGroupLaw Scheme.Modules
namespace AbelianSurfaceModularity.FrobeniusEndomorphismDifferential
theorem iso {X : Scheme.{0}} {p n : ℕ} (hp : p.Prime) (hX : (p : Γ(X, ⊤)) = 0) (N : X.Modules) (h : IsInvertible N) :
    Nonempty ((Scheme.Modules.pullback (X.frobenius p n hp hX)).obj N ≅ N.tensorPow (p ^ n)) := by
  refine (exists_iso_app_eq_of_isFrameOn_of_eq_smul (fun W => {x | ∃ s : Γ(N, W), IsFrameOn s W ∧
    x = (pullbackLocalSection (X.frobenius p n hp hX) s, tensorPowSection s (p ^ n))}) ?_ ?_ ?_ ?_).elim fun e _ => ⟨e⟩
  · rintro W _ ⟨s, hs, rfl⟩
    exact ⟨hs.pullbackLocalSection _, hs.tensorPowSection _⟩
  · intro x
    obtain ⟨U, s, hx, hs⟩ := h.exists_isFrameOn x
    exact ⟨U, hx, _, s, hs, rfl⟩
  · rintro W W' hW _ ⟨s, hs, rfl⟩
    exact ⟨_, (hs.map (homOfLE hW)).mono hW, Prod.ext (map_homOfLE_pullbackLocalSection _ hW s)
      (map_tensorPowSection (homOfLE hW) s _)⟩
  · rintro W _ _ ⟨s, hs, rfl⟩ ⟨t, -, rfl⟩
    obtain ⟨u, hu⟩ := (hs le_rfl le_rfl).2 t
    obtain rfl : u • s = t := by simpa using hu
    exact ⟨u ^ p ^ n, pullbackLocalSection_smul _ u s, tensorPowSection_smul ..⟩
theorem dz {X : Scheme.{0}} {p n : ℕ} (hp : p.Prime) (hn : 0 < n) (hX : (p : Γ(X, ⊤)) = 0) (h : X ⟶ X) :
    HasZeroDifferential (X.frobenius p n hp hX ≫ h) := fun x => by
  rw [Ideal.map_le_iff_le_comap]
  intro g hg
  have e : ((X.frobenius p n hp hX ≫ h).stalkMap x).hom g = ((h.stalkMap x).hom g) ^ p ^ n := by
    rw [Scheme.Hom.stalkMap_comp]
    exact Scheme.frobenius_stalkMap_apply X p n hp hX x _
  rw [Ideal.mem_comap, e]
  exact Ideal.pow_le_pow_right (Nat.one_lt_pow hn.ne' hp.one_lt) (Ideal.pow_mem_pow (map_nonunit (h.stalkMap x).hom g hg) _)
theorem ch {T : Scheme.{0}} {K : Type} [Field K] {p : ℕ} (hK : (p : K) = 0) (t : T ⟶ Spec (.of K)) :
    (p : Γ(T, ⊤)) = 0 := by simpa using congrArg t.appTop (Scheme.natCast_eq_zero_ΓSpec hK)
end AbelianSurfaceModularity.FrobeniusEndomorphismDifferential
open AbelianSurfaceModularity.FrobeniusEndomorphismDifferential in
theorem AbelianSurfaceModularity.frb : T.FrobeniusEndomorphismPullback := by
  rintro R _ g A K _ _ _ p q σ ⟨hp, hK, ⟨n, hn, rfl⟩, hσ⟩
  have e : powCharRingHom K p n hp hK = σ.toRingHom := RingHom.ext fun x => (hσ x).symm
  have hS := Scheme.natCast_eq_zero_ΓSpec hK
  have hF := Scheme.frobenius_Spec p n hp hK
  have : IsIso ((Spec (.of K)).frobenius p n hp hS) :=
    Scheme.isIso_frobenius_Spec_of_bijective p n hp hK ⟨RingHom.injective _, fun x =>
      (IsAlgClosed.exists_pow_nat_eq x (pow_pos hp.pos n))⟩
  rw [e] at hF
  have h0 : (Spec (.of K)).frobenius p n hp hS ≫ AV.sp R K = AV.sp R K := by
    rw [hF]; exact AlgPoints.specMap_comp_algebraMap σ
  have hA := ch hK (A.fK K)
  let τ : baseChangeScheme (AV.sp R K) A.f ⟶ baseChangeScheme (AV.sp R K) A.f := pullback.lift (pullback.fst _ _)
    (A.fK K ≫ inv ((Spec (.of K)).frobenius p n hp hS)) (by
      rw [pullback.condition, Category.assoc, (IsIso.inv_comp_eq _).2 h0.symm])
  have h1 : (Scheme.frobenius _ p n hp hA ≫ τ) ≫ pullback.fst _ _ = Scheme.frobenius _ p n hp hA ≫ pullback.fst _ _ := by
    rw [Category.assoc, pullback.lift_fst]
  refine ⟨⟨Scheme.frobenius _ p n hp hA ≫ τ, ?_⟩, fun {T} t x y => ?_, fun x y _ hy => ?_, fun γ => ?_, fun N hN => ?_⟩
  · rw [Category.assoc, pullback.lift_snd, Scheme.frobenius_comp_assoc _ p n hp _ hS, IsIso.hom_inv_id, Category.comp_id]
  · have h2 : T.frobenius p n hp (ch hK t) ≫ t ≫ AV.sp R K = t ≫ AV.sp R K := by rw [Scheme.frobenius_comp_assoc _ p n hp _ hS, h0]
    have h3 : ∀ (z : SchemeHomOver t (A.fK K)) w, baseChangePointToBase _ (NeronModelInfra.schemeHomOverComp z
        ⟨Scheme.frobenius _ p n hp hA ≫ τ, w⟩) = GoodReductionJacobian.schemeHomOverComp _ h2 (baseChangePointToBase _ z) :=
      fun z w => Subtype.ext (((Category.assoc ..).trans (congrArg (z.1 ≫ ·) h1)).trans
        (Scheme.frobenius_comp_assoc z.1 p n hp _ _ _).symm)
    apply (baseChangePointEquiv _ t).injective
    refine (h3 ..).trans ?_
    change _ = baseChangePointToBase _ _
    rw [baseChangePointToBase_mul, baseChangePointToBase_mul, h3, h3, A.L.mul_natural]
  · change y ≫ (_ ≫ τ) ≫ _ = Spec.map _ ≫ _
    rw [h1, ← Scheme.frobenius_comp_assoc y p n hp hS, hy, hF]
  · change HasZeroDifferential ((_ ≫ τ) ≫ _)
    rw [Category.assoc]; exact dz hp hn hA _
  · exact (iso (n := n) hp hA _ (hN.pullback _)).map fun i => (pullbackComp _ _).app N ≪≫
      (pullbackCongr h1).app N ≪≫ ((pullbackComp _ _).app N).symm ≪≫ i
