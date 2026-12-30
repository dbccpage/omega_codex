import Gln.ArtinConjecture.GaloisFields.Families.AuxiliaryPlaces.NebentypusEigenspace
set_option autoImplicit false
open NumberField IsDedekindDomain
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.SelectedPartAuxiliaryPlace
open ArtinGalois.Fam ArtinGaloisProofs.NebentypusDeterminant ArtinGalois.CohomologicalHeckeSystems ArtinGaloisProofs.f43
open ArtinGalois.ParahoricJacquetModule (ParahoricEigenvectors InvertiblePartEigenspace GEv centralBlockOperator hkJ RootsCong)
open ArtinGalois.CyclicBaseChangeInputs (lp lm IsChi)
open DworkFamily.St (Ql)
variable {B : Base} {D : Datum B} {c : Coef B} {n : ℕ} {χ : Arith D} {φ : RamanujanSelberg.G D.K D.N → ℂ} {f : AbstractLevelHeckeAlgebra D c n →+* Ql B.p}
variable {cc : ℕ} (hE : EvF n χ φ f) (hcc : 1 ≤ cc)
  (hm : ∀ u ∈ LevelSubgroup D n cc, ∀ v ∈ LevelSubgroup D n cc, invNebentypusAtPoint f (u * v) = invNebentypusAtPoint f u * invNebentypusAtPoint f v)
  {w : RamanujanSelberg.Pl D.K} {i : Fin D.r} (hn : n ≠ 0) (hv : PlaceLiesAbove w (D.q i n)) {π : (w.adicCompletion D.K)ˣ}
  (hπ : Valued.v (π : w.adicCompletion D.K) = WithZero.exp (-1 : ℤ))
  (σ σ' : LocalCorrespondence.Irr (LocalCorrespondence.lf w) D.N) (e : σ'.V ≃ₗ[ℂ] σ.V) (he : ∀ g v, e (σ'.π g v) = σ.π (th w g) (e v))
  (Uw : Subgroup (GL (Fin D.N) (w.adicCompletion D.K))) (hU : (Uw : Set _) = UpLoc f cc w)

include hE hcc hm hn hπ hU in
theorem mem_localLevel_iff_theta_mem (g : GL (Fin D.N) (w.adicCompletion D.K)) :
    g ∈ Uw ↔ th w g ∈ ArtinGalois.ParahoricJacquetModule.ParahoricCongruenceSubgroup (x := LocalCorrespondence.lf w) (B.b + 1) 1 π ∧
      residualNebentypusCharacter f hv hπ (ArtinGalois.CyclicBaseChangeInputs.secondBlockDet (x := LocalCorrespondence.lf w) (B.b + 1) (th w g)) = 1 := by
  rw [← SetLike.mem_coe, hU, ← mem_parahoric_iff_theta_mem hπ, ← lev_iff (cc := cc) hn hv]
  refine and_congr_right fun hg => ?_
  rw [lev_iff hn hv] at hg
  have key := eps_eq hE hcc hm hn hv hπ hg
  rw [← key]
  constructor
  · intro h
    simp [inverseNebentypusValue, h _ ((ArtinGaloisProofs.NebentypusLocalLevels.isLocAt_iff w g _).2 rfl)]
  · intro h x hx
    rw [(ArtinGaloisProofs.NebentypusLocalLevels.isLocAt_iff w g x).1 hx]
    have h1 : (((invNebentypusAtPoint f (ArtinGaloisProofs.DoubleCosetLeftReps.loc w D.N g))⁻¹ : (Ql B.p)ˣ) : Ql B.p) = 1 :=
      B.iC.injective (by rw [map_one]; exact h)
    exact inv_eq_one.1 (Units.ext h1)

theorem mem_fix (v : σ.V) : v ∈ Fix σ Uw ↔ ∀ g ∈ Uw, σ.π g v = v := by
  simp [ArtinGalois.CohomologicalHeckeSystems.Fix, Submodule.mem_iInf, sub_eq_zero]

omit hU in
include hE hcc hm hn hπ in
theorem mem_nebentypusEigenspace_iff (v : Fix σ Uw) : v ∈ NebentypusEigenspace f cc w σ Uw ↔
    ∀ g, th w g ∈ ArtinGalois.ParahoricJacquetModule.ParahoricCongruenceSubgroup (x := LocalCorrespondence.lf w) (B.b + 1) 1 π →
      σ.π g v.1 = residualNebentypusCharacter f hv hπ (ArtinGalois.CyclicBaseChangeInputs.secondBlockDet (x := LocalCorrespondence.lf w) (B.b + 1) (th w g)) • v.1 := by
  simp only [NebentypusEigenspace, Submodule.mem_iInf, LinearMap.mem_ker, LinearMap.comp_apply, Submodule.subtype_apply,
    LinearMap.sub_apply, LinearMap.smul_apply, Module.End.one_apply, sub_eq_zero]
  constructor
  · intro h g hg
    rw [← mem_parahoric_iff_theta_mem hπ] at hg
    have hl := ArtinGaloisProofs.NebentypusLocalLevels.loc_mem_iff (n := n) hcc w g
    rw [← eps_eq hE hcc hm hn hv hπ hg]
    obtain ⟨h1, h2⟩ := (ArtinGaloisProofs.NebentypusLocalLevels.isLocAt_iff w g _).2 rfl
    exact h _ (hl.2 ((lev_iff hn hv g).2 hg)) (fun w' hw' => congrArg Units.val (h2 w' hw')) g h1
  · intro h u hu h2 g h1
    have e1 := (ArtinGaloisProofs.NebentypusLocalLevels.isLocAt_iff w g u).1 ⟨h1, fun w' hw' => Units.ext (h2 w' hw')⟩
    subst e1
    have hg := (lev_iff hn hv g).1 ((ArtinGaloisProofs.NebentypusLocalLevels.loc_mem_iff hcc w g).1 hu)
    rw [eps_eq hE hcc hm hn hv hπ hg]
    exact h g ((mem_parahoric_iff_theta_mem hπ g).1 hg)

include he in
theorem mem_parahoric_eigenspace_iff (χ' : (LocalCorrespondence.lf w).K →*₀ ℂ) (v : σ'.V) : v ∈ ParahoricEigenvectors σ' (B.b + 1) 1 π χ' ↔
    ∀ g, th w g ∈ ArtinGalois.ParahoricJacquetModule.ParahoricCongruenceSubgroup (x := LocalCorrespondence.lf w) (B.b + 1) 1 π →
      σ.π g (e v) = χ' (ArtinGalois.CyclicBaseChangeInputs.secondBlockDet (x := LocalCorrespondence.lf w) (B.b + 1) (th w g)) • e v := by
  constructor
  · intro h g hg
    have h1 := congrArg e (h _ hg)
    rwa [he, th_th, map_smul] at h1
  · intro h g hg
    refine e.injective ?_
    have h1 := h (th w g) (by rwa [th_th])
    rw [th_th] at h1
    rw [he, map_smul]
    exact h1

include hE hcc hm hn hπ hU he in
theorem parahoric_eigenspace_map_mem_fixed {v : σ'.V} (hv' : v ∈ ParahoricEigenvectors σ' (B.b + 1) 1 π (residualNebentypusCharacter f hv hπ)) : e v ∈ Fix σ Uw := by
  rw [mem_fix]
  intro g hg
  obtain ⟨h1, h2⟩ := (mem_localLevel_iff_theta_mem hE hcc hm hn hv hπ Uw hU g).1 hg
  rw [(mem_parahoric_eigenspace_iff σ σ' e he _ v).1 hv' g h1, h2, one_smul]

def eigenspaceToFixedVectors : EJs σ' (B.b + 1) 1 π (residualNebentypusCharacter f hv hπ) →ₗ[ℂ] Fix σ Uw :=
  if h : ∀ v : EJs σ' (B.b + 1) 1 π (residualNebentypusCharacter f hv hπ), e v.1 ∈ Fix σ Uw then
    (e.toLinearMap ∘ₗ (EJs σ' (B.b + 1) 1 π (residualNebentypusCharacter f hv hπ)).subtype).codRestrict _ h
  else 0

include hE hcc hm hn hπ hU he in
theorem coe_jmap_apply (v : EJs σ' (B.b + 1) 1 π (residualNebentypusCharacter f hv hπ)) : (eigenspaceToFixedVectors hv hπ σ σ' e Uw v).1 = e v.1 := by
  rw [eigenspaceToFixedVectors, dif_pos fun u => parahoric_eigenspace_map_mem_fixed hE hcc hm hn hv hπ σ σ' e he Uw hU u.2]
  rfl

include hE hcc hm hn hπ hU he in
set_option maxHeartbeats 800000 in
theorem hk_eq {m : ℕ} {t : GL (Fin D.N) (w.adicCompletion D.K)} (ht : th w t = dg (x := LocalCorrespondence.lf w) π (pz m))
    {T : Module.End ℂ (Fix σ Uw)} (hT : ArtinGalois.CuspidalCohomologyInputs.IsLocalHeckeOperator σ Uw t T) (v : EJs σ' (B.b + 1) 1 π (residualNebentypusCharacter f hv hπ)) :
    T (eigenspaceToFixedVectors hv hπ σ σ' e Uw v) =
      eigenspaceToFixedVectors hv hπ σ σ' e Uw (EigenspaceHeckeOperator σ' (B.b + 1) (residualNebentypusCharacter_isChi hv hπ) le_rfl m v) := by
  have hχ : IsChi (x := LocalCorrespondence.lf w) 1 π (residualNebentypusCharacter f hv hπ) := residualNebentypusCharacter_isChi hv hπ
  refine Subtype.ext ?_
  rw [coe_jmap_apply hE hcc hm hn hv hπ σ σ' e he Uw hU, coe_HE_eq_HJ, ← heckeOperator_eq_leviHeckeOnRepresentation hχ.1 (mz m), hT,
    coe_jmap_apply hE hcc hm hn hv hπ σ σ' e he Uw hU]
  let U' : Subgroup (GL (Fin D.N) (w.adicCompletion D.K)) := Uw.comap (th w)
  have hU' : ∀ g, g ∈ U' ↔ g ∈ ArtinGalois.ParahoricJacquetModule.ParahoricCongruenceSubgroup (x := LocalCorrespondence.lf w) (B.b + 1) 1 π ∧
      residualNebentypusCharacter f hv hπ (ArtinGalois.CyclicBaseChangeInputs.secondBlockDet (x := LocalCorrespondence.lf w) (B.b + 1) g) = 1 := fun g => by
    show th w g ∈ Uw ↔ _
    rw [mem_localLevel_iff_theta_mem hE hcc hm hn hv hπ Uw hU, th_th]
  have hb : B.b + 1 < D.N := by
    have := B.h7; have := B.hp
    unfold Datum.N
    omega
  rw [← orbit_U (σ := σ') hχ le_rfl hb (mz m) v.2 U' hU']
  refine Eq.trans ?_ (map_finsum_mem_equiv e.toAddEquiv _ _).symm
  let Φ : GL (Fin D.N) (w.adicCompletion D.K) ⧸ U' → GL (Fin D.N) (w.adicCompletion D.K) ⧸ Uw :=
    Quotient.map' (th w) fun a b hab => by
      rw [QuotientGroup.leftRel_apply] at hab ⊢
      rw [← map_inv, ← map_mul]
      exact hab
  symm
  refine finsum_mem_eq_of_bijOn Φ ⟨?_, ?_, ?_⟩ ?_
  · rintro _ ⟨u, rfl⟩
    refine ⟨⟨th w u.1, u.2⟩, ?_⟩
    show ((th w u.1 * t : GL (Fin D.N) (w.adicCompletion D.K)) : _ ⧸ Uw) = ((th w (u.1 * dg (x := LocalCorrespondence.lf w) π (pz m)) : GL (Fin D.N) (w.adicCompletion D.K)) : _ ⧸ Uw)
    rw [map_mul, ← ht, th_th]
  · intro a _ b _ hab
    induction a using QuotientGroup.induction_on with | H a => ?_
    induction b using QuotientGroup.induction_on with | H b => ?_
    change ((th w a : GL (Fin D.N) (w.adicCompletion D.K)) : _ ⧸ Uw) = ((th w b : GL (Fin D.N) (w.adicCompletion D.K)) : _ ⧸ Uw) at hab
    rw [QuotientGroup.eq] at hab ⊢
    show th w (a⁻¹ * b) ∈ Uw
    rwa [map_mul, map_inv]
  · rintro _ ⟨u, rfl⟩
    refine ⟨_, ⟨⟨th w u.1, show th w (th w u.1) ∈ Uw by rw [th_th]; exact u.2⟩, rfl⟩, ?_⟩
    show ((th w (th w u.1 * dg (x := LocalCorrespondence.lf w) π (pz m)) : GL (Fin D.N) (w.adicCompletion D.K)) : _ ⧸ Uw) = ((u.1 * t : GL (Fin D.N) (w.adicCompletion D.K)) : _ ⧸ Uw)
    rw [map_mul, th_th, ← ht, th_th]
  · intro a _
    show e (σ'.π a.out v.1) = σ.π (Φ a).out (e v.1)
    rw [he]
    have hΦ : Φ a = ((th w a.out : GL (Fin D.N) (w.adicCompletion D.K)) : _ ⧸ Uw) := by
      conv_lhs => rw [← QuotientGroup.out_eq' a]
      rfl
    obtain ⟨u, hu⟩ := QuotientGroup.mk_out_eq_mul Uw (th w a.out)
    rw [hΦ, hu, map_mul, Module.End.mul_apply,
      (mem_fix σ Uw (e v.1)).1 (parahoric_eigenspace_map_mem_fixed hE hcc hm hn hv hπ σ σ' e he Uw hU v.2) _ u.2]

end ArtinGaloisProofs.SelectedPartAuxiliaryPlace
