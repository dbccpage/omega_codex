import Gln.Functoriality.SmallRank.PadicHodgeTheory.PrimitiveComparison.ReductionModP
import Gln.Functoriality.SmallRank.PadicHodgeTheory.PrimitiveComparison.BarComplex
import Gln.Functoriality.SmallRank.HomologicalAlgebra.FunctorCohomology.ProjectiveResolutions
import Gln.Functoriality.SmallRank.HomologicalAlgebra.FunctorCohomology.Statement

open CategoryTheory Function Ideal PadicHodge
namespace PerfectRingCohomology.AlmostBasis
open Q
noncomputable section
variable {p : ℕ} [Fact p.Prime]
def semilinearOfPTorsion {R : Type} [CommRing R] (σ : ℤ_[p] →+* R) {M N : Type} [AddCommGroup M] [Module ℤ_[p] M]
    [AddCommGroup N] [Module R N] (φ : M →+ N) (hM : ∀ x : M, (p : ℤ_[p]) • x = 0)
    (hN : ∀ y : N, (p : R) • y = 0) : M →ₛₗ[σ] N where
  toFun := φ
  map_add' := map_add φ
  map_smul' z x := by
    obtain ⟨w, hw⟩ := mem_span_singleton'.1 (PadicInt.appr_spec 1 z)
    rw [show z = (z.appr 1 : ℕ) + w * p by rw [pow_one] at hw; rw [hw]; ring, add_smul, mul_smul, hM, smul_zero,
      add_zero, map_add, map_mul, map_natCast, map_natCast, add_smul, mul_smul, hN, smul_zero, add_zero,
      Nat.cast_smul_eq_nsmul, Nat.cast_smul_eq_nsmul, map_nsmul]
theorem wittQuotient_p_smul_eq_zero (B : Pf p) (y : (TiltModTFunctor p).obj B) : (p : Ainf p) • y = 0 := by
  obtain ⟨x, rfl⟩ := toWittQuotient_surjective B y
  rw [← map_smul, tt_p, map_zero]
def vv (c : PerfectTestObject p) : (Lam p 1).obj c →ₛₗ[algebraMap ℤ_[p] (Ainf p)] (TiltModTFunctor p).obj c.toPf :=
  semilinearOfPTorsion _ ((toWittQuotient c.toPf).toAddMonoidHom.comp (locallyConstantToTilt c)) (fun x => by
    have := congrArg (fun t => t.app c x) (lam_kill (p := p) 1)
    rw [pow_one] at this; exact this) (wittQuotient_p_smul_eq_zero _)
theorem vv_Lam_map_eq_Ft_map_vv {c c' : PerfectTestObject p} (a : c ⟶ c') (x) : vv c' ((Lam p 1).map a x) = (TiltModTFunctor p).map a.f (vv c x) :=
  (congrArg (toWittQuotient c'.toPf) (locallyConstantToTilt_naturality a x).symm).trans (toWittQuotient_naturality a.f _).symm
variable (hX : PerfectTestObject p ⥤ Type)
def vE : (ab ℤ_[p]).obj (CategoryOfElements.π hX ⋙ Lam p 1) ⟶ (ab (Ainf p)).obj (onE hX (TiltModTFunctor p)) :=
  semiMk (F := CategoryOfElements.π hX ⋙ Lam p 1) (F' := onE hX (TiltModTFunctor p)) (fun c => vv c.1) fun a => vv_Lam_map_eq_Ft_map_vv a.1
abbrev TiltModTCohomology (i : ℕ) : Type 2 := FunctorExtGroup (ZZ hX.Elements) (onE hX (TiltModTFunctor p)) i
def V (i : ℕ) : LL hX i 1 →ₛₗ[algebraMap ℤ_[p] (Ainf p)] TiltModTCohomology hX i := FunctorExtGroup.semilinearMap₂ (vE hX) 
  (semiMk_semi (F := CategoryOfElements.π hX ⋙ Lam p 1) (F' := onE hX (TiltModTFunctor p)) (fun c => vv c.1) fun a => vv_Lam_map_eq_Ft_map_vv a.1)
def CocycleToCohomology (i : ℕ) : CocyclesModT (TiltBarComplex hX).d (tm (pb p)) i →ₗ[Ainf p] TiltModTCohomology hX i :=
  (barEqv (onE hX (TiltModTFunctor p)) i).toLinearMap ∘ₗ
    htMap (ρT hX) (tm (pb p)) (fun n x h => (ρT_ker hX n x).1 h) i ∘ₗ Submodule.mkQ _
theorem EE_surjective (i : ℕ) : Surjective (CocycleToCohomology hX i) := (barEqv (onE hX (TiltModTFunctor p)) i).surjective.comp
  ((htMap_bij (ρT hX) (tm (pb p)) (ρT_ker hX) (ρT_surj hX) i).2.comp (Submodule.mkQ_surjective _))
theorem cocycleToCohomology_eq_zero_iff₂ (i : ℕ) (z) : CocycleToCohomology hX i z = 0 ↔ z.1 ∈ Bd (TiltBarComplex hX).d i ⊔ tS (tm (pb p)) _ :=
  ((barEqv (onE hX (TiltModTFunctor p)) i).map_eq_zero_iff.trans (map_eq_zero_iff _
    (htMap_bij (ρT hX) (tm (pb p)) (ρT_ker hX) (ρT_surj hX) i).1)).trans (Submodule.Quotient.mk_eq_zero _)
theorem V_cl (i : ℕ) (w : (ZModPowBarComplex hX 1).Z i) (h) :
    V hX i (barEqv _ i ((ZModPowBarComplex hX 1).cl i w)) = CocycleToCohomology hX i ⟨ιn hX i w.1, h⟩ := by
  have := barEqv_nat (𝟭 hX.Elements) (F := CategoryOfElements.π hX ⋙ Lam p 1) (F' := onE hX (TiltModTFunctor p))
    (fun c => vv c.1) (fun a => vv_Lam_map_eq_Ft_map_vv a.1) i ((ZModPowBarComplex hX 1).cl i w)
  refine Eq.trans ?_ (this.symm.trans rfl)
  exact congrArg (V hX i) (extRestrict_id₂ _ _ _).symm
theorem basis (hA : ∀ i, IsAlmostFinitelyGenerated p (Ainf p) (TiltModTCohomology hX i)) (i : ℕ) : ∃ (r : ℕ) (g : Fin r → LL hX i 1),
    (∀ z, ∃ a : Fin r → ℤ, z = ∑ k, a k • g k) ∧
    (∀ a : Fin r → Ainf p, ∑ k, a k • V hX i (g k) = 0 → ∀ k, a k ∈ J0 p) ∧
    ∀ x : Fl p, nF x < 1 → ∀ z : TiltModTCohomology hX i, ∃ a : Fin r → Ainf p, tm x • z = ∑ k, a k • V hX i (g k) := by
  obtain ⟨r, y, hy, hsp, hin, hal⟩ := PerfectRingCohomology.PhiModuleAlgebra.phiMod (TiltBarComplex hX).X (TiltBarComplex hX).d (Φ hX) (phiCx hX) (isAlmostFinitelyGenerated_Ht_KT hX hA) i
  have hw := fun k => (ιn_fix hX i (y k)).1 (hy k).1
  choose w hw using hw
  have hwz : ∀ k, (ZModPowBarComplex hX 1).d i (w k) = 0 := fun k => ιn_inj hX (i + 1) (by
    rw [ιn_comm, hw, (hy k).2, map_zero])
  have hwz' : ∀ k, w k ∈ (ZModPowBarComplex hX 1).Z i := fun k => LinearMap.mem_ker.2 (hwz k)
  have hyz : ∀ k, y k ∈ CocyclesModT (TiltBarComplex hX).d (tm (pb p)) i := fun k => by
    change (TiltBarComplex hX).d i (y k) ∈ tS _ _
    rw [(hy k).2]; exact zero_mem _
  let g : Fin r → (ZModPowBarComplex hX 1).H i := fun k => (ZModPowBarComplex hX 1).cl i ⟨w k, hwz' k⟩
  have hV : ∀ k, V hX i (barEqv _ i (g k)) = CocycleToCohomology hX i ⟨y k, hyz k⟩ := fun k =>
    (V_cl hX i ⟨w k, hwz' k⟩ (hw k ▸ hyz k)).trans (congrArg (CocycleToCohomology hX i) (Subtype.ext (hw k)))
  have hs : ∀ a : Fin r → Ainf p, ∑ k, a k • V hX i (barEqv _ i (g k)) =
      CocycleToCohomology hX i (∑ k, a k • ⟨y k, hyz k⟩) := fun a => by simp only [hV, map_sum, map_smul]
  refine ⟨r, fun k => barEqv _ i (g k), fun h => ?_, fun a ha => hin a ?_, fun x hx z => ?_⟩
  · obtain ⟨h, rfl⟩ := (barEqv (CategoryOfElements.π hX ⋙ Lam p 1) i).surjective h
    obtain ⟨z, rfl⟩ := (ZModPowBarComplex hX 1).cl_surj i h
    have hz1 : Φ hX i (ιn hX i z.1) = ιn hX i z.1 := (ιn_fix hX i _).2 ⟨_, rfl⟩
    have hz2 : (TiltBarComplex hX).d i (ιn hX i z.1) = 0 := by rw [← ιn_comm, show (ZModPowBarComplex hX 1).d i z.1 = 0 from z.2, map_zero]
    obtain ⟨a, ha⟩ := hsp _ hz1 hz2
    have e : ιn hX i z.1 - ∑ k, a k • y k = ιn hX i (z.1 - ∑ k, a k • w k) := by
      rw [map_sub, map_sum]; simp only [map_zsmul, hw]
    have hb : z.1 - ∑ k, a k • w k ∈ (ZModPowBarComplex hX 1).B i := by
      rw [e] at ha
      cases i with
      | zero =>
        have : ιn hX 0 (z.1 - ∑ k, a k • w k) = ιn hX 0 0 := ha.trans (map_zero _).symm
        rw [ιn_inj hX 0 this]; exact zero_mem _
      | succ m =>
        obtain ⟨e', he1, he2⟩ := ha
        obtain ⟨e'', rfl⟩ := (ιn_fix hX m e').1 he1
        exact ⟨e'', ιn_inj hX (m + 1) (by rw [ιn_comm]; exact he2)⟩
    have h0 : (ZModPowBarComplex hX 1).cl i (z - ∑ k, a k • (⟨w k, hwz' k⟩ : (ZModPowBarComplex hX 1).Z i)) = 0 := by
      rw [Cx.cl_eq_zero]; simpa using hb
    rw [map_sub, map_sum, sub_eq_zero] at h0
    refine ⟨a, (congrArg (barEqv _ i) h0).trans ?_⟩
    simp only [map_sum, map_zsmul]; rfl
  · have := (cocycleToCohomology_eq_zero_iff₂ hX i _).1 ((hs a).symm.trans ha)
    simpa using this
  · obtain ⟨z, rfl⟩ := EE_surjective hX i z
    obtain ⟨a, ha⟩ := hal x hx z.1 z.2
    refine ⟨a, Eq.trans ?_ (hs a).symm⟩
    rw [← map_smul, ← sub_eq_zero, ← map_sub, cocycleToCohomology_eq_zero_iff₂]
    simpa using ha
end
end PerfectRingCohomology.AlmostBasis
