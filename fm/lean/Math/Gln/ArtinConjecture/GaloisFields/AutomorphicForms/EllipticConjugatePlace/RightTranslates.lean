import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.Towers.Defs
import Gln.Functoriality.SmallRank.AutomorphicForms.CuspFormVectors.HeckeSums
set_option autoImplicit false
open NumberField IsDedekindDomain Filter
noncomputable section
namespace ArtinGaloisProofs.EllipticFormTranslates
variable {K : Type} [Field K] [NumberField K] {n : ℕ}

theorem ent_map {R : Type} [CommRing R] (p : RamanujanSelberg.Ad K →+* R) (A B : RamanujanSelberg.G K n) (a b : Fin n) :
    p ((A * B).val a b) = ∑ c, p (A.val a c) * p (B.val c b) := by
  rw [Units.val_mul, Matrix.mul_apply, map_sum]; simp only [map_mul]

theorem comm (v : RamanujanSelberg.Pl K) (k : GL (Fin n) (v.adicCompletion K)) (h : RamanujanSelberg.G K n) :
    RamanujanSelberg.finitePlaceEmbedding v k * h = h * RamanujanSelberg.finitePlaceEmbedding v ((RamanujanSelberg.HeckeSumCosetOrbit.AdelicComponentAt v n h)⁻¹ * k * RamanujanSelberg.HeckeSumCosetOrbit.AdelicComponentAt v n h) := by
  refine Units.ext (Matrix.ext fun a b => RamanujanSelberg.HeckeSumCosetOrbit.ad_ext' (fun w => ?_) (fun u => ?_))
  · rw [ent_map, ent_map]
    simp only [RamanujanSelberg.HeckeSumCosetOrbit.adeleProjInfinitePlace_finitePlaceEmbedding, Matrix.one_apply, ite_mul, mul_ite, one_mul, mul_one, zero_mul, mul_zero,
      Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  · by_cases e : u = v
    · subst e
      rw [ent_map, ent_map]
      simp only [RamanujanSelberg.HeckeSumCosetOrbit.adeleProjFinitePlace_finitePlaceEmbedding_same]
      have hv : ∀ a b, UnitaryCuspidalRepresentation.adeleProjFinitePlace u (h.val a b) = (RamanujanSelberg.HeckeSumCosetOrbit.AdelicComponentAt u n h).val a b := fun _ _ => rfl
      simp only [hv]
      rw [← Matrix.mul_apply, ← Matrix.mul_apply, ← Units.val_mul, ← Units.val_mul]
      group
    · rw [ent_map, ent_map]
      simp only [RamanujanSelberg.HeckeSumCosetOrbit.adeleProjFinitePlace_finitePlaceEmbedding_eq_one _ e, Matrix.one_apply, ite_mul, mul_ite, one_mul, mul_one, zero_mul, mul_zero,
        Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, if_true]

theorem eventually_localComponent_mem_integral (h : RamanujanSelberg.G K n) : ∀ᶠ v in cofinite, RamanujanSelberg.HeckeSumCosetOrbit.AdelicComponentAt v n h ∈ RamanujanSelberg.KO v n := by
  have h1 : ∀ a b : Fin n, ∀ᶠ v in cofinite, UnitaryCuspidalRepresentation.adeleProjFinitePlace v (h.val a b) ∈ v.adicCompletionIntegers K ∧
      UnitaryCuspidalRepresentation.adeleProjFinitePlace v ((h⁻¹).val a b) ∈ v.adicCompletionIntegers K := fun a b =>
    ((h.val a b).2.2).and ((h⁻¹).val a b).2.2
  have h2 := Filter.eventually_all.2 fun a => Filter.eventually_all.2 (h1 a)
  filter_upwards [h2] with v hv
  refine (RamanujanSelberg.HeckeSumCosetOrbit.mem_integralGeneralLinearAt_iff v).2 fun a b => ?_
  rw [← map_inv]; exact hv a b

theorem sat_tr {v : RamanujanSelberg.Pl K} {φ : RamanujanSelberg.G K n → ℂ} {a : Multiset ℂ} (hs : RamanujanSelberg.Sat v φ a) (h : RamanujanSelberg.G K n)
    (hk : RamanujanSelberg.HeckeSumCosetOrbit.AdelicComponentAt v n h ∈ RamanujanSelberg.KO v n) : RamanujanSelberg.Sat v (fun g => φ (g * h)) a := by
  set hv := RamanujanSelberg.HeckeSumCosetOrbit.AdelicComponentAt v n h with hv_def
  have key : ∀ x : GL (Fin n) (v.adicCompletion K), ∀ g,
      φ (g * RamanujanSelberg.finitePlaceEmbedding v x * h) = φ (g * h * RamanujanSelberg.finitePlaceEmbedding v (hv⁻¹ * x * hv)) := fun x g => by
    rw [mul_assoc, comm, ← mul_assoc]
  refine ⟨hs.1, fun k hk' g => ?_, fun ϖ hϖ i hi g => ?_⟩
  · show φ (g * RamanujanSelberg.finitePlaceEmbedding v k * h) = φ (g * h)
    rw [key]
    exact hs.2.1 _ (mul_mem (mul_mem (inv_mem hk) hk') hk) _
  · have e := hs.2.2 ϖ hϖ i hi (g * h)
    rw [← e]
    unfold RamanujanSelberg.hecke
    refine finsum_mem_eq_of_bijOn (fun x => hv⁻¹ • x) ⟨?_, ?_, ?_⟩ ?_
    · intro x hx
      obtain ⟨k, rfl⟩ := MulAction.mem_orbit_iff.1 hx
      exact MulAction.mem_orbit_iff.2 ⟨⟨hv⁻¹ * k, mul_mem (inv_mem hk) k.2⟩, by
        show ((hv⁻¹ * (k : GL (Fin n) (v.adicCompletion K))) • ((RamanujanSelberg.blockScalarDiagonal i ϖ : GL (Fin n) (v.adicCompletion K)) : _ ⧸ RamanujanSelberg.KO v n)) = hv⁻¹ • ((k : GL (Fin n) (v.adicCompletion K)) • ((RamanujanSelberg.blockScalarDiagonal i ϖ : GL (Fin n) (v.adicCompletion K)) : _ ⧸ RamanujanSelberg.KO v n))
        exact mul_smul _ _ _⟩
    · intro x _ y _ hxy
      exact smul_left_cancel _ hxy
    · intro y hy
      obtain ⟨k, rfl⟩ := MulAction.mem_orbit_iff.1 hy
      refine ⟨hv • (k • ((RamanujanSelberg.blockScalarDiagonal i ϖ : GL (Fin n) (v.adicCompletion K)) : _ ⧸ RamanujanSelberg.KO v n)), ?_, ?_⟩
      · exact MulAction.mem_orbit_iff.2 ⟨⟨hv * k, mul_mem hk k.2⟩, by
          show ((hv * (k : GL (Fin n) (v.adicCompletion K))) • ((RamanujanSelberg.blockScalarDiagonal i ϖ : GL (Fin n) (v.adicCompletion K)) : _ ⧸ RamanujanSelberg.KO v n)) = hv • ((k : GL (Fin n) (v.adicCompletion K)) • ((RamanujanSelberg.blockScalarDiagonal i ϖ : GL (Fin n) (v.adicCompletion K)) : _ ⧸ RamanujanSelberg.KO v n))
          exact mul_smul _ _ _⟩
      · show hv⁻¹ • hv • _ = _
        rw [inv_smul_smul]
    · intro x _
      show φ (g * RamanujanSelberg.finitePlaceEmbedding v x.out * h) = φ (g * h * RamanujanSelberg.finitePlaceEmbedding v (hv⁻¹ • x).out)
      rw [key]
      have e1 : (hv⁻¹ • x : _ ⧸ RamanujanSelberg.KO v n) = ((hv⁻¹ * x.out * hv : GL (Fin n) (v.adicCompletion K)) : _ ⧸ RamanujanSelberg.KO v n) := by
        conv_lhs => rw [← QuotientGroup.out_eq' x]
        rw [MulAction.Quotient.smul_mk, QuotientGroup.eq]
        simpa [mul_assoc] using hk
      obtain ⟨k, hk2⟩ := QuotientGroup.mk_out_eq_mul (RamanujanSelberg.KO v n) (hv⁻¹ * x.out * hv)
      conv_rhs => rw [e1, hk2, map_mul, ← mul_assoc]
      exact (hs.2.1 _ k.2 _).symm

theorem cusp_tr {φ : RamanujanSelberg.G K n → ℂ} (hc : RamanujanSelberg.IsCuspForm φ) (h : RamanujanSelberg.G K n) : RamanujanSelberg.IsCuspForm (fun g => φ (g * h)) where
  cont := hc.cont.comp (continuous_mul_const h)
  inv γ g := by simp only [mul_assoc]; exact hc.inv γ (g * h)
  cen z := by
    obtain ⟨c, hc'⟩ := hc.cen z
    exact ⟨c, fun g => by simp only [mul_assoc]; exact hc' (g * h)⟩
  bdd := by
    obtain ⟨C, hC⟩ := hc.bdd
    exact ⟨C, fun g => hC _⟩
  cusp i h0 h1 μ _ D hD g := by
    simp only [mul_assoc]; exact hc.cusp i h0 h1 μ D hD (g * h)
  ne e := hc.ne (funext fun g => by simpa using congrFun e (g * h⁻¹))

theorem rightTranslate_mem_space {φ : RamanujanSelberg.G K n → ℂ} (hs : ArtinGalois.Aut.Sph φ) (hc : RamanujanSelberg.IsCuspForm φ) (h : RamanujanSelberg.G K n) :
    (fun g => φ (g * h)) ∈ ArtinGalois.Aut.SatakeSpan φ :=
  Submodule.subset_span ⟨hs, cusp_tr hc h, by
    filter_upwards [eventually_localComponent_mem_integral h] with v hv a ha using sat_tr ha h hv⟩

theorem mem_space_of_inSpan {k : DworkFamily.St.Fld} [NumberField k] [IsCMField k] {φ φ' : RamanujanSelberg.G k n → ℂ} (hs : ArtinGalois.Aut.Sph φ)
    (hc : RamanujanSelberg.IsCuspForm φ) (h : ArtinGalois.FieldTowers.InSpan φ φ') : φ' ∈ ArtinGalois.Aut.SatakeSpan φ := by
  obtain ⟨s, c, rfl⟩ := h
  have e : (fun g => ∑ h ∈ s, c h * φ (g * h)) = ∑ h ∈ s, c h • (fun g => φ (g * h)) := by
    funext g; simp [Finset.sum_apply]
  rw [e]
  exact Submodule.sum_mem _ fun h _ => Submodule.smul_mem _ _ (rightTranslate_mem_space hs hc h)

end ArtinGaloisProofs.EllipticFormTranslates
