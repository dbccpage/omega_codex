import Gln.Functoriality.SmallRank.HeckeAlgebras.AutomorphicSystems.GoodPlaces
import Gln.Functoriality.SmallRank.AutomorphicForms.DefiniteUnitary.Defs
section

open scoped Matrix Classical NumberField
open IsDedekindDomain IsLocalRing CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing

set_option linter.unusedSectionVars false
namespace AutomorphyLifting
namespace IntegralAutomorphicCongruence
open _root_.TameTaylorWilesSystems hiding Aut
open _root_.TameTaylorWilesSystems.SphericalHeckeEigenvalues₂
noncomputable section
variable {l : ℕ} [Fact l.Prime] {a : ℕ} {K : Fld} [NumberField K]
  (𝒢 : DefiniteUnitaryGroupDatum l a K ∅) {ι : Ql l ≃+* ℂ} {wt : (K →+* ℂ) → Fin a → ℤ} (𝒟 : UD0 𝒢 ι wt)

abbrev GlobalFunctionSpace : Type := 𝒢.Γ → Fin 𝒢.n × Fin 𝒟.d → Ql l

theorem xi_norm {u : 𝒢.Γ} (hu : u ∈ 𝒢.U) (i j) : ‖𝒟.ξ u i j‖ ≤ 1 := by
  obtain ⟨E, -, h⟩ := 𝒟.int; exact (mem_coefficientRing_iff.1 (h u hu i j)).2

theorem tau_norm {u : 𝒢.Γ} (hu : u ∈ 𝒢.U) (i j) : ‖𝒢.τ 𝒟.ξ u i j‖ ≤ 1 := by
  rw [DefiniteUnitaryGroupDatum.τ, Matrix.kroneckerMap_apply, norm_mul]
  exact mul_le_one₀ (rho_norm 𝒢 _ _ _) (norm_nonneg _) (xi_norm 𝒢 𝒟 hu _ _)

variable {Q : Finset (Pl K)} {J : ∀ w : Pl K, Subgroup (Gv w a)} {η : ∀ w : Pl K, Gv w a → Ql l}

theorem norm_tJ_le_one (hη : ∀ w ∈ Q, ∀ g ∈ J w, ‖η w g‖ ≤ 1) {u : 𝒢.Γ} (hu : u ∈ 𝒢.D.levelAtPlaces Q J) (i j) :
    ‖levelCoefficientSystem 𝒢 𝒟.ξ Q η u i j‖ ≤ 1 := by
  rw [levelCoefficientSystem, Matrix.smul_apply, smul_eq_mul, norm_mul]
  exact mul_le_one₀ (eta_norm 𝒢 hη hu) (norm_nonneg _) (tau_norm 𝒢 𝒟 ((mem_levelSubgroup₂ 𝒢 Q J u).1 hu).1 _ _)

theorem levelAction_one₅ (hA : IsAdmissibleOpenLevel (PolarisedDeformation.kp K) ∅ Q J η) : levelCoefficientSystem 𝒢 𝒟.ξ Q η 1 = 1 := by
  rw [levelCoefficientSystem, Finset.prod_eq_one fun w hw => by rw [inv_one, map_one]; exact (hA.1 w hw).2.2.1, one_smul,
    DefiniteUnitaryGroupDatum.τ, 𝒢.rep.1, map_one]
  exact Matrix.one_kronecker_one

theorem levelAction_mul₅ (hA : IsAdmissibleOpenLevel (PolarisedDeformation.kp K) ∅ Q J η) {x y : 𝒢.Γ} (hx : x ∈ 𝒢.D.levelAtPlaces Q J) (hy : y ∈ 𝒢.D.levelAtPlaces Q J) :
    levelCoefficientSystem 𝒢 𝒟.ξ Q η (x * y) = levelCoefficientSystem 𝒢 𝒟.ξ Q η x * levelCoefficientSystem 𝒢 𝒟.ξ Q η y := by
  obtain ⟨hxU, hxJ⟩ := (mem_levelSubgroup₂ 𝒢 Q J x).1 hx
  obtain ⟨hyU, hyJ⟩ := (mem_levelSubgroup₂ 𝒢 Q J y).1 hy
  have hc : ∏ w ∈ Q, η w (𝒢.D.p w (x * y)⁻¹) =
      (∏ w ∈ Q, η w (𝒢.D.p w x⁻¹)) * ∏ w ∈ Q, η w (𝒢.D.p w y⁻¹) := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun w hw => ?_
    rw [_root_.mul_inv_rev, map_mul, (hA.1 w hw).2.2.2.1 _ (by rw [map_inv]; exact inv_mem (hyJ w hw)) _
      (by rw [map_inv]; exact inv_mem (hxJ w hw)), mul_comm]
  rw [levelCoefficientSystem, levelCoefficientSystem, levelCoefficientSystem, hc, DefiniteUnitaryGroupDatum.τ, DefiniteUnitaryGroupDatum.τ, DefiniteUnitaryGroupDatum.τ, 𝒢.rep.2 _ hxU _ hyU, map_mul, Matrix.smul_mul, Matrix.mul_smul,
    smul_smul, ← Matrix.mul_kronecker_mul]

def τO (Q : Finset (Pl K)) (η : ∀ w : Pl K, Gv w a → Ql l) (g : 𝒢.Γ) :
    Matrix (Fin 𝒢.n × Fin 𝒟.d) (Fin 𝒢.n × Fin 𝒟.d) (Ol l) := toO (levelCoefficientSystem 𝒢 𝒟.ξ Q η g)

theorem τO_gen (hη : ∀ w ∈ Q, ∀ g ∈ J w, ‖η w g‖ ≤ 1) {u : 𝒢.Γ} (hu : u ∈ 𝒢.D.levelAtPlaces Q J) :
    (τO 𝒢 𝒟 Q η u).map (algebraMap (Ol l) (Ql l)) = levelCoefficientSystem 𝒢 𝒟.ξ Q η u :=
  toIntegralMatrix_map (norm_tJ_le_one 𝒢 𝒟 hη hu)

theorem forms_genT_eq_SJ (hη : ∀ w ∈ Q, ∀ g ∈ J w, ‖η w g‖ ≤ 1) :
    AlgebraicForms₃ 𝒢.Δ (𝒢.D.levelAtPlaces Q J) (genericCoefficients (τO 𝒢 𝒟 Q η)) = 𝒢.D.CharacterIsotypicForms 𝒢.Δ (𝒢.τ 𝒟.ξ) Q J η :=
  (Fm_eq_of_eq_on_subgroup fun u hu => τO_gen 𝒢 𝒟 hη hu).trans (SJ_eq_Fm_levJ 𝒢 𝒟.ξ Q J η).symm

theorem repOn_τO (hA : IsAdmissibleOpenLevel (PolarisedDeformation.kp K) ∅ Q J η) (hη : ∀ w ∈ Q, ∀ g ∈ J w, ‖η w g‖ ≤ 1) :
    RepOn (𝒢.D.levelAtPlaces Q J) (τO 𝒢 𝒟 Q η) := by
  have inj : Function.Injective (fun M : Matrix (Fin 𝒢.n × Fin 𝒟.d) (Fin 𝒢.n × Fin 𝒟.d) (Ol l) =>
      M.map (algebraMap (Ol l) (Ql l))) := Matrix.map_injective Subtype.val_injective
  refine ⟨inj ?_, fun x hx y hy => inj ?_⟩
  · simp only
    rw [τO_gen 𝒢 𝒟 hη (one_mem _), levelAction_one₅ 𝒢 𝒟 hA, Matrix.map_one _ (map_zero _) (map_one _)]
  · simp only
    rw [τO_gen 𝒢 𝒟 hη (mul_mem hx hy), Matrix.map_mul, τO_gen 𝒢 𝒟 hη hx, τO_gen 𝒢 𝒟 hη hy, levelAction_mul₅ 𝒢 𝒟 hA hx hy]

theorem lev_h1 (hA : IsAdmissibleOpenLevel (PolarisedDeformation.kp K) ∅ Q J η) {w : Pl K} (hw : Good 𝒢 Q w) (h : Gv w a) (hh : h ∈ Kx w a) :
    𝒢.D.i w h ∈ 𝒢.D.levelAtPlaces Q J ∧ levelCoefficientSystem 𝒢 𝒟.ξ Q η (𝒢.D.i w h) = 1 := by
  have p1 : ∀ w' ∈ Q, 𝒢.D.p w' (𝒢.D.i w h) = 1 := fun w' hw' =>
    𝒢.D.po w w' hw.gd (hA.1 w' hw').1 (hw.ap w' hw') h
  refine ⟨(mem_levelSubgroup₂ 𝒢 Q J _).2 ⟨𝒢.D.iU w hw.gd h hh, fun w' hw' => by rw [p1 w' hw']; exact one_mem _⟩, ?_⟩
  have e : ∏ w' ∈ Q, η w' (𝒢.D.p w' (𝒢.D.i w h)⁻¹) = 1 :=
    Finset.prod_eq_one fun w' hw' => by rw [map_inv, p1 w' hw', inv_one]; exact (hA.1 w' hw').2.2.1
  rw [levelCoefficientSystem, e, one_smul, DefiniteUnitaryGroupDatum.τ, rho_i 𝒢 w hw.gd, 𝒟.ξ1 w hw.gd hw.nl h]
  exact Matrix.one_kronecker_one

theorem tr_eq_self_of_mem_SJ (hA : IsAdmissibleOpenLevel (PolarisedDeformation.kp K) ∅ Q J η) {w : Pl K} (hw : Good 𝒢 Q w) {f : GlobalFunctionSpace 𝒢 𝒟}
    (hf : f ∈ 𝒢.D.CharacterIsotypicForms 𝒢.Δ (𝒢.τ 𝒟.ξ) Q J η) (h : Gv w a) (hh : h ∈ Kx w a) : 𝒢.D.tr w (Ql l) _ h f = f := by
  obtain ⟨h1, h2⟩ := lev_h1 𝒢 𝒟 hA hw h hh
  funext x
  have : levelCoefficientSystem 𝒢 𝒟.ξ Q η (𝒢.D.i w h) *ᵥ f (x * 𝒢.D.i w h) = f x := hf.2 _ h1 x
  rwa [h2, Matrix.one_mulVec] at this

theorem hecke_mem_integral_forms (hA : IsAdmissibleOpenLevel (PolarisedDeformation.kp K) ∅ Q J η) (hη : ∀ w ∈ Q, ∀ g ∈ J w, ‖η w g‖ ≤ 1) {w : Pl K}
    (hw : Good 𝒢 Q w) (g : Gv w a) {f} (hf : f ∈ AlgebraicForms₃ 𝒢.Δ (𝒢.D.levelAtPlaces Q J) (τO 𝒢 𝒟 Q η)) :
    Th 𝒢.D w (Ol l) _ g f ∈ AlgebraicForms₃ 𝒢.Δ (𝒢.D.levelAtPlaces Q J) (τO 𝒢 𝒟 Q η) := by
  refine Th_mem 𝒢.D w _ _ _ hw.gd g (fun h hh => ?_) (fun u hu => ?_) hf
  · obtain ⟨h1, h2⟩ := lev_h1 𝒢 𝒟 hA hw h hh
    refine ⟨h1, Matrix.map_injective Subtype.val_injective ?_⟩
    show (τO 𝒢 𝒟 Q η _).map (algebraMap (Ol l) (Ql l)) = (1 : Matrix _ _ (Ol l)).map (algebraMap (Ol l) (Ql l))
    rw [τO_gen 𝒢 𝒟 hη h1, h2, Matrix.map_one _ (map_zero _) (map_one _)]
  · obtain ⟨h1, h2, h3⟩ := lev_h2 𝒢 𝒟.ξ 𝒟.ξ1 hA hw u hu
    exact ⟨h1, h2, by simp only [τO, h3]⟩

theorem τO_entry {η : ∀ w : Pl K, Gv w a → Ql l} (hη : ∀ w ∈ Q, ∀ g ∈ J w, ‖η w g‖ ≤ 1) {u : 𝒢.Γ}
    (hu : u ∈ 𝒢.D.levelAtPlaces Q J) (i j) : ((τO 𝒢 𝒟 Q η u i j : Ol l) : Ql l) = levelCoefficientSystem 𝒢 𝒟.ξ Q η u i j := by
  have := congrFun (congrFun (τO_gen 𝒢 𝒟 hη hu) i) j
  simpa using this

theorem resT_eq {η : ∀ w : Pl K, Gv w a → Ql l}
    (hη : ∀ w ∈ Q, ∀ g ∈ J w, ‖η w g‖ ≤ 1 ∧ ‖η w g - 1‖ < 1)
    (hξ : ∀ u ∈ 𝒢.D.levelAtPlaces Q J, ∀ i j, ‖(𝒟.ξ u - 1) i j‖ < 1) {u : 𝒢.Γ} (hu : u ∈ 𝒢.D.levelAtPlaces Q J) :
    resT (τO 𝒢 𝒟 Q η) u = Matrix.kroneckerMap (· * ·) (residualCoefficients 𝒢 u) (1 : Matrix (Fin 𝒟.d) (Fin 𝒟.d) (kl l)) := by
  ext ⟨i, e⟩ ⟨i', e'⟩
  obtain ⟨huU, huJ⟩ := (mem_levelSubgroup₂ 𝒢 Q J u).1 hu
  have hp := TameTaylorWilesSystems.CgF.prod_congr_norm Q (fun w => η w (𝒢.D.p w u⁻¹)) (fun _ => (1 : Ql l))
    fun w hw => ⟨(hη w hw _ (by rw [map_inv]; exact inv_mem (huJ w hw))).1, by simp,
      (hη w hw _ (by rw [map_inv]; exact inv_mem (huJ w hw))).2⟩
  simp only [Finset.prod_const_one] at hp
  have h1 : (1 : Matrix (Fin 𝒟.d) (Fin 𝒟.d) (kl l)) e e' =
      residue (Ol l) ((1 : Matrix (Fin 𝒟.d) (Fin 𝒟.d) (Ol l)) e e') := by
    by_cases h : e = e' <;> simp [Matrix.one_apply, h]
  simp only [Matrix.map_apply, Matrix.kroneckerMap_apply, residualCoefficients_apply, h1, ← map_mul]
  rw [TameTaylorWilesSystems.ReducedTraces.res_eq_iff, τO_entry 𝒢 𝒟 (fun w hw g hg => (hη w hw g hg).1) hu]
  push_cast
  rw [levelCoefficientSystem, Matrix.smul_apply, smul_eq_mul, DefiniteUnitaryGroupDatum.τ, Matrix.kroneckerMap_apply]
  set c := ∏ w ∈ Q, η w (𝒢.D.p w u⁻¹)
  set r := 𝒢.ρ u i i'
  set s := 𝒟.ξ u e e'
  set t := ((1 : Matrix (Fin 𝒟.d) (Fin 𝒟.d) (Ol l)) e e' : Ql l)
  have ht : ‖s - t‖ < 1 := by
    have := hξ u hu e e'
    simp only [Matrix.sub_apply] at this
    convert this using 3; by_cases h : e = e' <;> simp [t, Matrix.one_apply, h]
  have hr : ‖r‖ ≤ 1 := rho_norm 𝒢 u i i'
  have hs : ‖s‖ ≤ 1 := xi_norm 𝒢 𝒟 huU e e'
  have e1 : c * (r * s) - r * t = (c - 1) * (r * s) + r * (s - t) := by ring
  rw [e1]
  refine lt_of_le_of_lt (IsUltrametricDist.norm_add_le_max _ _) (max_lt ?_ ?_)
  · rw [norm_mul]; exact lt_of_le_of_lt (mul_le_of_le_one_right (norm_nonneg _)
      (by rw [norm_mul]; exact mul_le_one₀ hr (norm_nonneg _) hs)) hp.2.2
  · rw [norm_mul]; exact lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg _) hr) ht

end
end IntegralAutomorphicCongruence
end AutomorphyLifting
end
section

open scoped Matrix Classical NumberField
open IsDedekindDomain IsLocalRing CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing

set_option linter.unusedSectionVars false
namespace AutomorphyLifting
namespace IntegralAutomorphicCongruence
open _root_.TameTaylorWilesSystems hiding Aut
open _root_.TameTaylorWilesSystems.SphericalHeckeEigenvalues₂
noncomputable section
variable {l : ℕ} [Fact l.Prime] {a : ℕ} {K : Fld} [NumberField K]
  (𝒢 : DefiniteUnitaryGroupDatum l a K ∅) {ι : Ql l ≃+* ℂ} {wt : (K →+* ℂ) → Fin a → ℤ} (𝒟 : UD0 𝒢 ι wt)

theorem exists_eq_sum_smul_local_isotypic (x : 𝒟.X) (hxg : 𝒟.gd x) {w : Pl K} (hgd : Gd (PolarisedDeformation.kp K) ∅ w) (hsm : SymplecticTransfer.Smooth ((𝒟.π x).loc w).π)
    (J : Subgroup (Gv w a)) (hJ : IsCompact (J : Set (Gv w a))) (η : J →* ℂˣ) (hη : IsOpen {k | η k = 1})
    {f : GlobalFunctionSpace 𝒢 𝒟} (hf : f ∈ 𝒟.V x) (hK : ∀ h : J, 𝒢.D.act 𝒟.ξ w h f = ι.symm (η h : ℂ) • f) :
    ∃ (n : ℕ) (c : Fin n → Ql l) (φ : Fin n → (((𝒟.π x).loc w).Y →ₛₗ[ι.symm.toRingHom] GlobalFunctionSpace 𝒢 𝒟))
      (z : Fin n → ((𝒟.π x).loc w).Y), (∀ i, z i ∈ DefiniteUnitaryGroup.Iso' ((𝒟.π x).loc w).π J η) ∧
      (∀ i h y, φ i (((𝒟.π x).loc w).π h y) = 𝒢.D.act 𝒟.ξ w h (φ i y)) ∧
      f = ∑ i, c i • φ i (z i) := by
  set ρ := (𝒟.π x).loc w
  obtain ⟨n, c, s, hs⟩ := Submodule.mem_span_set'.1 (𝒟.loc x w hxg hgd hf)
  have hsp : ∀ i, ∃ φ : ρ.Y →ₛₗ[ι.symm.toRingHom] GlobalFunctionSpace 𝒢 𝒟, (∀ h y, φ (ρ.π h y) = 𝒢.D.act 𝒟.ξ w h (φ y)) ∧
      ∃ y, (s i : GlobalFunctionSpace 𝒢 𝒟) = φ y := fun i => by
    obtain ⟨φ, -, h2, y, hy⟩ := (s i).2
    exact ⟨φ, h2, y, hy⟩
  choose φ hφ y hy using hsp
  obtain ⟨Q, _, _, q, hq⟩ := DefiniteUnitaryGroup.avgη (ρ := ρ.π) J hJ η hη (Finset.univ.image y)
    fun y' _ => (hsm y').preimage continuous_subtype_val
  set N : ℕ := Fintype.card Q
  have N0 : (N : Ql l) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  refine ⟨n, c, φ, fun i => (N : ℂ)⁻¹ • ∑ c, ((η (q c))⁻¹ : ℂˣ) • ρ.π (q c) (y i), fun i => ?_, hφ, ?_⟩
  · exact Submodule.smul_mem _ _ (hq _ (Finset.mem_image_of_mem _ (Finset.mem_univ _)))
  · have hN : ι.symm.toRingHom ((N : ℂ)⁻¹) = (N : Ql l)⁻¹ := by simp
    have e : ∀ i, φ i ((N : ℂ)⁻¹ • ∑ c, ((η (q c))⁻¹ : ℂˣ) • ρ.π (q c) (y i)) =
        (N : Ql l)⁻¹ • ∑ c', ι.symm (((η (q c'))⁻¹ : ℂˣ) : ℂ) • 𝒢.D.act 𝒟.ξ w (q c') (φ i (y i)) :=
      fun i => by
      rw [LinearMap.map_smulₛₗ, hN, map_sum]
      congr 1; refine Finset.sum_congr rfl fun c' _ => ?_
      rw [Units.smul_def, LinearMap.map_smulₛₗ, hφ]; rfl
    have key : ∑ c', ι.symm (((η (q c'))⁻¹ : ℂˣ) : ℂ) • 𝒢.D.act 𝒟.ξ w (q c') f =
        ∑ i, c i • ∑ c', ι.symm (((η (q c'))⁻¹ : ℂˣ) : ℂ) • 𝒢.D.act 𝒟.ξ w (q c') (φ i (y i)) := by
      rw [← hs]; simp only [map_sum, map_smul, hy, Finset.smul_sum]; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun c' _ => smul_comm _ _ _
    have hsumf : ∑ c', ι.symm (((η (q c'))⁻¹ : ℂˣ) : ℂ) • 𝒢.D.act 𝒟.ξ w (q c') f = N • f := by
      rw [Finset.sum_congr rfl fun c' _ => by rw [hK, smul_smul, ← map_mul, Units.inv_mul, map_one, one_smul],
        Finset.sum_const, Finset.card_univ]
    calc f = (N : Ql l)⁻¹ • ∑ c', ι.symm (((η (q c'))⁻¹ : ℂˣ) : ℂ) • 𝒢.D.act 𝒟.ξ w (q c') f := by
          rw [hsumf, ← Nat.cast_smul_eq_nsmul (Ql l), smul_smul, inv_mul_cancel₀ N0, one_smul]
      _ = _ := by
          rw [key, Finset.smul_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [e, smul_comm]

theorem exists_ne_zero_mem_local_isotypic (x : 𝒟.X) (hxg : 𝒟.gd x) {w : Pl K} (hgd : Gd (PolarisedDeformation.kp K) ∅ w) (hsm : SymplecticTransfer.Smooth ((𝒟.π x).loc w).π)
    (J : Subgroup (Gv w a)) (hJ : IsCompact (J : Set (Gv w a))) (η : J →* ℂˣ) (hη : IsOpen {k | η k = 1})
    {f : GlobalFunctionSpace 𝒢 𝒟} (hf : f ∈ 𝒟.V x) (h0 : f ≠ 0) (hK : ∀ h : J, 𝒢.D.act 𝒟.ξ w h f = ι.symm (η h : ℂ) • f) :
    ∃ z ∈ DefiniteUnitaryGroup.Iso' ((𝒟.π x).loc w).π J η, z ≠ 0 := by
  obtain ⟨n, c, φ, z, hz, hφ, rfl⟩ := exists_eq_sum_smul_local_isotypic 𝒢 𝒟 x hxg hgd hsm J hJ η hη hf hK
  by_contra hc
  push Not at hc
  apply h0
  exact Finset.sum_eq_zero fun i _ => by rw [hc _ (hz i), map_zero, smul_zero]

variable {Q : Finset (Pl K)} {J : ∀ w : Pl K, Subgroup (Gv w a)} {η : ∀ w : Pl K, Gv w a → Ql l}

theorem act_eq_self_of_mem_SJ (hA : IsAdmissibleOpenLevel (PolarisedDeformation.kp K) ∅ Q J η) {w : Pl K} (hgd : Gd (PolarisedDeformation.kp K) ∅ w)
    (hap : ∀ w' ∈ Q, Apart (PolarisedDeformation.kp K) w w') {f : GlobalFunctionSpace 𝒢 𝒟} (hf : f ∈ 𝒢.D.CharacterIsotypicForms 𝒢.Δ (𝒢.τ 𝒟.ξ) Q J η)
    (h : Gv w a) (hh : h ∈ Kx w a) : 𝒢.D.act 𝒟.ξ w h f = f := by
  have p1 : ∀ w' ∈ Q, 𝒢.D.p w' (𝒢.D.i w h) = 1 := fun w' hw' =>
    𝒢.D.po w w' hgd (hA.1 w' hw').1 (hap w' hw') h
  have hm : 𝒢.D.i w h ∈ 𝒢.D.levelAtPlaces Q J :=
    (mem_levelSubgroup₂ 𝒢 Q J _).2 ⟨𝒢.D.iU w hgd h hh, fun w' hw' => by rw [p1 w' hw']; exact one_mem _⟩
  have e : ∏ w' ∈ Q, η w' (𝒢.D.p w' (𝒢.D.i w h)⁻¹) = 1 :=
    Finset.prod_eq_one fun w' hw' => by rw [map_inv, p1 w' hw', inv_one]; exact (hA.1 w' hw').2.2.1
  funext x
  have : levelCoefficientSystem 𝒢 𝒟.ξ Q η (𝒢.D.i w h) *ᵥ f (x * 𝒢.D.i w h) = f x := hf.2 _ hm x
  rw [levelCoefficientSystem, e, one_smul, DefiniteUnitaryGroupDatum.τ, rho_i 𝒢 w hgd] at this
  simpa [Fac.act, sh] using this

theorem sph_out (x : 𝒟.X) (hxg : 𝒟.gd x) {w : Pl K} {P : Ideal Zb} (hA : IsAdmissibleOpenLevel (PolarisedDeformation.kp K) ∅ Q J η)
    (hx : 𝒟.V x ⊓ 𝒢.D.CharacterIsotypicForms 𝒢.Δ (𝒢.τ 𝒟.ξ) Q J η ≠ ⊥) (hgd : Gd (PolarisedDeformation.kp K) ∅ w)
    (hap : ∀ w' ∈ Q, Apart (PolarisedDeformation.kp K) w w') (hov : Ov w P) : PolarisedDeformation.Sph (𝒟.π x) P := by
  obtain ⟨f, hf, h0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hx
  obtain ⟨z, hz, z0⟩ := exists_ne_zero_mem_local_isotypic 𝒢 𝒟 x hxg hgd (RankinSelbergTheory.GammaVerticalStrips.good (𝒟.π x) w).1 (Kx w a) isCompact_maximalCompact₅ 1
    (by simp only [MonoidHom.one_apply, Set.setOf_true]; exact isOpen_univ) hf.1 h0 fun h => by rw [act_eq_self_of_mem_SJ 𝒢 𝒟 hA hgd hap hf.2 h h.2]; simp
  refine ⟨hov.1, ?_⟩
  rw [pt_v hov.1 hov]
  refine ⟨z, z0, fun k hk => ?_⟩
  rw [← UnitaryFormTowers.maximalCompact_eq_integralGL₃] at hk
  simpa using hz ⟨k, hk⟩

theorem iso_q (x : 𝒟.X) (hxg : 𝒟.gd x) {w : Pl K} (hA : IsAdmissibleOpenLevel (PolarisedDeformation.kp K) ∅ Q J η)
    (hx : 𝒟.V x ⊓ 𝒢.D.CharacterIsotypicForms 𝒢.Δ (𝒢.τ 𝒟.ξ) Q J η ≠ ⊥) (hw : w ∈ Q) (hJc : IsCompact (J w : Set (Gv w a))) :
    ∃ z ≠ 0, ∀ h ∈ J w, ((𝒟.π x).loc w).π h z = ι (η w h) • z := by
  obtain ⟨f, hf, h0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hx
  obtain ⟨hgd, hJK, h1, hmul, m, hKc, hKc1⟩ := hA.1 w hw
  have hinv : ∀ h ∈ J w, η w h * η w h⁻¹ = 1 := fun h hh => by
    rw [← hmul _ hh _ (inv_mem hh), mul_inv_cancel, h1]
  let η' : J w →* ℂˣ :=
    { toFun := fun k => Units.mk0 (ι (η w k)) fun e => by
        have := hinv k k.2; rw [(map_eq_zero_iff ι ι.injective).1 e, zero_mul] at this; exact zero_ne_one this
      map_one' := by ext; simp [h1]
      map_mul' := fun k k' => by ext; simp [hmul _ k.2 _ k'.2] }
  have hη' : IsOpen {k | η' k = 1} := by
    have hsub : (PrincipalCongruenceSubgroup₅ w a m).subgroupOf (J w) ≤ η'.ker := fun k hk => by
      rw [MonoidHom.mem_ker]; ext; simp [η', hKc1 _ (Subgroup.mem_subgroupOf.1 hk)]
    have := Subgroup.isOpen_mono hsub ((isOpen_principalCongruenceSubgroup m).preimage continuous_subtype_val)
    have e : {k | η' k = 1} = (η'.ker : Set (J w)) := by ext k; exact MonoidHom.mem_ker.symm
    rw [e]; exact this
  have hact : ∀ h : J w, 𝒢.D.act 𝒟.ξ w h f = ι.symm (η' h : ℂ) • f := fun h => by
    have p1 : ∀ w' ∈ Q, w' ≠ w → 𝒢.D.p w' (𝒢.D.i w h) = 1 := fun w' hw' ne =>
      𝒢.D.po w w' hgd (hA.1 w' hw').1 (hA.2 w hw w' hw' ne.symm) h
    have hm : 𝒢.D.i w h ∈ 𝒢.D.levelAtPlaces Q J := (mem_levelSubgroup₂ 𝒢 Q J _).2 ⟨𝒢.D.iU w hgd h (hJK h.2), fun w' hw' => by
      by_cases e : w' = w
      · subst e; rw [𝒢.D.pi w' hgd]; exact h.2
      · rw [p1 w' hw' e]; exact one_mem _⟩
    have e : ∏ w' ∈ Q, η w' (𝒢.D.p w' (𝒢.D.i w h)⁻¹) = η w (h : Gv w a)⁻¹ := by
      rw [Finset.prod_eq_single w (fun w' hw' ne => by rw [map_inv, p1 w' hw' ne, inv_one]; exact (hA.1 w' hw').2.2.1)
        (fun h' => absurd hw h'), map_inv, 𝒢.D.pi w hgd]
    have key : ∀ x, η w (h : Gv w a)⁻¹ • (𝒢.D.act 𝒟.ξ w h f x) = f x := fun x => by
      have : levelCoefficientSystem 𝒢 𝒟.ξ Q η (𝒢.D.i w h) *ᵥ f (x * 𝒢.D.i w h) = f x := hf.2.2 _ hm x
      rw [levelCoefficientSystem, e, DefiniteUnitaryGroupDatum.τ, rho_i 𝒢 w hgd, Matrix.smul_mulVec] at this
      simpa [Fac.act, sh] using this
    have hv : ι.symm (η' h : ℂ) = η w h := by simp [η']
    rw [hv]
    funext x
    rw [Pi.smul_apply, ← key x, smul_smul, hinv _ h.2, one_smul]
  obtain ⟨z, hz, z0⟩ := exists_ne_zero_mem_local_isotypic 𝒢 𝒟 x hxg hgd (RankinSelbergTheory.GammaVerticalStrips.good (𝒟.π x) w).1 (J w) hJc η' hη' hf.1 h0 hact
  exact ⟨z, z0, fun h hh => hz ⟨h, hh⟩⟩

end
end IntegralAutomorphicCongruence
end AutomorphyLifting
end
