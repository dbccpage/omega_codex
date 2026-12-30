import Gln.Functoriality.SmallRank.ModuliSpaces.PELModuli.LevelConditionDescent
import Gln.Functoriality.SmallRank.ModuliSpaces.PELModuli.Statements
import Gln.Functoriality.SmallRank.Schemes.SmoothOverDedekind.SmoothnessSpreading
import Gln.Functoriality.SmallRank.ModuliSpaces.PELModuli.ModuliSchemeExistence
import Gln.Functoriality.SmallRank.AbelianVarieties.ComplexUniformization.CountablyManyConjugates
section
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian NumberField
noncomputable section
namespace MiddleDegreeVanishing.SG.IsogenyThroughLevelPoints
open _root_.UnitaryShimuraModels
open _root_.MiddleDegreeVanishing.SG.PELLevelCondition
open _root_.UnitaryShimuraModels.Hf hiding Cond Full IsLocalBaseChange Par Pn ExtraTorsionCombination Qc_tors cL cond_desc cond_of_rel eta_Qc ex_c full_of_adm full_of_sh g_nsmul nsmul_inv sec_app yv exists_sub_mem_lattice_of_nsmul_mem
open _root_.MiddleDegreeVanishing.SG.Lvc
open _root_.UnitaryShimuraModels.Lvc hiding Mid kernelEq_of_admissible exists_level_of_admissible den_one eta_eq eta_tors exists_twist mem_polarisationKernel_marking_iff₂ torsion_of_mem_polarisationKernel₂ iso_iff_mid kottwitzCondition_of_iso₃ admissible_of_level mid_rel nsmul_inv rel_mid sim_one t_pos
open AbS Cl
variable {k : Type} [Field k] [NumberField k] {D : Dat k} {i j : Lev D} {Ω : Type} [Field Ω] {M : ℕ} {hM : 0 < M}

theorem cond_rel (isog : IsogOf) (fac : Factor) (rc : RelCalc) [IsAlgClosed Ω] [CharZero Ω] {s : 𝓞 k →+* Ω}
    {δ : D.G} {m c₁ c₂ : ℕ} {c : ℚ} (hm : 0 < m) (h1 : ∀ y ∈ D.Λ, m • δ⁻¹ • y ∈ D.Λ) (hc : D.Sim δ c) (hc0 : 0 < c)
    (hc₂ : 0 < c₂) (he : (c₁ : ℚ) * c = m ^ 2 * c₂) (hd : c₁ ∣ M) (P : Par (i.full M hM) j)
    (e1 : P.q = Fin.natAdd i.r) (e2 : ∀ c, P.Y c = m • δ⁻¹ • yv D M c) (e3 : P.M = M) (e4 : P.n₁ = c₁ * j.t)
    (e5 : P.n₂ = c₂ * i.t) {p p' : InfiniteLevelPoint₃ D s} {u : NaiveModuliObject₃ (i.full M hM) Ω} {v : NaiveModuliObject₃ j Ω} {θ : Hom p.X u.X}
    {θ' : Hom p'.X v.X} (hr : Rel δ p p') (hu : IsLevelImageBy _ p u θ) (hv : IsLevelImageBy j p' v θ') :
    ∃ Φ, Cond P u v Φ ∧ ∀ y, Hom.app Φ _ (Hom.app θ _ (p.μ.η (δ • y))) = Hom.app θ' _ (p'.μ.η (m • y)) := by
  obtain ⟨φ, f1, ⟨ψ, n, hn, f2⟩, f3, f4⟩ := (rc k D Ω s).2.2.2.2.1 δ p p' m hr hm h1
  have f5 := f4 c c₁ c₂ hc hc0 hc₂ he
  obtain ⟨_, a1, a2, -, a4⟩ := hu
  obtain ⟨_, b1, b2, b3, b4⟩ := hv
  obtain ⟨χ, hχ⟩ := ex_inv fac θ
  obtain ⟨χ', hχ'⟩ := ex_inv fac θ'
  have k1 : ∀ {Z : SmallScheme₄} (t : Z ⟶ Sp Ω) x, Hom.app θ t (Hom.app χ t x) = x := fun t x => Subtype.ext (by simp [hχ])
  have k1' : ∀ {Z : SmallScheme₄} (t : Z ⟶ Sp Ω) x, Hom.app χ t (Hom.app θ t x) = x := fun t x => Subtype.ext (by simp [hχ])
  have k2 : ∀ {Z : SmallScheme₄} (t : Z ⟶ Sp Ω) x, Hom.app χ' t (Hom.app θ' t x) = x := fun t x => Subtype.ext (by simp [hχ'])
  have key : ∀ c, (Hom.app (Hom.comp θ' (Hom.comp φ χ)) _ (ExtraTorsionCombination₂ P.q u c)).1 = (p'.μ.η (P.Y c)).1 ≫ Hom.m θ' := by
    intro c
    have := eta_Qc u ((Hom.app θ _).comp p.μ.η) a4 c
    rw [e2, ← f3, smul_inv_smul, Hom.app_val, e1, ← this]
    simp [hχ]
  have eq : ∀ {y z}, y - z ∈ D.Λ → p'.μ.η y = p'.μ.η z := fun h => by rwa [← sub_eq_zero, ← map_sub, p'.μ.ker]
  have z0 : (0 : p'.X.P Ω).1 ≫ Hom.m θ' = (0 : v.X.Pt (𝟙 _)).1 := by
    rw [← Hom.app_val, map_zero, zero_val, zero_val, specMap_algebraMap_eq_id]
  refine ⟨Hom.comp θ' (Hom.comp φ χ), ⟨HeckeRelationCalculus.oLinear_comp (HeckeRelationCalculus.oLinear_comp (fun b => Hom.ext' ?_) f1) b1,
    fun Z t x y => ?_, fun c l h => Subtype.ext ?_, fun c l h => Subtype.ext ?_, fun c h => Subtype.ext ?_,
    fun c h Z w hw => ⟨fun z => h ?_⟩, ?_⟩, fun y => ?_⟩
  · have := congrArg Hom.m (a1 b)
    simp only [Hom.comp_m, hχ] at this ⊢
    rw [IsIso.comp_inv_eq, Category.assoc, this, IsIso.inv_hom_id_assoc]
  · have := (HeckeRelationCalculus.sameCl_tensorPower_pullback_iff φ p'.inv p.inv _ _).1 f5 Z t (Hom.app χ t x) (Hom.app χ t y)
    have h2 := bilinear_app_of_locallyIso θ p.inv u.u.pol_isInvertible a2 t (Hom.app χ t x) (Hom.app χ t y)
    rw [k1, k1] at h2
    rw [Hom.comp_app, Hom.comp_app, Hom.comp_app, Hom.comp_app, bilinear_app_of_locallyIso θ' p'.inv _ b2, h2, e4, e5, smul_smul,
      mul_assoc, mul_comm, mul_smul, this, smul_smul, smul_smul]
    congr 1
    change i.t * j.t * c₁ = c₁ * j.t * i.t
    ring
  · rw [key, eq h, b3, specMap_algebraMap_eq_id]; exact Category.id_comp _
  · rw [key, eq h, b4, specMap_algebraMap_eq_id, Category.id_comp]
  · rw [key, (p'.μ.ker _).2 h, z0]
  · obtain ⟨O, hO⟩ := tors_open v.X _ (i.full M hM).hm (Nat.cast_ne_zero.2 (i.full M hM).hm.ne').isUnit
      (Hom.app (Hom.comp θ' (Hom.comp φ χ)) _ (ExtraTorsionCombination₂ P.q u c)) (by rw [← map_nsmul, Qc_tors, map_zero])
    have := (hO _ (𝟙 _)).2 fun r _ => by rw [Subsingleton.elim r (w z)]; exact (hO Z w).1 hw ⟨z, rfl⟩
    rw [Category.id_comp, Category.id_comp, key, ← z0, cancel_mono] at this
    exact (p'.μ.ker _).1 (Subtype.ext this)
  · obtain ⟨ρ, hρ, -⟩ := fac Ω _ _ _ _ _ _ φ (M • Hom.id p.X) (isog Ω _ _ _ φ ψ n hn f2).1 fun T _ _ x hx => by
      obtain ⟨r, rfl⟩ := hd
      have := HeckeRelationCalculus.ker_of_sameCl φ p.inv p'.inv 1 c₁ c₂ p.ker f5 T x hx
      rw [one_mul] at this
      rw [app_nsmul_id, mul_comm, mul_smul, this, smul_zero]
    refine ⟨Hom.comp θ (Hom.comp ρ χ'), fun Z t x => ?_⟩
    simp only [Hom.comp_app]
    rw [k2, isQuasiInverse_iff.2 hρ, map_nsmul, k1, e3]
  · simp only [Hom.comp_app]
    rw [k1', f3]

theorem exists_level_element_relating_with_formula {s : 𝓞 k →+* Ω} [IsAlgClosed Ω] [CharZero Ω] {p p' : InfiniteLevelPoint₃ D s} {α : Hom p.X p'.X} (h : Mid i p p' α) :
    ∃ a ∈ i.K, Rel a p p' ∧ ∀ y, Hom.app α _ (p.μ.η (a • y)) = p'.μ.η y := by
  obtain ⟨hα, l, q, a1, a2⟩ := h
  have q' : cl _ (invertible_tensorPower p.inv i.t) = cl _ (invertible_tensorPower (invertible_pullback (Hom.m α) p'.inv) i.t) := by
    rw [cl_tensorPower p.inv, cl_tensorPower (invertible_pullback _ p'.inv), cl_pullback₂ _ p'.inv, ← map_nsmul, q]
  obtain ⟨ε⟩ := cl_eq.1 q'
  obtain ⟨A, hA⟩ := exists_A D.Λ ((Hom.app α _).comp p.μ.η) p'.μ.η (fun b x => orderActionOnPoints p'.i b x)
    (fun y => (map_eq_zero_iff _ (app_inj α _)).trans (p.μ.ker y)) p'.μ.ker
    (fun b y => (congrArg (Hom.app α _) (p.μ.lin b y)).trans (app_orderActionOnPoints l b _)) p'.μ.lin
    (fun y => by
      obtain ⟨m, hm, hy⟩ := D.tors y
      obtain ⟨x, hx⟩ := app_surj α _ (p'.μ.η y)
      obtain ⟨z, rfl⟩ := p.μ.surj x m hm (app_inj α _ (by rw [map_nsmul, hx, eta_tors _ hy, map_zero]))
      exact ⟨z, hx⟩)
    (fun z => by
      obtain ⟨m, hm, hz⟩ := D.tors z
      exact p'.μ.surj _ m hm (by rw [← map_nsmul, AddMonoidHom.comp_apply, (p.μ.ker _).2 hz, map_zero]))
  simp only [AddMonoidHom.comp_apply] at hA
  obtain ⟨ζ, hζ, hw⟩ := p.μ.weil
  obtain ⟨ζ', hζ', hw'⟩ := p'.μ.weil
  obtain ⟨v, hv⟩ := exists_u ζ ζ' hζ hζ'
  obtain ⟨δ, d1, d2⟩ := D.G_full A v fun m y y' z z' hm hy hy' e e' => by
    rw [hA] at e e'
    have t1 : ∀ {y z}, m • y ∈ D.Λ → Hom.app α _ (p.μ.η z) = p'.μ.η y → m • p.μ.η z = 0 := fun hy e =>
      app_inj α _ (by rw [map_nsmul, e, eta_tors _ hy, map_zero])
    have t2 : ∀ {z}, m • p.μ.η z = 0 → m • z ∈ D.Λ := fun hz => by rwa [← map_nsmul, p.μ.ker] at hz
    have w := hw' m y y' hm hy hy'
    rw [← e, ← e', ← hv] at w
    have := (W.existsUnique_weilPairing_value p.inv hm (t1 hy e) (t1 hy' e')).unique (hw m z z' hm (t2 (t1 hy e)) (t2 (t1 hy' e')))
      (W.weilPairing_of_tensorPower_iso (invertible_pullback _ p'.inv) p.inv hm (t_pos i) ε (t1 hy e) (t1 hy' e') (W.pb α (t1 hy e) w))
    have := hζ (Units.ext this)
    rw [one_mul] at this
    exact this
  have fix : ∀ y, Hom.app α _ (p.μ.η y) = p'.μ.η y → δ • y - y ∈ D.Λ := fun y e =>
    (Submodule.Quotient.eq _).1 ((d2 y).trans ((hA y y).2 e))
  refine ⟨δ, ⟨d1, fun j => fix _ (a1 j), fun j => fix _ (a2 j)⟩, ⟨1, i.t, i.t, α, one_pos, t_pos i, t_pos i, l, ?_,
    fun y => ?_⟩, fun y => (hA _ _).1 (d2 y).symm⟩
  · rw [sameCl_iff_mum_cl_eq (invertible_tensorPower (invertible_pullback _ p'.inv) _) (invertible_tensorPower p.inv _), q']
  · rw [one_smul]; exact (hA _ _).1 (d2 y).symm

theorem infinite_level_points_differ_by_level_group (fac : Factor) {s : 𝓞 k →+* Ω} [IsAlgClosed Ω] [CharZero Ω] {p p' : InfiniteLevelPoint₃ D s} {u : NaiveModuliObject₃ i Ω}
    {θ : Hom p.X u.X} {θ' : Hom p'.X u.X} (h : IsLevelImageBy i p u θ) (h' : IsLevelImageBy i p' u θ') :
    ∃ a ∈ i.K, Rel a p p' ∧ ∀ y, Hom.app θ _ (p.μ.η (a • y)) = Hom.app θ' _ (p'.μ.η y) := by
  obtain ⟨hθ, hl, hp, h1, h2⟩ := h
  obtain ⟨hθ', hl', hp', h1', h2'⟩ := h'
  obtain ⟨ψ, hψ⟩ := ex_inv fac θ'
  have hL : Inv u.u.pol := u.u.pol_isInvertible
  replace hp := ((lIso_pb_iff_pbc_cl_eq hL (invertible_tensorPower p.inv _)).1 hp).trans (cl_tensorPower p.inv _ _)
  replace hp' := ((lIso_pb_iff_pbc_cl_eq hL (invertible_tensorPower p'.inv _)).1 hp').trans (cl_tensorPower p'.inv _ _)
  rw [isOrderLinearHom_iff] at hl hl'
  simp only [RosatiCalculusLemmas.specMap_algebraMap_eq_id₂, Category.id_comp] at h1 h2 h1' h2'
  have e : Hom.m (Hom.comp ψ θ) ≫ Hom.m θ' = Hom.m θ := by simp [hψ]
  have hm : Mid i p p' (Hom.comp ψ θ) := by
    refine ⟨by simp only [Hom.comp_m, hψ]; infer_instance, isOrderLinearHom_iff.2 fun b => ?_, ?_,
      fun j => Subtype.ext ?_, fun j => Subtype.ext ?_⟩
    · rw [← cancel_mono (Hom.m θ'), Category.assoc, Category.assoc, hl', e, reassoc_of% e, hl]
    · rw [← hp', picPullback_comp, e, hp]
    · rw [← cancel_mono (Hom.m θ'), Hom.app_val, Category.assoc, e, h1, h1']
    · rw [← cancel_mono (Hom.m θ'), Hom.app_val, Category.assoc, e, h2, h2']
  obtain ⟨a, ha, hr, hf⟩ := exists_level_element_relating_with_formula hm
  refine ⟨a, ha, hr, fun y => ?_⟩
  rw [← hf y, Hom.comp_app]
  exact Subtype.ext (by
    rw [Hom.app_val, Hom.app_val, Hom.app_val, Category.assoc, hψ, IsIso.inv_hom_id, Category.comp_id, Hom.app_val])

theorem indep (fac : Factor) (rc : RelCalc) {s : 𝓞 k →+* Ω} [IsAlgClosed Ω] [CharZero Ω] {δ : D.G}
    (hK : ∀ a ∈ j.K, δ⁻¹ * a * δ ∈ i.K) {p₀ p q₀ q : InfiniteLevelPoint₃ D s} {u : NaiveModuliObject₃ j Ω} {v : NaiveModuliObject₃ i Ω} {θ₀ : Hom p₀.X u.X}
    {θ : Hom p.X u.X} {κ₀ : Hom q₀.X v.X} {κ : Hom q.X v.X} (h₁ : IsLevelImageBy j p₀ u θ₀) (h₂ : IsLevelImageBy j p u θ)
    (h₃ : IsLevelImageBy i q₀ v κ₀) (h₄ : IsLevelImageBy i q v κ) (r₀ : Rel δ p₀ q₀) (r : Rel δ p q) {m : ℕ} (φ : Hom u.X v.X)
    (H : ∀ y, Hom.app φ _ (Hom.app θ₀ _ (p₀.μ.η (δ • y))) = Hom.app κ₀ _ (q₀.μ.η (m • y))) (y : D.V) :
    Hom.app φ _ (Hom.app θ _ (p.μ.η (δ • y))) = Hom.app κ _ (q.μ.η (m • y)) := by
  obtain ⟨b, hb, rb, fb⟩ := infinite_level_points_differ_by_level_group fac h₁ h₂
  obtain ⟨e, he, re, fe⟩ := infinite_level_points_differ_by_level_group fac h₃ h₄
  have R := rc k D Ω s
  have r1 : Rel (δ⁻¹ * b * δ) q₀ q := R.2.1 _ _ _ _ _ (R.2.1 _ _ _ _ _ (R.2.2.1 _ _ _ r₀) rb) r
  have r2 := R.2.1 _ _ _ _ _ r1 (R.2.2.1 _ _ _ re)
  have e1 : δ⁻¹ * b * δ = e := by
    have := R.2.2.2.2.2 i _ q₀ (i.K.mul_mem (hK b hb) (i.K.inv_mem he)) r2
    exact mul_inv_eq_one.1 this
  rw [← fb, ← fe]
  have : b • δ • y = δ • e • y := by
    rw [← e1, smul_smul, smul_smul]; congr 1; group
  rw [this, H, g_nsmul]
end MiddleDegreeVanishing.SG.IsogenyThroughLevelPoints
end
end
section
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian NumberField
noncomputable section
namespace MiddleDegreeVanishing.SG.IsogenyThroughLevelPoints
open _root_.UnitaryShimuraModels
open _root_.MiddleDegreeVanishing.SG.PELLevelCondition
open _root_.UnitaryShimuraModels.Hf hiding Cond Full IsLocalBaseChange Par Pn ExtraTorsionCombination Qc_tors cL cond_desc cond_of_rel eta_Qc ex_c full_of_adm full_of_sh g_nsmul nsmul_inv sec_app yv exists_sub_mem_lattice_of_nsmul_mem
open AbS Cl
variable {k : Type} [Field k] [NumberField k] {D : Dat k} {i j : Lev D} {M : ℕ} {K : Type} [Field K] [CharZero K]
  {s₀ : 𝓞 k →+* K}

theorem gen_fam (A : Type) [CommRing A] [IsNoetherianRing A] [IsReduced A] :
    ∃ (ι : Type) (_ : Finite ι) (Ω : ι → Type) (_ : ∀ c, Field (Ω c)) (_ : ∀ c, IsAlgClosed (Ω c))
      (φ : ∀ c, A →+* Ω c), ∀ t, (∀ c, φ c t = 0) → t = 0 := by
  let ι := {p : PrimeSpectrum A // p.asIdeal ∈ minimalPrimes A}
  have fin : Finite ι := by
    have := (minimalPrimes.finite_of_isNoetherianRing A).to_subtype
    exact Finite.of_injective (fun c : ι => (⟨c.1.asIdeal, c.2⟩ : minimalPrimes A)) fun a b h =>
      Subtype.ext (PrimeSpectrum.ext (congrArg (fun x : minimalPrimes A => x.1) h))
  refine ⟨ι, fin, fun c => AlgebraicClosure c.1.asIdeal.ResidueField, fun _ => inferInstance, fun _ => inferInstance,
    fun c => (algebraMap _ _).comp (algebraMap A c.1.asIdeal.ResidueField), fun t ht => ?_⟩
  have h1 : t ∈ sInf (minimalPrimes A) := by
    refine Ideal.mem_sInf.2 fun {I} hI => ?_
    have : I.IsPrime := hI.1.1
    have h0 := ht ⟨⟨I, hI.1.1⟩, hI⟩
    have : algebraMap A I.ResidueField t = 0 :=
      (algebraMap _ (AlgebraicClosure I.ResidueField)).injective (by simpa using h0)
    have h2 : t ∈ RingHom.ker (algebraMap A I.ResidueField) := this
    rwa [Ideal.ker_algebraMap_residueField] at h2
  rw [minimalPrimes, Ideal.sInf_minimalPrimes] at h1
  obtain ⟨n, hn⟩ := h1
  exact IsReduced.eq_zero t ⟨n, by simpa using hn⟩

theorem lift_pt {X X' : SmallScheme₄} (π : X' ⟶ X) [IsFinite π] [Surjective π] {F : Type} [Field F] [IsAlgClosed F]
    (x : Sp F ⟶ X) : ∃ x' : Sp F ⟶ X', x' ≫ π = x := by
  let P := pullback x π
  have : IsFinite (pullback.fst x π) := MorphismProperty.pullback_fst _ _ inferInstance
  have : Surjective (pullback.fst x π) := MorphismProperty.pullback_fst _ _ inferInstance
  have : IsAffine P := isAffine_of_isAffineHom (pullback.fst x π)
  let B := Γ(P, ⊤)
  let e : Sp B ≅ P := P.isoSpec.symm
  obtain ⟨ρ, hρ⟩ := exists_ringHom_spm_eq (e.hom ≫ pullback.fst x π)
  have hf : ρ.Finite := by
    have : IsFinite (spm ρ) := by rw [hρ]; infer_instance
    exact (IsFinite.SpecMap_iff _).1 this
  have : Surjective (spm ρ) := by rw [hρ]; infer_instance
  have : Nontrivial B := by
    obtain ⟨q, -⟩ := (spm ρ).surjective (IsLocalRing.closedPoint F)
    exact ⟨0, 1, fun h => q.2.ne_top ((Ideal.eq_top_iff_one _).2 (h ▸ Ideal.zero_mem _))⟩
  obtain ⟨m, hm⟩ := Ideal.exists_maximal B
  let _ : Field (B ⧸ m) := Ideal.Quotient.field m
  let _ : Algebra F (B ⧸ m) := ((Ideal.Quotient.mk m).comp ρ).toAlgebra
  have hint : Algebra.IsIntegral F (B ⧸ m) := by
    have : ((Ideal.Quotient.mk m).comp ρ).Finite :=
      RingHom.Finite.comp (RingHom.Finite.of_surjective _ Ideal.Quotient.mk_surjective) hf
    exact ⟨this.to_isIntegral⟩
  have hb := IsAlgClosed.algebraMap_bijective_of_isIntegral (k := F) (K := B ⧸ m)
  let f := RingEquiv.ofBijective (algebraMap F (B ⧸ m)) hb
  let r : B →+* F := f.symm.toRingHom.comp (Ideal.Quotient.mk m)
  have hr : r.comp ρ = RingHom.id F := by
    ext t
    exact f.symm_apply_apply t
  have h1 : spm r ≫ spm ρ = 𝟙 _ := by rw [← specMap_comp_eq₁₃, hr, specMap_ringHom_id₅]
  have h2 : e.hom ≫ pullback.snd x π ≫ π = spm ρ ≫ x := by rw [hρ, Category.assoc, pullback.condition]
  refine ⟨spm r ≫ e.hom ≫ pullback.snd x π, ?_⟩
  simp only [Category.assoc]
  rw [h2, reassoc_of% h1]

structure HeckeIsogenyHypotheses₂ : Prop where
  bcE : AbelianSchemeBaseChangeExists
  bcH : HomBaseChange
  isog : IsogOf
  fac : Factor
  ob : ObjectBaseChangeCompatibility
  rc : RelCalc
  ac : Act
  en : Entry
  lc : LevelStructureCalculus
  ds : _root_.UnitaryShimuraModels.HeckeMaps.Desc
  rg : Rigid

structure Cst (δ : D.G) (j : Lev D) (M : ℕ) where
  m : ℕ
  n₀ : ℕ
  c₁ : ℕ
  c₂ : ℕ
  c : ℚ
  hm : 0 < m
  h1 : ∀ y ∈ D.Λ, m • δ⁻¹ • y ∈ D.Λ
  h2 : ∀ y ∈ D.Λ, n₀ • δ • y ∈ D.Λ
  hc : D.Sim δ c
  hc0 : 0 < c
  hc₂ : 0 < c₂
  he : (c₁ : ℚ) * c = m ^ 2 * c₂
  hd₁ : c₁ ∣ M
  hd₂ : n₀ * (j.n * j.m * m) ∣ M

variable {δ : D.G}
def Cst.par (d : Cst δ j M) (hM : 0 < M) (i : Lev D) : Par (i.full M hM) j where
  q := Fin.natAdd i.r
  Y := fun c => d.m • δ⁻¹ • yv D M c
  M := M
  n₁ := d.c₁ * j.t
  n₂ := d.c₂ * i.t
  hM := hM
  h₂ := Nat.mul_pos d.hc₂ (by have := i.ht; omega)
  hP := fun l => ex_c d.hm hM d.h1 d.h2 d.hd₂ (by
    rw [mul_comm, mul_smul, nsmul_inv _ (by have := j.hn; omega)]; exact nsmul_mem (D.e_mem l) _)
  hQ := fun s => ex_c d.hm hM d.h1 d.h2 d.hd₂ (by rw [mul_smul]; exact nsmul_mem (j.hx s) _)

theorem cst_ex (δ : D.G) (j : Lev D) : ∃ M₀ : ℕ, 0 < M₀ ∧ ∀ M, M₀ ∣ M → Nonempty (Cst δ j M) := by
  obtain ⟨m, hm, h1⟩ := D.G_commensurable δ⁻¹
  obtain ⟨n₀, hn₀, h2⟩ := D.G_commensurable δ
  obtain ⟨c, uc, hc0, hc⟩ := D.G_sim δ
  have hc₂ : 0 < c.num.natAbs := Int.natAbs_pos.2 (Rat.num_ne_zero.2 hc0.ne')
  have he : ((m ^ 2 * c.den : ℕ) : ℚ) * c = m ^ 2 * (c.num.natAbs : ℕ) := by
    rw [Nat.cast_natAbs, abs_of_pos (Rat.num_pos.2 hc0), ← Rat.mul_den_eq_num]; push_cast; ring
  refine ⟨m ^ 2 * c.den * (n₀ * (j.n * j.m * m)), by have := c.den_pos; have := j.hm; have := j.hn; positivity,
    fun M hd => ⟨⟨m, n₀, m ^ 2 * c.den, c.num.natAbs, c, hm, h1, h2, ⟨uc, hc⟩, hc0, hc₂, he,
      (Dvd.intro _ rfl).trans hd, (Dvd.intro_left _ rfl).trans hd⟩⟩⟩

theorem cst_one (j : Lev D) (hd : j.n * j.m ∣ M) : ∃ d : Cst (1 : D.G) j M, d.m = 1 :=
  ⟨⟨1, 1, 1, 1, 1, one_pos, fun y hy => by simpa using hy, fun y hy => by simpa using hy,
    ⟨AddEquiv.refl _, fun y y' => by simp⟩, one_pos, one_pos, by simp, one_dvd _, by simpa using hd⟩, rfl⟩

variable {Ω : Type} [Field Ω] [IsAlgClosed Ω] [CharZero Ω] {hM : 0 < M}
theorem Cst.cond (tl : HeckeIsogenyHypotheses₂) (d : Cst δ j M) {s : 𝓞 k →+* Ω} {p p' : InfiniteLevelPoint₃ D s} {u : NaiveModuliObject₃ (i.full M hM) Ω} {v : NaiveModuliObject₃ j Ω}
    {θ : Hom p.X u.X} {θ' : Hom p'.X v.X} (hr : Rel δ p p') (hu : IsLevelImageBy _ p u θ) (hv : IsLevelImageBy j p' v θ') :
    ∃ Φ, Cond (d.par hM i) u v Φ ∧
      ∀ y, Hom.app Φ _ (Hom.app θ _ (p.μ.η (δ • y))) = Hom.app θ' _ (p'.μ.η (d.m • y)) :=
  cond_rel tl.isog tl.fac tl.rc d.hm d.h1 d.hc d.hc0 d.hc₂ d.he d.hd₁ _ rfl (fun _ => rfl) rfl rfl rfl hr hu hv

theorem isUnit_natCast_of_ringHom {T : Type} [CommRing T] (s : K →+* T) (n : ℕ) (hn : 0 < n) : IsUnit (n : T) := by
  simpa using ((Nat.cast_ne_zero (R := K)).2 hn.ne').isUnit.map s

theorem spread (tl : HeckeIsogenyHypotheses₂) (hs₀ : Function.Injective s₀) {S₁ : Sh (i.full M hM) s₀} {S₂ : Sh j s₀} {b : S₁.X ⟶ S₂.X}
    (hb : IsHeckeMap₃ S₁ S₂ δ b) (d : Cst δ j M) {A : Type} [CommRing A] [IsNoetherianRing A] [IsReduced A]
    (z : Sp A ⟶ S₁.X) (s : K →+* A) (w : NaiveModuliObject₃ (i.full M hM) A) (v : NaiveModuliObject₃ j A) (hw : z ≫ S₁.c = S₁.pt s w)
    (hv : z ≫ b ≫ S₂.c = S₂.pt s v) : ∃ Φ, Cond (d.par hM i) w v Φ := by
  obtain ⟨ι, _, Ω, _, _, φ, hφ⟩ := gen_fam A
  refine cond_desc tl.bcE tl.bcH tl.isog tl.fac tl.ob _ (isUnit_natCast_of_ringHom s) w v (full_of_sh tl.ob S₁ s w z hw) ι Ω φ hφ
    fun c => ?_
  haveI := cz ((φ c).comp s)
  have hz : z ≫ S₁.f = spm s := by rw [← Category.assoc, hw, S₁.pt_over]
  have hx : (spm (φ c) ≫ z) ≫ S₁.f = spm ((φ c).comp s) := by rw [Category.assoc, hz, specMap_comp_eq₁₃]
  obtain ⟨w', p, hw', hp⟩ := Hk.pts S₁ hs₀ tl.lc _ _ hx
  obtain ⟨q, hr⟩ := tl.ac k D _ _ p δ (Hk.isUnit_discriminant₅ hs₀ _)
  obtain ⟨v', hv'⟩ := tl.en k D _ _ j q
  have e := hb.2 _ _ p q w' v' _ hr hp hv' hw'.symm
  obtain ⟨a, ha⟩ := IsLevelBaseChange.of_pt tl.ob S₁.toMod s w w' (σ := φ c) (by rw [hw', ← hw, Category.assoc])
  obtain ⟨a', ha'⟩ := IsLevelBaseChange.of_pt tl.ob S₂.toMod s v v' (σ := φ c) (by
    rw [← e, ← hv]; simp only [Category.assoc])
  obtain ⟨θ, hθ⟩ := hp
  obtain ⟨θ', hθ'⟩ := hv'
  obtain ⟨Φ', C, -⟩ := d.cond tl (u := w') (θ := θ) (θ' := θ') hr hθ hθ'
  exact ⟨w', v', a, a', Φ', ha, ha', C⟩

theorem geo (tl : HeckeIsogenyHypotheses₂) (d : Cst δ j M) {S₁ : Sh (i.full M hM) s₀} (x : Sp Ω ⟶ S₁.X) (s : K →+* Ω)
    {w : NaiveModuliObject₃ (i.full M hM) Ω} {v : NaiveModuliObject₃ j Ω} (hw : x ≫ S₁.c = S₁.pt s w) {Φ : Hom w.X v.X}
    (C : Cond (d.par hM i) w v Φ) {p q : InfiniteLevelPoint₃ D (s.comp s₀)} {θ : Hom p.X w.X} {θ' : Hom q.X v.X} (hr : Rel δ p q)
    (hu : IsLevelImageBy _ p w θ) (hv : IsLevelImageBy j q v θ') (y : D.V) :
    Hom.app Φ _ (Hom.app θ _ (p.μ.η (δ • y))) = Hom.app θ' _ (q.μ.η (d.m • y)) := by
  obtain ⟨Φ₀, C₀, f⟩ := d.cond tl hr hu hv
  rw [C.uniq tl.bcE tl.isog tl.fac (isUnit_natCast_of_ringHom s _ hM) (isUnit_natCast_of_ringHom s _ (by have := j.hn; omega))
    (full_of_sh tl.ob S₁ s w x hw) C₀]
  exact f y
end MiddleDegreeVanishing.SG.IsogenyThroughLevelPoints
end
end
section
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian NumberField
noncomputable section
namespace MiddleDegreeVanishing.SG.IsogenyThroughLevelPoints
open _root_.UnitaryShimuraModels
open _root_.MiddleDegreeVanishing.SG.PELLevelCondition
open _root_.UnitaryShimuraModels.Hf hiding Cond Full IsLocalBaseChange Par Pn ExtraTorsionCombination Qc_tors cL cond_desc cond_of_rel eta_Qc ex_c full_of_adm full_of_sh g_nsmul nsmul_inv sec_app yv exists_sub_mem_lattice_of_nsmul_mem
open _root_.MiddleDegreeVanishing.SG.Lvc
open _root_.UnitaryShimuraModels.Lvc hiding Mid kernelEq_of_admissible exists_level_of_admissible den_one eta_eq eta_tors exists_twist mem_polarisationKernel_marking_iff₂ torsion_of_mem_polarisationKernel₂ iso_iff_mid kottwitzCondition_of_iso₃ admissible_of_level mid_rel nsmul_inv rel_mid sim_one t_pos
open AbS Cl
variable {k : Type} [Field k] [NumberField k] {D : Dat k} {i i' : Lev D} {M : ℕ} {hM : 0 < M} {K : Type} [Field K]
  [CharZero K] {s₀ : 𝓞 k →+* K} {δ : D.G}

def IsScaledRelationIsogeny (S : Sh i s₀) (S' : Sh i' s₀) (δ : D.G) (m : ℕ) {T : Type} [CommRing T] (s : K →+* T) (u : NaiveModuliObject₃ i' T)
    (v : NaiveModuliObject₃ i T) (φ : Hom u.X v.X) : Prop :=
  ∀ (Ω : Type) [Field Ω] [IsAlgClosed Ω] [CharZero Ω] (σ : T →+* Ω) (s₁ : K →+* Ω), s₁ = σ.comp s →
    ∀ (uΩ : NaiveModuliObject₃ i' Ω) (vΩ : NaiveModuliObject₃ i Ω) (g : uΩ.X.A ⟶ u.X.A)
    (g' : vΩ.X.A ⟶ v.X.A) (φΩ : Hom uΩ.X vΩ.X) (p q : InfiniteLevelPoint₃ D (s₁.comp s₀)) (θ : Hom p.X uΩ.X) (θ' : Hom q.X vΩ.X),
    S'.pt s₁ uΩ = spm σ ≫ S'.pt s u → S.pt s₁ vΩ = spm σ ≫ S.pt s v → IsLevelBaseChange σ u uΩ g → IsLevelBaseChange σ v vΩ g' →
    Hom.m φΩ ≫ g' = g ≫ Hom.m φ → Rel δ p q → IsLevelImageBy i' p uΩ θ → IsLevelImageBy i q vΩ θ' →
    ∀ y, Hom.app φΩ _ (Hom.app θ _ (p.μ.η (δ • y))) = Hom.app θ' _ (q.μ.η (m • y))

structure HeckeIsogenyCoverData (S : Sh i s₀) (S' : Sh i' s₀) (δ : D.G) (a : S'.X ⟶ S.X) (M : ℕ) (hM : 0 < M) : Type 1 where
  tl : HeckeIsogenyHypotheses₂
  hs₀ : Function.Injective s₀
  hK : ∀ b ∈ i'.K, δ⁻¹ * b * δ ∈ i.K
  ha : IsHeckeMap₃ S' S δ a
  S₁ : Sh (i'.full M hM) s₀
  π : S₁.X ⟶ S'.X
  hπ : IsHeckeMap₃ S₁ S' 1 π
  fin : IsFinite π
  et : Etale π
  sur : Surjective π
  d₁ : Cst (1 : D.G) i' M
  d₁m : d₁.m = 1
  d₂ : Cst δ i M

variable {S : Sh i s₀} {S' : Sh i' s₀} {a : S'.X ⟶ S.X}
theorem HeckeIsogenyCoverData.hb (X : HeckeIsogenyCoverData S S' δ a M hM) : IsHeckeMap₃ X.S₁ S δ (X.π ≫ a) := by
  have := Hk.comp X.hs₀ X.tl.en X.tl.ac X.tl.rc X.hπ X.ha
  rwa [one_mul] at this

variable {Ω : Type} [Field Ω]
theorem isLevelImageBy_of_iso₂ {s : 𝓞 k →+* Ω} {p : InfiniteLevelPoint₃ D s} {u u' : NaiveModuliObject₃ i Ω} {θ : Hom p.X u.X} (h : IsLevelImageBy i p u θ) (e : u.Iso u') :
    ∃ θ', IsLevelImageBy i p u' θ' := by
  obtain ⟨ι, hι, l, q, a1, a2⟩ := e
  obtain ⟨hθ, hl, hp, h1, h2⟩ := h
  have hL : Inv u.u.pol := u.u.pol_isInvertible
  have hL' : Inv u'.u.pol := u'.u.pol_isInvertible
  refine ⟨Hom.comp ι θ, by simp only [Hom.comp_m]; infer_instance, HeckeRelationCalculus.oLinear_comp hl l,
    (lIso_pb_iff_pbc_cl_eq hL' (invertible_tensorPower p.inv _)).2 ?_, fun j => ?_, fun j => ?_⟩
  · rw [Hom.comp_m, ← (lIso_pb_iff_pbc_cl_eq hL (invertible_tensorPower p.inv _)).1 hp, ← (lIso_pb_iff_pbc_cl_eq hL' hL).1 q, picPullback_comp]
  · rw [Hom.comp_m, ← Category.assoc, h1]; exact (Category.assoc _ _ _).trans (congrArg _ (a1 j))
  · rw [Hom.comp_m, ← Category.assoc, h2]; exact (Category.assoc _ _ _).trans (congrArg _ (a2 j))

theorem tors_ext (rg : Rigid) [IsAlgClosed Ω] [CharZero Ω] {g g' : ℕ} {X : AbS Ω g} {Y : AbS Ω g'} {Φ Φ' : Hom X Y}
    (H : ∀ (x : X.P Ω) (n : ℕ), 0 < n → n • x = 0 → Hom.app Φ _ x = Hom.app Φ' _ x) : Φ = Φ' :=
  sub_eq_zero.1 (rg.2.1 Ω g g' X Y (Φ - Φ') 2 Nat.prime_two ((Nat.cast_ne_zero (R := Ω)).2 two_ne_zero) fun n x hx => by
    rw [HeckeRelationCalculus.app_sub, H x _ (by positivity) hx, sub_self])

theorem rel_uniq (tl : HeckeIsogenyHypotheses₂) [IsAlgClosed Ω] [CharZero Ω] {s : 𝓞 k →+* Ω} {p : InfiniteLevelPoint₃ D s} {u : NaiveModuliObject₃ i Ω} {g : ℕ}
    {Y : AbS Ω g} {θ : Hom p.X u.X} (h : IsLevelImageBy i p u θ) (δ : D.G) {Φ Φ' : Hom u.X Y}
    (H : ∀ y, Hom.app Φ _ (Hom.app θ _ (p.μ.η (δ • y))) = Hom.app Φ' _ (Hom.app θ _ (p.μ.η (δ • y)))) : Φ = Φ' := by
  refine tors_ext tl.rg fun x n hn hx => ?_
  have := h.1
  obtain ⟨χ, hχ⟩ := ex_inv tl.fac θ
  have k1 : ∀ {Z : SmallScheme₄} (t : Z ⟶ Sp Ω) x, Hom.app θ t (Hom.app χ t x) = x := fun t x => Subtype.ext (by simp [hχ])
  obtain ⟨y, hy⟩ := p.μ.surj (Hom.app χ _ x) n hn (by rw [← map_nsmul, hx, map_zero])
  have := H (δ⁻¹ • y)
  rwa [smul_inv_smul, hy, k1] at this

variable [IsAlgClosed Ω] [CharZero Ω]
theorem HeckeIsogenyCoverData.ex3 (X : HeckeIsogenyCoverData S S' δ a M hM) (x : Sp Ω ⟶ X.S₁.X) (s : K →+* Ω) {w : NaiveModuliObject₃ (i'.full M hM) Ω} {u : NaiveModuliObject₃ i' Ω}
    {v : NaiveModuliObject₃ i Ω} (hw : x ≫ X.S₁.c = X.S₁.pt s w) (hu : x ≫ X.π ≫ S'.c = S'.pt s u)
    (hv : x ≫ X.π ≫ a ≫ S.c = S.pt s v) :
    ∃ (p q : InfiniteLevelPoint₃ D (s.comp s₀)) (t : Hom p.X w.X) (θ : Hom p.X u.X) (κ : Hom q.X v.X), Rel δ p q ∧ IsLevelImageBy _ p w t ∧
      IsLevelImageBy i' p u θ ∧ IsLevelImageBy i q v κ := by
  have tl := X.tl
  have R := tl.rc k D Ω (s.comp s₀)
  obtain ⟨p, hp⟩ := ((tl.lc k D Ω _ _ (Hk.isUnit_discriminant₅ X.hs₀ s)).1 w).1 ((X.S₁.adm s w s.injective).1 ⟨x, hw⟩)
  obtain ⟨u₀, hu₀⟩ := tl.en k D Ω _ i' p
  have e₁ := X.hπ.2 Ω s p p w u₀ x (R.1 p) hp hu₀ hw
  have I₁ : u₀.Iso u := (S'.pt_iff s u₀ u).1 (by rw [← e₁, ← hu])
  obtain ⟨q, hr⟩ := tl.ac k D Ω _ p δ (Hk.isUnit_discriminant₅ X.hs₀ s)
  obtain ⟨v₀, hv₀⟩ := tl.en k D Ω _ i q
  have e₂ := X.hb.2 Ω s p q w v₀ x hr hp hv₀ hw
  have I₂ : v₀.Iso v := (S.pt_iff s v₀ v).1 (by rw [← e₂, ← hv]; simp only [Category.assoc])
  obtain ⟨t, ht⟩ := hp
  obtain ⟨θ₀, hθ₀⟩ := hu₀
  obtain ⟨κ₀, hκ₀⟩ := hv₀
  obtain ⟨θ, hθ⟩ := isLevelImageBy_of_iso₂ hθ₀ I₁
  obtain ⟨κ, hκ⟩ := isLevelImageBy_of_iso₂ hκ₀ I₂
  exact ⟨p, q, t, θ, κ, hr, ht, hθ, hκ⟩

theorem HeckeIsogenyCoverData.ex2 (X : HeckeIsogenyCoverData S S' δ a M hM) (x : Sp Ω ⟶ S'.X) (s : K →+* Ω) {u : NaiveModuliObject₃ i' Ω} {v : NaiveModuliObject₃ i Ω}
    (hu : x ≫ S'.c = S'.pt s u) (hv : x ≫ a ≫ S.c = S.pt s v) :
    ∃ (p q : InfiniteLevelPoint₃ D (s.comp s₀)) (θ : Hom p.X u.X) (κ : Hom q.X v.X), Rel δ p q ∧ IsLevelImageBy i' p u θ ∧ IsLevelImageBy i q v κ := by
  have := X.fin
  have := X.sur
  obtain ⟨x', rfl⟩ := lift_pt X.π x
  have hs : x' ≫ X.S₁.f = spm s := by
    rw [← X.hπ.1, ← Category.assoc, Sh.f, ← Category.assoc, hu, S'.pt_over]
  obtain ⟨w, hw⟩ := X.S₁.pt_surj s (x' ≫ X.S₁.c) (by rw [Category.assoc]; exact hs)
  obtain ⟨p, q, -, θ, κ, r, -, h₁, h₂⟩ := X.ex3 x' s hw.symm (by simpa only [Category.assoc] using hu)
    (by simpa only [Category.assoc] using hv)
  exact ⟨p, q, θ, κ, r, h₁, h₂⟩

theorem HeckeIsogenyCoverData.exists_scaledRelationIsogeny_of_reduced_noetherian (X : HeckeIsogenyCoverData S S' δ a M hM) {A : Type} [CommRing A] [IsNoetherianRing A] [IsReduced A] (z : Sp A ⟶ X.S₁.X)
    (s : K →+* A) (u : NaiveModuliObject₃ i' A) (v : NaiveModuliObject₃ i A) (hu : z ≫ X.π ≫ S'.c = S'.pt s u)
    (hv : z ≫ X.π ≫ a ≫ S.c = S.pt s v) :
    ∃ (φ : Hom u.X v.X) (ψ : Hom v.X u.X), IsOrderLinearHom u.ι v.ι φ ∧ QI (M * M) φ ψ ∧ IsScaledRelationIsogeny S S' δ (M * X.d₂.m) s u v φ := by
  have tl := X.tl
  have hz : z ≫ X.S₁.f = spm s := by
    rw [← X.hπ.1, Sh.f, ← Category.assoc, ← Category.assoc, Category.assoc z, hu, S'.pt_over]
  obtain ⟨w, hw⟩ := X.S₁.pt_surj s (z ≫ X.S₁.c) (by rw [Category.assoc]; exact hz)
  obtain ⟨Φ₁, C₁⟩ := spread tl X.hs₀ X.hπ X.d₁ z s w u hw.symm hu
  obtain ⟨Φ₂, C₂⟩ := spread tl X.hs₀ X.hb X.d₂ z s w v hw.symm (by simpa only [Category.assoc] using hv)
  obtain ⟨Ψ₁, q₁⟩ := C₁.qi
  obtain ⟨Ψ₂, q₂⟩ := C₂.qi
  obtain ⟨i1, i2⟩ := tl.isog A _ _ _ _ _ _ hM (isQuasiInverse_iff.1 q₁)
  have q₁' : QI M Ψ₁ Φ₁ := isQuasiInverse_iff.2 i2
  have q₁₁ : QI M Φ₁ Ψ₁ := q₁
  have q₂₂ : QI M Φ₂ Ψ₂ := q₂
  have e0 : ∀ {Z : SmallScheme₄} (t : Z ⟶ Sp A) x, Hom.app Φ₂ t (Hom.app Ψ₁ t (Hom.app Φ₁ t x)) = M • Hom.app Φ₂ t x :=
    fun t x => by rw [q₁₁, map_nsmul]
  refine ⟨Hom.comp Φ₂ Ψ₁, Hom.comp Φ₁ Ψ₂, fun b => ?_, fun Z t x => ?_, ?_⟩
  · refine (tl.fac A _ _ _ _ _ _ Φ₁ (Hom.comp (Hom.comp (Hom.comp Φ₂ Ψ₁) (End.h (u.ι b))) Φ₁) i1
      fun _ _ _ x hx => by rw [Hom.comp_app, hx, map_zero]).unique rfl (hom_ext_pts fun Z t x => ?_)
    have l₁ := congrArg (fun f => Hom.app f t x) (C₁.lin b)
    have l₂ := congrArg (fun f => Hom.app f t x) (C₂.lin b)
    simp only [Hom.comp_app] at l₁ l₂ ⊢
    rw [← l₁, e0, e0, l₂, map_nsmul]
  · simp only [Hom.comp_app]
    rw [q₂₂, map_nsmul, q₁', mul_smul]
  · rintro Ω _ _ _ σ _ rfl uΩ vΩ g g' φΩ p q θ θ' pu pv hl hl' e r hp hq y
    obtain ⟨wΩ, aw, haw⟩ := (tl.ob k D A Ω σ).1 _ w
    have hxw : (spm σ ≫ z) ≫ X.S₁.c = X.S₁.pt (σ.comp s) wΩ := by
      rw [X.S₁.pt_bc s σ w wΩ aw haw, hw, Category.assoc]
    obtain ⟨p₀, q₀, t₀, θ₀, κ₀, r₀, ht₀, hθ₀, hκ₀⟩ := X.ex3 (spm σ ≫ z) (σ.comp s) hxw
      (by rw [pu, ← hu, Category.assoc]) (by rw [pv, ← hv, Category.assoc])
    have R := tl.rc k D Ω (((σ.comp s)).comp s₀)
    obtain ⟨β₁, hβ₁⟩ := tl.bcH _ _ _ _ _ _ _ _ _ _ _ haw.1 hl.bc
    obtain ⟨β₂, hβ₂⟩ := tl.bcH _ _ _ _ _ _ _ _ _ _ _ haw.1 hl'.bc
    have C₁Ω := C₁.down tl.bcH (.isLevelBaseChange_of_baseChange haw) hl (hβ₁ Φ₁).1
    have C₂Ω := C₂.down tl.bcH (.isLevelBaseChange_of_baseChange haw) hl' (hβ₂ Φ₂).1
    have f₁ := geo tl X.d₁ _ _ hxw C₁Ω (R.1 p₀) ht₀ hθ₀
    have f₂ := geo tl X.d₂ _ _ hxw C₂Ω r₀ ht₀ hκ₀
    have e1 : Hom.comp (Hom.comp Φ₂ Ψ₁) Φ₁ = M • Φ₂ := hom_ext_pts fun Z t x => by
      simp only [Hom.comp_app]; rw [e0, HeckeRelationCalculus.app_nsmul_hom]
    have eL : Hom.comp φΩ (β₁ Φ₁) = M • β₂ Φ₂ := by
      rw [← map_nsmul]
      refine (hβ₂ (M • Φ₂)).2 _ ?_
      rw [Hom.comp_m, Category.assoc, e, reassoc_of% (hβ₁ Φ₁).1, ← Hom.comp_m, e1]
    refine indep tl.fac tl.rc X.hK hθ₀ hp hκ₀ hq r₀ r φΩ (fun y => ?_) y
    have a1 := f₁ (δ • y)
    simp only [one_smul, X.d₁m] at a1
    rw [← a1, ← Hom.comp_app, eL, HeckeRelationCalculus.app_nsmul_hom, f₂, mul_smul]
    simp only [map_nsmul]
end MiddleDegreeVanishing.SG.IsogenyThroughLevelPoints
end
end
section
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian NumberField
noncomputable section
namespace MiddleDegreeVanishing.SG.IsogenyThroughLevelPoints
open _root_.UnitaryShimuraModels
open _root_.MiddleDegreeVanishing.SG.PELLevelCondition
open _root_.UnitaryShimuraModels.Hf hiding Cond Full IsLocalBaseChange Par Pn ExtraTorsionCombination Qc_tors cL cond_desc cond_of_rel eta_Qc ex_c full_of_adm full_of_sh g_nsmul nsmul_inv sec_app yv exists_sub_mem_lattice_of_nsmul_mem
open _root_.MiddleDegreeVanishing.SG.Lvc
open _root_.UnitaryShimuraModels.Lvc hiding Mid kernelEq_of_admissible exists_level_of_admissible den_one eta_eq eta_tors exists_twist mem_polarisationKernel_marking_iff₂ torsion_of_mem_polarisationKernel₂ iso_iff_mid kottwitzCondition_of_iso₃ admissible_of_level mid_rel nsmul_inv rel_mid sim_one t_pos
open AbS Cl
variable {k : Type} [Field k] [NumberField k] {D : Dat k} {i i' : Lev D} {M : ℕ} {hM : 0 < M} {K : Type} [Field K]
  [CharZero K] {s₀ : 𝓞 k →+* K} {δ : D.G}

variable {S : Sh i s₀} {S' : Sh i' s₀} {a : S'.X ⟶ S.X}

theorem past (ob : ObjectBaseChangeCompatibility) {T T' T'' : Type} [CommRing T] [CommRing T'] [CommRing T''] {ρ : T →+* T'} {ξ : T' →+* T''}
    {j : Lev D} {u : NaiveModuliObject₃ j T} {u' : NaiveModuliObject₃ j T'} {u'' : NaiveModuliObject₃ j T''} {g g₁} (h : IsLevelBaseChange (ξ.comp ρ) u u'' g)
    (h₁ : IsLevelBaseChange ρ u u' g₁) : ∃ b, IsLevelBaseChange ξ u' u'' b ∧ b ≫ g₁ = g := by
  obtain ⟨w, c, hc⟩ := (ob k D T' T'' ξ).1 _ u'
  obtain ⟨d, hd, e⟩ := h.exists_levelBaseChange_comp_eq (h₁.comp (.isLevelBaseChange_of_baseChange hc))
  exact ⟨d ≫ c, (IsLevelBaseChange.isLevelBaseChange_of_baseChange hc).comp hd, by rw [Category.assoc, e]⟩

theorem aff_pull {A : Type} [CommRing A] {Y X' : SmallScheme₄} (y : Sp A ⟶ Y) [IsOpenImmersion y] (π : X' ⟶ Y) [IsFinite π]
    [Etale π] [Surjective π] [IsReduced X'] [IsLocallyNoetherian X'] :
    ∃ (A' : Type) (_ : CommRing A') (_ : IsNoetherianRing A') (_ : _root_.IsReduced A') (ρ : A →+* A') (z : Sp A' ⟶ X'),
      z ≫ π = spm ρ ≫ y ∧ IsFinite (spm ρ) ∧ Etale (spm ρ) ∧ Surjective (spm ρ) := by
  let P := pullback y π
  have : IsFinite (pullback.fst y π) := MorphismProperty.pullback_fst _ _ inferInstance
  have : Surjective (pullback.fst y π) := MorphismProperty.pullback_fst _ _ inferInstance
  have : Etale (pullback.fst y π) := MorphismProperty.pullback_fst _ _ inferInstance
  have : IsAffine P := isAffine_of_isAffineHom (pullback.fst y π)
  let e : Sp Γ(P, ⊤) ≅ P := P.isoSpec.symm
  obtain ⟨ρ, hρ⟩ := exists_ringHom_spm_eq (e.hom ≫ pullback.fst y π)
  have : IsOpenImmersion (e.hom ≫ pullback.snd y π) := inferInstance
  have hn := noeth_of (e.hom ≫ pullback.snd y π)
  have : IsReduced (Sp Γ(P, ⊤)) := isReduced_of_isOpenImmersion (e.hom ≫ pullback.snd y π)
  refine ⟨Γ(P, ⊤), inferInstance, hn, (affine_isReduced_iff _).1 this, ρ, e.hom ≫ pullback.snd y π, ?_,
    by rw [hρ]; infer_instance, by rw [hρ]; infer_instance, by rw [hρ]; infer_instance⟩
  rw [hρ, Category.assoc, Category.assoc, pullback.condition]

theorem epi_baseChange_of_finite_etale_surjective {T T' : Type} [CommRing T] [CommRing T'] {ρ : T →+* T'} {g₀ : ℕ} {X : AbS T g₀} {X' : AbS T' g₀} {b}
    (h : IsBC ρ X X' b) [IsFinite (spm ρ)] [Etale (spm ρ)] [Surjective (spm ρ)] : Epi b := by
  have : IsFinite b := MorphismProperty.of_isPullback h.pb.flip inferInstance
  have : Etale b := MorphismProperty.of_isPullback h.pb.flip inferInstance
  have : Surjective b := MorphismProperty.of_isPullback h.pb.flip inferInstance
  exact Flat.epi_of_flat_of_surjective b

def HeckeIsogenyCoverData.IsogenyPairConditions₂ (X : HeckeIsogenyCoverData S S' δ a M hM) {T : Type} [CommRing T] (s : K →+* T) (u : NaiveModuliObject₃ i' T) (v : NaiveModuliObject₃ i T) (φ : Hom u.X v.X)
    (ψ : Hom v.X u.X) : Prop :=
  IsOrderLinearHom u.ι v.ι φ ∧ IsOrderLinearHom v.ι u.ι ψ ∧ Hom.comp ψ φ = (M * M) • Hom.id _ ∧ Hom.comp φ ψ = (M * M) • Hom.id _ ∧
    IsScaledRelationIsogeny S S' δ (M * X.d₂.m) s u v φ

theorem HeckeIsogenyCoverData.pkg (X : HeckeIsogenyCoverData S S' δ a M hM) {A : Type} [CommRing A] (y : Sp A ⟶ S'.X) [IsOpenImmersion y] (s : K →+* A)
    (u : NaiveModuliObject₃ i' A) (v : NaiveModuliObject₃ i A) (hu : y ≫ S'.c = S'.pt s u) (hv : y ≫ a ≫ S.c = S.pt s v) :
    ∃ (φ : Hom u.X v.X) (ψ : Hom v.X u.X), X.IsogenyPairConditions₂ s u v φ ψ := by
  have tl := X.tl
  have := X.fin
  have := X.et
  have := X.sur
  have := X.S₁.red
  have := S'.red
  have := (Hk.shimuraIntegralModel_finiteType_separated S').1
  have := (Hk.shimuraIntegralModel_finiteType_separated S').2
  have := (Hk.shimuraIntegralModel_finiteType_separated X.S₁).1
  have : IsLocallyNoetherian S'.X := _root_.UnitaryShimuraModels.HeckeMaps.noeth S'.f
  have : IsLocallyNoetherian X.S₁.X := _root_.UnitaryShimuraModels.HeckeMaps.noeth X.S₁.f
  have hnA := noeth_of y
  have : IsReduced (Sp A) := isReduced_of_isOpenImmersion y
  have hrA : _root_.IsReduced A := (affine_isReduced_iff _).1 this
  obtain ⟨A', _, _, _, ρ, z, hz, _, _, _⟩ := aff_pull y X.π
  obtain ⟨u', gu, hu'⟩ := (tl.ob k D A A' ρ).1 _ u
  obtain ⟨v', gv, hv'⟩ := (tl.ob k D A A' ρ).1 _ v
  have pu := S'.pt_bc s ρ u u' gu hu'
  have pv := S.pt_bc s ρ v v' gv hv'
  obtain ⟨Φ', Ψ', hO, hQ, hF⟩ := X.exists_scaledRelationIsogeny_of_reduced_noetherian z (ρ.comp s) u' v'
    (by rw [reassoc_of% hz, hu, pu]) (by rw [reassoc_of% hz, hv, pv])
  obtain ⟨h⟩ := exists_homScheme u.X v.X _ u.u.pol_isInvertible u.u.pol_veryAmple _ v.u.pol_isInvertible
    v.u.pol_veryAmple
  obtain ⟨z₀, hz₀⟩ := h.r3 hu'.1 hv'.1 Φ'
  have hy : y ≫ S'.f = spm s := by rw [← Category.assoc, hu, S'.pt_over]
  have : LocallyOfFiniteType (spm s) := by rw [← hy]; infer_instance
  have := h.lft
  have := h.sep
  have : IsReduced (Sp A') := inferInstance
  have hsep : IsSeparated (h.π ≫ spm s) := inferInstance
  let Ω := AlgebraicClosure K
  have : CharZero Ω := charZero_of_injective_algebraMap (algebraMap K Ω).injective
  obtain ⟨b, hb⟩ := tl.ds K Ω (algebraMap K Ω) (Sp A') (Sp A) h.H (spm (ρ.comp s)) (spm s) (h.π ≫ spm s) (spm ρ) z₀
    (specMap_comp_eq₁₃ _ _).symm (by rw [reassoc_of% (h.ovr hz₀), specMap_comp_eq₁₃]) hsep (by
      intro x₁ x₂ _ h12
      obtain ⟨ξ₁, rfl⟩ := exists_ringHom_spm_eq x₁
      obtain ⟨ξ₂, rfl⟩ := exists_ringHom_spm_eq x₂
      have eξ : ξ₂.comp ρ = ξ₁.comp ρ := specMap_injective₇ (by rw [specMap_comp_eq₁₃, specMap_comp_eq₁₃, h12])
      obtain ⟨uΩ, g, hg⟩ := (tl.ob k D A Ω (ξ₁.comp ρ)).1 _ u
      obtain ⟨vΩ, g', hg'⟩ := (tl.ob k D A Ω (ξ₁.comp ρ)).1 _ v
      have qu := S'.pt_bc s _ u uΩ g hg
      have qv := S.pt_bc s _ v vΩ g' hg'
      obtain ⟨p, q, θ, κ, r, hp, hq⟩ := X.ex2 (spm (ξ₁.comp ρ) ≫ y) ((ξ₁.comp ρ).comp s)
        (by rw [qu, Category.assoc, hu]) (by rw [qv, Category.assoc, hv])
      have side : ∀ ξ : A' →+* Ω, ξ.comp ρ = ξ₁.comp ρ → ∃ Φr : Hom uΩ.X vΩ.X,
          h.Rep (ξ₁.comp ρ) (spm ξ ≫ z₀) g g' Φr ∧
          ∀ y, Hom.app Φr _ (Hom.app θ _ (p.μ.η (δ • y))) = Hom.app κ _ (q.μ.η ((M * X.d₂.m) • y)) := by
        intro ξ e
        obtain ⟨b₁, hb₁, e₁⟩ := past tl.ob (e ▸ IsLevelBaseChange.isLevelBaseChange_of_baseChange hg : IsLevelBaseChange (ξ.comp ρ) u uΩ g) (.isLevelBaseChange_of_baseChange hu')
        obtain ⟨b₂, hb₂, e₂⟩ := past tl.ob (e ▸ IsLevelBaseChange.isLevelBaseChange_of_baseChange hg' : IsLevelBaseChange (ξ.comp ρ) v vΩ g') (.isLevelBaseChange_of_baseChange hv')
        obtain ⟨β, hβ⟩ := tl.bcH _ _ _ _ _ _ _ _ _ _ _ hb₁.bc hb₂.bc
        refine ⟨β Φ', ?_, hF Ω ξ _ (by rw [← RingHom.comp_assoc, e]) uΩ vΩ b₁ b₂ _ p q θ κ ?_ ?_ hb₁ hb₂ (hβ Φ').1 r hp hq⟩
        · have := h.r5 hu'.1 hb₁.bc (hβ Φ').1 hz₀
          rwa [e₁, e₂, e] at this
        · rw [qu, pu, ← e, specMap_comp_eq₁₃, Category.assoc]
        · rw [qv, pv, ← e, specMap_comp_eq₁₃, Category.assoc]
      obtain ⟨Φa, ra, fa⟩ := side ξ₁ rfl
      obtain ⟨Φb, rb, fb⟩ := side ξ₂ eξ
      exact (h.r4 hg.1 hg'.1 ra rb).2 (rel_uniq tl hp δ fun y => by rw [fa, fb]))
  have : Epi (spm ρ) := Flat.epi_of_flat_of_surjective _
  have hs : b ≫ h.π = spm (RingHom.id A) := by
    rw [specMap_ringHom_id₅, ← cancel_epi (spm ρ), ← Category.assoc, hb, h.ovr hz₀, Category.comp_id]
  obtain ⟨φ, hφ⟩ := h.r2 (isBaseChange_refl _) (isBaseChange_refl _) b hs
  obtain ⟨β, hβ⟩ := tl.bcH _ _ _ _ _ _ _ _ _ _ _ hu'.1 hv'.1
  have eΦ : β φ = Φ' := by
    have := h.r5 (isBaseChange_refl _) hu'.1 (hβ φ).1 hφ
    rw [hb, Category.comp_id, Category.comp_id] at this
    exact (h.r4 hu'.1 hv'.1 this hz₀).1 rfl
  have ebc : Hom.m Φ' ≫ gv = gu ≫ Hom.m φ := eΦ ▸ (hβ φ).1
  have := epi_baseChange_of_finite_etale_surjective hu'.1
  have hOφ : IsOrderLinearHom u.ι v.ι φ := fun c => by
    have l' := congrArg Hom.m (hO c)
    have hul := (IsLevelBaseChange.isLevelBaseChange_of_baseChange hu').lin c
    have hvl := (IsLevelBaseChange.isLevelBaseChange_of_baseChange hv').lin c
    simp only [Hom.comp_m] at l' ⊢
    refine Hom.ext' ?_
    simp only [Hom.comp_m]
    rw [← cancel_epi gu, ← reassoc_of% hul, ← ebc, ← reassoc_of% ebc, ← hvl, reassoc_of% l']
  obtain ⟨ι, _, Ωf, _, _, φf, hφf⟩ := gen_fam A
  obtain ⟨h'⟩ := exists_homScheme v.X u.X _ v.u.pol_isInvertible v.u.pol_veryAmple _ u.u.pol_isInvertible
    u.u.pol_veryAmple
  obtain ⟨ψ, hψ⟩ := exists_QI_of_baseChange tl.bcE tl.bcH tl.isog tl.fac φ h' (M * M) (Nat.mul_pos hM hM) ι Ωf φf hφf fun c => by
    obtain ⟨x', hx'⟩ := lift_pt (spm ρ) (spm (φf c))
    obtain ⟨ξ, rfl⟩ := exists_ringHom_spm_eq x'
    have e : ξ.comp ρ = φf c := specMap_injective₇ (by rw [specMap_comp_eq₁₃, hx'])
    obtain ⟨uc, ac, hac⟩ := (tl.ob k D A' (Ωf c) ξ).1 _ u'
    obtain ⟨vc, bc, hbc⟩ := (tl.ob k D A' (Ωf c) ξ).1 _ v'
    obtain ⟨β₁, hβ₁⟩ := tl.bcH _ _ _ _ _ _ _ _ _ _ _ hac.1 hbc.1
    obtain ⟨β₂, hβ₂⟩ := tl.bcH _ _ _ _ _ _ _ _ _ _ _ hbc.1 hac.1
    exact ⟨uc.X, vc.X, ac ≫ gu, bc ≫ gv, β₁ Φ', β₂ Ψ', e ▸ AbelianSchemeRigidity.IsBC.comp' hu'.1 hac.1,
      e ▸ AbelianSchemeRigidity.IsBC.comp' hv'.1 hbc.1, by rw [reassoc_of% (hβ₁ Φ').1, ebc, Category.assoc],
      QI.down hac.1 hbc.1 (hβ₁ Φ').1 (hβ₂ Ψ').1 hQ⟩
  obtain ⟨i1, i2⟩ := tl.isog A _ _ _ φ ψ _ (Nat.mul_pos hM hM) (isQuasiInverse_iff.1 hψ)
  refine ⟨φ, ψ, hOφ, fun c => ?_, isQuasiInverse_iff.1 hψ, i2, ?_⟩
  · refine (tl.fac A _ _ _ _ _ _ φ (Hom.comp (Hom.comp ψ (End.h (v.ι c))) φ) i1
      fun _ _ _ x hx => by rw [Hom.comp_app, hx, map_zero]).unique rfl (hom_ext_pts fun Z t x => ?_)
    have l₁ := congrArg (fun f => Hom.app f t x) (hOφ c)
    simp only [Hom.comp_app] at l₁ ⊢
    rw [hψ, ← l₁, hψ, map_nsmul]
  · rintro Ω' _ _ _ σ _ rfl uΩ vΩ g g' φΩ p q θ θ' qu qv hl hl' e r hp hq y
    obtain ⟨x', hx'⟩ := lift_pt (spm ρ) (spm σ)
    obtain ⟨ξ, rfl⟩ := exists_ringHom_spm_eq x'
    obtain rfl : ξ.comp ρ = σ := specMap_injective₇ (by rw [specMap_comp_eq₁₃, hx'])
    obtain ⟨b₁, hb₁, e₁⟩ := past tl.ob hl (.isLevelBaseChange_of_baseChange hu')
    obtain ⟨b₂, hb₂, e₂⟩ := past tl.ob hl' (.isLevelBaseChange_of_baseChange hv')
    refine hF Ω' ξ _ rfl uΩ vΩ b₁ b₂ φΩ p q θ θ' ?_ ?_ hb₁ hb₂ ?_ r hp hq y
    · exact qu.trans (by rw [pu, specMap_comp_eq₁₃, Category.assoc])
    · exact qv.trans (by rw [pv, specMap_comp_eq₁₃, Category.assoc])
    · refine hv'.1.pb.hom_ext ?_ ?_
      · rw [Category.assoc, e₂, e, Category.assoc, ebc, reassoc_of% e₁]
      · rw [Category.assoc, Category.assoc, hb₂.bc.pb.w, Hom.over, hb₁.bc.pb.w, ← Category.assoc, Hom.over]
end MiddleDegreeVanishing.SG.IsogenyThroughLevelPoints
end
end
section
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian NumberField
noncomputable section
namespace MiddleDegreeVanishing.SG.IsogenyThroughLevelPoints
open _root_.UnitaryShimuraModels
open _root_.MiddleDegreeVanishing.SG.PELLevelCondition
open _root_.UnitaryShimuraModels.Hf hiding Cond Full IsLocalBaseChange Par Pn ExtraTorsionCombination Qc_tors cL cond_desc cond_of_rel eta_Qc ex_c full_of_adm full_of_sh g_nsmul nsmul_inv sec_app yv exists_sub_mem_lattice_of_nsmul_mem
open _root_.MiddleDegreeVanishing.SG.Lvc
open _root_.UnitaryShimuraModels.Lvc hiding Mid kernelEq_of_admissible exists_level_of_admissible den_one eta_eq eta_tors exists_twist mem_polarisationKernel_marking_iff₂ torsion_of_mem_polarisationKernel₂ iso_iff_mid kottwitzCondition_of_iso₃ admissible_of_level mid_rel nsmul_inv rel_mid sim_one t_pos
open AbS Cl
variable {k : Type} [Field k] [NumberField k] {D : Dat k} {i i' : Lev D} {M : ℕ} {hM : 0 < M} {K : Type} [Field K]
  [CharZero K] {s₀ : 𝓞 k →+* K} {δ : D.G}

variable {S : Sh i s₀} {S' : Sh i' s₀} {a : S'.X ⟶ S.X}
variable {T T' : Type} [CommRing T] [CommRing T'] {τ : T →+* T'}

open _root_.MiddleDegreeVanishing.SG.Md in
theorem naiveBaseChange_of_baseChange₂ {j : Lev D} {u : NaiveModuliObject₃ j T} {u' : NaiveModuliObject₃ j T'} {b} (h : u.IsNaiveObjectBaseChange₃ τ u' b) : IsNaiveBaseChangeMorphism τ u u' b :=
  ⟨⟨h.1, _root_.UnitaryShimuraModels.Md.PolarisedLocalBaseChange.picClass_sub_mem_of_pullback_iso h.2.2.1, h.2.2.2.1⟩, h.2.1, h.2.2.2.2⟩
open _root_.MiddleDegreeVanishing.SG.Md in
theorem levelBaseChange_of_naiveBaseChange₂ {j : Lev D} {u : NaiveModuliObject₃ j T} {u' : NaiveModuliObject₃ j T'} {b} (h : IsNaiveBaseChangeMorphism τ u u' b) : IsLevelBaseChange τ u u' b :=
  ⟨h.b.bc, h.ι, fun _ _ _ e y z => Obj.pairing_baseChange h.b.bc _ _
    ((locIso_iff u'.u.f (invertible_pullback _ u.u.pol_isInvertible) u'.u.pol_isInvertible).2 h.b.li) e y z, h.b.P, h.Q⟩
open _root_.MiddleDegreeVanishing.SG.Md in
theorem exists_naiveBaseChange_of_pt_eq₂ (ob : ObjectBaseChangeCompatibility) {j : Lev D} {R : Type} [CommRing R] (S : Mod j R) (s : R →+* T) (u : NaiveModuliObject₃ j T)
    (u' : NaiveModuliObject₃ j T') (h : S.pt (τ.comp s) u' = spm τ ≫ S.pt s u) : ∃ b, IsNaiveBaseChangeMorphism τ u u' b := by
  obtain ⟨v, c, hc⟩ := (ob k D T T' τ).1 j u
  obtain ⟨θ, hθ⟩ := IsNaiveBaseChangeMorphism.iso_iff.1 ((S.pt_iff _ u' v).1 (h.trans (S.pt_bc s τ u v c hc).symm))
  exact ⟨_, (naiveBaseChange_of_baseChange₂ hc).comp hθ (RingHom.id_comp _)⟩
open _root_.MiddleDegreeVanishing.SG.Md in
theorem exists_naiveBaseChange_factor {T'' : Type} [CommRing T''] {ρ : T →+* T'} {ξ : T' →+* T''} {j : Lev D} {u : NaiveModuliObject₃ j T} {u' : NaiveModuliObject₃ j T'}
    {u'' : NaiveModuliObject₃ j T''} {g g₁} (h : IsNaiveBaseChangeMorphism (ξ.comp ρ) u u'' g) (h₁ : IsNaiveBaseChangeMorphism ρ u u' g₁) : ∃ b, IsNaiveBaseChangeMorphism ξ u' u'' b ∧ b ≫ g₁ = g := by
  obtain ⟨b, e, hb⟩ := h₁.b.cancel (ψ := ξ) h.b rfl
  have pb := h₁.b.bc.pb
  refine ⟨b, ⟨hb, fun c => pb.hom_ext ?_ ?_, fun t => pb.hom_ext ?_ ?_⟩, e⟩
  · rw [Category.assoc, e, Category.assoc, h₁.ι, reassoc_of% e, h.ι]
  · have w := hb.bc.pb.w
    change (Hom.m (End.h _) ≫ b) ≫ _ = (b ≫ Hom.m (End.h _)) ≫ _
    rw [Category.assoc, Category.assoc, Hom.over, w, ← Category.assoc, Hom.over]
  · rw [Category.assoc, e, h.Q, Category.assoc, h₁.Q, Cl.specMap_comp_eq₁₃, Category.assoc]
  · have w := hb.bc.pb.w
    rw [Category.assoc, Category.assoc, w, ← Category.assoc, (u''.Q t).2, (u'.Q t).2]
    simp

theorem baseChange_hom_unique₄ (bcH : HomBaseChange) {g₁ g₂ : ℕ} {X : AbS T g₁} {Y : AbS T g₂} {X' : AbS T' g₁} {Y' : AbS T' g₂} {a b}
    (hX : IsBC τ X X' a) (hY : IsBC τ Y Y' b) {Φ : Hom X Y} {Φ₁ Φ₂ : Hom X' Y'} (h₁ : Hom.m Φ₁ ≫ b = a ≫ Hom.m Φ)
    (h₂ : Hom.m Φ₂ ≫ b = a ≫ Hom.m Φ) : Φ₁ = Φ₂ := by
  obtain ⟨β, hβ⟩ := bcH _ _ _ _ _ _ _ _ _ _ _ hX hY
  exact ((hβ Φ).2 _ h₁).trans ((hβ Φ).2 _ h₂).symm

theorem IsScaledRelationIsogeny.down {m : ℕ} {s : K →+* T} {u : NaiveModuliObject₃ i' T} {v : NaiveModuliObject₃ i T} {φ : Hom u.X v.X} (H : IsScaledRelationIsogeny S S' δ m s u v φ)
    {u' : NaiveModuliObject₃ i' T'} {v' : NaiveModuliObject₃ i T'} {b c} {φ' : Hom u'.X v'.X} (hu : IsLevelBaseChange τ u u' b) (hv : IsLevelBaseChange τ v v' c)
    (pu : S'.pt (τ.comp s) u' = spm τ ≫ S'.pt s u) (pv : S.pt (τ.comp s) v' = spm τ ≫ S.pt s v)
    (e : Hom.m φ' ≫ c = b ≫ Hom.m φ) : IsScaledRelationIsogeny S S' δ m (τ.comp s) u' v' φ' := by
  rintro Ω _ _ _ σ _ rfl uΩ vΩ g g' φΩ p q θ θ' qu qv hl hl' e'
  exact H Ω (σ.comp τ) _ rfl uΩ vΩ (g ≫ b) (g' ≫ c) φΩ p q θ θ' (qu.trans (by rw [pu, specMap_comp_eq₁₃, Category.assoc]))
    (qv.trans (by rw [pv, specMap_comp_eq₁₃, Category.assoc])) (hu.comp hl) (hv.comp hl')
    (by rw [← Category.assoc, e', Category.assoc, e, Category.assoc])

theorem HeckeIsogenyCoverData.IsogenyPairConditions₂.down (X : HeckeIsogenyCoverData S S' δ a M hM) {s : K →+* T} {u : NaiveModuliObject₃ i' T} {v : NaiveModuliObject₃ i T} {φ : Hom u.X v.X}
    {ψ : Hom v.X u.X} (H : X.IsogenyPairConditions₂ s u v φ ψ) {u' : NaiveModuliObject₃ i' T'} {v' : NaiveModuliObject₃ i T'} {b c} {φ' : Hom u'.X v'.X}
    {ψ' : Hom v'.X u'.X} (hu : IsLevelBaseChange τ u u' b) (hv : IsLevelBaseChange τ v v' c) (pu : S'.pt (τ.comp s) u' = spm τ ≫ S'.pt s u)
    (pv : S.pt (τ.comp s) v' = spm τ ≫ S.pt s v) (e : Hom.m φ' ≫ c = b ≫ Hom.m φ) (e' : Hom.m ψ' ≫ b = c ≫ Hom.m ψ) :
    X.IsogenyPairConditions₂ (τ.comp s) u' v' φ' ψ' := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := H
  have lin : ∀ {j j' : Lev D} {u : NaiveModuliObject₃ j T} {v : NaiveModuliObject₃ j' T} {u' : NaiveModuliObject₃ j T'} {v' : NaiveModuliObject₃ j' T'} {b c} {φ : Hom u.X v.X}
      {φ' : Hom u'.X v'.X}, IsLevelBaseChange τ u u' b → IsLevelBaseChange τ v v' c → Hom.m φ' ≫ c = b ≫ Hom.m φ → IsOrderLinearHom u.ι v.ι φ →
      IsOrderLinearHom u'.ι v'.ι φ' := fun {j j' u v u' v' b c φ φ'} h h' e H d => Hom.ext' (h'.bc.pb.hom_ext (by
    have := congrArg Hom.m (H d)
    simp only [Hom.comp_m, Category.assoc] at this ⊢
    rw [e, reassoc_of% (h.lin d), this, h'.lin, reassoc_of% e]) (by rw [Hom.over, Hom.over]))
  exact ⟨lin hu hv e h1, lin hv hu e' h2, isQuasiInverse_iff.1 (QI.down hu.bc hv.bc e e' (isQuasiInverse_iff.2 h3)),
    isQuasiInverse_iff.1 (QI.down hv.bc hu.bc e' e (isQuasiInverse_iff.2 h4)), h5.down hu hv pu pv e⟩

theorem HeckeIsogenyCoverData.isScaledRelationIsogeny_unique (X : HeckeIsogenyCoverData S S' δ a M hM) {m : ℕ} {B : Type} [CommRing B] [IsNoetherianRing B] [_root_.IsReduced B]
    (y : Sp B ⟶ S'.X) (s : K →+* B) {u : NaiveModuliObject₃ i' B} {v : NaiveModuliObject₃ i B} (hu : y ≫ S'.c = S'.pt s u)
    (hv : y ≫ a ≫ S.c = S.pt s v) {φ φ' : Hom u.X v.X} (H : IsScaledRelationIsogeny S S' δ m s u v φ) (H' : IsScaledRelationIsogeny S S' δ m s u v φ') :
    φ = φ' := by
  have tl := X.tl
  obtain ⟨ι, _, Ω, _, _, φf, hφf⟩ := gen_fam B
  refine hom_ext_fam Ω φf hφf fun c Z t' x => ?_
  have := cz ((φf c).comp s)
  obtain ⟨uc, ac, hac⟩ := (tl.ob k D B (Ω c) (φf c)).1 _ u
  obtain ⟨vc, bc, hbc⟩ := (tl.ob k D B (Ω c) (φf c)).1 _ v
  obtain ⟨β, hβ⟩ := tl.bcH _ _ _ _ _ _ _ _ _ _ _ hac.1 hbc.1
  have qu := S'.pt_bc s _ u uc ac hac
  have qv := S.pt_bc s _ v vc bc hbc
  obtain ⟨p, q, θ, κ, r, hp, hq⟩ := X.ex2 (spm (φf c) ≫ y) ((φf c).comp s)
    (by rw [qu, Category.assoc, hu]) (by rw [qv, Category.assoc, hv])
  have e : β φ = β φ' := rel_uniq tl hp δ fun y => by
    rw [H (Ω c) (φf c) _ rfl uc vc ac bc _ p q θ κ qu qv (.isLevelBaseChange_of_baseChange hac) (.isLevelBaseChange_of_baseChange hbc) (hβ φ).1 r hp hq,
      H' (Ω c) (φf c) _ rfl uc vc ac bc _ p q θ κ qu qv (.isLevelBaseChange_of_baseChange hac) (.isLevelBaseChange_of_baseChange hbc) (hβ φ').1 r hp hq]
  obtain ⟨x, rfl⟩ := Obj.exists_pu_eq hac.1 t' _ rfl x
  rw [← pushPoint_app hac.1 hbc.1 (hβ φ).1, ← pushPoint_app hac.1 hbc.1 (hβ φ').1, e]
end MiddleDegreeVanishing.SG.IsogenyThroughLevelPoints
end
end
section
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian NumberField
noncomputable section
namespace MiddleDegreeVanishing.SG.IsogenyThroughLevelPoints
open _root_.UnitaryShimuraModels
open _root_.MiddleDegreeVanishing.SG.PELLevelCondition
open _root_.UnitaryShimuraModels.Hf hiding Cond Full IsLocalBaseChange Par Pn ExtraTorsionCombination Qc_tors cL cond_desc cond_of_rel eta_Qc ex_c full_of_adm full_of_sh g_nsmul nsmul_inv sec_app yv exists_sub_mem_lattice_of_nsmul_mem
open _root_.MiddleDegreeVanishing.SG.Lvc
open _root_.UnitaryShimuraModels.Lvc hiding Mid kernelEq_of_admissible exists_level_of_admissible den_one eta_eq eta_tors exists_twist mem_polarisationKernel_marking_iff₂ torsion_of_mem_polarisationKernel₂ iso_iff_mid kottwitzCondition_of_iso₃ admissible_of_level mid_rel nsmul_inv rel_mid sim_one t_pos
open AbS Cl
variable {k : Type} [Field k] [NumberField k] {D : Dat k} {i i' : Lev D} {M : ℕ} {hM : 0 < M} {K : Type} [Field K]
  [CharZero K] {s₀ : 𝓞 k →+* K} {δ : D.G}
open _root_.MiddleDegreeVanishing.SG.Md
variable {S : Sh i s₀} {S' : Sh i' s₀} {a : S'.X ⟶ S.X}
variable {T T' : Type} [CommRing T] [CommRing T'] {τ : T →+* T'}

def HeckeIsogenyCoverData.Good (X : HeckeIsogenyCoverData S S' δ a M hM) {R : Type} [CommRing R] (w : Sp R ⟶ S'.X) (s : K →+* R) (u : NaiveModuliObject₃ i' R)
    (v : NaiveModuliObject₃ i R) (φ : Hom u.X v.X) (ψ : Hom v.X u.X) : Prop :=
  ∃ (A : Type) (_ : CommRing A) (y : Sp A ⟶ S'.X) (_ : IsOpenImmersion y) (r : A →+* R) (sA : K →+* A) (uA : NaiveModuliObject₃ i' A)
    (vA : NaiveModuliObject₃ i A) (φA : Hom uA.X vA.X) (ψA : Hom vA.X uA.X) (g₁ : u.X.A ⟶ uA.X.A) (g₂ : v.X.A ⟶ vA.X.A),
    spm r ≫ y = w ∧ r.comp sA = s ∧ y ≫ S'.c = S'.pt sA uA ∧ y ≫ a ≫ S.c = S.pt sA vA ∧ X.IsogenyPairConditions₂ sA uA vA φA ψA ∧
      IsNaiveBaseChangeMorphism r uA u g₁ ∧ IsNaiveBaseChangeMorphism r vA v g₂ ∧ Hom.m φ ≫ g₂ = g₁ ≫ Hom.m φA ∧ Hom.m ψ ≫ g₁ = g₂ ≫ Hom.m ψA

theorem HeckeIsogenyCoverData.good_ex (X : HeckeIsogenyCoverData S S' δ a M hM) {R : Type} [CommRing R] (w : Sp R ⟶ S'.X) (s : K →+* R) (u : NaiveModuliObject₃ i' R)
    (v : NaiveModuliObject₃ i R) (hu : w ≫ S'.c = S'.pt s u) (hv : w ≫ a ≫ S.c = S.pt s v) {A : Type} [CommRing A]
    (y : Sp A ⟶ S'.X) [IsOpenImmersion y] (r : A →+* R) (e : spm r ≫ y = w) : ∃ φ ψ, X.Good w s u v φ ψ := by
  have tl := X.tl
  obtain ⟨sA, hsA⟩ := exists_ringHom_spm_eq (y ≫ S'.f)
  obtain ⟨uA, huA⟩ := S'.pt_surj sA (y ≫ S'.c) (by rw [Category.assoc]; exact hsA.symm)
  obtain ⟨vA, hvA⟩ := S.pt_surj sA (y ≫ a ≫ S.c) (by
    rw [hsA, ← X.ha.1]; simp only [Sh.f, Category.assoc])
  obtain ⟨φA, ψA, P⟩ := X.pkg y sA uA vA huA.symm hvA.symm
  have es : r.comp sA = s := specMap_injective₇ (by
    rw [Cl.specMap_comp_eq₁₃, hsA, ← Category.assoc, e, Sh.f, ← Category.assoc, hu, S'.pt_over])
  obtain ⟨g₁, h₁⟩ := exists_naiveBaseChange_of_pt_eq₂ tl.ob S'.toMod sA uA u (τ := r) (by
    rw [es, ← hu, huA, ← e, Category.assoc])
  obtain ⟨g₂, h₂⟩ := exists_naiveBaseChange_of_pt_eq₂ tl.ob S.toMod sA vA v (τ := r) (by
    rw [es, ← hv, hvA, ← e]; simp only [Category.assoc])
  obtain ⟨β, hβ⟩ := tl.bcH _ _ _ _ _ _ _ _ _ _ _ h₁.b.bc h₂.b.bc
  obtain ⟨β', hβ'⟩ := tl.bcH _ _ _ _ _ _ _ _ _ _ _ h₂.b.bc h₁.b.bc
  exact ⟨β φA, β' ψA, A, _, y, inferInstance, r, sA, uA, vA, φA, ψA, g₁, g₂, e, es, huA.symm, hvA.symm, P, h₁, h₂,
    (hβ φA).1, (hβ' ψA).1⟩

theorem HeckeIsogenyCoverData.good_down (X : HeckeIsogenyCoverData S S' δ a M hM) {w : Sp T ⟶ S'.X} {s : K →+* T} {u : NaiveModuliObject₃ i' T} {v : NaiveModuliObject₃ i T}
    {φ : Hom u.X v.X} {ψ : Hom v.X u.X} (G : X.Good w s u v φ ψ) {u' : NaiveModuliObject₃ i' T'} {v' : NaiveModuliObject₃ i T'} {b c}
    {φ' : Hom u'.X v'.X} {ψ' : Hom v'.X u'.X} (hu : IsNaiveBaseChangeMorphism τ u u' b) (hv : IsNaiveBaseChangeMorphism τ v v' c) (e : Hom.m φ' ≫ c = b ≫ Hom.m φ)
    (e' : Hom.m ψ' ≫ b = c ≫ Hom.m ψ) : X.Good (spm τ ≫ w) (τ.comp s) u' v' φ' ψ' := by
  obtain ⟨A, _, y, _, r, sA, uA, vA, φA, ψA, g₁, g₂, e₀, es, h₁, h₂, P, l₁, l₂, b₁, b₂⟩ := G
  exact ⟨A, _, y, inferInstance, τ.comp r, sA, uA, vA, φA, ψA, b ≫ g₁, c ≫ g₂, by rw [Cl.specMap_comp_eq₁₃, Category.assoc, e₀],
    by rw [← es]; rfl, h₁, h₂, P, l₁.comp hu rfl, l₂.comp hv rfl, by rw [reassoc_of% e, b₁, Category.assoc],
    by rw [reassoc_of% e', b₂, Category.assoc]⟩

theorem hom_eq_of_baseChange_triangle₃ (bcH : HomBaseChange) {g₁ g₂ : ℕ} {A B : Type} [CommRing A] [CommRing B] {r : A →+* T}
    {X₁ : AbS A g₁} {Y₁ : AbS A g₂} {X : AbS T g₁} {Y : AbS T g₂} {XB : AbS B g₁} {YB : AbS B g₂} {b c cB dB d₁ d₂}
    (hX : IsBC r X₁ X b) (hY : IsBC r Y₁ Y c) (e₁ : d₁ ≫ cB = b) (e₂ : d₂ ≫ dB = c) {Φ₁ : Hom X₁ Y₁} {ΦB : Hom XB YB}
    {Φ Θ : Hom X Y} (h₁ : Hom.m Φ ≫ c = b ≫ Hom.m Φ₁) (h₂ : Hom.m ΦB ≫ dB = cB ≫ Hom.m Φ₁)
    (h₃ : Hom.m Θ ≫ d₂ = d₁ ≫ Hom.m ΦB) : Φ = Θ :=
  baseChange_hom_unique₄ bcH hX hY h₁ (by rw [← e₂, reassoc_of% h₃, h₂, reassoc_of% e₁])

theorem HeckeIsogenyCoverData.good_isogeny_pair_unique (X : HeckeIsogenyCoverData S S' δ a M hM) {R : Type} [CommRing R] {w : Sp R ⟶ S'.X} {s : K →+* R} {u : NaiveModuliObject₃ i' R}
    {v : NaiveModuliObject₃ i R} {φ φ' : Hom u.X v.X} {ψ ψ' : Hom v.X u.X} (G : X.Good w s u v φ ψ) (G' : X.Good w s u v φ' ψ') :
    φ = φ' ∧ ψ = ψ' := by
  have tl := X.tl
  obtain ⟨A₁, _, y₁, _, r₁, s₁, u₁, v₁, φ₁, ψ₁, g₁, g₂, e₁, es₁, hu₁, hv₁, P₁, l₁, l₂, b₁, b₂⟩ := G
  obtain ⟨A₂, _, y₂, _, r₂, s₂, u₂, v₂, φ₂, ψ₂, g₁', g₂', e₂, es₂, hu₂, hv₂, P₂, l₁', l₂', b₁', b₂'⟩ := G'
  have := S'.red
  have := (Hk.shimuraIntegralModel_finiteType_separated S').1
  have := (Hk.shimuraIntegralModel_finiteType_separated S').2
  have : IsLocallyNoetherian S'.X := _root_.UnitaryShimuraModels.HeckeMaps.noeth S'.f
  have f₁ : y₁ ≫ S'.f = spm s₁ := by rw [← Category.assoc, hu₁, S'.pt_over]
  have f₂ : y₂ ≫ S'.f = spm s₂ := by rw [← Category.assoc, hu₂, S'.pt_over]
  have : IsAffineHom (y₂ ≫ S'.f) := by rw [f₂]; infer_instance
  have : IsAffineHom y₂ := IsAffineHom.of_comp y₂ S'.f
  have : IsAffine (pullback y₁ y₂) := isAffine_of_isAffineHom (pullback.fst y₁ y₂)
  obtain ⟨B, _, ⟨e⟩⟩ := _root_.UnitaryShimuraModels.Md.aff_iso (pullback y₁ y₂)
  obtain ⟨ρ₁, hρ₁⟩ := exists_ringHom_spm_eq (e.hom ≫ pullback.fst _ _)
  obtain ⟨ρ₂, hρ₂⟩ := exists_ringHom_spm_eq (e.hom ≫ pullback.snd _ _)
  obtain ⟨κ, hκ⟩ := exists_ringHom_spm_eq (pullback.lift (spm r₁) (spm r₂) (e₁.trans e₂.symm) ≫ e.inv)
  have k₁ : κ.comp ρ₁ = r₁ := specMap_injective₇ (by rw [Cl.specMap_comp_eq₁₃, hκ, hρ₁]; simp; exact pullback.lift_fst _ _ _)
  have k₂ : κ.comp ρ₂ = r₂ := specMap_injective₇ (by rw [Cl.specMap_comp_eq₁₃, hκ, hρ₂]; simp; exact pullback.lift_snd _ _ _)
  have ey : spm ρ₁ ≫ y₁ = spm ρ₂ ≫ y₂ := by rw [hρ₁, hρ₂, Category.assoc, Category.assoc, pullback.condition]
  have : IsOpenImmersion (spm ρ₁ ≫ y₁) := by rw [hρ₁]; infer_instance
  have : IsNoetherianRing B := noeth_of (spm ρ₁ ≫ y₁)
  have : IsReduced (Sp B) := isReduced_of_isOpenImmersion (spm ρ₁ ≫ y₁)
  have : _root_.IsReduced B := (affine_isReduced_iff _).1 this
  have es : ρ₂.comp s₂ = ρ₁.comp s₁ := specMap_injective₇ (by
    rw [Cl.specMap_comp_eq₁₃, Cl.specMap_comp_eq₁₃, ← f₁, ← f₂, reassoc_of% ey])
  obtain ⟨uB, c₁, hc₁⟩ := (tl.ob k D A₁ B ρ₁).1 _ u₁
  obtain ⟨vB, d₁, hd₁⟩ := (tl.ob k D A₁ B ρ₁).1 _ v₁
  have pu₁ := S'.pt_bc s₁ ρ₁ u₁ uB c₁ hc₁
  have pv₁ := S.pt_bc s₁ ρ₁ v₁ vB d₁ hd₁
  have pu₂ : S'.pt (ρ₂.comp s₂) uB = spm ρ₂ ≫ S'.pt s₂ u₂ := by rw [es, pu₁, ← hu₁, ← hu₂, reassoc_of% ey]
  have pv₂ : S.pt (ρ₂.comp s₂) vB = spm ρ₂ ≫ S.pt s₂ v₂ := by rw [es, pv₁, ← hv₁, ← hv₂, reassoc_of% ey]
  obtain ⟨c₂, hc₂⟩ := exists_naiveBaseChange_of_pt_eq₂ tl.ob S'.toMod s₂ u₂ uB pu₂
  obtain ⟨d₂, hd₂⟩ := exists_naiveBaseChange_of_pt_eq₂ tl.ob S.toMod s₂ v₂ vB pv₂
  have Nc₁ := naiveBaseChange_of_baseChange₂ hc₁
  have Nd₁ := naiveBaseChange_of_baseChange₂ hd₁
  obtain ⟨β₁, hβ₁⟩ := tl.bcH _ _ _ _ _ _ _ _ _ _ _ Nc₁.b.bc Nd₁.b.bc
  obtain ⟨β₂, hβ₂⟩ := tl.bcH _ _ _ _ _ _ _ _ _ _ _ hc₂.b.bc hd₂.b.bc
  obtain ⟨γ₁, hγ₁⟩ := tl.bcH _ _ _ _ _ _ _ _ _ _ _ Nd₁.b.bc Nc₁.b.bc
  obtain ⟨γ₂, hγ₂⟩ := tl.bcH _ _ _ _ _ _ _ _ _ _ _ hd₂.b.bc hc₂.b.bc
  have Q₁ := HeckeIsogenyCoverData.IsogenyPairConditions₂.down X P₁ (levelBaseChange_of_naiveBaseChange₂ Nc₁) (levelBaseChange_of_naiveBaseChange₂ Nd₁) pu₁ pv₁ (hβ₁ φ₁).1 (hγ₁ ψ₁).1
  have Q₂ := HeckeIsogenyCoverData.IsogenyPairConditions₂.down X P₂ (levelBaseChange_of_naiveBaseChange₂ hc₂) (levelBaseChange_of_naiveBaseChange₂ hd₂) pu₂ pv₂ (hβ₂ φ₂).1 (hγ₂ ψ₂).1
  rw [es] at Q₂
  have hB₁ : (spm ρ₁ ≫ y₁) ≫ S'.c = S'.pt (ρ₁.comp s₁) uB := by rw [pu₁, ← hu₁, Category.assoc]
  have hB₂ : (spm ρ₁ ≫ y₁) ≫ a ≫ S.c = S.pt (ρ₁.comp s₁) vB := by rw [pv₁, ← hv₁, Category.assoc]
  have eφ : β₁ φ₁ = β₂ φ₂ := X.isScaledRelationIsogeny_unique _ _ hB₁ hB₂ Q₁.2.2.2.2 Q₂.2.2.2.2
  obtain ⟨i1, -⟩ := tl.isog B _ _ _ _ _ _ (Nat.mul_pos hM hM) Q₁.2.2.1
  have eψ : γ₁ ψ₁ = γ₂ ψ₂ := (tl.fac B _ _ _ _ _ _ (β₁ φ₁) (Hom.comp (γ₁ ψ₁) (β₁ φ₁)) i1
    fun _ _ _ x hx => by rw [Hom.comp_app, hx, map_zero]).unique rfl (by rw [eφ, Q₂.2.2.1, ← Q₁.2.2.1, eφ])
  obtain ⟨t₁, et₁, ht₁⟩ := Nc₁.b.cancel (ψ := κ) l₁.b k₁
  obtain ⟨t₂, et₂, ht₂⟩ := hc₂.b.cancel (ψ := κ) l₁'.b k₂
  obtain ⟨t₃, et₃, ht₃⟩ := Nd₁.b.cancel (ψ := κ) l₂.b k₁
  obtain ⟨t₄, et₄, ht₄⟩ := hd₂.b.cancel (ψ := κ) l₂'.b k₂
  obtain rfl : t₁ = t₂ := ht₁.uniq i'.hn (isUnit_natCast_of_ringHom s _ (by have := i'.hn; omega)) ht₂
  obtain rfl : t₃ = t₄ := ht₃.uniq i.hn (isUnit_natCast_of_ringHom s _ (by have := i.hn; omega)) ht₄
  obtain ⟨ζ, hζ⟩ := tl.bcH _ _ _ _ _ _ _ _ _ _ _ ht₁.bc ht₃.bc
  obtain ⟨ζ', hζ'⟩ := tl.bcH _ _ _ _ _ _ _ _ _ _ _ ht₃.bc ht₁.bc
  refine ⟨?_, ?_⟩
  · rw [hom_eq_of_baseChange_triangle₃ tl.bcH l₁.b.bc l₂.b.bc et₁ et₃ b₁ (hβ₁ φ₁).1 (hζ _).1,
      hom_eq_of_baseChange_triangle₃ tl.bcH l₁'.b.bc l₂'.b.bc et₂ et₄ b₁' (hβ₂ φ₂).1 (hζ _).1, eφ]
  · rw [hom_eq_of_baseChange_triangle₃ tl.bcH l₂.b.bc l₁.b.bc et₃ et₁ b₂ (hγ₁ ψ₁).1 (hζ' _).1,
      hom_eq_of_baseChange_triangle₃ tl.bcH l₂'.b.bc l₁'.b.bc et₄ et₂ b₂' (hγ₂ ψ₂).1 (hζ' _).1, eψ]
end MiddleDegreeVanishing.SG.IsogenyThroughLevelPoints
end
end
section
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian NumberField
noncomputable section
namespace MiddleDegreeVanishing.SG.IsogenyThroughLevelPoints
open _root_.UnitaryShimuraModels
open _root_.MiddleDegreeVanishing.SG.PELLevelCondition
open _root_.UnitaryShimuraModels.Hf hiding Cond Full IsLocalBaseChange Par Pn ExtraTorsionCombination Qc_tors cL cond_desc cond_of_rel eta_Qc ex_c full_of_adm full_of_sh g_nsmul nsmul_inv sec_app yv exists_sub_mem_lattice_of_nsmul_mem
open _root_.MiddleDegreeVanishing.SG.Lvc
open _root_.UnitaryShimuraModels.Lvc hiding Mid kernelEq_of_admissible exists_level_of_admissible den_one eta_eq eta_tors exists_twist mem_polarisationKernel_marking_iff₂ torsion_of_mem_polarisationKernel₂ iso_iff_mid kottwitzCondition_of_iso₃ admissible_of_level mid_rel nsmul_inv rel_mid sim_one t_pos
open AbS Cl
variable {k : Type} [Field k] [NumberField k] {D : Dat k} {i i' : Lev D} {M : ℕ} {hM : 0 < M} {K : Type} [Field K]
  [CharZero K] {s₀ : 𝓞 k →+* K} {δ : D.G}
open _root_.MiddleDegreeVanishing.SG.Md
open _root_.UnitaryShimuraModels.Md (Ch cov affineChart_exists_glue fr)
variable {S : Sh i s₀} {S' : Sh i' s₀} {a : S'.X ⟶ S.X}
variable {T : Type} [CommRing T] {Y : SmallScheme₄} {x : Sp T ⟶ Y} (tl : HeckeIsogenyHypotheses₂) (c : ∀ p, Ch x p ⊤) {j j' : Lev D}
  {u : NaiveModuliObject₃ j T} {v : NaiveModuliObject₃ j' T} {up : ∀ p, NaiveModuliObject₃ j (c p).C} {vp : ∀ p, NaiveModuliObject₃ j' (c p).C} {a₁ : ∀ p, (up p).X.A ⟶ u.X.A}
  {a₂ : ∀ p, (vp p).X.A ⟶ v.X.A}
include tl

theorem ext_gen (h₁ : ∀ p, IsNaiveBaseChangeMorphism (c p).φ u (up p) (a₁ p)) (h₂ : ∀ p, IsNaiveBaseChangeMorphism (c p).φ v (vp p) (a₂ p)) {Φ₁ Φ₂ : Hom u.X v.X}
    {Φ : ∀ p, Hom (up p).X (vp p).X} (e₁ : ∀ p, Hom.m (Φ p) ≫ a₂ p = a₁ p ≫ Hom.m Φ₁)
    (e₂ : ∀ p, Hom.m (Φ p) ≫ a₂ p = a₁ p ≫ Hom.m Φ₂) : Φ₁ = Φ₂ := by
  obtain ⟨h⟩ := exists_homScheme u.X v.X _ u.u.pol_isInvertible u.u.pol_veryAmple _ v.u.pol_isInvertible
    v.u.pol_veryAmple
  obtain ⟨z₁, hz₁⟩ := h.r3 (isBaseChange_refl _) (isBaseChange_refl _) Φ₁
  obtain ⟨z₂, hz₂⟩ := h.r3 (isBaseChange_refl _) (isBaseChange_refl _) Φ₂
  refine (h.r4 (isBaseChange_refl _) (isBaseChange_refl _) hz₁ hz₂).1 ((cov c).hom_ext _ _ fun p => ?_)
  have r₁ : h.Rep (c p).φ (spm (c p).φ ≫ z₁) (a₁ p) (a₂ p) (Φ p) := by
    simpa using h.r5 (isBaseChange_refl _) (h₁ p).b.bc (e₁ p) hz₁
  have r₂ : h.Rep (c p).φ (spm (c p).φ ≫ z₂) (a₁ p) (a₂ p) (Φ p) := by
    simpa using h.r5 (isBaseChange_refl _) (h₁ p).b.bc (e₂ p) hz₂
  exact (h.r4 (h₁ p).b.bc (h₂ p).b.bc r₁ r₂).2 rfl

theorem glue_gen (h₁ : ∀ p, IsNaiveBaseChangeMorphism (c p).φ u (up p) (a₁ p)) (h₂ : ∀ p, IsNaiveBaseChangeMorphism (c p).φ v (vp p) (a₂ p))
    (Φ : ∀ p, Hom (up p).X (vp p).X)
    (H : ∀ p q (C : Type) [CommRing C] (α : (c p).C →+* C) (β : (c q).C →+* C) (u' : NaiveModuliObject₃ j C) (v' : NaiveModuliObject₃ j' C) (b b' d d')
      (Φα Φβ : Hom u'.X v'.X), spm α ≫ spm (c p).φ = spm β ≫ spm (c q).φ → IsNaiveBaseChangeMorphism α (up p) u' b → IsNaiveBaseChangeMorphism β (up q) u' b' →
      IsNaiveBaseChangeMorphism α (vp p) v' d → IsNaiveBaseChangeMorphism β (vp q) v' d' → Hom.m Φα ≫ d = b ≫ Hom.m (Φ p) → Hom.m Φβ ≫ d' = b' ≫ Hom.m (Φ q) →
      Φα = Φβ) : ∃ Φ₀ : Hom u.X v.X, ∀ p, Hom.m (Φ p) ≫ a₂ p = a₁ p ≫ Hom.m Φ₀ := by
  obtain ⟨h⟩ := exists_homScheme u.X v.X _ u.u.pol_isInvertible u.u.pol_veryAmple _ v.u.pol_isInvertible
    v.u.pol_veryAmple
  choose z hz using fun p => h.r3 (h₁ p).b.bc (h₂ p).b.bc (Φ p)
  obtain ⟨n, hn⟩ := affineChart_exists_glue c z fun p q C _ α β e => by
    have eτ : β.comp (c q).φ = α.comp (c p).φ := specMap_injective₇ (by rw [Cl.specMap_comp_eq₁₃, Cl.specMap_comp_eq₁₃, e])
    obtain ⟨u', b₀, hb₀⟩ := (tl.ob k D T C (α.comp (c p).φ)).1 _ u
    obtain ⟨v', d₀, hd₀⟩ := (tl.ob k D T C (α.comp (c p).φ)).1 _ v
    obtain ⟨b, hb, eb⟩ := exists_naiveBaseChange_factor (naiveBaseChange_of_baseChange₂ hb₀) (h₁ p)
    obtain ⟨d, hd, ed⟩ := exists_naiveBaseChange_factor (naiveBaseChange_of_baseChange₂ hd₀) (h₂ p)
    obtain ⟨b', hb', eb'⟩ := exists_naiveBaseChange_factor (eτ ▸ naiveBaseChange_of_baseChange₂ hb₀ : IsNaiveBaseChangeMorphism (β.comp (c q).φ) u u' b₀) (h₁ q)
    obtain ⟨d', hd', ed'⟩ := exists_naiveBaseChange_factor (eτ ▸ naiveBaseChange_of_baseChange₂ hd₀ : IsNaiveBaseChangeMorphism (β.comp (c q).φ) v v' d₀) (h₂ q)
    obtain ⟨κ, hκ⟩ := tl.bcH _ _ _ _ _ _ _ _ _ _ _ hb.b.bc hd.b.bc
    obtain ⟨κ', hκ'⟩ := tl.bcH _ _ _ _ _ _ _ _ _ _ _ hb'.b.bc hd'.b.bc
    have E := H p q C α β u' v' b b' d d' _ _ e hb hb' hd hd' (hκ (Φ p)).1 (hκ' (Φ q)).1
    have ra := h.r5 (h₁ p).b.bc hb.b.bc (hκ (Φ p)).1 (hz p)
    have rb := h.r5 (h₁ q).b.bc hb'.b.bc (hκ' (Φ q)).1 (hz q)
    rw [eb, ed] at ra
    rw [eb', ed', eτ] at rb
    exact (h.r4 (naiveBaseChange_of_baseChange₂ hb₀).b.bc (naiveBaseChange_of_baseChange₂ hd₀).b.bc ra rb).2 E
  have hs : n ≫ h.π = spm (RingHom.id T) := (cov c).hom_ext _ _ fun p => by
    change spm (c p).φ ≫ _ = spm (c p).φ ≫ _
    rw [reassoc_of% (hn p), h.ovr (hz p), specMap_ringHom_id₅, Category.comp_id]
  obtain ⟨Φ₀, r⟩ := h.r2 (isBaseChange_refl _) (isBaseChange_refl _) n hs
  refine ⟨Φ₀, fun p => ?_⟩
  obtain ⟨κ, hκ⟩ := tl.bcH _ _ _ _ _ _ _ _ _ _ _ (h₁ p).b.bc (h₂ p).b.bc
  have r' := h.r5 (isBaseChange_refl _) (h₁ p).b.bc (hκ Φ₀).1 r
  rw [hn, Category.comp_id, Category.comp_id] at r'
  have := (h.r4 (h₁ p).b.bc (h₂ p).b.bc r' (hz p)).1 rfl
  rw [← this]
  exact (hκ Φ₀).1

theorem lin_up (h₁ : ∀ p, IsNaiveBaseChangeMorphism (c p).φ u (up p) (a₁ p)) (h₂ : ∀ p, IsNaiveBaseChangeMorphism (c p).φ v (vp p) (a₂ p)) {φ₀ : Hom u.X v.X}
    {φ : ∀ p, Hom (up p).X (vp p).X} (e : ∀ p, Hom.m (φ p) ≫ a₂ p = a₁ p ≫ Hom.m φ₀)
    (H : ∀ p, IsOrderLinearHom (up p).ι (vp p).ι (φ p)) : IsOrderLinearHom u.ι v.ι φ₀ := fun b => by
  refine ext_gen tl c h₁ h₂ (Φ := fun p => Hom.comp (φ p) (End.h ((up p).ι b))) (fun p => ?_) (fun p => ?_)
  · have := (levelBaseChange_of_naiveBaseChange₂ (h₁ p)).lin b
    simp only [Hom.comp_m, Category.assoc] at this ⊢
    rw [e, reassoc_of% this]
  · have l := congrArg Hom.m (H p b)
    have := (levelBaseChange_of_naiveBaseChange₂ (h₂ p)).lin b
    simp only [Hom.comp_m, Category.assoc] at l this ⊢
    rw [reassoc_of% l, this, reassoc_of% (e p)]

theorem comp_up (h₁ : ∀ p, IsNaiveBaseChangeMorphism (c p).φ u (up p) (a₁ p)) {φ₀ : Hom u.X v.X}
    {ψ₀ : Hom v.X u.X} {φ : ∀ p, Hom (up p).X (vp p).X} {ψ : ∀ p, Hom (vp p).X (up p).X} (n : ℕ)
    (e : ∀ p, Hom.m (φ p) ≫ a₂ p = a₁ p ≫ Hom.m φ₀) (e' : ∀ p, Hom.m (ψ p) ≫ a₁ p = a₂ p ≫ Hom.m ψ₀)
    (H : ∀ p, Hom.comp (ψ p) (φ p) = n • Hom.id _) : Hom.comp ψ₀ φ₀ = n • Hom.id _ := by
  refine ext_gen tl c h₁ h₁ (Φ := fun p => Hom.comp (ψ p) (φ p)) (fun p => ?_) (fun p => ?_)
  · simp only [Hom.comp_m, Category.assoc]
    rw [e', reassoc_of% (e p)]
  · obtain ⟨κ, hκ⟩ := tl.bcH _ _ _ _ _ _ _ _ _ _ _ (h₁ p).b.bc (h₁ p).b.bc
    have e1 : κ (Hom.id _) = Hom.id _ := ((hκ _).2 _ (by
      change 𝟙 _ ≫ _ = _ ≫ 𝟙 _
      simp)).symm
    rw [H, ← e1, ← map_nsmul]
    exact (hκ _).1
end MiddleDegreeVanishing.SG.IsogenyThroughLevelPoints
end
end
section
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian NumberField
noncomputable section
namespace MiddleDegreeVanishing.SG.IsogenyThroughLevelPoints
open _root_.UnitaryShimuraModels
open _root_.MiddleDegreeVanishing.SG.PELLevelCondition
open _root_.UnitaryShimuraModels.Hf hiding Cond Full IsLocalBaseChange Par Pn ExtraTorsionCombination Qc_tors cL cond_desc cond_of_rel eta_Qc ex_c full_of_adm full_of_sh g_nsmul nsmul_inv sec_app yv exists_sub_mem_lattice_of_nsmul_mem
open _root_.MiddleDegreeVanishing.SG.Lvc
open _root_.UnitaryShimuraModels.Lvc hiding Mid kernelEq_of_admissible exists_level_of_admissible den_one eta_eq eta_tors exists_twist mem_polarisationKernel_marking_iff₂ torsion_of_mem_polarisationKernel₂ iso_iff_mid kottwitzCondition_of_iso₃ admissible_of_level mid_rel nsmul_inv rel_mid sim_one t_pos
open AbS Cl
variable {k : Type} [Field k] [NumberField k] {D : Dat k} {i i' : Lev D} {M : ℕ} {hM : 0 < M} {K : Type} [Field K]
  [CharZero K] {s₀ : 𝓞 k →+* K} {δ : D.G}
open _root_.MiddleDegreeVanishing.SG.Md
open _root_.UnitaryShimuraModels.Md (Ch cov affineChart_exists_glue fr)
variable {S : Sh i s₀} {S' : Sh i' s₀} {a : S'.X ⟶ S.X}

theorem HeckeIsogenyCoverData.Good.pk {X : HeckeIsogenyCoverData S S' δ a M hM} {R : Type} [CommRing R] {w : Sp R ⟶ S'.X} {s : K →+* R} {u : NaiveModuliObject₃ i' R}
    {v : NaiveModuliObject₃ i R} {φ : Hom u.X v.X} {ψ : Hom v.X u.X} (G : X.Good w s u v φ ψ) (hu : w ≫ S'.c = S'.pt s u)
    (hv : w ≫ a ≫ S.c = S.pt s v) : X.IsogenyPairConditions₂ s u v φ ψ := by
  obtain ⟨A, _, y, _, r, sA, uA, vA, φA, ψA, g₁, g₂, e, rfl, h₁, h₂, P, l₁, l₂, b₁, b₂⟩ := G
  exact HeckeIsogenyCoverData.IsogenyPairConditions₂.down X P (levelBaseChange_of_naiveBaseChange₂ l₁) (levelBaseChange_of_naiveBaseChange₂ l₂) (by rw [← hu, ← e, Category.assoc, h₁])
    (by rw [← hv, ← e, Category.assoc, h₂]) b₁ b₂

theorem HeckeIsogenyCoverData.main (X : HeckeIsogenyCoverData S S' δ a M hM) {T : Type} [CommRing T] (x : Sp T ⟶ S'.X) (s : K →+* T) (u : NaiveModuliObject₃ i' T)
    (v : NaiveModuliObject₃ i T) (hu : x ≫ S'.c = S'.pt s u) (hv : x ≫ a ≫ S.c = S.pt s v) :
    ∃ (φ : Hom u.X v.X) (ψ : Hom v.X u.X), X.IsogenyPairConditions₂ s u v φ ψ := by
  have tl := X.tl
  let c : ∀ p, Ch x p ⊤ := fun p => (_root_.UnitaryShimuraModels.Md.Ch.ex x p ⊤ trivial).some
  have loc : ∀ p, ∃ (up : NaiveModuliObject₃ i' (c p).C) (vp : NaiveModuliObject₃ i (c p).C) (a₁ : up.X.A ⟶ u.X.A) (a₂ : vp.X.A ⟶ v.X.A)
      (φp : Hom up.X vp.X) (ψp : Hom vp.X up.X), IsNaiveBaseChangeMorphism (c p).φ u up a₁ ∧ IsNaiveBaseChangeMorphism (c p).φ v vp a₂ ∧
      S'.pt ((c p).φ.comp s) up = spm (c p).φ ≫ S'.pt s u ∧ S.pt ((c p).φ.comp s) vp = spm (c p).φ ≫ S.pt s v ∧
      X.Good (spm (c p).φ ≫ x) ((c p).φ.comp s) up vp φp ψp := by
    intro p
    obtain ⟨up, a₁, h₁⟩ := (tl.ob k D T _ (c p).φ).1 _ u
    obtain ⟨vp, a₂, h₂⟩ := (tl.ob k D T _ (c p).φ).1 _ v
    obtain ⟨r, hr⟩ := exists_ringHom_spm_eq (c p).s
    have pu := S'.pt_bc s _ u up a₁ h₁
    have pv := S.pt_bc s _ v vp a₂ h₂
    obtain ⟨φp, ψp, G⟩ := X.good_ex _ _ up vp (by rw [Category.assoc, hu, pu]) (by rw [Category.assoc, hv, pv])
      (fr (c p).U) r (by rw [hr]; exact (c p).w)
    exact ⟨up, vp, a₁, a₂, φp, ψp, naiveBaseChange_of_baseChange₂ h₁, naiveBaseChange_of_baseChange₂ h₂, pu, pv, G⟩
  choose up vp a₁ a₂ φp ψp h₁ h₂ pu pv G using loc
  have cmp : ∀ p q (C : Type) [CommRing C] (α : (c p).C →+* C) (β : (c q).C →+* C) (u' : NaiveModuliObject₃ i' C) (v' : NaiveModuliObject₃ i C)
      (b b' d d') (Φα Φβ : Hom u'.X v'.X) (Ψα Ψβ : Hom v'.X u'.X), spm α ≫ spm (c p).φ = spm β ≫ spm (c q).φ →
      IsNaiveBaseChangeMorphism α (up p) u' b → IsNaiveBaseChangeMorphism β (up q) u' b' → IsNaiveBaseChangeMorphism α (vp p) v' d → IsNaiveBaseChangeMorphism β (vp q) v' d' →
      Hom.m Φα ≫ d = b ≫ Hom.m (φp p) → Hom.m Φβ ≫ d' = b' ≫ Hom.m (φp q) →
      Hom.m Ψα ≫ b = d ≫ Hom.m (ψp p) → Hom.m Ψβ ≫ b' = d' ≫ Hom.m (ψp q) → Φα = Φβ ∧ Ψα = Ψβ := by
    intro p q C _ α β u' v' b b' d d' Φα Φβ Ψα Ψβ e hb hb' hd hd' e₁ e₂ e₃ e₄
    have G₁ := X.good_down (G p) hb hd e₁ e₃
    have G₂ := X.good_down (G q) hb' hd' e₂ e₄
    have eτ : β.comp ((c q).φ.comp s) = α.comp ((c p).φ.comp s) := by
      have : β.comp (c q).φ = α.comp (c p).φ := specMap_injective₇ (by rw [Cl.specMap_comp_eq₁₃, Cl.specMap_comp_eq₁₃, e])
      rw [← RingHom.comp_assoc, ← RingHom.comp_assoc, this]
    rw [eτ, ← Category.assoc, ← e, Category.assoc] at G₂
    exact X.good_isogeny_pair_unique G₁ G₂
  obtain ⟨φ₀, eφ⟩ := glue_gen tl c h₁ h₂ φp fun p q C _ α β u' v' b b' d d' Φα Φβ e hb hb' hd hd' e₁ e₂ => by
    obtain ⟨κ, hκ⟩ := tl.bcH _ _ _ _ _ _ _ _ _ _ _ hd.b.bc hb.b.bc
    obtain ⟨κ', hκ'⟩ := tl.bcH _ _ _ _ _ _ _ _ _ _ _ hd'.b.bc hb'.b.bc
    exact (cmp p q C α β u' v' b b' d d' Φα Φβ (κ (ψp p)) (κ' (ψp q)) e hb hb' hd hd' e₁ e₂ (hκ _).1 (hκ' _).1).1
  obtain ⟨ψ₀, eψ⟩ := glue_gen tl c h₂ h₁ ψp fun p q C _ α β v' u' d d' b b' Ψα Ψβ e hd hd' hb hb' e₃ e₄ => by
    obtain ⟨κ, hκ⟩ := tl.bcH _ _ _ _ _ _ _ _ _ _ _ hb.b.bc hd.b.bc
    obtain ⟨κ', hκ'⟩ := tl.bcH _ _ _ _ _ _ _ _ _ _ _ hb'.b.bc hd'.b.bc
    exact (cmp p q C α β u' v' b b' d d' (κ (φp p)) (κ' (φp q)) Ψα Ψβ e hb hb' hd hd' (hκ _).1 (hκ' _).1 e₃ e₄).2
  have Pk := fun p => (G p).pk (by rw [Category.assoc, hu, pu]) (by rw [Category.assoc, hv, pv])
  refine ⟨φ₀, ψ₀, lin_up tl c h₁ h₂ eφ (fun p => (Pk p).1), lin_up tl c h₂ h₁ eψ (fun p => (Pk p).2.1),
    comp_up tl c h₁ _ eφ eψ (fun p => (Pk p).2.2.1), comp_up tl c h₂ _ eψ eφ (fun p => (Pk p).2.2.2.1), ?_⟩
  rintro Ω _ _ _ σ _ rfl uΩ vΩ g g' φΩ p q θ θ' qu qv hl hl' e r hp hq y
  obtain ⟨P, ξ, rfl⟩ : ∃ (P : Sp T) (ξ : (c P).C →+* Ω), ξ.comp (c P).φ = σ := by
    let P : Sp T := (spm σ).base (IsLocalRing.closedPoint Ω)
    have := (c P).op
    obtain ⟨t, ht⟩ := (c P).mem
    have hr : Set.range (spm σ).base ⊆ Set.range (spm (c P).φ).base := by
      rintro _ ⟨o, rfl⟩
      rw [Subsingleton.elim o (IsLocalRing.closedPoint Ω)]
      exact ⟨t, ht⟩
    obtain ⟨ξ, hξ⟩ := exists_ringHom_spm_eq (IsOpenImmersion.lift (spm (c P).φ) (spm σ) hr)
    exact ⟨P, ξ, specMap_injective₇ (by rw [Cl.specMap_comp_eq₁₃, hξ]; exact IsOpenImmersion.lift_fac _ _ _)⟩
  obtain ⟨b₁, hb₁, e₁⟩ := past tl.ob hl (levelBaseChange_of_naiveBaseChange₂ (h₁ P))
  obtain ⟨b₂, hb₂, e₂⟩ := past tl.ob hl' (levelBaseChange_of_naiveBaseChange₂ (h₂ P))
  refine (Pk P).2.2.2.2 Ω ξ _ rfl uΩ vΩ b₁ b₂ φΩ p q θ θ' (qu.trans ?_) (qv.trans ?_) hb₁ hb₂ ?_ r hp hq y
  · rw [pu, Cl.specMap_comp_eq₁₃, Category.assoc]
  · rw [pv, Cl.specMap_comp_eq₁₃, Category.assoc]
  · refine (h₂ P).b.bc.pb.hom_ext ?_ ?_
    · rw [Category.assoc, e₂, e, Category.assoc, eφ, reassoc_of% e₁]
    · rw [Category.assoc, Category.assoc, hb₂.bc.pb.w, Hom.over, hb₁.bc.pb.w, ← Category.assoc, Hom.over]
end MiddleDegreeVanishing.SG.IsogenyThroughLevelPoints
namespace MiddleDegreeVanishing.SG
open _root_.UnitaryShimuraModels IsogenyThroughLevelPoints
theorem isogeny_clause_hecke_maps_char_zero (bcE : AbelianSchemeBaseChangeExists) (bcH : HomBaseChange) (isog : IsogOf) (fac : Factor) (ob : ObjectBaseChangeCompatibility) (rc : RelCalc) (ac : Act)
    (en : Entry) (lc : LevelStructureCalculus) (ds : _root_.UnitaryShimuraModels.HeckeMaps.Desc) (rg : Rigid) (se : ShEx) (ef : EtFor) : IsogPts := by
  intro k _ _ D i i' δ K _ _ s₀ S S' a hs₀ hK _ ha
  obtain ⟨M₁, hM₁, H₁⟩ := cst_ex δ i
  have hn' : 0 < i'.n := by have := i'.hn; omega
  have hM : 0 < M₁ * (i'.n * i'.m) := by have := i'.hm; positivity
  obtain ⟨d₂⟩ := H₁ (M₁ * (i'.n * i'.m)) (dvd_mul_right _ _)
  obtain ⟨d₁, e₁⟩ := cst_one (M := M₁ * (i'.n * i'.m)) i' (dvd_mul_left _ _)
  obtain ⟨S₁⟩ := Hk.nonempty_shimuraIntegralModel se hs₀ (i'.full _ hM)
  obtain ⟨π, hπ, hf, he, hs⟩ := ef k D i' _ hM K s₀ S₁ S' hs₀
  let X : HeckeIsogenyCoverData S S' δ a _ hM := ⟨⟨bcE, bcH, isog, fac, ob, rc, ac, en, lc, ds, rg⟩, hs₀, hK, ha, S₁, π, hπ, hf, he, hs, d₁, e₁, d₂⟩
  have hm : d₂.m ∣ M₁ * (i'.n * i'.m) := ((dvd_mul_left d₂.m (i.n * i.m)).mul_left d₂.n₀).trans d₂.hd₂
  refine ⟨_ * d₂.m, _ * _, Nat.mul_pos hM d₂.hm, Nat.mul_pos hM hM, mul_dvd_mul_left _ hm,
    ((Nat.cast_ne_zero (R := K)).2 (Nat.mul_pos hM hM).ne').isUnit, fun T _ x s u u' _ _ _ hu hv => ?_⟩
  obtain ⟨φ, ψ, h1, h2, h3, h4, h5⟩ := X.main x s u u' hu hv
  exact ⟨φ, ψ, h1, h2, h3, h4, fun Ω _ _ _ σ v v' g g' φΩ p p' θ θ' _ bu bv e r hp hq =>
    h5 Ω σ _ rfl v v' g g' φΩ p p' θ θ' (S'.pt_bc s σ u v g bu) (S.pt_bc s σ u' v' g' bv) (.isLevelBaseChange_of_baseChange bu) (.isLevelBaseChange_of_baseChange bv) e r hp hq⟩
end MiddleDegreeVanishing.SG
end
end
