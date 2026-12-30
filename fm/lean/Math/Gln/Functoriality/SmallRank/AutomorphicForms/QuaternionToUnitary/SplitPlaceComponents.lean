import Gln.Functoriality.SmallRank.AutomorphicForms.QuaternionToUnitary.SplitPlaceEmbedding
import Gln.Functoriality.SmallRank.AutomorphicForms.LocalComponents.GaloisConjugates
section
open scoped NumberField Classical Topology
open NumberField Matrix Filter Topology
open AutomorphicComparison (Rp GLv)
open AdelicSymplecticBasics (Pl Fv)
open AutomorphyLiftingStatement (conjPlace AdConj)
open AutomorphicRepresentationsGL (FiniteAdeles₄ Hecke)
open WeilDeligneTheory.F WeilDeligneTheory.A UnitaryTraceComparison.CMClassFieldTheory DefiniteUnitaryGroup
set_option linter.unusedSectionVars false
noncomputable section
namespace QuaternionJacquetLanglands.UnitaryRestriction
variable {F L : Type} [Field F] [NumberField F] [Field L] [NumberField L] [IsCMField L] [Algebra F L]
  {C : AdConj L}
theorem det_jf' {K : Type} [Field K] [NumberField K] (v : Pl K) (h : GLv (Fin 2) v) :
    GeneralLinearGroup.det (localToFiniteAdelicGL2 v h) = (AutomorphicRepresentationsGL.localIdeleEmbedding₂ v (GeneralLinearGroup.det h)).2 := by
  refine Units.ext (AutomorphicRepresentationsGL.ext_ev fun w => ?_)
  show AutomorphicRepresentationsGL.ev w (localToFiniteAdelicGL2 v h).val.det = AutomorphicRepresentationsGL.ev w (AutomorphicRepresentationsGL.upd v 1 h.val.det)
  rw [RingHom.map_det]
  by_cases e : w = v
  · subst e
    have e1 : (AutomorphicRepresentationsGL.ev w).mapMatrix (localToFiniteAdelicGL2 w h).val = h.val := congrArg Units.val (AutomorphicRepresentationsGL.Loc.cp_jF_snd (ι := Fin 2) w h)
    rw [AutomorphicRepresentationsGL.ev_update_self, e1]
  · have e1 : (AutomorphicRepresentationsGL.ev w).mapMatrix (localToFiniteAdelicGL2 v h).val = 1 := congrArg Units.val (AutomorphicRepresentationsGL.Loc.localComponent_finiteEmbedding_of_ne₂ (ι := Fin 2) e h)
    rw [AutomorphicRepresentationsGL.ev_update_ne e, map_one, e1, Matrix.det_one]
theorem loc_eq (χ : Hecke L) (w : Pl L) (x : (Fv L w)ˣ) : (χ.loc w x : ℂˣ) = χ.χ (1, (AutomorphicRepresentationsGL.localIdeleEmbedding₂ w x).2) :=
  AutomorphicRepresentationsGL.Hecke.loc_apply χ w x
theorem symm_cont {v : Pl F} {w : Pl L} (e : Fv F v ≃+* Fv L w) (he : Continuous e) : Continuous e.symm := by
  have ho := AddMonoidHom.isOpenMap_of_sigmaCompact e.toRingHom.toAddMonoidHom e.surjective he
  refine continuous_def.2 fun U hU => ?_
  have : e.symm ⁻¹' U = e '' U := (e.toEquiv.image_eq_preimage_symm U).symm
  rw [this]; exact ho U hU
theorem splitComponent_irreducible_smooth (χ : Hecke L) {v : Pl F} {w : Pl L} (e : Fv F v ≃+* Fv L w) (he : Continuous e)
    {ρ : Rp (GLv (Fin 2) v)} (hρ : ρ.Good) : (locU χ e ρ).Good := by
  obtain ⟨K, hK, hc⟩ := QuaternionJacquetLanglands.OneDimensionalForms.cG_open χ
  have ha : Continuous (fun h : GLv (Fin 2) w => GeneralLinearGroup.map e.symm.toRingHom h) :=
    gl_cont _ (symm_cont e he)
  have hj : Continuous (localToFiniteAdelicGL2 (F := L) w) := continuous_snd.comp (LocalHarmonicAnalysis.NumberFieldFlath.continuous_finitePlaceEmbedding (K := L) (n := 2) w)
  have k1 : ∀ x : ρ.Y, ρ.π (GeneralLinearGroup.map e.symm.toRingHom 1) x = x := fun x => by
    rw [map_one, map_one]; rfl
  refine ⟨fun ξ => ?_, hρ.2.1, fun W hW => hρ.2.2 W fun a ξ hξ => ?_⟩
  · refine QuaternionJacquetLanglands.OneDimensionalForms.stab_open _ ξ (U := (fun h => GeneralLinearGroup.map e.symm.toRingHom h) ⁻¹' {g | ρ.π g ξ = ξ} ∩
      localToFiniteAdelicGL2 w ⁻¹' (K : Set (FiniteAdelicGL2 L))) (((hρ.1 ξ).preimage ha).inter (hK.preimage hj))
      ⟨k1 ξ, by simp [K.one_mem]⟩ ?_
    rintro g ⟨h1, h2⟩
    have h3 := hc _ h2
    show ((χ.loc w (GeneralLinearGroup.det g) : ℂˣ) : ℂ) • ρ.π (GeneralLinearGroup.map e.symm.toRingHom g) ξ = ξ
    rw [loc_eq, ← det_jf']
    rw [show χ.χ (1, GeneralLinearGroup.det (localToFiniteAdelicGL2 w g)) = 1 from h3, h1, Units.val_one]
    exact one_smul ℂ _
  · have hb : GeneralLinearGroup.map e.symm.toRingHom (GeneralLinearGroup.map e.toRingHom a) = a :=
      Units.ext (Matrix.ext fun i j => e.symm_apply_apply _)
    have := W.smul_mem (((χ.loc w (GeneralLinearGroup.det (GeneralLinearGroup.map e.toRingHom a)))⁻¹ : ℂˣ) : ℂ)
      (hW (GeneralLinearGroup.map e.toRingHom a) ξ hξ)
    have e1 : (locU χ e ρ).π (GeneralLinearGroup.map e.toRingHom a) ξ =
        ((χ.loc w (GeneralLinearGroup.det (GeneralLinearGroup.map e.toRingHom a)) : ℂˣ) : ℂ) •
          ρ.π (GeneralLinearGroup.map e.symm.toRingHom (GeneralLinearGroup.map e.toRingHom a)) ξ := rfl
    set c := χ.loc w (GeneralLinearGroup.det (GeneralLinearGroup.map e.toRingHom a))
    have e2 : (ρ.π a ξ : ρ.Y) = ((c⁻¹ : ℂˣ) : ℂ) • (((c : ℂˣ) : ℂ) • ρ.π a ξ) := by
      rw [smul_smul, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_smul]
    rw [e1, hb] at this
    rw [e2]; exact this
theorem eq_zero_on_normDeterminantSubgroup_of_extension_eq_zero (hmem : ∀ (d : FiniteAdelicGL2 F) (z : (FiniteAdeles₄ L)ˣ), bc F L d * sc z ∈ U2 C ↔
    bcI F L (GeneralLinearGroup.det d) * (z * C.u z) = 1) (χ : Hecke L) {f : FiniteAdelicGL2 F → ℂ} {Φ : U2 C → ℂ}
    (hE : Ext F C χ f Φ) (h0 : Φ = 0) : ∀ d ∈ NormDeterminantSubgroup F C, f d = 0 := by
  rintro d ⟨z₀, hz⟩
  have hz' : z₀ * C.u z₀ = bcI F L (GeneralLinearGroup.det d) := hz
  have hm : bc F L d * sc z₀⁻¹ ∈ U2 C := (hmem d z₀⁻¹).2 (by rw [map_inv, ← hz', ← mul_inv, mul_inv_cancel])
  have := hE ⟨_, hm⟩ d z₀⁻¹ rfl
  rw [h0] at this
  simpa using this.symm
theorem extension_eq_zero_of_eq_zero_on_normDeterminantSubgroup (hmem : ∀ (d : FiniteAdelicGL2 F) (z : (FiniteAdeles₄ L)ˣ), bc F L d * sc z ∈ U2 C ↔
    bcI F L (GeneralLinearGroup.det d) * (z * C.u z) = 1) (χ : Hecke L) {f : FiniteAdelicGL2 F → ℂ} {Φ : U2 C → ℂ}
    (hd : ∀ g : U2 C, ∃ (d : FiniteAdelicGL2 F) (z : (FiniteAdeles₄ L)ˣ), g.1 = bc F L d * sc z)
    (hE : Ext F C χ f Φ) (h0 : ∀ d ∈ NormDeterminantSubgroup F C, f d = 0) : Φ = 0 := funext fun g => by
  obtain ⟨d, z, e⟩ := hd g
  have hm := (hmem d z).1 (e ▸ g.2)
  have hG : d ∈ NormDeterminantSubgroup F C := ⟨z⁻¹, by
    show z⁻¹ * C.u z⁻¹ = bcI F L (GeneralLinearGroup.det d)
    rw [map_inv, ← mul_inv, ← eq_inv_iff_mul_eq_one.2 hm]⟩
  have := hE g d z e
  rw [h0 d hG] at this
  exact (mul_eq_zero.1 this).resolve_right (Units.ne_zero _)
end QuaternionJacquetLanglands.UnitaryRestriction
end
end
section
open scoped NumberField Classical Topology
open NumberField Matrix Filter Topology
open AutomorphicComparison (Rp GLv)
open AdelicSymplecticBasics (Pl Fv)
open AutomorphyLiftingStatement (conjPlace AdConj)
open AutomorphicRepresentationsGL (FiniteAdeles₄ Hecke)
open WeilDeligneTheory.F WeilDeligneTheory.A UnitaryTraceComparison.CMClassFieldTheory DefiniteUnitaryGroup
set_option linter.unusedSectionVars false
noncomputable section
namespace QuaternionJacquetLanglands.UnitaryRestriction
variable {F L : Type} [Field F] [NumberField F] [Field L] [NumberField L] [IsCMField L] [Algebra F L]
  {C : AdConj L} [IsTotallyReal F] (χ : Hecke L) {dd : U2 C → FiniteAdelicGL2 F} {zz : U2 C → (FiniteAdeles₄ L)ˣ}
  (hi : Function.Injective (UnitaryTraceComparison.CMClassFieldTheory.FiniteAdeleInclusion₃ F L)) (hc : ∀ x, C.c x = x ↔ x ∈ (UnitaryTraceComparison.CMClassFieldTheory.FiniteAdeleInclusion₃ F L).range)
  (hdz : ∀ g : U2 C, g.1 = bc F L (dd g) * sc (zz g))
  (hmem : ∀ (d : FiniteAdelicGL2 F) (z : (FiniteAdeles₄ L)ˣ), bc F L d * sc z ∈ U2 C ↔
    bcI F L (GeneralLinearGroup.det d) * (z * C.u z) = 1) (hd : Module.finrank F L = 2)
  {σ : Submodule ℂ (FiniteAdelicGL2 F → ℂ)} (hσ : ∀ g, ∀ f ∈ σ, SymplecticTransfer.rt g f ∈ σ)
  (hP : ∀ f ∈ σ, ∀ (t : (FiniteAdeles₄ F)ˣ) x, (χ.χ (1, bcI F L t) : ℂ) * f (x * sc t) = f x)
include hi hc hdz hP in
theorem psi_ext {f : FiniteAdelicGL2 F → ℂ} (hf : f ∈ σ) : Ext F C χ f (Psi χ dd zz f) := ext_Psi χ hi hc hdz (hP f hf)
include hi hc hdz hP in
theorem psi_mem {f : FiniteAdelicGL2 F → ℂ} (hf : f ∈ σ) : Psi χ dd zz f ∈ Res C σ χ :=
  Submodule.subset_span ⟨f, hf, psi_ext χ hi hc hdz hP hf⟩
include hi hc hdz hmem hd hσ hP in
theorem rightTranslate_extension_eq_localCharacter_smul {v : Pl F} {w : Pl L} (hv : PlaceLiesOverAlong₂ (algebraMap F L) v w) (hw : conjPlace L w ≠ w) (e : Fv F v ≃+* Fv L w)
    (he : Ex (algebraMap F L) e.toRingHom) {i : GLv (Fin 2) w →* U2 C} (hUv : ∀ g ∈ LocalUnitarySubgroup C w, g = i (pw C w g))
    (h : GLv (Fin 2) w) {f : FiniteAdelicGL2 F → ℂ} (hf : f ∈ σ) :
    SymplecticTransfer.rt (i h) (Psi χ dd zz f) = ((χ.loc w (GeneralLinearGroup.det h) : ℂˣ) : ℂ) • Psi χ dd zz (SymplecticTransfer.rt (localToFiniteAdelicGL2 v (aS e h)) f) := by
  have hg := spl_mem hmem hd hv hw e he h
  obtain ⟨h1, h2⟩ := unitaryComponent_splitElement hd hv hw e he h hg
  have hih : i h = ⟨_, hg⟩ := ((hUv _ (mem_localUnitarySubgroup_of_components_eq_one h2)).trans (by rw [h1])).symm
  rw [hih]
  have E1 := extension_rightTranslate χ (psi_ext χ hi hc hdz hP hf) (g := ⟨_, hg⟩) rfl
  have hcz : (χ.χ (1, C.u (splitPlaceScalarPart C h)) : ℂ)⁻¹ = (χ.loc w (GeneralLinearGroup.det h) : ℂ) := by
    rw [splitPlaceScalarPart, map_inv, adConj_unit_involutive, loc_eq]
    rw [show ((1 : (AutomorphicRepresentationsGL.RP L → ℝˣ) × (AutomorphicRepresentationsGL.CP L → ℂˣ)), (AutomorphicRepresentationsGL.localIdeleEmbedding₂ w (GeneralLinearGroup.det h)).2⁻¹) =
      ((1, (AutomorphicRepresentationsGL.localIdeleEmbedding₂ w (GeneralLinearGroup.det h)).2) : AutomorphicRepresentationsGL.IdeleGroup₃ L)⁻¹ by simp, map_inv, Units.val_inv_eq_inv_val, inv_inv]
  rw [hcz] at E1
  have hm := σ.smul_mem ((χ.loc w (GeneralLinearGroup.det h) : ℂˣ) : ℂ) (hσ (localToFiniteAdelicGL2 v (aS e h)) f hf)
  rw [ext_uniq χ (fun g => ⟨_, _, hdz g⟩) E1 (psi_ext χ hi hc hdz hP hm), map_smul]
include hi hc hdz hmem hd hσ hP in
theorem psi_eq {v : Pl F} {w : Pl L} (hv : PlaceLiesOverAlong₂ (algebraMap F L) v w) (hw : conjPlace L w ≠ w) (e : Fv F v ≃+* Fv L w)
    (he : Ex (algebraMap F L) e.toRingHom) {i : GLv (Fin 2) w →* U2 C} (hUv : ∀ g ∈ LocalUnitarySubgroup C w, g = i (pw C w g))
    {ρ : Rp (GLv (Fin 2) v)} (j₀ : ρ.Y →ₗ[ℂ] (FiniteAdelicGL2 F → ℂ)) (hj : ∀ y, j₀ y ∈ σ)
    (heq : ∀ a y, j₀ (ρ.π a y) = SymplecticTransfer.rt (localToFiniteAdelicGL2 v a) (j₀ y)) (h : GLv (Fin 2) w) (y : ρ.Y) :
    ((Psi χ dd zz).comp j₀) ((locU χ e ρ).π h y) = SymplecticTransfer.rt (i h) (((Psi χ dd zz).comp j₀) y) := by
  show Psi χ dd zz (j₀ (((χ.loc w (GeneralLinearGroup.det h) : ℂˣ) : ℂ) • ρ.π (aS e h) y)) = _
  rw [map_smul, map_smul, heq]
  exact (rightTranslate_extension_eq_localCharacter_smul χ hi hc hdz hmem hd hσ hP hv hw e he hUv h (hj y)).symm
include hi hc hdz hmem hd hσ hP in
theorem has_spl {v : Pl F} {w : Pl L} (hv : PlaceLiesOverAlong₂ (algebraMap F L) v w) (hw : conjPlace L w ≠ w) (e : Fv F v ≃+* Fv L w)
    (he : Ex (algebraMap F L) e.toRingHom) {i : GLv (Fin 2) w →* U2 C} (hUv : ∀ g ∈ LocalUnitarySubgroup C w, g = i (pw C w g))
    {ρ : Rp (GLv (Fin 2) v)} (hL : Loc σ v ρ) : Has i (Res C σ χ) (locU χ e ρ) := by
  obtain ⟨-, j₀, hj0, hjσ, hjeq⟩ := hL
  obtain ⟨y, hy⟩ : ∃ y, j₀ y ≠ 0 := by
    by_contra! H; exact hj0 (LinearMap.ext H)
  obtain ⟨x, hx⟩ : ∃ x, j₀ y x ≠ 0 := by
    by_contra! H; exact hy (funext H)
  obtain ⟨xv, hxv⟩ : ∃ xv, xv = localToFiniteAdelicGL2 v (SimpleTraceFormula.cp v x) := ⟨_, rfl⟩
  obtain ⟨x', hx'⟩ : ∃ x', x' = xv⁻¹ * x := ⟨_, rfl⟩
  have hcm : ∀ a, x' * localToFiniteAdelicGL2 v a = localToFiniteAdelicGL2 v a * x' := fun a => AutomorphicRepresentationsGL.Loc.gl_ext fun u => by
    by_cases hu : u = v
    · subst hu
      have : SimpleTraceFormula.cp u x' = 1 := by rw [hx', map_mul, map_inv, hxv, localComponent_localEmbedding, inv_mul_cancel]
      show SimpleTraceFormula.cp u (x' * localToFiniteAdelicGL2 u a) = SimpleTraceFormula.cp u (localToFiniteAdelicGL2 u a * x')
      rw [map_mul, map_mul, this, one_mul, mul_one]
    · show SimpleTraceFormula.cp u (x' * localToFiniteAdelicGL2 v a) = SimpleTraceFormula.cp u (localToFiniteAdelicGL2 v a * x')
      rw [map_mul, map_mul, localComponent_localEmbedding_of_ne₂ hu, one_mul, mul_one]
  let j₁ := (QuaternionJacquetLanglands.QuaternionInnerProduct.rtL x').comp j₀
  have hj1σ : ∀ y, j₁ y ∈ σ := fun y => hσ _ _ (hjσ y)
  have hjEquivariant : ∀ a y, j₁ (ρ.π a y) = SymplecticTransfer.rt (localToFiniteAdelicGL2 v a) (j₁ y) := fun a y => by
    show SymplecticTransfer.rt x' (j₀ (ρ.π a y)) = SymplecticTransfer.rt (localToFiniteAdelicGL2 v a) (SymplecticTransfer.rt x' (j₀ y))
    rw [hjeq]; funext g
    show j₀ y (g * x' * localToFiniteAdelicGL2 v a) = j₀ y (g * localToFiniteAdelicGL2 v a * x')
    rw [mul_assoc, hcm, ← mul_assoc]
  refine ⟨(Psi χ dd zz).comp j₁, fun h0 => ?_, fun y => psi_mem χ hi hc hdz hP (hj1σ y),
    psi_eq χ hi hc hdz hmem hd hσ hP hv hw e he hUv j₁ hj1σ hjEquivariant⟩
  have hG : xv ∈ NormDeterminantSubgroup F C := by
    refine ⟨(AutomorphicRepresentationsGL.localIdeleEmbedding₂ w (Units.map e.toRingHom.toMonoidHom (GeneralLinearGroup.det (SimpleTraceFormula.cp v x)))).2, ?_⟩
    show _ * C.u _ = bcI F L (GeneralLinearGroup.det xv)
    rw [hxv, QuaternionJacquetLanglands.OneDimensionalForms.det_localEmbeddingGL2, spl_key hd hv hw he]
    rfl
  have := eq_zero_on_normDeterminantSubgroup_of_extension_eq_zero hmem χ (psi_ext χ hi hc hdz hP (hj1σ y)) (LinearMap.congr_fun h0 y) xv hG
  apply hx
  have e2 : j₁ y xv = j₀ y x := by
    show j₀ y (xv * x') = _
    rw [hx', mul_inv_cancel_left]
  rw [← e2, this]
include hi hc hdz hmem hd hσ hP in
theorem isot_res_split_place {v : Pl F} {w : Pl L} (hv : PlaceLiesOverAlong₂ (algebraMap F L) v w) (hw : conjPlace L w ≠ w) (e : Fv F v ≃+* Fv L w)
    (he : Ex (algebraMap F L) e.toRingHom) {i : GLv (Fin 2) w →* U2 C} (hUv : ∀ g ∈ LocalUnitarySubgroup C w, g = i (pw C w g))
    {ρ : Rp (GLv (Fin 2) v)} (hI : IsIsotypic₂ (localToFiniteAdelicGL2 v) σ ρ) : IsIsotypic₂ i (Res C σ χ) (locU χ e ρ) := by
  unfold IsIsotypic₂
  rw [Res, Submodule.span_le]
  rintro Φ ⟨f, hf, hE⟩
  rw [ext_uniq χ (fun g => ⟨_, _, hdz g⟩) hE (psi_ext χ hi hc hdz hP hf)]
  have := Submodule.mem_map_of_mem (f := Psi χ dd zz) (hI hf)
  rw [Submodule.map_span] at this
  refine Submodule.span_mono ?_ this
  rintro _ ⟨f', ⟨j₀, hjσ, hjeq, y, rfl⟩, rfl⟩
  exact ⟨(Psi χ dd zz).comp j₀, fun y => psi_mem χ hi hc hdz hP (hjσ y),
    psi_eq χ hi hc hdz hmem hd hσ hP hv hw e he hUv j₀ hjσ hjeq, y, rfl⟩
end QuaternionJacquetLanglands.UnitaryRestriction
end
end
section
set_option linter.unusedSectionVars false
noncomputable section
namespace QuaternionJacquetLanglands.UnitaryRestriction
open scoped Classical
section avg
variable {H Y X X' : Type} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
  [AddCommGroup Y] [Module ℂ Y] [AddCommGroup X] [Module ℂ X] [AddCommGroup X'] [Module ℂ X']
theorem lvl (π : Representation ℂ H Y) (hπ : SymplecticTransfer.Smooth π) (A : Representation ℂ H X) (m : H →* ℂˣ)
    (hm : IsOpen (m.ker : Set H)) {f : X}
    (hf : f ∈ Submodule.span ℂ {x | ∃ j : Y →ₗ[ℂ] X, (∀ a y, j (π a y) = A a (j y)) ∧ ∃ y, x = j y}) :
    ∃ J : Subgroup H, IsOpen (J : Set H) ∧ J ≤ m.ker ∧ f ∈ Submodule.span ℂ {x | ∃ j : Y →ₗ[ℂ] X,
      (∀ a y, j (π a y) = A a (j y)) ∧ ∃ y, (∀ k ∈ J, π k y = y) ∧ x = j y} := by
  have hmono : ∀ {J J' : Subgroup H}, J' ≤ J → Submodule.span ℂ {x | ∃ j : Y →ₗ[ℂ] X,
      (∀ a y, j (π a y) = A a (j y)) ∧ ∃ y, (∀ k ∈ J, π k y = y) ∧ x = j y} ≤ Submodule.span ℂ {x | ∃ j : Y →ₗ[ℂ] X,
      (∀ a y, j (π a y) = A a (j y)) ∧ ∃ y, (∀ k ∈ J', π k y = y) ∧ x = j y} := fun {J J'} h =>
    Submodule.span_mono fun x ⟨j, hj, y, hy, e⟩ => ⟨j, hj, y, fun k hk => hy k (h hk), e⟩
  induction hf using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨j, hj, y, rfl⟩ := hx
    let S : Subgroup H :=
      { carrier := {k | π k y = y}
        mul_mem' := fun {a b} ha hb => by
          show π (a * b) y = y
          rw [map_mul, Module.End.mul_apply, show π b y = y from hb, show π a y = y from ha]
        one_mem' := by show π 1 y = y; simp
        inv_mem' := fun {a} ha => by
          show π a⁻¹ y = y
          conv_lhs => rw [← show π a y = y from ha, ← Module.End.mul_apply, ← map_mul, inv_mul_cancel]
          simp }
    exact ⟨m.ker ⊓ S, hm.inter (hπ y), inf_le_left, Submodule.subset_span ⟨j, hj, y, fun k hk => hk.2, rfl⟩⟩
  | zero => exact ⟨m.ker, hm, le_rfl, Submodule.zero_mem _⟩
  | add x y _ _ hx hy =>
    obtain ⟨J, a, b, c⟩ := hx
    obtain ⟨J', a', b', c'⟩ := hy
    exact ⟨J ⊓ J', a.inter a', inf_le_left.trans b, Submodule.add_mem _ (hmono inf_le_left c) (hmono inf_le_right c')⟩
  | smul r x _ hx =>
    obtain ⟨J, a, b, c⟩ := hx
    exact ⟨J, a, b, Submodule.smul_mem _ r c⟩
theorem avg (π : Representation ℂ H Y) (hπ : SymplecticTransfer.Smooth π) (A : Representation ℂ H X) (K : Subgroup H)
    (hK : IsCompact (K : Set H)) (m : H →* ℂˣ) (hm : IsOpen (m.ker : Set H)) (Ψ : X →ₗ[ℂ] X') {f : X}
    (hf : f ∈ Submodule.span ℂ {x | ∃ j : Y →ₗ[ℂ] X, (∀ a y, j (π a y) = A a (j y)) ∧ ∃ y, x = j y})
    (h0 : Ψ f ≠ 0) (hΨ : ∀ k ∈ K, Ψ ((m k : ℂ) • A k f) = Ψ f) :
    ∃ y : Y, y ≠ 0 ∧ ∀ k ∈ K, (m k : ℂ) • π k y = y := by
  obtain ⟨J, hJ, hJm, hfJ⟩ := lvl π hπ A m hm hf
  have : CompactSpace K := isCompact_iff_compactSpace.1 hK
  let K3 : Subgroup K := J.subgroupOf K
  have hK3 : IsOpen (K3 : Set K) := hJ.preimage continuous_subtype_val
  have : Finite (K ⧸ K3) := Subgroup.quotient_finite_of_isOpen K3 hK3
  let _ : Fintype (K ⧸ K3) := Fintype.ofFinite _
  let T : X →ₗ[ℂ] X := ∑ q : K ⧸ K3, ((m (q.out : K) : ℂˣ) : ℂ) • A (q.out : K)
  have hT : ∀ x, T x = ∑ q : K ⧸ K3, ((m (q.out : K) : ℂˣ) : ℂ) • A (q.out : K) x := fun x => by
    simp [T, LinearMap.sum_apply]
  have hTf : T f ≠ 0 := fun e => by
    have h1 : Ψ (T f) = (Fintype.card (K ⧸ K3) : ℂ) • Ψ f := by
      rw [hT, map_sum, Finset.sum_congr rfl fun q _ => hΨ _ (q.out : K).2]
      simp only [Finset.sum_const, Finset.card_univ]
      exact (Nat.cast_smul_eq_nsmul ℂ _ _).symm
    rw [e, map_zero] at h1
    have h2 : (Fintype.card (K ⧸ K3) : ℂ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
    exact h0 ((smul_eq_zero.1 h1.symm).resolve_left h2)
  obtain ⟨x, ⟨j, hj, y, hy, rfl⟩, hx⟩ : ∃ x ∈ {x | ∃ j : Y →ₗ[ℂ] X, (∀ a y, j (π a y) = A a (j y)) ∧
      ∃ y, (∀ k ∈ J, π k y = y) ∧ x = j y}, T x ≠ 0 := by
    by_contra! H
    exact hTf (Submodule.span_le (p := LinearMap.ker T).2 (fun x hx => H x hx) hfJ)
  let t : K → Y := fun a => ((m (a : K) : ℂˣ) : ℂ) • π (a : K) y
  have ht : ∀ a b : K, (a : K ⧸ K3) = b → t a = t b := fun a b e => by
    have h1 : a⁻¹ * b ∈ K3 := QuotientGroup.eq.1 e
    have h2 : ((a⁻¹ * b : K) : H) ∈ J := h1
    have h3 : (b : H) = a * ((a⁻¹ * b : K) : H) := by simp
    have h4 : m ((a⁻¹ * b : K) : H) = 1 := hJm h2
    show ((m (a : K) : ℂˣ) : ℂ) • π (a : K) y = ((m (b : K) : ℂˣ) : ℂ) • π (b : K) y
    rw [h3, map_mul, h4, mul_one, map_mul, Module.End.mul_apply, hy _ h2]
  let P : Y := ∑ q : K ⧸ K3, t q.out
  have hP : j P = T (j y) := by
    rw [hT, map_sum]
    refine Finset.sum_congr rfl fun q _ => ?_
    show j (((m (q.out : K) : ℂˣ) : ℂ) • π (q.out : K) y) = _
    rw [map_smul, hj]
  refine ⟨P, fun e => hx (by rw [← hP, e, map_zero]), fun k hk => ?_⟩
  let k' : K := ⟨k, hk⟩
  have e1 : ∀ a : K, ((m k : ℂˣ) : ℂ) • π k (t a) = t (k' * a) := fun a => by
    show ((m k : ℂˣ) : ℂ) • π k (((m (a : K) : ℂˣ) : ℂ) • π (a : K) y) =
      ((m (k * (a : K)) : ℂˣ) : ℂ) • π (k * (a : K)) y
    rw [map_smul, smul_smul, map_mul m, Units.val_mul, map_mul π, Module.End.mul_apply]
  have e2 : ∀ q : K ⧸ K3, t (k' * q.out) = t (k' • q).out := fun q => ht _ _ (by
    rw [QuotientGroup.out_eq']
    conv_rhs => rw [← QuotientGroup.out_eq' q]
    rfl)
  show ((m k : ℂˣ) : ℂ) • π k (∑ q : K ⧸ K3, t q.out) = ∑ q : K ⧸ K3, t q.out
  rw [map_sum, Finset.smul_sum, Finset.sum_congr rfl fun q _ => (e1 q.out).trans (e2 q)]
  exact Equiv.sum_comp (MulAction.toPerm k') (fun q : K ⧸ K3 => t q.out)
end avg
end QuaternionJacquetLanglands.UnitaryRestriction
end
end
section
open scoped NumberField Classical Topology
open NumberField Matrix Filter Topology WithZero
open AutomorphicComparison (Rp GLv)
open AdelicSymplecticBasics (Pl Fv)
open AutomorphyLiftingStatement (conjPlace AdConj)
open AutomorphicRepresentationsGL (FiniteAdeles₄ Hecke)
open WeilDeligneTheory.F WeilDeligneTheory.A UnitaryTraceComparison.CMClassFieldTheory DefiniteUnitaryGroup
set_option linter.unusedSectionVars false
noncomputable section
namespace QuaternionJacquetLanglands.UnitaryRestriction
variable {F L : Type} [Field F] [NumberField F] [Field L] [NumberField L] [IsCMField L] [Algebra F L]
  {C : AdConj L}
theorem snd_localIdele_mul {K : Type} [Field K] [NumberField K] (w : Pl K) (a b : (Fv K w)ˣ) :
    (AutomorphicRepresentationsGL.localIdeleEmbedding₂ w (a * b)).2 = (AutomorphicRepresentationsGL.localIdeleEmbedding₂ w a).2 * (AutomorphicRepresentationsGL.localIdeleEmbedding₂ w b).2 := by
  refine Units.ext (IsDedekindDomain.FiniteAdeleRing.ext _ fun u => ?_)
  rw [Units.val_mul, ad_mul]
  by_cases h : u = w
  · subst h; rw [localIdele_apply_self, localIdele_apply_self, localIdele_apply_self, Units.val_mul]
  · rw [localIdele_apply_of_ne h, localIdele_apply_of_ne h, localIdele_apply_of_ne h, mul_one]
theorem jI_one_finite_component {K : Type} [Field K] [NumberField K] (w : Pl K) : (AutomorphicRepresentationsGL.localIdeleEmbedding₂ w (1 : (Fv K w)ˣ)).2 = 1 := by
  refine Units.ext (IsDedekindDomain.FiniteAdeleRing.ext _ fun u => ?_)
  by_cases h : u = w
  · subst h; rw [localIdele_apply_self]; rfl
  · rw [localIdele_apply_of_ne h]; rfl
theorem jI_finite_component_inj {K : Type} [Field K] [NumberField K] {w : Pl K} {a b : (Fv K w)ˣ}
    (h : (AutomorphicRepresentationsGL.localIdeleEmbedding₂ w a).2 = (AutomorphicRepresentationsGL.localIdeleEmbedding₂ w b).2) : a = b := Units.ext (by
  rw [← localIdele_apply_self w a, ← localIdele_apply_self w b, h])
theorem val_snd_localIdele_eq_one_add_single {K : Type} [Field K] [NumberField K] (w : Pl K) (z : (Fv K w)ˣ) :
    ((AutomorphicRepresentationsGL.localIdeleEmbedding₂ w z).2 : FiniteAdeles₄ K) = 1 + singleTerm₂ w (z.val - 1) := by
  refine IsDedekindDomain.FiniteAdeleRing.ext _ fun u => ?_
  rw [ad_add]
  by_cases h : u = w
  · subst h; rw [localIdele_apply_self, singleAdele_apply_self]; show _ = 1 + _; ring
  · rw [localIdele_apply_of_ne h, singleAdele_apply_of_ne h]; show _ = 1 + 0; rw [add_zero]
theorem continuous_snd_localIdele {K : Type} [Field K] [NumberField K] (w : Pl K) : Continuous fun z : (Fv K w)ˣ => (AutomorphicRepresentationsGL.localIdeleEmbedding₂ w z).2 := by
  refine Units.continuous_iff.2 ⟨?_, ?_⟩
  · have : (Units.val ∘ fun z : (Fv K w)ˣ => (AutomorphicRepresentationsGL.localIdeleEmbedding₂ w z).2) = fun z => 1 + singleTerm₂ w (z.val - 1) :=
      funext fun z => val_snd_localIdele_eq_one_add_single w z
    rw [this]
    exact continuous_const.add ((continuous_singleAdele w).comp (Units.continuous_val.sub continuous_const))
  · have : (fun z : (Fv K w)ˣ => ((AutomorphicRepresentationsGL.localIdeleEmbedding₂ w z).2⁻¹ : (FiniteAdeles₄ K)ˣ).val) = fun z => 1 + singleTerm₂ w ((z⁻¹).val - 1) :=
      funext fun z => val_snd_localIdele_eq_one_add_single w z⁻¹
    show Continuous fun z : (Fv K w)ˣ => ((AutomorphicRepresentationsGL.localIdeleEmbedding₂ w z).2⁻¹ : (FiniteAdeles₄ K)ˣ).val
    rw [this]
    exact continuous_const.add ((continuous_singleAdele w).comp
      ((Units.continuous_val.comp continuous_inv).sub continuous_const))
def localNormAtFixedPlace (C : AdConj L) {w : Pl L} (hu : conjPlace L w = w) : (Fv L w)ˣ →* (Fv L w)ˣ := MonoidHom.id _ * cwU C hu
theorem localNormAtFixedPlace_apply {w : Pl L} (hu : conjPlace L w = w) (z) : localNormAtFixedPlace C hu z = z * cwU C hu z := rfl
theorem localIdele_mul_conj_eq_localIdele_norm {w : Pl L} (hu : conjPlace L w = w) (z : (Fv L w)ˣ) :
    (AutomorphicRepresentationsGL.localIdeleEmbedding₂ w z).2 * C.u (AutomorphicRepresentationsGL.localIdeleEmbedding₂ w z).2 = (AutomorphicRepresentationsGL.localIdeleEmbedding₂ w (localNormAtFixedPlace C hu z)).2 := by
  rw [adConj_unit_jI hu, localNormAtFixedPlace_apply, snd_localIdele_mul]
theorem valuation_localNormAtFixedPlace {w : Pl L} (hu : conjPlace L w = w) (z : (Fv L w)ˣ) :
    Valued.v (localNormAtFixedPlace C hu z).val = Valued.v z.val ^ 2 := by
  rw [localNormAtFixedPlace_apply, Units.val_mul, map_mul, sq]
  exact congrArg _ (valuation_localConj C hu z.val)
variable [IsTotallyReal F]
theorem ideleBaseChange_localIdele (hd : Module.finrank F L = 2) {w : Pl L} (hu : conjPlace L w = w) {v : Pl F} (hv : PlaceLiesOverAlong₂ (algebraMap F L) v w)
    {f₀ : Fv F v →+* Fv L w} (hf : Ex (algebraMap F L) f₀) (t : (Fv F v)ˣ) :
    bcI F L (AutomorphicRepresentationsGL.localIdeleEmbedding₂ v t).2 = (AutomorphicRepresentationsGL.localIdeleEmbedding₂ w (Units.map f₀.toMonoidHom t)).2 := by
  refine Units.ext (IsDedekindDomain.FiniteAdeleRing.ext _ fun u => ?_)
  by_cases h : u = w
  · subst h; rw [ideleBaseChange_localIdele_apply_of_over hf hv, localIdele_apply_self]; rfl
  · have h3 : und (algebraMap F L) u ≠ v := fun e3 => by
      rcases place_over_eq_or_eq_conj hd hv (e3 ▸ liesOver_placeBelow₂ _ u) with h4 | h4
      · exact h h4
      · exact h (h4.trans hu)
    rw [ideleBaseChange_localIdele_apply_of_not_over h3, localIdele_apply_of_ne h]
theorem in_eq (hd : Module.finrank F L = 2) {w : Pl L} (hu : conjPlace L w = w) {v : Pl F} (hv : PlaceLiesOverAlong₂ (algebraMap F L) v w)
    {f₀ : Fv F v →+* Fv L w} (hf : Ex (algebraMap F L) f₀) {z : (Fv L w)ˣ} {t : (Fv F v)ˣ}
    (h : (AutomorphicRepresentationsGL.localIdeleEmbedding₂ w z).2 * C.u (AutomorphicRepresentationsGL.localIdeleEmbedding₂ w z).2 = bcI F L (AutomorphicRepresentationsGL.localIdeleEmbedding₂ v t).2) : localNormAtFixedPlace C hu z = Units.map f₀.toMonoidHom t :=
  jI_finite_component_inj (by rw [← localIdele_mul_conj_eq_localIdele_norm hu, h, ideleBaseChange_localIdele hd hu hv hf])
theorem localConj_apply_of_base {w : Pl L} (hu : conjPlace L w = w) {v : Pl F} {f₀ : Fv F v →+* Fv L w}
    (hf : Ex (algebraMap F L) f₀) (x : Fv F v) : cw C hu (f₀ x) = f₀ x := by
  have e2 : Ex (starRingEnd L) (cw C hu) := ⟨continuous_localConj _ _, cw_algebraMap_eq_algebraMap_star _ _⟩
  have e3 := e2.comp hf
  rw [show (starRingEnd L).comp (algebraMap F L) = algebraMap F L from RingHom.ext QuaternionJacquetLanglands.AdelicConjugation₂.star_alg] at e3
  exact RingHom.congr_fun (e3.uniq hf) x
theorem exists_unit_localNormAtFixedPlace_eq (hU : UnitarySimilitudeShimura.Unr L) {w : Pl L} (hu : conjPlace L w = w) {v : Pl F} (hv : PlaceLiesOverAlong₂ (algebraMap F L) v w)
    {f₀ : Fv F v →+* Fv L w} (hf : Ex (algebraMap F L) f₀) {t : (Fv F v)ˣ} (ht : Valued.v t.val = 1) :
    ∃ z : (Fv L w)ˣ, Valued.v z.val = 1 ∧ localNormAtFixedPlace C hu z = Units.map f₀.toMonoidHom t := by
  obtain ⟨r, r0, hr⟩ := hf.val hv
  have hs : Valued.v (f₀ t.val) = 1 := by rw [hr, ht, one_pow]
  have h0 : f₀ t.val ≠ 0 := (map_ne_zero f₀).2 t.ne_zero
  obtain ⟨x, hx⟩ := loc_norm C hU hu (f₀ t.val) h0 (localConj_apply_of_base hu hf _) (by rw [hs, log_one]; exact Even.zero)
  have x0 : x ≠ 0 := by
    rintro rfl
    exact h0 (by rw [← hx, mul_zero])
  have hxv : Valued.v x = 1 := by
    have := congrArg Valued.v hx
    rw [map_mul, valuation_localConj, hs, ← sq] at this
    exact (pow_eq_one_iff_left two_ne_zero).1 this
  refine ⟨Units.mk0 x x0, hxv, Units.ext ?_⟩
  show x * cw C hu x = f₀ t.val
  rw [mul_comm, hx]
end QuaternionJacquetLanglands.UnitaryRestriction
end
end
section
open scoped NumberField Classical Topology
open NumberField Matrix Filter Topology WithZero
open AutomorphicComparison (Rp GLv)
open AdelicSymplecticBasics (Pl Fv)
open AutomorphyLiftingStatement (conjPlace AdConj)
open AutomorphicRepresentationsGL (FiniteAdeles₄ Hecke)
open WeilDeligneTheory.F WeilDeligneTheory.A UnitaryTraceComparison.CMClassFieldTheory DefiniteUnitaryGroup
set_option linter.unusedSectionVars false
noncomputable section
namespace QuaternionJacquetLanglands.UnitaryRestriction
variable {F L : Type} [Field F] [NumberField F] [Field L] [NumberField L] [IsCMField L] [Algebra F L]
  {C : AdConj L} [IsTotallyReal F]
theorem near (hU : UnitarySimilitudeShimura.Unr L) (hd : Module.finrank F L = 2) (χ : Hecke L)
    (h5 : ∀ V ∈ 𝓝 (1 : (FiniteAdeles₄ L)ˣ), ∃ V' ∈ 𝓝 (1 : (FiniteAdeles₄ F)ˣ), ∀ t ∈ V', (∃ z, bcI F L t = z * C.u z) →
      ∃ z ∈ V, bcI F L t = z * C.u z)
    {w : Pl L} (hu : conjPlace L w = w) {v : Pl F} (hv : PlaceLiesOverAlong₂ (algebraMap F L) v w)
    {f₀ : Fv F v →+* Fv L w} (hf : Ex (algebraMap F L) f₀) :
    ∃ O : Set (Fv F v)ˣ, IsOpen O ∧ 1 ∈ O ∧ ∀ t ∈ O, Valued.v t.val = 1 ∧
      ∃ z : (Fv L w)ˣ, localNormAtFixedPlace C hu z = Units.map f₀.toMonoidHom t ∧ χ.loc w z = 1 := by
  obtain ⟨U, hU0, hU1, hχ⟩ := hecke_trivial_on_nhds_one_finiteIdeles χ
  let ew : (FiniteAdeles₄ L)ˣ →* (Fv L w)ˣ := Units.map (AutomorphicRepresentationsGL.ev w).toMonoidHom
  have hew : Continuous ew := Continuous.units_map _ (cont_eval w)
  let p : (FiniteAdeles₄ L)ˣ → (FiniteAdeles₄ L)ˣ := fun a => (AutomorphicRepresentationsGL.localIdeleEmbedding₂ w (ew a)).2
  have hp : Continuous p := (continuous_snd_localIdele w).comp hew
  have hV : p ⁻¹' U ∈ 𝓝 (1 : (FiniteAdeles₄ L)ˣ) :=
    (hU0.preimage hp).mem_nhds (by show (AutomorphicRepresentationsGL.localIdeleEmbedding₂ w (ew 1)).2 ∈ U; rw [map_one, jI_one_finite_component]; exact hU1)
  obtain ⟨V', hV', h⟩ := h5 _ hV
  have hO1 : IsOpen {x : (Fv F v)ˣ | Valued.v x.val ≤ 1 ∧ Valued.v (x⁻¹).val ≤ 1} :=
    ((int_open v).preimage Units.continuous_val).inter
      ((int_open v).preimage (Units.continuous_val.comp continuous_inv))
  refine ⟨_ ∩ (fun x => (AutomorphicRepresentationsGL.localIdeleEmbedding₂ v x).2) ⁻¹' interior V', hO1.inter (isOpen_interior.preimage (continuous_snd_localIdele v)),
    ⟨by simp, ?_⟩, ?_⟩
  · show (AutomorphicRepresentationsGL.localIdeleEmbedding₂ v 1).2 ∈ interior V'
    rw [jI_one_finite_component]; exact mem_interior_iff_mem_nhds.2 hV'
  rintro t ⟨⟨a, b⟩, c⟩
  have ht : Valued.v t.val = 1 := by
    refine le_antisymm a ?_
    have e : Valued.v t.val * Valued.v (t⁻¹).val = 1 := by rw [← map_mul, Units.mul_inv, map_one]
    calc (1 : _) = Valued.v t.val * Valued.v (t⁻¹).val := e.symm
      _ ≤ Valued.v t.val * 1 := by gcongr
      _ = _ := mul_one _
  refine ⟨ht, ?_⟩
  obtain ⟨z₀, -, hz₀⟩ := exists_unit_localNormAtFixedPlace_eq (C := C) hU hu hv hf ht
  obtain ⟨z, hzV, e⟩ := h _ (interior_subset c) ⟨(AutomorphicRepresentationsGL.localIdeleEmbedding₂ w z₀).2, by
    rw [ideleBaseChange_localIdele hd hu hv hf, localIdele_mul_conj_eq_localIdele_norm hu, hz₀]⟩
  refine ⟨ew z, Units.ext ?_, ?_⟩
  · have := congrArg (fun a : (FiniteAdeles₄ L)ˣ => a.val w) e
    simp only at this
    rw [ideleBaseChange_localIdele hd hu hv hf, localIdele_apply_self, Units.val_mul, ad_mul] at this
    show (z.val w) * cw C hu (z.val w) = _
    rw [← c_apply C hu]
    exact this.symm
  · rw [loc_eq]; exact hχ _ hzV
theorem ex_mu (hU : UnitarySimilitudeShimura.Unr L) (χ : Hecke L) {w : Pl L} (hu : conjPlace L w = w) {v : Pl F} (hv : PlaceLiesOverAlong₂ (algebraMap F L) v w)
    {f₀ : Fv F v →+* Fv L w} (hf : Ex (algebraMap F L) f₀)
    (htriv : ∀ z : (Fv L w)ˣ, Valued.v z.val = 1 → localNormAtFixedPlace C hu z = 1 → χ.loc w z = 1)
    {O : Set (Fv F v)ˣ} (hO : IsOpen O) (hO1 : 1 ∈ O) (hn : ∀ t ∈ O, Valued.v t.val = 1 ∧
      ∃ z : (Fv L w)ˣ, localNormAtFixedPlace C hu z = Units.map f₀.toMonoidHom t ∧ χ.loc w z = 1) :
    ∃ μ : (Fv F v)ˣ →* ℂˣ, IsOpen (μ.ker : Set (Fv F v)ˣ) ∧ Continuous μ ∧ ∀ (z : (Fv L w)ˣ) t, Valued.v z.val = 1 →
      localNormAtFixedPlace C hu z = Units.map f₀.toMonoidHom t → χ.loc w z = μ t := by
  obtain ⟨r, r0, hr⟩ := hf.val hv
  obtain ⟨x₀, hx₀⟩ := v.valuedAdicCompletion_surjective F (exp (-1 : ℤ))
  have hx0 : x₀ ≠ 0 := by
    rintro rfl
    exact exp_ne_zero (hx₀.symm.trans (map_zero _))
  let ϖ : (Fv F v)ˣ := Units.mk0 x₀ hx0
  let ord : (Fv F v)ˣ → ℤ := fun x => log (Valued.v x.val)
  have hord : ∀ x y, ord (x * y) = ord x + ord y := fun x y => by
    show log (Valued.v (x * y).val) = _
    rw [Units.val_mul, map_mul, log_mul (by simp) (by simp)]
  let rr : (Fv F v)ˣ → (Fv F v)ˣ := fun x => x * ϖ ^ ord x
  have hrr : ∀ x y, rr (x * y) = rr x * rr y := fun x y => by
    show x * y * ϖ ^ ord (x * y) = x * ϖ ^ ord x * (y * ϖ ^ ord y)
    rw [hord, _root_.zpow_add]
    simp only [mul_assoc, mul_left_comm, mul_comm]
  have hvr : ∀ x, Valued.v (rr x).val = 1 := fun x => by
    show Valued.v (x * ϖ ^ ord x).val = 1
    have e : Valued.v x.val = exp (ord x) := (exp_log (by simp)).symm
    rw [Units.val_mul, map_mul, Units.val_zpow_eq_zpow_val, map_zpow₀, show ((ϖ : (Fv F v)ˣ) : Fv F v) = x₀ from rfl,
      hx₀, e, ← WithZero.exp_zsmul, ← WithZero.exp_add]
    simp
  have huni : ∀ z z' : (Fv L w)ˣ, Valued.v z.val = 1 → Valued.v z'.val = 1 → localNormAtFixedPlace C hu z = localNormAtFixedPlace C hu z' →
      χ.loc w z = χ.loc w z' := fun z z' a b e => by
    have := htriv (z * z'⁻¹) (by
      rw [Units.val_mul, map_mul, a, one_mul, Units.val_inv_eq_inv_val, map_inv₀, b, inv_one]) (by
      rw [map_mul, map_inv, e, mul_inv_cancel])
    rw [map_mul, map_inv, mul_inv_eq_one] at this
    exact this
  choose zc h1 h2 using fun x => exists_unit_localNormAtFixedPlace_eq (C := C) hU hu hv hf (hvr x)
  let μ : (Fv F v)ˣ →* ℂˣ := MonoidHom.mk' (fun x => χ.loc w (zc x)) fun x y => by
    have := huni (zc (x * y)) (zc x * zc y) (h1 _) (by rw [Units.val_mul, map_mul, h1, h1, one_mul]) (by
      rw [h2, hrr, map_mul, map_mul (localNormAtFixedPlace C hu), h2, h2])
    rw [this, map_mul]
  have hval : ∀ (z : (Fv L w)ˣ) t, Valued.v z.val = 1 → localNormAtFixedPlace C hu z = Units.map f₀.toMonoidHom t →
      χ.loc w z = μ t := fun z t a e => by
    have ht : Valued.v t.val = 1 := by
      have h3 : Valued.v (localNormAtFixedPlace C hu z).val = 1 := by rw [valuation_localNormAtFixedPlace, a, one_pow]
      rw [e] at h3
      have h4 : Valued.v (f₀ t.val) = 1 := h3
      rw [hr] at h4
      exact (pow_eq_one_iff_left r0).1 h4
    have h5 : rr t = t := by
      show t * ϖ ^ ord t = t
      have : ord t = 0 := by show log (Valued.v t.val) = 0; rw [ht, log_one]
      rw [this, zpow_zero, mul_one]
    have := h2 t
    rw [h5] at this
    exact huni _ _ a (h1 t) (e.trans this.symm)
  have hker : ∀ t ∈ O, μ t = 1 := fun t ht => by
    obtain ⟨a, z, e, b⟩ := hn t ht
    have hz : Valued.v z.val = 1 := by
      have h3 := valuation_localNormAtFixedPlace (C := C) hu z
      rw [e] at h3
      have h4 : Valued.v (f₀ t.val) = Valued.v z.val ^ 2 := h3
      rw [hr, a, one_pow] at h4
      exact (pow_eq_one_iff_left two_ne_zero).1 h4.symm
    rw [← hval z t hz e, b]
  refine ⟨μ, Subgroup.isOpen_of_mem_nhds _ (g := 1) (Filter.mem_of_superset (hO.mem_nhds hO1) hker),
    QuaternionJacquetLanglands.FixedVectorFiniteness.cont_of_ker μ hO hO1 hker, hval⟩
end QuaternionJacquetLanglands.UnitaryRestriction
end
end
section
open scoped NumberField Classical Topology
open NumberField Matrix Filter Topology WithZero
open AutomorphicComparison (Rp GLv)
open AdelicSymplecticBasics (Pl Fv)
open AutomorphyLiftingStatement (conjPlace AdConj)
open AutomorphicRepresentationsGL (FiniteAdeles₄ Hecke)
open WeilDeligneTheory.F WeilDeligneTheory.A UnitaryTraceComparison.CMClassFieldTheory DefiniteUnitaryGroup
set_option linter.unusedSectionVars false
noncomputable section
namespace QuaternionJacquetLanglands.UnitaryRestriction
variable {F L : Type} [Field F] [NumberField F] [Field L] [NumberField L] [IsCMField L] [Algebra F L]
  {C : AdConj L} {Q : Quat F}
theorem map_mem_integralGL2 {v : Pl F} {w : Pl L} {f₀ : Fv F v →+* Fv L w} (hf : Ex (algebraMap F L) f₀)
    (hv : PlaceLiesOverAlong₂ (algebraMap F L) v w) {k : GLv (Fin 2) v} (hk : k ∈ SymplecticTransfer.IntegralGLSubgroup v (Fin 2)) :
    GeneralLinearGroup.map f₀ k ∈ SymplecticTransfer.IntegralGLSubgroup w (Fin 2) := by
  have hI : ∀ g : GLv (Fin 2) v, SymplecticTransfer.IsIntegralMatrix₃ v g.val → SymplecticTransfer.IsIntegralMatrix₃ w (GeneralLinearGroup.map f₀ g).val := fun g h i j =>
    Valued.toNormedField.norm_le_one_iff.2 (ex_le hf hv (Valued.toNormedField.norm_le_one_iff.1 (h i j)))
  have : SymplecticTransfer.IntegralGLSubgroup v (Fin 2) ≤ (SymplecticTransfer.IntegralGLSubgroup w (Fin 2)).comap (GeneralLinearGroup.map f₀) :=
    (Subgroup.closure_le _).2 fun g hg => Subgroup.subset_closure ⟨hI g hg.1, by
      rw [← map_inv]; exact hI _ hg.2⟩
  exact this hk
theorem scalar_mem_integralGL2 {w : Pl L} {z : (Fv L w)ˣ} (hz : Valued.v z.val = 1) : sc z ∈ SymplecticTransfer.IntegralGLSubgroup w (Fin 2) := by
  have hI : ∀ z : (Fv L w)ˣ, Valued.v z.val = 1 → SymplecticTransfer.IsIntegralMatrix₃ w (sc z).val := fun z h i j => by
    rw [sc_apply]
    split_ifs
    · exact Valued.toNormedField.norm_le_one_iff.2 h.le
    · simp
  refine Subgroup.subset_closure ⟨hI z hz, ?_⟩
  rw [← map_inv]
  exact hI _ (by rw [Units.val_inv_eq_inv_val, map_inv₀, hz, inv_one])
theorem continuous_det_localGL2 (v : Pl F) : Continuous (GeneralLinearGroup.det : GLv (Fin 2) v → (Fv F v)ˣ) :=
  Units.continuous_iff.2 ⟨Continuous.matrix_det Units.continuous_val,
    Continuous.matrix_det (Units.continuous_val.comp continuous_inv)⟩
def rtA (v : Pl F) : Representation ℂ (GLv (Fin 2) v) (FiniteAdelicGL2 F → ℂ) where
  toFun a := QuaternionJacquetLanglands.QuaternionInnerProduct.rtL (localToFiniteAdelicGL2 v a)
  map_one' := by
    ext f x
    show f (x * localToFiniteAdelicGL2 v 1) = f x
    rw [map_one, mul_one]
  map_mul' a b := by
    ext f x
    show f (x * localToFiniteAdelicGL2 v (a * b)) = f (x * localToFiniteAdelicGL2 v a * localToFiniteAdelicGL2 v b)
    rw [map_mul, mul_assoc]
variable [IsTotallyReal F]
theorem in_mem (hmem : ∀ (d : FiniteAdelicGL2 F) (z : (FiniteAdeles₄ L)ˣ), bc F L d * sc z ∈ U2 C ↔
    bcI F L (GeneralLinearGroup.det d) * (z * C.u z) = 1) (hd : Module.finrank F L = 2) {w : Pl L} (hu : conjPlace L w = w)
    {v : Pl F} (hv : PlaceLiesOverAlong₂ (algebraMap F L) v w) {f₀ : Fv F v →+* Fv L w} (hf : Ex (algebraMap F L) f₀)
    {k : GLv (Fin 2) v} {z : (Fv L w)ˣ} (hn : localNormAtFixedPlace C hu z = Units.map f₀.toMonoidHom (GeneralLinearGroup.det k)⁻¹) :
    bc F L (localToFiniteAdelicGL2 v k) * sc (AutomorphicRepresentationsGL.localIdeleEmbedding₂ w z).2 ∈ U2 C := by
  rw [hmem, QuaternionJacquetLanglands.OneDimensionalForms.det_localEmbeddingGL2, ideleBaseChange_localIdele hd hu hv hf, localIdele_mul_conj_eq_localIdele_norm hu, hn, ← snd_localIdele_mul, ← map_mul, mul_inv_cancel, map_one, jI_one_finite_component]
theorem in_J (hKU : ∀ g, g ∈ IntegralUnitaryLevel C ↔ ∀ w, pw C w g ∈ SymplecticTransfer.IntegralGLSubgroup w (Fin 2)) (hd : Module.finrank F L = 2)
    {w : Pl L} (hu : conjPlace L w = w)
    {v : Pl F} (hv : PlaceLiesOverAlong₂ (algebraMap F L) v w) {f₀ : Fv F v →+* Fv L w} (hf : Ex (algebraMap F L) f₀)
    {k : GLv (Fin 2) v} (hk : k ∈ SymplecticTransfer.IntegralGLSubgroup v (Fin 2)) {z : (Fv L w)ˣ} (hz : Valued.v z.val = 1)
    (hg : bc F L (localToFiniteAdelicGL2 v k) * sc (AutomorphicRepresentationsGL.localIdeleEmbedding₂ w z).2 ∈ U2 C) : (⟨_, hg⟩ : U2 C) ∈ LocalUnitarySubgroup C w ⊓ IntegralUnitaryLevel C := by
  have h1 : ∀ u, u ≠ w → pw C u ⟨_, hg⟩ = 1 := fun u h => by
    show SimpleTraceFormula.cp u (bc F L (localToFiniteAdelicGL2 v k) * sc (AutomorphicRepresentationsGL.localIdeleEmbedding₂ w z).2) = 1
    have h3 : und (algebraMap F L) u ≠ v := fun e3 => by
      rcases place_over_eq_or_eq_conj hd hv (e3 ▸ liesOver_placeBelow₂ _ u) with h4 | h4
      · exact h h4
      · exact h (h4.trans hu)
    rw [map_mul, localComponent_baseChange₂ (ex_algebraMap_fu u) (liesOver_placeBelow₂ _ u), localComponent_localEmbedding_of_ne₂ h3, map_one, localComponent_scalar, eval_localIdele_of_ne₃ h, map_one, mul_one]
  have h2 : pw C w ⟨_, hg⟩ = GeneralLinearGroup.map f₀ k * sc z := by
    show SimpleTraceFormula.cp w (bc F L (localToFiniteAdelicGL2 v k) * sc (AutomorphicRepresentationsGL.localIdeleEmbedding₂ w z).2) = _
    rw [map_mul, localComponent_baseChange₂ hf hv, localComponent_localEmbedding, localComponent_scalar]
    congr 2
    exact Units.ext (localIdele_apply_self w z)
  refine ⟨mem_localUnitarySubgroup_of_components_eq_one fun u a _ => h1 u a, (hKU _).2 fun u => ?_⟩
  by_cases e : u = w
  · subst e
    rw [h2]
    exact mul_mem (map_mem_integralGL2 hf hv hk) (scalar_mem_integralGL2 hz)
  · rw [h1 u e]; exact one_mem _
theorem inert_sph (hB : AdelicConjugationConditions C Q) (hd : Module.finrank F L = 2)
    (hKU : ∀ g, g ∈ IntegralUnitaryLevel C ↔ ∀ w, pw C w g ∈ SymplecticTransfer.IntegralGLSubgroup w (Fin 2)) (hU : UnitarySimilitudeShimura.Unr L) (χ : Hecke L)
    {dd : U2 C → FiniteAdelicGL2 F} {zz : U2 C → (FiniteAdeles₄ L)ˣ} (hdz : ∀ g : U2 C, g.1 = bc F L (dd g) * sc (zz g))
    {σ : Submodule ℂ (FiniteAdelicGL2 F → ℂ)} (hσ : ∀ g, ∀ f ∈ σ, SymplecticTransfer.rt g f ∈ σ)
    (hP : ∀ f ∈ σ, ∀ (t : (FiniteAdeles₄ F)ˣ) x, (χ.χ (1, bcI F L t) : ℂ) * f (x * sc t) = f x)
    (hG : ∀ v ρ, Loc σ v ρ → IsIsotypic₂ (localToFiniteAdelicGL2 v) σ ρ) (hρ : ∀ v, ∃ ρ, Loc σ v ρ) {w : Pl L} (hu : conjPlace L w = w)
    {Φ : U2 C → ℂ} (hΦ : ∃ f ∈ σ, Ext F C χ f Φ) (h0 : Φ ≠ 0) (hfix : ∀ k ∈ LocalUnitarySubgroup C w ⊓ IntegralUnitaryLevel C, SymplecticTransfer.rt k Φ = Φ) :
    InSph C σ χ w := by
  obtain ⟨-, -, hi, hc, h5, -, hmem, -, -, -⟩ := hB
  obtain ⟨f, hfσ, hE⟩ := hΦ
  have hΦe : Φ = Psi χ dd zz f := ext_uniq χ (fun g => ⟨_, _, hdz g⟩) hE (psi_ext χ hi hc hdz hP hfσ)
  obtain ⟨v, hv⟩ : ∃ v, PlaceLiesOverAlong₂ (algebraMap F L) v w := ⟨_, liesOver_placeBelow₂ _ w⟩
  obtain ⟨f₀, hf₀⟩ := hv.ex
  obtain ⟨ρ, hL⟩ := hρ v
  have key : ∀ {k : GLv (Fin 2) v} (_ : k ∈ SymplecticTransfer.IntegralGLSubgroup v (Fin 2)) {z : (Fv L w)ˣ} (_ : Valued.v z.val = 1)
      (_ : localNormAtFixedPlace C hu z = Units.map f₀.toMonoidHom (GeneralLinearGroup.det k)⁻¹),
      Ext F C χ ((χ.χ (1, C.u (AutomorphicRepresentationsGL.localIdeleEmbedding₂ w z).2) : ℂ)⁻¹ • SymplecticTransfer.rt (localToFiniteAdelicGL2 v k) f) Φ := fun {k} hk {z} hz hn => by
    have hg := in_mem hmem hd hu hv hf₀ hn
    have e := extension_rightTranslate χ hE (g := ⟨_, hg⟩) rfl
    rwa [hfix _ (in_J hKU hd hu hv hf₀ hk hz hg)] at e
  have htriv : ∀ z : (Fv L w)ˣ, Valued.v z.val = 1 → localNormAtFixedPlace C hu z = 1 → χ.loc w z = 1 := fun z hz hn => by
    have hn' : localNormAtFixedPlace C hu z = Units.map f₀.toMonoidHom (GeneralLinearGroup.det (1 : GLv (Fin 2) v))⁻¹ := by
      rw [hn, map_one, inv_one, map_one]
    have e := key (one_mem _) hz hn'
    obtain ⟨x, hx⟩ : ∃ x, Φ x ≠ 0 := by
      by_contra! H; exact h0 (funext H)
    have e1 := e x (dd x) (zz x) (hdz x)
    have e2 := hE x (dd x) (zz x) (hdz x)
    have hr : SymplecticTransfer.rt (localToFiniteAdelicGL2 v (1 : GLv (Fin 2) v)) f = f := funext fun y => by
      show f (y * localToFiniteAdelicGL2 v 1) = f y
      rw [map_one, mul_one]
    rw [hr, e2] at e1
    have hfd : f (dd x) ≠ 0 := by
      rw [← e2]; exact mul_ne_zero hx (Units.ne_zero _)
    have h3 : (χ.χ (1, C.u (AutomorphicRepresentationsGL.localIdeleEmbedding₂ w z).2) : ℂ)⁻¹ = 1 :=
      (mul_right_cancel₀ hfd (by rw [one_mul]; exact e1.symm))
    have h4 : χ.loc w (cwU C hu z) = 1 := Units.ext (by
      rw [loc_eq, ← adConj_unit_jI hu, Units.val_one]
      exact inv_eq_one.1 h3)
    rw [eq_inv_of_mul_eq_one_right hn, map_inv, inv_eq_one] at h4
    exact h4
  obtain ⟨O, hO, hO1, hn⟩ := near (C := C) hU hd χ h5 hu hv hf₀
  obtain ⟨μ, hμo, hμc, hμv⟩ := ex_mu hU χ hu hv hf₀ htriv hO hO1 hn
  let m : GLv (Fin 2) v →* ℂˣ := μ.comp GeneralLinearGroup.det
  have hm : IsOpen (m.ker : Set (GLv (Fin 2) v)) := by
    have := hμo.preimage (continuous_det_localGL2 v)
    exact this
  have hspan : f ∈ Submodule.span ℂ {x | ∃ j : ρ.Y →ₗ[ℂ] (FiniteAdelicGL2 F → ℂ), (∀ a y, j (ρ.π a y) = rtA v a (j y)) ∧
      ∃ y, x = j y} := by
    refine Submodule.span_mono ?_ (hG v ρ hL hfσ)
    rintro x ⟨j, -, h2, h3⟩
    exact ⟨j, h2, h3⟩
  have hΨ : ∀ k ∈ SymplecticTransfer.IntegralGLSubgroup v (Fin 2), Psi χ dd zz (((m k : ℂˣ) : ℂ) • rtA v k f) =
      Psi χ dd zz f := fun k hk => by
    have hvk : Valued.v ((GeneralLinearGroup.det k)⁻¹ : (Fv F v)ˣ).val = 1 := by
      have h1 : ‖(GeneralLinearGroup.det k).val‖ = 1 := SymplecticTransfer.norm_det_integralGLSubgroup hk
      have h2 : Valued.v (GeneralLinearGroup.det k).val = 1 :=
        le_antisymm (Valued.toNormedField.norm_le_one_iff.1 h1.le)
          (not_lt.1 fun h => (Valued.toNormedField.norm_lt_one_iff.2 h).ne h1)
      rw [Units.val_inv_eq_inv_val, map_inv₀, h2, inv_one]
    obtain ⟨z, hz, hzn⟩ := exists_unit_localNormAtFixedPlace_eq (C := C) hU hu hv hf₀ hvk
    have e := key hk hz hzn
    have hz2 : Valued.v (cwU C hu z)⁻¹.val = 1 := by
      rw [Units.val_inv_eq_inv_val, map_inv₀]
      show (Valued.v (cw C hu z.val))⁻¹ = 1
      rw [valuation_localConj, hz, inv_one]
    have hnm : localNormAtFixedPlace C hu (cwU C hu z)⁻¹ = Units.map f₀.toMonoidHom (GeneralLinearGroup.det k) := by
      have a : localNormAtFixedPlace C hu (cwU C hu z) = localNormAtFixedPlace C hu z := by
        rw [localNormAtFixedPlace_apply, localNormAtFixedPlace_apply, mul_comm]
        congr 1
        exact Units.ext (localConj_localConj₂ C hu hu z.val)
      rw [map_inv, a, hzn, map_inv, inv_inv]
    have hm' : (χ.χ (1, C.u (AutomorphicRepresentationsGL.localIdeleEmbedding₂ w z).2) : ℂ)⁻¹ = ((m k : ℂˣ) : ℂ) := by
      show _ = ((μ (GeneralLinearGroup.det k) : ℂˣ) : ℂ)
      rw [← hμv _ _ hz2 hnm, map_inv, adConj_unit_jI hu, ← loc_eq, Units.val_inv_eq_inv_val]
    rw [hm'] at e
    have hσ' := σ.smul_mem ((m k : ℂˣ) : ℂ) (hσ (localToFiniteAdelicGL2 v k) f hfσ)
    have e3 := ext_uniq χ (fun g => ⟨_, _, hdz g⟩) e (psi_ext χ hi hc hdz hP hσ')
    exact e3.symm.trans hΦe
  obtain ⟨y, hy0, hy⟩ := avg ρ.π hL.1.1 (rtA v) (SymplecticTransfer.IntegralGLSubgroup v (Fin 2)) SymplecticTransfer.integralGLSubgroup_compact m hm (Psi χ dd zz) hspan
    (hΦe ▸ h0) hΨ
  exact ⟨v, ρ, μ, hv, hL, hμc, ⟨y, hy0, hy⟩, fun z t hz e => hμv z t hz (in_eq hd hu hv hf₀ e)⟩
end QuaternionJacquetLanglands.UnitaryRestriction
end
end
section
open scoped NumberField Classical Topology
open NumberField Matrix Filter Topology
open AutomorphicComparison (Rp GLv)
open AdelicSymplecticBasics (Pl Fv)
open AutomorphyLiftingStatement (conjPlace AdConj)
open AutomorphicRepresentationsGL (FiniteAdeles₄ Hecke)
open WeilDeligneTheory.F WeilDeligneTheory.A UnitaryTraceComparison.CMClassFieldTheory DefiniteUnitaryGroup
set_option linter.unusedSectionVars false
noncomputable section
namespace QuaternionJacquetLanglands.UnitaryRestriction
variable {F L : Type} [Field F] [NumberField F] [Field L] [NumberField L] [IsCMField L] [Algebra F L]
  {C : AdConj L} {Q : Quat F}
theorem chi_rat (χ : Hecke L) (h1 : ∀ x, χ.χ (x, 1) = 1) (b : Lˣ) :
    χ.χ (1, Units.map (algebraMap L (FiniteAdeles₄ L)).toMonoidHom b) = 1 := by
  have e : AutomorphicRepresentationsGL.principalIdele₂ L b = ((AutomorphicRepresentationsGL.principalIdele₂ L b).1, 1) * (1, Units.map (algebraMap L (FiniteAdeles₄ L)).toMonoidHom b) :=
    Prod.ext (by simp) (by simp; rfl)
  have := χ.triv b
  rw [e, map_mul, h1, one_mul] at this
  exact this
theorem left_inv (hB : AdelicConjugationConditions C Q) (χ : Hecke L) (h1 : ∀ x, χ.χ (x, 1) = 1) {f : FiniteAdelicGL2 F → ℂ} (hf : f ∈ FormsOfOpenLevel Q.Γ ℂ)
    {Φ : U2 C → ℂ} (hE : Ext F C χ f Φ) {dd : U2 C → FiniteAdelicGL2 F} {zz : U2 C → (FiniteAdeles₄ L)ˣ}
    (hdz : ∀ g : U2 C, g.1 = bc F L (dd g) * sc (zz g)) (δ : U2 C) (hδ : δ ∈ Q.ΔU C) (x : U2 C) :
    Φ (δ * x) = Φ x := by
  obtain ⟨-, -, -, -, -, -, -, -, h9, -⟩ := hB
  obtain ⟨d, a, e⟩ := (h9 δ).1 hδ
  have e' : (δ * x).1 = bc F L (Q.u d * dd x) * sc (Units.map (algebraMap L (FiniteAdeles₄ L)).toMonoidHom a * zz x) := by
    show δ.1 * x.1 = _
    rw [e, hdz x, mul_scalar_mul_mul_scalar, map_mul, map_mul]
  have a1 := hE _ _ _ e'
  have a2 := hE _ _ _ (hdz x)
  have hb : C.u (Units.map (algebraMap L (FiniteAdeles₄ L)).toMonoidHom a) = Units.map (algebraMap L (FiniteAdeles₄ L)).toMonoidHom
      (Units.mk0 (IsCMField.complexConj L a.val) (by simp)) := Units.ext (C.ext a.val)
  have hc : cz C χ (Units.map (algebraMap L (FiniteAdeles₄ L)).toMonoidHom a) = 1 := by
    rw [← hecke_conj_unit_eq_cz, hb, chi_rat χ h1]
  have e3 : χ.χ (1, C.u (Units.map (algebraMap L (FiniteAdeles₄ L)).toMonoidHom a * zz x)) = χ.χ (1, C.u (zz x)) := by
    rw [hecke_conj_unit_eq_cz, map_mul, hc, one_mul, hecke_conj_unit_eq_cz]
  rw [e3, QuaternionJacquetLanglands.QuaternionInnerProduct.left_invariant_of_mem_formsOfOpenLevel Q.Γ hf _ ⟨d, rfl⟩, ← a2] at a1
  exact mul_right_cancel₀ (Units.ne_zero _) a1
theorem res_char {σ : Submodule ℂ (FiniteAdelicGL2 F → ℂ)} (χ : Hecke L) {Φ : U2 C → ℂ} (h : Φ ∈ Res C σ χ) :
    ∃ f ∈ σ, Ext F C χ f Φ := by
  induction h using Submodule.span_induction with
  | mem x hx => exact hx
  | zero => exact ⟨0, σ.zero_mem, ext_zero χ⟩
  | add x y _ _ hx hy =>
    obtain ⟨f, a, b⟩ := hx
    obtain ⟨f', a', b'⟩ := hy
    exact ⟨f + f', σ.add_mem a a', ext_add χ b b'⟩
  | smul c x _ hx =>
    obtain ⟨f, a, b⟩ := hx
    exact ⟨c • f, σ.smul_mem c a, ext_smul χ c b⟩
end QuaternionJacquetLanglands.UnitaryRestriction
namespace QuaternionJacquetLanglands
open QuaternionJacquetLanglands.UnitaryRestriction
theorem uRes : AdelicHilbert90 → UnitaryGroupLatticeProperties → QuaternionFixedVectorGlobalization → RestrictionToUnitaryGroup := by
  intro hH hS hGl F L _ _ _ _ _ C Q h1 h2 σ χ hσ hPr
  have hB : AdelicConjugationConditions C Q := hH F L C Q h1 h2
  obtain ⟨-, -, hKU, -, -, -, -, -, -, -, hsp⟩ := hS F L C Q h1 h2
  obtain ⟨⟨ρ, hρ, -⟩, hG2, -⟩ := hGl F Q σ hσ
  have hB' := hB
  obtain ⟨hC1, hC2, hi, hc, h5, h6, hmem, h8, h9, h10⟩ := hB'
  choose dd zz hdz _ using h8
  have hst : ∀ g, ∀ f ∈ σ, SymplecticTransfer.rt g f ∈ σ := hσ.2.2.1
  have hP : ∀ f ∈ σ, ∀ (t : (FiniteAdeles₄ F)ˣ) x, (χ.χ (1, bcI F L t) : ℂ) * f (x * sc t) = f x := hPr.2
  have hd' : ∀ g : U2 C, ∃ (d : FiniteAdelicGL2 F) (z : (FiniteAdeles₄ L)ˣ), g.1 = bc F L d * sc z := fun g => ⟨_, _, hdz g⟩
  have hPe : ∀ {f}, f ∈ σ → Ext F C χ f (Psi χ dd zz f) := fun hf => psi_ext χ hi hc hdz hP hf
  have hres : ∀ Φ, Φ ∈ Res C σ χ ↔ ∃ f ∈ σ, Ext F C χ f Φ := fun Φ =>
    ⟨res_char χ, fun ⟨f, a, b⟩ => Submodule.subset_span ⟨f, a, b⟩⟩
  refine ⟨fun f hf => ⟨_, hPe hf, fun Φ h => ext_uniq χ hd' h (hPe hf)⟩, hres, fun f Φ g d z hE hg => extension_rightTranslate χ hE hg,
    fun f Φ hE => ⟨fun h0 => eq_zero_on_normDeterminantSubgroup_of_extension_eq_zero hmem χ hE h0, extension_eq_zero_of_eq_zero_on_normDeterminantSubgroup hmem χ hd' hE⟩, fun Φ hΦ => ?_, ?_, fun g Φ hΦ => ?_,
    fin_ord χ hPr.1, fun w hw => ⟨?_, ?_⟩, fun w hu hU ⟨Φ, hΦ, h0, hfix⟩ => ?_⟩
  · obtain ⟨f, hf, hE⟩ := res_char χ hΦ
    obtain ⟨H, hHo, hH'⟩ := smooth hB χ (hσ.1 hf) hE
    exact (QuaternionJacquetLanglands.QuaternionInnerProduct.mem_formsOfOpenLevel_iff _).2 ⟨H, hHo, fun δ hδ x => left_inv hB χ hPr.1 (hσ.1 hf) hE hdz δ hδ x,
      fun k hk x => hH' k hk x⟩
  · intro h0
    obtain ⟨f, hf, hf0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hσ.2.1
    obtain ⟨x, hx⟩ : ∃ x, f x ≠ 0 := by
      by_contra! H; exact hf0 (funext H)
    have hf' := hst x f hf
    have hm : Psi χ dd zz (SymplecticTransfer.rt x f) ∈ Res C σ χ := psi_mem χ hi hc hdz hP hf'
    rw [h0, Submodule.mem_bot] at hm
    have h1G : (1 : FiniteAdelicGL2 F) ∈ NormDeterminantSubgroup F C := ⟨1, by
      show (1 : (FiniteAdeles₄ L)ˣ) * C.u 1 = bcI F L (GeneralLinearGroup.det 1)
      simp⟩
    have := eq_zero_on_normDeterminantSubgroup_of_extension_eq_zero hmem χ (hPe hf') hm 1 h1G
    apply hx
    simpa [SymplecticTransfer.rt] using this
  · obtain ⟨f, hf, hE⟩ := res_char χ hΦ
    exact (hres _).2 ⟨_, σ.smul_mem _ (hst _ _ hf), extension_rightTranslate χ hE (hdz g)⟩
  · let e : Fv F (und (algebraMap F L) w) ≃+* Fv L w := RingEquiv.ofBijective _ (spl_bij hc hw)
    have he : Ex (algebraMap F L) e.toRingHom := ex_algebraMap_fu w
    exact ⟨_, _, e, ρ _, he, hρ _, rfl⟩
  · rintro τ i ⟨v, e, r, he, hL, rfl⟩ hI
    have hv : PlaceLiesOverAlong₂ (algebraMap F L) v w := BaseChangeAndInduction.CuspFormLocalComponents₂.liesOver_of_continuous_extension he
    have hUv := (((hsp w hw).2 i hI).2.1)
    exact ⟨splitComponent_irreducible_smooth χ e he.1 hL.1, has_spl χ hi hc hdz hmem h2 hst hP hv hw e he hUv hL,
      isot_res_split_place χ hi hc hdz hmem h2 hst hP hv hw e he hUv (hG2 v r hL).1⟩
  · exact inert_sph hB h2 hKU hU χ hdz hst hP (fun v r h => (hG2 v r h).1) (fun v => ⟨_, hρ v⟩) hu
      (res_char χ hΦ) h0 hfix
end QuaternionJacquetLanglands
end
end
