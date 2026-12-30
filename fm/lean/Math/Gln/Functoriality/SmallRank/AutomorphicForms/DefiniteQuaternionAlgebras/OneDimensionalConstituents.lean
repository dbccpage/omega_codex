import Gln.Functoriality.SmallRank.AutomorphicForms.DefiniteQuaternionAlgebras.DeterminantCharacters
open scoped ComplexConjugate
open NumberField Matrix
open AutomorphicComparison (Rp GLv)
open AdelicSymplecticBasics (Pl Fv)
open AutomorphicRepresentationsGL (FiniteAdeles₄ RP CP IdeleGroup₃ reE Hecke)
open IsDedekindDomain
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
set_option linter.unusedSimpArgs false
noncomputable section
namespace QuaternionJacquetLanglands.OneDimensionalForms
open QuaternionJacquetLanglands.UnitarySmoothSemisimple QuaternionJacquetLanglands.QuaternionInnerProduct QuaternionJacquetLanglands.FixedVectorFiniteness
section gen
variable {Γ : Type} [Group Γ] [TopologicalSpace Γ] [IsTopologicalGroup Γ] {Δ : Subgroup Γ}
abbrev tm (c : Γ →* ℂˣ) : (Γ → ℂ) →ₗ[ℂ] (Γ → ℂ) := AutomorphicRepresentationsGL.mulFn fun g => (c g : ℂ)
theorem rt_tm_eq_smul (c : Γ →* ℂˣ) (g : Γ) (f : Γ → ℂ) : SymplecticTransfer.rt g (tm c f) = (c g : ℂ) • tm c (SymplecticTransfer.rt g f) := by
  funext x
  show ((c (x * g) : ℂˣ) : ℂ) * f (x * g) = (c g : ℂ) * ((c x : ℂ) * f (x * g))
  rw [map_mul, Units.val_mul]; ring
theorem characterMul_comp_inv (c : Γ →* ℂˣ) : (tm c).comp (tm c⁻¹) = LinearMap.id := by
  ext1 f; funext x
  show (c x : ℂ) * (((c⁻¹) x : ℂˣ) * f x) = f x
  rw [MonoidHom.inv_apply, ← mul_assoc, ← Units.val_mul, mul_inv_cancel]; simp
theorem tm_inv_comp_tm (c : Γ →* ℂˣ) : (tm c⁻¹).comp (tm c) = LinearMap.id := by
  ext1 f; funext x
  show (((c⁻¹) x : ℂˣ) : ℂ) * ((c x : ℂ) * f x) = f x
  rw [MonoidHom.inv_apply, ← mul_assoc, ← Units.val_mul, inv_mul_cancel]; simp
theorem characterMul_injective (c : Γ →* ℂˣ) : Function.Injective (tm c) := fun a b e => by
  have := congrArg (tm c⁻¹) e
  simpa [← LinearMap.comp_apply, tm_inv_comp_tm] using this
theorem constituent_map_characterMul (c : Γ →* ℂˣ) (hc : (fun g => (c g : ℂ)) ∈ FormsOfOpenLevel Δ ℂ) {σ : Submodule ℂ (Γ → ℂ)} (h : Const Δ σ) :
    Const Δ (σ.map (tm c)) := by
  have hst : ∀ (c : Γ →* ℂˣ) (σ : Submodule ℂ (Γ → ℂ)), (∀ g, ∀ f ∈ σ, SymplecticTransfer.rt g f ∈ σ) → ∀ g, ∀ f ∈ σ.map (tm c), SymplecticTransfer.rt g f ∈ σ.map (tm c) := by
    rintro c σ hs g _ ⟨f, hf, rfl⟩
    rw [rt_tm_eq_smul]
    exact Submodule.smul_mem _ _ ⟨_, hs g f hf, rfl⟩
  have hTT : ∀ S : Submodule ℂ (Γ → ℂ), (S.map (tm c⁻¹)).map (tm c) = S := fun S => by
    rw [← Submodule.map_comp, characterMul_comp_inv, Submodule.map_id]
  have hTT' : ∀ S : Submodule ℂ (Γ → ℂ), (S.map (tm c)).map (tm c⁻¹) = S := fun S => by
    rw [← Submodule.map_comp, tm_inv_comp_tm, Submodule.map_id]
  refine ⟨?_, fun e => h.2.1 ?_, hst c σ h.2.2.1, fun σ' hle hs => ?_⟩
  · rintro _ ⟨f, hf, rfl⟩
    exact comp2 Δ hc (h.1 hf) fun a b => a * b
  · rw [← hTT' σ, e, Submodule.map_bot]
  · have h1 : σ'.map (tm c⁻¹) ≤ σ := by
      rw [← hTT' σ]; exact Submodule.map_mono hle
    rcases h.2.2.2 _ h1 (hst c⁻¹ σ' hs) with e | e
    · left; rw [← hTT σ', e, Submodule.map_bot]
    · right; rw [← hTT σ', e]
theorem stab_open {H V : Type} [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [AddCommGroup V] [Module ℂ V]
    (π : Representation ℂ H V) (ξ : V) {U : Set H} (hU : IsOpen U) (h1 : 1 ∈ U) (h : ∀ g ∈ U, π g ξ = ξ) :
    IsOpen {g | π g ξ = ξ} := by
  let S : Subgroup H :=
    { carrier := {h | π h ξ = ξ}
      mul_mem' := fun {a b} ha hb => by
        show π (a * b) ξ = ξ
        rw [map_mul, Module.End.mul_apply, show π b ξ = ξ from hb, show π a ξ = ξ from ha]
      one_mem' := by show π 1 ξ = ξ; simp
      inv_mem' := fun {a} ha => by
        show π a⁻¹ ξ = ξ
        conv_lhs => rw [← show π a ξ = ξ from ha]
        rw [← Module.End.mul_apply, ← map_mul]; simp }
  exact S.isOpen_of_mem_nhds (g := 1) (Filter.mem_of_superset (hU.mem_nhds h1) h)
end gen
variable {F : Type} [Field F] [NumberField F] [IsTotallyReal F]
variable (hA : Alg) (hE : CMExtensionsEmbedInQuaternion) (Q : Quat F)
  (hX : ∀ K : Subgroup (FiniteAdelicGL2 F), IsOpen (K : Set (FiniteAdelicGL2 F)) → ∃ X : Finset (FiniteAdelicGL2 F), ∀ x, ∃ γ ∈ Q.Γ, ∃ y ∈ X, ∃ k ∈ K, x = γ * y * k)
include hA hE hX in
theorem eq_span_detCharacterForm_of_oneDimensional {σ : Submodule ℂ (FiniteAdelicGL2 F → ℂ)} (h : Const Q.Γ σ) (ho : FactorsThroughDet σ) :
    ∃ μ, Pos μ ∧ σ = Submodule.span ℂ {chD μ} := by
  have hfd := finiteDimensional_formsOfLevel_of_isOpen Q.Γ hX
  have hcomm : ∀ z g : FiniteAdelicGL2 F, ∀ f ∈ σ, SymplecticTransfer.rt (MonoidHom.id _ z) (SymplecticTransfer.rt g f) = SymplecticTransfer.rt g (SymplecticTransfer.rt (MonoidHom.id _ z) f) :=
    fun z g f hf => funext fun x => by
      show f (x * z * g) = f (x * g * z)
      have hd : ((g * z)⁻¹ * (z * g)).val.det = 1 := by
        have : GeneralLinearGroup.det ((g * z)⁻¹ * (z * g)) = 1 := by
          rw [map_mul, map_inv, map_mul, map_mul, mul_comm (GeneralLinearGroup.det z), inv_mul_cancel]
        exact congrArg Units.val this
      have := congrFun (ho f hf _ hd) (x * g * z)
      rw [← this]
      show f _ = f _
      congr 1; group
  obtain ⟨c, hc⟩ := char_of h hfd (MonoidHom.id (FiniteAdelicGL2 F)) hcomm
  simp only [MonoidHom.id_apply] at hc
  obtain ⟨f, hf, h0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h.2.1
  have h1 : f 1 ≠ 0 := fun e => h0 (funext fun x => by
    have := hc x f hf 1
    rwa [one_mul, e, mul_zero] at this)
  have one : ∀ z, f z = f 1 → c z = 1 := fun z e => Units.ext (mul_right_cancel₀ h1 (by
    have := hc z f hf 1
    rw [one_mul, e] at this
    simpa using this.symm))
  have hdet : ∀ g : FiniteAdelicGL2 F, g.val.det = 1 → c g = 1 := fun g hg => one g (by
    have := congrFun (ho f hf g hg) 1
    simpa [SymplecticTransfer.rt] using this)
  let c' : (FiniteAdeles₄ F)ˣ →* ℂˣ := c.comp dgU
  have hcd : ∀ g, c g = c' (GeneralLinearGroup.det g) := fun g => by
    have hd : (g * (dgU (GeneralLinearGroup.det g))⁻¹).val.det = 1 := by
      have : GeneralLinearGroup.det (g * (dgU (GeneralLinearGroup.det g))⁻¹) = 1 := by
        rw [map_mul, map_inv, det_diagonalIdele, mul_inv_cancel]
      exact congrArg Units.val this
    have := hdet _ hd
    rwa [map_mul, map_inv, mul_inv_eq_one] at this
  obtain ⟨K, hK, hfK⟩ := (mem_formsOfOpenLevel_iff Q.Γ).1 (h.1 hf)
  have hcc : Continuous c' := cont_of_ker c' (U := dgU ⁻¹' (K : Set (FiniteAdelicGL2 F))) (hK.preimage continuous_diagonalIdele) (by simp [K.one_mem])
    fun t ht => one _ (by
      have := hfK.2 _ ht 1
      simpa using this)
  have hpos : ∀ a : Fˣ, (∀ w, 0 < reE w (a : F)) → c' (FiniteAdeleRing.unitEmbedding (𝓞 F) F a) = 1 := fun a ha => by
    obtain ⟨-, g1, -, g3, -⟩ := hA F Q
    obtain ⟨d, -, hd⟩ := hE F Q 0 a fun w => by
      have := ha w
      simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_sub, map_neg, map_mul, map_ofNat]
      linarith
    have hd0 : d ≠ 0 := fun e => a.ne_zero (by
      rw [← hd, e, ← map_zero (algebraMap F Q.D), (g3 0).2]; simp)
    have e1 : GeneralLinearGroup.det (Q.u (Units.mk0 d hd0)) = FiniteAdeleRing.unitEmbedding (𝓞 F) F a :=
      Units.ext (by
        have := (g1 d).2.1
        rw [hd] at this
        exact this)
    rw [← e1, ← hcd]
    refine one _ ?_
    have := hfK.1 _ ⟨Units.mk0 d hd0, rfl⟩ 1
    simpa using this
  obtain ⟨μ, hμ, e⟩ := exists_hecke hcc hpos
  have hch : chD μ = fun g => (c g : ℂ) := funext fun g => by
    show ((cF μ (GeneralLinearGroup.det g) : ℂˣ) : ℂ) = _
    rw [e, ← hcd]
  refine ⟨μ, hμ, le_antisymm (fun f' hf' => ?_) (Submodule.span_le.2 (Set.singleton_subset_iff.2 ?_))⟩
  · refine Submodule.mem_span_singleton.2 ⟨f' 1, funext fun x => ?_⟩
    have := hc x f' hf' 1
    rw [one_mul] at this
    rw [hch, this, Pi.smul_apply, smul_eq_mul, mul_comm]
  · have : chD μ = (f 1)⁻¹ • f := funext fun x => by
      have := hc x f hf 1
      rw [one_mul] at this
      rw [hch, Pi.smul_apply, this, smul_eq_mul, mul_comm, mul_assoc, mul_inv_cancel₀ h1, mul_one]
    rw [this]
    exact σ.smul_mem _ hf
omit hA hE hX
theorem continuous_localEmbeddingGL2 (v : Pl F) : Continuous (localToFiniteAdelicGL2 v) :=
  continuous_snd.comp (LocalHarmonicAnalysis.NumberFieldFlath.continuous_finitePlaceEmbedding (K := F) (n := 2) v)
theorem det_localEmbeddingGL2 (v : Pl F) (h : GLv (Fin 2) v) : GeneralLinearGroup.det (localToFiniteAdelicGL2 v h) = (AutomorphicRepresentationsGL.localIdeleEmbedding₂ v (GeneralLinearGroup.det h)).2 := by
  refine Units.ext (AutomorphicRepresentationsGL.ext_ev fun w => ?_)
  show AutomorphicRepresentationsGL.ev w (localToFiniteAdelicGL2 v h).val.det = AutomorphicRepresentationsGL.ev w (AutomorphicRepresentationsGL.upd v 1 h.val.det)
  rw [RingHom.map_det]
  by_cases e : w = v
  · subst e
    have e1 : (AutomorphicRepresentationsGL.ev w).mapMatrix (localToFiniteAdelicGL2 w h).val = h.val := congrArg Units.val (AutomorphicRepresentationsGL.Loc.cp_jF_snd (ι := Fin 2) w h)
    rw [AutomorphicRepresentationsGL.ev_update_self, e1]
  · have e1 : (AutomorphicRepresentationsGL.ev w).mapMatrix (localToFiniteAdelicGL2 v h).val = 1 := congrArg Units.val (AutomorphicRepresentationsGL.Loc.localComponent_finiteEmbedding_of_ne₂ (ι := Fin 2) e h)
    rw [AutomorphicRepresentationsGL.ev_update_ne e, map_one, e1, Matrix.det_one]
theorem local_comp_det_eq_detCharacter_localEmbedding (μ : Hecke F) (v : Pl F) (h : GLv (Fin 2) v) :
    ((μ.loc v).comp GeneralLinearGroup.det) h = cG μ (localToFiniteAdelicGL2 v h) := by
  rw [MonoidHom.comp_apply, AutomorphicRepresentationsGL.Hecke.loc_apply]
  show _ = μ.χ (1, GeneralLinearGroup.det (localToFiniteAdelicGL2 v h))
  rw [det_localEmbeddingGL2]
  rfl
theorem good_tw (μ : Hecke F) (v : Pl F) {ρ : Rp (GLv (Fin 2) v)} (h : ρ.Good) :
    (AutomorphicRepresentationsGL.twC ρ ((μ.loc v).comp GeneralLinearGroup.det)).Good := by
  obtain ⟨K, hK, hc⟩ := cG_open μ
  refine ⟨fun (ξ : ρ.Y) => ?_, h.2.1, fun W hW => h.2.2 W fun g ξ hξ => ?_⟩
  · refine stab_open _ ξ (U := {g | ρ.π g ξ = ξ} ∩ localToFiniteAdelicGL2 v ⁻¹' (K : Set (FiniteAdelicGL2 F))) ((h.1 ξ).inter (hK.preimage (continuous_localEmbeddingGL2 v))) ?_ ?_
    · exact ⟨show ρ.π 1 ξ = ξ by rw [map_one]; rfl, by simp [K.one_mem]⟩
    · rintro g ⟨h1, h2⟩
      show (((μ.loc v).comp GeneralLinearGroup.det g : ℂˣ) : ℂ) • ρ.π g ξ = ξ
      rw [local_comp_det_eq_detCharacter_localEmbedding, hc _ h2, show ρ.π g ξ = ξ from h1, Units.val_one, one_smul]
  · have := W.smul_mem (((((μ.loc v).comp GeneralLinearGroup.det g)⁻¹ : ℂˣ)) : ℂ) (hW g ξ hξ)
    have e2 : (((((μ.loc v).comp GeneralLinearGroup.det g)⁻¹ : ℂˣ)) : ℂ) • (AutomorphicRepresentationsGL.twC ρ ((μ.loc v).comp GeneralLinearGroup.det)).π g ξ = ρ.π g ξ := by
      show (((((μ.loc v).comp GeneralLinearGroup.det g)⁻¹ : ℂˣ)) : ℂ) • (((μ.loc v).comp GeneralLinearGroup.det g : ℂˣ) : ℂ) • ρ.π g ξ = ρ.π g ξ
      rw [smul_smul, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_smul]
    rw [← e2]
    exact this
theorem loc_tw (μ : Hecke F) (v : Pl F) {σ : Submodule ℂ (FiniteAdelicGL2 F → ℂ)} {ρ : Rp (GLv (Fin 2) v)} (h : Loc σ v ρ) :
    Loc (tw μ σ) v (AutomorphicRepresentationsGL.twC ρ ((μ.loc v).comp GeneralLinearGroup.det)) := by
  obtain ⟨hg, j, h0, h1, h2⟩ := h
  refine ⟨good_tw μ v hg, (tm (cG μ)).comp j, fun e => h0 ?_, fun y => ⟨_, h1 y, rfl⟩, fun g (y : ρ.Y) => ?_⟩
  · ext1 y
    refine characterMul_injective (cG μ) ?_
    show tm (cG μ) (j y) = tm (cG μ) 0
    rw [map_zero]
    exact LinearMap.congr_fun e y
  · show tm (cG μ) (j ((((μ.loc v).comp GeneralLinearGroup.det g : ℂˣ) : ℂ) • ρ.π g y)) = SymplecticTransfer.rt (localToFiniteAdelicGL2 v g) (tm (cG μ) (j y))
    rw [map_smul, map_smul, h2, rt_tm_eq_smul, local_comp_det_eq_detCharacter_localEmbedding]
theorem oneDimensional_twist_iff (μ : Hecke F) (σ : Submodule ℂ (FiniteAdelicGL2 F → ℂ)) : FactorsThroughDet (tw μ σ) ↔ FactorsThroughDet σ := by
  have key : ∀ (g : FiniteAdelicGL2 F) (f : FiniteAdelicGL2 F → ℂ), g.val.det = 1 → SymplecticTransfer.rt g (tm (cG μ) f) = tm (cG μ) (SymplecticTransfer.rt g f) := fun g f hg => by
    have h1 : GeneralLinearGroup.det g = 1 := Units.ext hg
    have h2 : cG μ g = 1 := by rw [cG, MonoidHom.comp_apply, h1, map_one]
    rw [rt_tm_eq_smul, h2]; simp
  constructor
  · intro h f hf g hg
    refine characterMul_injective (cG μ) ?_
    rw [← key g f hg]
    exact h _ ⟨f, hf, rfl⟩ g hg
  · rintro h _ ⟨f, hf, rfl⟩ g hg
    show SymplecticTransfer.rt g (tm (cG μ) f) = tm (cG μ) f
    rw [key g f hg, h f hf g hg]
def formsFixedBySL2 : Submodule ℂ (FiniteAdelicGL2 F → ℂ) where
  carrier := {f | ∀ g : FiniteAdelicGL2 F, g.val.det = 1 → SymplecticTransfer.rt g f = f}
  add_mem' := fun {a b} ha hb g hg => by
    funext x
    show a (x * g) + b (x * g) = a x + b x
    rw [show a (x * g) = a x from congrFun (ha g hg) x, show b (x * g) = b x from congrFun (hb g hg) x]
  zero_mem' _ _ := rfl
  smul_mem' c f hf g hg := by
    have h1 := hf g hg
    funext x
    show c * _ = c * _
    rw [show f (x * g) = f x from congrFun h1 x]
theorem rightTranslate_mem_formsFixedBySL2 (x : FiniteAdelicGL2 F) {f : FiniteAdelicGL2 F → ℂ} (hf : f ∈ formsFixedBySL2 (F := F)) : SymplecticTransfer.rt x f ∈ formsFixedBySL2 (F := F) := fun g hg => by
  funext y
  have := congrFun (hf _ (det_conj x g hg)) (y * x)
  show f (y * g * x) = f (y * x)
  rw [← this]
  show _ = f _
  congr 1; group
end QuaternionJacquetLanglands.OneDimensionalForms
namespace QuaternionJacquetLanglands
open OneDimensionalForms FixedVectorFiniteness in
theorem one : Alg → Cls → FormsAdmissibleSemisimple → CMExtensionsEmbedInQuaternion → NormOneStrongApproximation → One := fun hA hC _ hE hS F _ _ _ Q => by
  obtain ⟨hX, -, -⟩ := hC F Q
  refine ⟨fun μ hμ => ⟨fin_order hA Q hμ hX, lineConst (cG μ) (detCharacterForm_mem_formsOfOpenLevel hA Q hμ), oneDimensional_span_detCharacterForm hA μ⟩,
    fun f hf v hv g hg => sl_fix Q hS hf v hv g hg, fun σ h => ⟨eq_span_detCharacterForm_of_oneDimensional hA hE Q hX h, fun hn v f hf hv => ?_, fun μ hμ =>
      ⟨constituent_map_characterMul (cG μ) (detCharacterForm_mem_formsOfOpenLevel hA Q hμ) h, oneDimensional_twist_iff μ σ, fun v ρ hl => loc_tw μ v hl⟩⟩⟩
  have hst : ∀ g, ∀ f ∈ σ ⊓ formsFixedBySL2 (F := F), SymplecticTransfer.rt g f ∈ σ ⊓ formsFixedBySL2 (F := F) := fun g f hf =>
    ⟨h.2.2.1 g f hf.1, rightTranslate_mem_formsFixedBySL2 g hf.2⟩
  have hm : f ∈ σ ⊓ formsFixedBySL2 (F := F) := ⟨hf, fun g hg => sl_fix Q hS (h.1 hf) v hv g hg⟩
  rcases h.2.2.2 _ inf_le_left hst with e | e
  · rw [e] at hm
    exact (Submodule.mem_bot ℂ).1 hm
  · refine absurd (fun f' hf' g hg => ?_) hn
    have : f' ∈ σ ⊓ formsFixedBySL2 (F := F) := by rw [e]; exact hf'
    exact this.2 g hg
end QuaternionJacquetLanglands
