import Gln.Functoriality.SmallRank.Statements.JacquetLanglands.Correspondence
import Gln.Functoriality.SmallRank.AutomorphicForms.FlathNumberField.AdeleRing
open scoped ComplexConjugate
open NumberField Matrix
open AutomorphicComparison (Rp GLv)
open AdelicSymplecticBasics (Pl Fv)
open AutomorphicRepresentationsGL (FiniteAdeles₄ RP CP IdeleGroup₃)
open IsDedekindDomain
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
set_option linter.unusedSimpArgs false
noncomputable section
namespace QuaternionJacquetLanglands.FixedVectorFiniteness
open QuaternionJacquetLanglands.UnitarySmoothSemisimple QuaternionJacquetLanglands.QuaternionInnerProduct
section gen
variable {Γ : Type} [Group Γ] [TopologicalSpace Γ] [IsTopologicalGroup Γ] {Δ : Subgroup Γ}
theorem formsSubrep_admissible {σ : Submodule ℂ (Γ → ℂ)} (h : σ ≤ FormsOfOpenLevel Δ ℂ) (hs : ∀ g, ∀ f ∈ σ, SymplecticTransfer.rt g f ∈ σ)
    (hfd : ∀ K : Subgroup Γ, IsOpen (K : Set Γ) → FiniteDimensional ℂ (FormsOfLevel₃ Δ ℂ K)) : SymplecticTransfer.Admis (stableSubspaceRep σ hs).π :=
  ⟨stableSubspaceRep_smooth h hs, fun J hJ => ⟨SubgroupFixedVectors₃ (rtR σ hs) J, finiteDimensional_fixed_of_formsOfLevel Δ h hs (hfd J hJ), fun _ hξ => hξ⟩⟩
theorem formsSubrep_isUnitarizableSmooth {σ : Submodule ℂ (Γ → ℂ)} (h : σ ≤ FormsOfOpenLevel Δ ℂ) (hs : ∀ g, ∀ f ∈ σ, SymplecticTransfer.rt g f ∈ σ)
    (m : (Γ → ℂ) →ₗ[ℂ] ℂ) (hmi : ∀ f ∈ FormsOfOpenLevel Δ ℂ, ∀ g, m (SymplecticTransfer.rt g f) = m f)
    (hmp : ∀ f ∈ FormsOfOpenLevel Δ ℂ, (∀ x, 0 ≤ (f x).re ∧ (f x).im = 0) → f ≠ 0 → 0 < (m f).re ∧ (m f).im = 0) :
    LocalHarmonicAnalysis.IsUnitarizableSmooth (stableSubspaceRep σ hs).π :=
  ⟨ipA m σ, formInnerProduct_self_re_pos Δ m hmp h, formInnerProduct_conj_symm Δ m hmp h, formInnerProduct_rightTranslation Δ m hmi h hs⟩
theorem constituent_irreducible_top {σ : Submodule ℂ (Γ → ℂ)} (h : Const Δ σ) : IsStableIrreducible (rtR σ h.2.2.1) ⊤ := by
  refine ⟨fun _ _ _ => trivial, ?_, fun W _ hW => ?_⟩
  · have := Submodule.nontrivial_iff_ne_bot.2 h.2.1
    exact top_ne_bot
  · exact (stableSubspaceRep_irreducible h).2 W hW
theorem const_schur {σ : Submodule ℂ (Γ → ℂ)} (h : Const Δ σ)
    (hfd : ∀ K : Subgroup Γ, IsOpen (K : Set Γ) → FiniteDimensional ℂ (FormsOfLevel₃ Δ ℂ K)) (z : Γ)
    (hz : ∀ g, ∀ f ∈ σ, SymplecticTransfer.rt z (SymplecticTransfer.rt g f) = SymplecticTransfer.rt g (SymplecticTransfer.rt z f)) : ∃ c : ℂ, ∀ f ∈ σ, SymplecticTransfer.rt z f = c • f := by
  obtain ⟨f, hf, h0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h.2.1
  obtain ⟨K, hK, hfK⟩ := (mem_formsOfOpenLevel_iff Δ).1 (h.1 hf)
  have hF := finiteDimensional_fixed_of_formsOfLevel Δ h.1 h.2.2.1 (hfd K hK)
  have hU : FiniteDimensional ℂ ↥((⊤ : Submodule ℂ σ) ⊓ SubgroupFixedVectors₃ (rtR σ h.2.2.1) K) :=
    Submodule.finiteDimensional_of_le inf_le_right
  have hne : (⊤ : Submodule ℂ σ) ⊓ SubgroupFixedVectors₃ (rtR σ h.2.2.1) K ≠ ⊥ := fun e => by
    have : (⟨f, hf⟩ : σ) ∈ (⊤ : Submodule ℂ σ) ⊓ SubgroupFixedVectors₃ (rtR σ h.2.2.1) K :=
      ⟨trivial, fun k hk => Subtype.ext (funext fun y => hfK.2 k hk y)⟩
    rw [e] at this
    exact h0 (congrArg Subtype.val ((Submodule.mem_bot ℂ).1 this))
  obtain ⟨c, hc⟩ := schur (constituent_irreducible_top h) hU hne z fun g x _ => Subtype.ext (hz g x.1 x.2)
  exact ⟨c, fun f hf => congrArg Subtype.val (hc ⟨f, hf⟩ trivial)⟩
theorem char_of {σ : Submodule ℂ (Γ → ℂ)} (h : Const Δ σ)
    (hfd : ∀ K : Subgroup Γ, IsOpen (K : Set Γ) → FiniteDimensional ℂ (FormsOfLevel₃ Δ ℂ K)) {Z : Type} [Group Z] (s : Z →* Γ)
    (hz : ∀ z g, ∀ f ∈ σ, SymplecticTransfer.rt (s z) (SymplecticTransfer.rt g f) = SymplecticTransfer.rt g (SymplecticTransfer.rt (s z) f)) :
    ∃ c : Z →* ℂˣ, ∀ z, ∀ f ∈ σ, ∀ x, f (x * s z) = c z * f x := by
  have hc := fun z => const_schur h hfd (s z) (hz z)
  choose c hc using hc
  obtain ⟨f, hf, h0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h.2.1
  obtain ⟨x, hx⟩ : ∃ x, f x ≠ 0 := by
    by_contra hh; exact h0 (funext fun y => by_contra fun e => hh ⟨y, e⟩)
  have key : ∀ z, ∀ f ∈ σ, ∀ x, f (x * s z) = c z * f x := fun z f hf x => congrFun (hc z f hf) x
  let c0 : Z →* ℂ :=
    { toFun := c
      map_one' := by
        have := key 1 f hf x
        rw [map_one, mul_one] at this
        exact (mul_right_cancel₀ hx (by rw [one_mul]; exact this)).symm
      map_mul' := fun a b => by
        have h1 := key (a * b) f hf x
        have h2 := key b f hf (x * s a)
        have h3 := key a f hf x
        rw [map_mul, ← mul_assoc, h2, h3] at h1
        exact mul_right_cancel₀ hx (by rw [← h1]; ring) }
  exact ⟨c0.toHomUnits, fun z f hf x => by simpa [c0] using key z f hf x⟩
theorem char_fin (hX : ∀ K : Subgroup Γ, IsOpen (K : Set Γ) → ∃ X : Finset Γ, ∀ x, ∃ γ ∈ Δ, ∃ y ∈ X, ∃ k ∈ K, x = γ * y * k)
    {f : Γ → ℂ} (hf : f ∈ FormsOfOpenLevel Δ ℂ) (h0 : f ≠ 0) {Z : Type} [Group Z] (s : Z → Γ) (c : Z →* ℂˣ)
    (hc : ∀ z x, f (x * s z) = c z * f x) : ∃ n : ℕ, 0 < n ∧ ∀ z, c z ^ n = 1 := by
  obtain ⟨K, hK, hfK⟩ := (mem_formsOfOpenLevel_iff Δ).1 hf
  obtain ⟨X, hX⟩ := hX K hK
  obtain ⟨x, hx⟩ : ∃ x, f x ≠ 0 := by
    by_contra hh; exact h0 (funext fun y => by_contra fun e => hh ⟨y, e⟩)
  have hfin : (Set.range c).Finite := by
    refine Set.Finite.of_finite_image (f := fun u : ℂˣ => (u : ℂ) * f x) ?_ ?_
    · refine (X.finite_toSet.image f).subset ?_
      rintro _ ⟨_, ⟨z, rfl⟩, rfl⟩
      obtain ⟨γ, hγ, y, hy, k, hk, e⟩ := hX (x * s z)
      refine ⟨y, hy, ?_⟩
      show f y = (c z : ℂ) * f x
      rw [← hc, e, hfK.2 k hk, hfK.1 γ hγ]
    · intro a _ b _ e
      exact Units.ext (mul_right_cancel₀ hx e)
  have : Finite c.range := hfin.to_subtype
  refine ⟨Nat.card c.range, Nat.card_pos, fun z => ?_⟩
  have := pow_card_eq_one' (x := (⟨c z, z, rfl⟩ : c.range))
  exact congrArg Subtype.val this
theorem cont_of_ker {Z T : Type} [Group Z] [TopologicalSpace Z] [IsTopologicalGroup Z] [Group T] [TopologicalSpace T]
    [IsTopologicalGroup T] (c : Z →* T) {U : Set Z} (hU : IsOpen U) (h1 : 1 ∈ U) (h : ∀ z ∈ U, c z = 1) : Continuous c := by
  refine continuous_of_continuousAt_one c ?_
  have e : (fun _ : Z => (1 : T)) =ᶠ[nhds 1] c := by
    filter_upwards [hU.mem_nhds h1] with z hz
    exact (h z hz).symm
  exact continuousAt_const.congr e
end gen
section gl
variable {F : Type} [Field F] [NumberField F]
theorem exJ (K : Subgroup (FiniteAdelicGL2 F)) (hK : IsOpen (K : Set (FiniteAdelicGL2 F))) :
    ∃ J ≤ K, IsOpen (J : Set (FiniteAdelicGL2 F)) ∧ IsCompact (J : Set (FiniteAdelicGL2 F)) :=
  ⟨K ⊓ AutomorphicRepresentationsGL.Loc.Kf F (Fin 2), inf_le_left, hK.inter LocalHarmonicAnalysis.NumberFieldFlath.Kf_open, AutomorphicRepresentationsGL.Loc.Kf_compact.of_isClosed_subset
    ((K.isClosed_of_isOpen hK).inter (Subgroup.isClosed_of_isOpen _ LocalHarmonicAnalysis.NumberFieldFlath.Kf_open)) Set.inter_subset_right⟩
theorem sc_cont : Continuous (GeneralLinearGroup.scalar (Fin 2) : (FiniteAdeles₄ F)ˣ → FiniteAdelicGL2 F) :=
  Continuous.units_map _ (show Continuous fun a : FiniteAdeles₄ F => Matrix.diagonal fun _ : Fin 2 => a from
    Continuous.matrix_diagonal (continuous_pi fun _ => continuous_id))
theorem sc_rat (Q : Quat F) (a : Fˣ) :
    GeneralLinearGroup.scalar (Fin 2) (FiniteAdeleRing.unitEmbedding (𝓞 F) F a) ∈ Q.Γ := by
  refine ⟨Units.map (algebraMap F Q.D).toMonoidHom a, Units.ext ?_⟩
  show Q.ι (algebraMap F Q.D a) = Matrix.scalar (Fin 2) (algebraMap F (FiniteAdeles₄ F) a)
  rw [AlgHom.commutes]
  rfl
theorem cc (Q : Quat F)
    (hX : ∀ K : Subgroup (FiniteAdelicGL2 F), IsOpen (K : Set (FiniteAdelicGL2 F)) → ∃ X : Finset (FiniteAdelicGL2 F), ∀ x, ∃ γ ∈ Q.Γ, ∃ y ∈ X, ∃ k ∈ K, x = γ * y * k)
    {σ : Submodule ℂ (FiniteAdelicGL2 F → ℂ)} (h : Const Q.Γ σ) :
    ∃ ω : AutomorphicRepresentationsGL.Hecke F, (∀ x, ω.χ (x, 1) = 1) ∧ IsOfFinOrder ω.χ ∧
      ∀ f ∈ σ, ∀ (t : (FiniteAdeles₄ F)ˣ) x, f (x * GeneralLinearGroup.scalar _ t) = ω.χ (1, t) * f x := by
  have hfd := finiteDimensional_formsOfLevel_of_isOpen Q.Γ hX
  obtain ⟨c, hc⟩ := char_of h hfd (GeneralLinearGroup.scalar (Fin 2) : (FiniteAdeles₄ F)ˣ →* FiniteAdelicGL2 F) fun z g f _ => funext fun x => by
    show f (x * _ * g) = f (x * g * _)
    rw [mul_assoc, mul_assoc, GeneralLinearGroup.scalar_commute]
  obtain ⟨f, hf, h0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h.2.1
  obtain ⟨K, hK, hfK⟩ := (mem_formsOfOpenLevel_iff Q.Γ).1 (h.1 hf)
  obtain ⟨x, hx⟩ : ∃ x, f x ≠ 0 := by
    by_contra hh; exact h0 (funext fun y => by_contra fun e => hh ⟨y, e⟩)
  have one : ∀ z, (c z : ℂ) * f x = f x → c z = 1 := fun z e =>
    Units.ext (mul_right_cancel₀ hx (by simpa using e))
  have hcc : Continuous c := cont_of_ker c (U := GeneralLinearGroup.scalar (Fin 2) ⁻¹' (K : Set (FiniteAdelicGL2 F))) (hK.preimage sc_cont)
    (by simp [K.one_mem]) fun z hz => one z (by rw [← hc z f hf x, hfK.2 _ hz])
  obtain ⟨n, hn, hp⟩ := char_fin hX (h.1 hf) h0 _ c fun z x => hc z f hf x
  refine ⟨⟨c.comp (MonoidHom.snd _ _), hcc.comp continuous_snd, fun a => ?_⟩, fun _ => ?_, ?_, fun f hf t x => hc t f hf x⟩
  · refine one _ ?_
    show (c (FiniteAdeleRing.unitEmbedding (𝓞 F) F a) : ℂ) * f x = f x
    rw [← hc _ f hf x, ← GeneralLinearGroup.scalar_commute, hfK.1 _ (sc_rat Q a)]
  · simp
  · exact isOfFinOrder_iff_pow_eq_one.2 ⟨n, hn, MonoidHom.ext fun a => by simp [hp]⟩
end gl
end QuaternionJacquetLanglands.FixedVectorFiniteness
namespace QuaternionJacquetLanglands
open FixedVectorFiniteness in
theorem ss : Alg → Cls → Mean → FormsAdmissibleSemisimple := fun _ hC hM F _ _ _ Q => by
  obtain ⟨hX, -, -⟩ := hC F Q
  obtain ⟨m, hmi, hmp⟩ := hM F Q
  have hfd := finiteDimensional_formsOfLevel_of_isOpen Q.Γ hX
  refine ⟨fun f => mem_SF_iff_exists_open_compact Q.Γ exJ, hfd, fun W hW hs => semi Q.Γ exJ hfd m hmi hmp W hW hs, fun σ h => ⟨?_, cc Q hX h⟩⟩
  exact ⟨stableSubspaceRep σ h.2.2.1, σ.subtype, stableSubspaceRep_model _, ⟨stableSubspaceRep_smooth h.1 _, stableSubspaceRep_irreducible h⟩, formsSubrep_admissible h.1 _ hfd,
    formsSubrep_isUnitarizableSmooth h.1 _ m hmi hmp, fun v ρ => and_congr_right fun _ => has_iff_exists_intertwiner_stableSubspaceRep (localToFiniteAdelicGL2 v) _ ρ⟩
end QuaternionJacquetLanglands
