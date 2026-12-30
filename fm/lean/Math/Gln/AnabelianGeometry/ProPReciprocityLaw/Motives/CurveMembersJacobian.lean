import Gln.AnabelianGeometry.ProPReciprocityLaw.Descent.Levels
import Gln.AnabelianGeometry.ProPReciprocityLaw.Family.Varieties.Conjugates
import Gln.AnabelianGeometry.ProPReciprocityLaw.Motives.CurveMembersKummer
import Gln.AnabelianGeometry.ProPReciprocityLaw.Motives.CurveMembersRosati
import Gln.AnabelianGeometry.ProPReciprocityLaw.Motives.GlobalMembersHomology
import Gln.AnabelianGeometry.ProPReciprocityLaw.Motives.Steps

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.ProP.Motives
open Filter Matrix Module Family GlobalMembers Forms.Rigidity Descent.Levels
open Varieties (rosati)
open scoped Pointwise

variable {p : ℕ} [Fact p.Prime] {k P : Type} [Field k] [Group P] [TopologicalSpace P]

structure LevelJacobian (j : k →+* ℂ) (C : Curve p k P) (U : Subgroup P) where
  g : ℕ
  Ω : Matrix (Fin g) (Fin g) ℂ
  isPeriodMatrix : IsPeriodMatrix Ω
  isDefinedOver : IsDefinedOver (j '' C.constants) Ω
  basis : Basis (Fin (g + g)) ℚ_[p] (rationalLayer p U)
  deck : P →* Matrix (Fin (g + g)) (Fin (g + g)) ℤ
  isHom : ∀ δ, IsHom Ω Ω (deck δ)
  coordinates_conj : ∀ δ x, coordinates basis (δ * x * δ⁻¹) = (deck δ).map Int.cast *ᵥ coordinates basis x
  isLieEigenvalue : 2 ≤ g → ∀ (δ : P) (ζ : ℂ), (∀ n : ℕ, δ ^ n ∈ U → ζ ^ n = 1) → IsLieEigenvalue Ω (deck δ) ζ
  equivariant : ∀ᶠ σ in globalGalois k, ∀ σ' : ℂ ≃+* ℂ, (∀ c, σ' (j c) = j (σ c)) →
    ∃ γ, IsTateMatrix (l := p) σ' Ω Ω γ ∧
      ∀ x, coordinates basis (C.aut σ x) = γ.map PadicInt.Coe.ringHom *ᵥ coordinates basis x

namespace CurveMembers

section homology
variable {N : ℕ} {G : Type} [Group G] [TopologicalSpace G] {h : G → Fin N → ℚ_[p]}

theorem IsHomology.comp (hh : IsHomology h) (e : P ≃ₜ* G) : IsHomology (h ∘ e) where
  continuous := hh.continuous.comp (map_continuous e)
  map_mul s t := by simp [hh.map_mul]
  eq_zero v hv := hh.eq_zero v (e.surjective.forall.2 hv)
  exists_eq f hf hmul := (hh.exists_eq (f ∘ e.symm) (hf.comp (map_continuous e.symm)) (by simp [hmul])).imp
    fun v hv s => by simpa using hv (e s)

theorem IsHomology.mulVec (hh : IsHomology h) {A B : Matrix (Fin N) (Fin N) ℚ_[p]} (hAB : A * B = 1) :
    IsHomology (B *ᵥ h ·) where
  continuous := continuous_const.matrix_mulVec hh.continuous
  map_mul s t := by simp [hh.map_mul, mulVec_add]
  eq_zero v hv := by
    simpa [mul_eq_one_comm.1 hAB] using
      congrArg (· ᵥ* A) (hh.eq_zero (v ᵥ* B) (by simpa only [dotProduct_mulVec] using hv))
  exists_eq f hf hmul := (hh.exists_eq f hf hmul).elim fun v hv =>
    ⟨v ᵥ* A, by simpa [dotProduct_mulVec, hAB] using hv⟩

theorem coordinates_of_notMem {U : Subgroup P} (B : Basis (Fin N) ℚ_[p] (rationalLayer p U)) {x : P}
    (hx : x ∉ U) : coordinates B x = 0 :=
  funext fun i => (B i).2.2.1 x hx

theorem IsHomology.exists_basis [IsTopologicalGroup P] {U : OpenSubgroup P} {h : U.toSubgroup → Fin N → ℚ_[p]}
    (hh : IsHomology h) :
    ∃ B : Basis (Fin N) ℚ_[p] (rationalLayer p U.toSubgroup), ∀ x, coordinates B x.1 = h x := by
  let H : P → Fin N → ℚ_[p] := Function.extend Subtype.val h 0
  have h₁ (x) : H x.1 = h x := Subtype.val_injective.extend_apply ..
  have h₀ (x) (hx : x ∉ U.toSubgroup) : H x = 0 := Function.extend_apply' _ _ _ fun ⟨y, e⟩ => hx (e ▸ y.2)
  have hc : Continuous H := continuous_iff_continuousAt.2 fun x => by
    by_cases hx : x ∈ U
    · exact ((continuousOn_iff_continuous_domRestrict (f := H)).2
        (hh.continuous.congr fun x => (h₁ x).symm)).continuousAt (U.isOpen.mem_nhds hx)
    · exact EventuallyEq.continuousAt (y := 0) (mem_of_superset (U.isClosed.compl_mem_nhds hx) h₀)
  let f (i : Fin N) : rationalLayer p U.toSubgroup := ⟨(H · i), continuous_pi_iff.1 hc i,
    fun x hx => congrFun (h₀ x hx) i, fun x hx y hy => by
      simpa [← h₁] using congrFun (hh.map_mul ⟨x, hx⟩ ⟨y, hy⟩) i⟩
  have hf (v : Fin N → ℚ_[p]) (x) : (∑ i, v i • f i).1 x = v ⬝ᵥ H x := by simp [f, dotProduct]
  refine ⟨.mk (v := f) (Fintype.linearIndependent_iff.2 fun v hv => congrFun (hh.eq_zero v fun x => ?_))
    fun u _ => ?_, fun x => funext fun i => by simp [coordinates, f, h₁]⟩
  · rw [← h₁, ← hf, hv]
    rfl
  obtain ⟨v, hv⟩ := hh.exists_eq (u.1 ·) (u.2.1.comp continuous_subtype_val) fun x y => u.2.2.2 _ x.2 _ y.2
  refine (Submodule.mem_span_range_iff_exists_fun _).2 ⟨v, Subtype.ext (funext fun x => ?_)⟩
  by_cases hx : x ∈ U.toSubgroup
  · rw [hf, h₁ ⟨x, hx⟩, hv]
  · rw [hf, h₀ x hx, u.2.2.1 x hx, dotProduct_zero]

end homology

variable (C : Curve p k P) (U : OpenNormalSubgroup P)

omit [Fact p.Prime] in
theorem lift_mem_level (σ : k ≃+* k) (y : C.E) :
    C.lift σ y ∈ C.level U.toSubgroup ↔ ∀ γ, C.aut σ γ ∈ U.toSubgroup → γ • y = y := by
  rw [C.mem_level, (C.aut σ).surjective.forall]
  simp [← C.lift_smul]

def deck : P →* C.level U.toSubgroup ≃ₐ[k] C.level U.toSubgroup :=
  .mk' (fun δ => .ofRingEquiv (f := (MulSemiringAction.toRingEquiv P C.E δ).restrict _ _ fun y =>
      ⟨C.smul_mem_level δ, fun h => by simpa using C.smul_mem_level δ⁻¹ h⟩)
    fun c => Subtype.ext (smul_algebraMap δ c))
    fun γ δ => AlgEquiv.ext fun y => Subtype.ext (mul_smul γ δ y.1)

variable [IsTopologicalGroup P] [CompactSpace P]

omit [Fact p.Prime] in
theorem deck_eq_one (δ : P) : deck C U δ = 1 ↔ δ ∈ U.toSubgroup :=
  ⟨fun h => C.mem_of_smul_eq U.isClosed fun y hy => congrArg Subtype.val (AlgEquiv.congr_fun h ⟨y, hy⟩),
    fun h => AlgEquiv.ext fun y => Subtype.ext (C.mem_level.1 y.2 δ h)⟩

omit [Fact p.Prime] in
theorem mem_of_deck_fixes (v : Place k (C.level U.toSubgroup)) {δ : P}
    (h : ∀ y, deck C U δ y ∈ v.ring ↔ y ∈ v.ring) : δ ∈ U.toSubgroup := by
  obtain ⟨w, hw⟩ := v.exists_over (C.level U.toSubgroup).val
  obtain ⟨w', hw'⟩ := w.exists_over (MulSemiringAction.toAlgHom k C.E δ⁻¹)
  replace hw' (y) : y ∈ w'.ring ↔ δ • y ∈ w.ring := by simpa using hw' (δ • y)
  obtain ⟨γ, hγ, e⟩ := C.exists_smul_place_eq U.toOpenSubgroup (w := w) (w' := w') fun y hy =>
    (hw ⟨y, hy⟩).trans ((hw' y).trans ((hw (deck C U δ ⟨y, hy⟩)).trans (h _))).symm
  rw [← inv_mem_iff, inv_eq_of_mul_eq_one_right (C.unramified w.ring w.ne_top w.algebraMap_mem (δ * γ)
    (by rw [mul_smul, e, smul_valuationSubring_eq_iff.2 hw']))]
  exact hγ

section complex
variable [Algebra ℂ k] [Algebra ℂ C.E] [IsScalarTower ℂ k C.E] {κ : k ≃+* ℂ}
  (hκ : ∀ c, algebraMap ℂ k (κ c) = c)
include hκ

omit [Fact p.Prime] in
theorem isFunctionField_complex : IsFunctionField ℂ (C.level U.toSubgroup) := by
  have : Module.Finite ℂ k := .of_surjective (Algebra.linearMap ℂ k) fun c => ⟨_, hκ c⟩
  obtain ⟨_, h⟩ := (isFunctionField_iff k (C.level U.toSubgroup)).1 inferInstance
  exact (isFunctionField_iff _ _).2 ⟨.comp ℂ k _, by rw [← trdeg_add_eq ℂ k, h, trdeg_eq_zero, zero_add]⟩

theorem algebraMap_complex {E : Type} [Field E] [Algebra k E] [Algebra ℂ E] [IsScalarTower ℂ k E] (c : k) :
    algebraMap ℂ E (κ c) = algebraMap k E c := by
  rw [IsScalarTower.algebraMap_apply ℂ k, hκ]

omit [Fact p.Prime] [IsTopologicalGroup P] [CompactSpace P] in
theorem lift_complex {σ : k ≃+* k} (hσ : σ ∈ C.galois) {σ' : ℂ ≃+* ℂ} (h : ∀ c, σ' (κ c) = κ (σ c)) :
    ∀ c, C.lift σ (algebraMap ℂ _ c) = algebraMap ℂ _ (σ' c) :=
  κ.surjective.forall.2 fun c => by simp only [h, algebraMap_complex hκ, C.lift_algebraMap σ hσ]

variable {g : ℕ} {Ω : Matrix (Fin g) (Fin g) ℂ} {b : (Fin (g + g) → ℚ_[p]) →+ ProPGrothendieck.FW.To ℂ (C.level U.toSubgroup)}
  (hJ : IsJacobian Ω b)
include hJ

theorem isDefinedOver_level {T : Set P} (hfin : T.Finite) (hT : Dense (Subgroup.closure T : Set P)) :
    IsDefinedOver (κ '' C.constants) Ω := by
  let G : Subgroup (ℂ ≃+* ℂ) :=
    { carrier := {σ | ∃ s : RingAut (C.level U.toSubgroup), ∀ c, s (algebraMap ℂ _ c) = algebraMap ℂ _ (σ c)}
      one_mem' := ⟨1, fun _ => rfl⟩
      mul_mem' := fun ⟨s, hs⟩ ⟨t, ht⟩ => ⟨s * t, fun c => (congrArg s (ht c)).trans (hs _)⟩
      inv_mem' := fun ⟨s, hs⟩ => ⟨s.symm, fun c => by simp [s.symm_apply_eq, hs]⟩ }
  refine hJ.isDefinedOver _ G (C.constants.countable_toSet.image _) ?_ fun _ => id
  let H := fixingSubgroup (ℂ ≃+* ℂ) (κ '' C.constants)
  let r (σ : H) : k ≃+* k := κ.trans (σ.1.trans κ.symm)
  have hr (σ : H) := lift_complex C hκ (σ := r σ) (σ' := σ.1)
    (fun c => κ.symm_apply_eq.2 (σ.2 ⟨_, c, c.2, rfl⟩)) (by simp [r])
  let q (σ : H) : P →* P ⧸ U.toSubgroup := (QuotientGroup.mk' _).comp (C.aut (r σ)).toMonoidHom
  have hq (σ : H) : IsLocallyConstant (q σ) := (isLocallyConstant_mk U).comp_continuous (C.continuous_aut _)
  have key (σ τ : H) (h : q σ = q τ) : σ.1 * τ.1⁻¹ ∈ G := by
    have hU (γ : P) : C.aut (r σ) γ ∈ U.toSubgroup ↔ C.aut (r τ) γ ∈ U.toSubgroup := by
      simpa [q] using congr($h γ = 1)
    refine ⟨((C.lift (r τ)).symm.trans (C.lift (r σ))).restrict _ _
      ((C.lift (r τ)).surjective.forall.2 fun y => ?_), fun c => Subtype.ext ?_⟩
    · simp only [RingEquiv.trans_apply, RingEquiv.symm_apply_apply, lift_mem_level, hU]
    · exact (congrArg (C.lift (r σ)) ((RingEquiv.symm_apply_eq _).2
        ((hr τ _).trans (congrArg _ (τ.1.apply_symm_apply c))).symm)).trans (hr σ _)
  have := hfin.to_subtype
  have : Finite (H ⧸ G.subgroupOf H) := .of_injective (fun c (x : T) => q c.out⁻¹ x) fun c d h => by
    rw [← c.out_eq', ← d.out_eq']
    exact QuotientGroup.eq.2 (key _ _ (eq_of_eqOn_generators hT (hq _) (hq _) fun x hx => congrFun h ⟨x, hx⟩))
  exact Subgroup.index_ne_zero_of_finite

theorem exists_basis : ∃ B : Basis (Fin (g + g)) ℚ_[p] (rationalLayer p U.toSubgroup),
    ∀ (ε : C.E ≃+* C.E) (α : P → P) (t : RingAut (C.level U.toSubgroup)) (σ : ℂ ≃+* ℂ)
      (M : Matrix (Fin (g + g)) (Fin (g + g)) ℚ_[p]), (∀ γ y, ε (γ • y) = α γ • ε y) →
      (∀ γ, γ ∈ U.toSubgroup ↔ α γ ∈ U.toSubgroup) → (∀ y, t y = ε y) →
      (∀ c, t (algebraMap ℂ _ c) = algebraMap ℂ _ (σ c)) →
      (∀ v, ProPGrothendieck.FW.Ph t.symm.toRingHom (b v) (b (M *ᵥ v))) → ∀ x,
        ((riemannForm ℚ_[p] g)ᵀ * Mᵀ * riemannForm ℚ_[p] g) *ᵥ coordinates B (α x) =
          ((cyclotomicCharacter ℂ p σ : ℤ_[p]) : ℚ_[p]) • coordinates B x := by
  have := isFunctionField_complex C U hκ
  have : IsScalarTower ℂ (C.level U.toSubgroup) C.E := .to₁₃₄ ℂ k _ _
  have := compactSpace_openSubgroup U.toOpenSubgroup
  let e : U.toSubgroup ≃ₜ* Gal(C.E/C.level U.toSubgroup) :=
    galoisEquiv _ fun y => (C.isOpen y).preimage continuous_subtype_val
  have hE : IsUnramifiedCover ℂ (C.level U.toSubgroup) C.E :=
    killsInertia_of_mulEquiv e.toMulEquiv (fun _ _ => rfl) fun w γ h => e.map_eq_one_iff.2 <| Subtype.ext <|
      C.unramified w.ring w.ne_top (fun c => algebraMap_complex hκ (E := C.E) c ▸ w.algebraMap_mem _) γ h
  obtain ⟨h, hh, hM⟩ := exists_isHomology (b := b) hE
    (fun f hf => C.exists_root f fun V hV hk =>
      hf ⟨V, hV, fun c => IsScalarTower.algebraMap_apply ℂ k C.E c ▸ hk _⟩)
    ⟨fun v => by rw [hJ.ker, pi_norm_le_iff_of_nonneg zero_le_one], hJ.range⟩
  obtain ⟨B, hB⟩ := ((hh.comp e).mulVec (riemannForm_mul_transpose ℚ_[p])).exists_basis
  refine ⟨B, fun ε α t σ M hα hU hε ht hb x => ?_⟩
  by_cases hx : x ∈ U.toSubgroup
  · rw [hB ⟨x, hx⟩, hB ⟨_, (hU x).1 hx⟩, mulVec_mulVec, mul_assoc, riemannForm_mul_transpose, mul_one,
      ← mulVec_mulVec, ← mulVec_smul]
    exact congrArg _ (hM ε t σ M hε ht hb _ _ fun y => (hα x y).symm)
  · simp [coordinates_of_notMem B hx, coordinates_of_notMem B (mt (hU x).2 hx)]

theorem exists_isHom_deck (δ : P) : ∃ φ, IsHom Ω Ω φ ∧
    (∀ v, ProPGrothendieck.FW.Ph (deck C U δ).symm.toRingEquiv.toRingHom (b v) (b (φ.map Int.cast *ᵥ v))) ∧
    (2 ≤ g → ∀ ζ : ℂ, (∀ n : ℕ, δ ^ n ∈ U.toSubgroup → ζ ^ n = 1) → IsLieEigenvalue Ω φ ζ) := by
  let s := (AlgEquiv.restrictScalarsHom ℂ).comp (deck C U)
  have hs (n : ℕ) : s δ ^ n = 1 ↔ δ ^ n ∈ U.toSubgroup := by
    rw [← map_pow, ← deck_eq_one C]
    simp only [AlgEquiv.ext_iff]
    rfl
  obtain ⟨φ, hφ, hb, h⟩ := hJ.exists_isHom (s δ)
  refine ⟨φ, hφ, hb, fun hg ζ hζ => h hg (isOfFinOrder_iff_pow_eq_one.2
    ⟨_, U.index_ne_zero_of_finite.bot_lt, (hs _).2 (U.pow_index_mem δ)⟩) (fun V n hV => ?_) ζ
    (hζ _ ((hs _).1 (pow_orderOf_eq_one _)))⟩
  rw [← map_pow] at hV
  exact (hs n).2 (mem_of_deck_fixes C U ⟨V.1, V.2.2, fun c => by
    simpa only [algebraMap_complex hκ] using V.2.1 (κ c)⟩ hV)

end complex
end CurveMembers

open CurveMembers in
theorem nonempty_levelJacobian [IsTopologicalGroup P] [CompactSpace P] [TotallyDisconnectedSpace P]
    (hp : p ≠ 2) (jacobians : JacobiansExist p) {g : ℕ} (hP : IsProSurfaceGroup p g P) (κ : k ≃+* ℂ)
    (C : Curve p k P) (U : OpenNormalSubgroup P) : Nonempty (LevelJacobian κ.toRingHom C U.toSubgroup) := by
  let := κ.symm.toRingHom.toAlgebra
  let := ((algebraMap k C.E).comp κ.symm.toRingHom).toAlgebra
  have : IsScalarTower ℂ k C.E := .of_algebraMap_eq' rfl
  have hκ (c : k) : algebraMap ℂ k (κ c) = c := κ.symm_apply_apply c
  have := isFunctionField_complex C U hκ
  obtain ⟨n, Ω, b, hJ⟩ := jacobians _ (fn ℂ (C.level U.toSubgroup))
  have hΩ := hJ.isPeriodMatrix
  obtain ⟨T, hfin, hT⟩ : ∃ T : Set P, T.Finite ∧ Dense (Subgroup.closure T : Set P) := by
    obtain ⟨T, hfin, hT⟩ := exists_generators hP (U := ⊤) isOpen_univ
    refine ⟨Subgroup.subtype ⊤ '' T, hfin.image _, ?_⟩
    rw [← MonoidHom.map_closure]
    exact Subgroup.topEquiv.surjective.denseRange.dense_image continuous_subtype_val hT
  obtain ⟨B, hB⟩ := exists_basis C U hκ hJ
  choose φ hφ hb hLie using exists_isHom_deck C U hκ hJ
  have conj (δ x : P) : coordinates B (δ * x * δ⁻¹) = (rosati (φ δ⁻¹)).map Int.cast *ᵥ coordinates B x := by
    have := hB (MulSemiringAction.toRingEquiv P C.E δ⁻¹) (δ⁻¹ * · * δ) (deck C U δ⁻¹).toRingEquiv 1 _
      (by simp [mul_smul]) (fun γ => by rw [U.isNormal'.mem_comm_iff, mul_inv_cancel_left]) (fun _ => rfl)
      ((deck C U δ⁻¹).restrictScalars ℂ).commutes (hb δ⁻¹) (δ * x * δ⁻¹)
    rw [rosati_map]
    simpa [mul_assoc] using this.symm
  have ext {A A' : Matrix _ _ ℤ} (h : ∀ x, A.map Int.cast *ᵥ coordinates B x = A'.map Int.cast *ᵥ coordinates B x) :
      A = A' := map_injective Int.cast_injective (eq_of_mulVec_coordinates B h)
  refine ⟨{
    g := n, Ω, isPeriodMatrix := hΩ, basis := B
    isDefinedOver := isDefinedOver_level C U hκ hJ hfin hT
    deck.toFun δ := rosati (φ δ⁻¹)
    deck.map_one' := ext fun x => by rw [← conj]; simp
    deck.map_mul' γ δ := ext fun x => by
      rw [← conj, Subvarieties.intCast_mul, ← mulVec_mulVec, ← conj, ← conj]
      simp [mul_assoc]
    isHom δ := Varieties.isHom_rosati hΩ hΩ (hφ _)
    coordinates_conj := conj
    isLieEigenvalue hn δ ζ hζ := isLieEigenvalue_rosati hΩ (hφ _) <| hLie _ hn _ fun m hm => by
      rw [← star_pow, hζ m (by simpa using hm), star_one]
    equivariant := ?_ }⟩
  obtain ⟨s, hs⟩ := eventually_globalGalois.1 hJ.exists_isTateMatrix
  obtain ⟨s', -, hs'⟩ := Varieties.exists_finset_tate hp hΩ 0
  filter_upwards [C.eventually_mem_galois, C.eventually_mem_iff_aut_mem U.toOpenSubgroup,
    s.eventually_all.2 fun y _ => C.eventually_lift_eq y.1,
    s'.eventually_all.2 fun z _ => mem_iInf_of_mem (κ.symm z) (mem_principal_self _)]
    with σ hσ hU hfix hfix' σ' hσ'
  let t : RingAut (C.level U.toSubgroup) := (C.lift σ).restrict _ _ fun y => by
    rw [lift_mem_level, C.mem_level]
    simp only [← hU]
  have ht (c : ℂ) : t (algebraMap ℂ _ c) = algebraMap ℂ _ (σ' c) := Subtype.ext (lift_complex C hκ hσ hσ' c)
  obtain ⟨γ, hγ, hb⟩ := hs t (fun y hy => Subtype.ext (hfix y hy)) σ' ht
  refine ⟨γ, hγ, fun x => ?_⟩
  have key := hB (C.lift σ) (C.aut σ) t σ' _ (C.lift_smul σ) hU (fun _ => rfl) ht hb x
  have weil : (γ.map PadicInt.Coe.ringHom)ᵀ * riemannForm ℚ_[p] n * γ.map PadicInt.Coe.ringHom =
      ((cyclotomicCharacter ℂ p σ' : ℤ_[p]) : ℚ_[p]) • riemannForm ℚ_[p] n := by
    have := congrArg (PadicInt.Coe.ringHom (p := p)).mapMatrix <| Varieties.multiplier_of_isTateMatrix hp hΩ hΩ
      (hs' σ' fun z hz => by simpa [hfix' z hz] using hσ' (κ.symm z)).1 hγ
    simp only [map_mul, RingHom.mapMatrix_apply, transpose_map, map_smul' _ _ _ (map_mul _),
      map_riemannForm] at this
    exact this
  exact eq_mulVec_of_similitude (by simp) weil key

end MainClauses.AnabelianReciprocity.ProP.Motives
