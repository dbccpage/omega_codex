import Gln.AnabelianGeometry.ReciprocityLaw.UnrestrictedRamification.UnfilledLayers
import Gln.AnabelianGeometry.ReciprocityLaw.UnrestrictedRamification.HodgeTateRepresentations

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.Strong
open NumberField Filter Matrix Module Submodule Weights DualBasis Extension
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal (padicAbsGaloisGroup padicAbsGalois_smul_algebraMap padicAbsGalois_smul_coe)
open AbsoluteGrothendieck.L0 (chi)

variable {K : Type} [Field K] {X : Extension K} {Y : X.Level} {p : ℕ} [Fact p.Prime]
  {κ : AlgebraicClosure K →+* PadicAlgCl p}

namespace PullBack

variable (Y κ) in
abbrev embedding : AlgebraicClosure Y.L →+* ℂ_[p] := (algebraMap _ _).comp (κ.comp Y.τ.toRingHom)

theorem exists_embedding (ι : AlgebraicClosure Y.L →+* ℂ_[p]) : ∃ κ, ι = embedding Y κ := by
  obtain ⟨κ, rfl⟩ := Embedding.exists_factorization ι
  exact ⟨κ.comp Y.τ.symm.toRingHom, RingHom.ext fun y =>
    congrArg (fun y => algebraMap _ ℂ_[p] (κ y)) (Y.τ.symm_apply_apply y).symm⟩

theorem isOver_embedding [NumberField K] {v : Place K} : IsOver (embedding Y κ) v ↔ Induces κ v := by
  simp [IsOver, Induces]

variable (Y κ) in
theorem exists_geom : ∃ O : Subgroup (localProj X κ).ker, IsOpen (O : Set (localProj X κ).ker) ∧
    ∀ u, u ∈ O ↔ u.1.1.1 ∈ Y.R :=
  ⟨(Y.R.toSubgroup.comap (localInclusion X κ)).subgroupOf _,
    Y.R.isOpen.preimage ((continuous_localInclusion X κ).comp continuous_subtype_val),
    fun _ => Iff.rfl⟩

variable (V : Y.Layer p)

theorem exists_eigenbasis
    (h : hodgeTatePart V.ρ (embedding Y κ) 0 ⊔ hodgeTatePart V.ρ (embedding Y κ) 1 = ⊤) :
    ∃ (b : Basis (Fin V.N) ℂ_[p] (Fin V.N → ℂ_[p])) (w : Fin V.N → ℕ),
      (hodgeTatePart V.ρ (embedding Y κ) 1 ≠ ⊥ → ∃ i, w i = 1) ∧ ∀ i, w i ≤ 1 ∧
        ∀ (z : localGroup X κ) (hz : z.1.1 ∈ Y.R),
          act V ⟨_, hz⟩ z.1.2 (b i) = chi p z.1.2 ^ w i • b i := by
  simp only [hodgeTatePart_eq_span] at h ⊢
  obtain ⟨b, w, hw, hb⟩ := Parts.exists_basis (fun w => {x | ∀ (σ : GaloisGroup Y.L) (s : padicAbsGaloisGroup p),
    (∀ y, κ (Y.τ (σ y)) = s (κ (Y.τ y))) →
      matrixOver V.ρ ℂ_[p] σ *ᵥ (fun i => s • x i) = chi p s ^ w • x}) h
  exact ⟨b, w, hw, fun i => ⟨(hb i).1, fun z hz => (hb i).2 _ _ fun y =>
    (congrArg κ (Y.proj_apply _ y)).trans (z.2 _)⟩⟩

theorem weightOne (h : hodgeTatePart V.ρ (embedding Y κ) 0 ⊔ hodgeTatePart V.ρ (embedding Y κ) 1 = ⊤)
    (h1 : hodgeTatePart V.ρ (embedding Y κ) 1 ≠ ⊥) : AbsoluteGrothendieck.CharacterOnH2FromWeights.W1E p (localProj X κ) := by
  obtain ⟨O, ho, hO⟩ := exists_geom Y κ
  obtain ⟨b, w, hw, hb⟩ := exists_eigenbasis V h
  obtain ⟨i, hi⟩ := hw h1
  refine ⟨O, character V O (b.coord i), Y.R.toSubgroup.comap (localInclusion X κ), ho,
    Y.R.isOpen.preimage (continuous_localInclusion X κ), fun h => ?_, isHom_character V hO _,
    fun z hz => ?_⟩
  · simpa using LinearMap.congr_fun ((map_eq_zero_iff _ (character_injective V hO)).1 h) (b i)
  · have := character_coord_conj V hO b _ z hz (fun j => (hb j).2 z hz) i
    rwa [hi, pow_one] at this

section
variable {O : Subgroup (localProj X κ).ker} (hO : ∀ u, u ∈ O ↔ u.1.1.1 ∈ Y.R)
include hO

theorem exists_character_eq (hX : X.IsFinitelyGenerated) (hC : X.cuspGroups = ∅) {φ : O → ℂ_[p]}
    (hφ : AbsoluteGrothendieck.FreeProPHodgeTateWeights.isContinuousHomToCp p O φ) : ∃ l, character V O l = φ := by
  let j (x : Y.proj.ker) : Y.geom := ⟨_, Layers.Existence.mem_geom x⟩
  have hj : Continuous j := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
  obtain ⟨g, hg⟩ := hX.exists_linearMap V (fun x => φ ((geomEquiv hO).symm (j x)))
    (hφ.1.comp ((geomEquiv hO).symm.continuous.comp hj))
    (fun x y => (congrArg φ (map_mul (geomEquiv hO).symm (j x) (j y))).trans (hφ.2 _ _))
    (by simp [cuspidal, hC])
  refine ⟨Fintype.linearCombination _ fun i => g fun j => if i = j then 1 else 0,
    funext ((geomEquiv hO).symm.surjective.forall.2 fun x => ?_)⟩
  refine .symm ((hg ⟨⟨x, x.2.1⟩, (Y.mem_ker_proj _).2 x.2.2⟩).trans ?_)
  rw [g.pi_apply_eq_sum_univ]
  simp only [Algebra.smul_def]
  rfl

theorem mem_hodgeTateForms {x : Fin V.N → ℂ_[p]} {w : ℕ} (h : ∀ᶠ z : localGroup X κ in nhds 1,
    ∀ u : O, x ⬝ᵥ cls V (z.1.1 * u.1.1.1.1 * z.1.1⁻¹) =
      chi p z.1.2 ^ w * z.1.2 • (x ⬝ᵥ cls V u.1.1.1.1)) :
    x ∈ hodgeTateForms V.ρ (embedding Y κ) w := by
  obtain ⟨R, hR⟩ := (eventually_localGroup X κ).1 h
  refine subset_span (mem_of_superset ((Y.isOpenMap_proj _
    (R.isOpen.preimage continuous_subtype_val)).mem_nhds ⟨1, R.one_mem, map_one _⟩) ?_)
  rintro _ ⟨r, hr, rfl⟩ t ht hs
  obtain ⟨s, rfl⟩ := (continuous_ringEquiv_iff t).1 ht
  replace hs (y) : κ (Y.τ (Y.proj r y)) = s (κ (Y.τ y)) :=
    (algebraMap _ ℂ_[p]).injective ((hs y).symm.trans (padicAbsGalois_smul_coe s _))
  rw [cyclotomicCharacter_eq_local (κ.comp Y.τ.toRingHom) hs]
  refine (dotProductEquiv ℂ_[p] _).injective (character_injective V hO (funext fun u => ?_))
  have hcls (i) : s • cls V u.1.1.1.1 i = cls V u.1.1.1.1 i := padicAbsGalois_smul_algebraMap s _
  have := hR ⟨(r, s), Y.τ.surjective.forall.2 fun y => (congrArg κ (Y.proj_apply r y)).symm.trans (hs y)⟩
    hr u
  dsimp only at this
  rw [cls_conj V r s] at this
  change x ⬝ᵥ (matrixOver V.ρ ℂ_[p] (Y.proj r) *ᵥ fun i => s • cls V u.1.1.1.1 i) = _ at this
  rw [funext hcls, dotProduct_mulVec] at this
  refine this.trans (.trans ?_ (smul_dotProduct (chi p s ^ w) (fun i => s • x i) _).symm)
  exact congrArg (chi p s ^ w * ·) (((MulSemiringAction.toRingHom _ ℂ_[p] s).map_dotProduct _ _).trans
    (congrArg _ (funext hcls)))

end

theorem hodgeTate_of_local (hX : X.IsFinitelyGenerated) (hC : X.cuspGroups = ∅)
    (h : AbsoluteGrothendieck.CrossedProductExtension.KernelHomologyHodgeTateZeroOne p (localProj X κ)) :
    hodgeTatePart V.ρ (embedding Y κ) 0 ⊔ hodgeTatePart V.ρ (embedding Y κ) 1 = ⊤ := by
  obtain ⟨O, ho, hO⟩ := exists_geom Y κ
  let Φ := character V O ∘ₗ (dotProductEquiv ℂ_[p] (Fin V.N)).toLinearMap
  have hΦ : Function.Injective Φ :=
    (character_injective V hO).comp (dotProductEquiv ℂ_[p] (Fin V.N)).injective
  refine Parts.hodgeTate_of_forms (eq_top_iff'.2 fun x => (comap_map_eq_of_injective hΦ _).le ?_)
  refine mem_comap.2 (span_le.2 ?_ (h O ho (Φ x) (isHom_character V hO (dotProductEquiv _ _ x))))
  rintro ψ ⟨hψ, k, U, hk, hU, h⟩
  obtain ⟨l, rfl⟩ := exists_character_eq V hO hX hC hψ
  obtain ⟨y, rfl⟩ := (dotProductEquiv ℂ_[p] _).surjective l
  have key (w : ℕ) (hw : k = w) : y ∈ hodgeTateForms V.ρ (embedding Y κ) w := by
    refine mem_hodgeTateForms V hO (mem_of_superset (hU.mem_nhds U.one_mem) fun z hz u => ?_)
    obtain ⟨_, h⟩ := h z hz u (MulAut.conjNormal z u.1) rfl
    rwa [hw, zpow_natCast] at h
  exact ⟨y, hk.elim (fun h => mem_sup_left (key 0 h)) fun h => mem_sup_right (key 1 h), rfl⟩

theorem local_of_hodgeTate [NumberField K] (hX : X.IsFinitelyGenerated) (hC : X.cuspGroups = ∅)
    (h : ∀ (Y : X.Level) (V : Y.Layer p),
      hodgeTatePart V.ρ (embedding Y κ) 0 ⊔ hodgeTatePart V.ρ (embedding Y κ) 1 = ⊤) :
    AbsoluteGrothendieck.CrossedProductExtension.KernelHomologyHodgeTateZeroOne p (localProj X κ) := by
  intro O ho φ hφ
  obtain ⟨Y, hY⟩ := X.exists_level_geom
    (OpenSubgroup.comap (localKerEquiv X κ).symm.toMonoidHom (localKerEquiv X κ).symm.continuous
      ⟨O, ho⟩)
  have hO (u) : u ∈ O ↔ u.1.1.1 ∈ Y.R := by
    obtain ⟨x, rfl⟩ := (localKerEquiv X κ).symm.surjective u
    exact (hY x).symm
  obtain ⟨V⟩ := hX.nonempty_layer (by simp [cuspidal, hC]) Y p
  obtain ⟨b, w, -, hb⟩ := exists_eigenbasis V (h Y V)
  obtain ⟨l, rfl⟩ := exists_character_eq V hO hX hC hφ
  rw [← b.sum_dual_apply_smul_coord l, map_sum]
  refine sum_mem fun i _ => ?_
  rw [map_smul]
  refine smul_mem _ _ (subset_span ⟨isHom_character V hO _, w i,
    Y.R.toSubgroup.comap (localInclusion X κ), by have := (hb i).1; omega,
    Y.R.isOpen.preimage (continuous_localInclusion X κ), fun z hz => ?_⟩)
  rw [zpow_natCast]
  exact character_coord_conj V hO b _ z hz (fun j => (hb j).2 z hz) i

theorem exists_quotient (V' : (Y.withCusps ∅).Layer p) : ∃ A : Matrix (Fin V.N) (Fin V'.N) ℚ_[p],
    Function.Surjective A.mulVec ∧ ∀ σ : GaloisGroup Y.L, A * (V'.ρ σ).val = (V.ρ σ).val * A := by
  choose c hc using fun i => V'.exists_dotProduct_cls (fun x => V.cls x i)
    (continuousOn_pi.1 V.continuousOn_cls i) (fun x hx y hy => congrFun (V.cls_mul hx hy) i)
    (by simp [cuspidal])
  have h (x) (hx : x ∈ Y.geom) : of c *ᵥ V'.cls x = V.cls x := funext fun i => (hc i x hx).symm
  refine ⟨of c, (LinearMap.range_eq_top (f := (of c).mulVecLin)).1 ?_,
    Y.surjective.forall.2 fun r => toLin'.injective ?_⟩
  · rw [eq_top_iff, ← V.span_cls, span_le]
    rintro _ ⟨x, hx, rfl⟩
    exact ⟨_, h x hx⟩
  · refine Layers.Classes.linearMap_ext_cls V' fun x hx => ?_
    simp only [toLin'_apply, ← mulVec_mulVec]
    rw [h x hx, ← V.cls_conj, ← h _ ⟨Y.R.mul_mem (Y.R.mul_mem r.2 hx.1) (Y.R.inv_mem r.2),
      X.proj.normal_ker.conj_mem x hx.2 r⟩]
    exact congrArg _ (V'.cls_conj r x).symm

theorem isFinitelyGenerated (hX : X.HasHyperbolicType) : (X.withCusps ∅).IsFinitelyGenerated :=
  let ⟨_, _, _, h⟩ := hX
  HasType.isFinitelyGenerated (X := X) h

theorem nonempty_layer (hX : X.HasHyperbolicType) (Y : (X.withCusps ∅).Level) (p : ℕ) [Fact p.Prime] :
    Nonempty (Y.Layer p) :=
  (isFinitelyGenerated hX).nonempty_layer (by simp [cuspidal]) Y p

theorem hodgeTate_layer (hX : X.HasHyperbolicType) (h : AbsoluteGrothendieck.CrossedProductExtension.KernelHomologyHodgeTateZeroOne p (localProj X κ)) :
    hodgeTatePart V.ρ (embedding Y κ) 0 ⊔ hodgeTatePart V.ρ (embedding Y κ) 1 = ⊤ := by
  obtain ⟨V'⟩ := nonempty_layer hX (Y.withCusps ∅) p
  obtain ⟨A, hs, hA⟩ := exists_quotient V V'
  exact Parts.hodgeTate_of_surjective hs hA (hodgeTate_of_local V' (isFinitelyGenerated hX) rfl h)

end PullBack

open PullBack in
theorem conversion : Conversion where
  nonempty_layer _ _ _ _ := nonempty_layer
  hodgeTateAt_iff K _ _ X hX p _ := by
    refine ⟨fun h κ => ?_, fun h Y V ι => ?_⟩
    · exact local_of_hodgeTate (X := X.withCusps ∅) (κ := κ) (isFinitelyGenerated hX) rfl
        fun Y V => h Y V _
    · obtain ⟨κ, rfl⟩ := exists_embedding ι
      exact hodgeTate_of_local V (isFinitelyGenerated hX) rfl (h κ)
  weightOne K _ _ X _ p _ h := by
    rintro ⟨Y, V, ι, h1⟩
    obtain ⟨κ, rfl⟩ := exists_embedding ι
    exact ⟨κ, weightOne (X := X.withCusps ∅) V (h Y V _) h1⟩
  layers K _ _ X hX p _ v h Y V ι hι := by
    obtain ⟨κ, rfl⟩ := exists_embedding ι
    rw [isOver_embedding] at hι
    have h := hodgeTate_layer V hX.type (h κ hι)
    exact ⟨h, fun h1 => ⟨κ, hι, weightOne V h h1⟩⟩

end MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.Strong
