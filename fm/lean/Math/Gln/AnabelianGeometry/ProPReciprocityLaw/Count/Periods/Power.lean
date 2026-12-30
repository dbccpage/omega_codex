import Gln.AnabelianGeometry.ProPReciprocityLaw.Count.Periods.Lefschetz
import Gln.AnabelianGeometry.ProPReciprocityLaw.Family.Varieties.Steps
import Gln.AnabelianGeometry.ProPReciprocityLaw.Index.DiscSteps
import Gln.AnabelianGeometry.ProPReciprocityLaw.Index.Data.Groups
import Gln.AbelianVarieties.PadicPeriodBound.SiegelFamilies.Parts.Part01
import Gln.AbelianVarieties.PadicPeriodBound.SiegelFamilies.PowerOfFamily.Values
import Gln.AbelianVarieties.PadicPeriodBound.SiegelFamilies.One

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.ProP.Count.Periods
open Matrix Module MumfordTateTateForms.LG
open MumfordTateTateForms (StandardAlternatingMatrix₂)
open Index (Specialisations decompositionSet)

variable {K₀ : IntermediateField ℚ ℂ} {n g l p : ℕ} [Fact l.Prime] [Fact p.Prime]

theorem trdeg_le (ι : ℂ ≃+* ℂ_[p]) {X : Set ℂ_[p]} {T : Finset ℂ}
    (h : ∀ c ∈ X, ι.symm c ∈ algebraicOver T) :
    Algebra.trdeg ℚ (IntermediateField.adjoin ℚ X) ≤ T.card := by
  have le : IntermediateField.adjoin ℚ X ≤
      (LevelRing.O.AuxiliaryExtensionField (.adjoin ℚ T)).comap ι.symm.toRingHom.toRatAlgHom :=
    IntermediateField.adjoin_le_iff.2 fun c hc => LevelRing.O.mem_algebraicClosure_iff_isAlgebraic.2 (h c hc)
  let f := ι.symm.toRingHom.toRatAlgHom.comp (IntermediateField.adjoin ℚ X).val
  have inj : Function.Injective f := f.injective
  refine ciSup_le' fun ⟨s, hs⟩ => ?_
  have indep : (AlgebraicIndependent.matroid ℚ ℂ).Indep (f '' s) :=
    AlgebraicIndependent.image (f := f) (AlgebraicIndependent.map' hs inj)
  have rank := indep.cardinalMk_le_cRk_of_subset (X := algebraicOver T)
    (Set.image_subset_iff.2 fun c _ => LevelRing.O.mem_algebraicClosure_iff_isAlgebraic.1 (le c.2))
  rw [Index.Package.algebraicOver_eq_closure, Matroid.cRk_closure, Cardinal.mk_image_eq inj] at rank
  exact rank.trans ((Matroid.cRk_le_cardinalMk _ _).trans (by simp))

theorem finiteDimensional_adjoin_image (ι : ℂ ≃+* ℂ_[p]) (K : IntermediateField ℚ ℂ)
    [FiniteDimensional ℚ K] : FiniteDimensional ℚ_[p] (IntermediateField.adjoin ℚ_[p] (ι '' K)) := by
  let f := ι.toRingHom.toRatAlgHom.comp K.val
  let b := finBasis ℚ K
  have : FiniteDimensional ℚ_[p] (IntermediateField.adjoin ℚ_[p] (Set.range (f ∘ b))) :=
    IntermediateField.finiteDimensional_adjoin <| Set.forall_mem_range.2 fun i =>
      ((IsIntegral.of_finite ℚ (b i)).map f).tower_top
  have le : IntermediateField.adjoin ℚ_[p] (ι '' K) ≤ .adjoin ℚ_[p] (Set.range (f ∘ b)) := by
    refine IntermediateField.adjoin_le_iff.2 (Set.image_subset_iff.2 fun c hc => ?_)
    change f ⟨c, hc⟩ ∈ IntermediateField.adjoin ℚ_[p] _
    rw [← b.sum_repr ⟨c, hc⟩, map_sum]
    refine sum_mem fun i _ => ?_
    rw [Algebra.smul_def, map_mul, AlgHom.commutes, eq_ratCast]
    exact mul_mem (SubfieldClass.ratCast_mem _ _) (IntermediateField.subset_adjoin _ _ ⟨i, rfl⟩)
  exact .of_injective (IntermediateField.inclusion le).toLinearMap
    (IntermediateField.inclusion_injective le)

def Acts (Φ : Raw K₀ n g) (ι : ℂ ≃+* ℂ_[p]) (z : Fin n → ℂ) (x : Fin n → ℂ_[p]) (σ : ℂ ≃+* ℂ)
    (γ : Mx g ℤ_[l]) : Prop :=
  Φ.Sends (fun F => ι (σ (ι.symm (Φ.val ι.toRingHom z x F)))) (Φ.val ι.toRingHom z x) γ

def HasBound {ι : ℂ ≃+* ℂ_[p]} {S : Set ℂ} (Ψ : Specialisations ι S) (G : Set ℂ) (E : Mx g ℤ → Prop)
    {I : Type} (π : I → (ℂ ≃+* ℂ) → Mx g ℤ_[l]) (f : I → Mx g ℂ) (d : ℕ) : Prop :=
  ∀ Θ : ℕ, ∃ C : ℕ, ∀ (δ t : ℕ) (source target : Fin δ → I) (φ : Fin t → Fin δ → Mx g ℤ),
    (∀ b a, E (φ b a)) → ∃ K : IntermediateField ℚ ℂ, FiniteDimensional ℚ K ∧
    ∀ (ρ : ℕ) (s : Fin ρ → Fin δ → Fin (g + g) × Fin (g + g)),
      (∀ᶠ j in Ψ.filter, HasExponent (Ψ.scale j ^ (Θ * (δ + 1)))
        ((fun σ => tensorCoord source target φ (π · σ) ∘ s) ''
          {σ ∈ decompositionSet G (Ψ.map j) | ∀ c ∈ K, σ c = c})) →
      ρ ≤ C * (δ + 1) ^ d * finrank ℚ (Submodule.span ℚ (Set.range (tensorCoord source target φ f)))

variable {Φ : Raw K₀ n g} {Z : LevelRing.Lin n g} {ι : ℂ ≃+* ℂ_[p]} {y s : Fin n → ℂ} {x : Fin n → ℂ_[p]}
  {γ₀ : Mx g ℤ_[l]} (hS : LevelRing.Std Φ Z 0) (hF : Φ.Fam l)
include hS hF

theorem exists_power (hs : LevelRing.Alg Φ s) (good : Φ.Good ι.toRingHom s) (r : ℕ) :
    ∃ K₁ ≥ K₀, ∃ (Φ' : Raw K₁ (r * n) (r * g)) (Z' : _) (c : _) (e : Fin r × Fin n ≃ Fin (r * n)) (ix : _)
      (b : _) (z : _), LevelRing.O.Pw Φ Φ' l (Function.curry e) ix b ∧ LevelRing.Std Φ' Z' c ∧ LevelRing.Alg Φ' z ∧
      Φ'.Good ι.toRingHom z ∧ ∀ a, z ∘ Function.curry e a = s := by
  have := hs.2
  obtain ⟨K₁, Φ', Z', c, ix, b, le, hS', hF', hE, blocks, disc⟩ :=
    LevelRing.powStmt_of LevelRing.stk PeriodBoundSiegelFamilies.law LevelRing.preRow LevelRing.brgRow PeriodBoundSiegelFamilies.klein (LevelRing.apartRow_of LevelRing.stk)
      K₀ n g p Φ Z l ι s hS hF hs.1 good (finiteDimensional_adjoin_image ι _) trivial r
  have P : LevelRing.O.Pw Φ Φ' l (Function.curry finProdFinEquiv) ix b :=
    { s := ⟨hF, le_rfl, hS.fin⟩
      s' := ⟨hF', le_rfl, hS'.fin⟩
      inj := fun a => finProdFinEquiv.injective.comp (Prod.mk_right_injective a)
      sur := fun j => ⟨_, _, finProdFinEquiv.apply_symm_apply j⟩
      E := LevelRing.O.blockMatrix_ext ix fun s t => (hE s t).trans (LevelRing.O.blockDiagonal_apply_index ix (fun _ => StandardAlternatingMatrix₂ ℤ g) s t).symm
      mem := fun τ k a => ((blocks τ k).1 a).1
      y := fun τ k a => funext ((blocks τ k).1 a).2
      per := fun τ k => LevelRing.O.blockMatrix_ext ix fun s t => by rw [LevelRing.O.blockDiagonal_apply_index]; exact (blocks τ k).2.1 s t
      Y := fun τ k M m i => (blocks τ k).2.2 i _ }
  obtain ⟨z, hz⟩ : ∃ z : Fin (r * n) → ℂ, ∀ a, z ∘ Function.curry finProdFinEquiv a = s :=
    ⟨fun j => s (finProdFinEquiv.symm j).2, fun a => funext fun i => by
      simp only [Function.comp, Function.curry, Equiv.symm_apply_apply]⟩
  obtain ⟨mem, good'⟩ := disc z fun a =>
    ⟨1, (congrArg (LevelRing.Tr Φ ι.toRingHom · s 1) (hz a)).mpr (LevelRing.C.tr_one P.s hs.1)⟩
  refine ⟨K₁, le, Φ', Z', c, _, ix, b, z, P, hS', LevelRing.O.alg_pt P.s' mem fun j => ?_, good', hz⟩
  obtain ⟨a, i, rfl⟩ := P.sur j
  rw [← Function.comp_apply (f := Φ'.y z), P.y z mem a, hz]
  exact LevelRing.O.alg_of _ (LevelRing.O.y_fld (Φ := Φ) s i)

variable (hy : y ∈ Φ.T) (good : Φ.Good ι.toRingHom y)
include hy good

theorem exists_acts (tr : LevelRing.Tr Φ ι.toRingHom s y γ₀) (near : Φ.Near ι.toRingHom y x) {σ : ℂ ≃+* ℂ}
    (hK : ∀ c ∈ K₀, σ c = c) (hx : ∀ i, σ (ι.symm (x i)) = ι.symm (x i))
    (ha : σ (ι.symm (Φ.val ι.toRingHom y x Φ.a)) = ι.symm (Φ.val ι.toRingHom y x Φ.a)) :
    ∃ γ : Mx g ℤ_[l], IsUnit γ.det ∧ Acts Φ ι s x σ γ ∧ ∀ γ', Acts Φ ι y x σ γ' → γ₀ * γ = γ' * γ₀ := by
  have h : MumfordTateTateForms.LG.Std Φ K₀ l := ⟨hF, le_rfl, hS.fin⟩
  have integral := LevelRing.C.g0 hy good
  have close := LevelRing.C.cl_of_tr h integral tr
  let σ' := (ι.symm.trans (σ.trans ι)).toRingHom
  have fixes {c} (e : σ (ι.symm c) = ι.symm c) : σ' c = c := ι.eq_symm_apply.1 e
  have le : (Φ.Kx ι.toRingHom K₀ y x).toSubfield ≤ σ'.eqLocusField (.id _) := by
    refine IntermediateField.adjoin_le_subfield _ _ ?_ ?_
    · rintro _ ⟨q, rfl⟩
      simp
    · rintro _ (rfl | ⟨c, hc, rfl⟩ | ⟨i, rfl⟩)
      exacts [fixes ha, fixes (by simpa using hK c hc), fixes (hx i)]
  have same := LevelRing.C.same_val h integral close near
  have same' (G hG) := (congrArg σ' (same G hG)).trans (same_of_fixes h hy good near (σ := σ') le G hG)
  have pt := LevelRing.C.pt_val h (close.g0 integral) (close.near near)
  obtain ⟨γ, _, k⟩ := LevelRing.C.lemA h pt (pt.map σ') fun G hG => (same' G hG).trans (same G hG).symm
  obtain ⟨_, _, k'⟩ := LevelRing.C.lemA h (LevelRing.C.pt_val h integral near) (pt.map σ') same'
  have move := ((LevelRing.C.towerPointData_of_transition h integral tr near).uniq γ₀).2 rfl
  refine ⟨γ, (isUnit_iff_isUnit_det _).1 k.uγ, (k.uniq γ).2 rfl, fun γ' acts =>
    ((k'.uniq _).1 (LevelRing.C.sends_mul ((k.uniq γ).2 rfl) move)).trans
      ((k'.uniq _).1 (LevelRing.C.sends_mul (fun a m m' e => ?_) acts)).symm⟩
  obtain ⟨c, hc⟩ := move a m m' e
  exact ⟨σ' c, fun i => (congrArg σ' (hc i)).trans (map_mul σ' _ _)⟩

theorem transport_conj (tr : LevelRing.Tr Φ ι.toRingHom s y γ₀) {φ φ' : Mx g ℤ}
    (e : LevelRing.Jm Φ ι.toRingHom s (ι ∘ Φ.y y) * (LevelRing.dRm Φ s φ').map ι =
      (LevelRing.dRm Φ y φ).map ι * LevelRing.Jm Φ ι.toRingHom s (ι ∘ Φ.y y)) {x' : Fin n → ℂ_[p]}
    (near : Φ.Near ι.toRingHom y x) (near' : Φ.Near ι.toRingHom y x') :
    transport Φ ι s x * φ'.map (Int.cast : ℤ → ℂ) * (transport Φ ι s x')⁻¹ =
      transport Φ ι y x * φ.map (Int.cast : ℤ → ℂ) * (transport Φ ι y x')⁻¹ := by
  have h : MumfordTateTateForms.LG.Std Φ K₀ l := ⟨hF, le_rfl, hS.fin⟩
  have close := LevelRing.C.cl_of_tr h (LevelRing.C.g0 hy good) tr
  have good' := (LevelRing.C.tr_good h (legendre hS hF) hy good tr).1
  obtain ⟨_, back⟩ := LevelRing.C.tr_of_cl h (LevelRing.C.g0 tr.1 good') (close.symm hy)
  have comp {x} (near : Φ.Near ι.toRingHom y x) :
      transport Φ ι s x = transport Φ ι y x * ((Φ.per y)⁻¹ * transport Φ ι s (ι ∘ Φ.y y)) := by
    rw [transport, ← (LevelRing.C.tr_good h (legendre hS hF) tr.1 good' back).2 x (close.near near)]
    simp only [transport, Matrix.map_mul, Matrix.mul_assoc,
      mul_nonsing_inv_cancel_left _ _ (hF.per_unit hy)]
    rfl
  rw [comp near, comp near']
  refine conj_of_intertwines ?_ ?_ _ _
  · rw [det_mul]
    exact (isUnit_nonsing_inv_det _ (hF.per_unit hy)).mul (isUnit_det_transport hS hF tr.1 good' tr.2.1)
  have cancel (X : Mx g ℂ) : (X.map ι).map ι.symm = X := by ext; simp
  replace e := congrArg (fun X : Mx g ℂ_[p] => (Φ.per y)⁻¹ * X.map ι.symm * Φ.per s) e
  simp only [Matrix.map_mul, cancel] at e
  simpa only [LevelRing.dRm, transport, Matrix.mul_assoc, nonsing_inv_mul _ (hF.per_unit tr.1), Matrix.mul_one,
    nonsing_inv_mul_cancel_left _ _ (hF.per_unit hy)] using e

theorem exists_hasBound (bound : Bound.PeriodBound) (approximate : Bound.ExistsApproximation)
    (seed : LevelRing.Seed) (specialise : Index.SpecialisationsExist) (centre : Family.Varieties.CentreExists ι)
    (hg : 0 < g) {r : ℕ} (ξ : Fin r → Fin n → ℂ) (near : ∀ a, Φ.Near ι.toRingHom y (ι ∘ ξ a))
    {T : Finset ℂ} (hT : ∀ c ∈ T, IsAlgebraic ℚ_[p] (ι c)) (algebraic : ∀ a i, ξ a i ∈ algebraicOver T)
    (transcendental : ∃ a i, Transcendental ℚ (ξ a i)) {S : Set ℂ} (eS : Set.range ξ.uncurry = S) :
    ∃ (Ψ : Specialisations ι S) (G₀ : Finset ℂ), ↑G₀ ⊆ algebraicOver S ∧ ∀ G ⊇ G₀,
      ∀ (I : Type) (index : I → Fin r) (π : I → (ℂ ≃+* ℂ) → Mx g ℤ_[l]),
      (∀ σ : ℂ ≃+* ℂ, (∀ c ∈ G, σ c = c) → ∀ i, Acts Φ ι y (ι ∘ ξ (index i)) σ (π i σ)) →
      HasBound Ψ G (LevelRing.Hom Φ y y) π (fun i => transport Φ ι y (ι ∘ ξ (index i))) T.card := by
  classical
  have h : MumfordTateTateForms.LG.Std Φ K₀ l := ⟨hF, le_rfl, hS.fin⟩
  obtain ⟨s, γ₀, hs, tr, lift⟩ := centre _ _ _ Φ Z 0 l hS hF y hy good
  have goodCentre := (LevelRing.C.tr_good h (legendre hS hF) hy good tr).1
  have nearCentre (a) := (LevelRing.C.cl_of_tr h (LevelRing.C.g0 hy good) tr).near (near a)
  obtain ⟨K₁, le, Φ', Z', c, e, ix, b, z, P, hS', hz, good', ez⟩ := exists_power hS hF hs goodCentre r
  obtain ⟨x, hx⟩ : ∃ x : Fin (r * n) → ℂ_[p], ∀ a i, x (e (a, i)) = ι (ξ a i) :=
    ⟨ι ∘ ξ.uncurry ∘ e.symm, by simp⟩
  have ex (a) : x ∘ Function.curry e a = ι ∘ ξ a := funext (hx a)
  have near' : Φ'.Near ι.toRingHom z x := e.surjective.forall.2 fun ⟨a, i⟩ => by
    have := nearCentre a i
    rwa [← ex, ← ez a, ← P.y z hz.1 a] at this
  have algebraic' : ∀ j, ι.symm (x j) ∈ algebraicOver T := e.surjective.forall.2 fun ⟨a, i⟩ => by
    simpa [hx] using algebraic a i
  have finite (j) : IsAlgebraic ℚ_[p] (x j) := by
    simpa using Index.Package.isAlgebraic_apply ι.toRingHom hT (algebraic' j)
  have mem (a i) : ξ a i ∈ algebraicOver S := Index.Package.subset_algebraicOver (eS ▸ ⟨(a, i), rfl⟩)
  obtain rfl : Set.range (ι.symm ∘ x) = S := by
    rw [← eS, ← e.surjective.range_comp]
    exact congrArg _ (funext fun ⟨a, i⟩ => by simp [hx])
  obtain ⟨a₀, i₀, transcendental⟩ := transcendental
  obtain ⟨A, -⟩ := approximate p _ x (e (a₀, i₀)) (fun j => LevelRing.C.le_of_near (near' j) (good'.2.1 j))
    fun k => transcendental (by simpa [hx] using k.algHom ι.symm.toRingHom.toRatAlgHom)
  obtain ⟨Ψ, G₁, filter, scale, hG₁, galois⟩ :=
    specialise _ _ _ l Φ' P.s'.fam p ι z x A hz.1 hz.2 good' near' finite
  refine ⟨Ψ, G₁ ∪ (Finset.univ.image ξ.uncurry ∪
    Finset.univ.image fun a => ι.symm (Φ.val ι.toRingHom y (ι ∘ ξ a) Φ.a)), ?_, ?_⟩
  · simp only [Finset.coe_union, Finset.coe_image, Set.union_subset_iff, Set.image_subset_iff]
    exact ⟨hG₁, fun u _ => mem u.1 u.2, fun a _ => LevelRing.O.a_val h ι hy good (near a) _ fun i =>
      (ι.symm_apply_apply (ξ a i)).symm ▸ mem a i⟩
  intro G hG I index π acts Θ
  simp only [Finset.union_subset_iff, Finset.image_subset_iff, Finset.mem_univ, forall_const] at hG
  obtain ⟨C, hC⟩ := bound_lefschetz hS' P.s'.fam bound seed (Nat.mul_pos a₀.pos hg) hz good' near' finite A
    (trdeg_le ι (Set.forall_mem_range.2 algebraic')) Θ
  refine ⟨C, fun δ t source target φ hφ => ?_⟩
  choose φ' hom tate deRham using fun b a => lift _ (hφ b a)
  obtain ⟨K, le', fin, hK⟩ := hC δ t
    (fun b a => LevelRing.O.cl ix (index (source a)) (Pi.single (index (target a)) (φ' b a)))
    fun b a => P.hom hz.1 _ fun a' => by
      rw [ez, ez, Pi.single_apply]
      split_ifs
      exacts [hom b a, ⟨0, by
        rw [Matrix.map_zero _ Int.cast_zero]
        exact (Matrix.mul_zero _).trans (Matrix.zero_mul _).symm⟩]
  refine ⟨K, fin, fun ρ minor orbit => hK ρ (LinearMap.funLeft _ _ minor ∘ₗ sandwich
    (fun a => γ₀ * (inclusion ℤ_[l] ix (index (target a)))ᵀ)
    fun a => inclusion ℤ_[l] ix (index (source a)) * γ₀⁻¹) _ (.span_of_finite ℚ (Set.finite_range _))
    ?_ ?_⟩
  · have blocks : transport Φ' ι z x = LevelRing.O.dg ix fun a => transport Φ ι s (ι ∘ ξ a) := by
      simp only [transport, P.jm hz.1, P.per z hz.1, LevelRing.O.diagonalBlocks_map ix _ (map_zero ι.symm), LevelRing.O.diagonalBlocks_mul_diagonalBlocks, ez, ex]
    simp only [blocks, conj_cl_single ix fun a => isUnit_det_transport hS hF hs.1 goodCentre (nearCentre a),
      transport_conj hS hF hy good tr (deRham _ _) (near _) (near _)]
    refine tensor_mem _ _ (fun _ _ _ => one_apply_mem_bot _ _) (fun _ _ _ => one_apply_mem_bot _ _)
      (Submodule.span ℚ (_ : Set ℂ)).toAddSubgroup fun u => ?_
    exact Submodule.subset_span ⟨u, rfl⟩
  rw [filter, scale] at orbit
  filter_upwards [orbit, galois] with j orbit galois
  refine orbit.mono ?_
  rintro _ ⟨σ, ⟨hσ, fixesField⟩, rfl⟩
  have fixes : ∀ c ∈ G, σ c = c := hσ.choose_spec.1
  choose γ unit actsCentre conj using fun a => exists_acts hS hF hy good tr (near a) (σ := σ)
    (fun c hc => fixesField c (le' (le hc))) (fun i => by simpa using fixes _ (hG.2.1 (a, i)))
    (fixes _ (hG.2.2 a))
  refine ⟨LevelRing.O.dg ix γ, galois σ (Index.Package.decompositionSet_anti hG.1 hσ) K fin fixesField _
    (P.sends hz.1 (fun a => (ez a).symm ▸ goodCentre) near' (ι.symm.trans (σ.trans ι)).toRingHom
      fun a => by rw [ez, ex]; exact actsCentre a), ?_⟩
  simp only [LinearMap.comp_apply, sandwich_tensor, conj_cl_single ix unit]
  refine congrArg (tensor · ∘ minor) (funext₂ fun b a => (?_ :
    _ = π (target a) σ * (φ b a).map (Int.cast : ℤ → ℤ_[l]) * (π (source a) σ)⁻¹))
  rw [← conj_of_intertwines ((isUnit_iff_isUnit_det _).1
    (LevelRing.C.towerPointData_of_transition h (LevelRing.C.g0 hy good) tr LevelRing.C.near_self).uγ) (tate b a),
    ← conj _ _ (acts σ fixes _), ← conj _ _ (acts σ fixes _), Matrix.mul_inv_rev]
  have cancel (a) (X : Mx g ℤ_[l]) : (inclusion ℤ_[l] ix a)ᵀ * (inclusion ℤ_[l] ix a * X) = X := by
    rw [← Matrix.mul_assoc, transpose_inclusion_mul, Matrix.one_mul]
  simp only [Matrix.mul_assoc, cancel]

end MainClauses.AnabelianReciprocity.ProP.Count.Periods
