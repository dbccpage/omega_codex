import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.FunctionFields.FiniteStabilizer.FaithfulAction
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.FunctionFields.KummerExtensions.ConjugateValuationRings

namespace AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch
open AbsoluteGrothendieck.ResiduesAndForms.C.Res Polynomial
open scoped IntermediateField
noncomputable section
variable {k : Type} [Field k] [CharZero k] [IsAlgClosed k] {F : Type} [Field F] [Algebra (RatFunc k) F]
  [FiniteDimensional (RatFunc k) F] [Algebra k F] [IsScalarTower k (RatFunc k) F]

section
variable {E : Type} [Field E] [Algebra F E] [FiniteDimensional F E] [IsGalois F E] [Algebra (RatFunc k) E]
  [FiniteDimensional (RatFunc k) E] [Algebra k E] [IsScalarTower k (RatFunc k) E] [IsScalarTower k F E]

def placeImage₅ (σ : E ≃ₐ[F] E) (W : Place k E) : Place k E :=
  ⟨W.1.comap σ.symm.toRingEquiv.toRingHom, fun c => by
      rw [ValuationSubring.mem_comap]
      show σ.symm (algebraMap k E c) ∈ W.1
      rw [algEquiv_apply_algebraMap_const₂]; exact W.2.1 c,
    fun h => W.2.2 (by
      rw [eq_top_iff]
      intro y _
      have hy : σ y ∈ W.1.comap σ.symm.toRingEquiv.toRingHom := by rw [h]; exact ValuationSubring.mem_top _
      rw [ValuationSubring.mem_comap] at hy
      have e : σ.symm.toRingEquiv.toRingHom (σ y) = y := σ.symm_apply_apply y
      rwa [e] at hy)⟩

theorem mem_placeImage_iff (σ : E ≃ₐ[F] E) (W : Place k E) (z : E) : z ∈ (placeImage₅ σ W).1 ↔ σ.symm z ∈ W.1 :=
  ValuationSubring.mem_comap

def placeMulAction : MulAction (E ≃ₐ[F] E) (Place k E) where
  smul := placeImage₅
  one_smul _ := Subtype.ext (ValuationSubring.ext _ _ fun _ => Iff.rfl)
  mul_smul _ _ _ := Subtype.ext (ValuationSubring.ext _ _ fun _ => Iff.rfl)

def placeDecompositionGroup₂ (W : Place k E) : Subgroup (E ≃ₐ[F] E) where
  carrier := {σ | stabilisesPlace W σ}
  mul_mem' ha hb := stabilisesPlace_mul ha hb
  one_mem' := stabilisesPlace_one W
  inv_mem' ha := stabilisesPlace_inv ha

theorem placeImage_eq_iff_stabilisesPlace (W : Place k E) (σ : E ≃ₐ[F] E) : placeImage₅ σ W = W ↔ stabilisesPlace W σ := by
  constructor
  · intro h z
    have h1 := mem_placeImage_iff σ W (σ z)
    rw [h, AlgEquiv.symm_apply_apply] at h1
    exact h1.symm
  · intro h
    apply Subtype.ext
    apply ValuationSubring.ext
    intro z
    rw [mem_placeImage_iff]
    have h1 := h (σ.symm z)
    rw [AlgEquiv.apply_symm_apply] at h1
    exact h1

theorem exists_placeImage_eq_iff_comap_eq {W : Place k E} {V : Place k F} (h : W.1.comap (algebraMap F E) = V.1) (W' : Place k E) :
    (∃ σ : E ≃ₐ[F] E, placeImage₅ σ W = W') ↔ W'.1.comap (algebraMap F E) = V.1 := by
  constructor
  · rintro ⟨σ, rfl⟩
    rw [← h]
    apply ValuationSubring.ext
    intro x
    rw [ValuationSubring.mem_comap, ValuationSubring.mem_comap, mem_placeImage_iff, σ.symm.commutes]
  · intro h'
    obtain ⟨δ, hδ⟩ := valuationSubring_conj_of_isGalois (L := F) W.1 W'.1 (fun x => by
      show x ∈ W.1.comap (algebraMap F E) ↔ x ∈ W'.1.comap (algebraMap F E)
      rw [h, h'])
    refine ⟨δ, Subtype.ext (ValuationSubring.ext _ _ fun z => ?_)⟩
    rw [mem_placeImage_iff]
    have h1 := hδ (δ.symm z)
    rw [AlgEquiv.apply_symm_apply] at h1
    exact h1

theorem ord_algebraMap_eq_of_placeImage_eq {W W' : Place k E} (σ : E ≃ₐ[F] E) (hW' : placeImage₅ σ W = W') (t : F) :
    ord W' (algebraMap F E t) = ord W (algebraMap F E t) := by
  rw [← hW']
  have key := ord_iso (F := E) (W := W) (W' := placeImage₅ σ W) σ.toRingEquiv (fun z => by
    rw [mem_placeImage_iff]
    show z ∈ W.1 ↔ σ.symm (σ z) ∈ W.1
    rw [AlgEquiv.symm_apply_apply]) (algebraMap F E t)
  have e : σ.toRingEquiv (algebraMap F E t) = algebraMap F E t := σ.commutes t
  rw [e] at key
  exact key

theorem card_placeDecompositionGroup {W : Place k E} {V : Place k F} (h : W.1.comap (algebraMap F E) = V.1) {t : F} (ht : IsUnif V t) :
    Nat.card (placeDecompositionGroup₂ (F := F) W) = (ord W (algebraMap F E t)).toNat ∧
      (ord W (algebraMap F E t)).toNat ∣ Module.finrank F E := by
  classical
  letI := placeMulAction (k := k) (F := F) (E := E)
  set S := {W' : Place k E | W'.1.comap (algebraMap F E) = V.1} with hS
  have hst : MulAction.stabilizer (E ≃ₐ[F] E) W = placeDecompositionGroup₂ (F := F) W := by
    ext σ
    rw [MulAction.mem_stabilizer_iff]
    exact placeImage_eq_iff_stabilisesPlace W σ
  have horb : MulAction.orbit (E ≃ₐ[F] E) W = S := by
    ext W'
    rw [MulAction.mem_orbit_iff]
    exact exists_placeImage_eq_iff_comap_eq h W'
  have h1 := (MulAction.stabilizer (E ≃ₐ[F] E) W).card_mul_index
  rw [MulAction.index_stabilizer, horb, hst, IsGalois.card_aut_eq_finrank] at h1
  obtain ⟨hfin, -, hsum⟩ := finsum_ord_algebraMap_uniformizer_eq_finrank E V t ht
  have hconst : ∀ W' ∈ S, ord W' (algebraMap F E t) = ord W (algebraMap F E t) := fun W' hW' => by
    obtain ⟨σ, hσ⟩ := (exists_placeImage_eq_iff_comap_eq h W').mpr hW'
    exact ord_algebraMap_eq_of_placeImage_eq σ hσ t
  rw [finsum_mem_congr rfl hconst, finsum_mem_eq_finite_toFinset_sum _ hfin, Finset.sum_const,
    ← Set.ncard_eq_toFinset_card S hfin, nsmul_eq_mul] at hsum
  have he := one_le_ord_algebraMap_uniformizer h ht
  set m := (ord W (algebraMap F E t)).toNat with hmdef
  have hm : (m : ℤ) = ord W (algebraMap F E t) := Int.toNat_of_nonneg (by omega)
  rw [← hm] at hsum
  norm_cast at hsum
  have hpos : 0 < S.ncard := (Set.ncard_pos hfin).mpr ⟨W, h⟩
  refine ⟨Nat.eq_of_mul_eq_mul_right hpos (by rw [h1, ← hsum, mul_comm]), ⟨S.ncard, by rw [← hsum, mul_comm]⟩⟩

theorem exists_stabilisesPlace_of_pow_eq_one {W : Place k E} {V : Place k F} (h : W.1.comap (algebraMap F E) = V.1) {t : F} (ht : IsUnif V t)
    {s : E} (hs : IsUnif W s) (c : k) (hc : c ^ (ord W (algebraMap F E t)).toNat = 1) :
    ∃ σ : E ≃ₐ[F] E, stabilisesPlace W σ ∧ hasValueAt₄ W (σ s / s) c := by
  classical
  have he := one_le_ord_algebraMap_uniformizer h ht
  set m := (ord W (algebraMap F E t)).toNat with hmdef
  have hmpos : 0 < m := by omega
  obtain ⟨hcard, -⟩ := card_placeDecompositionGroup h ht
  have hex : ∀ σ : placeDecompositionGroup₂ (F := F) W, ∃ c : k, c ^ m = 1 ∧ hasValueAt₄ W ((σ : E ≃ₐ[F] E) s / s) c :=
    fun σ => exists_hasValueAt_ratio_pow_eq_one h ht hs σ σ.2
  let θ : placeDecompositionGroup₂ (F := F) W → Polynomial.nthRootsFinset m (1 : k) := fun σ =>
    ⟨(hex σ).choose, (Polynomial.mem_nthRootsFinset hmpos 1).mpr (hex σ).choose_spec.1⟩
  have hv : ∀ σ : placeDecompositionGroup₂ (F := F) W, hasValueAt₄ W ((σ : E ≃ₐ[F] E) s / s) (θ σ : k) := fun σ => (hex σ).choose_spec.2
  have hinj : Function.Injective θ := by
    intro σ τ hστ
    have hval : (θ σ : k) = θ τ := congrArg Subtype.val hστ
    have hτi : stabilisesPlace W (τ : E ≃ₐ[F] E)⁻¹ := stabilisesPlace_inv τ.2
    obtain ⟨c', -, hc'⟩ := exists_hasValueAt_uniformizer_ratio hτi hs
    have e1 := hasValueAt_ratio_mul hτi hs.1 hc' (hv τ)
    rw [inv_mul_cancel, AlgEquiv.one_apply, div_self hs.1] at e1
    have e1' := hasValueAt_unique e1 (hasValueAt_one W)
    have e2 := hasValueAt_ratio_mul hτi hs.1 hc' (hv σ)
    rw [hval, e1'] at e2
    have e3 := eq_one_of_hasValueAt_ratio_one hs _ (stabilisesPlace_mul hτi σ.2) e2
    exact Subtype.ext (inv_mul_eq_one.mp e3).symm
  haveI : NeZero (m : k) := ⟨Nat.cast_ne_zero.mpr hmpos.ne'⟩
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot k m
  have hbij := hinj.bijective_of_nat_card_le (by rw [Nat.card_eq_finsetCard, hζ.card_nthRootsFinset, hcard])
  obtain ⟨σ, hσ⟩ := hbij.2 ⟨c, (Polynomial.mem_nthRootsFinset hmpos 1).mpr hc⟩
  refine ⟨σ, σ.2, ?_⟩
  have h1 := hv σ
  rwa [congrArg Subtype.val hσ] at h1
end

end
end AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch
