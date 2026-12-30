import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MarkedExtensions.PowerValueStatements

noncomputable section
namespace ProPGrothendieck.MarkedExtensions₂
open Multiplicative ProPGrothendieck.MeasureValuedCocycles ProPGrothendieck.CuspidalExtension Topology
section
variable {L Ω : Type} [Field L] [Field Ω] [Algebra L Ω] [Algebra.IsAlgebraic L Ω]
theorem fg_st (t : Ω) : IsOpen {s : Ω ≃ₐ[L] Ω | s t = t} := stabilizer_isOpen_of_isIntegral t
theorem mem_nhds_one_iff_exists_finset_fixing (N : Set (Ω ≃ₐ[L] Ω)) : N ∈ 𝓝 1 ↔ ∃ T : Finset Ω, ∀ s : Ω ≃ₐ[L] Ω, (∀ t ∈ T, s t = t) → s ∈ N := by
  constructor
  · intro h
    obtain ⟨E, hE, hN⟩ := (krullTopology_mem_nhds_one_iff L Ω N).1 h
    classical
    obtain ⟨T, hT⟩ := Module.Finite.fg_top (R := L) (M := E)
    refine ⟨T.image (↑), fun s hs => hN ?_⟩
    refine (IntermediateField.mem_fixingSubgroup_iff _ _).2 fun x hx => ?_
    have : (⟨x, hx⟩ : E) ∈ Submodule.span L (T : Set E) := hT ▸ Submodule.mem_top
    have h2 : Submodule.span L (T : Set E) ≤ LinearMap.eqLocus (s.toLinearMap.comp E.val.toLinearMap) E.val.toLinearMap :=
      Submodule.span_le.2 fun y hy => hs y (Finset.mem_image_of_mem _ hy)
    exact h2 this
  · rintro ⟨T, hT⟩
    refine Filter.mem_of_superset ((isOpen_biInter_finset (s := T) fun t _ => fg_st (L := L) t).mem_nhds (by simp)) fun s hs => hT s ?_
    simpa using hs
end
section
variable {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] (L : IntermediateField K Ω)
theorem fg_ge (s : Ω ≃ₐ[L] Ω) : s ∈ ProPGrothendieck.Ge L ↔ ∀ x, IsAlgebraic K x → s x = x := mem_fixingSubgroup_iff _
theorem fg_no : (ProPGrothendieck.Ge L).Normal := ⟨fun s hs t => (fg_ge L _).2 fun x hx => by
  have : IsAlgebraic K (t⁻¹ x) := hx.algHom ((t⁻¹).restrictScalars K).toAlgHom
  change t (s (t⁻¹ x)) = x
  rw [(fg_ge L _).1 hs _ this]; exact t.apply_symm_apply x⟩
theorem fg_cl [Algebra.IsAlgebraic L Ω] : IsClosed (ProPGrothendieck.Ge L : Set (Ω ≃ₐ[L] Ω)) := by
  have : (ProPGrothendieck.Ge L : Set (Ω ≃ₐ[L] Ω)) = ⋂ x ∈ {x : Ω | IsAlgebraic K x}, (MulAction.stabilizer (Ω ≃ₐ[L] Ω) x : Set _) := by
    ext s; simpa using fg_ge L s
  rw [this]
  exact isClosed_biInter fun x _ => Subgroup.isClosed_of_isOpen _ (fg_st x)
theorem cyclotomicCharacter_eq_one_of_mem_geometric (p : ℕ) [Fact p.Prime] [IsAlgClosed Ω] (hp : (p : K) ≠ 0) (s : Ω ≃ₐ[L] Ω) (hs : s ∈ ProPGrothendieck.Ge L) : cy p L Ω s = 1 := by
  have : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  have : NeZero (p : Ω) := ⟨by rw [← map_natCast (algebraMap K Ω)]; exact (map_ne_zero _).2 hp⟩
  have : ∀ n, NeZero ((p ^ n : ℕ) : Ω) := fun n => ⟨by rw [Nat.cast_pow]; exact pow_ne_zero _ (NeZero.ne _)⟩
  rw [← map_one (cy p L Ω)]
  refine Units.ext (PadicInt.ext_of_toZModPow.1 fun n => ?_)
  obtain ⟨z, hz⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot Ω (p ^ n)
  have a := cyclotomicCharacter.spec p (MulSemiringAction.toRingAut (Ω ≃ₐ[L] Ω) Ω s) z hz.pow_eq_one
  have b := cyclotomicCharacter.spec p (MulSemiringAction.toRingAut (Ω ≃ₐ[L] Ω) Ω 1) z hz.pow_eq_one
  have c : s z = z := (fg_ge L s).1 hs z (IsAlgebraic.of_pow (NeZero.pos (p ^ n)) (by rw [hz.pow_eq_one]; exact isAlgebraic_one))
  exact ZMod.val_injective _ (hz.pow_inj (ZMod.val_lt _) (ZMod.val_lt _) (a.symm.trans (c.trans b)))
theorem fg_int (A : Set Ω) (z : Ω) : IsIntegral (Algebra.adjoin K A) z ↔ IsIntegral (Algebra.adjoin (algebraicClosure K Ω) A) z := by
  have h : Algebra.adjoin K A ≤ (Algebra.adjoin (algebraicClosure K Ω) A).restrictScalars K := Algebra.adjoin_le Algebra.subset_adjoin
  constructor
  · exact fun hz => IsIntegral.map_of_comp_eq (T := Algebra.adjoin (algebraicClosure K Ω) A) (Subalgebra.inclusion h).toRingHom (RingHom.id Ω) rfl hz
  · intro hz
    have h2 : ∀ x ∈ Algebra.adjoin (algebraicClosure K Ω) A, x ∈ integralClosure (Algebra.adjoin K A) Ω := by
      intro x hx
      induction hx using Algebra.adjoin_induction with
      | mem x hx => exact (integralClosure _ Ω).algebraMap_mem (⟨x, Algebra.subset_adjoin hx⟩ : Algebra.adjoin K A)
      | algebraMap c => exact (mem_algebraicClosure_iff'.1 c.2).tower_top
      | add x y _ _ a b => exact add_mem a b
      | mul x y _ _ a b => exact mul_mem a b
    exact isIntegral_trans (A := integralClosure (Algebra.adjoin K A) Ω) z (IsIntegral.map_of_comp_eq
      ((Algebra.adjoin (algebraicClosure K Ω) A).val.toRingHom.codRestrict (integralClosure (Algebra.adjoin K A) Ω) fun x => h2 x x.2) (RingHom.id Ω) rfl hz)
end
section
variable {K k Ω : Type} [Field K] [Field k] [Field Ω] [Algebra K Ω] [Algebra k Ω] {L : IntermediateField K Ω} {M : IntermediateField k Ω} (h : ∀ x ∈ L, x ∈ M)
def restrictScalarsAutHom₂ : (Ω ≃ₐ[M] Ω) →* (Ω ≃ₐ[L] Ω) where
  toFun s := { s.toRingEquiv with commutes' := fun x => s.commutes ⟨x, h x x.2⟩ }
  map_one' := rfl
  map_mul' _ _ := rfl
theorem fg_rc [Algebra.IsAlgebraic L Ω] [Algebra.IsAlgebraic M Ω] : Continuous (restrictScalarsAutHom₂ h) := by
  refine continuous_of_continuousAt_one _ fun N hN => ?_
  rw [map_one] at hN
  obtain ⟨T, hT⟩ := (mem_nhds_one_iff_exists_finset_fixing N).1 hN
  exact (mem_nhds_one_iff_exists_finset_fixing _).2 ⟨T, fun s hs => hT _ hs⟩
include h in
theorem isAlgebraic_tower_top_of_isAlgebraic [Algebra.IsAlgebraic L Ω] : Algebra.IsAlgebraic M Ω := ⟨fun z =>
  (IsIntegral.map_of_comp_eq (L.val.toRingHom.codRestrict M fun x => h x x.2) (RingHom.id Ω) rfl (Algebra.IsIntegral.isIntegral (R := L) z)).isAlgebraic⟩
end
theorem fg_of (bk : UnramifiedCharacters₃) (gf : SmallActionsFinitelyGenerated) : GeometricPartFinitelyGenerated := by
  intro p _ K _ g n hp Ω _ _ _ L _ A R X ρ hL hR hχ hI
  classical
  have hG : X.IsGeometricSubgroup (((ProPGrothendieck.Ge L).comap ρ.toMulEquiv.toMonoidHom).comap X.M.π.toMonoidHom) := by
    refine ⟨((fg_no L).comap _).comap _, (fg_cl L).preimage (ρ.continuous.comp X.M.π.continuous), fun q => ?_, fun d hd => ?_⟩
    · change ρ (X.M.π (X.M.j q)) ∈ ProPGrothendieck.Ge L
      rw [Mx_proj_comp_j, map_one]; exact one_mem _
    · rw [hχ]; exact cyclotomicCharacter_eq_one_of_mem_geometric L p hp _ hd
  refine ⟨hG, gf p g n X _ hG fun V => ?_⟩
  obtain ⟨W, hW, hV⟩ := isOpen_induced_iff.1 V.isOpen
  have h1 : (1 : X.B) ∈ W := by
    have : (1 : (ProPGrothendieck.Ge L).comap ρ.toMulEquiv.toMonoidHom) ∈ Subtype.val ⁻¹' W := by rw [hV]; exact one_mem V
    exact this
  obtain ⟨T, hT⟩ := (mem_nhds_one_iff_exists_finset_fixing (ρ.symm ⁻¹' W)).1 ((hW.preimage ρ.symm.continuous).mem_nhds (by simpa using h1))
  let U : OpenSubgroup ((ProPGrothendieck.Ge L).comap ρ.toMulEquiv.toMonoidHom) :=
    { carrier := {x | ∀ t ∈ T, ρ x.1 t = t}
      one_mem' := fun t _ => congrArg (· t) (map_one ρ)
      mul_mem' := fun {a b} ha hb t ht => by rw [Subgroup.coe_mul, map_mul, AlgEquiv.mul_apply, hb t ht, ha t ht]
      inv_mem' := fun {a} ha t ht => by
        rw [Subgroup.coe_inv, map_inv]; exact (ρ a.1).symm_apply_eq.2 (ha t ht).symm
      isOpen' := by
        have := (isOpen_biInter_finset (s := T) fun t _ => fg_st (L := L) t).preimage
          (ρ.continuous.comp (continuous_subtype_val (p := (· ∈ (ProPGrothendieck.Ge L).comap ρ.toMulEquiv.toMonoidHom))))
        convert this using 1
        ext x; exact (Set.mem_iInter₂ (s := fun i (_ : i ∈ T) => {s : Ω ≃ₐ[L] Ω | s i = i})).symm }
  refine ⟨U, fun x hx => ?_, ?_⟩
  · have : x ∈ Subtype.val ⁻¹' W := (by simpa using hT _ hx : x.1 ∈ W)
    rwa [hV] at this
  let k := algebraicClosure K Ω
  have : IsAlgClosed k := IsAlgClosure.isAlgClosed K
  let M : IntermediateField k Ω := IntermediateField.adjoin k ((A ∪ T : Finset Ω) : Set Ω)
  have hA : ∀ a ∈ A, a ∈ M := fun a ha => IntermediateField.subset_adjoin _ _ (by simp [ha])
  have hLM : ∀ x ∈ L, x ∈ M := by
    have : L ≤ M.restrictScalars K := by rw [hL]; exact IntermediateField.adjoin_le_iff.2 hA
    exact this
  have := isAlgebraic_tower_top_of_isAlgebraic hLM
  have hk : (p : k) ≠ 0 := by rw [← map_natCast (algebraMap K k)]; exact (map_ne_zero _).2 hp
  have fin := bk p k Ω M A (integralClosure R Ω).toSubring hk ⟨_, rfl⟩ hA fun z => by rw [← fg_int, hR]; rfl
  let φ0 : (Ω ≃ₐ[M] Ω) →* X.B := ρ.symm.toMulEquiv.toMonoidHom.comp (restrictScalarsAutHom₂ hLM)
  have e0 : ∀ s x, ρ (φ0 s) x = s x := fun s x => congrArg (· x) (ρ.apply_symm_apply _)
  let φ : (Ω ≃ₐ[M] Ω) →* U := (φ0.codRestrict _ fun s => (fg_ge L _).2 fun x hx =>
    (e0 s x).trans (s.commutes ⟨x, M.algebraMap_mem ⟨x, mem_algebraicClosure_iff.2 hx⟩⟩)).codRestrict U fun s t ht =>
      (e0 s t).trans (s.commutes ⟨t, IntermediateField.subset_adjoin _ _ (by simp [ht])⟩)
  have cφ : Continuous φ := ((ρ.symm.continuous.comp (fg_rc hLM)).subtype_mk _).subtype_mk _
  have sφ : Function.Surjective φ := by
    intro x
    have hx : ∀ y ∈ M, ρ x.1.1 y = y := by
      intro y hy
      induction hy using IntermediateField.adjoin_induction with
      | mem y hy =>
        rcases Finset.mem_union.1 hy with hy | hy
        · exact (ρ x.1.1).commutes ⟨y, hL ▸ IntermediateField.subset_adjoin _ _ hy⟩
        · exact x.2 y hy
      | algebraMap c => exact (fg_ge L _).1 x.1.2 c (mem_algebraicClosure_iff.1 c.2)
      | add y z _ _ a b => rw [map_add, a, b]
      | inv y _ a => rw [map_inv₀, a]
      | mul y z _ _ a b => rw [map_mul, a, b]
    refine ⟨{ (ρ x.1.1).toRingEquiv with commutes' := fun y => hx y y.2 }, Subtype.ext (Subtype.ext (ρ.injective (AlgEquiv.ext fun y => e0 _ y)))⟩
  refine Set.Finite.of_injOn (f := fun l : U →* Multiplicative (ZMod p) => l.comp φ) ?_ (fun l _ l' _ h => (MonoidHom.cancel_right sφ).1 h) fin
  refine fun l hl => ⟨hl.1.comp_continuous cφ, fun m hm s hs => ?_⟩
  obtain ⟨e, he, hc⟩ := hI m hm (φ0 s) fun y z h => hs y z (h.trans (e0 s y))
  refine hl.2 (φ s) e he ?_
  ext q
  apply X.M.inj
  rw [j_kernelConj, (hc q).eq]; simp
end ProPGrothendieck.MarkedExtensions₂
