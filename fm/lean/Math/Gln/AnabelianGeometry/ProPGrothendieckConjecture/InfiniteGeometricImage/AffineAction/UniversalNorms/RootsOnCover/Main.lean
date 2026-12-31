import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.AffineAction.TransferStatements
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.PairingFamilies.TranslationInvariantMass

noncomputable section
namespace ProPGrothendieck.SO.A
open ProPGrothendieck.IR ProPGrothendieck.SO.C ProPGrothendieck.SO.U Multiplicative
open ProPGrothendieck.SurfaceGroupOuterActions.C (IsZeroExtendedHom)
open scoped Classical
theorem rk_holds : BoundedRankOnLayersAbelian := by
  intro p hp Y E j _ a aE c cE
  refine or_iff_not_imp_left.2 fun n => ?_
  have : MeasureValuedCocycles.Pf Y.Q := {}
  obtain ⟨k, ⟨S⟩⟩ := exists_isProPSurfaceGroup_genus_add_two Y
  let Γ := Multiplicative (ZMod p)
  let Δ := Multiplicative (ZMod (p ^ j))
  obtain ⟨V, ha, hc, t, t1, t2, t3⟩ := (CuspidalExtension.thF2 CuspidalExtension.surfaceGroupBasicProperties_holds CuspidalExtension.finiteOrderExponent_OS_holds (CuspidalExtension.centralExtensionSplitsIndexP_of_basicProperties CuspidalExtension.surfaceGroupBasicProperties_holds) p k _ S a c).resolve_left (by
      rintro ⟨w, s, t, -, rfl, rfl⟩
      exact n ((Commute.all s t).map w)) (Γ ≀ᵣ Δ) (.of_card (n := p ^ j + j) (by simp [RegularWreathProduct.card, Γ, Δ, pow_add])) ⟨Pi.mulSingle 1 (ofAdd 1), 1⟩ (RegularWreathProduct.inl (ofAdd 1))
  let U := (RegularWreathProduct.rightHom.comp t).ker.map V.toSubgroup.subtype
  have o : IsOpen (U : Set Y.Q) := V.isOpen.isOpenMap_subtype_val _ ((t1.comp RegularWreathProduct.right).isOpen_fiber 1)
  have le : U ≤ V.toSubgroup := Subgroup.map_subtype_le _
  let τ : U →* Γ ≀ᵣ Δ := t.comp (Subgroup.inclusion le)
  have r1 : ∀ y, (τ y).right = 1 := by rintro ⟨_, y, m, rfl⟩; exact m
  have cj : ∀ i : ℕ, t (⟨c, hc⟩ ^ i * ⟨a, ha⟩ * (⟨c, hc⟩ ^ i)⁻¹) = ⟨Pi.mulSingle (ofAdd (i : ZMod (p ^ j))) (ofAdd 1), 1⟩ := fun i => by
    rw [map_mul, map_mul, map_inv, map_pow, t2, t3, ← map_pow, show (ofAdd 1 : Δ) ^ i = ofAdd (i : ZMod (p ^ j)) by rw [← ofAdd_nsmul, nsmul_one]]
    ext q
    · simp [Pi.mulSingle_apply, inv_mul_eq_one, eq_comm (a := q)]
    · simp
  have mU : ∀ i : ℕ, c ^ i * a * (c ^ i)⁻¹ ∈ U := fun i => ⟨_, congrArg RegularWreathProduct.right (cj i), rfl⟩
  obtain ⟨g, x, -, s, -⟩ := exists_surface_generators_dual_basis Y o
  have : ∀ r : ℕ, ∃ l : Y.Q → ℤ_[p], IsZeroExtendedHom U l ∧ ∀ i : ℕ, PadicInt.toZMod (l (c ^ i * a * (c ^ i)⁻¹)) = if (r : ZMod (p ^ j)) = i then 1 else 0 := fun r => by
    let χ : U →* Γ := .mk' (fun y => (τ y).left (ofAdd (r : ZMod (p ^ j)))) fun y z => by simp [r1]
    obtain ⟨l, l1, l2, l3⟩ := FinitelyGeneratedFields.et_ex s (fun i => (χ (x (.inl i))).toAdd.val) fun i => (χ (x (.inr i))).toAdd.val
    obtain ⟨L, L1, L2⟩ := exists_extension_of_additive_on_open o (fun y => (l y).toAdd) l1 (by simp)
    have e := (s.2.2 Γ (.of_card (n := 1) (by simp [Γ])) (χ ∘ x ∘ .inl) (χ ∘ x ∘ .inr) (by simp [rel])).unique (y₁ := (PadicInt.toZMod (p := p)).toAddMonoidHom.toMultiplicative.comp l) (y₂ := χ)
      ⟨(IsLocallyConstant.iff_continuous (Y := ZMod p) _).2 (v1_cm.comp l1), funext fun i => (congrArg PadicInt.toZMod (l2 i)).trans (by simp; rfl), funext fun i => (congrArg PadicInt.toZMod (l3 i)).trans (by simp; rfl)⟩
      ⟨(t1.comp_continuous (continuous_subtype_val.subtype_mk _)).comp fun w => w.left _, rfl, rfl⟩
    refine ⟨L, L1, fun i => (congrArg _ (L2 ⟨_, mU i⟩)).trans ((DFunLike.congr_fun e ⟨_, mU i⟩).trans ((congrArg (fun w => w.left (ofAdd (r : ZMod (p ^ j)))) (cj i)).trans ?_))⟩
    simp only [Pi.mulSingle_apply, EmbeddingLike.apply_eq_iff_eq]
    rfl
  choose l l1 l2 using this
  obtain ⟨W, cW, lW⟩ := exists_Cr_subset_of_isOpen Y o U.one_mem
  have := normal_of_Cr cW
  have := W.quotient_finite_of_isOpen cW.1
  refine ⟨W, cW, fun r => Set.indicator W (l r), fun i => (c ^ i.1 * a * (c ^ i.1)⁻¹) ^ W.index, fun i => ⟨⟨continuous_indicator (by simp [IsClopen.frontier_eq ⟨W.isClosed_of_isOpen cW.1, cW.1⟩]) (l1 i).1.continuousOn, fun z m => Set.indicator_of_notMem m _,
    fun z m w n => by simp [m, n, mul_mem m n, (l1 i).2.2 z (lW m) w (lW n)]⟩, pow_mem (mul_mem (mul_mem (pow_mem cE _) aE) (inv_mem (pow_mem cE _))) _, W.pow_index_mem _⟩, ?_⟩
  refine ne_of_eq_of_ne (congrArg Matrix.det (?_ : _ = (W.index : ℤ_[p]) • Matrix.of fun r i : Fin j => l r (c ^ i.1 * a * (c ^ i.1)⁻¹))) ?_
  · exact Matrix.ext fun r i => (Set.indicator_of_mem (show _ ∈ (W : Set Y.Q) from W.pow_index_mem _) _).trans ((u_n (l1 r) (mU i) _).trans (nsmul_eq_mul _ _))
  rw [Matrix.det_smul]
  refine mul_ne_zero (pow_ne_zero _ (Nat.cast_ne_zero.2 W.index_ne_zero_of_finite)) fun z => ?_
  have := congrArg PadicInt.toZMod z
  have lt (i : Fin j) := Nat.mod_eq_of_lt (i.2.trans (Nat.lt_pow_self hp.1.one_lt))
  rw [RingHom.map_det, map_zero] at this
  have e : (PadicInt.toZMod (p := p)).mapMatrix (Matrix.of fun r i : Fin j => l r (c ^ i.1 * a * (c ^ i.1)⁻¹)) = 1 := Matrix.ext fun r i => (l2 r i).trans (by simp [Matrix.one_apply, ZMod.natCast_eq_natCast_iff', lt, Fin.ext_iff])
  rw [e, Matrix.det_one] at this
  exact one_ne_zero this
end ProPGrothendieck.SO.A
