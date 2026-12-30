import Gln.AnabelianGeometry.ProPGrothendieckConjecture.VirtuallySolubleAction.Logarithms.LeavesPreserved.Sl2Triple

noncomputable section
namespace ProPGrothendieck.VirtuallySolubleAction
open AbsoluteGrothendieck AbsoluteGrothendieck.SecondMomentDistributions ProPGrothendieck.IR Module
open ProPGrothendieck.SurfaceGroupOuterActions.C (IsZeroExtendedHom)
open ProPGrothendieck.MarkedSurfaceGroups (IsOpenCharacteristicSubgroup)
open ProPGrothendieck.HyperbolicCurves (lg lw)
open scoped Classical
attribute [local instance 100] LieRing.ofAssociativeRing
section
variable {p : ℕ} [Fact p.Prime] {Q : Type} [Group Q] [TopologicalSpace Q] {U : Subgroup Q}
theorem mul_pow_mem_finiteOrderCharacters {s t : U →* ℂ_[p]} (a : s ∈ FiniteOrderCharacters₂ p U) (b : t ∈ FiniteOrderCharacters₂ p U) (n : ℕ) : s * t ^ n ∈ FiniteOrderCharacters₂ p U := IsLocallyConstant.comp₂ a b fun u v => u * v ^ n
theorem m2_tr {i : (U →* ℂ_[p]) → ℤ} {B : Set U} {ζ : U →* ℂ_[p]} {x : Q → ℂ_[p]} {k : MulAut Q} (c : Continuous ⇑k⁻¹) (m : k ∈ cosetPreservingAutomorphisms (ζ.ker.map U.subtype)) (hB : ∀ b ∈ B, ∃ b' ∈ B, b'.1 = k b)
    (hi : ∀ ψ ∈ FiniteOrderCharacters₂ p U, ∀ ψ' : U →* ℂ_[p], (∀ y z : U, z = k y → ψ' z = ψ y) → i ψ' = i ψ) (hB' : ∀ b ∈ B, ∃ b' ∈ B, b'.1 = k⁻¹ b)
    (h : HoldsOffFinitelyManyWalls B ζ fun t => ∀ s ∈ FiniteOrderCharacters₂ p U, (∀ y : U, x y = 0 → s y = 1) → i t ≤ i (t * s)) : HoldsOffFinitelyManyWalls B ζ fun t => ∀ s ∈ FiniteOrderCharacters₂ p U, (∀ y : U, (x ∘ k) y = 0 → s y = 1) → i t ≤ i (t * s) := by
  obtain ⟨S, s1, s2⟩ := h
  obtain ⟨σ, σ0⟩ : ∃ σ : U →* U, ∀ y, (σ y).1 = k⁻¹ y := ⟨((k⁻¹).toMonoidHom.comp U.subtype).codRestrict U fun y => (m2_U (fun y => Subgroup.map_subtype_le _ (inv_mem m y)) _).2 y.2, fun _ => rfl⟩
  have σ1 (y : U) : k (σ y) = y := by simp [σ0]
  have cσ : Continuous σ := continuous_induced_rng.2 ((c.comp continuous_subtype_val).congr fun y => (σ0 y).symm)
  have σ2 ψ (o : ψ ∈ FiniteOrderCharacters₂ p U) : ψ.comp σ ∈ FiniteOrderCharacters₂ p U ∧ i (ψ.comp σ) = i ψ := ⟨o.comp_continuous cσ, hi ψ o _ fun y z e => congrArg ψ (Subtype.ext (k.injective ((σ1 z).trans e)))⟩
  refine ⟨S.image σ, Finset.forall_mem_image.2 fun y o r => ?_, fun t t1 t2 t3 s r1 r2 => ?_⟩
  · obtain ⟨b, o', e⟩ := hB _ r
    exact s1 y o (Set.mem_of_eq_of_mem (Subtype.ext (e.trans (σ1 y))).symm o')
  rw [← (σ2 t t1).2, ← (σ2 (t * s) (t1.mul r1)).2, MonoidHom.mul_comp]
  refine s2 (t.comp σ) (σ2 t t1).1 (fun b o => ?_) (fun y o => t3 (σ y) (Finset.mem_image_of_mem _ o)) (s.comp σ) (σ2 s r1).1 fun y o => r2 (σ y) ((congrArg x (σ1 y)).trans o)
  obtain ⟨b', o', e⟩ := hB' b o
  obtain ⟨w, w1, w2⟩ := inv_mem m b
  rw [MonoidHom.comp_apply, show σ b = b' from Subtype.ext ((σ0 b).trans e.symm), t2 _ o', show b' = b * w from Subtype.ext (e.trans (eq_inv_mul_iff_mul_eq.1 w2).symm), map_mul, MonoidHom.mem_ker.1 w1, mul_one]
end
theorem m2_of (lg' : LogarithmsOnPolynomialFunctions) (s2 : S2) (sl : SL) (ii : IndexIsInteger) (lf : LF) (od : IndexHasOrderFour) (ad : IndexCyclicCoveringRelation) (fs : StableFlatsSuffice) (jn : GeneralPointsJoinedByTranslations) (iv : IndexInvariance) (tw : NonconstantFiniteOrderAdditive) : M2 := by
  intro p _ Q _ _ _ _ _ _ g a b G₀ h1 h2 h3 h4 h5 E _ _ _ _ κ cκ sm P U₀ gp cj cP nP c₀ tg n
  have H : hasLogarithmsOnFiniteSets p κ.range := lg' p Q g a b G₀ h1 h2 h3 h4 h5 E κ cκ sm
  have uv := universalStatement_holds p Q g a b G₀ h1 h2 h3 h4 h5
  have fd (U : Subgroup Q) (o : IsOpen (U : Set Q)) (B) : FiniteDimensional ℂ_[p] (additiveMapsVanishingOn p U B) := let ⟨_, _, _, u⟩ := uv U o; m2_fd u B
  have := fd U₀ c₀.1 ∅
  obtain ⟨e, f, ef, s3, x₀, j₀, x1, x2, x3, x4, x5⟩ := m2_tri s2 sl cκ H c₀ n
  obtain ⟨P', p1, p2, p3, p4⟩ := iv p Q g a b G₀ h1 h2 h3 h4 h5 E κ cκ sm P U₀ gp cj cP nP c₀ tg
  replace p4 := p4 e f ef s3
  have aj (T) (h : ForAllTriangularTriples T) (U) (le : U ≤ U₀) (o : IsOpen (U : Set Q)) {e f : MulAut Q →₀ ℂ_[p]} (ef) (s3 : S3 (HomologyTrivialStabilizer p κ.range U) e f) {B} (sa : IsCutOutByPadicHoms p B) {ζ} (z : ζ ∈ FiniteOrderCharacters₂ p U) {x} (m : x ∈ additiveMapsVanishingOn p U B) (xe : lw e x = 0) : T p Q e f U B ζ x :=
    h p Q g a b G₀ h1 h2 h3 h4 h5 E κ cκ sm e f U ef o _ inf_le_left B ζ z x ⟨_, inf_le_left, by rw [Subgroup.inf_relIndex_left]; exact m2_G cκ o, m2_no fun k m => cP k (gp m)⟩ s3 sa
      (fun ψ r _ => ⟨let ⟨_, _, _, u⟩ := uv U o; homologyTrivialStabilizer_condition_of_finiteOrder u h2 r, tg U le o ψ r⟩) m.1 m.2 xe
  obtain ⟨Z, hZ⟩ : ∃ Z : ℂ_[p] → ℤ, ∀ a : ℤ, Z a = a := ⟨_, Function.leftInverse_invFun Int.cast_injective⟩
  have hi (U) (le : U ≤ U₀) (o : IsOpen (U : Set Q)) : ∀ ψ ∈ FiniteOrderCharacters₂ p U, ix e f ψ = Z (ix e f ψ) := fun ψ r => by
    obtain ⟨e', f', u, v, w⟩ := (p4 U le o).1
    obtain ⟨c, q⟩ := aj _ ii U le o u v (B := Set.univ) (fun _ o => (o trivial).elim) r (zero_mem _) (Finset.sum_eq_zero fun k _ => smul_eq_zero_of_right _ (comp_inv_eq_and_log_eq_zero_of_comp_eq rfl).2)
    rw [← w ψ r, q, hZ]
  have cP' : ∀ k ∈ P', Continuous k := fun k m => cP k (p1 m)
  refine (tw p Q g a b G₀ h1 h2 h3 h4 h5 P' p3 cP' U₀ 4 (fun U ψ => Z (ix e f ψ)) c₀ (fun U le o => ?_) ?_).imp fun x r => ⟨r.1, fun O m s t => (r.2 O m s t).imp fun K w => ⟨w.1.trans p1, ?_, w.2.2⟩⟩
  · have iv' := fun k m u ψ r ψ' q => congrArg Z ((p4 U le o).2 k m u ψ r ψ' q)
    refine ⟨fs p Q g a b G₀ h1 h2 h3 h4 h5 P' p3 cP' U _ o iv' fun B ζ z K k1 sa k2 k3 => ?_, od p Q g a b G₀ h1 h2 h3 h4 h5 E κ cκ sm e f U ef o _ (hi U le o), fun U' m ζ z z1 z2 z3 ψ r => ?_, iv'⟩
    · let Y := {x ∈ additiveMapsVanishingOn p U B | HoldsOffFinitelyManyWalls B ζ fun t => ∀ s ∈ FiniteOrderCharacters₂ p U, (∀ y : U, x y = 0 → s y = 1) → Z (ix e f t) ≤ Z (ix e f (t * s))}
      refine jn p Q g a b G₀ h1 h2 h3 h4 h5 U _ B Y ζ z o (fun y => ⟨fun m x r => r.1.2 y m, fun r => by_contra fun m => ?_⟩) fun x r => ⟨r.1.1, r.2⟩
      obtain ⟨e', f', u, v, w⟩ := (p4 U le o).1
      obtain ⟨_, _, _, uU⟩ := uv U o
      obtain ⟨O, o1, o2⟩ := PowerSeriesLayers.CharacteristicOpenLayers.exists_characteristicOpen_le (Y := ⟨Q, g, a, b, h1, MarkedSurfaceGroups.exists_index_eq_pow_of_proP₂ h2, h3⟩) o
      have hX := condition_of_mem_additiveMapsVanishingOn (p := p) o1 o2 B
      have := fd U o B
      have sY : Submodule.span ℂ_[p] Y ≤ additiveMapsVanishingOn p U B := Submodule.span_le.2 fun x r => r.1
      have := Submodule.finiteDimensional_of_le sY
      have ki : (K ⊓ cosetPreservingAutomorphisms (ζ.ker.map U.subtype)).relIndex κ.range ≠ 0 := Subgroup.relIndex_inf_ne_zero (fun q => mul_ne_zero k2 p2 ((Subgroup.relIndex_mul_relIndex _ _ _ k1 p1).trans (Subgroup.relIndex_eq_zero_of_le_right gp q)))
        (m2_G cκ (o.isOpenMap_subtype_val _ (z {1})))
      have kU : ∀ k ∈ K ⊓ cosetPreservingAutomorphisms (ζ.ker.map U.subtype), ∀ y, k y ∈ U ↔ y ∈ U := fun k q => m2_U fun y => Subgroup.map_subtype_le _ (q.2 y)
      have kV : ∀ k ∈ K ⊓ cosetPreservingAutomorphisms (ζ.ker.map U.subtype), ∀ φ ∈ additiveMapsVanishingOn p U B, φ ∘ k ∈ additiveMapsVanishingOn p U B := fun k q φ t => ⟨m2_ho t.1 (cP' k (k1 q.1)) (kU k q), fun c d => (k3 k q.1 c d).elim fun c' d' => (congrArg φ d'.2.symm).trans (t.2 _ d'.1)⟩
      have sS := m2_st (fun φ t => hX φ (sY t)) cκ H ki fun k q => show _ ≤ Submodule.comap (LinearMap.funLeft ℂ_[p] ℂ_[p] k) (Submodule.span ℂ_[p] Y) from Submodule.span_le.2 fun x t => Submodule.subset_span
        ⟨kV k q x t.1, m2_tr (cP' _ (k1 (inv_mem q.1))) q.2 (k3 k q.1) (iv' k (k1 q.1) (kU k q)) (k3 _ (inv_mem q.1)) t.2⟩
      obtain ⟨Λ, l1, -⟩ := exists_log_operators_commutator_mem_span hX H (m2_st hX cκ H ki kV)
      obtain ⟨A, -, e2⟩ := m2_r2 l1 fun k q => u k (Finset.mem_union_left _ q)
      obtain ⟨F, -, f2⟩ := m2_r2 l1 fun k q => u k (Finset.mem_union_right _ q)
      have tr (φ : additiveMapsVanishingOn p U B) : (⁅⁅A, F⁆, A⁆ φ).1 = 2 • (A φ).1 ∧ (⁅⁅A, F⁆, F⁆ φ).1 = -(2 • (F φ).1) := by
        obtain ⟨α, β, t1, t2⟩ := v {φ.1} (by simpa using hX _ φ.2)
        have := t2 _ (Finset.mem_singleton_self _)
        rw [m2_nz (fun k q => t1 k (Finset.mem_union_left _ q)) φ.2.1, m2_nz (fun k q => t1 k (Finset.mem_union_right _ q)) φ.2.1, add_zero, add_zero] at this
        rwa [lie_apply_val_eq_bracket (lie_apply_val_eq_bracket e2 f2) e2, lie_apply_val_eq_bracket (lie_apply_val_eq_bracket e2 f2) f2, e2, f2]
      have top := m2_s2 s2 (LinearMap.ext fun φ => Subtype.ext (tr φ).1) (LinearMap.ext fun φ => Subtype.ext (tr φ).2) ((Submodule.span ℂ_[p] Y).comap (additiveMapsVanishingOn p U B).subtype)
        (fun φ t => show (F φ).1 ∈ Submodule.span ℂ_[p] Y from (f2 φ).symm ▸ sum_mem fun k q => Submodule.smul_mem _ _ (sS k (u k (Finset.mem_union_right _ q)) _ t)) fun φ j t1 t2 => by
          by_cases z0 : φ.1 = 0
          · simp [z0]
          obtain ⟨S, q1, q2⟩ := aj _ lf U le o u v sa z φ.2 (by rw [← e2, t1]; rfl) j z0 (by rw [← lie_apply_val_eq_bracket e2 f2, t2]; rfl)
          refine Submodule.subset_span ⟨φ.2, S, q1, fun t t1 t2 t3 s r1 r2 => le_trans (le_add_of_nonneg_right ?_) (q2 t t1 t2 t3 s r1 _ _ r2 ((w t t1).trans (hi U le o t t1)) ((w _ (t1.mul r1)).trans (hi U le o _ (t1.mul r1))))⟩
          split_ifs <;> positivity
      obtain ⟨l, l2, l3, l4⟩ := sa y m
      obtain ⟨x, y1, y2⟩ := m2_ex uU l2
      have : x y = 0 := (Submodule.span_le (p := LinearMap.ker (LinearMap.proj (R := ℂ_[p]) (φ := fun _ : Q => ℂ_[p]) y.1))).2 r
        (top.ge (Submodule.mem_top (x := ⟨x, y1, fun c d => by simp [y2, l4 c d]⟩)))
      exact l3 (SurfaceActionWeightCriterion.isometry_zC.injective ((y2 y).symm.trans (this.trans (map_zero _).symm)))
    · show Z _ = _
      rw [ad p Q g a b G₀ h1 h2 h3 h4 h5 E κ cκ sm e f U ef o U' m ζ z z1 z2 z3 ψ r, Finset.sum_congr rfl fun c _ => hi U le o _ (mul_pow_mem_finiteOrderCharacters r z c), ← Int.cast_sum, hZ]
  · obtain ⟨_, _, _, u⟩ := uv U₀ c₀.1
    have o : (1 : U₀ →* ℂ_[p]) ∈ FiniteOrderCharacters₂ p U₀ := IsLocallyConstant.const 1
    obtain ⟨t, t1, t2⟩ := exists_of_holdsOffFinitelyManyWalls (m2_sa u x1) (show HoldsOffFinitelyManyWalls _ 1 fun t => (∀ y : U₀, x₀ y = 0 → t y = 1) ∧ _ from
      (aj _ lf U₀ le_rfl c₀.1 ef s3 (m2_sa u x1) o ⟨x1, fun _ => id⟩ x4 j₀ x2 x5).imp fun S r => ⟨r.1, fun t t1 t2 t3 => ⟨t2, r.2 t t1 t2 t3⟩⟩)
    have q : t * invMonoidHom.comp t = 1 := MonoidHom.ext fun y => mul_inv_cancel₀ ((Group.isUnit y).map t).ne_zero
    have := t2.2 (invMonoidHom.comp t) (t1.comp Inv.inv) _ _ (fun y r => by simp [t2.1 y r]) (hi _ le_rfl c₀.1 t t1) (q.symm ▸ hi _ le_rfl c₀.1 1 o)
    rw [if_pos q, q] at this
    exact ⟨t, t1, ((lt_add_of_pos_right _ (by positivity)).trans_le this).ne⟩
  · exact Subgroup.relIndex_mul_relIndex _ _ _ w.1 p1 ▸ mul_ne_zero w.2.1 p2
end ProPGrothendieck.VirtuallySolubleAction
