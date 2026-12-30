import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.OrthogonalPairStatements
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.Centralizers.Averages
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.SymplecticForm.Row

noncomputable section
namespace ProPGrothendieck.SO.U
open ProPGrothendieck.IR ProPGrothendieck.SO.C Multiplicative
open ProPGrothendieck.SurfaceGroupOuterActions.C (IsZeroExtendedHom)
open ProPGrothendieck.MarkedSurfaceGroups (IsOpenCharacteristicSubgroup)
variable {p : ℕ} [Fact p.Prime] {Y : SurfaceActionWeightCriterion.ClosedProPSurfaceGroup p} {I : Subgroup Y.Q → Y.Q → Y.Q → ℤ_[p]} {U O : Subgroup Y.Q}
variable (I) in
def IsIntersectionPairingFamily : Prop := ∀ U : Subgroup Y.Q, IsOpen (U : Set Y.Q) → (∀ l, IsZeroExtendedHom U l ↔ ∃ y ∈ U, I U y = l) ∧ (∀ y z, I U y z = -I U z y) ∧ (∀ k q, HasMultiplier₂ k q → IsOpenInvariant k U → ∀ y z, I U (k y) (k z) = q * I U y z) ∧
  (∀ O ≤ U, IsOpen (O : Set Y.Q) → ∀ y ∈ O, C.IsNormOfForm U O (I U y) (I O y)) ∧ ∀ h (a b : Fin h → U), IsProPSurfaceGroup p a b → ∃ e : ℤ_[p]ˣ, ∀ y z, I U y z = e * ∑ i, (I U y (a i) * I U z (b i) - I U y (b i) * I U z (a i))
theorem exists_isIntersectionPairingFamily (pa : IntersectionNumbers) (Y : SurfaceActionWeightCriterion.ClosedProPSurfaceGroup p) : ∃ I, IsIntersectionPairingFamily (Y := Y) I := pa p Y
omit [Fact p.Prime] in
theorem isProPSurfaceGroup_comp_equiv {A B : Type} [Group A] [TopologicalSpace A] [Group B] [TopologicalSpace B] (φ : A ≃* B) (c : Continuous φ) (d : Continuous φ.symm) {g} {a b : Fin g → A} (s : IsProPSurfaceGroup p a b) : IsProPSurfaceGroup p (φ ∘ a) (φ ∘ b) :=
  ⟨s.1, (ProSigmaSurfaceGroups.rel_comp_map φ.toMonoidHom _ _).trans ((congrArg φ s.2.1).trans φ.map_one), fun P _ _ q α β r => let ⟨t, u, v⟩ := s.2.2 P q α β r
    ⟨t.comp φ.symm.toMonoidHom, ⟨u.1.comp_continuous d, by simpa [Function.comp_def] using u.2⟩, fun w o => by rw [← v (w.comp φ.toMonoidHom) ⟨o.1.comp_continuous c, o.2⟩]; ext; simp⟩⟩
theorem u_as' {T} (H : IR.ForallSurfaceGroupAutomorphisms T) (Y : SurfaceActionWeightCriterion.ClosedProPSurfaceGroup p) : T p Y.Q (In Y) := H p _ _ _ _ _ Y.odd (proP_surfaceGroup Y) Y.sf le_rfl (by rintro _ ⟨q, rfl⟩; exact ⟨(hasMultiplier_conj_one q).1, by simpa using (hasMultiplier_conj_one q).2⟩)
theorem u_n {A : Type} [AddCommGroup A] [TopologicalSpace A] {l : Y.Q → A} (h : IsZeroExtendedHom U l) {y} (m : y ∈ U) (n : ℕ) : l (y ^ n) = n • l y := let ⟨f, e⟩ := exists_monoidHom_eq_form h; (e (⟨y, m⟩ ^ n)).trans (by rw [map_pow, toAdd_pow, ← e])
variable (h : IsIntersectionPairingFamily I) (o : IsOpen (U : Set Y.Q))
include h
theorem exists_hasMultiplier_of_continuous {k : MulAut Y.Q} (c : Continuous k) : ∃ u, HasMultiplier₂ k u := by
  obtain ⟨a, -, -, -, b⟩ := h ⊤ isOpen_univ
  have t := fun {x y} => isProPSurfaceGroup_comp_equiv (p := p) (a := x) (b := y) (g := Y.g) (Subgroup.topEquiv (G := Y.Q)).symm (continuous_id.subtype_mk _) continuous_subtype_val
  obtain ⟨e, he⟩ := b _ _ _ (t Y.sf)
  obtain ⟨f, hf⟩ := b _ _ _ (t (isProPSurfaceGroup_comp_equiv k c (continuous_inv_mulAut_of_t2 c) Y.sf))
  refine ⟨f⁻¹ * e, c, fun l m u v => ?_⟩
  obtain ⟨y, -, hy⟩ := (a fun y => (l y).toAdd).1 ⟨u, by simp, by simp⟩
  obtain ⟨z, -, hz⟩ := (a fun y => (m y).toAdd).1 ⟨v, by simp, by simp⟩
  rw [Units.val_mul, mul_assoc, Units.eq_inv_mul_iff_mul_eq]
  simpa [hy, hz, om] using (hf y z).symm.trans (he y z)
include o
theorem u_ho {y} (m : y ∈ U) : IsZeroExtendedHom U (I U y) := ((h U o).1 _).2 ⟨y, m, rfl⟩
theorem intersectionPairing_pow_pow {y z} (a : y ∈ U) (b : z ∈ U) (m n : ℕ) : I U (y ^ m) (z ^ n) = m * n * I U y z := by
  rw [u_n (u_ho h o (pow_mem a m)) b, (h U o).2.1, u_n (u_ho h o b) a, (h U o).2.1 z]; simp [mul_left_comm, mul_assoc]
theorem u_off {y} (m : y ∉ U) (z) : I U y z = 0 := by
  obtain ⟨g, x, -, s, -⟩ := exists_surface_generators_dual_basis Y o
  obtain ⟨e, he⟩ := (h U o).2.2.2.2 _ _ _ s
  have : ∀ w : U, I U y w = 0 := fun w => by rw [(h U o).2.1, (u_ho h o w.2).2.1 y m, neg_zero]
  rw [he]; simp [this]
theorem isPairingDual_iff {y} (m : y ∈ U) (l) : IsPairingDual U y l ↔ ∃ c : ℤ_[p]ˣ, ∀ z : U, (l z).toAdd = c * I U y z := by
  have k : ∀ {g} {x : Fin g ⊕ Fin g → U}, IsProPSurfaceGroup p (x ∘ .inl) (x ∘ .inr) → ∃ e : ℤ_[p]ˣ, ∀ l', IsIntersectionNumberWith p x y l' ↔ l' = fun z => zC p (-e * I U y z) := fun {g x} s => by
    obtain ⟨L, b⟩ := exists_dual_basis_of_isProPSurfaceGroup Y o s
    obtain ⟨e, he⟩ := (h U o).2.2.2.2 _ _ _ s
    have w : IsZeroExtendedHom U fun z => -e * I U y z := let a := u_ho h o m; ⟨continuous_const.mul a.1, fun z n => by simp only [a.2.1 z n, mul_zero], fun u c v d => by simp only [a.2.2 u c v d, mul_add]⟩
    have q : ∀ (f : Fin g ⊕ Fin g → ℂ_[p]) j, SurfaceGroupOuterActions.mu f (fun i => zC p (L j (x i))) = symplecticRow f j := fun f j => by simp [mu_eq_symplecticRow_dotProduct, dotProduct, show ∀ i, L j (x i) = _ from (b.1 j).2.2, apply_ite (zC p), -Fintype.sum_sum_type]
    have r : ∀ j, symplecticRow (fun i => zC p (-e * I U y (x i))) j = zC p (L j y) := fun j => by
      obtain ⟨z, -, a⟩ := ((h U o).1 _).1 (b.1 j).1
      rw [← q, ← a, (h U o).2.1 z y, he y z]
      simp [SurfaceGroupOuterActions.mu, Finset.mul_sum, mul_sub, mul_assoc, neg_add_eq_sub]
    generalize hw : (fun z => -e * I U y z) = W at w
    simp only [show ∀ z, -e * I U y z = W z from congrFun hw] at r
    refine ⟨e, fun l' => ?_⟩
    simp only [show ∀ z, -e * I U y z = W z from congrFun hw]
    refine ⟨fun d => funext fun z => ?_, ?_⟩
    · have t := fun j => ((q (fun i => l' (x i)) j).symm.trans (d.2 (fun z => zC p (L j z)) (isForm_padicComplex_comp (b.1 j).1))).trans (r j).symm
      have : ∀ i, l' (x i) = zC p (W (x i)) := by rintro (i | i); exacts [t (.inr i), neg_injective (t (.inl i))]
      rw [b.2 _ d.1 z, show zC p (W z) = _ from b.2 _ (isForm_padicComplex_comp w) z]
      simp only [Function.comp_apply, this]
    rintro rfl
    exact ⟨isForm_padicComplex_comp w, fun n a => by simp only [mu_eq_symplecticRow_dotProduct, b.2 n a y, dotProduct, r, Function.comp_apply]⟩
  refine ⟨fun ⟨_, x, _, l', c, u, d, a⟩ => ?_, fun ⟨c, a⟩ => ?_⟩
  · obtain ⟨e, he⟩ := k u.2.1
    exact ⟨c⁻¹ * -e, fun z => by rw [Units.val_mul, mul_assoc, Units.eq_inv_mul_iff_mul_eq]; exact zC_injective ((a z).symm.trans (congrFun ((he _).1 d) z))⟩
  obtain ⟨g, x, χ, u⟩ := universalStatement_holds p _ _ _ _ (In Y) Y.odd (proP_surfaceGroup Y) Y.sf le_rfl (by rintro _ ⟨q, rfl⟩; exact ⟨(hasMultiplier_conj_one q).1, by simpa using (hasMultiplier_conj_one q).2⟩) U o
  obtain ⟨e, he⟩ := k u.2.1
  exact ⟨g, x, χ, _, -e * c⁻¹, u, (he _).2 rfl, fun z => by simp [a, mul_assoc]⟩
theorem pairing_zero_iff {a b} : PairingVanishesOn U a b ↔ I U a b = 0 := ⟨fun z => by_contra fun n => by
  have m : a ∈ U := by_contra fun m => n (u_off h o m b)
  obtain ⟨f, e⟩ := exists_monoidHom_eq_form (u_ho h o m)
  have w : b ∈ U := by_contra fun w => n ((u_ho h o m).2.1 b w)
  exact n ((e ⟨b, w⟩).trans (z m w f ((isPairingDual_iff h o m f).2 ⟨1, by simp [e]⟩))), fun z m w l d => let ⟨c, e⟩ := (isPairingDual_iff h o m l).1 d; (e ⟨b, w⟩).trans (by rw [z, mul_zero]; rfl)⟩
theorem u_cm {a b} (c : Commute a b) : I U a b = 0 := by_contra fun n => by
  have m : a ∈ U := by_contra fun m => n (u_off h o m b)
  have w : b ∈ U := by_contra fun w => n ((u_ho h o m).2.1 b w)
  obtain ⟨m1, m2, m3, -⟩ := AbsoluteGrothendieck.NodalSurfaceGroup.malnormal_main p Y.Q Y.g _ _ (proP_surfaceGroup Y) (isProPSurfaceGroup_surfaceSystem_top Y.sf)
  have a1 : a ≠ 1 := fun e => n (by simpa [e] using intersectionPairing_pow_pow h o m w 0 1)
  obtain ⟨d, d1, d2⟩ := m1 a a1
  obtain ⟨e, ce, -, r, -⟩ := m3 d
  obtain ⟨t, rfl⟩ := r.ge (m2 d b a d1 a1 d2 (by rwa [c.symm.mul_inv_cancel]))
  obtain ⟨s, rfl⟩ := r.ge d2
  have z : ∀ {s}, e s ∈ U → ∀ v : ℤ_[p], e (ofAdd (s.toAdd * v)) ∈ U ∧ I U (e s) (e (ofAdd (s.toAdd * v))) = 0 := fun {s} m v => by
    have c : Continuous fun v : ℤ_[p] => e (ofAdd (s.toAdd * v)) := ce.comp (continuous_const.mul continuous_id : Continuous fun v : ℤ_[p] => s.toAdd * v)
    refine PadicInt.denseRange_natCast.induction_on v (((U.isClosed_of_isOpen o).preimage c).inter (isClosed_eq ((u_ho h o m).1.comp c) continuous_const)) fun k => ?_
    rw [mul_comm, ← nsmul_eq_mul, ofAdd_nsmul, map_pow, ofAdd_toAdd, u_n (u_ho h o m) m, self_eq_neg.1 ((h U o).2.1 _ _), smul_zero]
    exact ⟨pow_mem m k, rfl⟩
  obtain ⟨v, q | q⟩ := ValuationRing.cond s.toAdd t.toAdd
  · exact n (by simpa [q] using (z m v).2)
  · exact n (by rw [(h U o).2.1]; simpa [q] using (z w v).2)
end ProPGrothendieck.SO.U
