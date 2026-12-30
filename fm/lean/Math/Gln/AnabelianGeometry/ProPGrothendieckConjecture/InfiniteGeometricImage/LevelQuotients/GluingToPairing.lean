import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.TreeOrbitStatements
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.UniversalNorms.PairingCommuting
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.Centralizers.FormOfFamily
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.ProSigmaSurfaceGroups.LargestProPQuotient
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProPTrees.CuspOrthogonality.OneCusp
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceWeights.OrthogonalProcyclicFiniteness.Coboundary.ProcyclicOpenIntersection

noncomputable section
namespace ProPGrothendieck.SO.M
open ProPGrothendieck.SO.C ProPGrothendieck.SO.U Multiplicative
open ProPGrothendieck.MarkedSurfaceGroups (IsOpenCharacteristicSubgroup MarkedGroupWithDouble)
open ProPGrothendieck.SurfaceGroupOuterActions.C (IsZeroExtendedHom)
open AbsoluteGrothendieck.SecondMomentDistributions (IsHom)
open AbsoluteGrothendieck.ProcyclicUniformWeights (Cyc)
variable {p : ℕ} [Fact p.Prime]
theorem pairing_dual_to_system_form {Y : SurfaceActionWeightCriterion.ClosedProPSurfaceGroup p} {I} (hI : IsIntersectionPairingFamily (Y := Y) I) {U : Subgroup Y.Q} (o : IsOpen (U : Set Y.Q)) {h} {a b : Fin h → U} (s : IsProPSurfaceGroup p a b) :
    ∃ e : ℤ_[p]ˣ, ∀ y ∈ U, ∀ m, IsHom p U m → e * familySymplecticForm (fun i => (a i).1) (fun i => (b i).1) (I U y) m = -m y := by
  obtain ⟨e, he⟩ := (hI U o).2.2.2.2 h a b s
  refine ⟨e, fun y u m t => ?_⟩
  obtain ⟨z, -, w⟩ := ((hI U o).1 _).1 (Ho_indicator_of_isHom o t)
  have := he y z
  rw [(hI U o).2.1 y z, w] at this
  simpa [familySymplecticForm, u] using this.symm
variable {M : MarkedGroupWithDouble p} {W : Subgroup M.Y.Q} {I : Subgroup M.Y.Q → M.Y.Q → M.Y.Q → ℤ_[p]}
theorem orthAll_mark (c y) : AbsoluteGrothendieck.CuspedSurfaceGroupWeights.OrthAll p (M.i y) (M.i (M.x c)) := by
  rcases Nat.eq_zero_or_pos M.n with h | h
  · refine (AbsoluteGrothendieck.ProPTreeDecomposition.TreeCuspOrthogonality.orthogonalityOneCusp_holds p M.Q _ _ _ _ _ M.pro M.mk' _ _ _ _ _ _ _ _ _ M.dbl (by omega) (fun b => ?_) c y).1
    rw [show b = M.o from Fin.ext (by omega), M.dbl.2.2.2.2.2.2.2.1, map_one]
  · exact (AbsoluteGrothendieck.CuspedSurfaceGroupWeights.ORC.cusp_lifts_orthogonal p M.Q _ _ _ _ _ M.pro M.mk' _ _ _ _ _ _ _ _ _ M.dbl (by omega) c y).1
theorem conj_orthogonal_marks (hI : IsIntersectionPairingFamily I) (cr : IsOpenCharacteristicSubgroup W) {d y} (m : d * M.i y * d⁻¹ ∈ W) {c} (k : c ∈ ⋃₀ MarkedSurfaceGroups.In M.x) : I W (d * M.i y * d⁻¹) (M.i c) = 0 := by
  classical
  have ho := u_ho hI cr.1 m
  have h1 : I W (d * M.i y * d⁻¹) 1 = 0 := by simpa using ho.2.2 1 W.one_mem 1 W.one_mem
  obtain ⟨_, rfl | ⟨j, q, rfl⟩, k⟩ := k
  · rw [show c = 1 from k, map_one, h1]
  by_cases cW : M.i c ∈ W
  swap
  · exact ho.2.1 _ cW
  have := normal_of_Cr cr
  have := W.quotient_finite_of_isOpen cr.1
  have cl := W.isClosed_of_isOpen cr.1
  obtain ⟨h, x, -, s, -⟩ := exists_surface_generators_dual_basis M.Y cr.1
  obtain ⟨e, he⟩ := pairing_dual_to_system_form hI cr.1 s
  have ex : ∃ n, 0 < n ∧ (M.i q * M.i (M.x j) * (M.i q)⁻¹) ^ n ∈ W := ⟨W.index, Nat.pos_of_ne_zero W.index_ne_zero_of_finite, W.pow_index_mem _⟩
  obtain ⟨n0, nW⟩ := Nat.find_spec ex
  have li := AbsoluteGrothendieck.ProcyclicUniformWeights.OrthogonalProcyclicFiniteness₂.cyc_pow_eq_cyc_inf cr.1 n0 nW fun r a b t => Nat.find_min ex b ⟨a, t⟩
  generalize Nat.find ex = n at *
  have z := orthAll_mark j y W ‹_› cr.1 _ _ _ (SurfaceActionWeightCriterion.surfSys_of_sf s) _ _ ⟨d, (inf_eq_left.2 (Subgroup.topologicalClosure_minimal _ (Subgroup.zpowers_le.2 m) cl)).symm⟩ ⟨M.i q, li⟩
    (fun v => -e * I W (d * M.i y * d⁻¹) v) ⟨(continuous_const.mul ho.1).continuousOn, fun u a v b => by simp only [ho.2.2 u a v b, mul_add]⟩ fun l' t => by
      rw [← neg_neg (l' _), ← he _ m l' t]
      simp only [AbsoluteGrothendieck.SecondMomentModules.om, familySymplecticForm, Finset.mul_sum, ← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun _ _ => by ring
  replace z := (mul_eq_zero.1 z).resolve_left (neg_ne_zero.2 e.ne_zero)
  let Z : Subgroup M.Y.Q := ⟨⟨⟨{v | v ∈ W ∧ I W (d * M.i y * d⁻¹) v = 0}, fun a b => ⟨mul_mem a.1 b.1, by rw [ho.2.2 _ a.1 _ b.1, a.2, b.2, add_zero]⟩⟩, W.one_mem, h1⟩, fun {v} a => ⟨inv_mem a.1, by
    have := ho.2.2 _ a.1 _ (inv_mem a.1)
    rwa [mul_inv_cancel, h1, a.2, zero_add, eq_comm] at this⟩⟩
  refine (Subgroup.topologicalClosure_minimal _ (t := Z) (Subgroup.zpowers_le.2 ⟨nW, z⟩) (cl.inter (isClosed_eq ho.1 continuous_const)) (li.ge ⟨?_, cW⟩)).2
  exact Subgroup.topologicalClosure_minimal _ (t := (Cyc _).comap M.i) (Subgroup.zpowers_le.2 (Subgroup.le_topologicalClosure _ (by simp)))
    ((Subgroup.isClosed_topologicalClosure _).preimage M.dbl.2.2.1) k
theorem form_descends_to_level_of_marks_eq_zero (l : MarkedLevel M) (hW : W.comap M.i = l.O.toSubgroup) {f : M.Y.Q → ℤ_[p]} (h : IsZeroExtendedHom W f) (k : ∀ c ∈ ⋃₀ MarkedSurfaceGroups.In M.x, f (M.i c) = 0) :
    ∃ m : l.Y.Q → ℤ_[p], IsZeroExtendedHom ⊤ m ∧ ∀ u : l.O.toSubgroup, m (l.q u) = f (M.i u) := by
  have : CompactSpace l.O.toSubgroup := isCompact_iff_compactSpace.1 (l.O.toSubgroup.isClosed_of_isOpen l.O.isOpen).isCompact
  let φ : l.O.toSubgroup →* Multiplicative ℤ_[p] := .mk' (fun u => ofAdd (f (M.i u))) fun u v => (congrArg f (map_mul M.i u.1 v.1)).trans (h.2.2 _ (hW.ge u.2) _ (hW.ge v.2))
  have c : Continuous φ := h.1.comp (M.dbl.2.2.1.comp continuous_subtype_val)
  obtain ⟨t, t1, t2⟩ := AbsoluteGrothendieck.CurveSurfaceGroup.as_lift l.q φ l.con l.sur c fun u o => ProPGrothendieck.ProSigmaSurfaceGroups.primeSetResidualKernel_le_ker_padic (.id _) continuous_id (klA (J := {1}) φ c (fun y j => k _ j) (l.ker.le o))
  exact ⟨fun v => (t v).toAdd, ⟨t1, by simp, by simp⟩, fun u => congrArg toAdd (t2 u)⟩
theorem pairing_of_gluing_map (l : MarkedLevel M) (cr : IsOpenCharacteristicSubgroup W) (hW : W.comap M.i = l.O.toSubgroup) {h} {a b : Fin h → W} (s : IsProPSurfaceGroup p a b) (ρ : W →* l.Y.Q) (c : Continuous ρ)
    (r1 : ∀ (u : l.O.toSubgroup) (w : W), w.1 = M.i u → IsConj (l.q u) (ρ w)) (r2 : ∀ d z (w : W), (∀ q, d * M.i q ∉ W) → w.1 = d * M.i z * d⁻¹ → ρ w = 1)
    (r3 : ∀ (f : l.Y.Q → ℤ_[p]) (m : M.Y.Q → ℤ_[p]), IsZeroExtendedHom ⊤ f → IsZeroExtendedHom W m → (∀ u, m (M.i u) = 0) → ∑ k, (f (ρ (a k)) * m (b k) - f (ρ (b k)) * m (a k)) = 0) (y z) :
    (OrthogonalOnLevel l y z → PairingVanishesOn W (M.i y) (M.i z)) ∧ ∀ d, (∀ q, d * M.i q ∉ W) → PairingVanishesOn W (M.i y) (d * M.i z * d⁻¹) := by
  classical
  obtain ⟨I, hI⟩ := exists_isIntersectionPairingFamily intersection_numbers_exist M.Y
  obtain ⟨J, hJ⟩ := exists_isIntersectionPairingFamily intersection_numbers_exist l.Y
  obtain ⟨g, x, L, t, B⟩ := exists_surface_generators_dual_basis l.Y (U := ⊤) isOpen_univ
  obtain ⟨e, he⟩ := pairing_dual_to_system_form hI cr.1 s
  obtain ⟨e', he'⟩ := pairing_dual_to_system_form hJ isOpen_univ t
  obtain ⟨δ, hδ⟩ := exists_familyForm_eq_mul_of_rel (SurfaceActionWeightCriterion.surfSys_of_sf t) (a := fun k => ρ (a k)) (b := fun k => ρ (b k)) (fun _ => trivial) (fun _ => trivial) ((map_surface_relator₅ ρ a b).trans (by rw [s.2.1, map_one]))
  have pb : ∀ m : l.Y.Q → ℤ_[p], IsZeroExtendedHom ⊤ m → ∃ m', IsZeroExtendedHom W m' ∧ ∀ w : W, m' w = m (ρ w) := fun m o =>
    ⟨_, Ho_indicator_of_isHom cr.1 (l := fun d => if k : d ∈ W then m (ρ ⟨d, k⟩) else 0) ⟨continuousOn_iff_continuous_domRestrict.2 ((o.1.comp c).congr fun w => Eq.symm (by exact dif_pos w.2)), fun u i v j => by
      simp only [dif_pos i, dif_pos j, dif_pos (mul_mem i j)]
      exact (congrArg m (map_mul ρ ⟨u, i⟩ ⟨v, j⟩)).trans (o.2.2 _ trivial _ trivial)⟩, fun w => by simp⟩
  have cj : ∀ m : l.Y.Q → ℤ_[p], IsZeroExtendedHom ⊤ m → ∀ u : l.O.toSubgroup, m (ρ ⟨M.i u, hW.ge u.2⟩) = m (l.q u) := fun m o u => by
    obtain ⟨v, k⟩ := isConj_iff.1 (r1 u ⟨M.i u, hW.ge u.2⟩ rfl)
    have := o.2.2 (v * l.q u * v⁻¹) trivial v trivial
    rw [inv_mul_cancel_right, o.2.2 _ trivial _ trivial, add_comm] at this
    rw [← k, ← add_right_cancel this]
  have key : ∀ d y (w : W), w.1 = d * M.i y * d⁻¹ → ∃ v, (∀ u : l.O.toSubgroup, J ⊤ v (l.q u) = I W w (M.i u)) ∧ ∀ m, IsZeroExtendedHom ⊤ m → e' * m (ρ w) = e * δ * m v := fun d y w k => by
    have ho := u_ho hI cr.1 w.2
    obtain ⟨f, f1, f2⟩ := form_descends_to_level_of_marks_eq_zero l hW ho fun c j => k ▸ conj_orthogonal_marks hI cr (k ▸ w.2) j
    obtain ⟨v, -, rfl⟩ := ((hJ ⊤ isOpen_univ).1 _).1 f1
    refine ⟨v, f2, fun m o => ?_⟩
    obtain ⟨f', g1, g2⟩ := pb _ f1
    obtain ⟨m', m1, m2⟩ := pb _ o
    have u1 := he _ w.2 m' (isHom_of_Ho_of_le m1 le_rfl)
    have u2 := he' v trivial m (isHom_of_Ho_of_le o le_rfl)
    have u3 := hδ _ _ (isHom_of_Ho_of_le f1 le_rfl) (isHom_of_Ho_of_le o le_rfl)
    have u4 := r3 m (I W w - f') o ⟨ho.1.sub g1.1, fun u n => by simp [ho.2.1 u n, g1.2.1 u n], fun u i v j => by simp only [Pi.sub_apply, ho.2.2 u i v j, g1.2.2 u i v j]; ring⟩ fun u => by
      by_cases n : M.i u ∈ W
      · exact sub_eq_zero.2 ((f2 ⟨u, hW.le n⟩).symm.trans ((cj _ f1 ⟨u, hW.le n⟩).symm.trans (g2 ⟨_, n⟩).symm))
      · simp [ho.2.1 _ n, g1.2.1 _ n]
    have u5 : familySymplecticForm (fun i => (a i).1) (fun i => (b i).1) (I W w) m' = familySymplecticForm (fun k => ρ (a k)) (fun k => ρ (b k)) (J ⊤ v) m := by
      rw [← add_zero (familySymplecticForm _ _ (I W w) m'), ← u4]
      simp only [familySymplecticForm, Pi.sub_apply, m2, g2, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun _ _ => by ring
    rw [u5, u3, m2] at u1
    linear_combination e' * u1 - e * δ * u2
  have d0 : (e * δ : ℤ_[p]) ≠ 0 := fun o => by
    let i : Fin g ⊕ Fin g := .inl ⟨0, by have := t.1; omega⟩
    obtain ⟨u, k⟩ := l.sur (x i)
    obtain ⟨v, -, j⟩ := key 1 u ⟨M.i u, hW.ge u.2⟩ (by simp)
    have := j _ (B.1 i).1
    rw [o, zero_mul, cj _ (B.1 i).1, k, show L i (x i) = 1 from ((B.1 i).2.2 i).trans (if_pos rfl), mul_one] at this
    exact e'.ne_zero this
  have an := (hJ ⊤ isOpen_univ).2.1
  refine ⟨fun o i j => (pairing_zero_iff hI cr.1).2 ?_ i j, fun d n i j => (pairing_zero_iff hI cr.1).2 ?_ i j⟩
  · obtain ⟨v, v1, v2⟩ := key 1 y ⟨_, i⟩ (by simp)
    have ho := u_ho (U := ⊤) hJ isOpen_univ (y := l.q ⟨z, hW.le j⟩) trivial
    have := v2 _ ho
    rw [cj _ ho ⟨y, hW.le i⟩, an, (pairing_zero_iff (U := ⊤) hJ isOpen_univ).1 (o _ _ rfl rfl), neg_zero, mul_zero] at this
    rw [← v1 ⟨z, hW.le j⟩, an, (mul_eq_zero.1 this.symm).resolve_left d0, neg_zero]
  · obtain ⟨v, v1, v2⟩ := key d z ⟨_, j⟩ rfl
    have ho := u_ho (U := ⊤) hJ isOpen_univ (y := l.q ⟨y, hW.le i⟩) trivial
    have := v2 _ ho
    rw [r2 d z _ n rfl, show J ⊤ _ 1 = 0 by simpa using ho.2.2 1 trivial 1 trivial, mul_zero] at this
    rw [(hI W cr.1).2.1, ← v1 ⟨y, hW.le i⟩, an, (mul_eq_zero.1 this.symm).resolve_left d0, neg_zero, neg_zero]
theorem cp_of_gluing_maps (gl : ∀ (p : ℕ) [Fact p.Prime] (M : MarkedGroupWithDouble p) (l : MarkedLevel M) (W : Subgroup M.Y.Q) [W.Normal], IsOpen (W : Set M.Y.Q) → W.comap M.i = l.O.toSubgroup → ∃ ρ : W →* l.Y.Q, Continuous ρ ∧
    (∀ (u : l.O.toSubgroup) (w : W), w.1 = M.i u → ρ w = l.q u) ∧ (∀ d z (w : W), (∀ q, d * M.i q ∉ W) → w.1 = d * M.i z * d⁻¹ → ρ w = 1) ∧ ∀ (f : l.Y.Q → ℤ_[p]) (m : M.Y.Q → ℤ_[p]), IsZeroExtendedHom ⊤ f → IsZeroExtendedHom W m → (∀ z, m (M.i z) = 0) →
      ∀ h (a b : Fin h → W), ProPGrothendieck.rel a b = 1 → ∑ i, (f (ρ (a i)) * m (b i) - f (ρ (b i)) * m (a i)) = 0) : PairingOnDouble₂ := fun p _ M l W cr e => by
  have := normal_of_Cr cr
  obtain ⟨ρ, c, r1, r2, r3⟩ := gl p M l W cr.1 e
  obtain ⟨h, x, -, s, -⟩ := exists_surface_generators_dual_basis M.Y cr.1
  exact pairing_of_gluing_map l cr e s ρ c (fun u w k => r1 u w k ▸ .refl _) r2 fun f m a b k => r3 f m a b k _ _ _ s.2.1
end ProPGrothendieck.SO.M
