import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.FiniteOrbits.Statements.FiniteOrbit
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.FiniteOrbits.OneVertexLemmas
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.LevelQuotients.OrthogonalityAscent

noncomputable section
namespace ProPGrothendieck.SO.FiniteOrbits₃
open AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.MarkedGraphOfGroups ProPGrothendieck.SO.M ProPGrothendieck.SO.C ProPGrothendieck.SO.U Multiplicative
open AbsoluteGrothendieck.ProcyclicUniformWeights (Cyc)
open ProPGrothendieck.MarkedSurfaceGroups (IsOpenCharacteristicSubgroup MarkedGroupWithDouble)
open ProPGrothendieck.SurfaceGroupOuterActions.C (IsZeroExtendedHom)
variable {p : ℕ} [Fact p.Prime] {Y : SurfaceActionWeightCriterion.ClosedProPSurfaceGroup p} {k : ℕ} {G : CuspidalGraphOfGroups Y.Q k 0} {W : Subgroup Y.Q}
theorem pairing_sum_sub_right {h} (a b : Fin h → Y.Q) (l m n : Y.Q → ℤ_[p]) : familySymplecticForm a b l (m - n) = familySymplecticForm a b n l - familySymplecticForm a b m l := by
  simp only [familySymplecticForm, Pi.sub_apply, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun _ _ => by ring
theorem isHom_sub₂ {m n : Y.Q → ℤ_[p]} (a : IsHom p W m) (b : IsHom p W n) : IsHom p W (m - n) := ⟨a.1.sub b.1, fun u i v j => by simp only [Pi.sub_apply, a.2 u i v j, b.2 u i v j]; ring⟩
variable {x g} (gd : G.Good p x g) (cr : IsOpenCharacteristicSubgroup W)
include gd cr
theorem orthogonal_conj_of_two_vertices {v w y z d} (a : y ∈ G.D v) (b : z ∈ G.D w) (n : w = v → ∀ s ∈ G.D v, d * s ∉ W) : PairingVanishesOn W y (d * z * d⁻¹) := fun i j => by
  obtain ⟨I, hI⟩ := exists_isIntersectionPairingFamily intersection_numbers_exist Y
  refine (pairing_zero_iff hI cr.1).2 ?_ i j
  have := normal_of_Cr cr
  have : MeasureValuedCocycles.Pf (Multiplicative ℤ_[p]) := {}
  obtain ⟨h, x, -, s, -⟩ := exists_surface_generators_dual_basis Y cr.1
  obtain ⟨e, he⟩ := pairing_dual_to_system_form hI cr.1 s
  have gl : ∀ {w' z' d'}, z' ∈ G.D w' → d' * z' * d'⁻¹ ∈ W → ∃ ρ : Y.Q → ℤ_[p], IsHom p W ρ ∧ (∀ c ∈ W ⊓ G.D v, (I W (d' * z' * d'⁻¹) - ρ) c = 0) ∧ ρ (d * z * d⁻¹) = 0 ∧
      ∀ m, IsHom p W m → (∀ c ∈ W ⊓ G.D v, m c = 0) → familySymplecticForm (fun i => ((x ∘ .inl) i).1) (fun i => ((x ∘ .inr) i).1) ρ m = 0 := fun a' b' => by
    have ho := u_ho hI cr.1 b'
    obtain ⟨ρ, r1, r2, r3, r4, r5⟩ := pairing_extension_by_one_eq_zero (A := Multiplicative ℤ_[p]) gd cr.1 proP_multiplicative_padicInt₃ v _ ho.1.continuousOn (fun g a h b => ho.2.2 g a.1 h b.1) fun c m _ _ => pairing_vertex_edge_eq_zero gd hI cr a' b' m.1
    exact ⟨ρ, ⟨r1.continuousOn, fun g a h _ => r2 g a h⟩, fun c m => sub_eq_zero.2 (r3 c m).symm, r4 w z b d j n, fun m t u => r5 toAdd m continuous_id (fun _ _ => rfl) t u _ _ _ s.2.1⟩
  obtain ⟨f, f1, f2, f3, f4⟩ := gl (d' := 1) a (by simpa)
  obtain ⟨m, m1, m2, -, m4⟩ := gl b j
  rw [one_mul, inv_one, mul_one] at f2
  have u1 := he _ i _ m1
  have u2 := he _ j _ f1
  have u3 := m4 _ (isHom_sub₂ (isHom_of_Ho_of_le (u_ho hI cr.1 i) le_rfl) f1) f2
  have u4 := f4 _ (isHom_sub₂ (isHom_of_Ho_of_le (u_ho hI cr.1 j) le_rfl) m1) m2
  rw [pairing_sum_sub_right] at u3 u4
  rw [pa_as _ _ m] at u4
  rw [(hI W cr.1).2.1, sub_eq_zero.1 (m2 y ⟨i, a⟩)]
  linear_combination -u1 - e * u3 - e * u4 - u2 + f3
theorem orthogonal_map_of_isVertexEmbedding {v} {M : MarkedGroupWithDouble p} {ι} (vt : IsVertexEmbedding G v M ι) (l : MarkedLevel M) (hW : W.comap ι = l.O.toSubgroup) {y z} (o : OrthogonalOnLevel l y z) : PairingVanishesOn W (ι y) (ι z) := fun i j => by
  classical
  obtain ⟨I, hI⟩ := exists_isIntersectionPairingFamily intersection_numbers_exist Y
  obtain ⟨J, hJ⟩ := exists_isIntersectionPairingFamily intersection_numbers_exist l.Y
  refine (pairing_zero_iff hI cr.1).2 ?_ i j
  obtain ⟨ci, ij, rg, cu⟩ := vt
  have := normal_of_Cr cr
  have : MeasureValuedCocycles.Pf l.Y.Q := {}
  have : CompactSpace l.O.toSubgroup := isCompact_iff_compactSpace.1 l.O.isClosed.isCompact
  have ij' : Function.Injective fun u : l.O.toSubgroup => ι u := ij.comp Subtype.val_injective
  have mm : ∀ u : l.O.toSubgroup, ι u ∈ W ⊓ G.D v := fun u => ⟨hW.ge u.2, rg.le ⟨_, rfl⟩⟩
  have sj : ∀ c ∈ W ⊓ G.D v, ∃ u : l.O.toSubgroup, ι u = c := fun c m => let ⟨u, t⟩ := rg.ge m.2; ⟨⟨u, hW.le (show ι u ∈ W from t ▸ m.1)⟩, t⟩
  have qe := ij'.extend_apply l.q 1
  obtain ⟨ρ, c, r0, r1, -, r3⟩ := pairing_extension_by_one_eq_zero gd cr.1 (proP_surfaceGroup l.Y) v (Function.extend (fun u : l.O.toSubgroup => ι u) l.q 1)
    (((((ci.comp continuous_subtype_val).isClosedEmbedding ij').isInducing.continuousOn_image_iff (g := Function.extend _ l.q 1) (s := .univ)).2 (l.con.congr fun u => (qe u).symm).continuousOn).mono fun c m => (sj c m).imp fun _ t => ⟨trivial, t⟩)
    (fun g a h b => by
      obtain ⟨g, rfl⟩ := sj g a
      obtain ⟨h, rfl⟩ := sj h b
      rw [qe, qe, ← map_mul, ← map_mul]
      exact qe (g * h)) fun c m e f t => by
      obtain ⟨u, rfl⟩ := sj c m
      obtain ⟨j, r, w⟩ := (cu u).2 ⟨e, f, t⟩
      exact (qe u).trans (l.ker.ge (Subgroup.mem_sInf.2 fun _ h => h.2.2.2 ⟨_, .inr ⟨j, r, rfl⟩, w⟩))
  replace r1 : ∀ u : l.O.toSubgroup, ρ (ι u) = l.q u := fun u => (r1 _ (mm u)).trans (qe u)
  obtain ⟨h, a, -, s, -⟩ := exists_surface_generators_dual_basis Y cr.1
  obtain ⟨g, x, L, t, B⟩ := exists_surface_generators_dual_basis l.Y (U := ⊤) isOpen_univ
  obtain ⟨e, he⟩ := pairing_dual_to_system_form hI cr.1 s
  obtain ⟨e', he'⟩ := pairing_dual_to_system_form hJ isOpen_univ t
  obtain ⟨δ, hδ⟩ := exists_familyForm_eq_mul_of_rel (SurfaceActionWeightCriterion.surfSys_of_sf t) (a := fun k => ρ ((a ∘ .inl) k)) (b := fun k => ρ ((a ∘ .inr) k)) (fun _ => trivial) (fun _ => trivial)
    ((map_surface_relator₅ (.mk' (fun w : W => ρ w) fun u v => r0 _ u.2 v) _ _).trans (by rw [s.2.1, map_one]))
  have pb : ∀ m : l.Y.Q → ℤ_[p], IsZeroExtendedHom ⊤ m → IsHom p W fun c => m (ρ c) := fun m o => ⟨(o.1.comp c).continuousOn, fun u i v _ => (congrArg m (r0 u i v)).trans (o.2.2 _ trivial _ trivial)⟩
  have key : ∀ w : l.O.toSubgroup, ∃ v, (∀ u : l.O.toSubgroup, J ⊤ v (l.q u) = I W (ι w) (ι u)) ∧ ∀ m, IsZeroExtendedHom ⊤ m → e' * m (l.q w) = e * δ * m v := fun w => by
    have ho := u_ho hI cr.1 (mm w).1
    let φ : l.O.toSubgroup →* Multiplicative ℤ_[p] := .mk' (fun u => ofAdd (I W (ι w) (ι u))) fun u v => (congrArg _ (map_mul ι u.1 v.1)).trans (ho.2.2 _ (mm u).1 _ (mm v).1)
    have cφ : Continuous φ := ho.1.comp (ci.comp continuous_subtype_val)
    obtain ⟨f, t1, f2⟩ := AbsoluteGrothendieck.CurveSurfaceGroup.as_lift l.q φ l.con l.sur cφ fun u o => ProPGrothendieck.ProSigmaSurfaceGroups.primeSetResidualKernel_le_ker_padic (.id _) continuous_id (klA (J := {1}) φ cφ (by
      rintro y ⟨_, rfl | ⟨j, r, rfl⟩, n⟩
      · rw [show y = 1 from Subtype.ext n]; exact φ.map_one
      obtain ⟨e, f, t⟩ := (cu y).1 ⟨j, r, n⟩
      simpa [φ] using pairing_vertex_edge_eq_zero (d := 1) gd hI cr (mm w).2 (by simpa using (mm w).1) (mm y).1 t) (l.ker.le o))
    obtain ⟨v, -, hv⟩ := ((hJ ⊤ isOpen_univ).1 fun v => (f v).toAdd).1 ⟨t1, by simp, by simp⟩
    replace f2 : ∀ u : l.O.toSubgroup, J ⊤ v (l.q u) = I W (ι w) (ι u) := fun u => (congrFun hv _).trans (congrArg toAdd (f2 u))
    have f1 := u_ho (U := ⊤) hJ isOpen_univ (y := v) trivial
    refine ⟨v, f2, fun m o => ?_⟩
    have u1 := he _ (mm w).1 _ (pb m o)
    have u2 := he' v trivial m (isHom_of_Ho_of_le o le_rfl)
    have u3 : familySymplecticForm _ _ (fun c => J ⊤ v (ρ c)) (fun c => m (ρ c)) = _ := hδ _ _ (isHom_of_Ho_of_le f1 le_rfl) (isHom_of_Ho_of_le o le_rfl)
    have u4 := r3 m _ o.1 (fun x y => o.2.2 x trivial y trivial) (isHom_sub₂ (isHom_of_Ho_of_le ho le_rfl) (pb _ f1)) (fun c n => by
      obtain ⟨u, rfl⟩ := sj c n
      simp only [Pi.sub_apply, r1, f2, sub_self]) _ _ _ s.2.1
    rw [pairing_sum_sub_right, u3, sub_eq_zero] at u4
    rw [← u4, r1] at u1
    linear_combination e' * u1 - e * δ * u2
  have d0 : (e * δ : ℤ_[p]) ≠ 0 := fun o => by
    let i : Fin g ⊕ Fin g := .inl ⟨0, by have := t.1; omega⟩
    obtain ⟨u, k⟩ := l.sur (x i)
    obtain ⟨v, -, j⟩ := key u
    have := j _ (B.1 i).1
    rw [o, zero_mul, k, show L i (x i) = 1 from ((B.1 i).2.2 i).trans (if_pos rfl), mul_one] at this
    exact e'.ne_zero this
  have an := (hJ ⊤ isOpen_univ).2.1
  obtain ⟨v, v1, v2⟩ := key ⟨y, hW.le i⟩
  have := v2 _ (u_ho (U := ⊤) hJ isOpen_univ (y := l.q ⟨z, hW.le j⟩) trivial)
  rw [an, (pairing_zero_iff (U := ⊤) hJ isOpen_univ).1 (o _ _ rfl rfl), neg_zero, mul_zero] at this
  rw [← v1 ⟨z, hW.le j⟩, an, (mul_eq_zero.1 this.symm).resolve_left d0, neg_zero]
omit gd cr in
theorem pairingAtVertex_of_levels (lv : ExistsDeepLevels₂) : PairingAtVertex := by
  refine fun p _ Y k G _ gd _ v => ⟨fun w n y a z b W cr g i => orthogonal_conj_of_two_vertices gd cr (pow_mem a i) (pow_mem b i) (absurd · n), fun M ι vt y z h => ?_⟩
  obtain ⟨-, N, hN⟩ := lv p M
  obtain ⟨U, o, e⟩ := (vt.1.isClosedEmbedding vt.2.1).isInducing.isOpen_iff.1 N.isOpen
  refine orthogonal_of_deep_levels o (ι.map_one ▸ e.ge N.one_mem') fun W c le g n => ?_
  obtain ⟨l, e⟩ := hN ⟨⟨W.comap ι, c.1.preimage vt.1⟩, (normal_of_Cr c).comap _⟩ fun u m => e.le (le m)
  rw [← map_pow, ← map_pow]
  by_cases d : ∀ q, g * ι q ∉ W
  · exact orthogonal_conj_of_two_vertices gd c (vt.2.2.1.le ⟨_, rfl⟩) (vt.2.2.1.le ⟨_, rfl⟩) fun _ s m => let ⟨q, t⟩ := vt.2.2.1.ge m; t ▸ d q
  obtain ⟨q, m⟩ := not_forall.1 d
  have := pz_conj_right (not_not.1 m) (orthogonal_map_of_isVertexEmbedding gd c vt l (by rw [e]) (h l q⁻¹ n))
  simpa only [map_mul, map_inv, mul_inv_rev, inv_inv, mul_assoc, mul_inv_cancel_left] using this
end ProPGrothendieck.SO.FiniteOrbits₃
