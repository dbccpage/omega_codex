import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.AffineAction.HomologyQuotientStatements
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.AffineAction.Unipotent.Weights.Eigenforms
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.AffineAction.Unipotent.Weights.CharpolyRootBound

namespace ProPGrothendieck.SO.A.U
open Filter Topology
theorem quotientUnramifiedProP_of_measureValuedCocycles (rc : IR.SingleIrreducibleLayer.WeightedBaseCurveCase) (wl : RamifiedDeterminantPlace) : QuotientUnramifiedProP := by
  intro p hp K Ω E _ _ _ _ _ A _ _ _ _ ϖ D p2 pt td ov R nR cR h
  obtain ⟨B, _, _, _, u, -, rfl⟩ := CuspidalExtension.exists_profinite_quotient_ker_eq R nR cR
  have : ProPGrothendieck.MeasureValuedCocycles.Pf (B × B) := {}
  have : IsAlgClosed (algebraicClosure K Ω) := IsAlgClosure.isAlgClosed K
  have : CharZero (algebraicClosure K Ω) := charZero_of_injective_algebraMap (algebraMap K _).injective
  obtain ⟨Γ, e, a, b, c⟩ := exists_subgroup_powersBoundedDegree (p := p) u rc (k := algebraicClosure K Ω) (fun x o => ⟨⟨x, mem_algebraicClosure_iff.2 o⟩, rfl⟩) pt td ov fun d m => ⟨(h d m).1, fun O o => by
    obtain ⟨N, w⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one isOpen_interior (mem_interior_iff_mem_nhds.2 o)
    obtain ⟨k, v⟩ := (h d m).2 ⟨N.toOpenSubgroup.comap u.toMonoidHom u.continuous, N.isNormal'.comap _⟩ (u.toMonoidHom.ker_le_comap _)
    exact mem_atTop_sets.2 ⟨k, fun n l => Set.mem_preimage.2 (interior_subset (w (by rw [← pow_mul_pow_sub p l, pow_mul, ← map_pow]; exact pow_mem (show u _ ∈ N from v) _)))⟩⟩
  obtain ⟨s, ι, Q, q, w⟩ := eigenform_weight_ge_one u ov.2.2.2.1 ov.2.2.1 a b c rfl
  obtain ⟨φ, v⟩ := one_le_weight_of_mem_log_charpoly_roots p2 rfl s ι q
  replace v : ∀ n μ, IsOpenHomologyQuotient D u.toMonoidHom.ker n μ → ∀ z ∈ rt (μ s), 1 ≤ φ z := fun n μ ⟨⟨a, P, f, b, c, d⟩, t⟩ => v n μ a (t s) fun l α l0 cα o => by_contra fun y => l0 (LinearMap.ext_on c (by
    rintro _ ⟨x, m, rfl⟩
    exact by_contra fun z => y (w P (l ∘ f) α cα (l.continuous_of_finiteDimensional.comp_continuousOn b) (fun x m => ⟨fun x' m' => (congrArg l ((d x m).1 x' m')).trans (map_add ..),
      fun g => (congrArg l ((d x m).2.1 g)).trans (o g _), fun z => (congrArg l ((d x m).2.2 z)).trans (map_zero l)⟩) x m z)))
  exact ⟨⟨s, φ, v⟩, fun n μ P χ e m n0 cχ o => exists_general_element_weight_zero_or_one P p2 n μ (fun i => ⟨(m i).1.1.1, (m i).1.2, (m i).2⟩) rfl (fun i => v _ _ (m i).1) n0 cχ o fun e => wl p K Ω E A ϖ D p2 pt td ov n μ P e fun i =>
    ⟨(m i).1.1.imp_right fun ⟨P, f, a, b, c⟩ => ⟨P, f, a, b, fun d o => ⟨(c d o).1, (c d o).2.1, fun z => (c d o).2.2 ((h d o.1).1 z)⟩⟩, (m i).1.2, (m i).2⟩⟩
end ProPGrothendieck.SO.A.U
