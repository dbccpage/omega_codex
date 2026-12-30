import Gln.ArtinConjecture.SolubleLayers.LinearMethod.PerfectoidPolydiscs.DeterminantResidueClass.TriangularMatrices.LowestCompactCohomology
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.PerfectoidPolydiscs.DeterminantResidueClass.Defs
noncomputable section
open Filter Topology Set MvPolynomial
namespace ArtinSoluble.L.BerkovichSpaces.DeterminantResidueClass.Tr
variable {p : ℕ} [Fact p.Prime] {R : Type} [CommRing R] [Algebra ℂ_[p] R] (a N : ℕ)

abbrev MatrixEntryIndex : Type := Fin a × Fin N × Fin N
def triangularEntryList : List (MatrixEntryIndex a N) := (Finset.univ.toList ×ˢ Finset.univ.toList : List (Fin N × Fin a)).map (fun i => (i.2, i.1, i.1)) ++
  (Finset.univ : Finset {i : MatrixEntryIndex a N // i.2.1 < i.2.2}).toList.map (·.1)
variable {a N}
abbrev Dg (i : MatrixEntryIndex a N) : Prop := i.2.1 = i.2.2

theorem mem_upperIndexList {i} : i ∈ triangularEntryList a N ↔ i.2.1 ≤ i.2.2 := by
  obtain ⟨b, i, j⟩ := i
  simp [triangularEntryList, le_iff_eq_or_lt]
theorem nodup_upperIndexList : (triangularEntryList a N).Nodup := by
  refine .append (((Finset.nodup_toList _).product (Finset.nodup_toList _)).map fun i j => by grind) ((Finset.nodup_toList _).map Subtype.val_injective) fun i h k => ?_
  obtain ⟨j, -, rfl⟩ := List.mem_map.1 h
  simp at k
theorem topClassDegree_upperIndexList : topClassDegree Dg (triangularEntryList a N) = Fintype.card (MatrixEntryIndex a N) := by
  have : (triangularEntryList a N).toFinset = ({i | i.2.1 ≤ i.2.2} : Finset (MatrixEntryIndex a N)) := by ext; simp [mem_upperIndexList]
  rw [topClassDegree, ← List.sum_toFinset _ nodup_upperIndexList, this, Finset.sum_filter]
  apply mul_right_cancel₀ two_ne_zero
  rw [mul_two]
  nth_rw 1 [← ((Equiv.refl (Fin a)).prodCongr (.prodComm (Fin N) (Fin N))).sum_comp]
  rw [← Finset.sum_add_distrib, Finset.sum_eq_card_nsmul (b := 2), nsmul_eq_mul]; rfl
  rintro ⟨b, i, j⟩ -
  simp [Dg]; grind

theorem om_upperIndexList (r) (z : MatrixEntryIndex a N → R) : om (p := p) Dg (triangularEntryList a N) r z =
    AlexanderSpanierDeRhamCochain.prod (fun k => AlexanderSpanierDeRhamCochain.prod fun b => AlexanderSpanierDeRhamCochain.radialCocycle r (z (b, k, k))) * AlexanderSpanierDeRhamCochain.prod fun i : {i : MatrixEntryIndex a N // i.2.1 < i.2.2} => AlexanderSpanierDeRhamCochain.top r (z i.1) := by
  rw [om, triangularEntryList, List.map_append, List.prod_append, List.map_map, List.map_map]
  refine congrArg₂ _ ?_ (congrArg _ (List.map_congr_left fun i _ => if_neg i.2.ne))
  rw [AlexanderSpanierDeRhamCochain.prod]
  induction (Finset.univ : Finset (Fin N)).toList with
  | nil => simp
  | cons k l ih => rw [List.product_cons, List.map_append, List.prod_append, ih]; simp [AlexanderSpanierDeRhamCochain.prod, Function.comp_def, Dg]

def mix (J : Matrix (Fin a) (Fin a) ℂ_[p]) : MvPolynomial (MatrixEntryIndex a N) ℂ_[p] →ₐ[ℂ_[p]] MvPolynomial (MatrixEntryIndex a N) ℂ_[p] :=
  aeval fun i => if Dg i then X i else ∑ b, J i.1 b • X (b, i.2)

theorem mix_inv {J J' : Matrix (Fin a) (Fin a) ℂ_[p]} (h : J * J' = 1) : (mix (N := N) J').comp (mix J) = .id _ _ := algHom_ext fun i => by
  by_cases e : i.2.1 = i.2.2
  · simp [mix, Dg, e]
  · simp only [mix, Dg, e, AlgHom.comp_apply, aeval_X, if_false, map_sum, map_smul, Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]; simp [← Finset.sum_smul, ← Matrix.mul_apply, h, Matrix.one_apply]

theorem mem_box {x} : x ∈ box (p := p) Dg (triangularEntryList a N) ↔ (∀ b i j, j < i → x (X (b, i, j)) = 0) ∧ ∀ b k, x (X (b, k, k)) ≠ 0 := by
  simp only [box, mem_setOf, mem_upperIndexList, Prod.forall, not_le, Dg, (x.nonneg _).lt_iff_ne']
  grind

theorem isProper_mix {J J' : Matrix (Fin a) (Fin a) ℂ_[p]} (h : J * J' = 1) : IsProper (mix J) (box Dg (triangularEntryList a N)) (box Dg (triangularEntryList a N)) := by
  have m (J : Matrix (Fin a) (Fin a) ℂ_[p]) : MapsTo (Pt.comap (mix J)) (box Dg (triangularEntryList a N)) (box Dg (triangularEntryList a N)) := fun x hx => by
    rw [mem_box] at hx ⊢
    refine ⟨fun b i j l => x.ev_eq_zero.1 ?_, by simpa [mix, Dg] using hx.2⟩
    simp [mix, Dg, l.ne', fun b => x.ev_eq_zero.2 (hx.1 b i j l)]
  refine isProper_inv (m J) (m J') ?_ ?_ <;> intro x _
  · rw [Pt.comap_comap, mix_inv (mul_eq_one_comm.1 h), Pt.comap_id]
  · rw [Pt.comap_comap, mix_inv h, Pt.comap_id]

variable {δ : ℝ} {κ : AlexanderSpanierDeRhamCochain p (MvPolynomial (MatrixEntryIndex a N) ℂ_[p])} (h : IsClass (blocks fun _ : Fin a => genericDet p N) δ κ)
include h
theorem closed_box : deRhamComplex.Closed (box Dg (triangularEntryList a N)) (Fintype.card (MatrixEntryIndex a N)) κ := by
  refine ⟨⟨h.cocycle.deg, fun x _ => h.cocycle.reg x trivial, _, ?_, ((isCompact_poly fun _ => 1).inter_right (isClosed_zeros (· ∉ triangularEntryList a N) X)).inter_right
    (isClosed_le (continuous_const (y := δ)) (Pt.continuous_val (blocks fun _ : Fin a => genericDet p N))), fun x hx => by_contra fun n => hx.2 ?_⟩, fun x _ => h.cocycle.closed x trivial⟩
  · rintro x ⟨⟨-, z⟩, d⟩
    replace z b i j (l : j < i) : x (X (b, i, j)) = 0 := z _ (mt mem_upperIndexList.1 l.not_ge)
    refine mem_box.2 ⟨z, fun b k e => (h.pos.trans_le d).ne' (x.ev_eq_zero.1 ?_)⟩
    rw [blocks, map_prod]
    refine Finset.prod_eq_zero (Finset.mem_univ b) ?_
    rw [AlgHom.map_det, AlgHom.map_det, Matrix.det_of_upperTriangular fun i j l => by simpa [x.ev_eq_zero] using z b i j l]
    exact Finset.prod_eq_zero (Finset.mem_univ k) (by simpa [x.ev_eq_zero] using e)
  · exact ⟨⟨fun i => not_lt.1 (mt (h.out x i) n), hx.1.1⟩, show δ ≤ _ from not_lt.1 (mt (h.near x) n)⟩

theorem exists_mix : ∃ c₀ : ℂ_[p], ∀ J : Matrix (Fin a) (Fin a) ℂ_[p], J.det ≠ 0 → ∃ c ≠ 0, ∃ A ⊆ box Dg (triangularEntryList a N), IsCompact A ∧
    Coh (box Dg (triangularEntryList a N)) A (Fintype.card (MatrixEntryIndex a N)) (AlexanderSpanierDeRhamCochain.map (mix J) κ) ((c * c₀) • om Dg (triangularEntryList a N) 1 X) := by
  have P (J : Matrix (Fin a) (Fin a) ℂ_[p]) (u : J.det ≠ 0) := isProper_mix (N := N) (J.mul_nonsing_inv u.isUnit)
  by_cases e : deRhamComplex.Exact (box Dg (triangularEntryList a N)) (Fintype.card (MatrixEntryIndex a N)) κ
  · exact ⟨0, fun J u => ⟨1, one_ne_zero, Coh.of_exact ((closed_box h).map (P J u)) (by simpa using e.map (P J u))⟩⟩
  refine ⟨1, fun J u => ?_⟩
  have cl := (closed_box h).map (P J u)
  obtain ⟨c, -, k⟩ := spans_box Dg nodup_upperIndexList _ topClassDegree_upperIndexList.ge _ cl
  refine ⟨c, fun z => e ?_, Coh.of_exact cl (by rwa [mul_one])⟩
  simpa [z, AlexanderSpanierDeRhamCochain.map_map, mix_inv (J.mul_nonsing_inv u.isUnit)] using k.map (isProper_mix (J.nonsing_inv_mul u.isUnit))
end ArtinSoluble.L.BerkovichSpaces.DeterminantResidueClass.Tr
