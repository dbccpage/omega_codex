import Gln.AnabelianGeometry.ProPGrothendieckConjecture.FreeGroupStatement
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.FreeQuotientExamples.CyclicCover

noncomputable section
namespace ProPGrothendieck
open IntermediateField
variable {p : ℕ} [Fact p.Prime] {K Ω Q : Type} [Field K] [CharZero K] [Field Ω] [Algebra K Ω] [IsAlgClosed Ω] {L : IntermediateField K Ω} {C} [Group Q] [TopologicalSpace Q] {h : Ge L →* Q}
  (cv : Cv L C) (q : IsStableUnramifiedProPQuotient L C p h)
include cv q
theorem extension_iff_geometric_extension {E : Type} [Group E] {j : Q →* E} {φ : (Ω ≃ₐ[L] Ω) →* E} (j2 : Function.Injective j) (f : Function.Surjective φ) (e2 : j.range.comap φ = Ge L) (e : ∀ s, j (h s) = φ s.1)
    {M : IntermediateField K Ω} (le : M ≤ L) (D) : (∃ i : (Ω ≃ₐ[M] Ω) →* E, Function.Surjective i ∧ j.range.comap i = Ge M ∧ i.ker = (MaxProPUnramifiedKernel M D p).map (Ge M).subtype ∧
      ∀ (s : Ω ≃ₐ[L] Ω) (t : Ω ≃ₐ[M] Ω), (∀ x, t x = s x) → i t = φ s) ↔ ∃ i : Ge M →* Q, i.ker = MaxProPUnramifiedKernel M D p ∧ ∀ (s : Ge L) (t : Ge M), (∀ y, t.1 y = s.1 y) → i t = h s := by
  refine ⟨fun ⟨i, _, b, c, d⟩ => (exists_geometricGroup_hom_of_comap_range_eq j2 b).imp fun i0 u => ⟨SetLike.ext fun x => by
    rw [← Subgroup.mem_map_iff_mem (Ge M).subtype_injective (K := MaxProPUnramifiedKernel M D p), ← c, MonoidHom.mem_ker, MonoidHom.mem_ker, Subgroup.subtype_apply, ← u, map_eq_one_iff j j2], fun s t o => j2 ((u t).trans ((d _ _ o).trans (e s).symm))⟩, fun ⟨i0, a, b⟩ => ?_⟩
  have : CharZero Ω := charZero_of_injective_algebraMap (algebraMap K Ω).injective
  have : IsAlgClosed (algebraicClosure K Ω) := IsAlgClosure.isAlgClosed K
  have l := exists_mul_inv_inclusion_mem_geometricGroup le (restrictionToConstantsOpenSurjective_holds K Ω L C cv).2.2.2.1
  obtain ⟨i, u1, u2⟩ := exists_monoidHom_glue_of_normal (Ge M) (Ge_normal₃ M) (galoisInclusionHom₂ le) (j.comp i0) φ l (fun s x o => (congrArg j (b ⟨s, (o ▸ x.2 : galoisInclusionHom₂ le s ∈ Ge M)⟩ x (DFunLike.congr_fun o))).trans (e _)) fun s x y o => by
    obtain ⟨z, w⟩ := q.2.1 (i0 x)
    have v := (Ge_normal₃ L).1 _ z.2 s
    obtain ⟨n, m, r⟩ := (normal_map_Nu M D p).1 _ ⟨_, a.le (i0.eq_iff.1 (w.symm.trans (b z ⟨galoisInclusionHom₂ le z, z.2⟩ fun _ => rfl).symm)), rfl⟩ (galoisInclusionHom₂ le s)
    have : y = ⟨galoisInclusionHom₂ le (s * z * s⁻¹), v⟩ * n := Subtype.ext (by rw [o, Subgroup.coe_mul, show n.1 = _ from r]; simp [mul_assoc])
    rw [this, MonoidHom.comp_apply, map_mul, b ⟨_, v⟩ ⟨galoisInclusionHom₂ le (s * z * s⁻¹), v⟩ fun _ => rfl]
    simp [show i0 n = 1 from a.ge m, ← w, e]
  have u3 : j.range.comap i = Ge M := le_antisymm (fun u m => by
    obtain ⟨s, o⟩ := l u
    have v : i (u * (galoisInclusionHom₂ le s)⁻¹) ∈ j.range := ⟨_, (u1 ⟨_, o⟩).symm⟩
    rw [map_mul, mul_mem_cancel_left (Subgroup.mem_comap.1 m), map_inv, inv_mem_iff, u2] at v
    exact (mul_mem_cancel_right (inv_mem (show galoisInclusionHom₂ le s ∈ Ge M from e2.le v))).1 o) fun u m => ⟨i0 ⟨u, m⟩, (u1 ⟨u, m⟩).symm⟩
  refine ⟨i, f.forall.2 fun s => ⟨_, u2 s⟩, u3, a ▸ le_antisymm (fun u m => ⟨⟨u, u3.le ⟨1, (map_one j).trans m.symm⟩⟩, (map_eq_one_iff j j2).1 ((u1 _).symm.trans m), rfl⟩) ?_,
    fun s t o => by rw [← u2, show t = galoisInclusionHom₂ le s from AlgEquiv.ext o]⟩
  rintro _ ⟨x, m, rfl⟩
  exact (u1 x).trans ((map_eq_one_iff j j2).2 m)
theorem exists_extension_of_free_quotient [IsTopologicalGroup Q] [T2Space Q] {T} (t : ForallFreeProPExtension T) {r : ℕ} {a : Fin r → Q} (p2 : p ≠ 2) (fe : IsFreeProPOn₃ p a) : ∃ (E : Type) (_ : Group E) (j : Q →* E) (φ : (Ω ≃ₐ[L] Ω) →* E),
    T p K Ω Q E L r j φ ∧ Function.Injective j ∧ Function.Surjective φ ∧ j.range.comap φ = Ge L ∧ ∀ s, j (h s) = φ s.1 := by
  have := cv.2.2.2.1
  have := compactSpace_Ge L
  obtain ⟨_, _, pp⟩ := compact_totallyDisconnected_proP_of_qt L q
  obtain ⟨E, _, _, _, _, φ, f1, f2, f3⟩ := mvQ q.2.2.2 ((isClosed_Ge L).isClosedEmbedding_subtypeVal.isClosedMap _ (isClosed_singleton.preimage q.1))
  obtain ⟨j, e⟩ : ∃ j : Q →* E, ∀ s, j (h s) = φ s.1 := ⟨h.liftOfSurjective q.2.1 ⟨φ.comp (Ge L).subtype, fun x m => f3.ge ⟨x, m, rfl⟩⟩, fun s => MonoidHom.liftOfRightInverse_comp_apply _ _ _ _ s⟩
  have j2 := (injective_iff_map_eq_one j).2 (q.2.1.forall.2 fun s o => (Subgroup.mem_map_iff_mem (K := h.ker) (Ge L).subtype_injective).1 (f3.le ((e s).symm.trans o)))
  have r : j.range = (Ge L).map φ := le_antisymm (by rintro _ ⟨x, rfl⟩; obtain ⟨s, rfl⟩ := q.2.1 x; exact ⟨s, s.2, (e s).symm⟩) (by rintro _ ⟨s, m, rfl⟩; exact ⟨_, e ⟨s, m⟩⟩)
  have e2 : j.range.comap φ = Ge L := by rw [r]; exact Subgroup.comap_map_eq_self (f3.le.trans (Subgroup.map_subtype_le _))
  have o := φ.range_eq_top.2 f2
  exact ⟨E, _, j, φ, t p K Ω Q E L C _ a j φ p2 cv fe (exists_index_openSubgroup_eq_pow_of_proP Fact.out pp) ((q.1.isClosedMap.isQuotientMap q.1 q.2.1).continuous_iff.2 ((f1.comp continuous_subtype_val).congr fun s => (e s).symm))
    j2 (by rw [r]; exact (Ge_normal₃ L).map φ f2) f1 (by rw [o, sup_top_eq]) e2 (by rw [o]; exact isOpen_univ) fun s m => f3.ge ⟨s, q.2.2.1 m, rfl⟩, j2, f2, e2, e⟩
end ProPGrothendieck
