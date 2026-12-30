import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalDataProfiniteIntegers.IntermediateStatements
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalDataProfiniteIntegers.ProfinitePowers
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalCurves.PadicPowers
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProfiniteSurfaceGroup.Malnormality.Main

namespace AbsoluteGrothendieck.NodalCurveGraphOfGroups
open AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights.CuspGroups₂
open AbsoluteGrothendieck.ProfiniteSurfaceGroupLocal (cu)
noncomputable section
variable {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] [T2Space F]
  [TotallyDisconnectedSpace F]

def memSubgroupProduct (N H : Subgroup F) (f : F) : Prop := ∃ u ∈ N, ∃ d ∈ H, f = u * d

theorem memSubgroupProduct_mono {N N' H : Subgroup F} (h : N ≤ N') {f : F} (hf : memSubgroupProduct N H f) : memSubgroupProduct N' H f :=
  hf.imp fun _ a => ⟨h a.1, a.2⟩

theorem mem_of_forall_memSubgroupProduct {H : Subgroup F} (hH : IsClosed (H : Set F)) {f : F}
    (h : ∀ N : Subgroup F, N.Normal → IsOpen (N : Set F) → memSubgroupProduct N H f) : f ∈ H := by
  by_contra hf
  obtain ⟨N, hN⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one
    (U := (fun u : F => u⁻¹ * f) ⁻¹' (H : Set F)ᶜ)
    (hH.isOpen_compl.preimage (continuous_inv.mul continuous_const)) (by simpa using hf)
  obtain ⟨u, hu, d, hd, rfl⟩ := h N.toSubgroup N.isNormal' N.isOpen'
  exact hN hu (by simpa using hd)

theorem and_mem_of_forall_memSubgroupProduct {H : Subgroup F} (hH : IsClosed (H : Set F)) {f : F} {a : Prop}
    (h : ∀ N : Subgroup F, N.Normal → IsOpen (N : Set F) → a ∧ memSubgroupProduct N H f) : a ∧ f ∈ H :=
  ⟨(h ⊤ inferInstance isOpen_univ).1, mem_of_forall_memSubgroupProduct hH fun N h1 h2 => (h N h1 h2).2⟩

theorem or_mem_of_forall_memSubgroupProduct {H H' : Subgroup F} (hH : IsClosed (H : Set F)) (hH' : IsClosed (H' : Set F)) {f f' : F} {a a' : Prop}
    (h : ∀ N : Subgroup F, N.Normal → IsOpen (N : Set F) → a ∧ memSubgroupProduct N H f ∨ a' ∧ memSubgroupProduct N H' f') :
    a ∧ f ∈ H ∨ a' ∧ f' ∈ H' := by
  by_contra hn
  rw [not_or] at hn
  obtain ⟨N, hN⟩ := not_forall.1 fun x => hn.1 (and_mem_of_forall_memSubgroupProduct hH x)
  obtain ⟨N', hN'⟩ := not_forall.1 fun x => hn.2 (and_mem_of_forall_memSubgroupProduct hH' x)
  rw [Classical.not_imp, Classical.not_imp] at hN hN'
  have := hN.1
  have := hN'.1
  rcases h (N ⊓ N') inferInstance (hN.2.1.inter hN'.2.1) with x | x
  · exact hN.2.2 ⟨x.1, memSubgroupProduct_mono inf_le_left x.2⟩
  · exact hN'.2.2 ⟨x.1, memSubgroupProduct_mono inf_le_right x.2⟩

theorem pow_ne_one_of_proP_markSys {p : ℕ} [Fact p.Prime] {g n : ℕ} {α β : Fin g → F} {x : Fin n → F} (hP : ProP p F)
    (hM : MarkSys p α β x) {y : F} (hy : y ≠ 1) {a : ℕ} (ha : 0 < a) : y ^ a ≠ 1 := by
  intro h
  obtain ⟨e, -, he1, -, hi⟩ := (ProPTreeDecomposition.DoubleActionExtension.maximalProcyclicMalnormal_holds₂ p F g n α β x hP hM).2.2 y
  have : Multiplicative.ofAdd (1 : ℤ_[p]) ^ a = 1 := hi hy (by rw [map_pow, he1, h, map_one])
  rw [← ofAdd_nsmul, nsmul_one, ofAdd_eq_one, Nat.cast_eq_zero] at this
  omega

theorem conj_cusp_element_pow_mem {U H : Subgroup F} {t z z1 u1 f : F} {m : ℕ} (hz : z1 ∈ Cyc z) (e : 1 = u1 * t * z1)
    (h : f⁻¹ * z ^ m * f ∈ H) : f⁻¹ * (u1 * cu U t z ^ m * u1⁻¹) * f ∈ H := by
  set r := U.relIndex (Subgroup.zpowers (t * z * t⁻¹))
  have e1 : u1 = z1⁻¹ * t⁻¹ := by
    rw [← mul_inv_rev, eq_inv_iff_mul_eq_one, ← mul_assoc, ← e]
  have e2 : z1 * (z ^ m) ^ r = (z ^ m) ^ r * z1 := grp_cyc_comm hz (pow_mem (pow_mem (grp_self z) _) _)
  have e3 : cu U t z ^ m = t * (z ^ m) ^ r * t⁻¹ := by
    rw [cu, ← pow_mul, ← pow_mul, mul_comm m, conj_pow]
  have e4 : f⁻¹ * (u1 * cu U t z ^ m * u1⁻¹) * f = (f⁻¹ * z ^ m * f) ^ r := by
    have e5 := conj_pow (a := f⁻¹) (b := z ^ m) (i := r)
    rw [inv_inv] at e5
    rw [e5, e3, e1]
    calc _ = f⁻¹ * (z1⁻¹ * ((z ^ m) ^ r * z1)) * f := by group
      _ = _ := by rw [← e2]; group
  rw [e4]
  exact pow_mem h r

theorem exists_openNormal_invariant_of_locallyConstant₂ {I X : Type} [Finite I] (b : I → F → X) (hb : ∀ i : I, IsLocallyConstant (b i)) :
    ∃ N : Subgroup F, N.Normal ∧ IsOpen (N : Set F) ∧ ∀ u ∈ N, ∀ (i : I) (f : F), b i (u * f) = b i f := by
  have ho : ∀ i : I, IsOpen {q : F × F | b i (q.1 * q.2) = b i q.2} := fun i => by
    have hl : IsLocallyConstant fun q : F × F => (b i (q.1 * q.2), b i q.2) :=
      ((hb i).comp_continuous continuous_mul).prodMk ((hb i).comp_continuous continuous_snd)
    exact hl {a | a.1 = a.2}
  obtain ⟨u, v, hu, -, h1, h2, h3⟩ := generalized_tube_lemma (isCompact_singleton (x := (1 : F)))
    (isCompact_univ (X := F)) (isOpen_iInter_of_finite ho) (by
      rintro ⟨a, c⟩ ⟨ha, -⟩
      obtain rfl : a = 1 := ha
      exact Set.mem_iInter.2 fun i => by simp)
  obtain ⟨N, hN⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one hu (h1 rfl)
  exact ⟨N.toSubgroup, N.isNormal', N.isOpen', fun a ha i f =>
    Set.mem_iInter.1 (h3 (Set.mk_mem_prod (hN ha) (h2 trivial))) i⟩

end
end AbsoluteGrothendieck.NodalCurveGraphOfGroups
