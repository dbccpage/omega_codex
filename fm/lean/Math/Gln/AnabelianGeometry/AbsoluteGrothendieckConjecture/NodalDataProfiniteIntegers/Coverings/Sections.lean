import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalDataProfiniteIntegers.Coverings.InducedMapsUniqueness
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalDataProfiniteIntegers.Coverings.CuspElementsDoubleCosets

namespace AbsoluteGrothendieck.NodalCurveGraphOfGroups
open Topology Filter AbsoluteGrothendieck.ProcyclicUniformWeights
open AbsoluteGrothendieck.MarkedGraphOfGroups (GraphFlag CuspidalGraphOfGroups)
open AbsoluteGrothendieck.NodalDataConverse (NodalGraphShape Grd)
open AbsoluteGrothendieck.ProfiniteSurfaceGroupLocal.Malnormality (procyclic_le_of_isClosed₄ self_mem_procyclic)
noncomputable section
variable {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F] {k n k' n' : ℕ} {G : CuspidalGraphOfGroups F k n}
  {N : Subgroup F} [N.Normal] {S : NodalGraphShape k' n'} {A : Grd N S} {pv : Fin (S.r + 1) → Fin (G.r + 1)}
  {fv : Fin (S.r + 1) → F} {pb : GraphFlag k' n' → GraphFlag k n} {fb : GraphFlag k' n' → F}

theorem exists_sections_of_covering (hR : ∀ e : Fin k, G.t e * G.y (Sum.inl (e, false)) * (G.t e)⁻¹ * G.y (Sum.inl (e, true)) = 1)
    (hπ : IsLocallyConstant (QuotientGroup.mk' N)) (h : Cov G N S A pv fv pb fb) :
    ∃ X : coveringWithSections G (QuotientGroup.mk' N) (Fin (S.r + 1)) (Fin k'),
      (∀ u : Fin (S.r + 1), X.E u = (N.subtype.comp (A.D u).subtype).range) ∧ X.vt = S.vt ∧ X.vo = S.vo ∧
      (∀ e : Fin k', X.T e = A.t e) ∧ ∀ e : Fin k', ∀ τ ∈ X.L e, ∃ i : ℤ,
        τ = fb (Sum.inl (e, true)) * G.y (pb (Sum.inl (e, true))) ^ i := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
  choose pe p1 p2 p3 using h5
  have hN : ∀ u : F, QuotientGroup.mk' N u = 1 ↔ u ∈ N := fun u => QuotientGroup.eq_one_iff u
  have hs : ∀ (v : Fin (G.r + 1)) (x : F ⧸ N), ∃ (w : Fin (S.r + 1)) (ρ : F), pv w = v ∧
      QuotientGroup.mk' N ρ = x ∧ (fv w)⁻¹ * ρ ∈ G.D v := fun v x => by
    obtain ⟨f, rfl⟩ := QuotientGroup.mk'_surjective N x
    obtain ⟨w, ⟨w1, u, hu, d, hd, rfl⟩, -⟩ := h2 v f
    exact ⟨w, fv w * d, w1, by rw [mul_assoc, map_mul _ u, (hN u).2 hu, one_mul], by simpa using hd⟩
  choose w ρ s1 s2 s3 using hs
  have ht : ∀ e : Fin k', pv (S.vt e) = G.vt (pe e) := fun e => by rw [← (h3 _).1, p1]; rfl
  have ho : ∀ e : Fin k', pv (S.vo e) = G.vo (pe e) := fun e => by rw [← (h3 _).1, p2]; rfl
  refine ⟨{ pv := pv, fv := fv, E := fun u => (N.subtype.comp (A.D u).subtype).range, pe := pe, vt := S.vt, vo := S.vo
            T := fun e => A.t e, L := fun e => {τ | ∃ i : ℤ, τ = fb (Sum.inl (e, true)) * G.c (pe e) ^ i}
            w := w, ρ := ρ, hE := fun u g => ?_, hw := s1, hρ := s2, hi := s3, hu := fun u f hf => ?_
            ht := ht, ho := ho, hT := fun e => (hN _).2 (A.t e).2, l1 := ?_, l2 := ?_, l3 := ?_, l4 := ?_
            l5 := fun e => ⟨_, 0, rfl⟩ }, fun u => rfl, rfl, rfl, fun e => rfl, ?_⟩
  · constructor
    · rintro ⟨d, rfl⟩
      exact ⟨(hN _).2 d.1.2, (h1 u d.1).1 d.2⟩
    · rintro ⟨g1, g2⟩
      exact ⟨⟨⟨g, (hN g).1 g1⟩, (h1 u _).2 g2⟩, rfl⟩
  · refine (h2 (pv u) f).unique ⟨s1 _ _, f * (ρ (pv u) (QuotientGroup.mk' N f))⁻¹, (hN _).1 ?_, _, s3 (pv u) (QuotientGroup.mk' N f), by group⟩
      ⟨rfl, 1, one_mem _, _, hf, by group⟩
    rw [map_mul, map_inv, s2, mul_inv_cancel]
  · rintro e _ ⟨i, rfl⟩
    have a1 := (h3 (Sum.inl (e, true))).2.1
    have a2 := (h3 (Sum.inl (e, false))).2.1
    rw [ht] at a1
    rw [ho] at a2
    refine ⟨by rw [← mul_assoc]; exact mul_mem a1 (zpow_mem (G.hy _) i), ?_⟩
    have r : G.c (pe e) = G.t (pe e) * (G.y (Sum.inl (pe e, false)))⁻¹ * (G.t (pe e))⁻¹ := by
      rw [CuspidalGraphOfGroups.c, ← inv_eq_of_mul_eq_one_right (hR (pe e))]; group
    have r' : (fv (S.vo e))⁻¹ * ((A.t e : F)⁻¹ * (fb (Sum.inl (e, true)) * G.c (pe e) ^ i) * G.t (pe e)) =
        (fv (S.vo e))⁻¹ * fb (Sum.inl (e, false)) * (G.y (Sum.inl (pe e, false)))⁻¹ ^ i := by
      rw [r, conj_zpow, eq_mul_inv_of_mul_eq (p3 e).symm]
      simp [mul_assoc]
    rw [r']
    exact mul_mem a2 (zpow_mem (inv_mem (G.hy _)) i)
  · rintro e _ ⟨i, rfl⟩
    exact ⟨i - 1, by group⟩
  · intro e x
    obtain ⟨f, rfl⟩ := QuotientGroup.mk'_surjective N x
    obtain ⟨b, ⟨b1, u, hu, z, hz, rfl⟩, -⟩ := h4 (Sum.inl (e, true)) f
    obtain ⟨i, hi⟩ := exists_map_eq_map_zpow_of_mem_cyc _ hπ hz
    rcases b with ⟨e', _ | _⟩ | j
    · simp [p2] at b1
    · obtain rfl : pe e' = e := by simpa [p1] using b1
      exact ⟨e', rfl, _, ⟨i, rfl⟩, by rw [map_mul, map_mul, map_mul, (hN u).2 hu, one_mul, hi]; rfl⟩
    · obtain ⟨j', hj⟩ := h6 j
      simp [hj] at b1
  · rintro e e' he _ ⟨i, rfl⟩ _ ⟨i', rfl⟩ hx
    have := (h4 (Sum.inl (pe e, true)) (fb (Sum.inl (e, true)) * G.c (pe e) ^ i)).unique
      (y₁ := Sum.inl (e, true)) (y₂ := Sum.inl (e', true))
      ⟨p1 e, 1, one_mem _, _, zpow_mem (self_mem_procyclic _) i, by rw [one_mul]; rfl⟩
      ⟨by rw [p1, he], fb (Sum.inl (e, true)) * G.c (pe e) ^ i * (fb (Sum.inl (e', true)) * G.c (pe e') ^ i')⁻¹,
        (hN _).1 (by rw [map_mul, map_inv, hx, mul_inv_cancel]), G.c (pe e') ^ i', he ▸ zpow_mem (self_mem_procyclic _) i',
        by group⟩
    simpa using this
  · rintro e _ ⟨i, rfl⟩
    exact ⟨i, by rw [p1]; rfl⟩

end
end AbsoluteGrothendieck.NodalCurveGraphOfGroups
