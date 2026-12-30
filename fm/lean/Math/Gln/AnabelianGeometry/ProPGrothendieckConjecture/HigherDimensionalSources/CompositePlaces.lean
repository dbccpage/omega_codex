import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HigherDimensionalSources
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.ProSigmaSurfaceGroups.DiscreteValuationCase
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Part07.Part02
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CurveGroupHomomorphisms.Lifting

noncomputable section
namespace ProPGrothendieck.HigherDimensionalSources
open IntermediateField
def stV {Ω Ω0 : Type} [Field Ω] [Field Ω0] (V : ValuationSubring Ω) (r : V →+* Ω0) (W : ValuationSubring Ω0) (k : ∀ z : V, (z : Ω)⁻¹ ∉ V → r z = 0) :
    ValuationSubring Ω := .ofSubring ((W.toSubring.comap r).map V.subtype) fun x => by
  by_cases a : x ∈ V <;> by_cases b : x⁻¹ ∈ V
  · by_cases x0 : x = 0
    · exact .inl (x0 ▸ zero_mem _)
    refine (W.mem_or_inv_mem (r ⟨x, a⟩)).imp (fun h => ⟨_, h, rfl⟩) fun h => ⟨⟨_, b⟩, ?_, rfl⟩
    rwa [inv_eq_of_mul_eq_one_right (b := r ⟨_, b⟩) (by rw [← map_mul, ← map_one r]; exact congrArg r (Subtype.ext (mul_inv_cancel₀ x0)))] at h
  · exact .inl ⟨⟨x, a⟩, show r _ ∈ W from k ⟨x, a⟩ b ▸ zero_mem W, rfl⟩
  · exact .inr ⟨⟨_, b⟩, show r _ ∈ W from k ⟨_, b⟩ (by simpa using a) ▸ zero_mem W, rfl⟩
  · exact ((V.mem_or_inv_mem x).elim a b).elim

theorem st_of (sp : ExistsDivisorStayingPrime) (dc : DecompositionGroupSurjective) : ST := by
  classical
  rintro K k E _ _ _ _ _ _ _ _ π _ H n hH hZ ⟨Ω, _, _, _, L, _, A, e, φ, hA, hn, f1, rfl, f3, f4⟩
  have := hs_gal L
  obtain ⟨B, hB⟩ := hs_fin (f1.continuousAt (by rwa [map_one] : H ∈ nhds (φ 1)))
  obtain ⟨V, Ω0, _, _, r, L0, hR, v1, ⟨A0, v2⟩, v3, v4⟩ := sp K Ω L (A ∪ B) n ⟨A, hA.symm⟩ hn
  obtain ⟨_, _, D, q, e0, d1, d2, d3, d4, d5, d6⟩ := dc K Ω Ω0 L V r L0 hR
  obtain ⟨r1, r2, r3⟩ := hR
  have : CompactSpace D := isCompact_iff_compactSpace.1 d2.isCompact
  have rk : ∀ z : V, r z = 0 ↔ V.valuation z < 1 := fun z => by
    rw [← V.valuation_lt_one_iff, ← IsLocalRing.eq_maximalIdeal (RingHom.ker_isMaximal_of_surjective r r1), RingHom.mem_ker]
  have gk : ∀ s, φ s ∈ π.ker ↔ s ∈ Ge L := fun s => by
    rw [MonoidHom.mem_ker, hs_mem]
    refine ⟨fun h x hx => congrArg Subtype.val (e.injective ((f3 s ⟨x, mem_algebraicClosure_iff.2 hx⟩
      ⟨s x, mem_algebraicClosure_iff.2 (isAlgebraic_algEquiv_apply₂ s hx)⟩ rfl).trans (by rw [h]; rfl))), fun h => AlgEquiv.ext fun c => ?_⟩
    obtain ⟨c, rfl⟩ := e.surjective c
    exact (f3 s c c (h _ (mem_algebraicClosure_iff.1 c.2)).symm).symm
  have dec : ∀ g : Ω ≃ₐ[L] Ω, ∃ d ∈ D, d⁻¹ * g ∈ Ge L ∧ φ (d⁻¹ * g) ∈ H := fun g => by
    let N := L ⊔ algebraicClosure K Ω ⊔ adjoin K ((A ∪ B : Finset Ω) : Set Ω)
    have le : L ≤ N := le_sup_left.trans le_sup_left
    have := hs_alg le
    have := hs_gal N
    obtain ⟨u, hu⟩ := FinitelyGeneratedFields.exists_algEquiv_conj_valuationSubring_of_comap_eq₂ (F := N) V (V.comap (g : Ω →+* Ω)) (SetLike.ext fun z : N => (v4 (V.comap (g : Ω →+* Ω)) (fun y hy =>
      iff_of_eq (congrArg (· ∈ V) (g.commutes ⟨y, hy⟩))) z z.2).symm)
    let w : Ω ≃ₐ[L] Ω := hsU u fun z hz => u.commutes ⟨z, le hz⟩
    refine ⟨g * w, (d1 _).2 hu, ?_⟩
    rw [mul_inv_rev, inv_mul_cancel_right]
    exact ⟨(hs_mem _).2 fun x hx => u.symm.commutes ⟨x, (le_sup_right.trans le_sup_left : _ ≤ N) (mem_algebraicClosure_iff.2 hx)⟩,
      hB _ fun x hx => u.symm.commutes ⟨x, (le_sup_right : _ ≤ N) (subset_adjoin _ _ (Finset.mem_union_right _ hx))⟩⟩
  have z1 := hZ ((D ⊓ Ge L).map φ) (by rintro _ ⟨s, hs, rfl⟩; exact ⟨⟨s, rfl⟩, (gk s).2 hs.2⟩)
    ((d2.inter (FinitelyGeneratedFields.isClosed_geometricGroup L)).isCompact.image f1).isClosed (by
      rintro _ ⟨⟨g, rfl⟩, hg⟩
      obtain ⟨d, a, b, c⟩ := dec g
      exact ⟨_, ⟨d, ⟨a, by simpa using mul_mem ((gk g).1 hg) (inv_mem b)⟩, rfl⟩, by simpa using c⟩)
  have un : ∀ W : ValuationSubring Ω0, (∀ c, algebraMap K Ω0 c ∈ W) → (∀ z : V, (z : Ω) ∈ A → r z ∈ W) → ∀ s : D,
      (∀ x ∈ W, W.valuation (q s x - x) < 1) → φ s = 1 := fun W w1 w2 s hs => by
    refine f4 (stV V r W fun z h => (rk z).2 ((FinitelyGeneratedFields.valuation_lt_one_iff_eq_zero_or_inv_not_mem₁₂ V z).2 (.inr h))) (fun c => let ⟨a, b⟩ := r2 c; ⟨⟨_, a⟩, show r _ ∈ W from b ▸ w1 c, rfl⟩)
      (fun x hx => ⟨⟨x, v1 (Finset.mem_union_left _ hx)⟩, w2 _ hx, rfl⟩) s ?_
    rintro _ ⟨x, hx, rfl⟩
    have h1 := hs _ hx
    rw [← d5 s x ⟨_, ((d1 _).1 s.2 _).2 x.2⟩ rfl, ← map_sub, FinitelyGeneratedFields.valuation_lt_one_iff_eq_zero_or_inv_not_mem₁₂] at h1
    refine (FinitelyGeneratedFields.valuation_lt_one_iff_eq_zero_or_inv_not_mem₁₂ _ _).2 (or_iff_not_imp_left.2 fun h0 ⟨y, hy, e1⟩ => ?_)
    have e2 : r (⟨_, ((d1 _).1 s.2 _).2 x.2⟩ - x) * r y = 1 := by
      rw [← map_mul, ← map_one r]
      exact congrArg r (Subtype.ext ((congrArg (_ * ·) e1).trans (mul_inv_cancel₀ h0)))
    exact h1.elim (left_ne_zero_of_mul_eq_one e2) fun c => c (inv_eq_of_mul_eq_one_right e2 ▸ hy)
  obtain ⟨ψ, p1, p2⟩ := hs_via (MonoidHom.id _) q (φ.comp D.subtype) continuous_id d3 (f1.comp continuous_subtype_val) (fun s => d4 s)
    fun s hs => un ⊤ (fun _ => trivial) (fun _ _ => trivial) s fun x _ => by simp [show q s = 1 from hs]
  have p3 : ∀ s : D, ψ (q s) = φ s := fun s => p2 _ s rfl
  let A1 : Finset Ω0 := A0 ∪ A.attach.image fun x : A => r ⟨x, v1 (Finset.mem_union_left _ x.2)⟩
  refine ⟨Ω0, _, _, inferInstance, L0, inferInstance, A1, e0.trans e, ψ, le_antisymm (v2.ge.trans (adjoin.mono _ _ _ (by simp [A1])))
    (adjoin_le_iff.2 fun y hy => ?_), v3, p1, le_antisymm ?_ ?_, fun s x y h => ?_, fun W w1 w2 s hs => ?_⟩
  · rcases Finset.mem_union.1 hy with h | h
    · exact v2.le (subset_adjoin _ _ h)
    · obtain ⟨x, -, rfl⟩ := Finset.mem_image.1 h
      exact (r3 _).2 ⟨_, hA.ge (subset_adjoin _ _ x.2), rfl⟩
  · rintro _ ⟨s, rfl⟩
    obtain ⟨s, rfl⟩ := d4 s
    exact ⟨s, (p3 s).symm⟩
  · rintro _ ⟨g, rfl⟩
    obtain ⟨d, a, b, -⟩ := dec g
    obtain ⟨u, hu, e1⟩ := z1 ⟨⟨_, rfl⟩, (gk _).2 b⟩
    exact ⟨_, (p3 ⟨d * u, mul_mem a hu.1⟩).trans (by rw [map_mul, e1, ← map_mul, mul_inv_cancel_left])⟩
  · obtain ⟨s, rfl⟩ := d4 s
    obtain ⟨y', hy⟩ := e0.surjective ⟨s.1 (e0 x), mem_algebraicClosure_iff.2 (isAlgebraic_algEquiv_apply₂ _ (mem_algebraicClosure_iff.1 (e0 x).2))⟩
    obtain ⟨a, b⟩ := d6 x
    obtain ⟨a', b'⟩ := d6 y'
    obtain rfl : y = y' := Subtype.ext (by rw [h, ← b, ← b', d5 s ⟨_, a⟩ ⟨_, a'⟩ (congrArg Subtype.val hy)])
    rw [p3]
    exact f3 s _ _ (congrArg Subtype.val hy)
  · obtain ⟨s, rfl⟩ := d4 s
    exact (p3 s).trans (un W w1 (fun z hz => w2 (Finset.mem_union_right _ (Finset.mem_image.2 ⟨⟨z, hz⟩, Finset.mem_attach _ _, rfl⟩))) s hs)
end ProPGrothendieck.HigherDimensionalSources
