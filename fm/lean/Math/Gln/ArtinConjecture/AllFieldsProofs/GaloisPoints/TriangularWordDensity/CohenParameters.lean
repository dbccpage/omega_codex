import Gln.ArtinConjecture.SolubleLayers.Algebra.CompleteLocalRings.CohenStructure
set_option autoImplicit false
set_option maxSynthPendingDepth 3
namespace ArtinAllFieldsProofs.YThin1
open IsLocalRing ArtinSoluble.CA

theorem exists_prime_dim_le {R : Type} [CommRing R] (J : Ideal R) (n : ℕ) (h : ringKrullDim (R ⧸ J) = n) :
    ∃ P : Ideal R, P.IsPrime ∧ J ≤ P ∧ (n : WithBot ℕ∞) ≤ ringKrullDim (R ⧸ P) := by
  rw [ringKrullDim_quotient] at h
  obtain ⟨l, hl⟩ := Order.le_krullDim_iff.1 h.ge
  refine ⟨(l.head).1.asIdeal, (l.head).1.isPrime, l.head.2, ?_⟩
  rw [ringKrullDim_quotient]
  refine Order.le_krullDim_iff.2 ⟨LTSeries.mk l.length
    (fun i => ⟨(l i).1, (l.head_le i : l.head ≤ l i)⟩) (fun i j hij => l.strictMono hij), hl⟩

theorem exists_dim {R : Type} [CommRing R] [IsNoetherianRing R] [IsLocalRing R] {I : Ideal R} (hI : I ≤ maximalIdeal R) :
    ∃ n : ℕ, ringKrullDim (R ⧸ I) = n :=
  let ⟨n, _, h, _⟩ := exists_system_of_parameters hI
  ⟨n, h⟩

variable (p : ℕ) [Fact p.Prime] {R : Type} [CommRing R] [IsNoetherianRing R] [IsLocalRing R] [IsDomain R]
  [IsAdicComplete (maximalIdeal R) R] [PerfectField (ResidueField R)] [CharP (ResidueField R) p]

theorem exists_cohen_param {ι : Type} [Fintype ι] (x : ι → R) (hx : ∀ i, x i ∈ maximalIdeal R)
    (hdim : ringKrullDim (R ⧸ (Ideal.span {(p : R)} ⊔ Ideal.span (Set.range x))) + Fintype.card ι
      ≤ ringKrullDim (R ⧸ Ideal.span {(p : R)})) :
    ∃ (V : Type) (_ : CommRing V) (_ : IsDomain V) (d : ℕ) (φ : MvPowerSeries (ι ⊕ Fin d) V →+* R),
      φ.Finite ∧ Function.Injective φ ∧ ∀ i, φ (.X (.inl i)) = x i := by
  obtain ⟨V, _, _, g, hV, hg, h0⟩ := exists_coeffRing p R
  have hp : (p : R) ∈ maximalIdeal R := (residue_eq_zero_iff _).1 (by rw [map_natCast, CharP.cast_eq_zero])
  have hle := (Ideal.span_singleton_le_iff_mem _).2 hp
  have hJ : Ideal.span {(p : R)} ⊔ Ideal.span (Set.range x) ≤ maximalIdeal R := sup_le hle (span_range_le.2 hx)
  obtain ⟨d, y, hd, hy, hr⟩ := exists_system_of_parameters hJ
  let z : ι ⊕ Fin d → R := Sum.elim x y
  have hz : ∀ i, z i ∈ maximalIdeal R := fun i => match i with
    | .inl i => hx i
    | .inr i => hy i
  have hd' : ((Fintype.card ι + d : ℕ) : WithBot ℕ∞) ≤ ringKrullDim (R ⧸ Ideal.span {(p : R)}) := by
    refine le_trans ?_ hdim
    rw [hd, Nat.cast_add, add_comm]
  obtain ⟨f, hX, hC⟩ : ∃ f : MvPowerSeries (ι ⊕ Fin d) V →+* R, (∀ i, f (.X i) = z i) ∧ ∀ v, f (.C v) = g v := by
    let _ := g.toAlgebra
    obtain ⟨f, hf⟩ := exists_eval (R := V) _ z hz
    exact ⟨f, hf, f.commutes⟩
  have hm := (maximalIdeal_mvPowerSeries (σ := ι ⊕ Fin d) (R := V)).trans (comap_constantCoeff _)
  have hs : Function.Surjective ((residue R).comp f) := hg.forall.2 fun v => ⟨.C v, by simp [hC]⟩
  have hf : f.Finite := by
    refine finite_of_radical (maximalIdeal _) f ?_ hs
    rw [hm, hV, Ideal.map_sup, map_span_range]
    simp only [Ideal.map_span, Set.image_singleton, map_natCast, hX]
    refine le_antisymm ((Ideal.IsPrime.radical_le_iff inferInstance).2 (sup_le hle (span_range_le.2 hz))) (hr.trans (Ideal.radical_mono ?_))
    rw [Set.Sum.elim_range, Ideal.span_union, sup_assoc]
  obtain ⟨m, v, hv, hdim'⟩ : ∃ (m : ℕ) (v : Fin m → V), maximalIdeal V = Ideal.span (Set.range v) ∧
      ((Fintype.card ι + d + m : ℕ) : WithBot ℕ∞) ≤ ringKrullDim R := by
    by_cases h : (p : R) = 0
    · exact ⟨0, ![], by simp [hV, h0 h], hd'.trans (ringKrullDim_quotient_le _)⟩
    · exact ⟨1, fun _ => p, by simp [hV], by
        rw [Nat.cast_succ]
        exact (add_le_add hd' le_rfl).trans (ringKrullDim_quotient_succ_le_of_nonZeroDivisor (mem_nonZeroDivisors_of_ne_zero h))⟩
  rw [hv, map_span_range, ← Ideal.span_union, ← Set.Sum.elim_range] at hm
  have hc : Fintype.card (Fin m ⊕ (ι ⊕ Fin d)) = Fintype.card ι + d + m := by simp; ring
  have hy' := span_range_le.1 hm.ge
  refine ⟨V, _, inferInstance, d, f, hf, (injective_iff_map_eq_zero f).2 fun a ha => by_contra fun h => ?_, fun i => hX _⟩
  have h1 := ringKrullDim_succ_le_of_surjective (Ideal.Quotient.mk (RingHom.ker f)) Ideal.Quotient.mk_surjective
    (mem_nonZeroDivisors_of_ne_zero h) (Ideal.Quotient.eq_zero_iff_mem.2 ha)
  have h2 := ringKrullDim_le_of_isIntegral f.kerLift (.tower_top (Ideal.Quotient.mk _) _ hf.to_isIntegral)
  have := ((add_le_add (hdim'.trans h2) le_rfl).trans h1).trans (dim_le_card hy' (hm.le.trans Ideal.le_radical))
  rw [hc] at this; norm_cast at this; omega

end ArtinAllFieldsProofs.YThin1
