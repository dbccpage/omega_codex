import Gln.ArtinConjecture.AllFieldsProofs.AutomorphicForms.SquareIntegrableDecay.ConstantTermStatements
set_option autoImplicit false
open NumberField Matrix
open AdelicSymplecticBasics (Pl)
open AutomorphicComparison (GLv)
noncomputable section

namespace ArtinAllFieldsLemmas.EigenformCuspidalDatum

theorem re_eq {K : Type} [Field K] [NumberField K] {m : ℕ} (hm : 0 < m) (ρ : AutomorphicRepresentationsGL.Cusp K (Fin m))
    (h0 : AutomorphicRepresentationsGL.Cen ρ.1 0) (z x : ℂ) (hU : ((ρ.twAbs z).twAbs x).Unitary) : z.re + x.re = 0 := by
  obtain ⟨s, hs, hc⟩ := hU
  have : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  have e := AutomorphicRepresentationsGL.Cusp.cen_unique _ hc ((ρ.twAbs z).cen_twAbs x (ρ.cen_twAbs z h0))
  rw [e] at hs
  simp only [zero_add, Fintype.card_fin, Complex.add_re, Complex.mul_re, Complex.natCast_re, Complex.natCast_im,
    zero_mul, mul_zero, sub_zero] at hs
  have h1 : (m : ℝ) * (AutomorphicRepresentationsGL.dK K) * (z.re + x.re) = 0 := by
    rw [← hs]
    ring
  rcases mul_eq_zero.1 h1 with h2 | h2
  · rcases mul_eq_zero.1 h2 with h3 | h3
    · exact absurd (Nat.cast_eq_zero.1 h3) hm.ne'
    · exact absurd (Nat.cast_eq_zero.1 h3) (AutomorphicRepresentationsGL.dK_pos (K := K)).ne'
  · exact h2

end ArtinAllFieldsLemmas.EigenformCuspidalDatum

namespace ArtinAllFieldsProofs.P3_11
open TwistedTraceFormula.S

theorem eigToDatBOf_holds : ArtinAllFieldsProofs.P3_11.EigToDatBOf := by
  unfold ArtinAllFieldsProofs.P3_11.EigToDatBOf
  intro h1 h2 h3 h4 h5 h6 t1 t2 t3 K _ n J V F lam c d hn hJ hV hF hum hd hA hH hdec
  obtain ⟨β, hβ2, hβc, hβf⟩ := TwistedTraceFormula.S.ProjectionCommutation.exists_max F (h1 K n J F lam hn hJ hF hum hA)
  obtain ⟨l, ρ, z, R, Φ, hl, hI, hT, hB, hΦd, hψ, hne⟩ :=
    h2 K n J V F lam c β d hn hJ hV hF hum hd hA hH hβ2 hβc hβf hdec
  subst hl
  let B : AutomorphicTensorProduct.Isob K := Finset.univ.val.map fun i => AutomorphicTensorProduct.cf ((ρ i).twAbs (z i)) (TwistedTraceFormula.S.ProjectionCommutation.m_pos l i)
  have memB : ∀ π ∈ B, ∃ i, π = AutomorphicTensorProduct.cf ((ρ i).twAbs (z i)) (TwistedTraceFormula.S.ProjectionCommutation.m_pos l i) := by
    intro π hπ
    obtain ⟨i, -, rfl⟩ := Multiset.mem_map.1 hπ
    exact ⟨i, rfl⟩
  have kinv : ∀ v, J v = SymplecticTransfer.IntegralGLSubgroup v (Fin n) → ∀ h : GL (Fin n) (AutomorphicRepresentationsGL.FiniteAdeles₄ K),
      GeneralLinearGroup.map (AutomorphicRepresentationsGL.ev v) h ∈ SymplecticTransfer.IntegralGLSubgroup v (Fin n) →
      (∀ u, u ≠ v → GeneralLinearGroup.map (AutomorphicRepresentationsGL.ev u) h = 1) → ∀ a, Φ (a * ((1, h) : AutomorphicRepresentationsGL.GA K (Fin n))) = Φ a := by
    intro v hv h hk h1 a
    refine hT.jinv h (fun u => ?_) a
    by_cases hu : u = v
    · subst hu; rw [hv]; exact hk
    · rw [h1 u hu]; exact one_mem _
  have sph : ∀ v, J v = SymplecticTransfer.IntegralGLSubgroup v (Fin n) → AutomorphicTensorProduct.SphI B v := by
    intro v hv π hπ
    obtain ⟨i, rfl⟩ := memB π hπ
    exact AutomorphicTensorProduct.Sl.sph_abs (z i) (h3 K n l ρ z R Φ v hI (kinv v hv) i)
  refine ⟨B, ?_, ?_, ?_, ?_, sph, ?_, ?_⟩
  · simpa [B] using hβ2
  · simp only [AutomorphicTensorProduct.rank, B, Multiset.map_map, Function.comp_def]
    rw [← Finset.sum_eq_multiset_sum]
    exact TwistedTraceFormula.S.ProjectionCommutation.sum_m l
  · intro τ
    rw [← h5 K n l ρ z R Φ τ (lam τ) hI hB hT.finiteDimensionalCompactTranslates hT.smR hT.smC (fun ℓ => hT.arch τ ℓ)]
    simp only [B, Multiset.bind_map]
    exact Multiset.bind_congr fun i _ => t1 K _ (ρ i) (z i) τ (TwistedTraceFormula.S.ProjectionCommutation.m_pos l i)
  · intro v hv
    refine ⟨sph v (hV v hv), fun k hk => ?_⟩
    rw [h4 K n l ρ z R Φ v (c v) hI (kinv v (hV v hv)) (fun k hk ℓ a => hT.hk ℓ v hv k hk a) k hk]
    congr 1
    simp only [AutomorphicTensorProduct.satI, B, Multiset.bind_map]
    exact Multiset.bind_congr fun i _ =>
      (t2 K _ (ρ i) (z i) v (TwistedTraceFormula.S.ProjectionCommutation.m_pos l i) (h3 K n l ρ z R Φ v hI (kinv v (hV v hv)) i)).symm
  · intro e he π hπ
    obtain ⟨i, rfl⟩ := memB π hπ
    exact t3 K _ (ρ i) (z i) e d
      (h6 K n l ρ z R Φ e d hI hT.finiteDimensionalCompactTranslates hΦd hψ (fun h hh a => hT.jinv h (fun v => he v (hh v)) a) i)
  · rintro ⟨x, hx⟩
    refine hne fun i j => ?_
    have key : ∀ i, (z i).re + x = 0 := fun i => by
      have h := ArtinAllFieldsLemmas.EigenformCuspidalDatum.re_eq (TwistedTraceFormula.S.ProjectionCommutation.m_pos l i) (ρ i) (R.cen i) (z i) (x : ℂ)
        (hx _ (Multiset.mem_map.2 ⟨i, Finset.mem_univ i, rfl⟩))
      simpa using h
    linarith [key i, key j]

end ArtinAllFieldsProofs.P3_11
