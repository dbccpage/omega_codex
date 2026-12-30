import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasOne.SectionOne.Part03
import Gln.ForMathlib.Compatibility.MemLp
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasOne.SectionSeven.Part08
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.AbsoluteGenusZero.CyclotomicCharacter.Lemmas
import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.CorrespondenceLevels.IntegerMultiples
import Gln.AnabelianGeometry.Foundations.EllipticCurves.DualBases.PolynomialAction

noncomputable section
namespace ProPGrothendieck.ProPGrothendieckLemmas
open Module Function PadicSections.B PadicSections.G.SectionDatumSenTheory PadicSections.G.LocalCurveModels ProPGrothendieck.AbsoluteGenusZero.N ProPGrothendieck.AbsoluteGenusZero.N.Pf
open scoped Classical
section
variable {A : Type} [AddCommGroup A]
theorem natCast_zsmul_id_apply (d : ℕ) (Q : A) : ((d : ℤ) • AddMonoidHom.id A) Q = d • Q := by simp
theorem sum_single_mul_single_smul_hom {I : Type} [Fintype I] (G : I → I → A →+ A) (s t : I) : ∑ s', ∑ t', ((Pi.single s 1 : I → ℤ) s' * (Pi.single t 1 : I → ℤ) t') • G s' t' = G s t := by
  rw [Finset.sum_eq_single s (fun s' _ h => Finset.sum_eq_zero fun t' _ => by simp [Pi.single_eq_of_ne h]) (by simp),
    Finset.sum_eq_single t (fun t' _ h => by simp [Pi.single_eq_of_ne h]) (by simp)]
  simp
end
section
variable {l : ℕ} [Fact l.Prime] {k : FinitePadicSubfield l} {ρ : ℝ} {f r : ℕ} {R Ω κ F : Type} [NormedCommRing R] [Field Ω] [Field κ] [Field F] [Algebra Ω F] {P : PadicSections.G.LocalCurveModels.HeightTwoPeriodRing k ρ f R} {b : ConstantFieldWithResidueMap l Ω κ} {a : κ} {ε : ℤˣ}
  {E : El P b a ε} {S : Sv P r} {M : GaussModel b F} {τ : Au l → ConstantPreservingAut₃ Ω F} (X : ModelInDiscsAtInfinity M τ S.C)
theorem uc_sum_zsmul {I : Type} [Fintype I] (j : Fin M.n) (c : I → ℤ) (u : I → PtL a (M.Fb j)) (Js : I → CoverHom E S) (h : ∀ s, IsInducedByPoint X E j (u s) (Js s)) :
    IsInducedByPoint X E j (∑ s, c s • u s) (∑ s, c s • Js s) := by
  have key : ∀ T : Finset I, IsInducedByPoint X E j (∑ s ∈ T, c s • u s) (∑ s ∈ T, c s • Js s) := fun T => by
    induction T using Finset.induction_on with
    | empty => simpa using Uc_zero_zero hG3 hY0 hU0 hE2 X E j
    | insert s T hs ih =>
      rw [Finset.sum_insert hs, Finset.sum_insert hs]
      exact Uc_add₂ hG3 hY0 hU0 hE2 X E j (Uc_zsmul hG3 hY0 hU0 hE2 X E j (h s) (c s)) ih
  exact key _
theorem eq_zero_of_uc_of_not_nc (j : Fin M.n) {u : PtL a (M.Fb j)} {J : CoverHom E S} (h : IsInducedByPoint X E j u J) (hc : ¬ IsNonconstantPoint a u) : J = 0 := by
  obtain ⟨c, rfl⟩ : u ∈ Set.range (ct a) := by
    by_contra h'
    exact hc h'
  exact Uc_unique hG3 hY0 hU0 X E j h (Uc_ct_zero hG3 hY0 hU0 hE2 X E j c)
theorem eq_of_uc_of_not_nc_sub (j : Fin M.n) {u u' : PtL a (M.Fb j)} {J J' : CoverHom E S} (h : IsInducedByPoint X E j u J) (h' : IsInducedByPoint X E j u' J') (hc : ¬ IsNonconstantPoint a (u - u')) : J = J' := by
  refine sub_eq_zero.1 (eq_zero_of_uc_of_not_nc X j ?_ hc)
  rw [sub_eq_add_neg, sub_eq_add_neg]
  exact Uc_add₂ hG3 hY0 hU0 hE2 X E j h (Uc_neg hG3 hY0 hU0 hE2 X E j h')
theorem uc_pi_single (i : Fin M.n) {u : PtL a (M.Fb i)} {J : CoverHom E S} (h : IsInducedByPoint X E i u J) (j : Fin M.n) :
    IsInducedByPoint X E j ((Pi.single i u : ∀ i, PtL a (M.Fb i)) j) ((Pi.single i J : Fin M.n → CoverHom E S) j) := by
  rcases eq_or_ne j i with rfl | hj
  · rw [Pi.single_eq_same, Pi.single_eq_same]; exact h
  · rw [Pi.single_eq_of_ne hj, Pi.single_eq_of_ne hj]; exact Uc_zero_zero hG3 hY0 hU0 hE2 X E j
end
set_option maxSynthPendingDepth 3 in
set_option synthInstance.maxSize 512 in
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 200000 in
theorem latticesFilledClaim_of_pushPull (xb : PushPullClaim) : LatticesFilledClaim := by
  intro l _ Ω κ _ _ b a ε k Λ F _ _ M τ r S X I _ Φ p v hSr hBl hSk hLi
  obtain ⟨hOn, D, hD1, hD2, hD3⟩ := hSk
  obtain ⟨hLu, hX⟩ := xb l Ω κ b a ε k Λ F M τ r S X I Φ p v hOn hLi
  have hok : IsLegendreParameter a := Λ.E.ok.2.1.1
  have : IsAlgClosed κ := b.ok.1.2.1
  obtain ⟨nn, u4, u4', N4, hBl'⟩ := hBl
  obtain ⟨x4, y4, e4, J4, J4', h4a, h4b, -, h4d⟩ := hU4 l Λ.f r k Λ.ρ Λ.R Ω κ F Λ.B Λ.P b a ε Λ.E Λ.Y M τ S X nn u4 u4' N4 hBl'
  have hN4 : 0 < N4 := (hBl' (X.w 0).1).1.1
  have hli := (hG4 l Λ.f r k Λ.ρ Λ.R Ω κ F Λ.B Λ.P b a ε Λ.E Λ.Y).2.1
  have hLi2 := fun s => (hLi s).2
  choose Js hJs hJsum using hLi2
  have hJLa : ∀ s, Φ.J s ∈ AddSubgroup.closure {J | ∃ i u, IsInducedByPoint X Λ.E i u J} := fun s =>
    (hJsum s).symm ▸ sum_mem fun i _ => AddSubgroup.subset_closure ⟨i, _, hJs s i⟩
  obtain ⟨-, ⟨-, -, q01, ⟨m0, n0, hm, hn, q0, q1⟩, -⟩, hβI⟩ := Λ.Y.tt
  obtain ⟨r0, r1, r01⟩ := quaternion_relations_of_injective (K := ℚ_[l]) Λ.Y.β Λ.Y.be.1 Λ.Y.I Λ.Y.I' hβI m0 n0 q0 q1 q01
  have hGs : ∀ s t, FormOfMaps a M p v (Pi.single s 1) (Pi.single t 1) = (pu a (v s (p t))).comp (pl a (v t (p t))) := fun s t =>
    sum_single_mul_single_smul_hom (fun s t => (pu a (v s (p t))).comp (pl a (v t (p t)))) s t
  have hdeg : ∀ t, ∃ d : ℕ, 0 < d ∧ ∀ Q, pl a (v t (p t)) Q ∈ PadicSections.G.LocalCurveModels.P0 κ (M.Fb (p t)) ∧ pu a (v t (p t)) (pl a (v t (p t)) Q) = d • Q := fun t =>
    (hE3 κ (M.Fb (p t)) a (M.rd (p t)).1 hok (v t (p t)) (hOn t).1).2.2.1
  have g1 : ∀ t t', p t ≠ p t' → FormOfMaps a M p v (Pi.single t 1) (Pi.single t' 1) = 0 := fun t t' h => by
    obtain ⟨c, hc⟩ := (hOn t).2
    obtain ⟨d, -, hd⟩ := hdeg t'
    refine (hGs t t').trans (AddMonoidHom.ext fun Q => ?_)
    exact (hE2 κ (M.Fb (p t')) a (M.rd (p t')).1 hok (v t (p t'))).2.2.1 (fun h' => h' ⟨c, (hc _ h.symm).symm⟩) _ (hd Q).1
  have g2 : ∀ t, ∃ d : ℕ, 0 < d ∧ FormOfMaps a M p v (Pi.single t 1) (Pi.single t 1) = (d : ℤ) • AddMonoidHom.id (Pt a) := fun t => by
    obtain ⟨d, hd0, hd⟩ := hdeg t
    exact ⟨d, hd0, (hGs t t).trans (AddMonoidHom.ext fun Q => (hd Q).2.trans (natCast_zsmul_id_apply d Q).symm)⟩
  have hspan : ∀ j ∈ {J | ∃ i u, IsInducedByPoint X Λ.E i u J}, ∃ N : ℤ, N ≠ 0 ∧ ∃ n : I → ℤ, support n ⊆ D ∧ ∑ s, n s • Φ.J s = N • j := by
    rintro j ⟨i, u, hu⟩
    obtain ⟨N, hN, n, hn, hc⟩ := hD1 i u
    exact ⟨N, hN, n, hn, (sum_zsmul_sum_comm Φ.J Js hJsum n).trans ((Finset.sum_congr rfl fun j _ => eq_of_uc_of_not_nc_sub X j (uc_sum_zsmul X j n (fun s => v s j) (fun s => Js s j) fun s => hJs s j)
      (Uc_zsmul hG3 hY0 hU0 hE2 X Λ.E j (uc_pi_single X i hu j) N) (hc j)).trans (sum_zsmul_pi_single N i _))⟩
  have hD3g : (∃ (m : ℕ) (n : Fin m → I → ℤ), (∀ s, support (n s) ⊆ D) ∧ n ≠ 0 ∧ ∑ s, FormOfMaps a M p v (n s) (n s) = 0) →
      ∃ (m : ℕ) (n : Fin m → I → ℤ), ((∀ s, support (n s) ⊆ D) ∧ n ≠ 0 ∧ ∑ s, FormOfMaps a M p v (n s) (n s) = 0) ∧
        ∀ s, ∃ c : Fin M.n → CoverHom Λ.E S, ∑ i, n s i • Φ.J i = ∑ j, c j ∧ ∀ j, c j = 0 ∨ ∃ t, ∃ N : ℤ, N ≠ 0 ∧ p t = j ∧ Φ.J t = N • c j := fun hex => by
    obtain ⟨m', n', hQ', hN'⟩ := hD3 (fun m n => (∀ s, support (n s) ⊆ D) ∧ n ≠ 0 ∧ ∑ s, FormOfMaps a M p v (n s) (n s) = 0) (fun _ _ => Iff.rfl) hex
    refine ⟨m', n', hQ', fun s => ⟨fun j => ∑ t, n' s t • Js t j, sum_zsmul_sum_comm Φ.J Js hJsum (n' s), fun j => ?_⟩⟩
    have hu := uc_sum_zsmul X j (n' s) (fun t => v t j) (fun t => Js t j) fun t => hJs t j
    by_cases hnc : IsNonconstantPoint a (∑ t, n' s t • v t j)
    · obtain ⟨t, N, hN, hp, hc⟩ := hN' s j hnc
      refine Or.inr ⟨t, N, hN, hp, ?_⟩
      subst hp
      obtain ⟨c, hc'⟩ := (hOn t).2
      exact (eq_single_term_of_sum_of_others_eq_zero Φ.J Js hJsum t (p t) fun j' hj' => eq_zero_of_uc_of_not_nc X j' (hJs t j') fun h' => h' ⟨c, (hc' j' hj').symm⟩).trans
        (eq_of_uc_of_not_nc_sub X _ (hJs t _) (Uc_zsmul hG3 hY0 hU0 hE2 X Λ.E _ hu N) hc)
    · exact Or.inl (eq_zero_of_uc_of_not_nc X j hu hnc)
  have key := latticesFilled_main_aux (K := ℚ_[l]) (Λ.Y.I 0) (Λ.Y.I 1) m0 n0 hm hn r0 r1 r01 hli {J | ∃ i u, IsInducedByPoint X Λ.E i u J} (RationalPullbacks Λ.Y X) Φ.J Φ.J' p D (FormOfMaps a M p v) hX
    hJLa hLu (fun j hj => ⟨(h4d j hj).2.1 0, (h4d j hj).2.1 1⟩) (fun j' hj' j hj => hj'.2 j hj)
    (((ε : ℤ) * l) ^ Λ.f) S.V.π (fun j' hj' z => (hj'.1 z).trans ((congrArg j' (frobenius_eq_pow_smul hC3 hG4 Λ.E Λ.Y z)).trans (map_zsmul j' _ z)))
    J4 J4' N4 hN4 h4b (fun s => AddSubgroup.subset_closure ⟨s.1, _, (h4a s).2.2.1⟩) g1 g2 hspan hD2 hD3g
  exact ⟨hSr, ⟨nn, u4, u4', N4, hBl'⟩, fun i => ⟨hJLa i, hLu i, key.1 i⟩, key.2.1, key.2.2.1, key.2.2.2⟩
end ProPGrothendieck.ProPGrothendieckLemmas
