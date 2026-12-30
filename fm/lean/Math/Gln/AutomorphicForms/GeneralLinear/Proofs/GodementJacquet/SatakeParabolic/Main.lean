import Gln.AutomorphicForms.GeneralLinear.Proofs.GodementJacquet.SatakeParabolic.TopCoset

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical

noncomputable section
namespace GeneralLinearForms.GodementJacquet.SatakeParabolic
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory
open GeneralLinearForms.Proofs₂.HeckeDoubleCosetCommutation

variable {k : Type} [Field k] [NumberField k] {v : Pl k} {i l : ℕ}

theorem q_gt (hsim : ConverseTheoremPreliminaries.St_sim) (v : Pl k) : 1 < q v := by
  obtain ⟨l, f, h⟩ := (hsim k).1
  obtain ⟨hp, hf, hq, -⟩ := h v
  rw [hq]
  exact one_lt_pow₀ (by exact_mod_cast hp.one_lt) hf.ne'

theorem count (hb : ConverseTheoremPreliminaries.St_base) (hiwa : SymmetricFunctions.LocalIwasawaDecomposition₃) (hbl : AllBlockMatrixIdentities) (hq : 1 < q v) {ϖ : (v.adicCompletion k)ˣ} (hϖ : Unif v ϖ) {a b j : ℕ}
    (ha : a ≤ i) (hb' : b ≤ l) (hj : a + b = j) (U : Finset (Fin (i + l)) → Finset (GL (Fin (i + l)) (v.adicCompletion k)))
    (hU : ∀ I, ∀ u ∈ U I, u ∈ KO v (i + l) ∧ Uni u)
    (hbij : Set.BijOn (fun x : Finset (Fin (i + l)) × GL (Fin (i + l)) (v.adicCompletion k) =>
      ((x.2 * dI ϖ x.1 : GL (Fin (i + l)) _) : _ ⧸ KO v (i + l))) {x | x.1.card = j ∧ x.2 ∈ U x.1} (O (KO v (i + l)) (blockScalarDiagonal j ϖ)))
    (hf : (O (KO v (i + l)) (blockScalarDiagonal j ϖ : GL (Fin (i + l)) (v.adicCompletion k))).Finite) :
    (hf.toFinset.filter fun h => Rel (KO v (i + l)) (NN (hbl (v.adicCompletion k) i l)) (KO v i) (KO v l) bl h
      ((dI ϖ (top i a) : GL (Fin i) _) : _ ⧸ KO v i) ((dI ϖ (top l b) : GL (Fin l) _) : _ ⧸ KO v l)).card = (U (I0 i l a b)).card := by
  have P := par (v := v) (i := i) (l := l) hb hbl
  have hmem : ∀ u ∈ U (I0 i l a b), ((I0 i l a b, u) : Finset (Fin (i + l)) × GL (Fin (i + l)) (v.adicCompletion k)) ∈
      {x : Finset (Fin (i + l)) × GL (Fin (i + l)) (v.adicCompletion k) | x.1.card = j ∧ x.2 ∈ U x.1} :=
    fun u hu => ⟨by rw [← hj]; exact card_I0 ha hb', hu⟩
  have hone : ∀ m : ℕ, Uni (1 : GL (Fin m) (v.adicCompletion k)) := fun m x y _ => by simp [Matrix.one_apply]
  have e : (hf.toFinset.filter fun h => Rel (KO v (i + l)) (NN (hbl (v.adicCompletion k) i l)) (KO v i) (KO v l) bl h
      ((dI ϖ (top i a) : GL (Fin i) _) : _ ⧸ KO v i) ((dI ϖ (top l b) : GL (Fin l) _) : _ ⧸ KO v l)) =
      (U (I0 i l a b)).image fun u => ((u * dI ϖ (I0 i l a b) : GL (Fin (i + l)) _) : _ ⧸ KO v (i + l)) := by
    ext h
    simp only [Finset.mem_filter, Set.Finite.mem_toFinset, Finset.mem_image]
    constructor
    · rintro ⟨hO, hR⟩
      obtain ⟨⟨I, u⟩, ⟨h1, h2⟩, rfl⟩ := hbij.surjOn hO
      dsimp only at hR h1 h2
      obtain ⟨u1, u2, hu1, hu2, -, -, hR'⟩ := cov hb hbl ϖ I (hU I u h2).2 (hU I u h2).1
      obtain ⟨e1, e2⟩ := rel_uniq P hR' hR
      have f1 : p1 I = top i a := eq_of_mul_dI_coset_eq_via_iwasawa hiwa hϖ hu1 (hone i) (by rw [one_mul]; exact e1)
      have f2 : p2 I = top l b := eq_of_mul_dI_coset_eq_via_iwasawa hiwa hϖ hu2 (hone l) (by rw [one_mul]; exact e2)
      have : I = I0 i l a b := parts_inj (by rw [f1, p1_I0 hb']) (by rw [f2, p2_I0])
      subst this
      exact ⟨u, h2, rfl⟩
    · rintro ⟨u, hu, rfl⟩
      have h3 := hbij.mapsTo (hmem u hu)
      dsimp only at h3
      refine ⟨h3, ?_⟩
      obtain ⟨u1, u2, hu1, hu2, k1, k2, hR'⟩ := cov hb hbl ϖ (I0 i l a b) (hU _ u hu).2 (hU _ u hu).1
      rwa [p1_I0 hb', p2_I0, conj_top hb hq hϖ a hu1 k1, conj_top hb hq hϖ b hu2 k2] at hR'
  rw [e, Finset.card_image_of_injOn]
  intro u hu u' hu' huu
  have := hbij.injOn (hmem u hu) (hmem u' hu') (by dsimp only at huu ⊢; exact huu)
  exact (Prod.ext_iff.1 this).2

theorem mem_ad {i l j : ℕ} {p : ℕ × ℕ} : p ∈ ad i l j ↔ p.1 ≤ i ∧ p.2 ≤ l ∧ p.1 + p.2 = j := by
  simp only [ad, Finset.mem_filter, Finset.mem_product, Finset.mem_range, Nat.lt_succ_iff, and_assoc]

theorem main : ConverseTheoremPreliminaries.St_base → SymmetricFunctions.LocalIwasawaDecomposition₃ → ConverseTheoremPreliminaries.St_sim → AllBlockMatrixIdentities → St_sat := by
  intro hb hiwa hsim hbl k _ _ v i l ϖ θ hϖ hθN hθK j hj
  have hq := q_gt hsim v
  have hq0 : 0 < q v := by linarith
  have hcos := GeneralLinearForms.Proofs₂.SymmetricHeckeCosets.main
  obtain ⟨U, hU, hbij⟩ := hcos k v (i + l) j ϖ hϖ hj
  have hf := fin_orb hcos v j ϖ hϖ hj
  set O1 : ℕ × ℕ → Finset (GL (Fin i) (v.adicCompletion k) ⧸ KO v i) := fun p =>
    if h : p.1 ≤ i then (fin_orb hcos v p.1 ϖ hϖ h).toFinset else ∅ with hO1
  set O2 : ℕ × ℕ → Finset (GL (Fin l) (v.adicCompletion k) ⧸ KO v l) := fun p =>
    if h : p.2 ≤ l then (fin_orb hcos v p.2 ϖ hϖ h).toFinset else ∅ with hO2
  have m1 : ∀ p ∈ ad i l j, ∀ α, α ∈ O1 p ↔ α ∈ O (KO v i) (blockScalarDiagonal p.1 ϖ) := fun p hp α => by
    simp only [hO1, dif_pos (mem_ad.1 hp).1, Set.Finite.mem_toFinset]
  have m2 : ∀ p ∈ ad i l j, ∀ β, β ∈ O2 p ↔ β ∈ O (KO v l) (blockScalarDiagonal p.2 ϖ) := fun p hp β => by
    simp only [hO2, dif_pos (mem_ad.1 hp).2.1, Set.Finite.mem_toFinset]
  have key := pure_main (par (v := v) (i := i) (l := l) hb hbl) hf (ad i l j) (fun p => blockScalarDiagonal p.1 ϖ) (fun p => blockScalarDiagonal p.2 ϖ) O1 O2 m1 m2
    (fun p hp p' hp' α β h1 h1' h2 h2' => Prod.ext
      (orb_card hiwa hϖ (mem_ad.1 hp).1 (mem_ad.1 hp').1 ((m1 p hp α).1 h1) ((m1 p' hp' α).1 h1'))
      (orb_card hiwa hϖ (mem_ad.1 hp).2.1 (mem_ad.1 hp').2.1 ((m2 p hp β).1 h2) ((m2 p' hp' β).1 h2')))
    (fun h hh => by
      obtain ⟨⟨I, u⟩, ⟨h1, h2⟩, rfl⟩ := hbij.surjOn hh
      obtain ⟨u1, u2, hu1, hu2, k1, k2, hR⟩ := cov hb hbl ϖ I ((hU I).2 u h2).2 ((hU I).2 u h2).1
      have hp : ((p1 I).card, (p2 I).card) ∈ ad i l j :=
        mem_ad.2 ⟨by simpa using (p1 I).card_le_univ, by simpa using (p2 I).card_le_univ, by rw [card_parts]; exact h1⟩
      refine ⟨_, hp, _, (m1 _ hp _).2 ?_, _, (m2 _ hp _).2 ?_, hR⟩
      · have := O_mul (KO v i) (mem_orb hq0 hϖ (p1 I)) k1 (KO v i).one_mem
        rwa [mul_one] at this
      · have := O_mul (KO v l) (mem_orb hq0 hϖ (p2 I)) k2 (KO v l).one_mem
        rwa [mul_one] at this)
    (fun p => (U (I0 i l p.1 p.2)).card)
    (fun p hp => by
      obtain ⟨ha, hb', hj'⟩ := mem_ad.1 hp
      refine ⟨_, (m1 p hp _).2 ?_, _, (m2 p hp _).2 ?_, count hb hiwa hbl hq hϖ ha hb' hj' U (fun I => (hU I).2) hbij hf⟩
      · have := mem_orb hq0 hϖ (top i p.1); rwa [card_top ha] at this
      · have := mem_orb hq0 hϖ (top l p.2); rwa [card_top hb'] at this)
    θ (by rintro _ ⟨x, rfl⟩ g; exact hθN x g) (fun g κ hκ => hθK κ hκ g)
  refine key.trans (Finset.sum_congr rfl fun p hp => ?_)
  obtain ⟨ha, hb', hj'⟩ := mem_ad.1 hp
  have hc : ((U (I0 i l p.1 p.2)).card : ℂ) = (q v : ℂ) ^ (p.1 * (l - p.2)) := by
    have := (hU (I0 i l p.1 p.2)).1
    rw [inv_I0 ha hb'] at this
    exact_mod_cast this
  rw [hc, finsum_mem_eq_finite_toFinset_sum _ (fin_orb hcos v p.1 ϖ hϖ ha)]
  simp only [hO1, hO2, dif_pos ha, dif_pos hb']
  congr 1
  refine Finset.sum_congr rfl fun α _ => ?_
  rw [finsum_mem_eq_finite_toFinset_sum _ (fin_orb hcos v p.2 ϖ hϖ hb')]

end GeneralLinearForms.GodementJacquet.SatakeParabolic
