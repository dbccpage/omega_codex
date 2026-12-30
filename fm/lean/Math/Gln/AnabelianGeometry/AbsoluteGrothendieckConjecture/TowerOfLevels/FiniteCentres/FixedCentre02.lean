import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TowerOfLevels.Ramification.CentreExistence02
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TowerOfLevels.TowerPoints.Specialisations
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TowerOfLevels.LevelMatrices.Main

namespace AbsoluteGrothendieck.LevelTower.Fi
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SenOperatorDepthTwo.Top AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.L0
  AbsoluteGrothendieck.CrossedProductTowers Filter Topology Matrix
noncomputable section
variable {p : ℕ} [Fact p.Prime]

open AbsoluteGrothendieck.LevelTower.Rm AbsoluteGrothendieck.LevelTower.Tw AbsoluteGrothendieck.LevelTower.Nl

section Res
variable {K : Type} [Field K] [Algebra (Qb p) K] {O : Place (Qb p) K}

def isResidueAtPlace (O : Place (Qb p) K) (u : K) (c : Qb p) : Prop := O.1.valuation (u - algebraMap (Qb p) K c) < 1

theorem finiteCentre_res_le {u : K} {c : Qb p} (h : isResidueAtPlace O u c) : O.1.valuation u ≤ 1 := by
  have := O.1.valuation.map_add_le h.le ((O.1.valuation_le_one_iff _).2 (O.2.1 c))
  rwa [sub_add_cancel] at this

theorem finiteCentre_res_const (c : Qb p) : isResidueAtPlace O (algebraMap (Qb p) K c) c := by simp [isResidueAtPlace]

theorem finiteCentre_res_add {u u' : K} {c c' : Qb p} (h : isResidueAtPlace O u c) (h' : isResidueAtPlace O u' c') : isResidueAtPlace O (u + u') (c + c') := by
  have := O.1.valuation.map_add_lt h h'
  rwa [isResidueAtPlace, map_add, ← sub_add_sub_comm]

theorem finiteCentre_res_mul {u u' : K} {c c' : Qb p} (h : isResidueAtPlace O u c) (h' : isResidueAtPlace O u' c') : isResidueAtPlace O (u * u') (c * c') := by
  have e : u * u' - algebraMap (Qb p) K (c * c') =
      u * (u' - algebraMap (Qb p) K c') + algebraMap (Qb p) K c' * (u - algebraMap (Qb p) K c) := by
    rw [map_mul]
    ring
  rw [isResidueAtPlace, e]
  refine O.1.valuation.map_add_lt ?_ ?_ <;> rw [map_mul]
  · exact (mul_le_of_le_one_left' (finiteCentre_res_le h)).trans_lt h'
  · exact (mul_le_of_le_one_left' (finiteCentre_res_le (finiteCentre_res_const c'))).trans_lt h

theorem finiteCentre_res_uniq {u : K} {c c' : Qb p} (h : isResidueAtPlace O u c) (h' : isResidueAtPlace O u c') : c = c' := by
  have := O.1.valuation.map_sub_lt h' h
  rw [sub_sub_sub_cancel_left, ← map_sub, ramification_lt_one_iff, ← map_inv₀, map_eq_zero, sub_eq_zero] at this
  exact this.resolve_right fun h => h (O.2.1 _)

theorem finiteCentre_res_sum {ι : Type} (s : Finset ι) {u : ι → K} {c : ι → Qb p} (h : ∀ i, isResidueAtPlace O (u i) (c i)) :
    isResidueAtPlace O (∑ i ∈ s, u i) (∑ i ∈ s, c i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [isResidueAtPlace]
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact finiteCentre_res_add (h i) ih

theorem finiteCentre_res_aeval {ι : Type} {u : ι → K} {c : ι → Qb p} (h : ∀ i, isResidueAtPlace O (u i) (c i))
    (P : MvPolynomial ι (Qb p)) : isResidueAtPlace O (MvPolynomial.aeval u P) (MvPolynomial.aeval c P) := by
  induction P using MvPolynomial.induction_on with
  | C a => simpa using finiteCentre_res_const a
  | add P Q hP hQ => simpa using finiteCentre_res_add hP hQ
  | mul_X P i hP => simpa using finiteCentre_res_mul hP (h i)

theorem finiteCentre_res_act (γ : RingAut K) (hγ : ∀ c, γ (algebraMap (Qb p) K c) = algebraMap (Qb p) K c)
    (hO : ∀ z, z ∈ O.1 ↔ γ z ∈ O.1) {u : K} {c : Qb p} (h : isResidueAtPlace O u c) : isResidueAtPlace O (γ u) c := by
  rw [isResidueAtPlace, ramification_lt_one_iff] at h ⊢
  rwa [← hγ, ← map_sub, ← map_inv₀, ← hO, map_eq_zero]
end Res

variable {X : Ctx p} {A : Arith X} {Φ : Fam A} {a : Φ.J 0} {T : Pre0 A} {f : ∀ l, Φ.J l → T.KK}
  {τ : T.KK →+* Φ.C 0} {O : Place (Qb p) T.KK}

theorem specK_of_isResidueAtPlace (hτ : Φ.IsOverPadicAlgClosure τ) {n : ℕ} (u : Fin n → T.KK) (g : T.KK) {y : Fin n → Qb p}
    (h : ∀ j, isResidueAtPlace O (u j / g) (y j)) :
    IsSpecializationOverAlgClosure p (fun j => τ (u j)) fun j => algebraMap (Qb p) ℂ_[p] (y j) := fun k P hP h0 => by
  rw [show MvPolynomial.aeval (fun j => τ (u j)) P = τ (MvPolynomial.aeval u P) from
    (MvPolynomial.comp_aeval_apply u (⟨τ, hτ⟩ : T.KK →ₐ[Qb p] Φ.C 0) P).symm, map_eq_zero] at h0
  have h1 := finiteCentre_res_aeval h P
  rw [show (fun j => u j / g) = g⁻¹ • u from funext fun j => by simp [div_eq_inv_mul], tw_hom_smul hP, h0,
    mul_zero] at h1
  have h2 := finiteCentre_res_uniq h1 (by simpa using finiteCentre_res_const (O := O) 0)
  rw [show MvPolynomial.aeval (fun j => algebraMap (Qb p) ℂ_[p] (y j)) P =
    algebraMap (Qb p) ℂ_[p] (MvPolynomial.aeval y P) from
    (MvPolynomial.comp_aeval_apply y (Algebra.ofId (Qb p) ℂ_[p]) P).symm, h2, map_zero]

theorem tower_function_base_index (hT : Φ.GeneratedWithMatrixAction T f) (l : ℕ) (j : Φ.J 0) : f l (Φ.ι0 l j) = f 0 j := by
  induction l with
  | zero => rfl
  | succ l ih => exact (hT.2.2.1 l _).trans ih

theorem exists_centre_at_level₂ (hI : In p) (hyy : LimitPointProperties p) (hG : G0 X) (hT : Φ.GeneratedWithMatrixAction T f) (hτ : Φ.SendsGeneratorsToChain a T f τ)
    {y : Φ.J 0 → Qb p} {j0 : Φ.J 0} (h1 : y j0 = 1) (hy : ∀ j, isResidueAtPlace O (f 0 j / f 0 j0) (y j)) (l : ℕ) :
    ∃ y' : Φ.J l → Qb p, (∀ j, isResidueAtPlace O (f l j / f 0 j0) (y' j)) ∧ (∀ j, y' (Φ.ι0 l j) = y j) ∧
      Spec p (fun j => τ (f l j)) fun j => algebraMap (Qb p) ℂ_[p] (y' j) := by
  obtain ⟨-, htr, -, ⟨j2, hj2⟩, -, -, hnb⟩ := (hyy X A hG Φ a l).2 _ (hτ.2.2 l).1
  have hg : f 0 j0 ≠ 0 := fun h => by
    have := hy j0
    rw [h, h1, zero_div] at this
    exact one_ne_zero (finiteCentre_res_uniq this (by simpa using finiteCentre_res_const (O := O) 0))
  have hv : ∀ {z : T.KK}, z ≠ 0 → 0 < O.1.valuation z := fun h => zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 h)
  obtain ⟨j1, -, hj1⟩ := Finset.exists_max_image Finset.univ (fun j => O.1.valuation (f l j)) ⟨0, Finset.mem_univ _⟩
  have hle : O.1.valuation (f l j1) ≤ O.1.valuation (f 0 j0) := by
    by_contra hlt
    rw [not_le] at hlt
    have h0 : 0 < O.1.valuation (f l j1) := (hv hg).trans hlt
    have hm : ∀ j, f l j / f l j1 ∈ O.1 := fun j => by
      rw [← ValuationSubring.valuation_le_one_iff, map_div₀]
      exact div_le_one_of_le₀ (hj1 j (Finset.mem_univ j)) zero_le
    choose y' hy' using fun j => exists_const_valuation_sub_lt_one₆ hI T O (hm j)
    have := hnb _ (specK_of_isResidueAtPlace hτ.1 (f l) (f l j1) hy') fun j => by
      rw [finiteCentre_res_uniq (c' := 0) (hy' _) ?_, map_zero]
      have h3 := finiteCentre_res_le (hy j)
      rw [map_div₀, div_le_one₀ (hv hg)] at h3
      rw [isResidueAtPlace, map_zero, sub_zero, tower_function_base_index hT, map_div₀, div_lt_one₀ h0]
      exact h3.trans_lt hlt
    have h4 := congrFun this j1
    have h5 := hy' j1
    rw [div_self ((Valuation.ne_zero_iff _).1 h0.ne')] at h5
    rw [finiteCentre_res_uniq h5 (by simpa using finiteCentre_res_const (O := O) 1)] at h4
    simp at h4
  have hm : ∀ j, f l j / f 0 j0 ∈ O.1 := fun j => by
    rw [← ValuationSubring.valuation_le_one_iff, map_div₀]
    exact div_le_one_of_le₀ ((hj1 j (Finset.mem_univ j)).trans hle) zero_le
  choose y' hy' using fun j => exists_const_valuation_sub_lt_one₆ hI T O (hm j)
  refine ⟨y', hy', fun j => finiteCentre_res_uniq (hy' _) (by rw [tower_function_base_index hT]; exact hy j), ?_⟩
  have hnc : ∃ j k, ∀ c : ℂ_[p], τ (f l j) / τ (f l k) ≠ algebraMap ℂ_[p] (Φ.C 0) c := by
    refine ⟨Φ.ι0 l j2, Φ.ι0 l a, fun c hc => hj2 ((((Φ.z 0).G).memIffMemRangeEmbedding _).2 ⟨c, ?_⟩)⟩
    rw [show τ (f l (Φ.ι0 l a)) = 1 from (hτ.2.2 l).1.1, div_one] at hc
    exact hc.symm
  exact ((hI.gen (Φ.C 0) _ _ htr.le hnc).2.2 ℂ_[p] _).1.2 (specK_of_isResidueAtPlace hτ.1 (f l) _ hy')

theorem centre_fixed_by_matrix₂ (hI : In p) (hT : Φ.GeneratedWithMatrixAction T f) (hτ : Φ.IsOverPadicAlgClosure τ) (e : T.E) (he : (e : ArithSemidirectProduct₂ A).right = 1)
    (hO : ∀ z, z ∈ O.1 ↔ T.act e z ∈ O.1) (l : ℕ) (j0 : Φ.J 0) {y : Φ.J l → Qb p}
    (hy : ∀ j, isResidueAtPlace O (f l j / f 0 j0) (y j)) (i : Φ.J l) :
    ∑ j, Φ.N l e i j * algebraMap (Qb p) ℂ_[p] (y j) = algebraMap (Qb p) ℂ_[p] (y i) := by
  have hE := hT.2.1 e.2
  choose n hn using levelMatrix_entry_mem_range_algebraMap₃ Φ.toSc l hE
  have hc : ∀ c, T.act e (algebraMap (Qb p) T.KK c) = algebraMap (Qb p) T.KK c := fun c => by
    rw [T.semi, he]
    rfl
  have h0 : T.act e (f 0 j0) = f 0 j0 := τ.injective (by
    have := congrFun (hT.2.2.2.2.1 τ hτ e 0) j0
    rwa [show j0 = Φ.ι0 0 j0 from rfl, nv_apply_iota0₂ Φ.toSc 0 hE] at this)
  have h1 : ∑ j, algebraMap (Qb p) T.KK (n i j) * T.act e (f l j) = f l i := τ.injective (by
    rw [← congrFun (hT.2.2.2.2.1 τ hτ e l) i, map_sum]
    exact Finset.sum_congr rfl fun j _ => by rw [map_mul, hτ, ← hn]; rfl)
  have h2 := finiteCentre_res_sum Finset.univ fun j => finiteCentre_res_mul (finiteCentre_res_const (n i j)) (finiteCentre_res_act (T.act e) hc hO (hy j))
  simp only [map_div₀, h0, ← mul_div_assoc, ← Finset.sum_div, h1] at h2
  rw [finiteCentre_res_uniq (hy i) h2, map_sum]
  simp only [hn, map_mul]

end
end AbsoluteGrothendieck.LevelTower.Fi
