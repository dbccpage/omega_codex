import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.Descent.GeometricSubgroup
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.AdditiveRelation.InfiniteConstants
import Gln.AnabelianGeometry.Foundations.Valuations.DecompositionGroups.Closed
noncomputable section
open Classical
namespace PadicSections.G.FunctionFieldLanglands.GeometricTransitivity
open HE AutomorphismDegreeMod ResiduePowerAction InertiaFrobeniusResidue
variable {ka K : Type} [Field ka] [Field K] [Algebra ka K] {C : CoordinateChart K} [hp : Fact C.p.Prime] [CharP K C.p]
theorem val {j : ℕ} (hj : 1 ≤ j) {z : ClosureCoordinateTuple C} (hz : ∀ i, z i ^ C.p ^ j = z i) (hk : ∀ c : ka, algebraMap ka (Cl K) c ^ C.p ^ j = algebraMap ka _ c)
    {b : K} (hb : b ∈ Algebra.adjoin ka (Set.range C.t)) : ∃ c : Cl K, c ^ C.p ^ j = c ∧ ∀ s, ValuationLiesOverPoint C s z → s.valuation (algebraMap K _ b - c) < 1 := by
  have := charP_cl (K := K) C.p
  induction hb using Algebra.adjoin_induction with
  | mem x hx => obtain ⟨i, rfl⟩ := hx; exact ⟨_, hz i, fun s hs => (hs.2 i).2⟩
  | algebraMap c => exact ⟨_, hk c, fun s _ => by simp [← IsScalarTower.algebraMap_apply]⟩
  | add x y _ _ a b =>
    obtain ⟨c, c1, c2⟩ := a
    obtain ⟨d, d1, d2⟩ := b
    exact ⟨c + d, by rw [add_pow_char_pow, c1, d1], fun s hs => by rw [map_add, add_sub_add_comm]; exact Valuation.map_add_lt _ (c2 s hs) (d2 s hs)⟩
  | mul x y _ _ a b =>
    obtain ⟨c, c1, c2⟩ := a
    obtain ⟨d, d1, d2⟩ := b
    refine ⟨c * d, by rw [mul_pow, c1, d1], fun s hs => ?_⟩
    have m : ∀ u v, s.valuation u ≤ 1 → s.valuation v < 1 → s.valuation (u * v) < 1 := fun u v a b => by
      rw [map_mul]; exact (mul_le_of_le_one_left' a).trans_lt b
    rw [map_mul, show ∀ x y : Cl K, x * y - c * d = (x - c) * (y - d) + c * (y - d) + d * (x - c) by intros; ring]
    exact Valuation.map_add_lt _ (Valuation.map_add_lt _ (m _ _ (c2 s hs).le (d2 s hs)) (m _ _ (TestFunctionExceptionalSet.k_le s ⟨j, hj, c1⟩) (d2 s hs))) (m _ _ (TestFunctionExceptionalSet.k_le s ⟨j, hj, d1⟩) (c2 s hs))
omit hp [CharP K C.p] in
theorem near {s : ValuationSubring (Cl K)} {x c : Cl K} (h : s.valuation (x - c) < 1) (hc : s.valuation c ≤ 1) : x ∈ s := by
  rw [← s.valuation_le_one_iff, ← sub_add_cancel x c]; exact Valuation.map_add_le _ h.le hc
variable (H : ∀ V : ValuationSubring K, (∀ i, C.t i ∈ V) → ∀ a ∈ V, ∃ b ∈ Algebra.adjoin ka (Set.range C.t), ∃ c ∈ Algebra.adjoin ka (Set.range C.t), V.valuation c = 1 ∧ a * c = b)
  {j : ℕ} (hj : 1 ≤ j) {z : ClosureCoordinateTuple C} (hz : ∀ i, z i ^ C.p ^ j = z i) (hk : ∀ c : ka, algebraMap ka (Cl K) c ^ C.p ^ j = algebraMap ka _ c)
include H hj hz hk
theorem val2 {s} (hs : ValuationLiesOverPoint C s z) {a : K} (ha : a ∈ below s) : ∃ c : Cl K, c ^ C.p ^ j = c ∧ ∀ s, ValuationLiesOverPoint C s z → s.valuation (algebraMap K _ a - c) < 1 := by
  obtain ⟨b, hb, c, hc, v, rfl⟩ := H _ (TestFunctionFixedPoints.t_mem hs) a ha
  obtain ⟨x, x1, x2⟩ := val hj hz hk hb
  obtain ⟨y, y1, y2⟩ := val hj hz hk hc
  have y0 : y ≠ 0 := by rintro rfl; exact v.not_lt ((comap_valuation_lt_one_iff_map _ s _).2 (by simpa using y2 s hs))
  have w : (x / y) ^ C.p ^ j = x / y := by rw [div_pow, x1, y1]
  refine ⟨x / y, w, fun s hs => ?_⟩
  have v1 : s.valuation y = 1 := (TestFunctionExceptionalSet.k_le s ⟨j, hj, y1⟩).antisymm (not_lt.1 fun e => y0 (eq_of_val_lt C.p hj y1 s e))
  have v2 : s.valuation (algebraMap K (Cl K) c) = 1 := by
    simpa [v1] using Valuation.map_add_eq_of_lt_right _ ((y2 s hs).trans_eq v1.symm)
  have : s.valuation ((algebraMap K _ a - x / y) * algebraMap K _ c) < 1 := by
    rw [show (algebraMap K (Cl K) a - x / y) * algebraMap K _ c = (algebraMap K _ (a * c) - x) - x / y * (algebraMap K _ c - y) by rw [map_mul]; field_simp; ring]
    refine Valuation.map_sub_lt _ (x2 s hs) ?_
    rw [map_mul]; exact (mul_le_of_le_one_left' (TestFunctionExceptionalSet.k_le s ⟨j, hj, w⟩)).trans_lt (y2 s hs)
  rwa [map_mul, v2, mul_one] at this
theorem le {s s'} (hs : ValuationLiesOverPoint C s z) (hs' : ValuationLiesOverPoint C s' z) : below s ≤ below s' := fun a ha => by
  obtain ⟨c, c1, c2⟩ := val2 H hj hz hk hs ha
  exact near (c2 s' hs') (TestFunctionExceptionalSet.k_le s' ⟨j, hj, c1⟩)
theorem fr {s} (hs : ValuationLiesOverPoint C s z) : ∃ g, Fr C.p g s j := by
  have := charP_cl (K := K) C.p
  have h2 : ∀ y : IsLocalRing.ResidueField (below s), y ^ C.p ^ j = y := fun y => by
    obtain ⟨x, rfl⟩ := IsLocalRing.residue_surjective y
    obtain ⟨c, c1, c2⟩ := val2 H hj hz hk hs x.2
    have : (below s).valuation (x.1 ^ C.p ^ j - x) < 1 := (comap_valuation_lt_one_iff_map _ s _).2 (by
      rw [show algebraMap K (Cl K) (x.1 ^ C.p ^ j - x) = (algebraMap K _ x - c) ^ C.p ^ j - (algebraMap K _ x - c) by rw [sub_pow_char_pow, c1]; simp]
      exact Valuation.map_sub_lt _ (by rw [map_pow]; exact pow_lt_one₀ zero_le (c2 s hs) (pow_ne_zero _ hp.out.ne_zero)) (c2 s hs))
    rwa [lt_iff _ (pow_mem x.2 _) x.2, res_pow] at this
  have := res_finite C.p _ hp.out hj h2
  obtain ⟨d, -, hd⟩ := PuncturedLineFrobeniusOrbits.exists_card_residueField_eq_prime_pow₂ C.p hp.out (CharP.cast_eq_zero K _) (below s) Nat.card_pos.ne'
  have := Fintype.ofFinite (IsLocalRing.ResidueField (below s))
  obtain ⟨k, hk⟩ := res_dvd C.p d _ hp.out (by rw [← hd, Nat.card_eq_fintype_card]) h2
  obtain ⟨g, a, b⟩ := exists_frobenius_algClosure_pow_card s k
  exact ⟨g, hj, a, by rwa [hd, ← pow_mul, ← hk] at b⟩
theorem lev {s s'} (hs : ValuationLiesOverPoint C s z) (hs' : ValuationLiesOverPoint C s' z) : ∃ g : GK K, act g s = s' ∧ ∀ x : Cl K, x ^ C.p ^ j = x → g x = x := by
  have := charP_cl (K := K) C.p
  obtain ⟨σ, rfl⟩ := InfinitelyManyPlacesLemmas.conj s' s ((le H hj hz hk hs' hs).antisymm (le H hj hz hk hs hs'))
  obtain ⟨k, k1, e⟩ : ∃ k, 1 ≤ k ∧ ∀ x : Cl K, x ^ C.p ^ j = x → σ⁻¹ x = x ^ C.p ^ k :=
    ⟨j + _, hj.trans (Nat.le_add_right _ _), fun x hx => by rw [pow_add, pow_mul, hx]; exact apply_eq_pow_autDegreeMod C.p hj _ hx⟩
  obtain ⟨g, hg⟩ := fr H k1 (fun i => by
    rw [← e _ (hz i)]
    refine sub_eq_zero.1 (eq_of_val_lt C.p hj (by rw [sub_pow_char_pow, ← map_pow, hz]) s' ?_)
    have := (hs.2 i).2
    rw [FrobeniusConjugation₂.valuation_act_lt_one_iff₂, map_sub, AlgEquiv.commutes] at this
    rw [← sub_sub_sub_cancel_left _ _ (algebraMap K (Cl K) (C.t i))]
    exact Valuation.map_sub_lt _ (hs'.2 i).2 this) (fun c => (e _ (hk c)).symm.trans (σ⁻¹.commutes (algebraMap ka K c))) hs'
  refine ⟨g⁻¹ * σ⁻¹, ?_, fun x hx => by rw [AlgEquiv.mul_apply, e x hx, ← fr_apply C.p hg hj hx]; exact g.symm_apply_apply x⟩
  ext a
  rw [← hg.2.1 a]
  show σ.symm (σ (g a)) ∈ s' ↔ _
  rw [σ.symm_apply_apply]
theorem geo {s s'} (hs : ValuationLiesOverPoint C s z) (hs' : ValuationLiesOverPoint C s' z) : ∃ g ∈ barPart C.p (⊤ : Subgroup (GK K)), act g s = s' := by
  have : CompactSpace (GK K) := absoluteGaloisCompact_holds K
  have it : ∀ {x : Cl K} {a b : ℕ}, a ∣ b → x ^ C.p ^ a = x → x ^ C.p ^ b = x := fun ⟨k, e⟩ hx => by simpa [e] using pow_iter C.p hx k 0
  have cl : ∀ n : ℕ, IsClosed {g : GK K | act g s = s' ∧ ∀ x : Cl K, x ^ C.p ^ (j * n.factorial) = x → g x = x} := fun n => by
    refine (AffineCurveCorrespondences.isClosed_setOf_act_eq s s').inter ?_
    show IsClosed {g : GK K | ∀ x : Cl K, x ^ C.p ^ (j * n.factorial) = x → g x = x}
    simp only [Set.ofPred_forall]
    exact isClosed_iInter fun x => isClosed_iInter fun _ => isOpen_compl_iff.1 (InertiaClosedness.isOpen_eval x (· ≠ x))
  obtain ⟨g, hg⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
    (fun n : ℕ => {g : GK K | act g s = s' ∧ ∀ x : Cl K, x ^ C.p ^ (j * n.factorial) = x → g x = x})
    (fun n g a => ⟨a.1, fun x hx => a.2 x (it (Nat.mul_dvd_mul_left _ (Nat.factorial_dvd_factorial n.le_succ)) hx)⟩)
    (fun n => lev H (Nat.mul_pos hj n.factorial_pos) (fun i => it (Dvd.intro _ rfl) (hz i)) (fun i => it (Dvd.intro _ rfl) (hk i)) hs hs') (cl 0).isCompact cl
  rw [Set.mem_iInter] at hg
  exact ⟨g, ⟨trivial, fun x ⟨n, a, b⟩ => (hg n).2 x (it ((Nat.dvd_factorial a le_rfl).mul_left _) b)⟩, (hg 0).1⟩
end PadicSections.G.FunctionFieldLanglands.GeometricTransitivity
