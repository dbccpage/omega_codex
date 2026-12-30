import Gln.ArtinConjecture.GaloisFields.LFunctions.Matchings.DoubleCounting
import Gln.ArtinConjecture.GaloisFields.LFunctions.Matchings.ChangeOfVariables
set_option autoImplicit false
open MeasureTheory Complex Filter
open scoped Classical ComplexConjugate
noncomputable section
namespace ArtinGaloisProofs.MatchingCount
open ArtinGalois.AW ArtinGalois.AW.Places ArtinGalois.AW.TowerWithFamilies ArtinGalois.A6

variable {B : Base} {W : TowerWithFamilies B} {c : Consts} {i : W.Fam} {M : Set B.Form}

theorem finite_setOf_kPool (hpool : {π | W.Pool c i π}.Finite)
    (huniq : ∀ π π' z z', Couple W c i π π' z → Couple W c i π π' z' → z = z') :
    {κ | IsAdmissibleKind W c i M κ}.Finite := by
  refine Set.Finite.of_finite_image (f := fun κ : Kind B => (κ.isRight, lead κ, part κ)) ?_ ?_
  · refine ((Set.finite_univ (α := Bool)).prod (hpool.prod hpool)).subset ?_
    rintro _ ⟨κ, hκ, rfl⟩
    exact ⟨Set.mem_univ _, pool_lead_part hκ⟩
  · intro κ hκ κ' hκ' e
    rcases κ with π | ⟨π, π', z⟩ <;> rcases κ' with ρ | ⟨ρ, ρ', w⟩ <;> simp [lead, part] at e
    · rw [e]
    · obtain ⟨rfl, rfl⟩ := e
      rw [huniq _ _ _ _ hκ.1 hκ'.1]

theorem KPool_kd_of_matching {m : ℕ} {π : Fin m → B.Form} {mt : Fin m → Option (Fin m)}
    (hp : ∀ a, W.Pool c i (π a)) (hmt : ArtinGalois.MeanValueIntermediateSteps.Matching W c i M π mt) (a : Fin m) :
    IsAdmissibleKind W c i M (matchedKind W c i π mt a) := by
  unfold matchedKind
  split
  next h => exact ⟨h.choose_spec.2, (hmt.1 _ _ h.choose_spec.1).1⟩
  next h => exact hp a

theorem split_cfg (Φ : List (KindPoint B) → ℂ) (hΦ : ∀ l l', l.Perm l' → Φ l = Φ l')
    (hs : ∀ κ κ', IsAdmissibleKind W c i M κ → IsAdmissibleKind W c i M κ' → ∀ t s,
      pfG W 0 (pt W i M κ t) (pt W i M κ' s) = pfG W 0 (pt W i M κ' s) (pt W i M κ t))
    {m : ℕ} (hm : m ≤ c.R) {π : Fin m → B.Form} {mt : Fin m → Option (Fin m)}
    (hp : ∀ a, W.Pool c i (π a)) (hmt : ArtinGalois.MeanValueIntermediateSteps.Matching W c i M π mt) :
    ArtinGalois.MeanValueIntermediateSteps.cfg W c i M (ArtinGalois.MeanValueIntermediateSteps.kindOf W c i π mt) Φ = ∑ m' ∈ Finset.range (c.R + 1),
      ((m'.factorial : ℂ))⁻¹ * ∑ e ∈ Finset.univ.filter (fun e : Fin m' → Fin m =>
        Function.Injective e ∧ ∀ b, mt b = none ↔ ∃ a, e a = b),
          G W c i M Φ (fun a => matchedKind W c i π mt (e a)) := by
  have hsum : ∀ m' : ℕ, (∑ e ∈ Finset.univ.filter (fun e : Fin m' → Fin m =>
        Function.Injective e ∧ ∀ b, mt b = none ↔ ∃ a, e a = b),
          G W c i M Φ (fun a => matchedKind W c i π mt (e a))) =
      ∑ _σ : Fin m' ≃ {a // mt a = none}, ArtinGalois.MeanValueIntermediateSteps.cfg W c i M (ArtinGalois.MeanValueIntermediateSteps.kindOf W c i π mt) Φ := by
    intro m'
    refine (Finset.sum_bij (fun σ _ => fun a => (σ a).1) ?_ ?_ ?_ ?_).symm
    · intro σ _
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨Subtype.val_injective.comp σ.injective, fun b => ⟨fun hb => ?_, ?_⟩⟩
      · exact ⟨σ.symm ⟨b, hb⟩, by simp⟩
      · rintro ⟨a, rfl⟩; exact (σ a).2
    · intro σ _ σ' _ e
      exact Equiv.ext fun a => Subtype.ext (congrFun e a)
    · intro e he
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he
      refine ⟨Equiv.ofBijective (fun a => (⟨e a, (he.2 _).2 ⟨a, rfl⟩⟩ : {a // mt a = none}))
        ⟨fun a b h => he.1 (congrArg Subtype.val h), fun x => ?_⟩, Finset.mem_univ _, rfl⟩
      obtain ⟨a, ha⟩ := (he.2 x.1).1 x.2
      exact ⟨a, Subtype.ext ha⟩
    · intro σ _
      exact cfg_eq σ _ Φ hΦ fun a b =>
        hs _ _ (KPool_kd_of_matching hp hmt a.1) (KPool_kd_of_matching hp hmt b.1)
  simp only [hsum]
  rw [Finset.sum_eq_single (Fintype.card {a // mt a = none})]
  · rw [Finset.sum_const, Finset.card_univ, Fintype.card_equiv (Fintype.equivFin _).symm,
      Fintype.card_fin, nsmul_eq_mul, ← mul_assoc,
      inv_mul_cancel₀ (Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)), one_mul]
  · intro m' _ hne
    rw [Finset.sum_eq_zero, mul_zero]
    intro σ _
    exact absurd (by rw [← Fintype.card_congr σ, Fintype.card_fin]) hne.symm
  · intro h
    refine absurd (Finset.mem_range.2 ?_) h
    have := Fintype.card_subtype_le (fun a => mt a = none)
    rw [Fintype.card_fin] at this
    omega

theorem nuM_eq_nu_of_perm_invariant (hM : Choice W c i M) (hrk : ∀ π : B.Form, 1 ≤ B.rank π)
    (hpool : {π | W.Pool c i π}.Finite)
    (huniq : ∀ π π' z z', Couple W c i π π' z → Couple W c i π π' z' → z = z')
    (hs : ∀ κ κ', IsAdmissibleKind W c i M κ → IsAdmissibleKind W c i M κ' → ∀ t s,
      pfG W 0 (pt W i M κ t) (pt W i M κ' s) = pfG W 0 (pt W i M κ' s) (pt W i M κ t))
    (Φ : List (KindPoint B) → ℂ) (hΦ : ∀ l l', l.Perm l' → Φ l = Φ l') :
    ArtinGalois.MeanValueIntermediateSteps.nuM W c i M Φ = nu' W c i M Φ := by
  have hPf : ∀ m, {π : Fin m → B.Form | (∀ a, W.Pool c i (π a)) ∧ ∑ a, B.rank (π a) ≤ c.R}.Finite :=
    fun m => (Set.Finite.pi fun _ => hpool).subset fun π h a _ => h.1 a
  have hSf : ∀ m, {κ : Fin m → Kind B | (∀ a, IsAdmissibleKind W c i M (κ a)) ∧ ∑ a, kindRank (κ a) ≤ c.R}.Finite :=
    fun m => (Set.Finite.pi fun _ => finite_setOf_kPool (M := M) hpool huniq).subset fun κ h a _ => h.1 a
  let P := fun m => (hPf m).toFinset
  let S := fun m => (hSf m).toFinset
  have hP : ∀ m π, π ∈ P m ↔ (∀ a, W.Pool c i (π a)) ∧ ∑ a, B.rank (π a) ≤ c.R :=
    fun m π => Set.Finite.mem_toFinset _
  have hS : ∀ m κ, κ ∈ S m ↔ (∀ a, IsAdmissibleKind W c i M (κ a)) ∧ ∑ a, kindRank (κ a) ≤ c.R :=
    fun m κ => Set.Finite.mem_toFinset _
  have hnu : nu' W c i M Φ = ∑ m ∈ Finset.range (c.R + 1),
      ((m.factorial : ℂ))⁻¹ * ∑ κ ∈ S m, G W c i M Φ κ := by
    unfold nu'
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [finsum_cond_eq_sum_of_cond_iff _ (fun {κ} _ => (hS m κ).symm), mul_inv, mul_assoc,
      Finset.mul_sum]
    rfl
  rw [hnu]
  unfold ArtinGalois.MeanValueIntermediateSteps.nuM
  trans ∑ m ∈ Finset.range (c.R + 1), ∑ m' ∈ Finset.range (c.R + 1), ((m'.factorial : ℂ))⁻¹ *
      ∑ κ ∈ (S m').filter (fun κ => Fintype.card (KindFamilyIndex κ) = m), G W c i M Φ κ
  · refine Finset.sum_congr rfl fun m hm => ?_
    have hm' : m ≤ c.R := Nat.lt_succ_iff.1 (Finset.mem_range.1 hm)
    rw [finsum_cond_eq_sum_of_cond_iff _ (fun {π} _ => (hP m π).symm)]
    trans (m.factorial : ℂ)⁻¹ * ∑ m' ∈ Finset.range (c.R + 1), ((m'.factorial : ℂ))⁻¹ *
        ((m.factorial : ℂ) * ∑ κ ∈ (S m').filter (fun κ => Fintype.card (KindFamilyIndex κ) = m), G W c i M Φ κ)
    · congr 1
      simp only [← sum_triples hM huniq (P m) (S _) (hP m) (hS _) (G W c i M Φ), Finset.mul_sum]
      conv_rhs => rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun π hπ => ?_
      conv_rhs => rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun mt _ => ?_
      split
      next h => simp only [split_cfg Φ hΦ hs hm' ((hP m π).1 hπ).1 h, Finset.mul_sum]
      next h => simp
    · rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun m' _ => ?_
      rw [mul_left_comm, inv_mul_cancel_left₀ (Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _))]
  · rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun m' _ => ?_
    rw [← Finset.mul_sum, Finset.sum_fiberwise_of_maps_to]
    intro κ hκ
    exact Finset.mem_range.2 (Nat.lt_succ_iff.2 ((card_Sl_le hrk κ).trans ((hS m' κ).1 hκ).2))

end ArtinGaloisProofs.MatchingCount

namespace ArtinGalois.MeanValueTheory
open ArtinGalois.AW ArtinGalois.AW.Places ArtinGalois.AW.TowerWithFamilies ArtinGalois.A6 ArtinGaloisProofs.MatchingCount

theorem keepB_holds : ArtinGalois.MeanValueTheory.ResidueBoundSecondReduction := by
  intro hT hC B c W hA
  obtain ⟨K₁, T₁, hK₁, hC₁⟩ := hC B c W hA
  refine ⟨1, max T₁ (Real.exp (max 1 (4 / c.ϑ))), one_pos, fun i hi M hM Φ hΦ => ?_⟩
  simp only [max_le_iff] at hi
  have hTi : 0 < W.T i := lt_of_lt_of_le two_pos (hA.T1 i)
  have hL : max 1 (4 / c.ϑ) ≤ W.𝓛 i := (Real.le_log_iff_exp_le hTi).2 hi.2
  have hS : ArtinGalois.A6.Symm := hT.2.2.2.2.1
  have hNu : ArtinGalois.MeanValueSeriesProperties.ComplexMeasureProperties := hT.1.2.2.2.2.2.1
  refine nuM_eq_nu_of_perm_invariant hM (fun π => (hA.a4.rank π).1) (hNu B c W hA i).1 ?_ ?_ Φ hΦ
  · exact fun π π' z z' h h' => ((hC₁ i hi.1).2 π π' π' z z' h h').2.1
  · exact fun κ κ' h h' => groupPairFactor_pt_symm hA.a4 hS ((le_max_left _ _).trans hL)
      ((le_max_right _ _).trans hL) h h'

end ArtinGalois.MeanValueTheory
