import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.FunctionFieldEulerCharacteristic.Defs
import Gln.AnabelianGeometry.Foundations.LFunctions.FrobeniusSums.Induction
import Gln.AnabelianGeometry.Foundations.FieldTheory.Derivations.SeparableExtension
import Gln.AnabelianGeometry.Foundations.LFunctions.BrauerInduction.TwistingFormula
noncomputable section
open Classical Polynomial
namespace PadicSections.G.FunctionFieldLanglands.ProductFormulaTraceTheory
open HE HR LocalFrobenius BrauerInductionTensorProduct TwistingFormula FieldOfCover DifferentAndSwanConductor CosetSums ComapCoprimePartFixed Induction₅
theorem finsum_eq_finsum_finsum_orbit {K : Type} [Field K] {N : Subgroup (GK K)} (H : Subgroup (GK K)) (ψ : PlaceOrbitQuotient N → ℤ) (h : (Function.support ψ).Finite) :
    ∑ᶠ o, ψ o = ∑ᶠ o : PlaceOrbitQuotient H, ∑ᶠ (o' : PlaceOrbitQuotient N) (_ : ∃ g ∈ H, act g o.out = o'.out), ψ o' := by
  have e : ∀ o : PlaceOrbitQuotient H, ∑ᶠ (o' : PlaceOrbitQuotient N) (_ : ∃ g ∈ H, act g o.out = o'.out), ψ o' =
      ∑ o' ∈ h.toFinset, if mk H o'.out = o then ψ o' else 0 := fun o => by
    simp only [← mk_eq', finsum_eq_if]
    refine finsum_eq_sum_of_support_subset _ fun x hx => ?_
    rw [Set.Finite.coe_toFinset]
    intro h0; apply hx; simp [h0]
  simp only [e]
  rw [finsum_sum_comm, finsum_eq_sum _ h]
  · refine Finset.sum_congr rfl fun x _ => ?_
    rw [finsum_eq_single _ (mk H x.out) fun y hy => if_neg (Ne.symm hy), if_pos rfl]
  · intro x _
    refine (Set.finite_singleton (mk H x.out)).subset fun y hy => ?_
    by_contra h0; exact hy (if_neg (Ne.symm h0))
theorem frobeniusSum_two_of_fundamentalIdentity (hE : E1) (hF : DifferentInCovers) (hX : X0) : X2 := by
  intro l p _ ka K _ _ _ hB V t H U Z ht hU hl hZ hw
  have hH : IsOpenGaloisSubgroup₂ H := Subgroup.isOpen_mono hl hU
  have E : LocalFrobeniusFacts p K := fun H h => (hE l p ka K hB H h).2
  have hz : H.carrier ∩ InertiaOff₂ Z ⊆ U := fun g hg => hw ⟨hg.1, .inl hg.2⟩
  refine ⟨?_, fun χ n h hn => ?_⟩
  · have x := fun H h => hX l p ka K hB V t H ht h
    have f : ProductFormulaTraceTheory.IsSeparableFixedBy H (algebraMap K _ t) := fixedBy_of_le le_top ((ft _).2 ⟨t, rfl⟩)
    generalize algebraMap K (Cl K) t = φ at *
    have sp := fun H h s hs => epsilon_spec ((x H h).1 s hs).1.exists
    have k : ∀ s ≠ ⊤, (epsilon (IsOrderOfDifferential U φ s) + if below s ∈ Z then 1 else 0) * ee H s = ee U s * (epsilon (IsOrderOfDifferential H φ s) + if below s ∈ Z then 1 else 0) := fun s hs => by
      obtain ⟨e, he⟩ : ∃ e, ee U s = e * ee H s := ⟨_, ramificationIdx_eq_relIndex_mul hl⟩
      obtain ⟨c, a, b, -⟩ := (hF l p ka K hB H s hH hs).2 U hl e hU he
      rw [(a φ _ _ f (sp H hH s hs)).1 (sp U hU s hs)]
      split_ifs with z
      · rw [he, ← b fun g hg => hw ⟨hg.1, .inr (wildInertiaOver_mono (by simpa using z) hg.2)⟩]
        push_cast; ring
      · have := b fun g hg => hz ⟨hg.1, wildInertiaOver_subset_inertiaOff (by simpa using z) hg.2⟩
        have q := ramificationIdx_eq_of_isPlaceOff E hH hl hz ⟨hs, z⟩
        obtain rfl : e = 1 := mul_right_cancel₀ (E H hH s hs).2.2.1 (by rw [← he, q, one_mul])
        rw [q, show c = 0 by omega]
        push_cast; ring
    rw [eH, eH, mul_finsum, finsum_eq_finsum_finsum_orbit H _ (((x U hU).2.union (fin_r E hU hZ)).subset fun o ho => ?_)]
    · refine finsum_congr fun o => ?_
      generalize o.out = s
      by_cases hs : s = ⊤
      · refine (finsum_eq_zero_of_forall_eq_zero fun o' => finsum_eq_if.trans <| ite_eq_right_iff.2 fun ⟨g, _, e⟩ =>
          finsum_eq_if.trans (if_neg fun a => act_ne g⁻¹ a (by rw [← e, act_inv, hs]))).trans (by simp [hs])
      obtain ⟨T, t1, t2⟩ := fib E hH hU hl hs
      simp only [← t1]
      rw [finsum_mem_finset_eq_sum, finsum_eq_if, if_pos hs]
      refine mul_right_cancel₀ (Nat.cast_ne_zero.2 (E H hH s hs).2.2.1) ?_
      rw [Finset.sum_mul, Finset.sum_congr (g := fun o' => ((ee U o'.out * dg p U o'.out : ℕ) : ℤ) * (epsilon (IsOrderOfDifferential H φ s) + if below s ∈ Z then 1 else 0)) rfl
        fun o' ho => ?_, ← Finset.sum_mul, ← Nat.cast_sum, t2]
      · push_cast; ring
      obtain ⟨g, hg, e⟩ := (t1 o').1 ho
      have := k _ (act_ne g hs)
      rw [ramificationIdx_act_eq_of_open E hH hs hg, show IsOrderOfDifferential H φ (act g s) = IsOrderOfDifferential H φ s from funext fun n => propext (((x H hH).1 s hs).2 g hg n), below_act] at this
      beta_reduce
      rw [← e, finsum_eq_if, if_pos (act_ne g hs), below_act, mul_assoc, this]
      push_cast; ring
    · by_contra a
      refine ho (finsum_eq_if.trans (ite_eq_right_iff.2 fun hs => ?_))
      simp only [Set.mem_union, Set.mem_setOf_eq, eq_true hs, true_and, not_or, not_not] at a
      rw [((x U hU).1 _ hs).1.unique (sp U hU _ hs) a.1, if_neg a.2]; simp
  obtain ⟨S, s1, s2, -, s3, -⟩ := ker h
  have o := SeparableExtension.core s1
  have := fi o
  have m := (isMultiplicativeOn_rankOne_iff.1 h.1).2
  have c : ∀ g ∈ U, ∀ x ∈ U, x ∈ InertiaOff₂ Z → χ (g * x) = χ g := fun g a x b c => by rw [m g a x b, o1_one.1 (h.2.2 x b c), mul_one]
  rw [← frobeniusSum_off_eq_of_inertia_invariant (N := S.normalCore) E hU c, ← ind hE hB o (S.normalCore_le.trans s2) hl hn fun g a x b => ⟨character_conj_eq_of_isMultiplicativeOn h.1 g a x b, fun e => by
    rw [m g a x b, o1_one.1 (s3.2 x (S.normalCore_le e)), mul_one]⟩, frobeniusSum_off_eq_of_inertia_invariant E hH ?_]
  rintro g - x hx ⟨s, a, b⟩
  rw [iy_eq_cs_zx_conj, iy_eq_cs_zx_conj]
  refine cs_cg fun y hy => ?_
  have i : y⁻¹ * x * y⁻¹⁻¹ ∈ InertiaOff₂ Z := ⟨_, of_act _ a, inert_conj y⁻¹ b⟩
  have u := hz ⟨(conj_mem_iff_of_mem_subgroup (H.inv_mem hy)).2 hx, i⟩
  rw [show y⁻¹ * (g * x) * y = y⁻¹ * g * y * (y⁻¹ * x * y⁻¹⁻¹) by group]
  by_cases e : y⁻¹ * g * y ∈ U
  · rw [zx_of_mem e, zx_of_mem (U.mul_mem e u), c _ e _ u i]
  · rw [zx_of_not_mem e, zx_of_not_mem (mt (U.mul_mem_cancel_right u).1 e)]
end PadicSections.G.FunctionFieldLanglands.ProductFormulaTraceTheory
