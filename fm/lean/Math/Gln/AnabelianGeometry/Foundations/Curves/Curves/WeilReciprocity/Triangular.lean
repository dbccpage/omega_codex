import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.Curves.WeilReciprocity.TriangularLemmas
import Gln.AnabelianGeometry.Foundations.Curves.Curves.WeilReciprocity.FlagDeterminant
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.Curves.BasicProperties


namespace PadicSections
namespace K

open B V

theorem weil_determinant_step_of_flag (hFlag : FlagPreservingDeterminant.{0}) : DeterminantEqValueOnDivisor.{0} := by
  intro k F _ _ _ _ hF D Fd G Z f γ z hD0 hFd hG hZ hf hγ hγD hZF hz T T' hT hT'
  classical
  obtain ⟨-, -, -, -, hinf, hD1, -⟩ := CBaseT_base k F hF
  obtain ⟨n, p, hZp⟩ := exists_eq_sum_single_of_nonneg₂ (Classical.arbitrary (HPlace k F)) Z hZ
  have hZn : PlacePartialSum p n = Z := hZp.symm
  have hz' := hz
  obtain ⟨cv, hcv, -⟩ := hz
  have hps : ∀ j < n, p j ∈ Z.support := fun j hj => hZn ▸ mem_support_placePartialSum p hj
  let c : ℕ → k := fun j => cv (p j)
  have hzc : z = ∏ j ∈ Finset.range n, c j := by
    rw [← hZn] at hz'
    exact valueOnDivisor_unique hz' (valueOnDivisor_placePartialSum p c n fun j hj => hcv (p j) (hps j hj))
  have hFp : ∀ j < n, Fd (p j) = 0 := fun j hj => hZF (p j) (hps j hj)
  have hzle : ∀ i ≤ n, PlacePartialSum p i ≤ Z := fun i hi => hZn ▸ placePartialSum_mono p hi
  have hZdeg : Z.deg = n := by rw [← hZn, placePartialSum_deg hD1]
  have : FiniteDimensional k (LSp (D + G)) := riemannRochSpaceFiniteDim_holds k F hF _
  have : FiniteDimensional k (LSp (D + Fd)) := riemannRochSpaceFiniteDim_holds k F hF _
  have : FiniteDimensional k (LSp (D + Fd + G)) := riemannRochSpaceFiniteDim_holds k F hF _
  have hnn : ∀ i ≤ n, (0 : HDiv k F) ≤ Z - PlacePartialSum p i := by
    intro i hi V
    have h1 := hzle i hi V
    simp only [Finsupp.sub_apply, Finsupp.coe_zero, Pi.zero_apply]
    omega
  have hnn2 : ∀ i ≤ n, (0 : HDiv k F) ≤ Fd + (Z - PlacePartialSum p i) := by
    intro i hi V
    have h1 := hzle i hi V
    have h2 := hFd V
    simp only [Finsupp.sub_apply, Finsupp.add_apply, Finsupp.coe_zero, Pi.zero_apply] at h2 ⊢
    omega
  have hdA : ∀ i ≤ n, (Module.finrank k (LSp (D + G - PlacePartialSum p i)) : ℤ) = n - i := by
    intro i hi
    rw [← finrank_LSp_eq_of_sub_isDivOf hγ hγD (D + (Z - PlacePartialSum p i)) _ (by abel),
      hD0 _ (hnn i hi), CPMove_deg_sub, hZdeg, placePartialSum_deg hD1]
  have hdC : ∀ i ≤ n,
      (Module.finrank k (LSp (D + Fd + G - PlacePartialSum p i)) : ℤ) = Fd.deg + (n - i) := by
    intro i hi
    rw [← finrank_LSp_eq_of_sub_isDivOf hγ hγD (D + (Fd + (Z - PlacePartialSum p i))) _ (by abel),
      hD0 _ (hnn2 i hi), CPMove_deg_add, CPMove_deg_sub, hZdeg, placePartialSum_deg hD1]
  have hdB : (Module.finrank k (LSp (D + Fd)) : ℤ) = Fd.deg := hD0 Fd hFd
  let A := LSp (D + G)
  let B := LSp (D + Fd)
  let C := LSp (D + Fd + G)
  let Vs : ℕ → Submodule k (A × B) := fun i =>
    ((LSp (D + G - PlacePartialSum p i)).comap A.subtype).prod (⊤ : Submodule k B)
  let Ws : ℕ → Submodule k C := fun i => (LSp (D + Fd + G - PlacePartialSum p i)).comap C.subtype
  have hVs : ∀ i (x : A × B), x ∈ Vs i ↔ InL (D + G - PlacePartialSum p i) (x.1 : F) := by
    intro i x
    simp only [Vs, Submodule.mem_prod, Submodule.mem_comap, Submodule.subtype_apply,
      Submodule.mem_top, and_true]
    exact mem_riemannRochSpace_iff_inL₇ _ _
  have hWs : ∀ i (w : C), w ∈ Ws i ↔ InL (D + Fd + G - PlacePartialSum p i) (w : F) := by
    intro i w
    simp only [Ws, Submodule.mem_comap, Submodule.subtype_apply]
    exact mem_riemannRochSpace_iff_inL₇ _ _
  have hleA : ∀ i, LSp (D + G - PlacePartialSum p i) ≤ A := fun i => LSp_mono_of_le fun V => by
    have h1 := placePartialSum_nonneg p i V
    simp only [Finsupp.sub_apply, Finsupp.coe_zero, Pi.zero_apply] at h1 ⊢
    omega
  have hleC : ∀ i, LSp (D + Fd + G - PlacePartialSum p i) ≤ C := fun i => LSp_mono_of_le fun V => by
    have h1 := placePartialSum_nonneg p i V
    simp only [Finsupp.sub_apply, Finsupp.coe_zero, Pi.zero_apply] at h1 ⊢
    omega
  have hfV : ∀ i ≤ n, (Module.finrank k (Vs i) : ℤ) = (n - i) + Fd.deg := by
    intro i hi
    rw [(ProdTopEquiv _).finrank_eq, Module.finrank_prod,
      (Submodule.comapSubtypeEquivOfLe (hleA i)).finrank_eq]
    push_cast
    rw [hdA i hi, hdB]
  have hfW : ∀ i ≤ n, (Module.finrank k (Ws i) : ℤ) = Fd.deg + (n - i) := by
    intro i hi
    rw [(Submodule.comapSubtypeEquivOfLe (hleC i)).finrank_eq, hdC i hi]
  have hTx : ∀ x : A × B, ((T x : C) : F) = f * (x.1 : F) + γ * (x.2 : F) := fun x => hT x.1 x.2
  have hT'x : ∀ x : A × B, ((T' x : C) : F) = (x.1 : F) + γ * (x.2 : F) := fun x => hT' x.1 x.2
  have hγb : ∀ i ≤ n, ∀ b : B, InL (D + Fd + G - PlacePartialSum p i) (γ * (b : F)) := by
    intro i hi b
    have h1 := (inL_sub_mul_iff_of_isDivOf γ (Z - G) (D + Fd) b hγD).2 ((mem_riemannRochSpace_iff_inL₇ _ _).1 b.2)
    refine inL_mono_divisor₃ (fun V => ?_) h1
    have h2 := hzle i hi V
    simp only [Finsupp.sub_apply, Finsupp.add_apply] at h2 ⊢
    omega
  have hfa : ∀ i, ∀ a : F, InL (D + G - PlacePartialSum p i) a →
      InL (D + Fd + G - PlacePartialSum p i) (f * a) := by
    intro i a ha
    have h1 := inL_add_divisor_mul Fd _ f a hf ha
    have e : Fd + (D + G - PlacePartialSum p i) = D + Fd + G - PlacePartialSum p i := by abel
    rwa [e] at h1
  have haC : ∀ i, ∀ a : F, InL (D + G - PlacePartialSum p i) a →
      InL (D + Fd + G - PlacePartialSum p i) a := by
    intro i a ha
    refine inL_mono_divisor₃ (fun V => ?_) ha
    have h2 := hFd V
    simp only [Finsupp.sub_apply, Finsupp.add_apply, Finsupp.coe_zero, Pi.zero_apply] at h2 ⊢
    omega
  have hbot : LSp (D + G - PlacePartialSum p n) = ⊥ := by
    have : FiniteDimensional k (LSp (D + G - PlacePartialSum p n)) := riemannRochSpaceFiniteDim_holds k F hF _
    apply Submodule.finrank_eq_zero.1
    have := hdA n le_rfl
    omega
  have ha0 : ∀ x : A × B, x ∈ Vs n → (x.1 : F) = 0 := by
    intro x hx
    have h1 := (mem_riemannRochSpace_iff_inL₇ _ _).2 ((hVs n x).1 hx)
    rw [hbot] at h1
    exact (Submodule.mem_bot k).1 h1
  have hf1 : (Vs 0 = ⊤) := by
    refine eq_top_iff.2 fun x _ => (hVs 0 x).2 ?_
    rw [placePartialSum_zero, sub_zero]
    exact (mem_riemannRochSpace_iff_inL₇ _ _).1 x.1.2
  have hf2 : (Ws 0 = ⊤) := by
    refine eq_top_iff.2 fun w _ => (hWs 0 w).2 ?_
    rw [placePartialSum_zero, sub_zero]
    exact (mem_riemannRochSpace_iff_inL₇ _ _).1 w.2
  have hf3 : (∀ i < n, Vs (i + 1) ≤ Vs i ∧ Ws (i + 1) ≤ Ws i) := by
    intro i _
    have hm := placePartialSum_mono p (Nat.le_add_right i 1)
    have hlt : ∀ V, (D + G - PlacePartialSum p (i + 1)) V ≤ (D + G - PlacePartialSum p i) V ∧
        (D + Fd + G - PlacePartialSum p (i + 1)) V ≤ (D + Fd + G - PlacePartialSum p i) V := by
      intro V
      have h2 := hm V
      simp only [Finsupp.sub_apply, Finsupp.add_apply] at h2 ⊢
      omega
    exact ⟨fun x hx => (hVs i x).2 (inL_mono_divisor₃ (fun V => (hlt V).1) ((hVs _ x).1 hx)),
      fun w hw => (hWs i w).2 (inL_mono_divisor₃ (fun V => (hlt V).2) ((hWs _ w).1 hw))⟩
  have hf4 : (∀ i < n, Module.finrank k (Vs i) = Module.finrank k (Vs (i + 1)) + 1 ∧
      Module.finrank k (Ws i) = Module.finrank k (Ws (i + 1)) + 1) := by
    intro i hi
    have h1 := hfV i hi.le
    have h2 := hfV (i + 1) hi
    have h3 := hfW i hi.le
    have h4 := hfW (i + 1) hi
    push_cast at h2 h4
    constructor <;> omega
  have hf5 : (Module.finrank k (Vs n) = Module.finrank k (Ws n)) := by
    have h1 := hfV n le_rfl
    have h2 := hfW n le_rfl
    omega
  have hf6 : (∀ i ≤ n, ∀ x ∈ Vs i, T x ∈ Ws i ∧ T' x ∈ Ws i) := by
    intro i hi x hx
    have ha := (hVs i x).1 hx
    refine ⟨(hWs i _).2 ?_, (hWs i _).2 ?_⟩
    · rw [hTx]
      exact inL_add_function (hfa i _ ha) (hγb i hi x.2)
    · rw [hT'x]
      exact inL_add_function (haC i _ ha) (hγb i hi x.2)
  have hf7 : (∀ i < n, ∀ x ∈ Vs i, T x - c i • T' x ∈ Ws (i + 1)) := by
    intro i hi x hx
    have ha := (hVs i x).1 hx
    refine (hWs (i + 1) _).2 ?_
    have hv := inL_sub_single_sub_value Fd f (p i) (c i) hFd hf (hFp i hi) (hcv (p i) (hps i hi)).1
    have h1 := inL_add_divisor_mul _ _ _ _ hv ha
    have e1 : Fd - Finsupp.single (p i) 1 + (D + G - PlacePartialSum p i) =
        D + Fd + G - PlacePartialSum p (i + 1) := by rw [placePartialSum_succ]; abel
    rw [e1] at h1
    have e2 : ((T x - c i • T' x : C) : F) =
        (f - algebraMap k F (c i)) * (x.1 : F) + (1 - c i) • (γ * (x.2 : F)) := by
      rw [Submodule.coe_sub, Submodule.coe_smul, hTx, hT'x, Algebra.smul_def, Algebra.smul_def,
        map_sub, map_one]
      ring
    rw [e2]
    exact inL_add_function h1 (inL_smul_function _ (hγb (i + 1) hi x.2))
  have hf8 : (∀ i < n, ∀ x ∈ Vs i, T' x ∈ Ws (i + 1) → x ∈ Vs (i + 1)) := by
    intro i hi x hx hT'
    have ha := (hVs i x).1 hx
    have h1 := (hWs (i + 1) _).1 hT'
    rw [hT'x] at h1
    have h2 : InL (D + Fd + G - PlacePartialSum p (i + 1)) (x.1 : F) := by
      have := inL_sub_function h1 (hγb (i + 1) hi x.2)
      rwa [add_sub_cancel_right] at this
    refine (hVs (i + 1) x).2 fun V t ht => ?_
    by_cases hV : V = p i
    · subst hV
      have h3 := h2 (p i) t ht
      have e : (D + Fd + G - PlacePartialSum p (i + 1)) (p i) =
          (D + G - PlacePartialSum p (i + 1)) (p i) := by
        simp only [Finsupp.sub_apply, Finsupp.add_apply, hFp i hi, add_zero]
      rwa [e] at h3
    · have h3 := ha V t ht
      have e : (D + G - PlacePartialSum p i) V = (D + G - PlacePartialSum p (i + 1)) V := by
        rw [placePartialSum_succ]
        simp [Ne.symm hV]
      rwa [e] at h3
  have hf9 : (∀ x ∈ Vs n, T x = T' x) := by
    intro x hx
    apply Subtype.ext
    rw [hTx, hT'x, ha0 x hx, mul_zero, zero_add]
  have hf10 : (∀ x ∈ Vs n, T' x = 0 → x = 0) := by
    intro x hx h0
    have h1 := congrArg Subtype.val h0
    rw [hT'x, ha0 x hx, zero_add, Submodule.coe_zero, mul_eq_zero] at h1
    have hb : (x.2 : F) = 0 := h1.resolve_left hγ
    exact Prod.ext (Subtype.ext (ha0 x hx)) (Subtype.ext hb)
  obtain ⟨e, he, hdet⟩ := hFlag k (A × B) C n Vs Ws c T T' hf1 hf2 hf3 hf4 hf5 hf6 hf7 hf8 hf9 hf10
  exact ⟨e, he, hdet.trans hzc.symm⟩

theorem weil_determinant_step : DeterminantEqValueOnDivisor.{0} := weil_determinant_step_of_flag det_along_codim_one_flag

end K
end PadicSections
