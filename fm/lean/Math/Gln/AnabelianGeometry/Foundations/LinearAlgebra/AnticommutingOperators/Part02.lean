import Gln.AnabelianGeometry.Foundations.LinearAlgebra.AnticommutingOperators.CoefficientChoice

namespace PadicSections.G.LocalCurveModels

namespace AnticommutingDimensionCount

open Module Polynomial AnticommutingRightComposition AnticommutingRationalToPadic AnticommutingWordEvaluation AnticommutingTwoSidedComposition

theorem ct4 (l d : ℕ) [Fact l.Prime] (E V W : Type) [AddCommGroup E] [AddCommGroup V] [AddCommGroup W]
    [Module ℚ_[l] E] [Module ℚ_[l] V] [Module ℚ_[l] W]
    (p : Polynomial ℤ) (a : Module.End ℚ_[l] V) (a' : Module.End ℚ_[l] W)
    (g : Fin 4 → (Module.End ℚ_[l] E)ˣ) (s : Fin 4 → (Module.End ℚ_[l] V)ˣ)
    (s' : Fin 4 → Module.End ℚ_[l] W)
    (L : AddSubgroup (V →ₗ[ℚ_[l]] E)) (T : Fin 4 → (Module.End ℚ_[l] (V →ₗ[ℚ_[l]] E))ˣ) (m n : ℤ)
    (hirr : Irreducible (p.map (Int.castRingHom ℚ_[l]))) (hpa : Polynomial.aeval a p = 0)
    (hT : ∀ i j, (T i).1 j = (g i).1 ∘ₗ j ∘ₗ (s i).1 ∧ Commute (s i).1 a ∧
      (j ∈ L → IsInSaturation L ((T i).1 j) ∧ IsInSaturation L (j ∘ₗ a)))
    (hId : PreservesLinearIndependence l L)
    (hrk : Module.rank ℚ_[l] (Submodule.span ℚ_[l] (L : Set (V →ₗ[ℚ_[l]] E))) ≤ 4 * p.natDegree)
    (h01 : T 0 * T 1 = -(T 1 * T 0)) (h00 : (T 0 ^ 2).1 = m) (h11 : (T 1 ^ 2).1 = n)
    (hc : ∀ i < 2, ∀ j ≥ 2, Commute (T i) (T j))
    (hC : ∃ j ∈ L, (((T 2 * T 3 * (T 2)⁻¹ * (T 3)⁻¹).1 - 1) ^ 2 :
      Module.End ℚ_[l] (V →ₗ[ℚ_[l]] E)) j ≠ 0) :
    ∀ (L' : AddSubgroup (W →ₗ[ℚ_[l]] E)) (φ : Fin d → V →ₗ[ℚ_[l]] W), PreservesLinearIndependence l L' → L' ≠ ⊥ →
      ⨆ i, LinearMap.range (φ i) = ⊤ →
      (∀ j ∈ L', IsInSaturation L' (j ∘ₗ a') ∧ ∀ i, IsInSaturation L' ((g i).1 ∘ₗ j ∘ₗ s' i)) →
      (∀ q, φ q ∘ₗ a = a' ∘ₗ φ q ∧ (∀ i, φ q ∘ₗ (s i).1 = s' i ∘ₗ φ q) ∧
        ∀ j ∈ L', j ∘ₗ φ q ∈ Submodule.span ℚ_[l] (L : Set _)) →
      ∃ c : Fin d → Polynomial ℚ_[l], ∑ q, φ q ∘ₗ Polynomial.aeval a (c q) ≠ 0 ∧
        ∀ j ∈ L', IsInSaturation L (j ∘ₗ ∑ q, φ q ∘ₗ Polynomial.aeval a (c q)) := by
  intro L' φ hId' hL'0 hsurj hL'st hφ
  obtain ⟨e, P, N, hN, he, he0, R1, R2, R3, R4⟩ :=
    AnticommutingRationalUnits.rat_units l E V p a g s L T m n hirr hpa hT hId hrk h01 h00 h11 hc hC
  have hsa : ∀ i, (s i).1 * a = a * (s i).1 := fun i => (hT i 0).2.1.eq
  have hTi : ∀ i j, (T i).1 j = (g i).1 ∘ₗ j ∘ₗ (s i).1 := fun i j => (hT i j).1
  set S0 := Submodule.span ℚ_[l] (L : Set (V →ₗ[ℚ_[l]] E)) with hS0
  let G' : Fin 5 → Module.End ℚ_[l] (W →ₗ[ℚ_[l]] E) :=
    Fin.lastCases (RightComp₂ a') (fun i => TwoSidedComp (g i).1 (s' i))
  let EW : Fin 4 → Fin 4 → Module.End ℚ_[l] (W →ₗ[ℚ_[l]] E) :=
    fun k k' => ((N k k' : ℚ_[l])⁻¹) • FreeAlgebra.lift ℤ G' (P k k')
  have hgen : ∀ q k (j : W →ₗ[ℚ_[l]] E), (Fin.lastCases (RightComp₂ a) (fun i => (T i).1) :
      Fin 5 → Module.End ℚ_[l] (V →ₗ[ℚ_[l]] E)) k (j ∘ₗ φ q) = (G' k j) ∘ₗ φ q := by
    intro q k j
    refine Fin.lastCases ?_ (fun i => ?_) k
    · simp only [Fin.lastCases_last, G', Rc_apply, LinearMap.comp_assoc, (hφ q).1]
    · simp only [Fin.lastCases_castSucc, G', Tw_apply, hTi, LinearMap.comp_assoc, (hφ q).2.1 i]
  have hA : ∀ k k' q (j : W →ₗ[ℚ_[l]] E), WordOperator T a P N k k' (j ∘ₗ φ q) = (EW k k' j) ∘ₗ φ q := by
    intro k k' q j
    let Φ : (W →ₗ[ℚ_[l]] E) →+ (V →ₗ[ℚ_[l]] E) :=
      { toFun := fun j => j ∘ₗ φ q
        map_zero' := LinearMap.zero_comp _
        map_add' := fun x y => LinearMap.add_comp _ _ _ }
    have h := lift_inter (Fin.lastCases (RightComp₂ a) (fun i => (T i).1)) G' Φ (fun k j => hgen q k j) (P k k') j
    simp only [WordOperator, evV, LinearMap.smul_apply, EW, LinearMap.smul_comp]
    rw [show j ∘ₗ φ q = Φ j from rfl, h]
    rfl
  have hB : ∀ j : W →ₗ[ℚ_[l]] E, (∀ q, j ∘ₗ φ q = 0) → j = 0 := by
    intro j hj
    have hle : ⨆ i, LinearMap.range (φ i) ≤ LinearMap.ker j := iSup_le fun q => by
      rintro _ ⟨v, rfl⟩
      rw [LinearMap.mem_ker, ← LinearMap.comp_apply, hj q, LinearMap.zero_apply]
    rw [hsurj, top_le_iff, LinearMap.ker_eq_top] at hle
    exact hle
  have hSaW : ∀ j : W →ₗ[ℚ_[l]] E, IsInSaturation L' j → ∀ k, IsInSaturation L' (G' k j) := by
    intro j hj k
    refine Fin.lastCases ?_ (fun i => ?_) k
    · simp only [Fin.lastCases_last, G', Rc_apply]
      exact sa_comp (fun j hj => (hL'st j hj).1) hj
    · simp only [Fin.lastCases_castSucc, G', Tw_apply]
      obtain ⟨M, hM, hMj⟩ := hj
      apply sa_zsmul hM
      have e1 : M • ((g i).1 ∘ₗ j ∘ₗ s' i) = (g i).1 ∘ₗ (M • j) ∘ₗ s' i := by
        rw [LinearMap.smul_comp, LinearMap.comp_smul]
      rw [e1]; exact (hL'st _ hMj).2 i
  let U : AddSubgroup (W →ₗ[ℚ_[l]] E) :=
    { carrier := {x | IsInSaturation L' x}
      add_mem' := fun hx hy => sa_add hx hy
      zero_mem' := ⟨1, one_ne_zero, by simp⟩
      neg_mem' := fun {x} hx => by
        obtain ⟨M, hM, h⟩ := hx
        exact ⟨M, hM, by rw [smul_neg]; exact L'.neg_mem h⟩ }
  have hEWU : ∀ k k' (j : W →ₗ[ℚ_[l]] E), IsInSaturation L' j → IsInSaturation L' (EW k k' j) := by
    intro k k' j hj
    have h1 : FreeAlgebra.lift ℤ G' (P k k') j ∈ U :=
      lift_pres G' U (fun k j hj => hSaW j hj k) (P k k') j hj
    have h2 := sa_rat ((N k k' : ℚ)⁻¹) h1
    simp only [EW, LinearMap.smul_apply]
    push_cast at h2
    exact h2
  have hD : ∀ j : W →ₗ[ℚ_[l]] E, IsInSaturation L' j → ∀ q, j ∘ₗ φ q ∈ S0 := by
    intro j hj q
    obtain ⟨M, hM, hMj⟩ := hj
    have h1 := (hφ q).2.2 _ hMj
    have hM' : (M : ℚ_[l]) ≠ 0 := Int.cast_ne_zero.mpr hM
    have e1 : j ∘ₗ φ q = (M : ℚ_[l])⁻¹ • ((M • j) ∘ₗ φ q) := by
      rw [← Int.cast_smul_eq_zsmul ℚ_[l], LinearMap.smul_comp, smul_smul, inv_mul_cancel₀ hM', one_smul]
    rw [e1]; exact S0.smul_mem _ h1
  have hR1 : ∀ x ∈ S0, ∀ k k' k'' k''', WordOperator T a P N k k' (WordOperator T a P N k'' k''' x) =
      if k' = k'' then WordOperator T a P N k k''' x else 0 := by
    intro x hx k k' k'' k'''
    induction hx using Submodule.span_induction with
    | mem j hj => exact R1 j ⟨1, one_ne_zero, by simpa using hj⟩ k k' k'' k'''
    | zero => simp
    | add x y _ _ hx hy => rw [map_add, map_add, hx, hy]; split_ifs <;> simp
    | smul c x _ hx => rw [map_smul, map_smul, hx]; split_ifs <;> simp
  have hR2 : ∀ x ∈ S0, ∑ k, WordOperator T a P N k k x = x := by
    intro x hx
    induction hx using Submodule.span_induction with
    | mem j hj => exact R2 j ⟨1, one_ne_zero, by simpa using hj⟩
    | zero => simp
    | add x y _ _ hx hy => simp only [map_add, Finset.sum_add_distrib, hx, hy]
    | smul c x _ hx => simp only [map_smul, ← Finset.smul_sum, hx]
  have hF1 : ∀ u : W →ₗ[ℚ_[l]] E, IsInSaturation L' u → ∀ k k' k'' k''',
      EW k k' (EW k'' k''' u) = if k' = k'' then EW k k''' u else 0 := by
    intro u hu k k' k'' k'''
    rw [← sub_eq_zero]
    apply hB
    intro q
    rw [LinearMap.sub_comp, ← hA, ← hA, hR1 _ (hD u hu q)]
    split_ifs <;> simp [hA]
  have hF2 : ∀ u : W →ₗ[ℚ_[l]] E, IsInSaturation L' u → ∑ k, EW k k u = u := by
    intro u hu
    rw [← sub_eq_zero]
    apply hB
    intro q
    have e1 : (∑ k, EW k k u) ∘ₗ φ q = ∑ k, (EW k k u) ∘ₗ φ q := (map_sum (⟨⟨fun j => j ∘ₗ φ q, LinearMap.zero_comp _⟩, fun x y => LinearMap.add_comp _ _ _⟩ :
        (W →ₗ[ℚ_[l]] E) →+ (V →ₗ[ℚ_[l]] E)) _ _)
    rw [LinearMap.sub_comp, e1]
    simp only [← hA]
    rw [hR2 _ (hD u hu q), sub_self]
  have _ : Fact (Irreducible (p.map (Int.castRingHom ℚ_[l]))) := ⟨hirr⟩
  let κl := κ (E := E) (K0 := ℚ_[l]) p a hpa
  have hκX : ∀ y : V →ₗ[ℚ_[l]] E, κl (AdjoinRoot.root _) y = y ∘ₗ a := by
    intro y
    rw [← AdjoinRoot.mk_X, κ_mk, Polynomial.map_X, aeval_X]
  have hG : ∀ k k' (c : AdjoinRoot (p.map (Int.castRingHom ℚ_[l]))) (x : V →ₗ[ℚ_[l]] E),
      WordOperator T a P N k k' (κl c x) = κl c (WordOperator T a P N k k' x) := by
    intro k k' c x
    obtain ⟨h, rfl⟩ := AdjoinRoot.mk_surjective c
    set H := aeval a (h.map (algebraMap ℚ_[l] ℚ_[l])) with hHdef
    have hHa : a * H = H * a := AnticommutingCommutant.comm_aeval a a rfl _
    have hHs : ∀ i, (s i).1 * H = H * (s i).1 := fun i => AnticommutingCommutant.comm_aeval a (s i).1 (hsa i) _
    have hcomm := lift_comm (Fin.lastCases (RightComp₂ a) (fun i => (T i).1)) (RightComp₂ (E := E) H) (fun k => by
      refine Fin.lastCases ?_ (fun i => ?_) k
      · refine LinearMap.ext fun y => LinearMap.ext fun v => ?_
        simp only [Fin.lastCases_last, Module.End.mul_apply, Rc_apply, LinearMap.comp_apply]
        rw [show a (H v) = H (a v) from congrArg (fun φ : Module.End ℚ_[l] V => φ v) hHa]
      · refine LinearMap.ext fun y => LinearMap.ext fun v => ?_
        simp only [Fin.lastCases_castSucc, Module.End.mul_apply, Rc_apply, hTi, LinearMap.comp_apply]
        rw [show (s i).1 (H v) = H ((s i).1 v) from congrArg (fun φ : Module.End ℚ_[l] V => φ v) (hHs i)]) (P k k')
    have e1 := congrArg (fun φ : Module.End ℚ_[l] (V →ₗ[ℚ_[l]] E) => φ x) hcomm
    simp only [Module.End.mul_apply] at e1
    show WordOperator T a P N k k' (RightComp₂ H x) = RightComp₂ H (WordOperator T a P N k k' x)
    simp only [WordOperator, evV, LinearMap.smul_apply]
    rw [e1, map_smul]
  have hH : ∀ k k' (j : W →ₗ[ℚ_[l]] E), EW k k' (j ∘ₗ a') = (EW k k' j) ∘ₗ a' := by
    intro k k' j
    rw [← sub_eq_zero]
    apply hB
    intro q
    rw [LinearMap.sub_comp, ← hA]
    have e1 : (j ∘ₗ a') ∘ₗ φ q = κl (AdjoinRoot.root _) (j ∘ₗ φ q) := by
      rw [hκX, LinearMap.comp_assoc, LinearMap.comp_assoc, (hφ q).1]
    rw [e1, hG, hA, hκX, LinearMap.comp_assoc, LinearMap.comp_assoc, (hφ q).1, sub_self]
  have hI : ∀ x ∈ S0, ∃ c, WordOperator T a P N 0 0 x = κl c (e 0) := by
    intro x hx
    induction hx using Submodule.span_induction with
    | mem j hj =>
      obtain ⟨f, hf⟩ := R3 j ⟨1, one_ne_zero, by simpa using hj⟩
      exact ⟨ιr l p f, by rw [hf, ← κ_ιr]⟩
    | zero => exact ⟨0, by simp⟩
    | add x y _ _ hx hy =>
      obtain ⟨c1, h1⟩ := hx
      obtain ⟨c2, h2⟩ := hy
      exact ⟨c1 + c2, by rw [map_add, h1, h2, map_add, LinearMap.add_apply]⟩
    | smul t x _ hx =>
      obtain ⟨c1, h1⟩ := hx
      refine ⟨algebraMap ℚ_[l] _ t * c1, ?_⟩
      rw [map_smul, h1, map_mul, Module.End.mul_apply, κ_alg]
      simp
  have hIu : ∀ c c' : AdjoinRoot (p.map (Int.castRingHom ℚ_[l])), κl c (e 0) = κl c' (e 0) → c = c' := by
    intro c c' h
    by_contra hne
    apply he0
    have h1 : κl (c - c') (e 0) = 0 := by rw [map_sub, LinearMap.sub_apply, h, sub_self]
    have h2 : κl ((c - c')⁻¹ * (c - c')) (e 0) = 0 := by
      rw [map_mul, Module.End.mul_apply, h1, map_zero]
    rwa [inv_mul_cancel₀ (sub_ne_zero.mpr hne), map_one, Module.End.one_apply] at h2
  have hex : ∀ (u : W →ₗ[ℚ_[l]] E) (q : Fin d), ∃ c : AdjoinRoot (p.map (Int.castRingHom ℚ_[l])),
      IsInSaturation L' u → WordOperator T a P N 0 0 (u ∘ₗ φ q) = κl c (e 0) := by
    intro u q
    by_cases hu : IsInSaturation L' u
    · obtain ⟨c, hc⟩ := hI _ (hD u hu q)
      exact ⟨c, fun _ => hc⟩
    · exact ⟨0, fun h => absurd h hu⟩
  choose Hf hHf using hex
  have hU1 : ∀ u, IsInSaturation L' u → EW 0 0 u = u → ∀ q, u ∘ₗ φ q = κl (Hf u q) (e 0) := by
    intro u hu hE q
    rw [← hHf u q hu, hA, hE]
  have hcs : ∀ (c : ℚ_[l]) (w : AdjoinRoot (p.map (Int.castRingHom ℚ_[l]))) (y : V →ₗ[ℚ_[l]] E),
      c • κl w y = κl (algebraMap ℚ_[l] _ c * w) y := by
    intro c w y
    rw [map_mul, Module.End.mul_apply, κ_alg, Algebra.algebraMap_self, RingHom.id_apply]
  obtain ⟨j0, hj0, hyp427⟩ : ∃ j ∈ L', j ≠ 0 := by
    by_contra h
    push Not at h
    exact hL'0 (eq_bot_iff.mpr fun j hj => (AddSubgroup.mem_bot).mpr (h j hj))
  have hj0Sa : IsInSaturation L' j0 := ⟨1, one_ne_zero, by simpa using hj0⟩
  obtain ⟨k0, hk0⟩ : ∃ k, EW k k j0 ≠ 0 := by
    by_contra h
    push Not at h
    apply hyp427
    rw [← hF2 j0 hj0Sa]
    exact Finset.sum_eq_zero fun k _ => h k
  have hv0Sa : IsInSaturation L' (EW 0 k0 j0) := hEWU 0 k0 j0 hj0Sa
  have hv0E : EW 0 0 (EW 0 k0 j0) = EW 0 k0 j0 := by rw [hF1 j0 hj0Sa]; simp
  have hv0ne : EW 0 k0 j0 ≠ 0 := by
    intro h0
    apply hk0
    have h1 := hF1 j0 hj0Sa k0 0 0 k0
    rw [if_pos rfl, h0, map_zero] at h1
    exact h1.symm
  let Φ : Fin d → (W →ₗ[ℚ_[l]] E) →ₗ[ℚ_[l]] (V →ₗ[ℚ_[l]] E) := fun q =>
    { toFun := fun j => j ∘ₗ φ q
      map_add' := fun _ _ => LinearMap.add_comp _ _ _
      map_smul' := fun _ _ => LinearMap.smul_comp _ _ _ }
  obtain ⟨cF, hcF1, v1, hv1, hcF2⟩ := AnticommutingCoefficientChoice.choose_c p κl hcs (e 0) hIu Φ hB (RightComp₂ (E := E) a')
    (fun q j => by
      show (j ∘ₗ a') ∘ₗ φ q = κl (AdjoinRoot.root _) (j ∘ₗ φ q)
      rw [hκX, LinearMap.comp_assoc, LinearMap.comp_assoc, (hφ q).1])
    L' hId' (fun j hj => sa_comp (fun j hj => (hL'st j hj).1) hj)
    (fun v => IsInSaturation L' v ∧ EW 0 0 v = v) Hf (fun v hv => ⟨hv.1, fun q => hU1 v hv.1 hv.2 q⟩)
    (EW 0 k0 j0) ⟨hv0Sa, hv0E⟩ hv0ne
  choose c hc using fun q => AdjoinRoot.mk_surjective (cF q)
  have hθ : ∀ j : W →ₗ[ℚ_[l]] E, j ∘ₗ (∑ q, φ q ∘ₗ aeval a (c q)) = ∑ q, κl (cF q) (j ∘ₗ φ q) := by
    intro j
    have e1 : j ∘ₗ (∑ q, φ q ∘ₗ aeval a (c q)) = ∑ q, j ∘ₗ (φ q ∘ₗ aeval a (c q)) :=
      map_sum (⟨⟨fun f => j ∘ₗ f, LinearMap.comp_zero _⟩, fun x y => LinearMap.comp_add _ _ _⟩ :
        (V →ₗ[ℚ_[l]] W) →+ (V →ₗ[ℚ_[l]] E)) _ _
    rw [e1]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [← hc q, κ_mk, Algebra.algebraMap_self, Polynomial.map_id, LinearMap.comp_assoc]
  have hθ1 : ∀ v, IsInSaturation L' v → EW 0 0 v = v →
      v ∘ₗ (∑ q, φ q ∘ₗ aeval a (c q)) = κl (∑ q, Hf v q * cF q) (e 0) := by
    intro v hv hvE
    rw [hθ, map_sum, LinearMap.sum_apply]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [hU1 v hv hvE q, ← Module.End.mul_apply, ← map_mul, mul_comm]
  have hsaκr : ∀ (f : AdjoinRoot (p.map (Int.castRingHom ℚ))) (x : V →ₗ[ℚ_[l]] E), IsInSaturation L x →
      IsInSaturation L (κ (E := E) (K0 := ℚ) p a hpa f x) := by
    intro f x hx
    let LQ0 : AddSubgroup (V →ₗ[ℚ_[l]] E) :=
      { carrier := {x | IsInSaturation L x}
        add_mem' := fun hx hy => sa_add hx hy
        zero_mem' := ⟨1, one_ne_zero, by simp⟩
        neg_mem' := fun {x} hx => by
          obtain ⟨M, hM, h⟩ := hx
          exact ⟨M, hM, by rw [smul_neg]; exact L.neg_mem h⟩ }
    obtain ⟨r, rfl⟩ := AdjoinRoot.mk_surjective f
    rw [κ_mk]
    exact comp_aeval_mem (K0 := ℚ) a LQ0 (fun x hx => sa_comp (fun j hj => ((hT 0 j).2.2 hj).2) hx)
      (fun c x hx => by rw [eq_ratCast (algebraMap ℚ ℚ_[l]) c]; exact sa_rat c hx) r x hx
  have hsum_sa : ∀ (F : Fin 4 → V →ₗ[ℚ_[l]] E), (∀ k, IsInSaturation L (F k)) → IsInSaturation L (∑ k, F k) := by
    intro F hF
    induction (Finset.univ : Finset (Fin 4)) using Finset.induction_on with
    | empty => exact ⟨1, one_ne_zero, by simp⟩
    | insert k s hk ih => rw [Finset.sum_insert hk]; exact sa_add (hF k) ih
  have hSaψ : ∀ w, IsInSaturation L' w → IsInSaturation L (w ∘ₗ (∑ q, φ q ∘ₗ aeval a (c q))) := by
    intro w hw
    have hdec : w = ∑ k, EW k 0 (EW 0 k w) := by
      conv_lhs => rw [← hF2 w hw]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [hF1 w hw]; simp
    have e1 : w ∘ₗ (∑ q, φ q ∘ₗ aeval a (c q)) = ∑ k, (EW k 0 (EW 0 k w)) ∘ₗ (∑ q, φ q ∘ₗ aeval a (c q)) := by
      conv_lhs => rw [hdec]
      exact map_sum (⟨⟨fun j => j ∘ₗ (∑ q, φ q ∘ₗ aeval a (c q)), LinearMap.zero_comp _⟩,
        fun x y => LinearMap.add_comp _ _ _⟩ : (W →ₗ[ℚ_[l]] E) →+ (V →ₗ[ℚ_[l]] E)) _ _
    rw [e1]
    apply hsum_sa
    intro k
    have hv : IsInSaturation L' (EW 0 k w) := hEWU 0 k w hw
    have hvE : EW 0 0 (EW 0 k w) = EW 0 k w := by rw [hF1 w hw]; simp
    have e2 : (EW k 0 (EW 0 k w)) ∘ₗ (∑ q, φ q ∘ₗ aeval a (c q)) =
        WordOperator T a P N k 0 ((EW 0 k w) ∘ₗ (∑ q, φ q ∘ₗ aeval a (c q))) := by
      rw [hθ, hθ, map_sum]
      refine Finset.sum_congr rfl fun q _ => ?_
      rw [← hA, hG]
    rw [e2, hθ1 _ hv hvE]
    obtain ⟨ν, hν⟩ := hcF1 _ ⟨hv, hvE⟩
    rw [hν]
    show IsInSaturation L (WordOperator T a P N k 0 (κ (E := E) (K0 := ℚ_[l]) p a hpa (ιr l p ν) (e 0)))
    rw [κ_ιr, R4]
    exact hsaκr ν _ (he k)
  have hψ0 : ∑ q, φ q ∘ₗ aeval a (c q) ≠ 0 := by
    intro h0
    have h1 := hθ1 v1 hv1.1 hv1.2
    rw [h0, LinearMap.comp_zero, hcF2, map_one, Module.End.one_apply] at h1
    exact he0 h1.symm
  exact ⟨c, hψ0, fun j hj => hSaψ j ⟨1, one_ne_zero, by simpa using hj⟩⟩

end AnticommutingDimensionCount
end PadicSections.G.LocalCurveModels
