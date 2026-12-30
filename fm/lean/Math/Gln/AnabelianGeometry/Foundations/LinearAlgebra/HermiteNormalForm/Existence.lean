import Gln.AnabelianGeometry.Foundations.LinearAlgebra.HermiteNormalForm.Uniqueness
noncomputable section
open Classical Polynomial Matrix
namespace PadicSections.G.FunctionFieldLanglands.OrbitSumCombinatorics

section
variable {k : Type} [Field k]

theorem mulVec_eq_sum_smul_column₂ {r : ℕ} (H : Matrix (Fin r) (Fin r) k[X]) (c : Fin r → k[X]) :
    H *ᵥ c = ∑ j, c j • (fun i => H i j) := by
  funext i
  simp [Matrix.mulVec, dotProduct, Finset.sum_apply, mul_comm]

theorem range_toLin_le_of_columns_mem {r : ℕ} (H : Matrix (Fin r) (Fin r) k[X]) (L : Submodule k[X] (Fin r → k[X]))
    (h : ∀ j, (fun i => H i j) ∈ L) : LinearMap.range (Matrix.toLin' H) ≤ L := by
  rintro _ ⟨c, rfl⟩
  rw [Matrix.toLin'_apply, mulVec_eq_sum_smul_column₂]
  exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (h j)

theorem exists_hermiteNormalForm_range_eq : ∀ (r : ℕ) (L : Submodule k[X] (Fin r → k[X])),
    (∃ d : k[X], d ≠ 0 ∧ ∀ v : Fin r → k[X], d • v ∈ L) → ∃ H, IsHermiteNormalForm₂ H ∧ LinearMap.range (Matrix.toLin' H) = L := by
  intro r
  induction r with
  | zero =>
    intro L _
    refine ⟨0, fun i => i.elim0, ?_⟩
    ext x
    have : x = 0 := Subsingleton.elim _ _
    rw [this]
    exact ⟨fun _ => L.zero_mem, fun _ => Submodule.zero_mem _⟩
  | succ n ih =>
    intro L ⟨d, hd, hdL⟩
    obtain ⟨H'', hH'', hR''⟩ := ih (L.map (LinearMap.funLeft k[X] k[X] Fin.succ))
      ⟨d, hd, fun w => ⟨d • Fin.cons 0 w, hdL _, by
        funext i
        simp [LinearMap.funLeft_apply]⟩⟩
    let I : Ideal k[X] := L.comap (LinearMap.single k[X] (fun _ : Fin (n+1) => k[X]) 0)
    have memI0 : ∀ a, a ∈ I ↔ Pi.single 0 a ∈ L := fun a => by
      simp [I, Submodule.mem_comap, LinearMap.single_apply]
    set g := Submodule.IsPrincipal.generator I with hg
    have hgI : g ∈ I := Submodule.IsPrincipal.generator_mem I
    have hdI : d ∈ I := by
      rw [memI0]
      have := hdL (Pi.single 0 1)
      have e : d • (Pi.single 0 1 : Fin (n+1) → k[X]) = Pi.single 0 d := by
        funext i
        by_cases hi : i = 0
        · subst hi; simp
        · simp [Pi.single_eq_of_ne hi]
      rwa [e] at this
    have hg0 : g ≠ 0 := by
      intro h0
      obtain ⟨s, hs⟩ := (Submodule.IsPrincipal.mem_iff_eq_smul_generator I).1 hdI
      rw [← hg, h0, smul_zero] at hs
      exact hd hs
    set d0 := g * C g.leadingCoeff⁻¹ with hd0
    have hm : d0.Monic := Polynomial.monic_mul_leadingCoeff_inv hg0
    have hd00 : d0 ≠ 0 := hm.ne_zero
    have hgd : g = d0 * C g.leadingCoeff := by
      rw [hd0, mul_assoc, ← C_mul, inv_mul_cancel₀ (leadingCoeff_ne_zero.2 hg0), C_1, mul_one]
    have memI : ∀ a, Pi.single 0 a ∈ L ↔ d0 ∣ a := by
      intro a
      rw [← memI0]
      constructor
      · intro ha
        obtain ⟨s, hs⟩ := (Submodule.IsPrincipal.mem_iff_eq_smul_generator I).1 ha
        rw [hs, ← hg, smul_eq_mul, hgd]
        exact ⟨C g.leadingCoeff * s, by ring⟩
      · rintro ⟨t, rfl⟩
        have : d0 * t = (C g.leadingCoeff⁻¹ * t) • g := by rw [smul_eq_mul, hd0]; ring
        rw [this]
        exact Submodule.smul_mem _ _ hgI
    have hcol : ∀ j : Fin n, ∃ v ∈ L, LinearMap.funLeft k[X] k[X] Fin.succ v = fun i => H'' i j := by
      intro j
      have := column_mem_range_toLin H'' j
      rw [hR''] at this
      obtain ⟨v, hv, hv'⟩ := this
      exact ⟨v, hv, hv'⟩
    choose v hvL hvt using hcol
    obtain ⟨H, hH0, hHS⟩ : ∃ H : Matrix (Fin (n+1)) (Fin (n+1)) k[X],
        (∀ j, H 0 j = (Fin.cons d0 (fun j => v j 0 % d0) : Fin (n+1) → k[X]) j) ∧
        ∀ i j, H i.succ j = (Fin.cons 0 (H'' i) : Fin (n+1) → k[X]) j :=
      ⟨Matrix.of (Fin.cons (Fin.cons d0 (fun j => v j 0 % d0) : Fin (n+1) → k[X])
        (fun i => (Fin.cons 0 (H'' i) : Fin (n+1) → k[X]))), fun j => rfl, fun i j => rfl⟩
    have e00 : H 0 0 = d0 := by rw [hH0]; rfl
    have e0s : ∀ j : Fin n, H 0 j.succ = v j 0 % d0 := fun j => by rw [hH0]; rfl
    have es0 : ∀ i : Fin n, H i.succ 0 = 0 := fun i => by rw [hHS]; rfl
    have ess : ∀ i j : Fin n, H i.succ j.succ = H'' i j := fun i j => by rw [hHS]; rfl
    have hHn : IsHermiteNormalForm₂ H := by
      intro i
      refine Fin.cases ?_ (fun i => ?_) i
      · refine ⟨by rw [e00]; exact hm, fun j => ⟨fun hj => absurd hj (Fin.not_lt_zero j), fun hj => ?_⟩⟩
        refine Fin.cases (fun h => absurd h (lt_irrefl _)) (fun j _ => ?_) j hj
        rw [e0s, e00]
        exact Polynomial.degree_mod_lt _ hd00
      · refine ⟨by rw [ess]; exact (hH'' i).1, fun j => ?_⟩
        refine Fin.cases ?_ (fun j => ?_) j
        · exact ⟨fun _ => es0 i, fun hj => absurd hj (Fin.not_lt_zero _)⟩
        · refine ⟨fun hj => ?_, fun hj => ?_⟩
          · rw [ess]; exact ((hH'' i).2 j).1 (Fin.succ_lt_succ_iff.1 hj)
          · rw [ess, ess]; exact ((hH'' i).2 j).2 (Fin.succ_lt_succ_iff.1 hj)
    have hsub : H.submatrix Fin.succ Fin.succ = H'' := by
      exact Matrix.ext fun i j => ess i j
    have colL : ∀ j, (fun i => H i j) ∈ L := by
      intro j
      refine Fin.cases ?_ (fun j => ?_) j
      · have e : (fun i => H i 0) = Pi.single 0 d0 := by
          funext i
          refine Fin.cases ?_ (fun i => ?_) i
          · simp [e00]
          · rw [es0, Pi.single_eq_of_ne (Fin.succ_ne_zero i)]
        rw [e, memI]
      · have e : (fun i => H i j.succ) = v j - (v j 0 / d0) • Pi.single 0 d0 := by
          funext i
          refine Fin.cases ?_ (fun i => ?_) i
          · simp only [e0s, Pi.sub_apply, Pi.smul_apply, Pi.single_eq_same, smul_eq_mul]
            rw [EuclideanDomain.mod_eq_sub_mul_div]
            ring
          · have := congrFun (hvt j) i
            rw [LinearMap.funLeft_apply] at this
            simp [ess, this, Pi.single_eq_of_ne (Fin.succ_ne_zero i)]
        rw [e]
        exact Submodule.sub_mem _ (hvL j) (Submodule.smul_mem _ _ ((memI d0).2 dvd_rfl))
    have hle := range_toLin_le_of_columns_mem H L colL
    refine ⟨H, hHn, le_antisymm hle fun x hx => ?_⟩
    have ht : LinearMap.funLeft k[X] k[X] Fin.succ x ∈ LinearMap.range (Matrix.toLin' H'') := by
      rw [hR'']
      exact ⟨x, hx, rfl⟩
    obtain ⟨c', hc'⟩ := ht
    rw [Matrix.toLin'_apply] at hc'
    have hz : x - H *ᵥ Fin.cons 0 c' ∈ L := Submodule.sub_mem _ hx (hle ⟨_, rfl⟩)
    have hzs : x - H *ᵥ Fin.cons 0 c' = Pi.single 0 ((x - H *ᵥ Fin.cons 0 c') 0) := by
      funext i
      refine Fin.cases ?_ (fun i => ?_) i
      · simp
      · rw [Pi.single_eq_of_ne (Fin.succ_ne_zero i), Pi.sub_apply, mulVec_apply_succ_eq_submatrix_mulVec_tail H es0, hsub,
          Fin.tail_cons, hc', LinearMap.funLeft_apply, sub_self]
    rw [hzs, memI] at hz
    obtain ⟨c0, hc0⟩ := hz
    refine ⟨Fin.cons c0 c', ?_⟩
    rw [Matrix.toLin'_apply]
    have hcs : (Fin.cons c0 c' : Fin (n+1) → k[X]) = Fin.cons 0 c' + Pi.single 0 c0 := by
      funext i
      refine Fin.cases ?_ (fun i => ?_) i
      · simp
      · simp [Pi.single_eq_of_ne (Fin.succ_ne_zero i)]
    have hs0 : H *ᵥ (Pi.single 0 c0 : Fin (n+1) → k[X]) = Pi.single 0 (d0 * c0) := by
      funext i
      refine Fin.cases ?_ (fun i => ?_) i
      · rw [mulVec_apply_zero_eq_add_sum_succ]
        simp [e00, Pi.single_eq_of_ne (Fin.succ_ne_zero _)]
      · rw [mulVec_apply_succ_eq_submatrix_mulVec_tail H es0, Pi.single_eq_of_ne (Fin.succ_ne_zero i)]
        have : Fin.tail (Pi.single (0 : Fin (n+1)) c0 : Fin (n+1) → k[X]) = 0 := by
          funext j
          exact Pi.single_eq_of_ne (Fin.succ_ne_zero j) c0
        rw [this, Matrix.mulVec_zero]
        rfl
    rw [hcs, Matrix.mulVec_add, hs0, ← hc0, ← hzs]
    abel

end
