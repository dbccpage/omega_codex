import Gln.AutomorphicForms.UnramifiedPlaces.PotentialAutomorphy.BasedRings.NewtonPolytopeWidths

open Filter Topology
open scoped Classical ComplexConjugate

noncomputable section
namespace UnramifiedPlaces.PotentialAutomorphy.GoodPlace

def Van {ι : Type} [Fintype ι] (K : ℕ) (α : ι → ℂ) (ζ : ℂ) : Prop :=
  ∃ κ : ι → ℤ, κ ≠ 0 ∧ ∑ i, κ i = 0 ∧ (∀ i, |κ i| ≤ K) ∧ (∏ i, α i ^ κ i = 1 ∨ ∏ i, α i ^ κ i = ζ)

section
variable {ι ι' : Type} [Fintype ι] [Fintype ι'] {K : ℕ} {ζ : ℂ}

theorem exists_equiv {f : ι → ℂ} {g : ι' → ℂ} (h : Finset.univ.val.map f = Finset.univ.val.map g) :
    ∃ e : ι ≃ ι', ∀ i, g (e i) = f i := by
  have k : ∀ c, Fintype.card {a // f a = c} = Fintype.card {b // g b = c} := fun c => by
    have h1 := congrArg (Multiset.count c) h
    rw [Multiset.count_map, Multiset.count_map] at h1
    rw [Fintype.card_subtype, Fintype.card_subtype, Finset.card_def, Finset.card_def, Finset.filter_val, Finset.filter_val]
    simpa only [eq_comm] using h1
  exact ⟨Equiv.ofFiberEquiv fun c => Fintype.equivOfCardEq (k c), Equiv.ofFiberEquiv_map _⟩

theorem Van.perm {f : ι → ℂ} {g : ι' → ℂ} (h : Finset.univ.val.map f = Finset.univ.val.map g) (hv : Van K g ζ) : Van K f ζ := by
  obtain ⟨e, he⟩ := exists_equiv h
  obtain ⟨κ, h0, h1, h2, h3⟩ := hv
  have p : ∏ i, f i ^ κ (e i) = ∏ i, g i ^ κ i := Fintype.prod_equiv e _ _ fun i => by rw [he]
  refine ⟨fun i => κ (e i), fun c => h0 (funext fun j => ?_), (Equiv.sum_comp e κ).trans h1, fun i => h2 _, by rwa [p]⟩
  simpa using congrFun c (e.symm j)

theorem prod_zpow_sum {u : ℂ} (hu : u ≠ 0) (κ : ι → ℤ) (s : Finset ι) : ∏ i ∈ s, u ^ κ i = u ^ ∑ i ∈ s, κ i := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s h ih => rw [Finset.prod_insert h, Finset.sum_insert h, ih, zpow_add₀ hu]

theorem Van.scale {f : ι → ℂ} {u : ℂ} (hu : u ≠ 0) (hv : Van K f ζ) : Van K (fun i => f i * u) ζ := by
  obtain ⟨κ, h0, h1, h2, h3⟩ := hv
  refine ⟨κ, h0, h1, h2, ?_⟩
  simp only [mul_zpow]
  rwa [Finset.prod_mul_distrib, prod_zpow_sum hu, h1, zpow_zero, mul_one]

theorem Van.lim {𝒰 : Ultrafilter ℕ} {α : ℕ → ι → ℂ} {β : ι → ℂ} {χ : ℕ → ℂ} (hβ : ∀ l, β l ≠ 0)
    (hα : ∀ l, Tendsto (α · l) 𝒰 (𝓝 (β l))) (hχ : Tendsto χ 𝒰 (𝓝 ζ)) (hv : ∀ᶠ i in (𝒰 : Filter ℕ), Van K (α i) (χ i)) : Van K β ζ := by
  have fin : {κ : ι → ℤ | ∀ l, κ l ∈ Set.Icc (-(K : ℤ)) K}.Finite := Set.Finite.pi' fun _ => Set.finite_Icc _ _
  have e : ∀ᶠ i in (𝒰 : Filter ℕ), ∃ κ ∈ {κ : ι → ℤ | ∀ l, κ l ∈ Set.Icc (-(K : ℤ)) K},
      (κ ≠ 0 ∧ ∑ l, κ l = 0) ∧ (∏ l, α i l ^ κ l = 1 ∨ ∏ l, α i l ^ κ l = χ i) :=
    hv.mono fun i ⟨κ, h0, h1, h2, h3⟩ => ⟨κ, fun l => abs_le.1 (h2 l), ⟨h0, h1⟩, h3⟩
  obtain ⟨κ, h2, h⟩ := (Ultrafilter.eventually_exists_mem_iff fin).1 e
  obtain ⟨-, ⟨h0, h1⟩, -⟩ := h.exists
  have t : Tendsto (fun i => ∏ l, α i l ^ κ l) 𝒰 (𝓝 (∏ l, β l ^ κ l)) :=
    tendsto_finset_prod _ fun l _ => (hα l).zpow₀ _ (Or.inl (hβ l))
  refine ⟨κ, h0, h1, fun l => abs_le.2 (h2 l), ?_⟩
  rcases Ultrafilter.eventually_or.1 (h.mono fun i hi => hi.2) with h3 | h3
  · exact Or.inl (tendsto_nhds_unique (t.congr' h3) tendsto_const_nhds)
  · exact Or.inr (tendsto_nhds_unique (t.congr' h3) hχ)

theorem exists_mult (α : ι → ℂ) (ρ : Multiset ℂ) (h : ρ ⊆ Finset.univ.val.map α) :
    ∃ m : ι → ℕ, ∑ i, m i = ρ.card ∧ ∏ i, α i ^ m i = ρ.prod ∧ ∀ i, m i ≠ 0 → α i ∈ ρ := by
  induction ρ using Multiset.induction_on with
  | empty => exact ⟨0, by simp, by simp, by simp⟩
  | cons y ρ ih =>
    obtain ⟨m, h1, h2, h3⟩ := ih fun z hz => h (Multiset.mem_cons_of_mem hz)
    obtain ⟨j, -, rfl⟩ := Multiset.mem_map.1 (h (Multiset.mem_cons_self y ρ))
    refine ⟨fun i => m i + if i = j then 1 else 0, ?_, ?_, fun i hi => ?_⟩
    · simp [Finset.sum_add_distrib, h1]
    · simp only [pow_add, pow_ite, pow_one, pow_zero]
      rw [Finset.prod_mul_distrib, h2, Finset.prod_ite_eq', if_pos (Finset.mem_univ _), Multiset.prod_cons, mul_comm]
    · by_cases e : i = j
      · rw [e]; exact Multiset.mem_cons_self _ _
      · exact Multiset.mem_cons_of_mem (h3 i (by simpa [e] using hi))

theorem van_bad {n h' B : ℕ} (hn : 1 ≤ n) (k1 : h' ≤ K) (k2 : n * B ≤ K) {a ρ : Multiset ℂ} (ha : a.card = n) (hu : ∀ y ∈ a, ‖y‖ = 1)
    (sub : ρ ⊆ a) (d0 : 0 < ρ.card) (dB : ρ.card ≤ B) (bad : ¬(Gen h' a ∧ a ⊆ ρ)) (α : ι → ℂ) (hα : Finset.univ.val.map α = a) :
    Van K α (ρ.prod ^ n / a.prod ^ ρ.card) := by
  by_cases hg : Gen h' a
  · subst hα
    obtain ⟨m, h1, h2, h3⟩ := exists_mult α ρ sub
    have c : Fintype.card ι = n := by simpa using ha
    have nz : ∀ i, α i ≠ 0 := fun i e => by
      have := hu _ (Multiset.mem_map_of_mem α (Finset.mem_univ_val i))
      simp [e] at this
    refine ⟨fun i => ((m i * n : ℕ) : ℤ) - (ρ.card : ℕ), fun e => bad ⟨hg, fun y hy => ?_⟩, ?_, fun i => ?_, Or.inr ?_⟩
    · obtain ⟨i, -, rfl⟩ := Multiset.mem_map.1 hy
      refine h3 i fun e2 => ?_
      have := congrFun e i
      simp only [e2, Pi.zero_apply] at this
      omega
    · rw [Finset.sum_sub_distrib, ← Nat.cast_sum, ← Finset.sum_mul, h1, Finset.sum_const, Finset.card_univ, c, nsmul_eq_mul]
      push_cast
      ring
    · have l1 : m i ≤ ρ.card := h1 ▸ Finset.single_le_sum (f := m) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
      have l2 : m i * n ≤ n * B := by rw [mul_comm]; exact Nat.mul_le_mul_left _ (l1.trans dB)
      have l3 : B ≤ n * B := Nat.le_mul_of_pos_left _ hn
      rw [abs_le]
      dsimp only
      generalize m i * n = t at l2 ⊢
      constructor <;> omega
    · rw [← h2, ← Finset.prod_pow, ← Finset.prod_eq_multiset_prod, ← Finset.prod_pow, ← Finset.prod_div_distrib]
      exact Finset.prod_congr rfl fun i _ => by rw [zpow_sub₀ (nz i), zpow_natCast, zpow_natCast, pow_mul]
  · by_contra c
    refine hg fun k β hβ κ h0 h1 h2 h3 => c (Van.perm (hα.trans hβ.symm) ⟨κ, h0, h1, fun i => (h2 i).trans ?_, Or.inl h3⟩)
    exact_mod_cast k1
end

open MvPolynomial in
def mo {n : ℕ} (K : ℕ) (κ : Fin n → ℤ) : MvPolynomial (Fin n) ℤ := ∏ i, X i ^ (κ i + K).toNat
def box (n K : ℕ) : Finset (Fin n → ℤ) := (Fintype.piFinset fun _ => Finset.Icc (-(K : ℤ)) K).filter fun κ => κ ≠ 0 ∧ ∑ i, κ i = 0
def boxMonomialPoly (n K : ℕ) : Polynomial (MvPolynomial (Fin n) ℤ) :=
  ∏ κ ∈ box n K, Polynomial.C (mo K 0 - mo K κ) * (Polynomial.C (mo K 0) * Polynomial.X - Polynomial.C (mo K κ))

variable {n K : ℕ}

theorem mem_box {κ : Fin n → ℤ} : κ ∈ box n K ↔ (∀ i, |κ i| ≤ K) ∧ κ ≠ 0 ∧ ∑ i, κ i = 0 := by
  simp only [box, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_Icc, abs_le]

theorem box_perm {κ : Fin n → ℤ} (σ : Equiv.Perm (Fin n)) (h : κ ∈ box n K) : κ ∘ σ ∈ box n K := by
  obtain ⟨h2, h0, h1⟩ := mem_box.1 h
  refine mem_box.2 ⟨fun i => h2 _, fun c => h0 (funext fun j => ?_), (Equiv.sum_comp σ κ).trans h1⟩
  simpa using congrFun c (σ.symm j)

theorem rename_shiftedMonomial (σ : Equiv.Perm (Fin n)) (κ : Fin n → ℤ) : MvPolynomial.rename σ (mo K κ) = mo K (κ ∘ σ.symm) := by
  rw [mo, mo, map_prod]
  exact Fintype.prod_equiv σ _ _ fun i => by simp

theorem isSymmetric_coeff_boxMonomialPoly (c : ℕ) : ((boxMonomialPoly n K).coeff c).IsSymmetric := fun σ => by
  have e : (boxMonomialPoly n K).map (MvPolynomial.rename σ : MvPolynomial (Fin n) ℤ →ₐ[ℤ] MvPolynomial (Fin n) ℤ).toRingHom = boxMonomialPoly n K := by
    rw [boxMonomialPoly, Polynomial.map_prod]
    refine Finset.prod_nbij' (fun κ => κ ∘ σ.symm) (fun κ => κ ∘ σ) (fun κ h => box_perm σ.symm h) (fun κ h => box_perm σ h)
      (fun κ _ => funext fun i => by simp) (fun κ _ => funext fun i => by simp) fun κ _ => ?_
    have e0 : MvPolynomial.rename σ (mo K (0 : Fin n → ℤ)) = mo K 0 := rename_shiftedMonomial σ 0
    simp [rename_shiftedMonomial σ κ, e0]
  have := congrArg (Polynomial.coeff · c) e
  simpa using this

theorem eval_boxMonomialPoly {R : Type} [CommRing R] (g : MvPolynomial (Fin n) ℤ →+* R) (ζ : R) :
    ∑ c ∈ Finset.range ((boxMonomialPoly n K).natDegree + 1), g ((boxMonomialPoly n K).coeff c) * ζ ^ c
      = ∏ κ ∈ box n K, (g (mo K 0) - g (mo K κ)) * (g (mo K 0) * ζ - g (mo K κ)) := by
  rw [← Polynomial.eval₂_eq_sum_range, boxMonomialPoly, Polynomial.eval₂_finsetProd]
  refine Finset.prod_congr rfl fun κ _ => ?_
  rw [Polynomial.eval₂_mul, Polynomial.eval₂_C, Polynomial.eval₂_sub, Polynomial.eval₂_mul, Polynomial.eval₂_C, Polynomial.eval₂_C,
    Polynomial.eval₂_X, map_sub]

theorem laurent_map_mo_eq_single (g : MvPolynomial (Fin n) ℤ →+* LaurentPolynomialRing n) (hg : ∀ i, g (MvPolynomial.X i) = tX i) (κ : Fin n → ℤ) :
    g (mo K κ) = AddMonoidAlgebra.single (fun i => (((κ i + K).toNat : ℕ) : ℤ)) 1 := by
  rw [mo, map_prod]
  simp only [map_pow, hg, tX, AddMonoidAlgebra.single_pow, AddMonoidAlgebra.prod_single, one_pow, Finset.prod_const_one]
  congr 1
  funext j
  simp only [Finset.sum_apply, Pi.smul_apply, Pi.single_apply, smul_ite, smul_zero, Finset.sum_ite_eq, Finset.mem_univ, if_true]
  rw [nsmul_eq_mul, mul_one]

theorem map_shiftedMonomial_eq_mul_prod_zpow (g : MvPolynomial (Fin n) ℤ →+* ℂ) {α : Fin n → ℂ} (hg : ∀ i, g (MvPolynomial.X i) = α i) (nz : ∀ i, α i ≠ 0)
    {κ : Fin n → ℤ} (h : ∀ i, |κ i| ≤ K) : g (mo K κ) = g (mo K 0) * ∏ i, α i ^ κ i := by
  rw [mo, mo, map_prod, map_prod, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [map_pow, map_pow, hg, ← zpow_natCast, ← zpow_natCast, ← zpow_add₀ (nz i)]
  congr 1
  have := abs_le.1 (h i)
  simp only [Pi.zero_apply]
  omega

theorem exists_E (n K : ℕ) : ∃ (m : ℕ) (f : ℕ → MvPolynomial (Fin n) ℤ), (∀ c, (f c).IsSymmetric) ∧
    (∀ g : MvPolynomial (Fin n) ℤ →+* LaurentPolynomialRing n, (∀ i, g (MvPolynomial.X i) = tX i) → ∑ c ∈ Finset.range m, g (f c) ≠ 0) ∧
    ∀ (g : MvPolynomial (Fin n) ℤ →+* ℂ) (α : Fin n → ℂ) (ζ : ℂ), (∀ i, g (MvPolynomial.X i) = α i) → (∀ i, α i ≠ 0) → Van K α ζ →
      ∑ c ∈ Finset.range m, g (f c) * ζ ^ c = 0 := by
  refine ⟨(boxMonomialPoly n K).natDegree + 1, (boxMonomialPoly n K).coeff, isSymmetric_coeff_boxMonomialPoly, fun g hg => ?_, fun g α ζ hg nz ⟨κ, h0, h1, h2, h3⟩ => ?_⟩
  · have e := eval_boxMonomialPoly (K := K) g 1
    simp only [one_pow, mul_one] at e
    rw [e]
    refine Finset.prod_ne_zero_iff.2 fun κ hκ => mul_self_ne_zero.2 (sub_ne_zero.2 fun c => ?_)
    obtain ⟨h2, h0, -⟩ := mem_box.1 hκ
    rw [laurent_map_mo_eq_single g hg, laurent_map_mo_eq_single g hg] at c
    have c2 := (AddMonoidAlgebra.single_left_inj (one_ne_zero (α := ℂ))).1 c
    refine h0 (funext fun i => ?_)
    have c3 := congrFun c2 i
    have := abs_le.1 (h2 i)
    simp only [Pi.zero_apply] at c3 ⊢
    omega
  · rw [eval_boxMonomialPoly]
    refine Finset.prod_eq_zero (mem_box.2 ⟨h2, h0, h1⟩) ?_
    rw [map_shiftedMonomial_eq_mul_prod_zpow g hg nz h2]
    rcases h3 with h3 | h3 <;> simp [h3]

open Width in
theorem exists_s {D : Based n} {𝒬 Ψ Γ H g} (W : Based.Weyl (D := D) 𝒬 Ψ Γ H g) (K : ℕ) :
    ∃ (m : ℕ) (s : ℕ → D.A), ∑ c ∈ Finset.range m, Ψ.φ (s c) ≠ 0 ∧ ∀ (Q : D.Point) (ζ : ℂ),
      (∀ α : Fin n → UnitAddCircle, Q.wt D.x = Finset.univ.val.map α → Van K (fun i => circlePoint₂ (α i)) ζ) →
      ∑ c ∈ Finset.range m, Q.tr (s c) * ζ ^ c = 0 := by
  obtain ⟨m, f, f1, f2, f3⟩ := exists_E n K
  obtain ⟨δ, d1, d2⟩ := W.value
  let G : MvPolynomial (Fin n) ℤ →+* LaurentPolynomialRing n := (MvPolynomial.aeval tX : MvPolynomial (Fin n) ℤ →ₐ[ℤ] LaurentPolynomialRing n).toRingHom
  have hG : ∀ i, G (MvPolynomial.X i) = tX i := fun i => MvPolynomial.aeval_X _ _
  have den : ∀ k : ℕ, ∃ r, Ψ.φ r ≠ 0 ∧ ∀ c, ∃ r', c < k → Ψ.φ r' = G (f c) * Ψ.φ r := by
    intro k
    induction k with
    | zero => exact ⟨1, by simp, fun c => ⟨0, fun h => absurd h (Nat.not_lt_zero c)⟩⟩
    | succ k ih =>
      obtain ⟨r, h1, h2⟩ := ih
      obtain ⟨t, t', h3, h4⟩ := W.symm _ (f1 k)
      have h5 : Ψ.φ t' = G (f k) * Ψ.φ t := h4
      refine ⟨r * t, by rw [map_mul]; exact mul_ne_zero h1 h3, fun c => ?_⟩
      by_cases e : c = k
      · exact ⟨r * t', fun _ => by rw [map_mul, map_mul, h5, e]; ring⟩
      · obtain ⟨r', h6⟩ := h2 c
        exact ⟨r' * t, fun h => by rw [map_mul, map_mul, h6 (by omega)]; ring⟩
  obtain ⟨r, r1, r2⟩ := den m
  choose r' r2 using r2
  have e : ∀ c ∈ Finset.range m, Ψ.φ (δ * r' c) = (Ψ.φ δ * Ψ.φ r) * G (f c) := fun c hc => by
    rw [map_mul, r2 c (Finset.mem_range.1 hc)]; ring
  refine ⟨m, fun c => δ * r' c, ?_, fun Q ζ hv => ?_⟩
  · rw [Finset.sum_congr rfl e, ← Finset.mul_sum]
    exact mul_ne_zero (mul_ne_zero d1 r1) (f2 G hG)
  · by_cases h : Q.tr δ = 0
    · refine Finset.sum_eq_zero fun c _ => ?_
      rw [Based.Map.tr, ← Ch_cir_holds.hom_apply] at h
      rw [Based.Map.tr, ← Ch_cir_holds.hom_apply, map_mul, map_mul, h, zero_mul, zero_mul]
    · obtain ⟨α, a1, a2⟩ := d2 Q h
      have z := f3 ((Ch_mon_cir α).hom.toRingHom.comp G) _ ζ (fun i => by
        rw [RingHom.comp_apply, hG]
        exact ((Ch_mon_cir α).hom_single _).trans (mon_single _ i)) (fun i => circlePoint_ne_zero₂ _) (hv α a1)
      rw [← mul_zero ((Ch_mon_cir α).hom (Ψ.φ δ * Ψ.φ r)), ← z, Finset.mul_sum]
      refine Finset.sum_congr rfl fun c hc => ?_
      rw [a2, ← (Ch_mon_cir α).hom_apply, e c hc, map_mul, mul_assoc]
      rfl

end UnramifiedPlaces.PotentialAutomorphy.GoodPlace
