import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Statements.Part01
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.AbsoluteGenusZero.OpenSubgroupFixedField.InertiaConjugation
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.FreeProPQuotients.LocallyConstantModule

noncomputable section
namespace ProPGrothendieck.MotivicMarkedExtensions
open ProPGrothendieck.CuspidalExtension Module Multiplicative Filter Topology Function
open ProPGrothendieck.MeasureValuedCocycles (Pf cy)
theorem conj_ofAdd_eq_ofAdd_mul_of_one {p : ℕ} [Fact p.Prime] {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G] (a b : Multiplicative ℤ_[p] →ₜ* G) (g : G) (u : ℤ_[p])
    (h : g * a (ofAdd 1) * g⁻¹ = b (ofAdd u)) (t : ℤ_[p]) : g * a (ofAdd t) * g⁻¹ = b (ofAdd (u * t)) := by
  refine PadicInt.denseRange_natCast.induction_on t (isClosed_eq ((continuous_const.mul (a.continuous.comp continuous_ofAdd)).mul continuous_const)
    (b.continuous.comp (continuous_ofAdd.comp (continuous_const_mul u)))) fun n => ?_
  rw [mul_comm u, ← nsmul_eq_mul, ← nsmul_one, ofAdd_nsmul, ofAdd_nsmul, map_pow, map_pow, ← conj_pow, h]
theorem additive_map_linear_on_one_parameter_group {p : ℕ} [Fact p.Prime] {G : Type} [Group G] [TopologicalSpace G] (a : Multiplicative ℤ_[p] →* G) (ca : Continuous a) {l : G → ℂ_[p]} (cl : Continuous l)
    (hl : ∀ x y, l (x * y) = l x + l y) (t : ℤ_[p]) : l (a (ofAdd t)) = algebraMap ℚ_[p] ℂ_[p] (t : ℚ_[p]) * l (a (ofAdd 1)) := by
  have l1 : l 1 = 0 := by simpa using hl 1 1
  have pw : ∀ (x : G) (n : ℕ), l (x ^ n) = n * l x := fun x n => by
    induction n with
    | zero => simp [l1]
    | succ n ih => rw [pow_succ, hl, ih]; push_cast; ring
  refine PadicInt.denseRange_natCast.induction_on t (isClosed_eq (cl.comp (ca.comp continuous_ofAdd))
    (((continuous_algebraMap ℚ_[p] ℂ_[p]).comp continuous_subtype_val).mul continuous_const)) fun n => ?_
  have : (ofAdd ((n : ℕ) : ℤ_[p])) = (ofAdd 1) ^ n := by rw [← ofAdd_nsmul, nsmul_one]
  rw [this, map_pow, pw]
  simp
theorem mem_cusp_groups_of_conj {p : ℕ} [Fact p.Prime] {g n : ℕ} {B P E : Type} [Group B] [TopologicalSpace B] [Group P] [TopologicalSpace P] [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [T2Space E]
    {χ : B →* ℤ_[p]ˣ} (X : Mx χ g n P E) (e : E) (x y : P) (h : X.j y = e * X.j x * e⁻¹) (m : x ∈ ⋃₀ CuspGroups₄ X.S) : y ∈ ⋃₀ CuspGroups₄ X.S := by
  have ex : ∀ q, ∃ y, X.j y = e * X.j q * e⁻¹ := fun q => (X.ex _).1 (by simp [(X.ex _).2 ⟨q, rfl⟩])
  choose σ hσ using ex
  obtain ⟨_, rfl | ⟨i, q, rfl⟩, m⟩ := m
  · exact ⟨_, Or.inl rfl, X.inj (by simp [h, show x = 1 from m])⟩
  obtain ⟨t, rfl⟩ := m
  obtain ⟨i', k⟩ := (X.mark e σ hσ).1 i
  obtain ⟨s, k⟩ := isConj_iff.1 k
  have w := conj_ofAdd_eq_ofAdd_mul_of_one (X.j.comp (X.S.c i)) (X.j.comp (X.S.c i')) ((X.j s)⁻¹ * e) (χ (X.π e)) (by
    have := hσ (X.S.c i (ofAdd 1))
    rw [← k] at this
    simp only [map_mul, map_inv] at this
    show (X.j s)⁻¹ * e * X.j (X.S.c i (ofAdd 1)) * ((X.j s)⁻¹ * e)⁻¹ = X.j (X.S.c i' (ofAdd _))
    calc _ = (X.j s)⁻¹ * (e * X.j (X.S.c i (ofAdd 1)) * e⁻¹) * X.j s := by group
      _ = _ := by rw [← this]; group) (toAdd t)
  have w' : X.j (X.S.c i' (ofAdd (χ (X.π e) * toAdd t))) = (X.j s)⁻¹ * e * X.j (X.S.c i t) * ((X.j s)⁻¹ * e)⁻¹ := w.symm
  refine ⟨_, Or.inr ⟨i', σ q * s, rfl⟩, ofAdd (χ (X.π e) * toAdd t), X.inj ?_⟩
  show X.j (σ q * s * _ * (σ q * s)⁻¹) = _
  rw [h]
  simp only [map_mul, map_inv, w', hσ]
  group
theorem symm_mem_of_mapsTo_finiteIndex {P : Type} [Group P] (O : Subgroup P) (fi : O.index ≠ 0) (τ : P ≃* P) (h : ∀ x ∈ O, τ x ∈ O) (x : P) (m : x ∈ O) : τ.symm x ∈ O := by
  have le : O.map (τ : P →* P) ≤ O := by rintro _ ⟨x, m, rfl⟩; exact h x m
  have := Subgroup.relIndex_mul_index le
  rw [Subgroup.index_map_equiv] at this
  have r1 : (O.map (τ : P →* P)).relIndex O = 1 := Nat.eq_of_mul_eq_mul_right (Nat.pos_of_ne_zero fi) (by rw [this, one_mul])
  obtain ⟨w, mw, e⟩ := Subgroup.relIndex_eq_one.1 r1 m
  rw [← e]
  show τ.symm (τ w) ∈ O
  rwa [τ.symm_apply_apply]
theorem exists_isOpen_normalizer_of_layer {P E : Type} [Group P] [TopologicalSpace P] [Pf P] [Group E] [TopologicalSpace E] [Pf E] (j : P →ₜ* E) (ji : Injective j) (nr : ∀ e q, ∃ q', j q' = e * j q * e⁻¹)
    (O : OpenSubgroup P) : ∃ N : Subgroup E, IsOpen (N : Set E) ∧ ∀ e, e ∈ N ↔ ∀ x : O, ∃ y : O, j y = e * j x * e⁻¹ := by
  choose σ hσ using nr
  have s1 : ∀ q, σ 1 q = q := fun q => ji (by simp [hσ])
  have sm : ∀ a b q, σ (a * b) q = σ a (σ b q) := fun a b q => ji (by simp [hσ, mul_assoc])
  have sh : ∀ a q r, σ a (q * r) = σ a q * σ a r := fun a q r => ji (by simp [hσ])
  have fi : O.toSubgroup.index ≠ 0 := (SO.V.finiteIndex_of_isOpen_subgroup O.isOpen).index_ne_zero
  have key : ∀ a, (∀ x ∈ O, σ a x ∈ O) → ∀ x ∈ O, σ a⁻¹ x ∈ O := fun a h => symm_mem_of_mapsTo_finiteIndex O.toSubgroup fi
    { toFun := σ a, invFun := σ a⁻¹, left_inv := fun q => by rw [← sm, inv_mul_cancel, s1], right_inv := fun q => by rw [← sm, mul_inv_cancel, s1], map_mul' := sh a } h
  have ch : ∀ e, (∀ x : O, ∃ y : O, j y = e * j x * e⁻¹) ↔ ∀ x ∈ O, σ e x ∈ O := fun e => ⟨fun h x m => by
    obtain ⟨y, k⟩ := h ⟨x, m⟩
    rw [show σ e x = y from ji (by rw [hσ, k])]
    exact y.2, fun h x => ⟨⟨σ e x, h x x.2⟩, hσ e x⟩⟩
  obtain ⟨N, hN⟩ : ∃ N : Subgroup E, ∀ e, e ∈ N ↔ ∀ x ∈ O, σ e x ∈ O :=
    ⟨{ carrier := {e | ∀ x ∈ O, σ e x ∈ O}, mul_mem' := fun {a b} ha hb x m => by rw [sm]; exact ha _ (hb x m), one_mem' := fun x m => by rwa [s1], inv_mem' := fun {a} h => key a h }, fun _ => Iff.rfl⟩
  refine ⟨N, Subgroup.isOpen_of_mem_nhds N (g := 1) ?_, fun e => (hN e).trans (ch e).symm⟩
  obtain ⟨W, oW, eW⟩ := (j.continuous.isClosedEmbedding ji).isInducing.isOpen_iff.1 O.isOpen
  have mW : ∀ x, j x ∈ W ↔ x ∈ O := fun x => Set.ext_iff.1 eW x
  have := O.isClosed.isCompact.eventually_forall_of_forall_eventually (x₀ := (1 : E)) (P := fun e x => e * j x * e⁻¹ ∈ W) fun x m =>
    (oW.preimage ((continuous_fst.mul (j.continuous.comp continuous_snd)).mul continuous_fst.inv)).mem_nhds (by
      show 1 * j x * 1⁻¹ ∈ W
      rw [one_mul, inv_one, mul_one]
      exact (mW x).2 m)
  refine mem_of_superset this fun e he => (hN e).2 fun x m => (mW _).1 ?_
  rw [hσ]
  exact he x m
theorem exists_functional_through_spanning_map {k V H : Type} [Field k] [AddCommGroup V] [Module k V] [AddCommGroup H] [Module k H] (ε : End k V) (ee : ε * ε = ε) (e0 : ε ≠ 0) {d : ℕ} (T : Fin d → H →ₗ[k] V)
    (rg : LinearMap.range ε = ⨆ B ∈ Set.range T, LinearMap.range B) (inj : Injective fun v : Fin d → H => ∑ i, T i (v i)) (f : H →ₗ[k] k) :
    ∃ (L : V →ₗ[k] k) (i : Fin d), (∀ h, L (T i h) = f h) ∧ ∀ (A : End k V) (B : End k H), Commute ε A → (∀ i, T i ∘ₗ B = A ∘ₗ T i) → ∀ v, ∃ w, L v = f w ∧ L (A v) = f (B w) := by
  classical
  let Sg : (Fin d → H) →ₗ[k] V := ∑ i, T i ∘ₗ LinearMap.proj i
  have hS : ∀ w, Sg w = ∑ i, T i (w i) := fun w => by simp [Sg]
  obtain ⟨G, hG⟩ := LinearMap.exists_leftInverse_of_injective Sg (LinearMap.ker_eq_bot.2 fun a b h => inj (by simpa [hS] using h))
  have gs : ∀ w, G (Sg w) = w := fun w => LinearMap.congr_fun hG w
  have sg : ∀ i h, Sg (Pi.single i h) = T i h := fun i h => by
    rw [hS, Finset.sum_eq_single i (fun b _ n => by rw [Pi.single_eq_of_ne n, map_zero]) (fun h => absurd (Finset.mem_univ _) h), Pi.single_eq_same]
  have le : ∀ v, ∃ w, ε v = Sg w := fun v => by
    have : LinearMap.range ε ≤ LinearMap.range Sg := rg.le.trans (iSup₂_le fun B ⟨i, e⟩ => by
      rintro _ ⟨h, rfl⟩
      exact ⟨Pi.single i h, by rw [sg, e]⟩)
    obtain ⟨w, e⟩ := this ⟨v, rfl⟩
    exact ⟨w, e.symm⟩
  have fx : ∀ i h, ε (T i h) = T i h := fun i h => by
    obtain ⟨v, e⟩ : T i h ∈ LinearMap.range ε := rg.ge (Submodule.mem_iSup_of_mem (T i) (Submodule.mem_iSup_of_mem ⟨i, rfl⟩ ⟨h, rfl⟩))
    rw [← e, ← Module.End.mul_apply, ee]
  have ne : Nonempty (Fin d) := by
    by_contra c
    rw [not_nonempty_iff] at c
    exact e0 (LinearMap.ext fun v => by obtain ⟨w, e⟩ := le v; rw [e, hS]; simp)
  obtain ⟨i⟩ := ne
  refine ⟨f ∘ₗ LinearMap.proj i ∘ₗ G ∘ₗ ε, i, fun h => ?_, fun A B c t v => ?_⟩
  · simp only [LinearMap.comp_apply, fx]
    rw [← sg, gs]
    simp
  · obtain ⟨w, e⟩ := le v
    refine ⟨w i, by simp only [LinearMap.comp_apply, e, gs]; rfl, ?_⟩
    have : ε (A v) = Sg fun i => B (w i) := by
      rw [← Module.End.mul_apply, c.eq, Module.End.mul_apply, e, hS, hS, map_sum]
      exact Finset.sum_congr rfl fun i _ => (LinearMap.congr_fun (t i) (w i)).symm
    simp only [LinearMap.comp_apply, this, gs]
    rfl
end ProPGrothendieck.MotivicMarkedExtensions
