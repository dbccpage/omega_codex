import Gln.AnabelianGeometry.Foundations.Algebra.SymmetricFunctions.Divisibility
import Gln.AnabelianGeometry.Foundations.Statements.UnitRoot.CompactGroupWithDegree
import Gln.AnabelianGeometry.Foundations.RepresentationTheory.TraceDivisibility.Twists
import Gln.AnabelianGeometry.Foundations.RepresentationTheory.TraceDivisibility.DegreeGenerator
noncomputable section
open Classical
namespace PadicSections.G.FunctionFieldLanglands.TorsionDistinctUnits
open SymmetricFunctionAlgebra.ExponentialSumDivisibility TraceDivisibilityCharacters.KOfA TraceDivisibilityCharacters.KOfC
section
variable {K : Type} [Field K]
def ms (B : Multiset K) : Kˣ →₀ K := (B.map fun b => if h : b = 0 then 0 else Finsupp.single (Units.mk0 b h) 1).sum
theorem linearCombination_ms_eq_sum_map (B : Multiset K) (θ : K → K) (h : θ 0 = 0) : Finsupp.linearCombination K (fun x : Kˣ => θ x) (ms B) = (B.map θ).sum := by
  rw [ms, map_multiset_sum, Multiset.map_map]
  congr 1
  refine Multiset.map_congr rfl fun b _ => ?_
  by_cases hb : b = 0 <;> simp [hb, h]
theorem cancel [CharZero K] {ι : Type} (s : Finset ι) (u : ι → Kˣ) (c : ι → K) (hs : s.Nonempty)
    (h : ∀ i ∈ s, ∀ k ∈ s, IsOfFinOrder (u i / u k) → i = k) (hc : ∀ k ∈ s, c k ≠ 0) (B B' : Multiset K) (h0 : 0 ∉ B) (h0' : 0 ∉ B')
    (H : ∀ j, 1 ≤ j → (∑ k ∈ s, c k * (u k : K) ^ j) * (B.map (· ^ j)).sum = (∑ k ∈ s, c k * (u k : K) ^ j) * (B'.map (· ^ j)).sum) : B = B' := by
  have h1 := conv s u c (ms B - ms B') 0 fun j hj => by
    unfold ew
    rw [map_sub, map_zero, linearCombination_ms_eq_sum_map B (· ^ j) (zero_pow (by omega)), linearCombination_ms_eq_sum_map B' (· ^ j) (zero_pow (by omega)), mul_sub, H j hj, sub_self]
  have h2 : ms B = ms B' := by
    rw [← sub_eq_zero]; ext x
    exact core s u c _ ⊥ hs h (fun k hk z => by simp [hc k hk]) (fun w => by rw [← h1]; simp) x
  ext w
  by_cases hw : w = 0
  · rw [hw, Multiset.count_eq_zero.2 h0, Multiset.count_eq_zero.2 h0']
  have h3 : ∀ B : Multiset K, (B.map fun b => if w = b then (1 : K) else 0).sum = B.count w := fun B => by
    induction B using Multiset.induction_on with
    | empty => simp
    | cons a s ih => simp [ih, Multiset.count_cons, add_comm]
  have := linearCombination_ms_eq_sum_map B (fun b => if w = b then (1 : K) else 0) (by simp [hw])
  rw [h2, linearCombination_ms_eq_sum_map B' (fun b => if w = b then (1 : K) else 0) (by simp [hw]), h3, h3] at this
  exact_mod_cast this.symm
end
variable {p : ℕ} [Fact p.Prime]
theorem cut (h5 : E5) {ι κ : Type} (s : Finset ι) (t : Finset κ) (c : ι → PadicAlgCl p) (a : κ → PadicAlgCl p) (M : ι → Multiset (PadicAlgCl p))
    (N : κ → Multiset (PadicAlgCl p)) (ρ : ℝ) (hρ : 0 ≤ ρ) (n₀ : ℕ)
    (h : ∀ j, n₀ ≤ j → ‖∑ i ∈ s, c i * ((M i).map (· ^ j)).sum - ∑ i ∈ t, a i * ((N i).map (· ^ j)).sum‖ ≤ ρ ^ j)
    (θ : PadicAlgCl p → PadicAlgCl p) (hθ : ∀ x, ‖x‖ ≤ ρ → θ x = 0) :
    ∑ i ∈ s, c i * ((M i).map θ).sum = ∑ i ∈ t, a i * ((N i).map θ).sum := by
  set F := ∑ i ∈ s, c i • ms (M i) - ∑ i ∈ t, a i • ms (N i) with hF
  have h1 : ∀ θ : PadicAlgCl p → PadicAlgCl p, θ 0 = 0 → Finsupp.linearCombination _ (fun x : (PadicAlgCl p)ˣ => θ x) F =
      ∑ i ∈ s, c i * ((M i).map θ).sum - ∑ i ∈ t, a i * ((N i).map θ).sum := fun θ h => by
    simp only [hF, map_sub, map_sum, map_smul, linearCombination_ms_eq_sum_map _ θ h, smul_eq_mul]
  have h2 := h5 p F ρ (n₀ + 1) fun n hn => by
    have := h n (by omega)
    rw [← h1 (· ^ n) (zero_pow (by omega))] at this
    exact this
  rw [← sub_eq_zero, ← h1 θ (hθ 0 (by simpa)), Finsupp.linearCombination_apply]
  exact Finset.sum_eq_zero fun x hx => by simp only [hθ _ (h2 x hx), smul_zero]

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
omit [IsTopologicalGroup G] in
theorem le1 (h5 : E5) {I : Set G} (τ : MatrixRepresentation₂ (PadicAlgCl p) G) (h : τ.HasCoefficientsInSubalgebra (ContinuousCoefficientAlgebra p I)) (g : G) (b : PadicAlgCl p) (hb : b ∈ τ.charpolyRoots₂ g) : ‖b‖ ≤ 1 := by
  obtain ⟨C, hC⟩ := (isCompact_range (MatrixRepresentation₂.tr_mem h).1).isBounded.exists_norm_le
  by_contra h1
  obtain ⟨ρ, h2, h3⟩ := exists_between (not_le.1 h1)
  obtain ⟨n, hn⟩ := Filter.eventually_atTop.1 ((tendsto_pow_atTop_atTop_of_one_lt h2).eventually_ge_atTop C)
  have := cut h5 ({()} : Finset Unit) (∅ : Finset Unit) 1 1 (fun _ => τ.charpolyRoots₂ g) 0 ρ (by linarith) n (fun j hj => by
    simpa [← MatrixRepresentation₂.tr_pow] using (hC _ ⟨_, rfl⟩).trans (hn j hj)) (fun x => if b = x then 1 else 0) (fun x hx => if_neg (by rintro rfl; linarith))
  obtain ⟨s, hs⟩ := Multiset.exists_cons_of_mem hb
  have h4 : ∀ B : Multiset (PadicAlgCl p), (B.map fun x => if b = x then (1 : PadicAlgCl p) else 0).sum = B.count b := fun B => by
    induction B using Multiset.induction_on with
    | empty => simp
    | cons a s ih => simp [ih, Multiset.count_cons, add_comm]
  simp [h4, hb] at this
omit [IsTopologicalGroup G] in
theorem eq1 (h5 : E5) {I : Set G} (τ : MatrixRepresentation₂ (PadicAlgCl p) G) (h : τ.HasCoefficientsInSubalgebra (ContinuousCoefficientAlgebra p I)) (g : G) (b : PadicAlgCl p) (hb : b ∈ τ.charpolyRoots₂ g) : ‖b‖ = 1 := by
  have h1 : ∀ s : Multiset (PadicAlgCl p), (∀ x ∈ s, ‖x‖ ≤ 1) → ‖s.prod‖ ≤ 1 := fun s hs =>
    Multiset.prod_induction (‖·‖ ≤ 1) s (fun a b x y => by rw [norm_mul]; exact mul_le_one₀ x (norm_nonneg _) y) (by simp) hs
  have h2 : (τ.charpolyRoots₂ g).prod * (τ.charpolyRoots₂ g⁻¹).prod = 1 := by
    simp only [MatrixRepresentation₂.charpolyRoots₂, ← Matrix.det_eq_prod_roots_charpoly, ← Matrix.det_mul, ← Units.val_mul, ← map_mul, mul_inv_cancel, map_one, Units.val_one, Matrix.det_one]
  obtain ⟨s, hs⟩ := Multiset.exists_cons_of_mem hb
  refine le_antisymm (le1 h5 τ h g b hb) ?_
  have h3 := congrArg norm h2
  rw [hs, Multiset.prod_cons, norm_mul, norm_mul, norm_one, mul_assoc] at h3
  rw [← h3]
  exact mul_le_of_le_one_right (norm_nonneg _) (mul_le_one₀ (h1 s fun x hx => le1 h5 τ h g x (by simp [hs, hx])) (norm_nonneg _) (h1 _ (le1 h5 τ h _)))

structure Pts (dg : (n : ℕ+) → G →* Multiplicative (ZMod n)) (I : Set G) {X : Type} (γ : X → G) (m : X → ℕ) (pw : X → ℕ → X) : Prop where
  sur : ∀ n, Function.Surjective (dg n) ∧ IsOpen ((dg n).ker : Set G)
  den : DenseRange γ
  ine : ∀ g ∈ I, HasProfiniteDegree dg g 0
  pos : ∀ x, 1 ≤ m x
  deg : ∀ x, HasProfiniteDegree dg (γ x) (m x)
  pw1 : ∀ x i, 1 ≤ i → γ (pw x i) = γ x ^ i
  pw2 : ∀ x i, 1 ≤ i → m (pw x i) = m x * i
def IsVirtualEigenvalueFamily (I : Set G) {X : Type} (γ : X → G) (B : X → Multiset (PadicAlgCl p)) : Prop :=
  ∃ U U' : MatrixRepresentation₂ (PadicAlgCl p) G, U.HasCoefficientsInSubalgebra (ContinuousCoefficientAlgebra p I) ∧ U'.HasCoefficientsInSubalgebra (ContinuousCoefficientAlgebra p I) ∧ ∀ x, B x + U'.charpolyRoots₂ (γ x) = U.charpolyRoots₂ (γ x)
def TraceFunctionSpan (I : Set G) (Z : Subring (PadicAlgCl p)) : Submodule Z (G → PadicAlgCl p) := Submodule.span Z (MatrixRepresentation₂.tr '' {τ | τ.HasCoefficientsInSubalgebra (ContinuousCoefficientAlgebra p I)})

theorem pow_ratio_finOrder_injective {ι K : Type} [Field K] {s : Finset ι} {u : ι → Kˣ} (h : ∀ i ∈ s, ∀ k ∈ s, IsOfFinOrder (u i / u k) → i = k) {m : ℕ} (hm : 1 ≤ m) :
    ∀ i ∈ s, ∀ k ∈ s, IsOfFinOrder (u i ^ m / u k ^ m) → i = k := fun i hi k hk e =>
  h i hi k hk (by rw [← div_pow] at e; exact e.of_pow (by omega))

theorem virtual_of_weighted_power_sum [TotallyDisconnectedSpace G] (hK : Key) {dg : (n : ℕ+) → G →* Multiplicative (ZMod n)} {I : Set G} {X : Type} {γ : X → G} {m : X → ℕ} {pw : X → ℕ → X}
    (P : Pts dg I γ m pw) (Z : Subring (PadicAlgCl p)) (hZ : ∃ φ : Z →+ ℤ, φ 1 = 1) {ι : Type} (s : Finset ι) (u : ι → (PadicAlgCl p)ˣ) (c : ι → ℤ) (hs : s.Nonempty)
    (h : ∀ i ∈ s, ∀ k ∈ s, IsOfFinOrder (u i / u k) → i = k) (hc : ∀ k ∈ s, IsUnit (c k) ∧ ‖(u k).1‖ = 1) (B : X → Multiset (PadicAlgCl p)) (r : ℕ)
    (E : IntermediateField ℚ_[p] (PadicAlgCl p)) (hE : FiniteDimensional ℚ_[p] E) (hB : ∀ x, (B x).card ≤ r ∧ (∀ y ∈ B x, y ∈ E ∧ ‖y‖ = 1) ∧
      ∀ i, 1 ≤ i → B (pw x i) = (B x).map (· ^ i)) (f : G → PadicAlgCl p) (hf : f ∈ TraceFunctionSpan I Z)
    (H : ∀ x, (∑ k ∈ s, (c k : PadicAlgCl p) * (u k).1 ^ m x) * (B x).sum = f (γ x)) : IsVirtualEigenvalueFamily I γ B := by
  have wd : ∀ x x', γ x = γ x' → m x = m x' → B x = B x' := fun x x' e e' => by
    have z : ∀ x, 0 ∉ B x := fun x h => by simpa using ((hB x).2.1 0 h).2
    refine cancel s (fun k => u k ^ m x) (fun k => c k) hs (pow_ratio_finOrder_injective h (P.pos x)) (fun k hk => by exact_mod_cast (hc k hk).1.ne_zero) _ _ (z x) (z x') fun j hj => ?_
    have h1 := H (pw x j)
    have h2 := H (pw x' j)
    rw [(hB _).2.2 j hj, P.pw1 _ j hj, P.pw2 _ j hj] at h1 h2
    rw [← e, ← e', ← h1] at h2
    simpa only [pow_mul, Units.val_pow_eq_pow_val] using h2.symm
  let A : G × ℕ → Multiset (PadicAlgCl p) := fun z => if h : ∃ x, (γ x, m x) = z then B h.choose else 0
  have hA : ∀ x, A (γ x, m x) = B x := fun x => by
    have h : ∃ x', (γ x', m x') = (γ x, m x) := ⟨x, rfl⟩
    simp only [A, dif_pos h]
    exact wd _ _ (congrArg Prod.fst h.choose_spec) (congrArg Prod.snd h.choose_spec)
  obtain ⟨N, a, t, rfl⟩ := Submodule.mem_span_set'.1 hf
  choose τ t1 t2 using fun i => (t i).2
  obtain ⟨E', e1, e2⟩ := common (ι := (i : Fin N) × Fin (τ i).1 × Fin (τ i).1) (fun z g => ((τ z.1).2 g).val z.2.1 z.2.2) fun z => t1 z.1 _ _
  have inj : ∀ i ∈ s, ∀ k ∈ s, u i = u k → i = k := fun i hi k hk e => h i hi k hk (by simp [e])
  set D : (PadicAlgCl p)ˣ →₀ ℤ := ∑ k ∈ s, Finsupp.single (u k) (c k) with hD
  have d1 : ∀ k ∈ s, D (u k) = c k := fun k hk => by
    rw [hD, Finsupp.finsetSum_apply, Finset.sum_eq_single_of_mem k hk fun i hi e => Finsupp.single_eq_of_ne' fun e' => e (inj i hi k hk e')]
    simp
  have d2 : ∀ x ∈ D.support, ∃ k ∈ s, u k = x := fun x hx => by
    obtain ⟨k, hk, e⟩ := Finsupp.mem_support_finsetSum x hx
    exact ⟨k, hk, (Finset.mem_singleton.1 (Finsupp.support_single_subset e)).symm⟩
  obtain ⟨n, n', U, U', E'', f1, f2, f3, f4, f5⟩ := hK p G dg (Set.range fun x => (γ x, m x)) N r (fun i => (τ i).1) (fun i => (τ i).2) Z a (.ofCoeff D) A (E ⊔ E')
    P.sur (by rw [← Set.range_comp]; exact P.den) (by
      rintro _ ⟨x, rfl⟩
      refine ⟨P.pos x, P.deg x, fun i hi => ?_⟩
      dsimp only
      rw [← P.pw1 x i hi, ← P.pw2 x i hi, hA, hA]
      exact ⟨⟨_, rfl⟩, (hB x).2.2 i hi⟩) inferInstance (fun i g u v => le_sup_right (b := E') (e2 ⟨i, u, v⟩ g)) (fun i u v => (t1 i u v).1) hZ
    (fun e => by
      obtain ⟨k, hk⟩ := hs
      have : D = 0 := congrArg MonoidAlgebra.coeff e
      exact (hc k hk).1.ne_zero (by rw [← d1 k hk, this]; rfl))
    (fun x hx => by
      obtain ⟨k, hk, rfl⟩ := d2 x hx
      refine ⟨(hc k hk).2, by rw [MonoidAlgebra.coeff_ofCoeff, d1 k hk]; exact (hc k hk).1, fun y hy e => ?_⟩
      obtain ⟨i, hi, rfl⟩ := d2 y hy
      rw [h k hk i hi e])
    (by
      rintro _ ⟨x, rfl⟩
      rw [hA]
      refine ⟨(hB x).1, fun y hy => ⟨le_sup_left (a := E) ((hB x).2.1 y hy).1, ((hB x).2.1 y hy).2⟩, ?_⟩
      have := H x
      simp only [← t2, Finset.sum_apply, Pi.smul_apply] at this
      rw [MonoidAlgebra.coeff_ofCoeff, hD, ← Finsupp.sum_finsetSum_index (by simp) (by simp [add_mul])]
      simpa [MatrixRepresentation₂.tr, Subring.smul_def] using this)
  have f6 : ∀ g ∈ I, U g = 1 ∧ U' g = 1 := fun g hg => f4 g (fun i => by
    ext u v; simpa using (t1 i u v).2.2 g hg) (fun n => by simpa using P.ine g hg n)
  exact ⟨⟨n, U⟩, ⟨n', U'⟩, fun u v => ⟨(f2 u v).1, ⟨_, f1, (f2 u v).2⟩, fun g hg => by simp [(f6 g hg).1]⟩,
    fun u v => ⟨(f3 u v).1, ⟨_, f1, (f3 u v).2⟩, fun g hg => by simp [(f6 g hg).2]⟩, fun x => by rw [← hA]; exact f5 _ ⟨x, rfl⟩⟩
end PadicSections.G.FunctionFieldLanglands.TorsionDistinctUnits
