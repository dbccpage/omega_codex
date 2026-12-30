import Gln.ArtinConjecture.AllFieldsProofs.EveryField.ApproximateLifting.SuccessiveLifting
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFields.EF.EveryFieldAutomorphy.GaloisApproximation
open ArtinSoluble ArtinSoluble.L Gal ArtinAllFields.EF.EveryFieldAutomorphy
variable {p : ℕ} [Fact p.Prime]

private theorem mem_field_group_of_further {D D' : Setting p} {T T' : Finset ℕ} (a : Further D T T' D') {g : 𝔾 p} (hg : g ∈ D'.k) : g ∈ D.k := by
  obtain ⟨F', h, -, rfl⟩ := a
  exact ⟨h.le hg.1, hg.2⟩

private theorem famΓ_k (D : Setting p) {g : 𝔾 p} (hg : g ∈ D.Γ) : g ∈ D.k :=
  D.K_le_k (D.Γ_le_K hg)

private theorem cong_coeff_one {n m : ℕ} (hm : 2 ≤ m) {a b : Mat n (PowerSeries (ZMod p))}
    (h : Cong ((Ideal.span {PowerSeries.X ^ m} : Ideal (PowerSeries (ZMod p))) • ⊤) a b) :
    a.map (PowerSeries.coeff 1) = b.map (PowerSeries.coeff 1) := by
  obtain ⟨e, he, rfl⟩ := h
  have key : ∀ i k, (PowerSeries.X ^ m : PowerSeries (ZMod p)) ∣ (e * b) i k := by
    intro i k
    rw [Matrix.mul_apply]
    refine Finset.dvd_sum fun l _ => Dvd.dvd.mul_right ?_ _
    induction he using Submodule.smul_induction_on' with
    | smul r hr x _ =>
      rw [Matrix.smul_apply, smul_eq_mul]
      exact Dvd.dvd.mul_right (Ideal.mem_span_singleton.1 hr) _
    | add x _ y _ hx hy =>
      rw [Matrix.add_apply]
      exact dvd_add hx hy
  ext i k
  simp only [Matrix.map_apply, add_mul, one_mul, Matrix.add_apply, map_add,
    PowerSeries.X_pow_dvd_iff.1 (key i k) 1 (by omega), add_zero]

private theorem isIrreducibleBaseSolution_of_further {D D' : Setting p} {T T' : Finset ℕ} {n j : ℕ} (G : Guards D T T') (a : Further D T T' D') (hj : 2 ≤ j)
    {y : Arc p n} (hy : IsFirstOrderSurjectiveSolution D (pPlaces p) j (.span {PowerSeries.X ^ j}) y) :
    IsFirstOrderSurjectiveSolution D' (pPlaces p) j (.span {PowerSeries.X ^ j}) y :=
  (isIrreducibleBaseSolution_and_indep_baseChange (ι := Unit) (y := fun _ => y) G a hj (fun _ => hy) (fun X hX => by
    obtain ⟨g, hg, e⟩ := hy.onto (X ()) (hX ())
    exact ⟨g, hg, fun _ => e⟩)).1 ()

private theorem family_part {D : Setting p} {T T' : Finset ℕ} {n m : ℕ} {ι : Type} (G : Guards D T T') (hN : ¬ p ∣ n + 1) (hm : 2 ≤ m)
    {y : ι → Arc p n} (hy : ∀ i, IsFirstOrderSurjectiveSolution D (pPlaces p) m (.span {PowerSeries.X ^ m}) (y i)) (hi : Indep D y) (s : Finset ι) :
    ∃ D', Further D T T' D' ∧ ∃ y' : ι → Arc p n,
      ∀ i ∈ s, IsFirstOrderSurjectiveSolution D' (pPlaces p) (m + 1) (.span {PowerSeries.X ^ (m + 1)}) (y' i) ∧
        ∀ g ∈ D'.k, Cong ((Ideal.span {PowerSeries.X ^ m} : Ideal (PowerSeries (ZMod p))) • ⊤) (y' i g) (y i g) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨D, Further.refl D, y, fun i h => absurd h (Finset.notMem_empty i)⟩
  | insert a s has ih =>
    obtain ⟨D₁, h₁, y₁, hy₁⟩ := ih
    obtain ⟨D₂, h₂, z, hz, hzy⟩ := exists_baseSolution_lift_succ (h₁.guards G) hN hm ((isIrreducibleBaseSolution_and_indep_baseChange G h₁ hm hy hi).1 a)
    refine ⟨D₂, h₁.trans h₂, Function.update y₁ a z, fun i hi' => ?_⟩
    rcases Finset.mem_insert.1 hi' with rfl | hs
    · rw [Function.update_self]
      exact ⟨hz, hzy⟩
    · rw [Function.update_of_ne fun e : i = a => has (e ▸ hs)]
      exact ⟨isIrreducibleBaseSolution_of_further (h₁.guards G) h₂ (by omega) (hy₁ i hs).1, fun g hg => (hy₁ i hs).2 g (mem_field_group_of_further h₂ hg)⟩

theorem family_step {D : Setting p} {T T' : Finset ℕ} {n m : ℕ} {ι : Type} [Finite ι] (G : Guards D T T') (hN : ¬ p ∣ n + 1) (hm : 2 ≤ m)
    {E : PField p} {r : 𝔾 p → Mat n (IntegerSubring₂ E)} {y : ι → Arc p n}
    (hy : ∀ i, IsFirstOrderSurjectiveSolution D (pPlaces p) m (.span {PowerSeries.X ^ m}) (y i)) (hi : Indep D y)
    (ha : ∀ D'', Further D T T' D'' → ∀ i, Apart D'' r (y i)) :
    ∃ D', Further D T T' D' ∧ ∃ y' : ι → Arc p n, (∀ i, IsFirstOrderSurjectiveSolution D' (pPlaces p) (m + 1) (.span {PowerSeries.X ^ (m + 1)}) (y' i)) ∧
      Indep D' y' ∧ ∀ D'', Further D' T T' D'' → ∀ i, Apart D'' r (y' i) := by
  cases nonempty_fintype ι
  obtain ⟨D', a, y', h⟩ := family_part G hN hm hy hi Finset.univ
  have e : ∀ i, ∀ g ∈ D'.k, (y' i g).map (PowerSeries.coeff 1) = (y i g).map (PowerSeries.coeff 1) :=
    fun i g hg => cong_coeff_one hm ((h i (Finset.mem_univ i)).2 g hg)
  refine ⟨D', a, y', fun i => (h i (Finset.mem_univ i)).1, fun X hX => ?_, fun D'' b i X hX => ?_⟩
  · obtain ⟨g, hg, hgX⟩ := (isIrreducibleBaseSolution_and_indep_baseChange G a hm hy hi).2 X hX
    exact ⟨g, hg, fun i => (e i g (famΓ_k D' hg)).trans (hgX i)⟩
  · obtain ⟨g, hg, hr, hgX⟩ := ha D'' (a.trans b) i X hX
    exact ⟨g, hg, hr, (e i g (mem_field_group_of_further b (famΓ_k D'' hg))).trans hgX⟩

end ArtinAllFields.EF.EveryFieldAutomorphy.GaloisApproximation
