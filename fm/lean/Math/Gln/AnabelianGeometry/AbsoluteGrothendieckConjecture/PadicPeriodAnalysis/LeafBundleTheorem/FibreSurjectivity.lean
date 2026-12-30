import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.LeafBundleTheorem.Connection

namespace AbsoluteGrothendieck.PadicPeriodAnalysis.LeafBundleTheorem

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.PadicPeriodAnalysis.Stmt AbsoluteGrothendieck.PadicPeriodAnalysis.PeriodInvariants MvPowerSeries

noncomputable section

variable {p : ℕ} [Fact p.Prime] {Cp : Type} [NontriviallyNormedField Cp]
    [IsUltrametricDist Cp] [CompleteSpace Cp] [IsAlgClosed Cp] [CharZero Cp]
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MulSemiringAction G Cp]
    {S : W4Base p Cp G} {L : LeafData S} {Y : leafFunctionData S L}

theorem be_map_zero : S.be 0 = 0 := by simp [W4Base.be]

theorem dA_mono_zero_C₂ (n : ℕ) (c : Cp) : Y.dA n (S.mono 0 (C c)) = 0 := by
  rw [Y.levelDeriv_monomial, be_map_zero]
  have h : MvPowerSeries.pderiv (R := Cp) (0 : Fin S.g) (C c : S.PS) = 0 := by
    simp [MvPowerSeries.pderiv_C]
  rw [h, map_zero, zero_mul, add_zero, mul_zero, mono_zero₂]

theorem map_finset_sum_of_mem_A {n : ℕ} (φ : S.Ainf → Cp)
    (hφ : ∀ a ∈ S.A n ⊤, ∀ b ∈ S.A n ⊤, φ (a + b) = φ a + φ b ∧ φ (a * b) = φ a * φ b)
    {ι : Type*} (s : Finset ι) (f : ι → S.Ainf) (hf : ∀ i ∈ s, f i ∈ S.A n ⊤) :
    φ (∑ i ∈ s, f i) = ∑ i ∈ s, φ (f i) := by
  classical
  have h0 : φ 0 = 0 := by
    have h := (hφ 0 (zero_mem _) 0 (zero_mem _)).1
    rw [add_zero] at h
    linear_combination -h
  induction s using Finset.induction_on with
  | empty => simpa using h0
  | insert j s hj ih =>
    rw [Finset.sum_insert hj, Finset.sum_insert hj,
      (hφ _ (hf j (Finset.mem_insert_self _ _)) _
        (Subring.sum_mem _ fun i hi => hf i (Finset.mem_insert_of_mem hi))).1,
      ih fun i hi => hf i (Finset.mem_insert_of_mem hi)]

def fibreSurjective (N : leafBundle S L Y) : Prop :=
  ∀ (XX : Finset Cp) (E : Cp → ℝ → Matrix (Fin N.B.n) (Fin N.B.n) (MvPowerSeries (Fin S.g) Cp))
    (mx : Cp → ℕ), isExponentDecomposition N XX E mx → exponentTriangularization N XX E → ∀ n, L.n0 ≤ n →
    ∀ x ∈ XX, ∀ y : Cp, y - x ∈ leafClassLattice S → ∀ φ : S.Ainf → Cp,
      (∀ a ∈ S.A n ⊤, ∀ b ∈ S.A n ⊤, φ (a + b) = φ a + φ b ∧ φ (a * b) = φ a * φ b) →
      (∀ c : Cp, φ (S.mono 0 (MvPowerSeries.C c)) = c) →
      ∀ v₀ ∈ subbundleTowerSections N n (E x (Y.rho n)), ∃ v ∈ subbundleTowerSections N n (E x (Y.rho n)),
        levelConnection N n v - S.mono 0 (MvPowerSeries.C y) • v ∈ uIdealMulModule S (subbundleTowerSections N n (E x (Y.rho n))) ∧
        ∀ i, φ (v i) = φ (v₀ i)

theorem twoSurj_thm (N : leafBundle S L Y) : fibreSurjective N := by
  intro XX E mx hS h1 n hn x hx y hy φ hφ hC v₀ hv₀
  have hρ := Y.rho_mem n
  obtain ⟨-, -, -, hblk, -, -⟩ := hS
  obtain ⟨hEmem, hEE, heE, -, -, -, -⟩ := hblk _ hρ x hx
  obtain ⟨k, ws, hws, hgen⟩ := h1 x hx y hy _ hρ
  set W : Fin k → Fin N.B.n → S.Ainf := fun j i => Y.jt n (ws j i) with hWdef
  have hwsec : ∀ j, ws j ∈ idempotentBundleSections (N.B.e (Y.rho n)) (Y.rho n) := fun j => (hws j).1.1
  have hWmem : ∀ j i, W j i ∈ S.A n ⊤ := fun j i => Y.levelRestriction_mem₂ n hn _ ((hwsec j).1 i)
  have hWfix : ∀ j, ((E x (Y.rho n)).map (Y.jt n)).mulVec (W j) = W j :=
    fun j => map_jt_mulVec_eq_of_fixed N n hn _ hEmem _ (hwsec j).1 (hws j).1.2
  have hWfix_e : ∀ j, ((N.B.e (Y.rho n)).map (Y.jt n)).mulVec (W j) = W j :=
    fun j => map_jt_mulVec_eq_of_fixed N n hn _ (N.B.e_mem _ hρ) _ (hwsec j).1 (hwsec j).2
  have hWna : ∀ j, levelConnection N n (W j) = S.mono 0 (C y) • W j := by
    intro j
    rw [hWdef]
    simp only
    rw [levelConnection_jt N n hn _ (hwsec j), (hws j).2]
    funext i
    simp only [Pi.smul_apply, smul_eq_mul]
    rw [Y.jt_mul n hn _ (MvPowerSeries.isRestricted_C _ _) _ ((hwsec j).1 i), Y.jt_C n hn]
  have hEcol : ∀ l, (fun i => E x (Y.rho n) i l) ∈ subbundleSections N (E x (Y.rho n)) (Y.rho n) := by
    intro l
    refine ⟨⟨fun i => hEmem i l, ?_⟩, ?_⟩
    · funext i
      have h := congrFun (congrFun heE i) l
      simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct] using h
    · funext i
      have h := congrFun (congrFun hEE i) l
      simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct] using h
  choose f hf hfeq using fun l => hgen _ (hEcol l)
  set c : Fin k → S.Ainf := fun j => ∑ l, v₀ l * Y.jt n (f l j) with hcdef
  have hcmem : ∀ j, c j ∈ S.A n ⊤ := fun j =>
    Subring.sum_mem _ fun l _ => Subring.mul_mem _ (hv₀.1 l) (Y.levelRestriction_mem₂ n hn _ (hf l j))
  have hv₀eq : ∀ i, v₀ i = ∑ j, c j * W j i := by
    intro i
    have h2 := congrFun hv₀.2 i
    simp only [Matrix.mulVec, dotProduct, Matrix.map_apply] at h2
    rw [← h2]
    have hcol : ∀ l, Y.jt n (E x (Y.rho n) i l) = ∑ j, Y.jt n (f l j) * W j i := by
      intro l
      have h3 := congrFun (hfeq l) i
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at h3
      rw [h3, jt_map_sum n hn _ _ fun j _ => Subring.mul_mem _ (hf l j) ((hwsec j).1 i)]
      exact Finset.sum_congr rfl fun j _ => Y.jt_mul n hn _ (hf l j) _ ((hwsec j).1 i)
    simp only [hcol, hcdef, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun l _ => ?_
    ring
  set v : Fin N.B.n → S.Ainf := ∑ j, S.mono 0 (C (φ (c j))) • W j with hvdef
  have hconst : ∀ a : Cp, S.mono 0 (C a) ∈ S.A n ⊤ :=
    fun a => mono_mem_A_of_mem_lat_of_mem_OP (zero_mem _) (Subring.mem_inf.2 ⟨MvPowerSeries.isRestricted_C _ _,
      fun _ => Subfield.mem_top _⟩)
  refine ⟨v, ⟨fun i => ?_, ?_⟩, ?_, fun i => ?_⟩
  · simp only [hvdef, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    exact Subring.sum_mem _ fun j _ => Subring.mul_mem _ (hconst _) (hWmem j i)
  · simp [hvdef, Matrix.mulVec_sum, Matrix.mulVec_smul, hWfix]
  · have hna : levelConnection N n v = S.mono 0 (C y) • v := by
      rw [hvdef, map_sum, Finset.smul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [levelConnection_smul N n _ _ (hWfix_e j), dA_mono_zero_C₂, zero_smul, zero_add, hWna,
        smul_comm]
    rw [hna, sub_self]
    refine ⟨fun _ => 0, fun _ => ⟨fun _ => zero_mem _, by simp⟩, by simp⟩
  · rw [hv₀eq i]
    simp only [hvdef, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    rw [map_finset_sum_of_mem_A φ hφ _ _ fun j _ => Subring.mul_mem _ (hconst _) (hWmem j i),
      map_finset_sum_of_mem_A φ hφ _ _ fun j _ => Subring.mul_mem _ (hcmem j) (hWmem j i)]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [(hφ _ (hconst _) _ (hWmem j i)).2, (hφ _ (hcmem j) _ (hWmem j i)).2, hC]

def fibreInjective (N : leafBundle S L Y) : Prop :=
  W4Norm S → S.sDom → ∀ (XX : Finset Cp)
    (E : Cp → ℝ → Matrix (Fin N.B.n) (Fin N.B.n) (MvPowerSeries (Fin S.g) Cp)) (mx : Cp → ℕ),
    isExponentDecomposition N XX E mx → exponentTriangularization N XX E →
    ∃ n1 : ℕ, L.n0 ≤ n1 ∧ ∀ n, n1 ≤ n →
    ∀ x ∈ XX, ∀ y : Cp, y - x ∈ leafClassLattice S → ∀ φ : S.Ainf → Cp,
      (∀ a ∈ S.A n ⊤, ∀ b ∈ S.A n ⊤, φ (a + b) = φ a + φ b ∧ φ (a * b) = φ a * φ b) →
      (∀ c : Cp, φ (S.mono 0 (MvPowerSeries.C c)) = c) →
      (∀ f ∈ S.PolydiscTateAlgebra ⊤, MvPowerSeries.constantCoeff f = 0 → φ (S.mono 0 f) = 0) →
      (∀ v ∈ subbundleTowerSections N n (E x (Y.rho n)),
        levelConnection N n v - S.mono 0 (MvPowerSeries.C y) • v ∈ uIdealMulModule S (subbundleTowerSections N n (E x (Y.rho n))) →
        (∀ i, φ (v i) = 0) → v ∈ uIdealMulModule S (subbundleTowerSections N n (E x (Y.rho n))))

theorem fibre_bijective_of_injective (N : leafBundle S L Y) (h : fibreInjective N) : fibreBijectiveOfTriangular N := by
  intro hN hD XX E mx hS h1
  obtain ⟨n1, hn1, H⟩ := h hN hD XX E mx hS h1
  refine ⟨n1, hn1, fun n hn x hx y hy φ hφ hC h0 => ⟨H n hn x hx y hy φ hφ hC h0, ?_⟩⟩
  exact twoSurj_thm N XX E mx hS h1 n (le_trans hn1 hn) x hx y hy φ hφ hC

end

end AbsoluteGrothendieck.PadicPeriodAnalysis.LeafBundleTheorem
