import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.LeafBundleTheorem.Statement
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.Invariants.CoefficientDensity
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.TateAlgebra.GaussNorm
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.TateAlgebra.Derivation

namespace AbsoluteGrothendieck.PadicPeriodAnalysis.LeafBundleTheorem

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.PadicPeriodAnalysis.Stmt AbsoluteGrothendieck.PadicPeriodAnalysis.PeriodInvariants MvPowerSeries

noncomputable section

variable {p : ℕ} [Fact p.Prime] {Cp : Type} [NontriviallyNormedField Cp]
    [IsUltrametricDist Cp] [CompleteSpace Cp] [IsAlgClosed Cp] [CharZero Cp]
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MulSemiringAction G Cp]
    {S : W4Base p Cp G} {L : LeafData S} {Y : leafFunctionData S L}

theorem be_map_add (a b : padicRationalSpace p S.h) : S.be (a + b) = S.be a + S.be b := by
  simp [W4Base.be, map_add, add_mul, Finset.sum_add_distrib]

theorem dA_mono_mul_mono (n : ℕ) (a b : padicRationalSpace p S.h) (f g : S.PS) :
    Y.dA n (S.mono a f * S.mono b g) =
      Y.dA n (S.mono a f) * S.mono b g + S.mono a f * Y.dA n (S.mono b g) := by
  rw [mono_mul_mono_eq_mono_add_mul, Y.levelDeriv_monomial, Y.levelDeriv_monomial, Y.levelDeriv_monomial, mono_mul_mono_eq_mono_add_mul, mono_mul_mono_eq_mono_add_mul,
    ← mono_add₂, be_map_add]
  congr 1
  have hL := (MvPowerSeries.pderiv (R := Cp) (0 : Fin S.g)).leibniz f g
  simp only [smul_eq_mul] at hL
  rw [hL, map_add]
  ring

theorem dA_mul_leibniz (n : ℕ) (x y : S.Ainf) :
    Y.dA n (x * y) = Y.dA n x * y + x * Y.dA n y := by
  obtain ⟨X, rfl⟩ := Ideal.Quotient.mk_surjective x
  obtain ⟨Z, rfl⟩ := Ideal.Quotient.mk_surjective y
  induction X using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add X₁ X₂ h₁ h₂ => simp only [map_add, add_mul, h₁, h₂]; ring
  | single a f =>
    induction Z using AddMonoidAlgebra.induction_linear with
    | zero => simp
    | add Z₁ Z₂ h₁ h₂ => simp only [map_add, mul_add, h₁, h₂]; ring
    | single b g => exact dA_mono_mul_mono n a b f g

theorem dA_one_eq_zero (n : ℕ) : Y.dA n 1 = 0 := by
  have h := dA_mul_leibniz (Y := Y) n 1 1
  simp only [mul_one, one_mul] at h
  linear_combination -h

theorem pderiv_OP {f : S.PS} (hf : f ∈ S.PolydiscTateAlgebra ⊤) :
    MvPowerSeries.pderiv (R := Cp) (0 : Fin S.g) f ∈ S.PolydiscTateAlgebra ⊤ := by
  refine Subring.mem_inf.2 ⟨?_, fun _ => Subfield.mem_top _⟩
  exact (AbsoluteGrothendieck.PadicPeriodAnalysis.TateGaussNorm.tateDerivBound_thm S.rad (AbsoluteGrothendieck.PadicPeriodAnalysis.ComponentDecomposition.PartA.aedeca_rad_pos S) 0 f
    (Subring.mem_inf.1 hf).1).1

theorem mono_mem_A_of_mem_lat_of_mem_OP {n : ℕ} {a : padicRationalSpace p S.h} (ha : a ∈ S.lat n) {f : S.PS} (hf : f ∈ S.PolydiscTateAlgebra ⊤) :
    S.mono a f ∈ S.A n ⊤ :=
  Subring.subset_closure ⟨a, ha, f, hf, rfl⟩

theorem dA_mem_A (n m : ℕ) {x : S.Ainf} (hx : x ∈ S.A m ⊤) : Y.dA n x ∈ S.A m ⊤ := by
  obtain ⟨N, a, f, h, rfl⟩ := exists_eq_sum_fin_mono S m ⊤ hx
  rw [map_sum]
  refine Subring.sum_mem _ fun i _ => ?_
  rw [Y.levelDeriv_monomial]
  refine mono_mem_A_of_mem_lat_of_mem_OP (h i).1 (Subring.mul_mem _ ?_ (Subring.add_mem _ (Subring.mul_mem _ ?_ (h i).2)
    (pderiv_OP (h i).2)))
  · exact Subring.mem_inf.2 ⟨MvPowerSeries.isRestricted_C _ _, fun _ => Subfield.mem_top _⟩
  · exact Subring.mem_inf.2 ⟨MvPowerSeries.isRestricted_C _ _, fun _ => Subfield.mem_top _⟩

section Spec

variable (N : leafBundle S L Y)

theorem jt_map_zero (n : ℕ) (hn : L.n0 ≤ n) : Y.jt n 0 = 0 := by
  have h := Y.jt_C n hn 0
  rw [map_zero, mono_zero₂] at h
  exact h

theorem jt_map_sum (n : ℕ) (hn : L.n0 ≤ n) {ι : Type*} (s : Finset ι) (f : ι → MvPowerSeries (Fin S.g) Cp)
    (hf : ∀ i ∈ s, f i ∈ tateAlgebraEqualRadius Cp S.g (Y.rho n)) :
    Y.jt n (∑ i ∈ s, f i) = ∑ i ∈ s, Y.jt n (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [jt_map_zero n hn]
  | insert j s hj ih =>
    rw [Finset.sum_insert hj, Finset.sum_insert hj,
      Y.jt_add n hn _ (hf j (Finset.mem_insert_self _ _)) _
        (Subring.sum_mem _ fun i hi => hf i (Finset.mem_insert_of_mem hi)),
      ih fun i hi => hf i (Finset.mem_insert_of_mem hi)]

theorem map_jt_mulVec (n : ℕ) (hn : L.n0 ≤ n) {k : ℕ}
    (M : Matrix (Fin k) (Fin k) (MvPowerSeries (Fin S.g) Cp)) (w : Fin k → MvPowerSeries (Fin S.g) Cp)
    (hM : ∀ i j, M i j ∈ tateAlgebraEqualRadius Cp S.g (Y.rho n)) (hw : ∀ i, w i ∈ tateAlgebraEqualRadius Cp S.g (Y.rho n)) :
    (M.map (Y.jt n)).mulVec (fun i => Y.jt n (w i)) = fun i => Y.jt n (M.mulVec w i) := by
  funext i
  simp only [Matrix.mulVec, dotProduct, Matrix.map_apply]
  rw [jt_map_sum n hn _ _ fun j _ => Subring.mul_mem _ (hM i j) (hw j)]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Y.jt_mul n hn _ (hM i j) _ (hw j)]

theorem ds_mem_tateAlgebraEqualRadius {r : ℝ} (hr : r ∈ admissibleNormRadii Cp p) {f : MvPowerSeries (Fin S.g) Cp}
    (hf : f ∈ tateAlgebraEqualRadius Cp S.g r) : Y.ds f ∈ tateAlgebraEqualRadius Cp S.g r := by
  rw [Y.derivationEq]
  have h0 : 0 < r := lt_of_lt_of_le (Real.rpow_pos_of_pos (by exact_mod_cast (Fact.out : p.Prime).pos) _) hr.1
  refine Subring.mul_mem _ (MvPowerSeries.isRestricted_C _ _) ?_
  exact (AbsoluteGrothendieck.PadicPeriodAnalysis.TateGaussNorm.tateVectorFieldBound_thm Y.gc Y.gc_int (fun _ => r) (fun _ => ⟨h0, hr.2.1⟩) f hf).1

theorem idempotent_column_mem_sections (n : ℕ) (j : Fin N.B.n) :
    (fun k => N.B.e (Y.rho n) k j) ∈ idempotentBundleSections (N.B.e (Y.rho n)) (Y.rho n) := by
  refine ⟨fun k => N.B.e_mem _ (Y.rho_mem n) k j, ?_⟩
  funext i
  have h := congrFun (congrFun (N.B.e_idem _ (Y.rho_mem n)) i) j
  simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct] using h

theorem sum_smul_column_eq_of_mulVec_eq_self {E : Matrix (Fin N.B.n) (Fin N.B.n) (MvPowerSeries (Fin S.g) Cp)}
    {w : Fin N.B.n → MvPowerSeries (Fin S.g) Cp} (hw : E.mulVec w = w) :
    ∑ j, w j • (fun k => E k j) = w := by
  conv_rhs => rw [← hw]
  funext i
  simp [Matrix.mulVec, dotProduct, Finset.sum_apply, mul_comm]

theorem levelConnection_apply (n : ℕ) (v : Fin N.B.n → S.Ainf) :
    levelConnection N n v = ∑ j, (Y.dA n (v j) • idempotentColumn N n j + v j • connectionOfColumn N n j) := rfl

theorem levelConnection_smul (n : ℕ) (c : S.Ainf) (v : Fin N.B.n → S.Ainf)
    (hv : ((N.B.e (Y.rho n)).map (Y.jt n)).mulVec v = v) :
    levelConnection N n (c • v) = Y.dA n c • v + c • levelConnection N n v := by
  rw [levelConnection_apply, levelConnection_apply]
  funext i
  have hvi := congrFun hv i
  simp only [Matrix.mulVec, dotProduct, Matrix.map_apply] at hvi
  simp only [Finset.sum_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, dA_mul_leibniz, idempotentColumn,
    connectionOfColumn]
  conv_rhs => rw [← hvi]
  simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  ring

theorem levelConnection_jt (n : ℕ) (hn : L.n0 ≤ n) (w : Fin N.B.n → MvPowerSeries (Fin S.g) Cp)
    (hw : w ∈ idempotentBundleSections (N.B.e (Y.rho n)) (Y.rho n)) :
    levelConnection N n (fun i => Y.jt n (w i)) = fun i => Y.jt n (N.B.na w i) := by
  have hρ := Y.rho_mem n
  have hcol := idempotent_column_mem_sections N n
  have hsum : N.B.na w = ∑ j, (Y.ds (w j) • (fun k => N.B.e (Y.rho n) k j) +
      w j • N.B.na (fun k => N.B.e (Y.rho n) k j)) := by
    conv_lhs => rw [← sum_smul_column_eq_of_mulVec_eq_self N hw.2]
    rw [map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    exact N.B.nabla_leibniz _ hρ _ (hw.1 j) _ (hcol j)
  rw [levelConnection_apply, hsum]
  funext i
  simp only [Finset.sum_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, idempotentColumn, connectionOfColumn]
  have hna : ∀ j, N.B.na (fun k => N.B.e (Y.rho n) k j) ∈ idempotentBundleSections (N.B.e (Y.rho n)) (Y.rho n) :=
    fun j => N.B.connectionMem _ hρ _ (hcol j)
  rw [jt_map_sum n hn _ _ fun j _ => Subring.add_mem _
    (Subring.mul_mem _ (ds_mem_tateAlgebraEqualRadius hρ (hw.1 j)) ((hcol j).1 i))
    (Subring.mul_mem _ (hw.1 j) ((hna j).1 i))]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Y.jt_add n hn _ (Subring.mul_mem _ (ds_mem_tateAlgebraEqualRadius hρ (hw.1 j)) ((hcol j).1 i)) _
      (Subring.mul_mem _ (hw.1 j) ((hna j).1 i)),
    Y.jt_mul n hn _ (ds_mem_tateAlgebraEqualRadius hρ (hw.1 j)) _ ((hcol j).1 i),
    Y.jt_mul n hn _ (hw.1 j) _ ((hna j).1 i), Y.levelRestriction_leafDeriv n hn _ (hw.1 j)]

theorem map_jt_mulVec_eq_of_fixed (n : ℕ) (hn : L.n0 ≤ n) (E : Matrix (Fin N.B.n) (Fin N.B.n) (MvPowerSeries (Fin S.g) Cp))
    (hE : ∀ i j, E i j ∈ tateAlgebraEqualRadius Cp S.g (Y.rho n)) (w : Fin N.B.n → MvPowerSeries (Fin S.g) Cp)
    (hw : ∀ i, w i ∈ tateAlgebraEqualRadius Cp S.g (Y.rho n)) (hEw : E.mulVec w = w) :
    (E.map (Y.jt n)).mulVec (fun i => Y.jt n (w i)) = fun i => Y.jt n (w i) := by
  rw [map_jt_mulVec n hn E w hE hw, hEw]

theorem mulVec_comb {M : Matrix (Fin N.B.n) (Fin N.B.n) S.Ainf} (c d : Fin N.B.n → S.Ainf)
    (u u' : Fin N.B.n → Fin N.B.n → S.Ainf) (hu : ∀ j, M.mulVec (u j) = u j)
    (hu' : ∀ j, M.mulVec (u' j) = u' j) :
    M.mulVec (∑ j, (c j • u j + d j • u' j)) = ∑ j, (c j • u j + d j • u' j) := by
  simp [Matrix.mulVec_sum, Matrix.mulVec_add, Matrix.mulVec_smul, hu, hu']

theorem sum_smul_add_smul_apply_mem_A {n : ℕ} (c d : Fin N.B.n → S.Ainf) (u u' : Fin N.B.n → Fin N.B.n → S.Ainf)
    (hc : ∀ j, c j ∈ S.A n ⊤) (hd : ∀ j, d j ∈ S.A n ⊤) (hu : ∀ j i, u j i ∈ S.A n ⊤)
    (hu' : ∀ j i, u' j i ∈ S.A n ⊤) (i : Fin N.B.n) :
    (∑ j, (c j • u j + d j • u' j)) i ∈ S.A n ⊤ := by
  simp only [Finset.sum_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  exact Subring.sum_mem _ fun j _ => Subring.add_mem _ (Subring.mul_mem _ (hc j) (hu j i))
    (Subring.mul_mem _ (hd j) (hu' j i))

theorem map_jt_mul_map_jt (n : ℕ) (hn : L.n0 ≤ n) (A B : Matrix (Fin N.B.n) (Fin N.B.n) (MvPowerSeries (Fin S.g) Cp))
    (hA : ∀ i j, A i j ∈ tateAlgebraEqualRadius Cp S.g (Y.rho n)) (hB : ∀ i j, B i j ∈ tateAlgebraEqualRadius Cp S.g (Y.rho n)) :
    A.map (Y.jt n) * B.map (Y.jt n) = (A * B).map (Y.jt n) := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.map_apply]
  rw [jt_map_sum n hn _ _ fun k _ => Subring.mul_mem _ (hA i k) (hB k j)]
  exact Finset.sum_congr rfl fun k _ => (Y.jt_mul n hn _ (hA i k) _ (hB k j)).symm

theorem levelConnectionProps_thm : levelConnectionProps N := by
  intro n hn
  have hρ := Y.rho_mem n
  have hcol := idempotent_column_mem_sections N n
  have hna : ∀ j, N.B.na (fun k => N.B.e (Y.rho n) k j) ∈ idempotentBundleSections (N.B.e (Y.rho n)) (Y.rho n) :=
    fun j => N.B.connectionMem _ hρ _ (hcol j)
  have hcolfix : ∀ j, ((N.B.e (Y.rho n)).map (Y.jt n)).mulVec (idempotentColumn N n j) = idempotentColumn N n j :=
    fun j => map_jt_mulVec_eq_of_fixed N n hn _ (N.B.e_mem _ hρ) _ (hcol j).1 (hcol j).2
  have hncolfix : ∀ j, ((N.B.e (Y.rho n)).map (Y.jt n)).mulVec (connectionOfColumn N n j) = connectionOfColumn N n j :=
    fun j => map_jt_mulVec_eq_of_fixed N n hn _ (N.B.e_mem _ hρ) _ (hna j).1 (hna j).2
  have hcolmem : ∀ j i, idempotentColumn N n j i ∈ S.A n ⊤ :=
    fun j i => Y.levelRestriction_mem₂ n hn _ (N.B.e_mem _ hρ i j)
  have hncolmem : ∀ j i, connectionOfColumn N n j i ∈ S.A n ⊤ :=
    fun j i => Y.levelRestriction_mem₂ n hn _ ((hna j).1 i)
  refine ⟨?_, ?_, fun w hw => levelConnection_jt N n hn w hw, ?_⟩
  · rintro v ⟨hv1, hv2⟩
    refine ⟨fun i => ?_, ?_⟩
    · rw [levelConnection_apply]
      exact sum_smul_add_smul_apply_mem_A N _ _ _ _ (fun j => dA_mem_A n n (hv1 j)) hv1 hcolmem hncolmem i
    · rw [levelConnection_apply]
      exact mulVec_comb N _ _ _ _ hcolfix hncolfix
  · rintro c - v ⟨-, hv2⟩
    exact levelConnection_smul N n c v hv2
  · intro E hE hEE heE hEe hstab v hv
    obtain ⟨hv1, hv2⟩ := hv
    have hEcol : ∀ j, (fun k => E k j) ∈ subbundleSections N E (Y.rho n) := by
      intro j
      refine ⟨⟨fun k => hE k j, ?_⟩, ?_⟩
      · funext i
        have h := congrFun (congrFun heE i) j
        simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct] using h
      · funext i
        have h := congrFun (congrFun hEE i) j
        simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct] using h
    set Ec : Fin N.B.n → Fin N.B.n → S.Ainf := fun j i => Y.jt n (E i j) with hEc
    have hvsum : v = ∑ j, v j • Ec j := by
      conv_lhs => rw [← hv2]
      funext i
      simp [Ec, Matrix.mulVec, dotProduct, Finset.sum_apply, mul_comm]
    have hEcfix_e : ∀ j, ((N.B.e (Y.rho n)).map (Y.jt n)).mulVec (Ec j) = Ec j :=
      fun j => map_jt_mulVec_eq_of_fixed N n hn _ (N.B.e_mem _ hρ) _ (fun k => hE k j) (hEcol j).1.2
    have hnaEc : ∀ j, levelConnection N n (Ec j) = fun i => Y.jt n (N.B.na (fun k => E k j) i) :=
      fun j => levelConnection_jt N n hn _ (hEcol j).1
    have hnaE : ∀ j, N.B.na (fun k => E k j) ∈ subbundleSections N E (Y.rho n) := fun j => hstab _ (hEcol j)
    have hv' : levelConnection N n v = ∑ j, (Y.dA n (v j) • Ec j + v j • levelConnection N n (Ec j)) := by
      conv_lhs => rw [hvsum]
      rw [map_sum]
      exact Finset.sum_congr rfl fun j _ => by rw [levelConnection_smul N n _ _ (hEcfix_e j)]
    rw [hv']
    simp only [hnaEc]
    refine ⟨fun i => sum_smul_add_smul_apply_mem_A N _ _ _ _ (fun j => dA_mem_A n n (hv1 j)) hv1
      (fun j i => Y.levelRestriction_mem₂ n hn _ (hE i j)) (fun j i => Y.levelRestriction_mem₂ n hn _ ((hnaE j).1.1 i)) i, ?_⟩
    exact mulVec_comb N _ _ _ _
      (fun j => map_jt_mulVec_eq_of_fixed N n hn _ hE _ (fun k => hE k j) (hEcol j).2)
      (fun j => map_jt_mulVec_eq_of_fixed N n hn _ hE _ (hnaE j).1.1 (hnaE j).2)

end Spec

end

end AbsoluteGrothendieck.PadicPeriodAnalysis.LeafBundleTheorem
