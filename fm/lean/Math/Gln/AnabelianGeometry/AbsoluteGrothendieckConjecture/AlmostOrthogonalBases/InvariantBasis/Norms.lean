import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.AlmostOrthogonalBases.BoundStatements
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.Invariants.SupNorm
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.Invariants.SmallExponentSubgroup
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.Invariants.KummerSpectralNormMultiplicative
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.KummerTheory.KummerLemma
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.WeierstrassInvariant.Lemmas
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.WeierstrassInvariant.RestrictionExponential
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.Invariants.ComponentLemmas
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.ComponentDecomposition.BaseChange.Quotients

namespace AbsoluteGrothendieck.UniformSenBounds.Core

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.PadicPeriodAnalysis.Defs.W4Base AbsoluteGrothendieck.PadicPeriodAnalysis.Stmt AbsoluteGrothendieck.LeafBundles.LeafBundleExample MvPowerSeries

noncomputable section

variable {p : ℕ} [Fact p.Prime] {Cp : Type} [NontriviallyNormedField Cp]
    [IsUltrametricDist Cp] [CompleteSpace Cp] [IsAlgClosed Cp] [CharZero Cp]
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MulSemiringAction G Cp] (S : W4Base p Cp G)

theorem mem_tateRepresentableSubring_of_mem_A {n : ℕ} {x : S.Ainf} (hx : x ∈ S.A n S.F') :
    x ∈ AbsoluteGrothendieck.PadicPeriodAnalysis.PeriodInvariants.Snorm.tateRepresentableSubring S :=
  AbsoluteGrothendieck.PadicPeriodAnalysis.PeriodInvariants.Snorm.A_le_R0 S n (S.levelAlgebra_mono_subfield n le_top hx)

theorem spectral_snorm_nonneg (x : S.Ainf) : 0 ≤ S.snorm x :=
  AbsoluteGrothendieck.PadicPeriodAnalysis.PeriodInvariants.Snorm.snorm_nonneg S x

theorem snorm_add_le_max_of_mem {n : ℕ} {x y : S.Ainf} (hx : x ∈ S.A n S.F') (hy : y ∈ S.A n S.F') :
    S.snorm (x + y) ≤ max (S.snorm x) (S.snorm y) :=
  AbsoluteGrothendieck.PadicPeriodAnalysis.PeriodInvariants.Snorm.snorm_add_le S (mem_tateRepresentableSubring_of_mem_A S hx) (mem_tateRepresentableSubring_of_mem_A S hy)

theorem spectral_snorm_neg (x : S.Ainf) : S.snorm (-x) = S.snorm x :=
  AbsoluteGrothendieck.PadicPeriodAnalysis.PeriodInvariants.Snorm.snorm_neg S x

theorem snorm_sub_le_max_of_mem {n : ℕ} {x y : S.Ainf} (hx : x ∈ S.A n S.F') (hy : y ∈ S.A n S.F') :
    S.snorm (x - y) ≤ max (S.snorm x) (S.snorm y) := by
  rw [sub_eq_add_neg, ← spectral_snorm_neg S y]
  exact snorm_add_le_max_of_mem S hx (neg_mem hy)

theorem snorm_mul_of_mem (hW : W4Norm S) {n : ℕ} (hT : S.T ⊆ (S.lat n : Set (padicRationalSpace p S.h)))
    {x y : S.Ainf} (hx : x ∈ S.A n S.F') (hy : y ∈ S.A n S.F') :
    S.snorm (x * y) = S.snorm x * S.snorm y :=
  (AbsoluteGrothendieck.PadicPeriodAnalysis.PeriodInvariants.KummerSupNorm.supNormMultiplicative_holds S hW S.F' S.F'_closed le_rfl n hT).1 x hx y hy

theorem snorm_mono_zero_eq_gauss (hW : W4Norm S) {n : ℕ} (hT : S.T ⊆ (S.lat n : Set (padicRationalSpace p S.h)))
    {k : S.PS} (hk : k ∈ S.PolydiscTateAlgebra S.F') : S.snorm (S.mono 0 k) = S.gauss k :=
  (AbsoluteGrothendieck.PadicPeriodAnalysis.PeriodInvariants.KummerSupNorm.supNormMultiplicative_holds S hW S.F' S.F'_closed le_rfl n hT).2.1 k hk

theorem eq_zero_of_snorm_eq_zero_of_mem (hW : W4Norm S) {n : ℕ} (hT : S.T ⊆ (S.lat n : Set (padicRationalSpace p S.h)))
    {x : S.Ainf} (hx : x ∈ S.A n S.F') (h0 : S.snorm x = 0) : x = 0 :=
  (AbsoluteGrothendieck.PadicPeriodAnalysis.PeriodInvariants.KummerSupNorm.supNormMultiplicative_holds S hW S.F' S.F'_closed le_rfl n hT).2.2 x hx h0

theorem snorm_pos_of_ne_zero_of_mem (hW : W4Norm S) {n : ℕ} (hT : S.T ⊆ (S.lat n : Set (padicRationalSpace p S.h)))
    {x : S.Ainf} (hx : x ∈ S.A n S.F') (h0 : x ≠ 0) : 0 < S.snorm x :=
  lt_of_le_of_ne (spectral_snorm_nonneg S x) (fun h => h0 (eq_zero_of_snorm_eq_zero_of_mem S hW hT hx h.symm))

theorem mono0_mem {n : ℕ} {k : S.PS} (hk : k ∈ S.PolydiscTateAlgebra S.F') : S.mono 0 k ∈ S.A n S.F' :=
  AbsoluteGrothendieck.PadicPeriodAnalysis.ComponentDecomposition.Lift.mono_mem_levelAlgebra S (zero_mem _) hk

theorem mono_mem_A_of_mem_lat₂ {n : ℕ} {a : padicRationalSpace p S.h} {k : S.PS} (ha : a ∈ S.lat n)
    (hk : k ∈ S.PolydiscTateAlgebra S.F') : S.mono a k ∈ S.A n S.F' :=
  AbsoluteGrothendieck.PadicPeriodAnalysis.ComponentDecomposition.Lift.mono_mem_levelAlgebra S ha hk

theorem mono0_mul (f g : S.PS) : S.mono 0 (f * g) = S.mono 0 f * S.mono 0 g := by
  rw [AbsoluteGrothendieck.PadicPeriodAnalysis.PeriodInvariants.Snorm.mono_mul_mono_eq, add_zero]

theorem ainf_mono_add (a : padicRationalSpace p S.h) (f g : S.PS) :
    S.mono a (f + g) = S.mono a f + S.mono a g := by
  simp only [W4Base.mono, AddMonoidAlgebra.single_add, map_add]

theorem ainf_mono_neg (a : padicRationalSpace p S.h) (f : S.PS) : S.mono a (-f) = -S.mono a f := by
  simp only [W4Base.mono, AddMonoidAlgebra.single_neg, map_neg]

theorem almostOrth_mono_sub (a : padicRationalSpace p S.h) (f g : S.PS) :
    S.mono a (f - g) = S.mono a f - S.mono a g := by
  rw [sub_eq_add_neg, ainf_mono_add, ainf_mono_neg, ← sub_eq_add_neg]

theorem ainf_mono_zero (a : padicRationalSpace p S.h) : S.mono a 0 = 0 := by
  simp only [W4Base.mono, AddMonoidAlgebra.single_zero, map_zero]

theorem mono0_one : S.mono 0 1 = 1 := AbsoluteGrothendieck.PadicPeriodAnalysis.PeriodInvariants.Snorm.mono_zero_one S

theorem ainf_mono_sum {ι : Type*} (s : Finset ι) (a : padicRationalSpace p S.h) (f : ι → S.PS) :
    S.mono a (∑ i ∈ s, f i) = ∑ i ∈ s, S.mono a (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [ainf_mono_zero]
  | insert j s hj ih => rw [Finset.sum_insert hj, Finset.sum_insert hj, ainf_mono_add, ih]

theorem gauss_mul_of_mem_OP {f g : S.PS} (hf : f ∈ S.PolydiscTateAlgebra S.F') (hg : g ∈ S.PolydiscTateAlgebra S.F') :
    S.gauss (f * g) = S.gauss f * S.gauss g := AbsoluteGrothendieck.PadicPeriodAnalysis.R.gauss_mul_of_mem_OP₂ S hf hg

theorem gauss_pos_of_mem_OP {f : S.PS} (hf : f ∈ S.PolydiscTateAlgebra S.F') (h0 : f ≠ 0) : 0 < S.gauss f :=
  AbsoluteGrothendieck.PadicPeriodAnalysis.R.gauss_pos_of_mem_OP₂ S hf h0

theorem powerSeries_gauss_nonneg (f : S.PS) : 0 ≤ S.gauss f :=
  AbsoluteGrothendieck.PadicPeriodAnalysis.PeriodInvariants.Snorm.gauss_nonneg₂ S f

theorem gauss_act (σ : G) (f : S.PS) : S.gauss (S.semilinearActPowerSeries σ f) = S.gauss f :=
  AbsoluteGrothendieck.PadicPeriodAnalysis.R.gauss_semilinearActPowerSeries₂ S σ f

theorem semilinearActPowerSeries_mul (σ : G) (f g : S.PS) :
    S.semilinearActPowerSeries σ (f * g) = S.semilinearActPowerSeries σ f * S.semilinearActPowerSeries σ g := by
  rw [← twistedPowerSeriesActionHom_eq, ← twistedPowerSeriesActionHom_eq, ← twistedPowerSeriesActionHom_eq, map_mul]

theorem semilinearActPowerSeries_add (σ : G) (f g : S.PS) :
    S.semilinearActPowerSeries σ (f + g) = S.semilinearActPowerSeries σ f + S.semilinearActPowerSeries σ g := by
  rw [← twistedPowerSeriesActionHom_eq, ← twistedPowerSeriesActionHom_eq, ← twistedPowerSeriesActionHom_eq, map_add]

theorem semilinearActPowerSeries_sub (σ : G) (f g : S.PS) :
    S.semilinearActPowerSeries σ (f - g) = S.semilinearActPowerSeries σ f - S.semilinearActPowerSeries σ g := by
  rw [← twistedPowerSeriesActionHom_eq, ← twistedPowerSeriesActionHom_eq, ← twistedPowerSeriesActionHom_eq, map_sub]

theorem semilinearActPowerSeries_zero (σ : G) : S.semilinearActPowerSeries σ 0 = 0 := by
  rw [← twistedPowerSeriesActionHom_eq, map_zero]

theorem semilinearActPowerSeries_one (σ : G) : S.semilinearActPowerSeries σ 1 = 1 := by
  rw [← twistedPowerSeriesActionHom_eq, map_one]

theorem semilinearActPowerSeries_mem_OP (σ : G) {f : S.PS} (hf : f ∈ S.PolydiscTateAlgebra S.F') : S.semilinearActPowerSeries σ f ∈ S.PolydiscTateAlgebra S.F' :=
  AbsoluteGrothendieck.PadicPeriodAnalysis.PeriodInvariants.semilinearActPowerSeries_mem_of_isClosed S S.F'_closed σ (S.F'_stable σ) hf

theorem semilinearActPowerSeries_ne_zero (σ : G) {f : S.PS} (hf : f ≠ 0) : S.semilinearActPowerSeries σ f ≠ 0 := by
  intro h
  apply hf
  have := congrArg (S.semilinearActPowerSeries σ⁻¹) h
  rwa [semilinearActPowerSeries_inv_apply, semilinearActPowerSeries_zero] at this

theorem ainfAction_mono (σ : G) (a : padicRationalSpace p S.h) (f : S.PS) :
    ainfAction S σ (S.mono a f) = S.mono (S.act σ a) (S.semilinearActPowerSeries σ f) := ainfAction_mono₂ S σ a f

theorem actA_mono0 (σ : G) (f : S.PS) :
    ainfAction S σ (S.mono 0 f) = S.mono 0 (S.semilinearActPowerSeries σ f) := by
  rw [ainfAction_mono₂, map_zero]

theorem ainfAction_mem_A (σ : G) {n : ℕ} {x : S.Ainf} (hx : x ∈ S.A n S.F') :
    ainfAction S σ x ∈ S.A n S.F' := by
  have hle : S.A n S.F' ≤ (S.A n S.F').comap (ainfAction S σ).toRingHom := by
    refine Subring.closure_le.2 ?_
    rintro y ⟨a, ha, f, hf, rfl⟩
    show ainfAction S σ (S.mono a f) ∈ S.A n S.F'
    rw [ainfAction_mono₂]
    exact mono_mem_A_of_mem_lat₂ S (AbsoluteGrothendieck.PadicPeriodAnalysis.PeriodInvariants.Snorm.act_mem_lat S σ ha) (semilinearActPowerSeries_mem_OP S σ hf)
  exact hle hx

def entriesMem (n : ℕ) {Q : ℕ} (v : Fin Q → S.Ainf) : Prop := ∀ i, v i ∈ S.A n S.F'

variable {S}

theorem entriesMem_add {n Q : ℕ} {v w : Fin Q → S.Ainf} (hv : entriesMem S n v) (hw : entriesMem S n w) :
    entriesMem S n (v + w) := fun i => add_mem (hv i) (hw i)

theorem entriesMem_sub {n Q : ℕ} {v w : Fin Q → S.Ainf} (hv : entriesMem S n v) (hw : entriesMem S n w) :
    entriesMem S n (v - w) := fun i => sub_mem (hv i) (hw i)

theorem entriesMem_neg {n Q : ℕ} {v : Fin Q → S.Ainf} (hv : entriesMem S n v) :
    entriesMem S n (-v) := fun i => neg_mem (hv i)

theorem entriesMem_zero {n Q : ℕ} : entriesMem S n (0 : Fin Q → S.Ainf) := fun _ => zero_mem _

theorem entriesMem_smul {n Q : ℕ} {c : S.Ainf} {v : Fin Q → S.Ainf} (hc : c ∈ S.A n S.F')
    (hv : entriesMem S n v) : entriesMem S n (c • v) := fun i => mul_mem hc (hv i)

theorem entriesMem_sum {n Q : ℕ} {ι : Type*} (s : Finset ι) {v : ι → Fin Q → S.Ainf}
    (hv : ∀ j ∈ s, entriesMem S n (v j)) : entriesMem S n (∑ j ∈ s, v j) := by
  intro i
  rw [Finset.sum_apply]
  exact Subring.sum_mem _ fun j hj => hv j hj i

variable (S)

theorem vectorSpectralNorm_nonneg {Q : ℕ} (v : Fin Q → S.Ainf) : 0 ≤ vectorSpectralNorm S v :=
  Real.iSup_nonneg fun i => spectral_snorm_nonneg S (v i)

theorem snorm_le_vectorSpectralNorm {Q : ℕ} (v : Fin Q → S.Ainf) (i : Fin Q) : S.snorm (v i) ≤ vectorSpectralNorm S v := by
  unfold vectorSpectralNorm
  exact le_ciSup (f := fun j => S.snorm (v j)) (Set.finite_range _).bddAbove i

theorem vectorSpectralNorm_le_of_forall_le {Q : ℕ} {v : Fin Q → S.Ainf} {M : ℝ} (hM : 0 ≤ M)
    (h : ∀ i, S.snorm (v i) ≤ M) : vectorSpectralNorm S v ≤ M :=
  Real.iSup_le h hM

theorem vectorSpectralNorm_add_le_max {n Q : ℕ} {v w : Fin Q → S.Ainf} (hv : entriesMem S n v) (hw : entriesMem S n w) :
    vectorSpectralNorm S (v + w) ≤ max (vectorSpectralNorm S v) (vectorSpectralNorm S w) :=
  vectorSpectralNorm_le_of_forall_le S (le_max_of_le_left (vectorSpectralNorm_nonneg S v)) fun i =>
    (snorm_add_le_max_of_mem S (hv i) (hw i)).trans
      (max_le_max (snorm_le_vectorSpectralNorm S v i) (snorm_le_vectorSpectralNorm S w i))

theorem vectorSpectralNorm_neg {Q : ℕ} (v : Fin Q → S.Ainf) : vectorSpectralNorm S (-v) = vectorSpectralNorm S v := by
  unfold vectorSpectralNorm
  congr 1
  funext i
  exact spectral_snorm_neg S (v i)

theorem vectorSpectralNorm_sub_le_max {n Q : ℕ} {v w : Fin Q → S.Ainf} (hv : entriesMem S n v) (hw : entriesMem S n w) :
    vectorSpectralNorm S (v - w) ≤ max (vectorSpectralNorm S v) (vectorSpectralNorm S w) := by
  rw [sub_eq_add_neg, ← vectorSpectralNorm_neg S w]
  exact vectorSpectralNorm_add_le_max S hv (entriesMem_neg hw)

theorem vectorSpectralNorm_smul_of_entriesMem (hW : W4Norm S) {n : ℕ} (hT : S.T ⊆ (S.lat n : Set (padicRationalSpace p S.h)))
    {Q : ℕ} {c : S.Ainf} {v : Fin Q → S.Ainf} (hc : c ∈ S.A n S.F') (hv : entriesMem S n v) :
    vectorSpectralNorm S (c • v) = S.snorm c * vectorSpectralNorm S v := by
  unfold vectorSpectralNorm
  rw [Real.mul_iSup_of_nonneg (spectral_snorm_nonneg S c)]
  congr 1
  funext i
  exact snorm_mul_of_mem S hW hT hc (hv i)

theorem vectorSpectralNorm_sum_le_of_entriesMem {n Q : ℕ} {ι : Type*} (s : Finset ι) {v : ι → Fin Q → S.Ainf}
    (hv : ∀ j ∈ s, entriesMem S n (v j)) {M : ℝ} (hM : 0 ≤ M)
    (hb : ∀ j ∈ s, vectorSpectralNorm S (v j) ≤ M) : vectorSpectralNorm S (∑ j ∈ s, v j) ≤ M := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty]
    exact vectorSpectralNorm_le_of_forall_le S hM fun i => by
      rw [Pi.zero_apply, show S.snorm 0 = 0 from ?_]
      · exact hM
      · exact le_antisymm ((AbsoluteGrothendieck.PadicPeriodAnalysis.PeriodInvariants.Snorm.tate_snorm_le_qnorm S 0).trans
          (AbsoluteGrothendieck.PadicPeriodAnalysis.PeriodInvariants.Snorm.qnorm_zero S).le) (spectral_snorm_nonneg S 0)
  | insert j s hj ih =>
    rw [Finset.sum_insert hj]
    have hs : ∀ k ∈ s, entriesMem S n (v k) := fun k hk => hv k (Finset.mem_insert_of_mem hk)
    exact (vectorSpectralNorm_add_le_max S (hv j (Finset.mem_insert_self j s)) (entriesMem_sum s hs)).trans
      (max_le (hb j (Finset.mem_insert_self j s))
        (ih hs fun k hk => hb k (Finset.mem_insert_of_mem hk)))

theorem eq_zero_of_vectorSpectralNorm_eq_zero (hW : W4Norm S) {n : ℕ} (hT : S.T ⊆ (S.lat n : Set (padicRationalSpace p S.h)))
    {Q : ℕ} {v : Fin Q → S.Ainf} (hv : entriesMem S n v) (h0 : vectorSpectralNorm S v = 0) : v = 0 := by
  funext i
  exact eq_zero_of_snorm_eq_zero_of_mem S hW hT (hv i)
    (le_antisymm (h0 ▸ snorm_le_vectorSpectralNorm S v i) (spectral_snorm_nonneg S _))

def matrixTwistedVectorAction {Q : ℕ} (Ut : G → Matrix (Fin Q) (Fin Q) S.Ainf) (σ : G) (v : Fin Q → S.Ainf) :
    Fin Q → S.Ainf := (Ut σ).mulVec (entrywiseAction S σ v)

theorem matrixTwistedVectorAction_add {Q : ℕ} (Ut : G → Matrix (Fin Q) (Fin Q) S.Ainf) (σ : G)
    (v w : Fin Q → S.Ainf) : matrixTwistedVectorAction S Ut σ (v + w) = matrixTwistedVectorAction S Ut σ v + matrixTwistedVectorAction S Ut σ w := by
  unfold matrixTwistedVectorAction
  rw [← Matrix.mulVec_add]
  congr 1
  funext i
  simp [entrywiseAction]

theorem matrixTwistedVectorAction_neg {Q : ℕ} (Ut : G → Matrix (Fin Q) (Fin Q) S.Ainf) (σ : G)
    (v : Fin Q → S.Ainf) : matrixTwistedVectorAction S Ut σ (-v) = -matrixTwistedVectorAction S Ut σ v := by
  unfold matrixTwistedVectorAction
  rw [← Matrix.mulVec_neg]
  congr 1
  funext i
  simp [entrywiseAction]

theorem matrixTwistedVectorAction_sub {Q : ℕ} (Ut : G → Matrix (Fin Q) (Fin Q) S.Ainf) (σ : G)
    (v w : Fin Q → S.Ainf) : matrixTwistedVectorAction S Ut σ (v - w) = matrixTwistedVectorAction S Ut σ v - matrixTwistedVectorAction S Ut σ w := by
  rw [sub_eq_add_neg, matrixTwistedVectorAction_add, matrixTwistedVectorAction_neg, ← sub_eq_add_neg]

theorem matrixTwistedVectorAction_smul {Q : ℕ} (Ut : G → Matrix (Fin Q) (Fin Q) S.Ainf) (σ : G) (c : S.Ainf)
    (v : Fin Q → S.Ainf) : matrixTwistedVectorAction S Ut σ (c • v) = ainfAction S σ c • matrixTwistedVectorAction S Ut σ v := by
  unfold matrixTwistedVectorAction
  rw [← Matrix.mulVec_smul]
  congr 1
  funext i
  simp [entrywiseAction]

theorem matrixTwistedVectorAction_zero {Q : ℕ} (Ut : G → Matrix (Fin Q) (Fin Q) S.Ainf) (σ : G) :
    matrixTwistedVectorAction S Ut σ (0 : Fin Q → S.Ainf) = 0 := by
  have h := matrixTwistedVectorAction_smul S Ut σ 0 0
  rwa [zero_smul, map_zero, zero_smul] at h

theorem matrixTwistedVectorAction_sum {Q : ℕ} (Ut : G → Matrix (Fin Q) (Fin Q) S.Ainf) (σ : G) {ι : Type*}
    (s : Finset ι) (v : ι → Fin Q → S.Ainf) :
    matrixTwistedVectorAction S Ut σ (∑ j ∈ s, v j) = ∑ j ∈ s, matrixTwistedVectorAction S Ut σ (v j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [matrixTwistedVectorAction_zero]
  | insert j s hj ih => rw [Finset.sum_insert hj, Finset.sum_insert hj, matrixTwistedVectorAction_add, ih]

theorem matrixTwistedVectorAction_comb {m Q : ℕ} (Ut : G → Matrix (Fin Q) (Fin Q) S.Ainf) (σ : G)
    (e : Fin m → Fin Q → S.Ainf) (he : ∀ k, matrixTwistedVectorAction S Ut σ (e k) = e k) (s : Finset (Fin m))
    (c : Fin m → S.Ainf) :
    matrixTwistedVectorAction S Ut σ (∑ j ∈ s, c j • e j) = ∑ j ∈ s, ainfAction S σ (c j) • e j := by
  rw [matrixTwistedVectorAction_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [matrixTwistedVectorAction_smul, he]

end

end AbsoluteGrothendieck.UniformSenBounds.Core
