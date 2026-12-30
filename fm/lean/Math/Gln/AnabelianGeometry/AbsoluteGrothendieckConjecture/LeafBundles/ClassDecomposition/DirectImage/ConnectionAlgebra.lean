import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.LeafBundles.ClassDecomposition.DirectImage.Idempotents
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.LeafBundleTheorem.PowerSeriesAction

namespace AbsoluteGrothendieck.LeafBundles.ClassDecomposition

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.PadicPeriodAnalysis.Defs.W4Base AbsoluteGrothendieck.PadicPeriodAnalysis.LeafBundleTheorem MvPowerSeries

noncomputable section

variable {p : ℕ} [Fact p.Prime] {Cp : Type} [NontriviallyNormedField Cp]
    [IsUltrametricDist Cp] [CompleteSpace Cp] [IsAlgClosed Cp] [CharZero Cp]
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MulSemiringAction G Cp]
    {S : W4Base p Cp G} {L : LeafData S} {Y : leafFunctionData S L}

theorem mulVec_eq_sum_smul_columns {ι R : Type*} [Fintype ι] [CommRing R] (M : Matrix ι ι R) (w : ι → R) :
    M.mulVec w = ∑ l, w l • (fun x => M x l) := by
  funext x
  simp only [Matrix.mulVec, dotProduct, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  exact Finset.sum_congr rfl fun l _ => mul_comm _ _

theorem powerSeriesFamilyIterate_mem_integralPowerSeries (k : ℕ) (i : Fin S.g) : S.powerSeriesFamilyIterate L.pp k i ∈ S.integralPowerSeries := by
  induction k generalizing i with
  | zero => exact X_mem_integralPowerSeries₂ (S := S) i
  | succ k ih =>
    intro I
    exact coeff_subst_le S ih (constantCoeff_powerSeriesFamilyIterate₂ k) (L.pp i) 1 (fun J => L.leafSeriesIntegral i J) I

theorem subst_iterate_mem_tateAlgebraEqualRadius (j : ℕ) {r : ℝ} (hr : r ∈ admissibleNormRadii Cp p) {f : MvPowerSeries (Fin S.g) Cp}
    (hf : f ∈ tateAlgebraEqualRadius Cp S.g r) : subst (S.powerSeriesFamilyIterate L.pp j) f ∈ tateAlgebraEqualRadius Cp S.g r :=
  (subst_mem_tate_and_gaussNorm_le S (powerSeriesFamilyIterate_mem_integralPowerSeries j) (constantCoeff_powerSeriesFamilyIterate₂ j) (radii_pos' hr).1
    (radii_pos' hr).2 hf).1

variable (Y) in
def vectorComponents (j : ℕ) {m : ℕ} (g : Fin m → MvPowerSeries (Fin S.g) Cp) :
    Fin m × (Fin S.h → Fin (p ^ j)) → MvPowerSeries (Fin S.g) Cp :=
  fun x => isogenyComponents Y j (g x.1) x.2

theorem vectorComponents_phi (hW : W4Norm S) (j : ℕ) {m : ℕ}
    {v : Fin m × (Fin S.h → Fin (p ^ j)) → MvPowerSeries (Fin S.g) Cp}
    (hv : ∀ x, v x ∈ tateAlgebraEqualRadius Cp S.g (Y.rho L.n0)) : vectorComponents Y j (sectionFromDirectImage Y j v) = v := by
  funext x
  show isogenyComponents Y j (isogenyRecombine Y j (fun κ => v (x.1, κ))) x.2 = v x
  rw [isogenyComponents_dec hW j _ fun κ => hv _]

theorem directImageSection_vectorComponents (hW : W4Norm S) (j : ℕ) {m : ℕ} {g : Fin m → MvPowerSeries (Fin S.g) Cp}
    (hg : ∀ i, g i ∈ decomposableSubring Y j) : sectionFromDirectImage Y j (vectorComponents Y j g) = g := by
  funext i
  exact ((isogenyComponents_spec hW j (hg i)).2).symm

theorem vectorComponents_mem (hW : W4Norm S) (j : ℕ) {m : ℕ} {g : Fin m → MvPowerSeries (Fin S.g) Cp}
    (hg : ∀ i, g i ∈ decomposableSubring Y j) (x : Fin m × (Fin S.h → Fin (p ^ j))) :
    vectorComponents Y j g x ∈ tateAlgebraEqualRadius Cp S.g (Y.rho L.n0) :=
  (isogenyComponents_spec hW j (hg x.1)).1 x.2

theorem directImageSection_add₂ (j : ℕ) {m : ℕ} (v w : Fin m × (Fin S.h → Fin (p ^ j)) → MvPowerSeries (Fin S.g) Cp) :
    sectionFromDirectImage Y j (v + w) = sectionFromDirectImage Y j v + sectionFromDirectImage Y j w := by
  funext i
  simp only [Pi.add_apply, directImageSection_apply]
  rw [isogenyRecombine_add]
  rfl

theorem directImageSection_smul (j : ℕ) {m : ℕ} (f : MvPowerSeries (Fin S.g) Cp)
    (v : Fin m × (Fin S.h → Fin (p ^ j)) → MvPowerSeries (Fin S.g) Cp) :
    sectionFromDirectImage Y j (f • v) = subst (S.powerSeriesFamilyIterate L.pp j) f • sectionFromDirectImage Y j v := by
  funext i
  simp only [Pi.smul_apply, smul_eq_mul, directImageSection_apply]
  rw [subst_iterate_mul_isogenyRecombine]

theorem directImageSection_zero (j : ℕ) {m : ℕ} :
    sectionFromDirectImage Y j (0 : Fin m × (Fin S.h → Fin (p ^ j)) → MvPowerSeries (Fin S.g) Cp) = 0 := by
  funext i
  exact isogenyRecombine_zero j

theorem directImageSection_sum (j : ℕ) {m : ℕ} {ι : Type*} (s : Finset ι)
    (v : ι → Fin m × (Fin S.h → Fin (p ^ j)) → MvPowerSeries (Fin S.g) Cp) :
    sectionFromDirectImage Y j (∑ l ∈ s, v l) = ∑ l ∈ s, sectionFromDirectImage Y j (v l) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using directImageSection_zero j
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, directImageSection_add₂, ih]

theorem vectorComponents_add (hW : W4Norm S) (j : ℕ) {m : ℕ} {g g' : Fin m → MvPowerSeries (Fin S.g) Cp}
    (hg : ∀ i, g i ∈ decomposableSubring Y j) (hg' : ∀ i, g' i ∈ decomposableSubring Y j) :
    vectorComponents Y j (g + g') = vectorComponents Y j g + vectorComponents Y j g' := by
  have h1 := vectorComponents_phi hW j (v := vectorComponents Y j g + vectorComponents Y j g')
    (fun x => add_mem (vectorComponents_mem hW j hg x) (vectorComponents_mem hW j hg' x))
  rw [directImageSection_add₂, directImageSection_vectorComponents hW j hg, directImageSection_vectorComponents hW j hg'] at h1
  exact h1

theorem vectorComponents_subst_smul (hW : W4Norm S) (j : ℕ) {m : ℕ} {f : MvPowerSeries (Fin S.g) Cp}
    (hf : f ∈ tateAlgebraEqualRadius Cp S.g (Y.rho L.n0)) {g : Fin m → MvPowerSeries (Fin S.g) Cp}
    (hg : ∀ i, g i ∈ decomposableSubring Y j) :
    vectorComponents Y j (subst (S.powerSeriesFamilyIterate L.pp j) f • g) = f • vectorComponents Y j g := by
  have h1 := vectorComponents_phi hW j (v := f • vectorComponents Y j g)
    (fun x => Subring.mul_mem _ hf (vectorComponents_mem hW j hg x))
  rw [directImageSection_smul, directImageSection_vectorComponents hW j hg] at h1
  exact h1

theorem vectorComponents_sum (hW : W4Norm S) (j : ℕ) {m : ℕ} {ι : Type*} (s : Finset ι)
    (g : ι → Fin m → MvPowerSeries (Fin S.g) Cp) (hg : ∀ l i, g l i ∈ decomposableSubring Y j) :
    vectorComponents Y j (∑ l ∈ s, g l) = ∑ l ∈ s, vectorComponents Y j (g l) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    have := vectorComponents_phi (Y := Y) hW j (m := m) (v := 0) (fun _ => zero_mem _)
    rwa [directImageSection_zero] at this
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha,
      vectorComponents_add hW j (hg a) (fun i => by rw [Finset.sum_apply]; exact Subring.sum_mem _ fun l _ => hg l i),
      ih]

variable (Y) in
def invScaledConstant (j : ℕ) : Cp := ((p : Cp) ^ j * Y.cs)⁻¹

variable (Y) in
def scaledConnectionRecompose (N : leafBundle S L Y) (j : ℕ)
    (v : Fin N.B.n × (Fin S.h → Fin (p ^ j)) → MvPowerSeries (Fin S.g) Cp) : Fin N.B.n → MvPowerSeries (Fin S.g) Cp :=
  (MvPowerSeries.C (invScaledConstant Y j) : MvPowerSeries (Fin S.g) Cp) • N.B.na (sectionFromDirectImage Y j v)

theorem scaledConnectionRecompose_add (N : leafBundle S L Y) (j : ℕ) (v w : Fin N.B.n × (Fin S.h → Fin (p ^ j)) → MvPowerSeries (Fin S.g) Cp) :
    scaledConnectionRecompose Y N j (v + w) = scaledConnectionRecompose Y N j v + scaledConnectionRecompose Y N j w := by
  simp only [scaledConnectionRecompose, directImageSection_add₂, map_add, smul_add]

theorem scaledConnectionRecompose_sum (N : leafBundle S L Y) (j : ℕ) {ι : Type*} (s : Finset ι)
    (v : ι → Fin N.B.n × (Fin S.h → Fin (p ^ j)) → MvPowerSeries (Fin S.g) Cp) :
    scaledConnectionRecompose Y N j (∑ l ∈ s, v l) = ∑ l ∈ s, scaledConnectionRecompose Y N j (v l) := by
  simp only [scaledConnectionRecompose, directImageSection_sum, map_sum, Finset.smul_sum]

theorem invScaledConstant_mul (j : ℕ) :
    (MvPowerSeries.C (invScaledConstant Y j) : MvPowerSeries (Fin S.g) Cp) * MvPowerSeries.C ((p : Cp) ^ j) *
      MvPowerSeries.C Y.cs = 1 := by
  rw [← map_mul, ← map_mul, invScaledConstant]
  have hp : ((p : Cp) ^ j) ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero)
  rw [mul_assoc, inv_mul_cancel₀ (mul_ne_zero hp Y.cs_ne), map_one]

theorem scaledConnectionRecompose_leib (N : leafBundle S L Y) (j : ℕ) {R : ℝ} (hR : R ∈ admissibleNormRadii Cp p)
    (f : MvPowerSeries (Fin S.g) Cp) (hf : subst (S.powerSeriesFamilyIterate L.pp j) f ∈ tateAlgebraEqualRadius Cp S.g R)
    (v : Fin N.B.n × (Fin S.h → Fin (p ^ j)) → MvPowerSeries (Fin S.g) Cp)
    (hv : sectionFromDirectImage Y j v ∈ idempotentBundleSections (N.B.e R) R) :
    scaledConnectionRecompose Y N j (f • v) = subst (S.powerSeriesFamilyIterate L.pp j) (vectorFieldDerivation Y.gc f) • sectionFromDirectImage Y j v +
      subst (S.powerSeriesFamilyIterate L.pp j) f • scaledConnectionRecompose Y N j v := by
  simp only [scaledConnectionRecompose]
  rw [directImageSection_smul, N.B.nabla_leibniz R hR _ hf _ hv, smul_add, ds_subst_isogenyIterate, Y.derivationEq, subst_isogenyIterate_C_mul, smul_smul,
    smul_comm (MvPowerSeries.C (invScaledConstant Y j) : MvPowerSeries (Fin S.g) Cp)]
  congr 1
  rw [show (MvPowerSeries.C (invScaledConstant Y j) : MvPowerSeries (Fin S.g) Cp) *
      (MvPowerSeries.C ((p : Cp) ^ j) * (MvPowerSeries.C Y.cs * subst (S.powerSeriesFamilyIterate L.pp j) (vectorFieldDerivation Y.gc f))) =
      (MvPowerSeries.C (invScaledConstant Y j) * MvPowerSeries.C ((p : Cp) ^ j) * MvPowerSeries.C Y.cs) *
        subst (S.powerSeriesFamilyIterate L.pp j) (vectorFieldDerivation Y.gc f) by ring, invScaledConstant_mul, one_mul]

end

end AbsoluteGrothendieck.LeafBundles.ClassDecomposition
