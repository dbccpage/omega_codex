import Gln.ForMathlib.Compatibility02.Lemmas

open Matrix

noncomputable section

variable {O K : Type} [CommRing O] [Field K] [Algebra O K] {ι κ : Type}

abbrev Matrix.mapAlgebraMap (K : Type) [CommRing K] [Algebra O K] {ι κ : Type} (t : Matrix κ ι O) :
    Matrix κ ι K :=
  t.map (algebraMap O K)

theorem Matrix.mapAlgebraMap_smul_one [DecidableEq ι] (a : O) :
    (a • (1 : Matrix ι ι O)).mapAlgebraMap K = algebraMap O K a • 1 := by
  simp [mapAlgebraMap, Matrix.map_smul']

theorem Matrix.mapAlgebraMap_smul (a : O) (t : Matrix κ ι O) :
    (a • t).mapAlgebraMap K = algebraMap O K a • t.mapAlgebraMap K := by
  ext
  simp

variable [Fintype ι] [Fintype κ]

theorem Matrix.exists_mapAlgebraMap_eq_algebraMap_smul [IsDomain O] [IsFractionRing O K]
    (A : Matrix κ ι K) :
    ∃ (c : O) (t : Matrix κ ι O), c ≠ 0 ∧ t.mapAlgebraMap K = algebraMap O K c • A := by
  obtain ⟨c, hc⟩ := IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors O)
    fun x : κ × ι => A x.1 x.2
  choose t ht using hc
  exact ⟨c, of fun k i => t (k, i), nonZeroDivisors.coe_ne_zero c,
    Matrix.ext fun k i => (ht (k, i)).trans (Algebra.smul_def _ _)⟩
