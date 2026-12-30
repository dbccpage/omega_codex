import Gln.AutomorphicForms.GeneralLinear.MirabolicExpansion.Statement

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate BoundedContinuousFunction ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.MirabolicTowerExpansion
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.MirabolicExpansion

theorem mirabolicChain_mono_of_le {R : Type} [CommRing R] {n : ℕ} {p p' : ℕ} (hp : p ≤ p') {g : GL (Fin n) R} (h : IsUnipotentFromRow p g) : IsUnipotentFromRow p' g :=
  fun a b ha hb => h a b (hp.trans ha) hb

theorem lastRow_mul_of_qs {R : Type} [CommRing R] {n : ℕ} (hm : MatApi R n) {p : ℕ} (hp : p < n) {u : GL (Fin n) R} (hu : IsUnipotentFromRow p u)
    (g : GL (Fin n) R) : lastRow₄ (u * g) = lastRow₄ g := by
  have h1 : lastRow₄ u = lastRow₄ 1 := ((hm.z0 u).2.2.2.2.2.1 (by omega)).1 (mirabolicChain_mono_of_le (by omega) hu)
  rw [hm.lrow, h1, ← hm.lrow, one_mul]

theorem mirabolic_zs {R : Type} [CommRing R] {n : ℕ} (hm : MatApi R n) {l p : ℕ} {y : GL (Fin n) R} (hy : IsUnipotentTrivialColumns₂ l y) : IsUnipotentFromRow p y :=
  mirabolicChain_mono_of_le (Nat.zero_le _) (((hm.z0 y).1).1 hy.1)

theorem qs_upperLeft_embedding {R : Type} [CommRing R] {n : ℕ} (hm : MatApi R n) {p : ℕ} (hm' : MatApi R p) (h : p ≤ n) (a : GL (Fin p) R) :
    IsUnipotentFromRow p (up h a) := ((hm.up p h a).2.1 p le_rfl).2 (hm'.z0 a).2.2.2.2.1

variable {k : Type} [Field k] [NumberField k]
theorem cont_uni {n i : ℕ} : Continuous (uni : (Blk n i → Ad k) → G k n) := by
  have : Continuous (blk : (Blk n i → Ad k) → _) := continuous_matrix fun a b => by
    simp only [blk, of_apply]; split_ifs <;> fun_prop
  exact Units.continuous_iff.2 ⟨continuous_const.add this, continuous_const.sub this⟩
theorem cont_col {n l : ℕ} : Continuous (col l : (Fin l → Ad k) → G k n) :=
  cont_uni.comp (continuous_pi fun p => by split_ifs <;> fun_prop)
theorem continuous_adelic_lastRow {n : ℕ} : Continuous (lastRow₄ : G k n → Fin n → Ad k) := by
  unfold lastRow₄ lastEntry
  refine continuous_finsetSum _ fun a _ => ?_
  split_ifs
  · exact (continuous_apply a).comp (Units.continuous_val (M := Matrix (Fin n) (Fin n) (Ad k)))
  · exact continuous_const

theorem qs_rational {n : ℕ} (hm : MatApi k n) {p : ℕ} {γ : GL (Fin n) k} (h : IsUnipotentFromRow p γ) : IsUnipotentFromRow p (rat γ : G k n) :=
  ((hm.map (Ad k) (algebraMap k (Ad k))).2.2.2 γ).2.2.1 p h

theorem avg_mul_const [AdeleTopologyProperties k] {ι : Type} [Fintype ι] (F : (ι → Ad k) → ℂ) (c : ℂ) : avg (fun x => F x * c) = avg F * c := by
  simp only [avg, integral_mul_const]

variable {k' : Type} [Field k'] [NumberField k'] [Algebra k k']

abbrev J (X : Ext k k') (n : ℕ) : G k n →* G k' n := GeneralLinearGroup.map X.ι
abbrev GeneralLinearFieldInclusion (k k' : Type) [Field k] [Field k'] [Algebra k k'] (n : ℕ) : GL (Fin n) k →* GL (Fin n) k' :=
  GeneralLinearGroup.map (algebraMap k k')

theorem j_eq {n : ℕ} (hm : MatApi (Ad k') n) (X : Ext k k') (g : G k n) : X.j le_rfl g = J X n g := hm.reductionTheoryField1.1 _

theorem cont_J {n : ℕ} (X : Ext k k') : Continuous (J X n) :=
  Continuous.units_map _ (Continuous.matrix_map continuous_id X.cont)

theorem J_rat {n : ℕ} (X : Ext k k') (γ : GL (Fin n) k) : J X n (rat γ) = rat (GeneralLinearFieldInclusion k k' n γ) := by
  apply Units.ext
  ext a b
  exact X.alg _

theorem J_col {n : ℕ} (hm : MatApi (Ad k) n) (X : Ext k k') (l : ℕ) (x : Fin l → Ad k) : J X n (col l x) = col l (X.ι ∘ x) :=
  (hm.map (Ad k') X.ι).1 l x

theorem rat_col {n : ℕ} (hm : MatApi k n) (l : ℕ) (x : Fin l → k) : (rat (col l x) : G k n) = col l (ra x) :=
  (hm.map (Ad k) (algebraMap k (Ad k))).1 l x

theorem rat_up {n : ℕ} (hm : MatApi k n) {l : ℕ} (h : l ≤ n) (a : GL (Fin l) k) : (rat (up h a) : G k n) = up h (rat a) :=
  (hm.map (Ad k) (algebraMap k (Ad k))).2.1 l h a

theorem Jk_up_eq_up_Jk {n : ℕ} (hm : MatApi k n) {l : ℕ} (h : l ≤ n) (a : GL (Fin l) k) : GeneralLinearFieldInclusion k k' n (up h a) = up h (GeneralLinearFieldInclusion k k' l a) :=
  (hm.map k' (algebraMap k k')).2.1 l h a

end GeneralLinearForms.Proofs₂.MirabolicTowerExpansion
