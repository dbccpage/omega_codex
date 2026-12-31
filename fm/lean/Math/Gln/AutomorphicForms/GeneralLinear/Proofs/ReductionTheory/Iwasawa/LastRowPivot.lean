import Gln.AutomorphicForms.GeneralLinear.Proofs.ReductionTheory.Iwasawa.LocalRowCompletion

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate BoundedContinuousFunction ContDiff ENNReal Matrix.Norms.Operator Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.IwasawaCompactSets
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory

variable {k : Type} [Field k] [NumberField k]

abbrev RealPlace₃ (k : Type) [Field k] [NumberField k] := {w : InfinitePlace k // InfinitePlace.IsReal w}
abbrev ComplexPlace₅ (k : Type) [Field k] [NumberField k] := {w : InfinitePlace k // InfinitePlace.IsComplex w}

def phR (w : RealPlace₃ k) : Ad k →+* ℝ := (Pi.evalRingHom (fun _ : RealPlace₃ k => ℝ) w).comp ((RingHom.fst _ _).comp pinf)
def phC (w : ComplexPlace₅ k) : Ad k →+* ℂ := (Pi.evalRingHom (fun _ : ComplexPlace₅ k => ℂ) w).comp ((RingHom.snd _ _).comp pinf)

theorem realPlaceHom_apply (w : RealPlace₃ k) (x : Ad k) : phR w x = (pinf x).1 w := rfl
theorem complexPlaceHom_apply (w : ComplexPlace₅ k) (x : Ad k) : phC w x = (pinf x).2 w := rfl

theorem adele_ext_of_components₂ (B : AdeleComponentProperties k) {x y : Ad k} (hR : ∀ w, phR w x = phR w y) (hC : ∀ w, phC w x = phC w y)
    (hv : ∀ v, pv v x = pv v y) : x = y :=
  B.ext x y (Prod.ext (funext fun w => hR w) (funext fun w => hC w)) hv

theorem mk3 (B : AdeleComponentProperties k) (fr : RealPlace₃ k → ℝ) (fc : ComplexPlace₅ k → ℂ) (ff : ∀ v : Pl k, v.adicCompletion k)
    (h : ∀ᶠ v in cofinite, ‖ff v‖ ≤ 1) :
    ∃ x : Ad k, (∀ w, phR w x = fr w) ∧ (∀ w, phC w x = fc w) ∧ ∀ v, pv v x = ff v := by
  obtain ⟨x, hx, hv⟩ := B.ex (fr, fc) ff h
  exact ⟨x, fun w => by rw [realPlaceHom_apply, hx], fun w => by rw [complexPlaceHom_apply, hx], hv⟩

theorem norm_iff (x : Ad k) {C : ℝ} (C0 : 0 ≤ C) :
    ‖pinf x‖ ≤ C ↔ (∀ w, ‖phR w x‖ ≤ C) ∧ ∀ w, ‖phC w x‖ ≤ C := by
  rw [norm_prod_le_iff, pi_norm_le_iff_of_nonneg C0, pi_norm_le_iff_of_nonneg C0]; rfl

theorem mem_box {x : Ad k} {C : ℝ} (C0 : 0 ≤ C) (hR : ∀ w, ‖phR w x‖ ≤ C) (hC : ∀ w, ‖phC w x‖ ≤ C)
    (hv : ∀ v, ‖pv v x‖ ≤ 1) : x ∈ box C :=
  ⟨(norm_iff x C0).2 ⟨hR, hC⟩, hv⟩

theorem rowCompletionMatrix_last {R : Type} [CommRing R] {m : ℕ} (i : Fin (m + 1)) (u : Fin (m + 1) → R) (l : Fin (m + 1)) :
    RowCompletionMatrix i u (Fin.last m) l = u l := by simp [RowCompletionMatrix]

theorem exists_lastRow_eq_idele_smul_lastRow (B : AdeleComponentProperties k) {n : ℕ} (g : G k n) : ∃ (a : (Ad k)ˣ) (o : G k n), o ∈ BoundedEntriesSet₂ 1 ∧ lastRow₄ g = a.val • lastRow₄ o ∧
    ∀ (z : Ad k) C, 0 ≤ C → (∀ i, z * lastRow₄ g i ∈ box C) → 0 < n → z * a.val ∈ box C := by
  cases n with
  | zero => exact ⟨1, 1, fun a => a.elim0, funext fun j => j.elim0, fun _ _ _ _ h => absurd h (lt_irrefl 0)⟩
  | succ m =>
  let r : Fin (m + 1) → Ad k := g.val (Fin.last m)
  let rR : RealPlace₃ k → Fin (m + 1) → ℝ := fun w j => phR w (r j)
  let rC : ComplexPlace₅ k → Fin (m + 1) → ℂ := fun w j => phC w (r j)
  let rV : ∀ v : Pl k, Fin (m + 1) → v.adicCompletion k := fun v j => pv v (r j)
  have nR : ∀ w, rR w ≠ 0 := fun w => row_ne (phR w) g
  have nC : ∀ w, rC w ≠ 0 := fun w => row_ne (phC w) g
  have nV : ∀ v, rV v ≠ 0 := fun v => row_ne (pv v) g
  have hM : ∀ j l, ∃ x : Ad k, (∀ w, phR w x = RowCompletionMatrix (maxNormIndex (rR w)) (uu (rR w)) j l) ∧
      (∀ w, phC w x = RowCompletionMatrix (maxNormIndex (rC w)) (uu (rC w)) j l) ∧ ∀ v, pv v x = RowCompletionMatrix (maxNormIndex (rV v)) (uu (rV v)) j l :=
    fun j l => mk3 B _ _ _ (Eventually.of_forall fun v => (norm_rowCompletionMatrix_le_one _ _ (uu_norm_le_one_and_eq_mul_uu _ (nV v)).1 j l).1)
  have hN : ∀ j l, ∃ x : Ad k, (∀ w, phR w x = RowCompletionInverse (maxNormIndex (rR w)) (uu (rR w)) j l) ∧
      (∀ w, phC w x = RowCompletionInverse (maxNormIndex (rC w)) (uu (rC w)) j l) ∧ ∀ v, pv v x = RowCompletionInverse (maxNormIndex (rV v)) (uu (rV v)) j l :=
    fun j l => mk3 B _ _ _ (Eventually.of_forall fun v => (norm_rowCompletionMatrix_le_one _ _ (uu_norm_le_one_and_eq_mul_uu _ (nV v)).1 j l).2)
  choose M hMR hMC hMV using hM
  choose N hNR hNC hNV using hN
  obtain ⟨a, haR, haC, haV⟩ : ∃ x : Ad k, (∀ w, phR w x = rR w (maxNormIndex (rR w))) ∧ (∀ w, phC w x = rC w (maxNormIndex (rC w))) ∧
      ∀ v, pv v x = rV v (maxNormIndex (rV v)) := by
    refine mk3 B _ _ _ ?_
    have : ∀ j, ∀ᶠ v in cofinite, ‖pv v (r j)‖ ≤ 1 := fun j => B.ae (r j)
    filter_upwards [Filter.eventually_all.2 this] with v hv using hv _
  have hMN : Matrix.of M * Matrix.of N = 1 := by
    ext j l
    exact adele_ext_of_components₂ B (fun w => map_mul_entry_eq_map_one_entry (phR w) (rR w) (nR w) _ _ (fun j l => hMR j l w) (fun j l => hNR j l w) j l)
      (fun w => map_mul_entry_eq_map_one_entry (phC w) (rC w) (nC w) _ _ (fun j l => hMC j l w) (fun j l => hNC j l w) j l)
      (fun v => map_mul_entry_eq_map_one_entry (pv v) (rV v) (nV v) _ _ (fun j l => hMV j l v) (fun j l => hNV j l v) j l)
  let o : G k (m + 1) := ⟨Matrix.of M, Matrix.of N, hMN, mul_eq_one_comm.1 hMN⟩
  have hr : ∀ j, r j = a * M (Fin.last m) j := fun j => adele_ext_of_components₂ B
    (fun w => by rw [map_mul, haR, hMR, rowCompletionMatrix_last]; exact (uu_norm_le_one_and_eq_mul_uu _ (nR w)).2.2 j)
    (fun w => by rw [map_mul, haC, hMC, rowCompletionMatrix_last]; exact (uu_norm_le_one_and_eq_mul_uu _ (nC w)).2.2 j)
    (fun v => by rw [map_mul, haV, hMV, rowCompletionMatrix_last]; exact (uu_norm_le_one_and_eq_mul_uu _ (nV v)).2.2 j)
  have hab : a * ∑ j, M (Fin.last m) j * g.inv j (Fin.last m) = 1 := by
    have := congrFun (congrFun g.val_inv (Fin.last m)) (Fin.last m)
    rw [mul_apply, one_apply_eq] at this
    rw [Finset.mul_sum, ← this]
    exact Finset.sum_congr rfl fun j _ => by rw [← mul_assoc, ← hr j]
  refine ⟨⟨a, _, hab, by rw [mul_comm, hab]⟩, o, fun j l => ⟨?_, ?_⟩, ?_, ?_⟩
  · show M j l ∈ box 1
    exact mem_box zero_le_one (fun w => by rw [hMR]; exact (norm_rowCompletionMatrix_le_one _ _ (uu_norm_le_one_and_eq_mul_uu _ (nR w)).1 j l).1)
      (fun w => by rw [hMC]; exact (norm_rowCompletionMatrix_le_one _ _ (uu_norm_le_one_and_eq_mul_uu _ (nC w)).1 j l).1)
      (fun v => by rw [hMV]; exact (norm_rowCompletionMatrix_le_one _ _ (uu_norm_le_one_and_eq_mul_uu _ (nV v)).1 j l).1)
  · show N j l ∈ box 1
    exact mem_box zero_le_one (fun w => by rw [hNR]; exact (norm_rowCompletionMatrix_le_one _ _ (uu_norm_le_one_and_eq_mul_uu _ (nR w)).1 j l).2)
      (fun w => by rw [hNC]; exact (norm_rowCompletionMatrix_le_one _ _ (uu_norm_le_one_and_eq_mul_uu _ (nC w)).1 j l).2)
      (fun v => by rw [hNV]; exact (norm_rowCompletionMatrix_le_one _ _ (uu_norm_le_one_and_eq_mul_uu _ (nV v)).1 j l).2)
  · rw [lastRow_eq_val_last₄, lastRow_eq_val_last₄]; funext j; exact hr j
  · intro z C C0 hz _
    rw [lastRow_eq_val_last₄] at hz
    refine mem_box C0 (fun w => ?_) (fun w => ?_) (fun v => ?_)
    · have := ((norm_iff _ C0).1 (hz (maxNormIndex (rR w))).1).1 w
      rw [map_mul] at this ⊢; rw [haR]; exact this
    · have := ((norm_iff _ C0).1 (hz (maxNormIndex (rC w))).1).2 w
      rw [map_mul] at this ⊢; rw [haC]; exact this
    · have := (hz (maxNormIndex (rV v))).2 v
      rw [map_mul] at this ⊢; rw [haV]; exact this

end GeneralLinearForms.Proofs₂.IwasawaCompactSets
