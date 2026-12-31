import Gln.AutomorphicForms.GeneralLinear.Proofs.EigenvectorFromZeros.CompactAveraging.FiniteIndex
import Gln.AutomorphicForms.GeneralLinear.Proofs.ConverseTheoremPreliminaries.SupercuspidalType.LocalWhittakerFunction

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate ENNReal Topology Matrix.Norms.Operator

noncomputable section
namespace GeneralLinearForms.Proofs₂.CompactAveragingTheorem
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.EigenvectorFromZeros GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.MirabolicExpansion
open GeneralLinearForms.Proofs₂.BandIdentitySeriesBounds (localComponent_adelicBlockEmbed₂ archComponent_adelicBlockEmbed)
open GeneralLinearForms.Proofs₂.TestVectorFinitePlaces (archComponent_eq_one_of_near_zero₃ near_on near_mono near_one)
open GeneralLinearForms.Proofs₂.OneRowCutoff (near_mul near_inv)

variable {k : Type} [Field k] [NumberField k] {m : ℕ}

theorem ev_add (B : AdeleComponentProperties k) (v : Pl k) (x y : v.adicCompletion k) : ev v (x + y) = ev v x + ev v y := by
  refine B.ext _ _ ?_ fun w => ?_
  · rw [map_add, (B.ev v _).1, (B.ev v _).1, (B.ev v _).1, add_zero]
  · by_cases h : w = v
    · subst h; rw [map_add, (B.ev w _).2.1, (B.ev w _).2.1, (B.ev w _).2.1]
    · rw [map_add, (B.ev v _).2.2 w h, (B.ev v _).2.2 w h, (B.ev v _).2.2 w h, add_zero]

theorem mul_ev (B : AdeleComponentProperties k) (z : Ad k) (v : Pl k) (x : v.adicCompletion k) : z * ev v x = ev v (pv v z * x) := by
  refine B.ext _ _ ?_ fun w => ?_
  · rw [map_mul, (B.ev v _).1, (B.ev v _).1, mul_zero]
  · by_cases h : w = v
    · subst h; rw [map_mul, (B.ev w _).2.1, (B.ev w _).2.1]
    · rw [map_mul, (B.ev v _).2.2 w h, (B.ev v _).2.2 w h, mul_zero]

theorem ad_S (B : AdeleComponentProperties k) (S : Finset (Pl k)) {s : Ad k} (h0 : pinf s = 0) (hv : ∀ v ∉ S, pv v s = 0) :
    s = ∑ u ∈ S, ev u (pv u s) := by
  refine B.ext _ _ ?_ fun w => ?_
  · rw [h0, map_sum, Finset.sum_eq_zero fun u _ => (B.ev u _).1]
  · rw [map_sum]
    by_cases h : w ∈ S
    · rw [Finset.sum_eq_single w (fun u _ hu => (B.ev u _).2.2 w (Ne.symm hu)) (fun e => absurd h e), (B.ev w _).2.1]
    · rw [hv w h, Finset.sum_eq_zero fun u hu => (B.ev u _).2.2 w fun e => h (e ▸ hu)]

theorem norm_sum_le_of_forall_norm_le₆ (B : AdeleComponentProperties k) {v : Pl k} {ι : Type} (s : Finset ι) (f : ι → v.adicCompletion k) {r : ℝ} (hr : 0 ≤ r)
    (h : ∀ i ∈ s, ‖f i‖ ≤ r) : ‖∑ i ∈ s, f i‖ ≤ r := by
  induction s using Finset.induction_on with
  | empty => simpa using hr
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (((B.nrm v (f a)).2.2 _).2).trans (max_le (h a (Finset.mem_insert_self _ _))
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi)))

theorem sup_le (B : AdeleComponentProperties k) {v : Pl k} {n : ℕ} (y : GL (Fin n) (v.adicCompletion k)) {r : ℝ} (hr : 0 ≤ r)
    (h : ∀ a b : Fin n, a.val + 1 = b.val → ‖y.val a b‖ ≤ r) : ‖sup 0 y‖ ≤ r := by
  unfold sup
  refine norm_sum_le_of_forall_norm_le₆ B _ _ hr fun a _ => norm_sum_le_of_forall_norm_le₆ B _ _ hr fun b _ => ?_
  split_ifs with e
  · exact h a b e.2
  · simpa using hr

theorem norm_pv_lst_le (B : AdeleComponentProperties k) {v : Pl k} (x : Fin m → Ad k) {r : ℝ} (hr : 0 ≤ r) (h : ∀ i, ‖pv v (x i)‖ ≤ r) :
    ‖pv v (lastEntry x)‖ ≤ r := by
  unfold lastEntry
  rw [map_sum]
  refine norm_sum_le_of_forall_norm_le₆ B _ _ hr fun a _ => ?_
  split_ifs
  · exact h a
  · simpa using hr

theorem un1 (K : AdelicBasicFactsHold) {c : k} {X : Set (Pl k)} (hU : IsUnramifiedCharacterOff c X) {u : Pl k} (hu : u ∉ X) {y : u.adicCompletion k}
    (hy : ‖y‖ ≤ 1) : psi (algebraMap k (Ad k) c * ev u y) = 1 := by
  obtain ⟨D, hD⟩ := K.dif k
  have e := hU.2 D hD u hu
  have hD0 : pv u D.val ≠ 0 := (D.isUnit.map (pv u)).ne_zero
  have h1 := (hD.2.2 u 1).2 (by simp) (pv u (algebraMap k (Ad k) c) * y / pv u D.val) (by
    rw [norm_div, norm_mul, e, mul_comm, mul_div_assoc, div_self (norm_ne_zero_iff.2 hD0), mul_one]; exact hy)
  rw [mul_ev (K.bas k), one_mul, mul_div_cancel₀ _ hD0] at h1
  rw [mul_ev (K.bas k)]; exact h1

theorem sup_one {R : Type} [CommRing R] {n : ℕ} : sup 0 (1 : GL (Fin n) R) = 0 := by
  unfold sup
  refine Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun b _ => ?_
  split_ifs with e
  · rw [Units.val_one, Matrix.one_apply_ne]
    exact fun h => by rw [h] at e; omega
  · rfl

theorem pv_sup_eq_sup_localComponent (hM : St_mat) {n : ℕ} (v : Pl k) (g : G k n) : pv v (sup 0 g) = sup 0 (gv v g) :=
  ((((hM (Ad k) n).map _ (pv v)).2.2.2 g).2.1 0).symm

theorem pinf_sup_eq_sup_archComponent (hM : St_mat) {n : ℕ} (g : G k n) : pinf (sup 0 g) = sup 0 (glInfiniteComponent g) :=
  ((((hM (Ad k) n).map _ pinf).2.2.2 g).2.1 0).symm

theorem unipotent_localComponent₃ (hM : St_mat) {n : ℕ} (v : Pl k) {g : G k n} (h : Uni g) : Uni (gv v g) :=
  ((hM _ n).z0 _).2.1.2 ((((hM (Ad k) n).map _ (pv v)).2.2.2 g).2.2.2 0 (((hM _ n).z0 g).2.1.1 h))

end GeneralLinearForms.Proofs₂.CompactAveragingTheorem
