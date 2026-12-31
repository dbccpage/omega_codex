import Gln.AutomorphicForms.GeneralLinear.Proofs.EigenvectorFromZeros.LocalEigenvector.TorusReduction

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate ENNReal Topology

namespace GeneralLinearForms.Proofs₂.LocalHeckeEigenvalue₂
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.EigenvectorFromZeros GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.MirabolicExpansion

variable {k : Type} [Field k] [NumberField k] {n m : ℕ}

open GeneralLinearForms.Proofs₂.BandIdentitySeriesBounds

theorem diagonal_conj_apply₃ {R : Type} [CommRing R] (t : Fin n → Rˣ) (x : GL (Fin n) R) (a b : Fin n) :
    (dg t * x * (dg t)⁻¹).val a b = t a * x.val a b * ↑(t b)⁻¹ := by
  have e : ((dg t)⁻¹).val = diagonal fun i => ((t i)⁻¹ : Rˣ).val := rfl
  have e' : (dg t).val = diagonal fun i => (t i).val := rfl
  rw [Units.val_mul, Units.val_mul, e, e', Matrix.mul_diagonal, Matrix.diagonal_mul]

theorem unipotent_diagonal_conj {R : Type} [CommRing R] (t : Fin n → Rˣ) {x : GL (Fin n) R} (hx : Uni x) : Uni (dg t * x * (dg t)⁻¹) := by
  intro a b hab
  rw [diagonal_conj_apply₃, hx a b hab]
  by_cases e : a = b
  · subst e; simp
  · simp [e]

theorem norm_pi (hb : St_bas) (hq : NumberFieldPlaces.St_q1) {v : Pl k} {ϖ : (v.adicCompletion k)ˣ} (hϖ : Unif v ϖ) (d : ℤ) :
    ‖((ϖ ^ d : (v.adicCompletion k)ˣ) : v.adicCompletion k)‖ = q v ^ (-d) := by
  have h := (((hb k).nrm v ϖ.val).2.1 1).1 hϖ
  rw [Units.val_zpow_eq_zpow_val, norm_zpow, h, ← _root_.zpow_mul]; congr 1; ring

theorem norm_pi_le (hb : St_bas) (hq : NumberFieldPlaces.St_q1) {v : Pl k} {ϖ : (v.adicCompletion k)ˣ} (hϖ : Unif v ϖ) {d : ℤ} (hd : 0 ≤ d) :
    ‖((ϖ ^ d : (v.adicCompletion k)ˣ) : v.adicCompletion k)‖ ≤ 1 := by
  rw [norm_pi hb hq hϖ]
  have := (hq k).1 v
  exact zpow_le_one_of_nonpos₀ (by linarith) (by omega)

theorem norm_pi_gt (hb : St_bas) (hq : NumberFieldPlaces.St_q1) {v : Pl k} {ϖ : (v.adicCompletion k)ˣ} (hϖ : Unif v ϖ) {d : ℤ} (hd : d < 0) :
    1 < ‖((ϖ ^ d : (v.adicCompletion k)ˣ) : v.adicCompletion k)‖ := by
  rw [norm_pi hb hq hϖ]
  have := (hq k).1 v
  exact one_lt_zpow₀ (by linarith) (by omega)

theorem norm_sum_le (hb : St_bas) {v : Pl k} {ι : Type} (s : Finset ι) (f : ι → v.adicCompletion k) (h : ∀ i ∈ s, ‖f i‖ ≤ 1) : ‖∑ i ∈ s, f i‖ ≤ 1 := by
  rw [((hb k).nrm v _).1]
  exact Subring.sum_mem _ fun i hi => (((hb k).nrm v _).1).1 (h i hi)

theorem norm_add_le1 (hb : St_bas) {v : Pl k} {x y : v.adicCompletion k} (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) : ‖x + y‖ ≤ 1 :=
  ((((hb k).nrm v x).2.2 y).2).trans (max_le hx hy)

theorem diagonal_zpow_add (hm : St_mat) {R : Type} [CommRing R] (ϖ : Rˣ) (l ν : Fin n → ℤ) :
    (dg fun i => ϖ ^ (l + ν) i) = dg (fun i => ϖ ^ l i) * dg fun i => ϖ ^ ν i := by
  rw [← (hm R n).dg.1]; congr 1; funext i; simp [_root_.zpow_add]

theorem loc (hm : St_mat) {R : Type} [CommRing R] (ϖ : Rˣ) (l ν : Fin m → ℤ) (b : Fin m → R) (x : GL (Fin m) R) :
    up m.le_succ (dg fun i => ϖ ^ l i) * ((col m b : GL (Fin (m + 1)) R) * up m.le_succ (x * dg fun i => ϖ ^ ν i)) =
      col m (fun a => (ϖ ^ l a : Rˣ).val * b a) * up m.le_succ (dg (fun i => ϖ ^ l i) * x * (dg fun i => ϖ ^ l i)⁻¹) *
        up m.le_succ (dg fun i => ϖ ^ (l + ν) i) := by
  rw [← mul_assoc, ((hm R (m + 1)).cj m m.le_succ _ b).1, diagonal_zpow_add hm]
  have e : (dg fun i => ϖ ^ l i).val *ᵥ b = fun a => (ϖ ^ l a : Rˣ).val * b a := by
    funext a
    show ((diagonal fun i => (ϖ ^ l i : Rˣ).val) *ᵥ b) a = _
    rw [Matrix.mulVec_diagonal]
  rw [e]
  simp only [map_mul, map_inv, mul_assoc, inv_mul_cancel_left]

theorem eval [AdeleTopologyProperties k] (K : AdelicBasicFacts) (hC : EisensteinSums.MirabolicCoefficientProperties) {v : Pl k} {ϖ : (v.adicCompletion k)ˣ} {c : k}
    {F : G k (m + 1) → ℂ} (hF : Continuous F) (hI : IsInvariantRationalUnipotentFromRow (m + 1) F) {y : G k (m + 1)} (hy : gv v y = 1) (l ν : Fin m → ℤ)
    (b : Fin m → v.adicCompletion k) {x : GL (Fin m) (v.adicCompletion k)} (hx : Uni x) :
    co c 0 F (y * pw v ϖ l * finitePlaceEmbedding v (col m b * up m.le_succ (x * dg fun i => ϖ ^ ν i))) =
      psi (algebraMap k _ c * ev v (lastEntry (fun a => (ϖ ^ l a : (v.adicCompletion k)ˣ).val * b a) +
        SymmetricFunctions.sup 0 (dg (fun i => ϖ ^ l i) * x * (dg fun i => ϖ ^ l i)⁻¹))) * co c 0 F (y * pw v ϖ (l + ν)) := by
  have hm := K.mat
  have z0 := fun g => ((hm (v.adicCompletion k) (m + 1)).z0 g).2.1
  have hU1 := uni_col (n := m + 1) hm m (fun a => (ϖ ^ l a : (v.adicCompletion k)ˣ).val * b a)
  have hU2 : Uni (up m.le_succ (dg (fun i => ϖ ^ l i) * x * (dg fun i => ϖ ^ l i)⁻¹) : GL (Fin (m + 1)) (v.adicCompletion k)) :=
    (z0 _).2 (((hm _ (m + 1)).up m m.le_succ _).2.2.1 0 ((((hm _ m).z0 _).2.1).1 (unipotent_diagonal_conj _ hx)))
  have hU := (z0 _).2 (((hm _ _).zs 0).2.1 _ _ ((z0 _).1 hU1) ((z0 _).1 hU2))
  have e1 : y * pw v ϖ l * finitePlaceEmbedding v (col m b * up m.le_succ (x * dg fun i => ϖ ^ ν i)) =
      finitePlaceEmbedding v (col m (fun a => (ϖ ^ l a : (v.adicCompletion k)ˣ).val * b a) * up m.le_succ (dg (fun i => ϖ ^ l i) * x * (dg fun i => ϖ ^ l i)⁻¹)) *
        (y * pw v ϖ (l + ν)) := by
    rw [← mul_assoc (finitePlaceEmbedding v _), ← comm1 K.cmp hy, pw, pw, adelicBlockEmbed_localEmbed K.cmp, adelicBlockEmbed_localEmbed K.cmp, mul_assoc, mul_assoc, ← map_mul, ← map_mul, loc hm]
  rw [e1, (hC k (m + 1) c F (m + 1) hF hI 0 (Nat.zero_le _)).2.2.1 _ _
    ((((hm (Ad k) (m + 1)).z0 _).2.2.1).1 (uni_jFin K.bas K.cmp v hU)), sup_jFin K.bas K.cmp hm, (hm _ _).sup 0 _ _ hU1 hU2,
    ((hm _ (m + 1)).col m _ 0).2.2 0, ((hm _ (m + 1)).up m m.le_succ _).2.2.2.1 0]
  by_cases h0 : 0 < m
  · rw [if_pos ⟨h0, Nat.lt_succ_self m⟩]
  · rw [if_neg (fun h => h0 h.1)]
    have : m = 0 := by omega
    subst this
    simp [lastEntry]

end GeneralLinearForms.Proofs₂.LocalHeckeEigenvalue₂
