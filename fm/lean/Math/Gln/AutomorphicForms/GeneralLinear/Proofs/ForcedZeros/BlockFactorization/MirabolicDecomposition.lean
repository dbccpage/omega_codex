import Gln.AutomorphicForms.GeneralLinear.Proofs.ForcedZeros.BlockFactorization.UpperLeftBlocks
import Gln.AutomorphicForms.GeneralLinear.Proofs.ForcedZeros.GlobalIntegral.Factorization
import Gln.AutomorphicForms.GeneralLinear.Proofs.MirabolicExpansion.BasePointUnipotentConjugation
import Gln.AutomorphicForms.GeneralLinear.Proofs.SmoothVectors.CongruenceNeighbourhoods

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate BoundedContinuousFunction ContDiff ENNReal Matrix.Norms.Operator Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.ForcedZeroBlockFactorization
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.MirabolicExpansion GeneralLinearForms.SmoothVectors₃ GeneralLinearForms.RankinSelbergIntegrals GeneralLinearForms.WhittakerRays GeneralLinearForms.ForcedZeros

variable {k : Type} [Field k] [NumberField k] {m n : ℕ}

theorem sup_one {R : Type} [CommRing R] (p : ℕ) : sup p (1 : GL (Fin n) R) = 0 := by
  unfold sup
  refine Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun b _ => ?_
  split_ifs with h
  · rw [Units.val_one, one_apply_ne]; intro e; rw [e] at h; omega
  · rfl

theorem sup_jFin (hb : AdeleComponentProperties k) (hc : AdelicGLComponentProperties k n) (hm : MatApi (Ad k) n) (v : Pl k) (p : ℕ) (y : GL (Fin n) (v.adicCompletion k)) :
    sup p (finitePlaceEmbedding v y : G k n) = ev v (sup p y) := by
  apply hb.ext
  · rw [← ((hm.map _ pinf).2.2.2 _).2.1 p, (hb.ev v _).1]
    show sup p (glInfiniteComponent (finitePlaceEmbedding v y)) = 0
    rw [(hc.jF v y).1, sup_one]
  · intro u
    rw [← ((hm.map _ (pv u)).2.2.2 _).2.1 p]
    show sup p (gv u (finitePlaceEmbedding v y)) = _
    by_cases hu : u = v
    · subst hu; rw [(hc.jF u y).2.1, (hb.ev u _).2.1]
    · rw [(hc.jF v y).2.2 u hu, (hb.ev v _).2.2 u hu, sup_one]

theorem KM_iff_near_jFin (hc : AdelicGLComponentProperties k n) (v : Pl k) (M : (Ad k)ˣ) (x : GL (Fin n) (v.adicCompletion k)) : InPrincipalCongruenceSubgroup₂ v M x ↔ Near {v} 0 M (finitePlaceEmbedding v x : G k n) := by
  constructor
  · intro h
    refine ⟨by rw [(hc.jF v x).1]; simp, fun u hu => (hc.jF v x).2.2 u hu, fun u => ?_⟩
    by_cases hu : u = v
    · subst hu; rw [(hc.jF u x).2.1]; exact h
    · rw [(hc.jF v x).2.2 u hu]; exact ⟨one_mem _, fun a b => by simp⟩
  · intro h
    have := h.2.2 v
    rwa [(hc.jF v x).2.1] at this

theorem KM_mul_of_KM (hc : AdelicGLComponentProperties k n) {v : Pl k} {M : (Ad k)ˣ} {x y : GL (Fin n) (v.adicCompletion k)} (hx : InPrincipalCongruenceSubgroup₂ v M x) (hy : InPrincipalCongruenceSubgroup₂ v M y) : InPrincipalCongruenceSubgroup₂ v M (x * y) := by
  rw [KM_iff_near_jFin hc] at hx hy ⊢
  rw [map_mul]; exact NearIdentityTestVectors.near_mul hc hx hy

theorem congruenceSubgroup_inv (hc : AdelicGLComponentProperties k n) {v : Pl k} {M : (Ad k)ˣ} {x : GL (Fin n) (v.adicCompletion k)} (hx : InPrincipalCongruenceSubgroup₂ v M x) : InPrincipalCongruenceSubgroup₂ v M x⁻¹ := by
  rw [KM_iff_near_jFin hc] at hx ⊢
  rw [map_inv]; exact NearIdentityTestVectors.near_inv hc hx

theorem congruenceSubgroup_one (v : Pl k) (M : (Ad k)ˣ) : InPrincipalCongruenceSubgroup₂ v M (1 : GL (Fin n) (v.adicCompletion k)) := ⟨one_mem _, fun a b => by simp⟩

theorem congruenceSubgroup_mono₂ {v : Pl k} {M M' : (Ad k)ˣ} {x : GL (Fin n) (v.adicCompletion k)} (hx : InPrincipalCongruenceSubgroup₂ v M x) (h : ‖pv v M.val‖ ≤ ‖pv v M'.val‖) : InPrincipalCongruenceSubgroup₂ v M' x :=
  ⟨hx.1, fun a b => (hx.2 a b).trans h⟩

theorem congruenceSubgroup_upperLeftEmbedding (hc : AdelicGLComponentProperties k n) (hc' : AdelicGLComponentProperties k m) (v : Pl k) (Mt : MatApi (v.adicCompletion k) n) (h : m ≤ n) {M : (Ad k)ˣ} {x : GL (Fin m) (v.adicCompletion k)} (hx : InPrincipalCongruenceSubgroup₂ v M x) :
    InPrincipalCongruenceSubgroup₂ v M (up h x) := by
  have ent : ∀ (y : GL (Fin m) (v.adicCompletion k)), y ∈ KO v m → ∀ a b, ‖(up h y).val a b‖ ≤ 1 := fun y hy a b => by
    rw [(Mt.up m h y).2.2.2.2 a b]
    split_ifs
    · exact ((hc'.ko v y).1 hy _ _).1
    · simp
    · simp
  refine ⟨(hc.ko v _).2 fun a b => ⟨ent x hx.1 a b, ?_⟩, fun a b => ?_⟩
  · have : (up h x).inv = (up h x⁻¹).val := by rw [map_inv]; rfl
    rw [this]; exact ent x⁻¹ (inv_mem hx.1) a b
  · rw [Matrix.sub_apply, (Mt.up m h x).2.2.2.2 a b]
    split_ifs with e1 e2
    · have := hx.2 ⟨a, e1.1⟩ ⟨b, e1.2⟩
      rw [Matrix.sub_apply] at this
      have e3 : (1 : Matrix (Fin n) (Fin n) (v.adicCompletion k)) a b = (1 : Matrix (Fin m) (Fin m) (v.adicCompletion k)) ⟨a, e1.1⟩ ⟨b, e1.2⟩ := by
        simp only [one_apply, Fin.ext_iff]
      rw [e3]; exact this
    · rw [e2, one_apply_eq, sub_self, norm_zero]; exact norm_nonneg _
    · rw [one_apply_ne e2, sub_self, norm_zero]; exact norm_nonneg _

theorem whittakerCoeff_mul_congruenceSubgroup [AdeleTopologyProperties k] (h1 : St_co1) (hc : AdelicGLComponentProperties k n) (c : k) (w : AdelicBoundedContinuous k n) {v : Pl k} {M : (Ad k)ˣ} (hw : Lev {v} M w) {ρ : GL (Fin n) (v.adicCompletion k)} (hρ : InPrincipalCongruenceSubgroup₂ v M ρ)
    (z : G k n) : co c 0 w (z * finitePlaceEmbedding v ρ) = co c 0 w z :=
  TestFunctionSupport.co_lev h1 c w hw ((KM_iff_near_jFin hc v M ρ).1 hρ) z

theorem wq1 [AdeleTopologyProperties k] (hb : AdeleComponentProperties k) (hC : St_cmp) (hm : St_mat) (h2 : St_co2) (c : k) (φ : AdelicBoundedContinuous k n) (hinv : IsInvariantRationalUnipotentFromRow n φ) (v : Pl k) (b : GL (Fin n) (v.adicCompletion k))
    (hb1 : IsUnipotentFromRow 1 b) (τ : (v.adicCompletion k)ˣ) (hτ : ∀ i : Fin n, i.val = 0 → b.val i i = τ.val) (y : G k n) (hy : gv v y = 1) :
    co c 0 φ (y * finitePlaceEmbedding v b) = psi (algebraMap k _ c * ev v (sup 0 b)) * co c 0 φ (y * finitePlaceEmbedding v (blockScalarDiagonal 1 τ)) := by
  set nb : GL (Fin n) (v.adicCompletion k) := b * (blockScalarDiagonal 1 τ)⁻¹ with hnb
  have ent : ∀ a e, nb.val a e = b.val a e * (if e.val < 1 then (τ⁻¹ : (v.adicCompletion k)ˣ).val else 1) := fun a e => by
    show (b.val * (diagonal fun a : Fin n => if a.val < 1 then ((τ⁻¹ : (v.adicCompletion k)ˣ) : v.adicCompletion k) else 1)) a e = _
    rw [mul_diagonal]
  have hU : Uni nb := by
    intro a e hae
    rw [ent]
    by_cases ha : 1 ≤ a.val
    · rw [hb1 a e ha hae]
      split_ifs with h1 h2 h2
      · rw [h1] at ha; omega
      · simp
      · simp
      · simp
    · have ha0 : a.val = 0 := by omega
      have he0 : e = a := Fin.ext (by have := Fin.le_def.1 hae; omega)
      rw [he0, hτ a ha0, if_pos (by omega), if_pos rfl, Units.mul_inv]
  have hsup : sup 0 nb = sup 0 b := by
    unfold sup
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun e _ => ?_
    split_ifs with h
    · rw [ent, if_neg (by omega), mul_one]
    · rfl
  have e1 : y * finitePlaceEmbedding v b = finitePlaceEmbedding v nb * (y * finitePlaceEmbedding v (blockScalarDiagonal 1 τ)) := by
    rw [← mul_assoc, GlobalIntegralFactorization.comm_v hC v nb y hy, mul_assoc, ← map_mul, hnb, inv_mul_cancel_right]
  have hZ : IsUnipotentTrivialColumns₂ (0 + 1) (finitePlaceEmbedding v nb : G k n) := ((hm (Ad k) n).z0 _).2.2.1.1 (WhittakerBasePoint.uni_jFin hb (hC k n) v nb hU)
  rw [e1, (h2 k n c φ hinv 0).2.1 _ _ hZ, sup_jFin hb (hC k n) (hm (Ad k) n), hsup]

theorem exists_mirabolic_mul_congruence_of_lastRow (hb : St_bas) (hC : St_cmp) (hm : St_mat) (hm0 : 0 < m) (v : Pl k) (M : (Ad k)ˣ) (hM : IsModulus₂ {v} M) (hM1 : ‖pv v M.val‖ < 1) (x : GL (Fin m) (v.adicCompletion k))
    (hx : ∀ i, ‖lastRow₄ x i - lastRow₄ 1 i‖ ≤ ‖pv v M.val‖) : ∃ ρ, InPrincipalCongruenceSubgroup₂ v M ρ ∧ IsUnipotentFromRow (m - 1) (x * ρ⁻¹) := by
  have hc := hC k m
  have hcut : cut M (lastRow₄ (finitePlaceEmbedding v x : G k m)) := by
    rw [RankinSelbergWhittakerCutoff.cut_iff (hm _ _)]
    intro u
    by_cases hu : u = v
    · subst hu
      rw [(hc.jF u x).2.1]
      intro i
      have hinv : ‖pv u (M⁻¹).val‖ * ‖pv u M.val‖ = 1 := by rw [← norm_mul, ← map_mul, Units.inv_mul, map_one, norm_one]
      rw [norm_mul, ← hinv]
      exact mul_le_mul_of_nonneg_left (hx i) (norm_nonneg _)
    · rw [(hc.jF v x).2.2 u hu]; intro i; simp
  obtain ⟨κ, hκ, hq⟩ := TestFunctionSupport.kappa hb hC hm hm0 (S := {v}) (M' := M) (fun u hu => by rw [Set.mem_singleton_iff] at hu; subst hu; exact hM1) hM.2.1
    (g := finitePlaceEmbedding v x) (fun u hu => (hc.jF v x).2.2 u hu) hcut
  refine ⟨gv v κ, hκ.2.2 v, ?_⟩
  have := (((hm (Ad k) m).map _ (pv v)).2.2.2 _).2.2.1 (m - 1) hq
  have e : GeneralLinearGroup.map (pv v) ((jE (glInfiniteComponent (finitePlaceEmbedding v x * κ⁻¹)))⁻¹ * (finitePlaceEmbedding v x * κ⁻¹) : G k m) = x * (gv v κ)⁻¹ := by
    show gv v _ = _
    rw [map_mul, map_inv, (hc.jE _).2 v, inv_one, one_mul, map_mul, map_inv, (hc.jF v x).2.1]
  rwa [e] at this

end GeneralLinearForms.Proofs₂.ForcedZeroBlockFactorization
