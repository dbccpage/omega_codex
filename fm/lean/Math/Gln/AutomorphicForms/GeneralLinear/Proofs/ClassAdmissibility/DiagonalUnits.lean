import Gln.AutomorphicForms.GeneralLinear.ClassAdmissibility.ConjugateVectorLocalFactor
import Gln.AutomorphicForms.GeneralLinear.Proofs.RecurrencesAndSeparation.WhittakerFunctions.Spherical
import Gln.AutomorphicForms.GeneralLinear.Proofs.RecurrencesAndSeparation.LocalGroups.CongruenceSubgroup

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate ENNReal Topology

namespace GeneralLinearForms.Proofs₂.ClassLocalFactorisation
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.ClassAdmissibility GeneralLinearForms.ForcedZeros GeneralLinearForms.LocalZetaFunction GeneralLinearForms.AdelicAnalysis GeneralLinearForms.MirabolicExpansion GeneralLinearForms.ReductionTheory GeneralLinearForms.Proofs₂.RecurrencesAndSeparation_Lib_co GeneralLinearForms.Proofs₂.RecurrencesAndSeparation_Lib_loc GeneralLinearForms.Proofs₂.RecurrencesAndSeparation_Lib_kl GeneralLinearForms.Proofs₂.RecurrencesAndSeparation_Lib_klS GeneralLinearForms.Proofs₂.SchwartzBruhatInvariance GeneralLinearForms.Proofs₂.LocalZetaIntegral GeneralLinearForms.Proofs₂.SphericalWhittakerFunction₂

variable {k : Type} [Field k] [NumberField k] {n : ℕ} {v : Pl k}

theorem localComponent_diagonal_eq_one (hmat : ReductionTheory.St_mat) {t' : Fin n → (Ad k)ˣ} (h : ∀ i, pv v (t' i).val = 1) : gv v (dg t' : G k n) = 1 := by
  show GeneralLinearGroup.map (pv v) (dg t') = 1
  rw [((hmat (Ad k) n).map _ (pv v)).2.2.1]
  have : (fun i => Units.map (pv v).toMonoidHom (t' i)) = fun _ : Fin n => (1 : (v.adicCompletion k)ˣ) := funext fun i => Units.ext (h i)
  rw [this, diagonal_const_one₄]

theorem shintani_formula_iwasawa [AdeleTopologyProperties k] (Bs : AdeleComponentProperties k) (C : AdelicGLComponentProperties k n) (hmat : ReductionTheory.St_mat) (co1 : MirabolicExpansion.St_co1) (co2 : MirabolicExpansion.St_co2) {c : k} {D : (Ad k)ˣ} {S : Set (Pl k)} {t' : Fin n → (Ad k)ˣ} {a : Multiset ℂ}
    {s : (Fin n → ℤ) → ℂ} {ϖ : (v.adicCompletion k)ˣ}
    (hs : ∀ (φ : AdelicBoundedContinuous k n) g, IsInvariantRationalUnipotentFromRow n φ → Sat v φ a → gv v g ∈ KO v n → ∀ l, co c 0 φ (dg t' * finitePlaceEmbedding v (dg fun j => ϖ ^ l j) * g) = s l / (√(q v) : ℂ) ^ twoRhoPairing l * co c 0 φ (dg t' * g))
    (tv : gv v (dg t' : G k n) = 1) (φ : AdelicBoundedContinuous k n) (hi : IsInvariantRationalUnipotentFromRow n φ) (hS : Sat v φ a) {z : G k n} (hz : gv v z = 1) {u κ : GL (Fin n) (v.adicCompletion k)} (l : Fin n → ℤ) (hu : Uni u) (hκ : κ ∈ KO v n) :
    co c 0 φ (z * finitePlaceEmbedding v (u * (dg fun j => ϖ ^ l j) * κ)) = psi (algebraMap k _ c * ev v (sup 0 u)) * (s l / (√(q v) : ℂ) ^ twoRhoPairing l) * co c 0 φ z := by
  have A := co1 k n c
  obtain ⟨u1, u2⟩ := unipotent_localEmbedding₂ Bs v hu
  have fixκ : (fun x => φ (x * finitePlaceEmbedding v κ)) = ⇑φ := funext fun x => hS.2.1 κ hκ x
  rw [map_mul, map_mul, ← mul_assoc, ← mul_assoc, ← A.rt, fixκ, comm_v C hz, mul_assoc, (co2 k n c φ hi 0).2.1 _ _ (((hmat (Ad k) n).z0 _).2.2.1.1 u1), u2, mul_assoc]
  congr 1
  have := hs φ ((dg t')⁻¹ * z) hi hS (by rw [map_mul, map_inv, tv, hz]; simp [one_mem]) l
  rw [mul_inv_cancel_left] at this
  rw [← this, comm_v C hz, comm_v C tv, mul_assoc, mul_inv_cancel_left]

theorem lrow_unipotent_mul (hmat : ReductionTheory.St_mat) {R : Type} [CommRing R] (hn : 0 < n) {y : GL (Fin n) R} (hy : Uni y) (x : GL (Fin n) R) : lastRow₄ (y * x) = lastRow₄ x := by
  have M := hmat R n
  have : lastRow₄ y = lastRow₄ (1 : GL (Fin n) R) := ((M.z0 y).2.2.2.2.2.1 hn).1 fun a b _ hab => hy a b hab
  rw [M.lrow, this, ← M.lrow, one_mul]

theorem lastRow_apply₂ {R : Type} [CommRing R] (hn : 0 < n) (g : GL (Fin n) R) (i : Fin n) : lastRow₄ g i = g.val ⟨n - 1, by omega⟩ i := by
  unfold lastRow₄ lastEntry
  rw [Finset.sum_apply, Finset.sum_eq_single (⟨n - 1, by omega⟩ : Fin n)]
  · rw [if_pos (by show n - 1 + 1 = n; omega)]
  · intro b _ hb
    rw [if_neg (fun e => hb (Fin.ext (by show b.val = n - 1; omega)))]; rfl
  · intro h; exact absurd (Finset.mem_univ _) h

theorem cut_iff (Bs : AdeleComponentProperties k) (hn : 0 < n) (x : GL (Fin n) (v.adicCompletion k)) : (∀ i, ‖lastRow₄ x i - lastRow₄ 1 i‖ ≤ 1) ↔ ∀ i, ‖x.val ⟨n - 1, by omega⟩ i‖ ≤ 1 := by
  have one : ∀ i, ‖lastRow₄ (1 : GL (Fin n) (v.adicCompletion k)) i‖ ≤ 1 := fun i => by
    rw [lastRow_apply₂ hn, Units.val_one, Matrix.one_apply]; split_ifs <;> simp
  refine forall_congr' fun i => ⟨fun h => ?_, fun h => ?_⟩
  · have : x.val ⟨n - 1, by omega⟩ i = (lastRow₄ x i - lastRow₄ 1 i) + lastRow₄ 1 i := by rw [sub_add_cancel, lastRow_apply₂ hn]
    rw [this]; exact norm_add_le_of_le_adicCompletion Bs _ _ h (one i)
  · rw [sub_eq_add_neg]
    exact norm_add_le_of_le_adicCompletion Bs _ _ (by rw [lastRow_apply₂ hn]; exact h) (by rw [norm_neg]; exact one i)

theorem norm_row_mul_le_one_of_mem_maximalCompact (Bs : AdeleComponentProperties k) (C : AdelicGLComponentProperties k n) {κ : GL (Fin n) (v.adicCompletion k)} (hκ : κ ∈ KO v n) (x : GL (Fin n) (v.adicCompletion k)) (a : Fin n) (h : ∀ i, ‖x.val a i‖ ≤ 1) : ∀ i, ‖(x * κ).val a i‖ ≤ 1 := fun i => by
  rw [Units.val_mul, Matrix.mul_apply]
  refine norm_sum_le_ultrametric Bs _ _ zero_le_one fun c _ => ?_
  rw [norm_mul]
  exact mul_le_one₀ (h c) (norm_nonneg _) ((C.ko v κ).1 hκ c i).1

theorem lastRow_mul_maximalCompact_bound_iff (Bs : AdeleComponentProperties k) (C : AdelicGLComponentProperties k n) (hn : 0 < n) {κ : GL (Fin n) (v.adicCompletion k)} (hκ : κ ∈ KO v n) (x : GL (Fin n) (v.adicCompletion k)) :
    (∀ i, ‖lastRow₄ (x * κ) i - lastRow₄ 1 i‖ ≤ 1) ↔ ∀ i, ‖lastRow₄ x i - lastRow₄ 1 i‖ ≤ 1 := by
  rw [cut_iff Bs hn, cut_iff Bs hn]
  refine ⟨fun h => ?_, norm_row_mul_le_one_of_mem_maximalCompact Bs C hκ x _⟩
  have := norm_row_mul_le_one_of_mem_maximalCompact Bs C (inv_mem hκ) (x * κ) _ h
  rwa [mul_inv_cancel_right] at this

theorem diagonal_mem_maximalCompact₅ (Bs : AdeleComponentProperties k) (C : AdelicGLComponentProperties k n) {u : Fin n → (v.adicCompletion k)ˣ} (h : ∀ i, Valued.v (u i).val = 1) : (dg u : GL (Fin n) _) ∈ KO v n := by
  refine (C.ko v _).2 fun a b => ⟨?_, ?_⟩
  · show ‖(Matrix.diagonal fun i => ((u i : (v.adicCompletion k)ˣ) : v.adicCompletion k)) a b‖ ≤ 1
    by_cases e : a = b
    · subst e; rw [Matrix.diagonal_apply_eq, norm_unit Bs (h a)]
    · rw [Matrix.diagonal_apply_ne _ e]; simp
  · show ‖(Matrix.diagonal fun i => (((u i)⁻¹ : (v.adicCompletion k)ˣ) : v.adicCompletion k)) a b‖ ≤ 1
    by_cases e : a = b
    · subst e
      have h' : Valued.v ((u a)⁻¹).val = 1 := by rw [Units.val_inv_eq_inv_val, map_inv₀, h a, inv_one]
      rw [Matrix.diagonal_apply_eq, norm_unit Bs h']
    · rw [Matrix.diagonal_apply_ne _ e]; simp

end GeneralLinearForms.Proofs₂.ClassLocalFactorisation
