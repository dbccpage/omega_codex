import Gln.AutomorphicForms.GeneralLinear.Proofs.ForcedZeros.BlockFactorization.FirstEntryOrder

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate BoundedContinuousFunction ContDiff ENNReal Matrix.Norms.Operator Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.ForcedZeroBlockFactorization
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.MirabolicExpansion GeneralLinearForms.SmoothVectors₃ GeneralLinearForms.RankinSelbergIntegrals GeneralLinearForms.WhittakerRays GeneralLinearForms.ForcedZeros

variable {k : Type} [Field k] [NumberField k] {m n : ℕ}

section pure
variable {R : Type} [CommRing R]

theorem e00 (A b : GL (Fin n) R) (hb : IsUnipotentFromRow 1 b) (i : Fin n) (hi : i.val = 0) : (A * b).val i i = A.val i i * b.val i i := by
  rw [Units.val_mul, mul_apply, Finset.sum_eq_single i]
  · intro c _ hc
    have h1 : 1 ≤ c.val := by
      by_contra h; exact hc (Fin.ext (by omega))
    rw [hb c i h1 (by rw [Fin.le_def]; omega), if_neg hc, mul_zero]
  · simp

theorem mirabolic_of_unipotent₂ {y : GL (Fin n) R} (hy : Uni y) (p : ℕ) : IsUnipotentFromRow p y := fun a c _ hca => hy a c hca

theorem qs_dia_one (t : Rˣ) (p : ℕ) (hp : 1 ≤ p) : IsUnipotentFromRow p (blockScalarDiagonal 1 t : GL (Fin n) R) := by
  intro a c ha _
  show (diagonal fun a : Fin n => if a.val < 1 then (t : R) else 1) a c = _
  rw [diagonal_apply]
  split_ifs with h1 h2
  · omega
  · rfl
  · rfl

theorem diagonal_first_entry_eq (t : Rˣ) (i : Fin n) (hi : i.val = 0) : (blockScalarDiagonal 1 t : GL (Fin n) R).val i i = t.val := by
  show (diagonal fun a : Fin n => if a.val < 1 then (t : R) else 1) i i = _
  rw [diagonal_apply_eq, if_pos (by omega)]

theorem upperLeftEmbedding_partialScalar_one (Mt : MatApi R n) (h : m ≤ n) (hm0 : 0 < m) (t : Rˣ) : up h (blockScalarDiagonal 1 t : GL (Fin m) R) = blockScalarDiagonal 1 t := by
  apply Units.ext; ext a c
  rw [(Mt.up m h _).2.2.2.2 a c]
  show _ = (diagonal fun a : Fin n => if a.val < 1 then (t : R) else 1) a c
  split_ifs with e1 e2
  · show (diagonal fun a : Fin m => if a.val < 1 then (t : R) else 1) ⟨a, e1.1⟩ ⟨c, e1.2⟩ = _
    simp only [diagonal_apply, Fin.ext_iff]
  · rw [e2, diagonal_apply_eq, if_neg]
    intro hc; exact e1 ⟨by rw [e2]; omega, by omega⟩
  · rw [diagonal_apply_ne _ e2]

theorem unipotent_mul_partialScalar_inv (b : GL (Fin n) R) (hb1 : IsUnipotentFromRow 1 b) (τ : Rˣ) (hτ : ∀ i : Fin n, i.val = 0 → b.val i i = τ.val) : Uni (b * (blockScalarDiagonal 1 τ)⁻¹) := by
  have ent : ∀ a e, (b * (blockScalarDiagonal 1 τ)⁻¹).val a e = b.val a e * (if e.val < 1 then (τ⁻¹ : Rˣ).val else 1) := fun a e => by
    show (b.val * (diagonal fun a : Fin n => if a.val < 1 then ((τ⁻¹ : Rˣ) : R) else 1)) a e = _
    rw [mul_diagonal]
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

end pure

variable {v : Pl k} {h : m ≤ n} {l : ℕ} {U : Set (GL (Fin n) (v.adicCompletion k))} {Mv : (Ad k)ˣ}

theorem good_unipotent_mul (Mt : MatApi (v.adicCompletion k) n) (hlm : l ≤ m) (hm0 : 0 < m) {x y : GL (Fin m) (v.adicCompletion k)} {j : ℕ} (hy : Uni y) (hG : Good v h l U Mv x j) :
    Good v h l U Mv (y * x) j := by
  obtain ⟨b, η, ρ, hb1, hηU, hρ, hQl, he, hval⟩ := hG
  have q : ∀ p ≤ m, IsUnipotentFromRow p (up h y) := fun p hp => ((Mt.up m h y).2.1 p hp).2 (mirabolic_of_unipotent₂ hy p)
  refine ⟨up h y * b, η, ρ, (Mt.qs 1).2.1 _ _ (q 1 hm0) hb1, hηU, hρ, ?_, ?_, fun i hi => ?_⟩
  · rw [mul_assoc]; exact (Mt.qs l).2.1 _ _ (q l hlm) hQl
  · rw [map_mul, he]; group
  · rw [e00 _ b hb1 i hi, q 0 (Nat.zero_le _) i i (Nat.zero_le _) le_rfl, if_pos rfl, one_mul]; exact hval i hi

theorem good_mul_congruenceSubgroup (hc : AdelicGLComponentProperties k n) (hc' : AdelicGLComponentProperties k m) (Mt : MatApi (v.adicCompletion k) n) {x y : GL (Fin m) (v.adicCompletion k)} {j : ℕ} (hy : InPrincipalCongruenceSubgroup₂ v Mv y) (hG : Good v h l U Mv x j) :
    Good v h l U Mv (x * y) j := by
  obtain ⟨b, η, ρ, hb1, hηU, hρ, hQl, he, hval⟩ := hG
  exact ⟨b, η, ρ * up h y, hb1, hηU, KM_mul_of_KM hc hρ (congruenceSubgroup_upperLeftEmbedding hc hc' v Mt h hy), hQl, by rw [map_mul, he, mul_assoc], hval⟩

theorem good_partialScalar_mul (Mt : MatApi (v.adicCompletion k) n) (hl1 : 1 ≤ l) (hm0 : 0 < m) {x : GL (Fin m) (v.adicCompletion k)} {j j' : ℕ} (t : (v.adicCompletion k)ˣ)
    (ht : Valued.v t.val = WithZero.exp (-(j : ℤ))) (hG : Good v h l U Mv x j') : Good v h l U Mv (blockScalarDiagonal 1 t * x) (j + j') := by
  obtain ⟨b, η, ρ, hb1, hηU, hρ, hQl, he, hval⟩ := hG
  refine ⟨blockScalarDiagonal 1 t * b, η, ρ, (Mt.qs 1).2.1 _ _ (qs_dia_one t 1 le_rfl) hb1, hηU, hρ, ?_, ?_, fun i hi => ?_⟩
  · rw [mul_assoc]; exact (Mt.qs l).2.1 _ _ (qs_dia_one t l hl1) hQl
  · rw [map_mul, he, upperLeftEmbedding_partialScalar_one Mt h hm0]; group
  · rw [e00 _ b hb1 i hi, diagonal_first_entry_eq t i hi, map_mul, ht, hval i hi, ← WithZero.exp_add]; congr 1; push_cast; ring

theorem norm_first_entry_eq_one (hb : AdeleComponentProperties k) (hc : AdelicGLComponentProperties k n) (hc' : AdelicGLComponentProperties k m) (Mt : MatApi (v.adicCompletion k) n) (Mb : (Ad k)ˣ) (hU : ∀ η ∈ U, InPrincipalCongruenceSubgroup₂ v Mb η)
    {x : GL (Fin m) (v.adicCompletion k)} (hx : x ∈ KO v m) (b η ρ : GL (Fin n) (v.adicCompletion k)) (hb1 : IsUnipotentFromRow 1 b) (hη : η ∈ U) (hρ : InPrincipalCongruenceSubgroup₂ v Mv ρ)
    (he : up h x = b * η * ρ) (i : Fin n) (hi : i.val = 0) : ‖b.val i i‖ = 1 := by
  have hxK : up h x ∈ KO v n := (congruenceSubgroup_upperLeftEmbedding hc hc' v Mt h (M := 1) ⟨hx, fun a c => by
    rw [Units.val_one, map_one, norm_one, Matrix.sub_apply, sub_eq_add_neg]
    refine ((hb.nrm v _).2.2 _).2.trans (max_le ((hc'.ko v x).1 hx a c).1 ?_)
    rw [norm_neg, one_apply]; split_ifs <;> simp⟩).1
  have hbK : b ∈ KO v n := by
    have : b = up h x * ρ⁻¹ * η⁻¹ := by rw [he]; group
    rw [this]; exact mul_mem (mul_mem hxK (inv_mem hρ.1)) (inv_mem (hU η hη).1)
  have h1 := ((hc.ko v b).1 hbK i i).1
  have h2 : ‖(b⁻¹).val i i‖ ≤ 1 := ((hc.ko v b).1 hbK i i).2
  have h3 : (b⁻¹).val i i * b.val i i = 1 := by
    rw [← e00 _ b hb1 i hi, inv_mul_cancel, Units.val_one, one_apply_eq]
  have h4 : ‖(b⁻¹).val i i‖ * ‖b.val i i‖ = 1 := by rw [← norm_mul, h3, norm_one]
  nlinarith [norm_nonneg (b.val i i), norm_nonneg ((b⁻¹).val i i)]

end GeneralLinearForms.Proofs₂.ForcedZeroBlockFactorization
