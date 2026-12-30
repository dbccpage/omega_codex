import Gln.AutomorphicForms.GeneralLinear.TemperedEverywhere.Statement
import Gln.AutomorphicForms.GeneralLinear.Proofs.IwahoriForms.InnerProducts.RightTranslates

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.IwahoriTypeExponentProof
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.AdaptedFunctions GeneralLinearForms.PoincareParseval

open GeneralLinearForms.IwahoriForms GeneralLinearForms.Proofs₂.InnerProductRightTranslates

section
variable {R : Type} [CommRing R] {n : ℕ}
theorem one_add_smul_idempotent_mul_eq_one {P : Matrix (Fin n) (Fin n) R} (h : P * P = P) {s t : R} (e : s * t = 1) : (1 + (s - 1) • P) * (1 + (t - 1) • P) = 1 := by
  rw [add_mul, mul_add, mul_add, one_mul, one_mul, mul_one, smul_mul_smul_comm, h, add_assoc, ← add_smul, ← add_smul]
  rw [show t - 1 + (s - 1 + (s - 1) * (t - 1)) = 0 by linear_combination e, zero_smul, add_zero]
def rf (P : Matrix (Fin n) (Fin n) R) (h : P * P = P) (s : Rˣ) : GL (Fin n) R := ⟨1 + (s.val - 1) • P, 1 + ((s⁻¹).val - 1) • P, one_add_smul_idempotent_mul_eq_one h s.mul_inv, one_add_smul_idempotent_mul_eq_one h s.inv_mul⟩
end

variable {k : Type} [Field k] [NumberField k] {v : Pl k} {n : ℕ}

theorem norm_sub_le_of_norm_le₂ (B : AdelicAnalysis.AdeleComponentProperties k) {x y : v.adicCompletion k} {r : ℝ} (hx : ‖x‖ ≤ r) (hy : ‖y‖ ≤ r) : ‖x - y‖ ≤ r := by
  rw [sub_eq_add_neg]; exact ((B.nrm v x).2.2 _).2.trans (max_le hx (by rwa [norm_neg]))
theorem apply_mul_jFin_rf_eq_character_mul (B : AdelicAnalysis.AdeleComponentProperties k) (C : AdelicAnalysis.AdelicGLComponentProperties k n) {t : v.adicCompletion k} {ξ} {ψ : G k n → ℂ} (hI : IwX v t ξ ψ) {P : Matrix (Fin n) (Fin n) (v.adicCompletion k)} (h : P * P = P)
    (s : (v.adicCompletion k)ˣ) (hs : ‖s.val‖ = 1) (a : Fin n) (h1 : ∀ i j, ‖P i j‖ ≤ 1) (h2 : ∀ i j, j < i → ‖P i j‖ ≤ ‖t‖) (h3 : ∀ i, P i i = if i = a then 1 else 0) (y : G k n) :
    ψ (y * finitePlaceEmbedding v (rf P h s)) = (ξ a s : ℂˣ) * ψ y := by
  have e : ∀ u : (v.adicCompletion k)ˣ, ‖u.val‖ = 1 → ∀ (x : v.adicCompletion k) r, ‖x‖ ≤ r → ‖(u.val - 1) * x‖ ≤ r := fun u hu x r hx => by
    rw [norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (norm_sub_le_of_norm_le₂ B hu.le norm_one.le)).trans hx
  have e2 : ∀ u : (v.adicCompletion k)ˣ, ‖u.val‖ = 1 → ∀ i j, ‖(1 + (u.val - 1) • P) i j‖ ≤ 1 := fun u hu i j => by
    refine ((B.nrm v _).2.2 _).2.trans (max_le ?_ (e u hu _ _ (h1 i j)))
    rw [one_apply]; split_ifs <;> simp
  rw [hI (rf P h s) ((C.ko v _).2 fun i j => ⟨e2 s hs i j, e2 s⁻¹ (by simp [hs]) i j⟩) (fun i => if i = a then s else 1) (fun i => ?_) (fun i j hij => ?_) y]
  · congr 2
    rw [Finset.prod_eq_single a (fun b _ hb => by simp [hb]) (by simp), if_pos rfl]
  · show (1 + (s.val - 1) • P) i i = _
    rw [Matrix.add_apply, Matrix.smul_apply, h3, one_apply_eq]
    split_ifs <;> simp
  · show ‖(1 + (s.val - 1) • P) i j‖ ≤ _
    rw [Matrix.add_apply, one_apply_ne hij.ne', zero_add]
    exact e s hs _ _ (h2 i j hij)

theorem vanish [AdeleTopologyProperties k] (B : AdelicAnalysis.AdeleComponentProperties k) (clX : ClassAdmissibility.ClassRightTranslate) (ipT : ClassAdmissibility.ClassInnerProductProperties) {f : Form k} (C : AdelicAnalysis.AdelicGLComponentProperties k f.n) {ϖ : (v.adicCompletion k)ˣ} {ξ} {ψ : G k f.n → ℂ} (hC : IsUnitaryCharactersOfLevel v ϖ.val ξ) (hD : TemperedEverywhere.DistinctOnUnits v f.n ξ)
    (hψ : InCuspidalClass f ψ) (hI : IwX v ϖ.val ξ ψ) (hl : ∀ x : v.adicCompletion k, ‖x‖ < 1 → ‖x‖ ≤ ‖ϖ.val‖) (g : GL (Fin f.n) (v.adicCompletion k)) (A : Matrix (Fin f.n) (Fin f.n) (v.adicCompletion k))
    (hg : g.inv = 1 - (ϖ⁻¹).val • A) (h0 : ∀ a, A a a = 0) (h1 : ∀ a b, ‖A a b‖ ≤ 1) (h2 : ∃ a b, ¬ ‖A a b‖ < 1) : ip (Tr f (finitePlaceEmbedding v) ψ g) ψ = 0 := by
  obtain ⟨a, ⟨c₀, hc₀⟩, ha⟩ := Set.exists_max_image {a | ∃ b, ¬ ‖A a b‖ < 1} id (Set.toFinite _) h2
  obtain ⟨c, hc, hc'⟩ := Set.exists_min_image {b | ¬ ‖A a b‖ < 1} id (Set.toFinite _) ⟨c₀, hc₀⟩
  have n1 : ‖A a c‖ = 1 := le_antisymm (h1 a c) (not_lt.1 hc)
  have nz : A a c ≠ 0 := norm_ne_zero_iff.1 (by rw [n1]; exact one_ne_zero)
  have hac : a ≠ c := by rintro rfl; exact nz (h0 a)
  obtain ⟨s, hs, hξ⟩ := hD a a.2 c c.2 fun e => hac (Fin.ext e)
  set t : v.adicCompletion k := -ϖ.val / A a c with ht
  have ent : ∀ i j r, ‖ϖ.val‖ ≤ r → ‖A i j‖ ≤ r → ‖t * g.inv i j‖ ≤ r := fun i j r a1 a2 => by
    have : t * g.inv i j = t * (1 : Matrix _ _ (v.adicCompletion k)) i j - -A i j / A a c := by
      rw [hg, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, ht, Units.val_inv_eq_inv_val]
      have := ϖ.ne_zero
      field_simp
      ring
    rw [this]
    refine norm_sub_le_of_norm_le₂ B ?_ (by rwa [norm_div, n1, div_one, norm_neg])
    rw [one_apply]
    split_ifs
    · rwa [mul_one, ht, norm_div, n1, div_one, norm_neg]
    · simpa using (norm_nonneg _).trans a1
  have e1 : t * g.inv a c = 1 := by
    rw [hg, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, ht, Units.val_inv_eq_inv_val, one_apply_ne hac]
    have := ϖ.ne_zero
    field_simp
    simp
  set E : Matrix (Fin f.n) (Fin f.n) (v.adicCompletion k) := single c a t with hE
  have EE : E * g.inv * E = E := by rw [hE, single_mul_mul_single, e1, one_mul]
  have p1 : g.inv * E * (g.inv * E) = g.inv * E := by rw [Matrix.mul_assoc, ← Matrix.mul_assoc E, EE]
  have p2 : E * g.inv * (E * g.inv) = E * g.inv := by rw [← Matrix.mul_assoc, EE]
  have v1 : ∀ i j, (g.inv * E) i j = if j = a then t * g.inv i c else 0 := fun i j => by
    split_ifs with h
    · rw [h, hE, mul_single_apply_same, mul_comm]
    · rw [hE, mul_single_apply_of_ne _ _ _ _ _ h]
  have v2 : ∀ i j, (E * g.inv) i j = if i = c then t * g.inv a j else 0 := fun i j => by
    split_ifs with h
    · rw [h, hE, single_mul_apply_same]
    · rw [hE, single_mul_apply_of_ne _ _ _ _ _ h]
  have x1 := apply_mul_jFin_rf_eq_character_mul B C hI p1 s hs a (fun i j => by rw [v1]; split_ifs; exacts [ent _ _ _ hC.2.1.le (h1 _ _), by simp])
    (fun i j hij => by
      rw [v1]; split_ifs with h
      · exact ent _ _ _ le_rfl (hl _ (not_not.1 fun e => (ha i ⟨c, e⟩).not_gt (h ▸ hij)))
      · simp)
    (fun i => by rw [v1]; split_ifs with h; exacts [h ▸ e1, rfl])
  have x2 := apply_mul_jFin_rf_eq_character_mul B C hI p2 s hs c (fun i j => by rw [v2]; split_ifs; exacts [ent _ _ _ hC.2.1.le (h1 _ _), by simp])
    (fun i j hij => by
      rw [v2]; split_ifs with h
      · exact ent _ _ _ le_rfl (hl _ (not_not.1 fun e => (hc' j e).not_gt (h ▸ hij)))
      · simp)
    (fun i => by rw [v2]; split_ifs with h; exacts [h ▸ e1, rfl])
  have cm : (rf _ p2 s)⁻¹ * (g * rf _ p1 s) = g := by
    rw [inv_mul_eq_iff_eq_mul]
    refine Units.ext ?_
    show g.val * (1 + (s.val - 1) • (g.inv * E)) = (1 + (s.val - 1) • (E * g.inv)) * g.val
    rw [mul_add, add_mul, mul_one, one_mul, mul_smul_comm, smul_mul_assoc, ← Matrix.mul_assoc, g.val_inv, Matrix.mul_assoc, g.inv_val, one_mul, mul_one]
  have key := ip_Tr_Tr_eq_inv_mul (finitePlaceEmbedding v) clX ipT hψ (g * rf _ p1 s) (rf _ p2 s)
  rw [cm] at key
  have u : ((ξ c s : ℂˣ) : ℂ) * conj ((ξ c s : ℂˣ) : ℂ) = 1 := by rw [mul_conj, normSq_eq_norm_sq, hC.2.2.2 c s hs]; simp
  have k2 : ip (Tr f (finitePlaceEmbedding v) ψ (g * rf _ p1 s)) (Tr f (finitePlaceEmbedding v) ψ (rf _ p2 s)) = (ξ a s : ℂˣ) * conj ((ξ c s : ℂˣ) : ℂ) * ip (Tr f (finitePlaceEmbedding v) ψ g) ψ := by
    unfold ip
    rw [← integral_const_mul]
    congr 1
    funext y
    simp only [Tr]
    rw [map_mul, ← mul_assoc, x1, x2, map_mul]; ring
  rw [k2] at key
  by_contra hne
  have := mul_right_cancel₀ hne (key.trans (one_mul _).symm)
  refine hξ (Units.ext ?_)
  linear_combination (ξ c s : ℂˣ) * this - (ξ a s : ℂˣ) * u

end GeneralLinearForms.Proofs₂.IwahoriTypeExponentProof
