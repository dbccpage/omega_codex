import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.Cuspidality.Steps
open Filter Matrix Polynomial
open LanglandsGroupTheory.Statement (symmetric exterior)
open LanglandsGroupTheory.Forms (tensorPower IsFunctor)
open SteinbergRankThree.Full.Input (Mean mean_const mean_mul)
open Automorphic (IsChar)
open GeneralLinearForms.Link.ST (Scalar)
open scoped Classical ComplexConjugate
noncomputable section
namespace GeneralLinearForms.Cuspidal
open GeneralLinearForms.LanglandsGroupStatements GeneralLinearForms.Twisted
variable {Γ : Type} [Group Γ] [TopologicalSpace Γ] {n : ℕ} {φ ψ χ ξ : Γ → ℂ}

theorem isChar_traceCharacter (ρ : Param Γ n) : IsChar n (trc ρ) := Automorphic.isChar_iff.2 ⟨ρ.toMonoidHom, ρ.continuous, fun _ => rfl⟩
theorem effective_traceCharacter (ρ : Param Γ n) : Eff (trc ρ) := ⟨n, isChar_traceCharacter ρ⟩
theorem Eff.rep (h : Eff φ) : ∃ d, ∃ ρ : Param Γ d, trc ρ = φ :=
  have ⟨d, h⟩ := h; have ⟨ρ, e⟩ := Link.ST.exists_rep h; ⟨d, ρ, funext e⟩
theorem Eff.add : Eff φ → Eff ψ → Eff (φ + ψ) := fun ⟨_, a⟩ ⟨_, b⟩ => ⟨_, a.add b⟩
theorem Eff.mul : Eff φ → Eff ψ → Eff (φ * ψ) := fun ⟨_, a⟩ ⟨_, b⟩ => ⟨_, a.mul b⟩
theorem Eff.star : Eff φ → Eff (star φ) := fun ⟨_, a⟩ => ⟨_, a.star⟩
theorem eff_one : Eff (1 : Γ → ℂ) := ⟨_, Automorphic.isChar_one⟩
theorem eff_zero : Eff (0 : Γ → ℂ) := ⟨0, (Automorphic.isChar_const 0).of_eq rfl fun _ => by simp⟩
theorem Eff.nsmul (h : Eff φ) (a : ℕ) : Eff (a • φ) := by
  induction a with
  | zero => simpa using eff_zero
  | succ a ih => rw [succ_nsmul]; exact ih.add h
theorem eff_sum {s : Multiset (Γ → ℂ)} (h : ∀ ψ ∈ s, Eff ψ) : Eff s.sum := Multiset.sum_induction _ _ (fun _ _ => Eff.add) eff_zero h
theorem eq_zero_of_isChar (h : IsChar 0 φ) : φ = 0 := funext fun g => by simpa using h.norm_le g

namespace UnitaryCharacterTheory
omit [TopologicalSpace Γ] in
theorem mean_star {m : ℂ} : Mean φ m → Mean (star φ) (conj m) := fun ⟨ι, s, c, g, a, b⟩ =>
  ⟨ι, s, fun i => conj (c i), g, by rw [← map_sum, a, map_one], fun x y => by rw [← b x y]; simp⟩

def ip (φ ψ : Γ → ℂ) : ℕ := if h : ∃ m : ℕ, Mean (φ * star ψ) m then h.choose else 0
theorem mean_mul_star_ip (a : Eff φ) (b : Eff ψ) : Mean (φ * star ψ) (ip φ ψ) := by
  obtain ⟨_, h⟩ := a.mul b.star
  obtain ⟨m, -, h, -⟩ := SteinbergRankThree.Full.Input.exists_mean h
  have e : ∃ m : ℕ, Mean (φ * star ψ) m := ⟨m, h⟩
  rw [ip, dite_eq_left e]; exact e.choose_spec
theorem innerProduct_eq_of_mean {m : ℕ} (h : Mean (φ * star ψ) m) : ip φ ψ = m := by
  have e : ∃ m : ℕ, Mean (φ * star ψ) m := ⟨m, h⟩
  rw [ip, dite_eq_left e]; exact_mod_cast e.choose_spec.unique h
theorem innerProduct_congr₂ {φ' ψ' : Γ → ℂ} (h : φ * star ψ = φ' * star ψ') : ip φ ψ = ip φ' ψ' := by simp only [ip, h]
theorem innerProduct_comm₃ (a : Eff φ) (b : Eff ψ) : ip φ ψ = ip ψ φ := by
  refine innerProduct_eq_of_mean ?_
  simpa [mul_comm] using mean_star (mean_mul_star_ip b a)
theorem innerProduct_add_right (a : Eff φ) (b : Eff ψ) (c : Eff χ) : ip φ (ψ + χ) = ip φ ψ + ip φ χ := by
  refine innerProduct_eq_of_mean ?_
  simpa [mul_add] using (mean_mul_star_ip a b).add (mean_mul_star_ip a c)
theorem innerProduct_add_left₂ (a : Eff φ) (b : Eff ψ) (c : Eff χ) : ip (φ + ψ) χ = ip φ χ + ip ψ χ := by
  refine innerProduct_eq_of_mean ?_
  simpa [add_mul] using (mean_mul_star_ip a c).add (mean_mul_star_ip b c)
theorem innerProduct_zero_right : ip φ 0 = 0 := innerProduct_eq_of_mean (by rw [star_zero, mul_zero, Nat.cast_zero]; exact mean_const (0 : ℂ))
theorem irred_iff : Irred φ ↔ Eff φ ∧ ip φ φ = 1 :=
  and_congr_right fun h => ⟨fun m => innerProduct_eq_of_mean (by simpa using m), fun e => by simpa [e] using mean_mul_star_ip h h⟩
theorem innerProduct_self_of_irred (h : Irred φ) : ip φ φ = 1 := (irred_iff.1 h).2
theorem eq_zero_of_innerProduct_self (h : Eff φ) (e : ip φ φ = 0) : φ = 0 := by
  obtain ⟨d, ρ, rfl⟩ := h.rep
  rcases d.eq_zero_or_pos with rfl | p
  · exact eq_zero_of_isChar (isChar_traceCharacter ρ)
  · exact (ModelCorollaries.Statement.mean_ne (ρ := ρ) p (by have := mean_mul_star_ip h h; rw [e, Nat.cast_zero] at this; exact this)).elim

theorem inv (ρ : Param Γ n) (g : Γ) : (ρ g⁻¹).val = (ρ g).valᴴ := by rw [map_inv]; rfl
theorem param_mul_conjTranspose (ρ : Param Γ n) (g : Γ) : (ρ g).val * (ρ g).valᴴ = 1 := (ρ g).2.2
theorem param_conjTranspose_mul (ρ : Param Γ n) (g : Γ) : (ρ g).valᴴ * (ρ g).val = 1 := (ρ g).2.1

theorem irred_schur (ρ : Param Γ n) : Irred (trc ρ) ↔ Schur ρ := by
  refine ⟨fun h => ?_, fun ⟨p, h⟩ => ⟨effective_traceCharacter ρ, ?_⟩⟩
  · have p : 0 < n := Nat.pos_of_ne_zero fun e => by
      subst e
      have := innerProduct_self_of_irred h
      rw [eq_zero_of_isChar (isChar_traceCharacter ρ), innerProduct_zero_right] at this
      omega
    refine ⟨p, fun M c => ?_⟩
    obtain ⟨V, v, m⟩ := mean_mul (ρ := ModelCorollaries.Statement.mat ρ) (σ := ModelCorollaries.Statement.mat ρ) (inv ρ) (inv ρ)
    have r : Module.finrank ℂ V = 1 := by exact_mod_cast m.unique h.2
    have k : ∀ A : Matrix (Fin n) (Fin n) ℂ, (∀ g, Commute A (ρ g).val) → A ∈ V := fun A c => (v A).2 fun g => by
      show (ρ g).val * A * (ρ g⁻¹).val = A
      rw [← (c g).eq, inv, mul_assoc, param_mul_conjTranspose, mul_one]
    have : Nonempty (Fin n) := ⟨⟨0, p⟩⟩
    obtain ⟨c, e⟩ := (finrank_eq_one_iff_of_nonzero' (⟨1, k 1 fun _ => Commute.one_left _⟩ : V) (by simp [Subtype.ext_iff])).1 r ⟨M, k M c⟩
    exact ⟨c, (congrArg Subtype.val e).symm⟩
  · have : Nonempty (Fin n) := ⟨⟨0, p⟩⟩
    exact Link.ST.mean_schur (ρ := ModelCorollaries.Statement.mat ρ) (inv ρ) h

theorem exists_proj (V : Submodule ℂ (Fin n → ℂ)) : ∃ P : Matrix (Fin n) (Fin n) ℂ, Pᴴ = P ∧ (∀ x, P *ᵥ x ∈ V) ∧ ∀ x ∈ V, P *ᵥ x = x := by
  let W : Submodule ℂ (EuclideanSpace ℂ (Fin n)) := V.comap (WithLp.linearEquiv 2 ℂ (Fin n → ℂ)).toLinearMap
  let e := toEuclideanCLM (n := Fin n) (𝕜 := ℂ)
  have k : ∀ x, e.symm W.starProjection *ᵥ x = (W.starProjection (WithLp.toLp 2 x)).ofLp := fun x => by
    conv_rhs => rw [← e.apply_symm_apply W.starProjection]
    rfl
  refine ⟨e.symm W.starProjection, ?_, fun x => ?_, fun x hx => ?_⟩
  · rw [← star_eq_conjTranspose, ← map_star, (isStarProjection_starProjection (U := W)).isSelfAdjoint.star_eq]
  · rw [k]; exact W.starProjection_apply_mem _
  · rw [k, Submodule.starProjection_eq_self_iff.2 (show WithLp.toLp 2 x ∈ W from hx)]

theorem schur_irr {ρ : Param Γ n} (h : Schur ρ) : ModelCorollaries.Statement.IsIrreducible fun g => (ρ g).val := by
  refine ⟨h.1, fun V s => ?_⟩
  obtain ⟨P, p, a, b⟩ := exists_proj V
  have k : ∀ g, P * ((ρ g).val * P) = (ρ g).val * P := fun g => ext_iff_mulVec.2 fun x => by
    rw [← mulVec_mulVec, ← mulVec_mulVec, b _ (s g _ (a x))]
  obtain ⟨c, e⟩ := h.2 P fun g => by
    have := congrArg conjTranspose (k g⁻¹)
    simp only [conjTranspose_mul, p, inv, conjTranspose_conjTranspose] at this
    rw [Commute, SemiconjBy, ← this, mul_assoc, k]
  subst e
  by_cases c0 : c = 0
  · exact .inl (eq_bot_iff.2 fun x hx => by simpa [c0] using (b x hx).symm)
  · exact .inr (eq_top_iff.2 fun x _ => by simpa [smul_mulVec, smul_smul, c0] using a (c⁻¹ • x))

theorem eq_of_innerProduct_ne_zero (a : Irred φ) (b : Irred ψ) (h : ip φ ψ ≠ 0) : φ = ψ := by
  obtain ⟨d, ρ, rfl⟩ := a.1.rep
  obtain ⟨e, σ, rfl⟩ := b.1.rep
  have sρ := (irred_schur ρ).1 a
  obtain ⟨M, m, t⟩ := ModelCorollaries.Statement.IsIrreducible.meets (ρ := ρ) (schur_irr sρ) (σ := ModelCorollaries.Statement.mat σ) (inv σ) fun z => h (innerProduct_eq_of_mean (by rw [Nat.cast_zero]; exact z))
  change ∀ g, (ρ g).val * M = M * (σ g).val at t
  obtain ⟨c, k⟩ := ((irred_schur σ).1 b).2 (Mᴴ * M) fun g => by
    have := congrArg conjTranspose (t g⁻¹)
    simp only [conjTranspose_mul, inv, conjTranspose_conjTranspose] at this
    rw [Commute, SemiconjBy, Matrix.mul_assoc, ← t, ← Matrix.mul_assoc, this, Matrix.mul_assoc]
  have c1 : c = 1 := by
    have : M * (Mᴴ * M) * Mᴴ = 1 := by rw [← Matrix.mul_assoc, m, Matrix.one_mul, m]
    rw [k, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, m] at this
    simpa using congrFun (congrFun this ⟨0, sρ.1⟩) ⟨0, sρ.1⟩
  funext g
  calc (ρ g).val.trace = ((ρ g).val * M * Mᴴ).trace := by rw [Matrix.mul_assoc, m, mul_one]
    _ = (σ g).val.trace := by rw [t, trace_mul_comm, ← Matrix.mul_assoc, k, c1, one_smul, one_mul]

theorem split (h : Eff φ) : ∃ s : Multiset (Γ → ℂ), (∀ ψ ∈ s, Irred ψ) ∧ s.sum = φ := by
  obtain ⟨d, ρ, rfl⟩ := h.rep
  obtain ⟨r, e, σ, a, b⟩ := LanglandsGroupStatements.s_dec.2 Γ d ρ
  refine ⟨Finset.univ.val.map fun i => trc (σ i), fun ψ hψ => ?_, funext fun g => ?_⟩
  · obtain ⟨i, -, rfl⟩ := Multiset.mem_map.1 hψ
    exact (irred_schur _).2 (b i).1
  · show (∑ i, trc (σ i)) g = _
    rw [Finset.sum_apply]; exact (a g).symm

theorem ip_sum_eq_count (a : Irred φ) {s : Multiset (Γ → ℂ)} (h : ∀ ψ ∈ s, Irred ψ) : ip φ s.sum = s.count φ := by
  induction s using Multiset.induction_on with
  | empty => simpa using innerProduct_zero_right
  | cons ψ s ih =>
    have b := h ψ (by simp)
    have h' : ∀ χ ∈ s, Irred χ := fun χ m => h χ (by simp [m])
    rw [Multiset.sum_cons, innerProduct_add_right a.1 b.1 (eff_sum fun χ m => (h' χ m).1), ih h', Multiset.count_cons, add_comm]
    congr 1
    split_ifs with e
    · rw [← e, innerProduct_self_of_irred a]
    · by_contra z; exact e (eq_of_innerProduct_ne_zero a b z)

theorem innerProduct_nsmul_right (a : Eff φ) (b : Eff ψ) (k : ℕ) : ip φ (k • ψ) = k * ip φ ψ := by
  induction k with
  | zero => simpa using innerProduct_zero_right
  | succ k ih => rw [succ_nsmul, innerProduct_add_right a (b.nsmul k) b, ih, add_mul, one_mul]

theorem le_innerProduct_iff_effective_sub (a : Irred φ) (b : Eff ψ) (k : ℕ) : k ≤ ip φ ψ ↔ Eff (ψ - k • φ) := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · obtain ⟨s, i, rfl⟩ := split b
    rw [ip_sum_eq_count a i, Multiset.le_count_iff_replicate_le] at h
    obtain ⟨t, rfl⟩ := Multiset.le_iff_exists_add.1 h
    simpa using eff_sum fun χ m => (i χ (Multiset.mem_add.2 (.inr m))).1
  · have := innerProduct_add_right a.1 h (a.1.nsmul k)
    rw [sub_add_cancel, innerProduct_nsmul_right a.1 a.1, innerProduct_self_of_irred a] at this
    omega

theorem ne_zero (a : Irred φ) : φ ≠ 0 := fun e => by
  have := innerProduct_self_of_irred a
  rw [e, innerProduct_zero_right] at this
  omega

theorem atom (h : Eff φ) : Irred φ ↔ φ ≠ 0 ∧ ∀ ψ, Eff ψ → Eff (φ - ψ) → ψ = 0 ∨ ψ = φ := by
  refine ⟨fun a => ⟨ne_zero a, fun ψ b c => ?_⟩, fun ⟨z, k⟩ => ?_⟩
  · obtain ⟨χ, rfl⟩ : ∃ χ, φ = ψ + χ := ⟨φ - ψ, by simp⟩
    rw [add_sub_cancel_left] at c
    have := innerProduct_self_of_irred a
    rw [innerProduct_add_right h b c, innerProduct_add_left₂ b c b, innerProduct_add_left₂ b c c] at this
    by_cases e : ip ψ ψ = 0
    · exact .inl (eq_zero_of_innerProduct_self b e)
    · exact .inr (by rw [eq_zero_of_innerProduct_self c (by omega), add_zero])
  · obtain ⟨s, i, rfl⟩ := split h
    induction s using Multiset.induction_on with
    | empty => simp at z
    | cons ψ s _ =>
      have b := i ψ (by simp)
      rcases k ψ b.1 (by simpa using eff_sum fun χ m => (i χ (Multiset.mem_cons_of_mem m)).1) with e | e
      · exact (ne_zero b e).elim
      · rwa [← e]

theorem functor (ρ : Param Γ n) {Φ} (hΦ : IsFunctor Φ) : ∃ (m : ℕ) (σ : Param Γ m), ∀ g, (σ g).val.charpoly.roots = Φ (ρ g).val.charpoly.roots := by
  obtain ⟨κ, _, _, F, c, s, d⟩ := hΦ n
  let e := reindexAlgEquiv ℂ ℂ (Fintype.equivFin κ)
  have es : ∀ A, star (e (F A)) = e (F (star A)) := fun A => by rw [star_eq_conjTranspose A, s]; rfl
  have c0 : Continuous fun g => F (ρ g).val := c.comp (continuous_subtype_val.comp ρ.continuous)
  refine ⟨_, ⟨⟨⟨fun g => ⟨e (F (ρ g).val), mem_unitaryGroup_iff.2 (by rw [es, ← map_mul, ← map_mul, mem_unitaryGroup_iff.1 (ρ g).2, map_one, map_one])⟩, Subtype.ext (by simp)⟩,
      fun U V => Subtype.ext (by simp)⟩, (c0.matrix_reindex _ _).subtype_mk _⟩, fun g => ?_⟩
  obtain ⟨V, l, v1, -, eU⟩ := uni_diag (ρ g)
  obtain ⟨y, h1, h2⟩ := d l
  show (reindex _ _ (F (ρ g).val)).charpoly.roots = _
  rw [charpoly_reindex, eU, roots_conj v1, ← h2, map_mul, map_mul, charpoly_mul_comm, ← mul_assoc, ← map_mul, v1, map_one, one_mul, h1, charpoly_diagonal,
    ← roots_multiset_prod_X_sub_C (Finset.univ.val.map y), Multiset.map_map]
  rfl
end UnitaryCharacterTheory

theorem s_char : St_char := fun _ _ _ =>
  ⟨fun φ ψ a b => ⟨UnitaryCharacterTheory.ip φ ψ, UnitaryCharacterTheory.mean_mul_star_ip a b, UnitaryCharacterTheory.innerProduct_comm₃ a b ▸ UnitaryCharacterTheory.mean_mul_star_ip b a, fun i => UnitaryCharacterTheory.le_innerProduct_iff_effective_sub i b⟩, fun _ => UnitaryCharacterTheory.split, fun _ => UnitaryCharacterTheory.atom,
    fun _ ρ => ⟨UnitaryCharacterTheory.irred_schur ρ, UnitaryCharacterTheory.schur_irr⟩, fun _ ρ _ => UnitaryCharacterTheory.functor ρ⟩
end GeneralLinearForms.Cuspidal
