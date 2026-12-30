import Gln.AbelianVarieties.MumfordTate.TateForms.AbelianVarieties.ThetaSystems.Defs

open Complex Matrix
open scoped NumberField

namespace MumfordTateTateForms

variable {n g : ℕ} {K : IntermediateField ℚ ℂ} {ι : Type} [Fintype ι] {X : GalRep K n}
  {Rel : (ℂ ≃+* ℂ) → ℕ → Matrix (Fin n) (Fin n) ℤ → Prop}

variable {V A : Type} [AddCommGroup V] [Module ℝ V] [AddCommGroup A]

theorem torsionPoint_eq_iff_dvd_sub (u : V →+ A) (b : Module.Basis (Fin n) ℤ u.ker) {N : ℕ} (hN : N ≠ 0)
    (c c' : Fin n → ℤ) :
    u ((N : ℝ)⁻¹ • ∑ i, c i • (b i : V)) = u ((N : ℝ)⁻¹ • ∑ i, c' i • (b i : V)) ↔
      ∀ i, (N : ℤ) ∣ c i - c' i := by
  have hN' : (N : ℝ) ≠ 0 := by exact_mod_cast hN
  rw [← sub_eq_zero, ← map_sub, ← smul_sub, ← Finset.sum_sub_distrib]
  simp only [← sub_smul]
  constructor
  · intro h i
    let w : u.ker := ⟨_, h⟩
    have e : (N : ℤ) • w = ∑ i, (c i - c' i) • b i := by
      apply Subtype.ext
      push_cast
      show (N : ℤ) • ((N : ℝ)⁻¹ • _) = _
      rw [natCast_zsmul, ← Nat.cast_smul_eq_nsmul ℝ, smul_inv_smul₀ hN']
    have := congrArg (fun t => b.repr t i) e
    simp only [map_smul, Finsupp.smul_apply, smul_eq_mul, b.repr_sum_self] at this
    exact ⟨_, this.symm⟩
  · intro h
    choose t ht using h
    rw [Finset.smul_sum, map_sum]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [ht, mul_smul, natCast_zsmul, ← Nat.cast_smul_eq_nsmul ℝ, inv_smul_smul₀ hN', map_zsmul,
      show u (b i : V) = 0 from (b i).2, smul_zero]

theorem tateMatrix_iff_forall_toZModPow (u : V →+ A) (b : Fin n → V) (l : ℕ) [Fact l.Prime] (φ : A → A) (R) :
    IsTateMatrix u b l φ R ↔ ∀ (ν : ℕ) j, φ (u (((l ^ ν : ℕ) : ℝ)⁻¹ • b j))
      = u (((l ^ ν : ℕ) : ℝ)⁻¹ • ∑ i, ((PadicInt.toZModPow ν (R i j)).val : ℤ) • b i) := by
  simp only [IsTateMatrix, Nat.cast_pow, natCast_zsmul]

theorem existsUnique_tateMatrix (u : V →+ A) (hu : Function.Surjective u)
    (b : Module.Basis (Fin n) ℤ u.ker) (l : ℕ) [Fact l.Prime] (φ : A →+ A) :
    ∃! R, IsTateMatrix u (fun i => (b i : V)) l φ R := by
  have hl : l ≠ 0 := (Fact.out : l.Prime).ne_zero
  have hl' : (l : ℝ) ≠ 0 := by exact_mod_cast hl
  have hN : ∀ ν, l ^ ν ≠ 0 := fun ν => pow_ne_zero _ hl
  have ex : ∀ (ν : ℕ) j, ∃ c : Fin n → ℤ, φ (u (((l ^ ν : ℕ) : ℝ)⁻¹ • (b j : V)))
      = u (((l ^ ν : ℕ) : ℝ)⁻¹ • ∑ i, c i • (b i : V)) := fun ν j => by
    have hN' : ((l ^ ν : ℕ) : ℝ) ≠ 0 := by exact_mod_cast hN ν
    obtain ⟨w, hw⟩ := hu (φ (u (((l ^ ν : ℕ) : ℝ)⁻¹ • (b j : V))))
    have h0 : u ((l ^ ν) • w) = 0 := by
      rw [map_nsmul, hw, ← map_nsmul, ← map_nsmul, ← Nat.cast_smul_eq_nsmul ℝ, smul_inv_smul₀ hN',
        show u (b j : V) = 0 from (b j).2, map_zero]
    refine ⟨b.repr ⟨_, h0⟩, ?_⟩
    have := congrArg Subtype.val (b.sum_repr ⟨_, h0⟩)
    push_cast at this
    rw [this, ← hw, ← Nat.cast_smul_eq_nsmul ℝ, inv_smul_smul₀ hN']
  choose c hc using ex
  have st : ∀ (ν : ℕ) (x : V), l • u (((l ^ (ν + 1) : ℕ) : ℝ)⁻¹ • x)
      = u (((l ^ ν : ℕ) : ℝ)⁻¹ • x) := fun ν x => by
    rw [← map_nsmul, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul]
    congr 2
    push_cast
    rw [pow_succ', mul_inv, mul_inv_cancel_left₀ hl']
  have cp : ∀ i j ν, (l : ℤ) ^ ν ∣ c (ν + 1) j i - c ν j i := fun i j ν => by
    have := (torsionPoint_eq_iff_dvd_sub u b (hN ν) (c (ν + 1) j) (c ν j)).1
      (by rw [← st, ← hc, ← map_nsmul, st, hc]) i
    exact_mod_cast this
  have key : ∀ R, IsTateMatrix u (fun i => (b i : V)) l φ R ↔
      ∀ ν j i, PadicInt.toZModPow ν (R i j) = c ν j i := fun R => by
    rw [tateMatrix_iff_forall_toZModPow]
    refine forall_congr' fun ν => forall_congr' fun j => ?_
    rw [hc, torsionPoint_eq_iff_dvd_sub u b (hN ν)]
    refine forall_congr' fun i => ?_
    haveI : NeZero (l ^ ν) := ⟨hN ν⟩
    rw [← ZMod.intCast_eq_intCast_iff_dvd_sub, Int.cast_natCast, ZMod.natCast_zmod_val]
  refine existsUnique_of_exists_of_unique ⟨fun i j => PadicInt.ofIntSeq _
    (PadicInt.isCauSeq_padicNorm_of_pow_dvd_sub (fun ν => c ν j i) l (cp i j)),
    (key _).2 fun ν j i => ?_⟩ fun R R' h h' => ?_
  · exact PadicInt.toZModPow_ofIntSeq_of_pow_dvd_sub (fun ν => c ν j i) l (cp i j) ν
  · ext1 i j
    exact PadicInt.ext_of_toZModPow.1 fun ν => by rw [(key _).1 h, (key _).1 h']

theorem tate_intertwine (u : V →+ A) (b : Module.Basis (Fin n) ℤ u.ker) (L : (Fin n → ℝ) ≃ₗ[ℝ] V)
    (h₁ : ∀ x, u (L x) = 0 → ∀ a, ∃ m : ℤ, x a = m) :
    ∃ M : Matrix (Fin n) (Fin n) ℤ, M.det ≠ 0 ∧ ∀ (l : ℕ) [Fact l.Prime] (φ : A →+ A)
      (R R' : Matrix (Fin n) (Fin n) ℤ_[l]), IsTateMatrix u (fun i => (b i : V)) l φ R →
      (∀ ν, ∃ U : Matrix (Fin n) (Fin n) ℤ,
        U.map (Int.cast : ℤ → ZMod (l ^ ν)) = R'.map (PadicInt.toZModPow ν) ∧
        ∀ m : Fin n → ℤ, φ (u (L fun a => (m a : ℝ) / (l ^ ν : ℕ)))
          = u (L fun a => ((U *ᵥ m) a : ℝ) / (l ^ ν : ℕ))) →
      R' * M.map (↑) = M.map (↑) * R := by
  have ex : ∀ a j, ∃ m : ℤ, L.symm (b j) a = m := fun a j =>
    h₁ _ (by rw [L.apply_symm_apply]; exact (b j).2) a
  choose M hM using ex
  have hL : ∀ (t : ℝ) (c : Fin n → ℤ), (L fun a => (((Matrix.of M) *ᵥ c) a : ℝ) / t)
      = t⁻¹ • ∑ i, c i • (b i : V) := fun t c => by
    rw [← L.eq_symm_apply, map_smul, map_sum]
    funext a
    simp only [map_zsmul, Pi.smul_apply, Finset.sum_apply, hM, Matrix.mulVec, dotProduct,
      Matrix.of_apply, smul_eq_mul, zsmul_eq_mul]
    push_cast
    rw [div_eq_inv_mul]
    simp [mul_comm, hM]
  refine ⟨Matrix.of M, fun h => ?_, fun l _ φ R R' hR hU => ?_⟩
  · obtain ⟨c, hc, h0⟩ := Matrix.exists_mulVec_eq_zero_iff.2 h
    have e := hL 1 c
    rw [h0] at e
    have e' : ∑ i, c i • b i = 0 := by
      apply Subtype.ext
      push_cast
      have z : (fun a : Fin n => (((0 : Fin n → ℤ) a : ℤ) : ℝ) / 1) = 0 := by funext a; simp
      rw [z, map_zero, inv_one, one_smul] at e
      exact e.symm
    exact hc (funext (Fintype.linearIndependent_iff.1 b.linearIndependent c e'))
  · ext1 a j
    refine PadicInt.ext_of_toZModPow.1 fun ν => ?_
    obtain ⟨U, hU1, hU2⟩ := hU ν
    have hN : l ^ ν ≠ 0 := pow_ne_zero _ (Fact.out : l.Prime).ne_zero
    have hN' : ((l ^ ν : ℕ) : ℝ) ≠ 0 := by exact_mod_cast hN
    haveI : NeZero (l ^ ν) := ⟨hN⟩
    have e := hU2 (Matrix.of M *ᵥ Pi.single j 1)
    have s : ∑ i, (Pi.single j 1 : Fin n → ℤ) i • (b i : V) = b j := by
      simp [Pi.single_apply]
    rw [hL, s, (tateMatrix_iff_forall_toZModPow ..).1 hR ν j, ← hL, ← sub_eq_zero, ← map_sub, ← map_sub] at e
    obtain ⟨m, hm⟩ := h₁ _ e a
    rw [Pi.sub_apply, ← sub_div, div_eq_iff hN', ← Int.cast_natCast (R := ℝ) (l ^ ν),
      ← Int.cast_sub, ← Int.cast_mul, Int.cast_inj] at hm
    have e2 := congrArg (Int.cast : ℤ → ZMod (l ^ ν)) hm
    rw [Int.cast_mul, Int.cast_natCast, ZMod.natCast_self, mul_zero, Int.cast_sub,
      sub_eq_zero, Matrix.mulVec_single_one] at e2
    have hU3 : ∀ i, ((U a i : ℤ) : ZMod (l ^ ν)) = PadicInt.toZModPow ν (R' a i) := fun i =>
      congrFun (congrFun hU1 a) i
    simp only [Matrix.mulVec, dotProduct, Int.cast_sum, Int.cast_mul, Int.cast_natCast,
      ZMod.natCast_zmod_val, hU3, Matrix.col_apply] at e2
    simp only [Matrix.mul_apply, map_sum, map_mul, Matrix.map_apply, map_intCast]
    exact e2.symm

theorem ker_basis (u : V →+ A) (L : (Fin n → ℝ) ≃ₗ[ℝ] V)
    (h₁ : ∀ x, u (L x) = 0 → ∀ a, ∃ m : ℤ, x a = m) {d : ℕ} (hd : d ≠ 0)
    (h₂ : ∀ m : Fin n → ℤ, u (L fun a => (d * m a : ℝ)) = 0) :
    Nonempty (Module.Basis (Fin n) ℤ u.ker) := by
  let ψ : (Fin n → ℤ) →+ V :=
    { toFun := fun m => L fun a => (m a : ℝ)
      map_zero' := by rw [← map_zero L]; congr 1; funext a; simp
      map_add' := fun x y => by rw [← map_add]; congr 1; funext a; simp }
  let S : Submodule ℤ (Fin n → ℤ) := LinearMap.ker (u.comp ψ).toIntLinearMap
  let f : S →+ u.ker :=
    { toFun := fun m => ⟨ψ m, m.2⟩
      map_zero' := Subtype.ext ψ.map_zero
      map_add' := fun x y => Subtype.ext (ψ.map_add _ _) }
  have hf : Function.Bijective f.toIntLinearMap := by
    refine ⟨fun x y h => Subtype.ext (funext fun a => ?_), fun w => ?_⟩
    · have : (L fun a => (x.1 a : ℝ)) = L fun a => (y.1 a : ℝ) := congrArg Subtype.val h
      exact_mod_cast congrFun (L.injective this) a
    · choose m hm using h₁ (L.symm w) (by rw [L.apply_symm_apply]; exact w.2)
      have : ψ m = w := by
        rw [← L.apply_symm_apply w]
        exact congrArg L (funext fun a => (hm a).symm)
      exact ⟨⟨m, show u (ψ m) = 0 by rw [this]; exact w.2⟩, Subtype.ext this⟩
  have hr : Module.finrank ℤ S = n := by
    refine le_antisymm (S.finrank_le.trans (by simp)) ?_
    have := LinearMap.finrank_le_finrank_of_injective
      (f := LinearMap.codRestrict S ((d : ℤ) • (LinearMap.id : (Fin n → ℤ) →ₗ[ℤ] _)) fun m => by
        show u (L fun a => (((d : ℤ) * m a : ℤ) : ℝ)) = 0
        push_cast
        exact h₂ m) (fun x y h => funext fun a => by
        have : (d : ℤ) * x a = d * y a := congrFun (congrArg Subtype.val h) a
        exact mul_left_cancel₀ (by exact_mod_cast hd) this)
    simpa using this
  exact ⟨(Module.finBasisOfFinrankEq ℤ S hr).map (LinearEquiv.ofBijective _ hf)⟩

end MumfordTateTateForms
