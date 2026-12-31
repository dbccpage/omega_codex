import Gln.Functoriality.SmallRank.PadicGroups.CasselmanShalika.WeylCharacterFormula
import Mathlib.RingTheory.Jacobson.Ring
open NumberField IsDedekindDomain Matrix Filter Topology
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace LocalHarmonicAnalysis.CasselmanShalikaSymplectic
open SymplecticTransfer SymplecticTransfer.G1 SymplecticTransfer.G2 SymplecticTransfer.G4 AdelicSymplecticBasics WhittakerFunctionals SymplecticTransfer.LB LocalHarmonicAnalysis.Jac LocalHarmonicAnalysis.GelfandKazhdan
variable {n : ℕ} [NeZero n] {a b : SymplecticIndex₂ n} {μ ν : Fin n → ℤ} {M : Type} [AddCommGroup M] [Module ℂ M]
theorem rootReflection_add (h : a ≠ b) : rf h (μ + ν) = rf h μ + rf h ν := funext fun i => wt_add _
theorem rf_map_zsmul (h : a ≠ b) (k : ℤ) : rf h (k • μ) = k • rf h μ := funext fun i => by
  simp only [rf, Pi.smul_apply]; cases τ h (.inl i) <;> simp [wtL]
theorem rootReflection_basisVector (h : a ≠ b) (c) : rf h (ev c) = ev (τ h c) := funext fun i => by
  rw [rf, wt_ev]; simp only [ev, ← (τ h).eq_symm_apply, show (τ h).symm = τ h from rfl, τ_swap]
theorem rf_eq_self_of_wtL_eq (h : a ≠ b) (e : wtL μ a = wtL μ b) : rf h μ = μ := funext fun i => by simp [rf_apply_eq_sub_weight_mul, e]
theorem ev_swap (a : SymplecticIndex₂ n) : ev a.swap = -ev a := by cases a <;> simp [ev_l, ev_r]
theorem wt_zsmul (k : ℤ) (i) : wtL (k • μ) i = k * wtL μ i := by cases i <;> simp [wtL]
theorem split (h : a ≠ b) (μ : Fin n → ℤ) : ∃ (k : ℤ) (z : _), wtL z a = wtL z b ∧ μ = z + k • ev a := by
  by_cases e : b = a.swap
  · exact ⟨wtL μ a, μ + -wtL μ a • ev a, by
      simp only [e, wt_add, wt_zsmul, doubledWeight_swap, wt_ev, if_true]; ring, by simp⟩
  · exact ⟨wtL μ a - wtL μ b, μ + -(wtL μ a - wtL μ b) • ev a, by
      simp only [e, h.symm, wt_add, wt_zsmul, wt_ev, if_true, if_false]; ring, by simp only [neg_smul, neg_add_cancel_right]⟩
def rA (h : a ≠ b) : LA n →ₐ[ℂ] LA n := AddMonoidAlgebra.lift ℂ _ _
  ⟨⟨fun μ => xx (rf h μ.toAdd), by simp [rf_eq_self_of_wtL_eq h (μ := 0) (by cases a <;> cases b <;> simp [wtL]), laurentMonomial_zero₃]⟩,
    fun _ _ => by simp [rootReflection_add, monomial_xx_map_add]⟩
theorem rA_monomial_eq_monomial_rf (h : a ≠ b) (μ) : rA h (xx μ) = xx (rf h μ) := lift_laurentMonomial _ _
theorem rA_OA_eq_self (h : a ≠ b) (μ) : rA h (OrthogonalCharacterLaurent μ) = OrthogonalCharacterLaurent μ := laurent_ext_eval fun t => by
  have k : ∀ x, laurentEval t (rA h x) = laurentEval (fun i => so t (τ h (.inl i))) x := laurentRing_induction_on_monomial (fun ν => by
    let g : Multiplicative (Fin n → ℤ) →* ℂˣ := ⟨⟨fun μ => χ t (.ofAdd (rf h μ.toAdd)), by
      simp [rf_eq_self_of_wtL_eq h (μ := 0) (by cases a <;> cases b <;> simp [wtL])]⟩, fun _ _ => by simp [rootReflection_add]⟩
    have := DFunLike.congr_fun (hom_χ g) (.ofAdd ν)
    simp only [g, MonoidHom.coe_mk, OneHom.coe_mk, toAdd_ofAdd, rootReflection_basisVector, χ_ev] at this
    rw [rA_monomial_eq_monomial_rf, eva_monomial_eq_character, eva_monomial_eq_character, this]) (fun x y p q => by simp [p, q]) fun c x p => by simp [p]
  have s : ∀ c, soEig t (some c) = so t c := by rintro (c | c) <;> rfl
  have s' : ∀ c, so t c.swap = (so t c)⁻¹ := by rintro (c | c) <;> simp [so]
  rw [k, laurentEval_orthogonalCharacter, laurentEval_orthogonalCharacter, ← oddOrthogonalCharacter_perm (τ h).optionCongr (soEig t)]
  congr 1; funext c
  rcases c with _ | c | c
  · rfl
  · exact (s _).symm
  · rw [Function.comp, Equiv.optionCongr_apply, Option.map_some, s, show Sum.inr c = Sum.swap (.inl c) from rfl, τ_swap, s']
    rfl
theorem exists_rankOne_antisymmetry_relation (h : a ≠ b) (act : LA n →ₐ[ℂ] Module.End ℂ M) (Λ : M →ₗ[ℂ] ℂ) (S : Submodule ℂ M)
    (h1 : ∀ z, wtL z a = wtL z b → ∀ y ∈ S, act (xx z) y ∈ S) (h2 : ∀ y ∈ S,
      act (xx (ev a)) y + act (xx (ev b)) y ∈ S ∧ Λ (act (xx (ev b)) y) + (if b = a.swap then Λ y else 0) = 0) :
    (∀ x, rA h x = x → ∀ y ∈ S, act x y ∈ S) ∧ ∀ μ, ∀ y ∈ S,
      Λ (act (xx (if b = a.swap then μ else μ + ev b)) y) + Λ (act (xx (rf h μ + ev b)) y) = 0 := by
  let B : Subalgebra ℂ (LA n) :=
    { carrier := {x | ∀ y ∈ S, act x y ∈ S}
      mul_mem' := fun p q y hy => by rw [map_mul]; exact p _ (q y hy)
      add_mem' := fun p q y hy => by rw [map_add]; exact add_mem (p y hy) (q y hy)
      algebraMap_mem' := fun c y hy => by rw [AlgHom.commutes]; exact S.smul_mem c hy }
  have s : xx (ev a) + xx (ev b) ∈ B := fun y hy => by rw [map_add]; exact (h2 y hy).1
  have iv : ∀ k : ℤ, xx (k • (ev a + ev b)) ∈ B := fun k => h1 _ (by
    have := weight_rootReflection (μ := k • (ev a + ev b)) h a
    rwa [rf_map_zsmul, rootReflection_add, rootReflection_basisVector, rootReflection_basisVector, τ_a, τ_b, add_comm] at this)
  have P0 : ∀ k : ℕ, xx ((k : ℤ) • ev a) + xx ((k : ℤ) • ev b) ∈ B := fun k => by
    induction k using Nat.twoStepInduction with
    | zero => simpa [laurentMonomial_zero₃] using add_mem B.one_mem B.one_mem
    | one => simpa using s
    | more k p q =>
      convert sub_mem (mul_mem s q) (mul_mem (iv 1) p) using 1
      simp only [Nat.cast_add, Nat.cast_one, Nat.cast_ofNat, add_smul, one_smul, two_smul, monomial_xx_map_add]; ring
  have P : ∀ k : ℤ, xx (k • ev a) + xx (k • ev b) ∈ B := fun k => by
    obtain ⟨k, rfl | rfl⟩ := k.eq_nat_or_neg
    · exact P0 k
    · convert mul_mem (iv (-k)) (P0 k) using 1
      rw [mul_add, ← monomial_xx_map_add, ← monomial_xx_map_add, add_comm]; congr 2 <;> module
  have pw : ∀ μ, xx μ + xx (rf h μ) ∈ B := fun μ => by
    obtain ⟨k, z, e, rfl⟩ := split h μ
    rw [rootReflection_add, rf_eq_self_of_wtL_eq h e, rf_map_zsmul, rootReflection_basisVector, τ_a, monomial_xx_map_add, monomial_xx_map_add, ← mul_add]
    exact mul_mem (h1 z e) (P k)
  refine ⟨fun x e => ?_, fun μ y hy => ?_⟩
  · have : x + rA h x ∈ B := laurentRing_induction_on_monomial (p := fun x => x + rA h x ∈ B) (fun μ => rA_monomial_eq_monomial_rf h μ ▸ pw μ)
      (fun x y p q => by rw [map_add, add_add_add_comm]; exact add_mem p q)
      (fun c x p => by rw [map_smul, ← smul_add]; exact B.smul_mem p c) x
    have := B.smul_mem this 2⁻¹
    rwa [e, ← two_smul ℂ, smul_smul, inv_mul_cancel₀ two_ne_zero, one_smul] at this
  rw [← map_add, ← LinearMap.add_apply, ← map_add]
  split_ifs at h2 ⊢ with e
  · obtain ⟨k, z, e', rfl⟩ := split h μ
    have E : ∀ x ∈ B, ∀ y ∈ S, Λ (act ((1 + xx (ev b)) * x) y) = 0 := fun x hx y hy => by
      simpa [add_comm] using (h2 _ (hx y hy)).2
    have c : ∀ k : ℤ, xx ((k + 1) • ev a) + xx ((k + 1) • ev b + ev b) =
        (1 + xx (ev b)) * (xx ((k + 1) • ev a) + xx ((k + 1) • ev b)) - (xx (k • ev a) + xx (k • ev b + ev b)) := fun k => by
      have : xx (ev a) * xx (ev b) = 1 := by rw [← monomial_xx_map_add, e, ev_swap, add_neg_cancel, laurentMonomial_zero₃]
      simp only [add_smul, one_smul, monomial_xx_map_add]; linear_combination (-xx (k • ev a)) * this
    have : ∀ k : ℤ, ∀ y ∈ S, Λ (act (xx (k • ev a) + xx (k • ev b + ev b)) y) = 0 := fun k y hy => by
      induction k using Int.induction_on with
      | zero => simpa [laurentMonomial_zero₃] using E 1 B.one_mem y hy
      | succ k ih => rw [c, map_sub, LinearMap.sub_apply, map_sub, ih, E _ (P _) y hy, sub_zero]
      | pred k ih =>
        have := congrArg (fun x => Λ (act x y)) (c (-k - 1))
        simp only [sub_add_cancel] at this
        rw [ih, map_sub, LinearMap.sub_apply, map_sub, E _ (P _) y hy] at this
        rw [zero_sub, eq_comm, neg_eq_zero] at this; exact this
    rw [rootReflection_add, rf_eq_self_of_wtL_eq h e', rf_map_zsmul, rootReflection_basisVector, τ_a, add_assoc, monomial_xx_map_add, monomial_xx_map_add z, ← mul_add, mul_comm, map_mul]
    exact this k _ (h1 z e' y hy)
  · rw [monomial_xx_map_add, monomial_xx_map_add, ← add_mul, mul_comm, map_mul]
    simpa using (h2 _ (pw μ y hy)).2
theorem exists_t [FiniteDimensional ℂ M] (act : LA n →ₐ[ℂ] Module.End ℂ M) {W : M} (hW : W ≠ 0) :
    ∃ (t : Fin n → ℂˣ) (l : M →ₗ[ℂ] ℂ), l ≠ 0 ∧ (∀ x y, l (act x y) = laurentEval t x * l y) ∧
      ∀ x (c : ℂ), act x W = c • W → laurentEval t x = c := by
  let : Module (LA n) M := Module.compHom M act.toRingHom
  have sm : ∀ (x : LA n) (y : M), x • y = act x y := fun _ _ => rfl
  have : IsScalarTower ℂ (LA n) M := ⟨fun c x y => by simp [sm]⟩
  have : Module.Finite (LA n) M := .of_restrictScalars_finite ℂ _ _
  have : AddMonoid.FG (Fin n → ℤ) := AddGroup.fg_iff_addMonoid_fg.1 (Module.Finite.iff_addGroup_fg.1 inferInstance)
  obtain ⟨m, hm, le⟩ := Ideal.exists_le_maximal (LinearMap.ker (LinearMap.toSpanSingleton (LA n) M W))
    fun e => hW (by simpa using (Ideal.eq_top_iff_one _).1 e)
  let := Ideal.Quotient.field m
  have := finite_of_finite_type_of_isJacobsonRing ℂ (LA n ⧸ m)
  let e := AlgEquiv.ofBijective (Algebra.ofId ℂ (LA n ⧸ m)) IsAlgClosed.algebraMap_bijective_of_isIntegral
  let φ : LA n →ₐ[ℂ] ℂ := e.symm.toAlgHom.comp (Ideal.Quotient.mkₐ ℂ m)
  have k : ∀ x, φ x = 0 ↔ x ∈ m := fun x => by simp [φ, Ideal.Quotient.eq_zero_iff_mem]
  let g : Multiplicative (Fin n → ℤ) →* ℂ := ⟨⟨fun μ => φ (xx μ.toAdd), by simp [laurentMonomial_zero₃]⟩, fun _ _ => by simp [monomial_xx_map_add]⟩
  have ht : ∀ x, laurentEval (fun i => g.toHomUnits (.ofAdd (ev (.inl i)))) x = φ x := laurentRing_induction_on_monomial
    (fun μ => by rw [eva_monomial_eq_character, ← hom_χ]; rfl) (fun x y p q => by simp only [map_add, p, q])
    fun c x p => by simp only [map_smul, p]
  obtain ⟨l, l0, hl⟩ := ((m • ⊤ : Submodule (LA n) M).restrictScalars ℂ).exists_le_ker_of_lt_top
    (lt_top_iff_ne_top.2 fun z => by
      obtain ⟨r, r1, r2⟩ := Submodule.exists_sub_one_mem_and_smul_eq_zero_of_fg_of_le_smul m (⊤ : Submodule (LA n) M)
        Module.Finite.fg_top fun y _ => (Submodule.eq_top_iff'.1 z y :)
      exact hm.ne_top ((Ideal.eq_top_iff_one _).2 (by simpa using sub_mem (le (r2 W trivial)) r1)))
  refine ⟨fun i => g.toHomUnits (.ofAdd (ev (.inl i))), l, l0, fun x y => ?_, fun x c h => ?_⟩
  · have h0 : (x - algebraMap ℂ _ (φ x)) • y ∈ (m • ⊤ : Submodule (LA n) M) :=
      Submodule.smul_mem_smul ((k _).1 (by rw [map_sub, AlgHom.commutes]; exact sub_self _)) trivial
    have : l (act (x - algebraMap ℂ _ (φ x)) y) = 0 := hl h0
    rw [map_sub, AlgHom.commutes, LinearMap.sub_apply, map_sub, sub_eq_zero, Module.algebraMap_end_apply, map_smul] at this
    rw [ht]; exact this
  · have := (k (x - algebraMap ℂ _ c)).2 (le (show act (x - algebraMap ℂ _ c) W = 0 by
      rw [map_sub, AlgHom.commutes, LinearMap.sub_apply, h, Module.algebraMap_end_apply, sub_self]))
    rw [map_sub, AlgHom.commutes, sub_eq_zero] at this
    rw [ht]; exact this
theorem rootReflection_adjacent_simple {m : ℕ} (i : Fin m) (h) (ν : Fin (m + 1) → ℤ) : rf (a := .inl i.castSucc) (b := .inl i.succ) h
    (-ρ' _ + ν - ev (.inl i.succ)) + ev (.inl i.succ) = -ρ' _ + ν ∘ Equiv.swap i.castSucc i.succ := funext fun j => by
  have ne := (Fin.castSucc_lt_succ (i := i)).ne
  simp only [Pi.add_apply, rf_apply_eq_sub_weight_mul, wtL, ε, ev_l, ρ', Function.comp, Sum.elim_inl, Pi.sub_apply, Pi.neg_apply,
    Pi.single_apply, Equiv.swap_apply_def, Sum.inl.injEq, Sum.swap_inl, reduceCtorEq, or_false]
  split_ifs <;> simp_all <;> ring
theorem rootReflection_last_simple {m : ℕ} (h) (ν : Fin (m + 1) → ℤ) : rf (a := .inl (Fin.last m)) (b := .inr (Fin.last m)) h
    (-ρ' _ + ν) + ev (.inr (Fin.last m)) = -ρ' _ + Function.update ν (Fin.last m) (-ν (Fin.last m) - 1) :=
  funext fun j => by
    simp only [Pi.add_apply, rf_apply_eq_sub_weight_mul, wtL, ε, ev_r, ρ', Sum.elim_inl, Sum.elim_inr, Pi.neg_apply,
      Pi.single_apply, Function.update_apply, Sum.inl.injEq, Sum.swap_inl, Sum.swap_inr, reduceCtorEq, or_self]
    split_ifs <;> simp_all <;> ring
theorem alg {m : ℕ} [FiniteDimensional ℂ M] (act : LA (m + 1) →ₐ[ℂ] Module.End ℂ M) (Λ : M →ₗ[ℂ] ℂ)
    (S : ∀ a b : SymplecticIndex₂ (m + 1), IsSimpleAffineRoot a b 0 → Submodule ℂ M)
    (H : ∀ a b r, (∀ z, wtL z a = wtL z b → ∀ y ∈ S a b r, act (xx z) y ∈ S a b r) ∧ ∀ y ∈ S a b r,
      act (xx (ev a)) y + act (xx (ev b)) y ∈ S a b r ∧ Λ (act (xx (ev b)) y) + (if b = a.swap then Λ y else 0) = 0)
    {W : M} (hW : ∀ a b r, W ∈ S a b r) (h1 : Λ W = 1) (one : ∀ y, (∀ a b r, y ∈ S a b r) → Λ y = 0 → y = 0) :
    ∃ (t : Fin (m + 1) → ℂˣ) (l : M →ₗ[ℂ] ℂ), l ≠ 0 ∧ (∀ x y, l (act x y) = laurentEval t x * l y) ∧
      ∀ μ, (∀ i, 0 ≤ μ i) → Λ (act (xx μ) W) = oddOrthogonalCharacter μ (soEig t) := by
  obtain ⟨t, l, l0, l1, l2⟩ := exists_t act (W := W) fun z => by simp [z] at h1
  refine ⟨t, l, l0, l1, fun μ hμ => ?_⟩
  have R := fun a b r => exists_rankOne_antisymmetry_relation (IsSimpleAffineRoot.ne r) act Λ _ (H a b r).1 (H a b r).2
  have c : act (OrthogonalCharacterLaurent μ) W = Λ (act (OrthogonalCharacterLaurent μ) W) • W := sub_eq_zero.1 (one _ (fun a b r =>
    sub_mem ((R a b r).1 _ (rA_OA_eq_self _ _) _ (hW a b r)) (Submodule.smul_mem _ _ (hW a b r))) (by simp [h1]))
  obtain ⟨φ, hφ⟩ : ∃ φ : LA (m + 1) →ₗ[ℂ] ℂ, ∀ x, φ x = Λ (act (xx (-ρ' _) * x) W) :=
    ⟨Λ ∘ₗ LinearMap.applyₗ W ∘ₗ act.toLinearMap ∘ₗ LinearMap.mulLeft ℂ (xx (-ρ' _)), fun _ => rfl⟩
  have A := map_weylDeterminant_of_antisymm φ (fun i ν => by
    have r : IsSimpleAffineRoot (.inl i.castSucc) (.inl i.succ) 0 := .inl ⟨rfl, by simp [pp, ρ_l]⟩
    have := (R _ _ r).2 (-ρ' _ + ν - ev (.inl i.succ)) W (hW _ _ r)
    rw [if_neg (by simp), sub_add_cancel, rootReflection_adjacent_simple] at this
    rw [hφ, hφ, ← monomial_xx_map_add, ← monomial_xx_map_add, eq_neg_of_add_eq_zero_right this]) fun ν => by
    have r : IsSimpleAffineRoot (.inl (Fin.last m)) (.inr (Fin.last m)) 0 := .inl ⟨rfl, by simp [pp, ρ_l, ρ_r]⟩
    have := (R _ _ r).2 (-ρ' _ + ν) W (hW _ _ r)
    rw [if_pos (by simp), rootReflection_last_simple] at this
    rw [hφ, hφ, ← monomial_xx_map_add, ← monomial_xx_map_add, eq_neg_of_add_eq_zero_right this]
  have a1 := A (μ + ρ' _)
  have a2 := A (ρ' _)
  rw [hφ, hφ, ← monomial_xx_map_add, neg_add_cancel, laurentMonomial_zero₃, map_one, Module.End.one_apply, h1] at a2
  rw [← weyl hμ, hφ, hφ, ← monomial_xx_map_add, neg_add_cancel_comm_assoc, mul_comm (OrthogonalCharacterLaurent μ), ← mul_assoc, map_mul,
    Module.End.mul_apply, c, map_smul, map_smul, a2, ← l2 _ _ c, laurentEval_orthogonalCharacter, smul_eq_mul, mul_one, mul_comm] at a1
  exact (mul_left_cancel₀ (by exact_mod_cast by positivity) a1).symm
end LocalHarmonicAnalysis.CasselmanShalikaSymplectic
