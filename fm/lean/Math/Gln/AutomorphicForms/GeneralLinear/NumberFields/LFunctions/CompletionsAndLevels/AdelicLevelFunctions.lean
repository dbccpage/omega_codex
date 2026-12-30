import Gln.AutomorphicForms.GeneralLinear.NumberFields.LFunctions.CompletionsAndLevels.Steps

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix
open scoped Classical ComplexConjugate MatrixGroups Matrix.Norms.Operator

noncomputable section
namespace GeneralLinearForms.MainTheorems₃.MaassForms₂
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.ClassicalForms GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.ClassicalMaassForms GeneralLinearForms.ClassicalHecke GeneralLinearForms.Main.Top

section
variable {R R' : Type} [CommRing R] [CommRing R']
def tri (t : Rˣ) (b : R) : GL (Fin 2) R := uni (i := 1) (fun _ => b) * blockScalarDiagonal 1 t
theorem tri_val (t : Rˣ) (b : R) : (tri t b).val = !![t.val, b; 0, 1] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [tri, uni, blk, blockScalarDiagonal, Matrix.mul_apply]
theorem tri_mul (t t' : Rˣ) (b b' : R) : tri t b * tri t' b' = tri (t * t') (t * b' + b) := Units.ext (by simp [tri_val])
theorem tri_one : tri (1 : Rˣ) 0 = 1 := Units.ext (by simp [tri_val, Matrix.one_fin_two])
theorem dia_one_eq_tri (t : Rˣ) : blockScalarDiagonal 1 t = tri t 0 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [tri_val, blockScalarDiagonal]
theorem tri_map (f : R →+* R') {t : Rˣ} {t' : R'ˣ} (h : f t = t') (b : R) : GeneralLinearGroup.map f (tri t b) = tri t' (f b) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [tri_val, GeneralLinearGroup.map_apply, h]
instance : Unique (Blk 2 1) := ⟨⟨⟨(0, 1), by simp⟩⟩, by decide⟩
theorem tri_uni (x : Blk 2 1 → R) (t : Rˣ) : uni x * blockScalarDiagonal 1 t = tri t (x default) := by
  rw [tri, show x = fun _ => x default from funext fun p => congrArg x (Subsingleton.elim _ _)]
end

variable {N : ℕ} {χ : DirichletCharacter ℂ N} {M : (Ad ℚ)ˣ} {Ψ : G ℚ 2 → ℂ} {v : Pl ℚ}

theorem row_tri {t : (v.adicCompletion ℚ)ˣ} {b : v.adicCompletion ℚ} (ht : ‖t.val‖ = 1) (hb : ‖b‖ ≤ 1) : IsIntegralWithLastRowModN (n := 1) v N (tri t b) 1 := by
  have i : (tri t b).inv = (tri t⁻¹ (-(t⁻¹.val * b))).val := congrArg Units.val (inv_eq_of_mul_eq_one_left (by simp [tri_mul, tri_one]) : (tri t b)⁻¹ = _)
  refine ⟨((adelicAnalysis_aux_three_holds ℚ 2).ko v _).2 fun a c => ?_, fun c => ?_⟩
  · rw [i]
    fin_cases a <;> fin_cases c <;> simp [tri_val, ht, hb]
  · fin_cases c <;> simp [tri_val]

theorem row_one : IsIntegralWithLastRowModN (n := 1) v N 1 1 := tri_one (R := v.adicCompletion ℚ) ▸ row_tri (by simp) (by simp)

theorem int_le (v : Pl ℚ) (t : ℤ) : ‖(t : v.adicCompletion ℚ)‖ ≤ 1 :=
  have ⟨p, hp, hq⟩ := s_ClassicalHecke_St_q3a.2.1 v
  ((s_ClassicalHecke_St_q3 v p hp hq).2.2.1 t).1

theorem row_unit (h : ‖(N : v.adicCompletion ℚ)‖ = 1) (c : ℤ) : IsIntegralWithLastRowModN (n := 1) v N 1 c := ⟨one_mem _, fun b => by
  have := int_le v (1 - c)
  fin_cases b <;> simp_all⟩

theorem onK (h : IsLevelFunctionWithCharacter (n := 1) χ M Ψ) {c : ℤ} (hc : IsCoprime c (N : ℤ)) {κ : G ℚ 2} (h1 : glInfiniteComponent κ = 1) (h2 : ∀ w, IsIntegralWithLastRowModN (n := 1) w N (gv w κ) c) (g) : χ (c : ℤ) * Ψ (g * κ) = Ψ g := by
  obtain ⟨-, hM, -, hL, hP⟩ := h
  have C := adelicAnalysis_aux_three_holds ℚ 2
  obtain ⟨k, k1, k2⟩ := C.ex 1 (fun w => if ‖(N : w.adicCompletion ℚ)‖ = 1 then 1 else gv w κ) (.of_forall fun w => by
    split_ifs
    exacts [one_mem _, (h2 w).1])
  rw [← hP k c ⟨hc, k1, fun w => by
    rw [k2]
    split_ifs with e
    exacts [⟨row_unit e c, fun _ => rfl⟩, ⟨h2 w, fun x => absurd x e⟩]⟩ g, ← hL (k⁻¹ * κ) (g * k) ⟨by simp [k1, h1], fun w hw => absurd trivial hw, fun w => ?_⟩, mul_assoc, mul_inv_cancel_left]
  rw [map_mul, map_inv, k2, hM]
  split_ifs with e
  · rw [inv_one, one_mul, e]
    refine ⟨(h2 w).1, fun a b => ?_⟩
    rw [Matrix.sub_apply, sub_eq_add_neg]
    refine (((adelic_analysis_basis_statement ℚ).nrm w _).2.2 _).2.trans (max_le ((C.ko w _).1 (h2 w).1 a b).1 ?_)
    rw [norm_neg, Matrix.one_apply]
    split_ifs <;> simp
  · simp

theorem onK1 (h : IsLevelFunctionWithCharacter (n := 1) χ M Ψ) {κ : G ℚ 2} (h1 : glInfiniteComponent κ = 1) (h2 : ∀ w, IsIntegralWithLastRowModN (n := 1) w N (gv w κ) 1) (g) : Ψ (g * κ) = Ψ g := by
  simpa using onK h isCoprime_one_left h1 h2 g

theorem atV (h : IsLevelFunctionWithCharacter (n := 1) χ M Ψ) {x} (hx : IsIntegralWithLastRowModN (n := 1) v N x 1) (g) : Ψ (g * finitePlaceEmbedding v x) = Ψ g :=
  have C := (adelicAnalysis_aux_three_holds ℚ 2).jF v x
  onK1 h C.1 (fun w => by
    rcases eq_or_ne w v with rfl | e
    · rwa [C.2.1]
    · rw [C.2.2 w e]; exact row_one) g

theorem move (h : IsLevelFunctionWithCharacter (n := 1) χ M Ψ) {c : ℤ} (hc : IsCoprime c (N : ℤ)) {τ} (e : CompletionRealEquiv τ) (γ : GL (Fin 2) ℚ) (h1 : IsIntegralWithLastRowModN (n := 1) v N 1 c)
    (h2 : ∀ w ≠ v, IsIntegralWithLastRowModN (n := 1) w N (gv w (rat γ)) c) (x) : Ψ (infinitePlaceEmbedding _ e (GeneralLinearGroup.map (algebraMap ℚ ℝ) γ * x) * finitePlaceEmbedding v (gv v (rat γ))) = χ (c : ℤ) * Ψ (infinitePlaceEmbedding _ e x) := by
  obtain ⟨q1, -, -, q4, q5, q6, -⟩ := s_ClassicalMaassForms_St_q0 2 τ e
  have C := (adelicAnalysis_aux_three_holds ℚ 2).jF v (gv v (rat γ))
  obtain ⟨δ, hδ⟩ : ∃ δ, δ = (infinitePlaceEmbedding _ e (GeneralLinearGroup.map (algebraMap ℚ ℝ) γ))⁻¹ * rat γ := ⟨_, rfl⟩
  have d : gr τ δ = 1 := by rw [hδ, map_mul, map_inv, q6, (q1 _).1, inv_mul_cancel]
  rw [← onK h hc (κ := (finitePlaceEmbedding v (gv v (rat γ)))⁻¹ * δ) (by simp [C.1, (q4 δ).1 d]) fun w => ?_, mul_assoc, mul_inv_cancel_left, map_mul, mul_assoc, ← (q5 δ x d).eq, hδ,
    mul_assoc, mul_inv_cancel_left, h.2.2.1 γ _ fun a b h => absurd a.2 (by omega)]
  rw [hδ, map_mul, map_mul, map_inv, map_inv, (q1 _).2, inv_one, one_mul]
  rcases eq_or_ne w v with rfl | n
  · rwa [C.2.1, inv_mul_cancel]
  · simpa [C.2.2 w n] using h2 w n

theorem sum_res {p : ℕ} (hp : p.Prime) (hq : q v = p) {ι : Type} [Fintype ι] (hι : Fintype.card ι = p) (s : ι → v.adicCompletion ℚ) (s1 : ∀ i, ‖s i‖ ≤ 1)
    (s2 : ∀ i j, ‖s i - s j‖ < 1 → i = j) (F : v.adicCompletion ℚ → ℂ) (hF : ∀ x y, ‖y‖ ≤ 1 → F (p * y + x) = F x) : ∑ i, F (s i) = ∑ b : Fin p, F b := by
  obtain ⟨-, -, n, r, -⟩ := s_ClassicalHecke_St_q3 v p hp hq
  have B := (adelic_analysis_basis_statement ℚ).nrm v
  have p1 : ‖(p : v.adicCompletion ℚ)‖ < 1 := by simpa using lt_of_le_of_ne (n p).1 fun e => (n p).2.1 e dvd_rfl
  have : ∀ i, ∃ (b : Fin p) (y : v.adicCompletion ℚ), ‖y‖ ≤ 1 ∧ s i = p * y + b := fun i => by
    obtain ⟨t, ht, y, hy⟩ := r 1 ⟨s i, (B _).1.1 (s1 i)⟩
    exact ⟨⟨t, by simpa using ht⟩, y, (B _).1.2 y.2, by simpa [sub_eq_iff_eq_add] using congrArg Subtype.val hy⟩
  choose b y hy e using this
  refine Fintype.sum_bijective b ((Fintype.bijective_iff_injective_and_card b).2 ⟨fun i j h => s2 i j ?_, by simpa using hι⟩) _ _ fun i => by rw [e, hF _ _ (hy i)]
  rw [e, e, h, add_sub_add_right_eq_sub, ← mul_sub, norm_mul, sub_eq_add_neg]
  exact (mul_le_of_le_one_right (norm_nonneg _) (((B _).2.2 _).2.trans (max_le (hy i) (by simpa using hy j)))).trans_lt p1

theorem sum_unit {p : ℕ} (hp : p.Prime) (hq : q v = p) {u : v.adicCompletion ℚ} (hu : ‖u‖ = 1) (F : v.adicCompletion ℚ → ℂ) (hF : ∀ x y, ‖y‖ ≤ 1 → F (p * y + x) = F x) :
    ∑ b : Fin p, F (u * b) = ∑ b : Fin p, F b := by
  refine sum_res hp hq (by simp) _ (fun i => by simpa [hu] using int_le v i) (fun i j h => Fin.ext ?_) F hF
  rw [← mul_sub, norm_mul, hu, one_mul] at h
  have := not_not.1 (mt ((s_ClassicalHecke_St_q3 v p hp hq).2.2.1 (i - j)).2.2 (by simpa using h.ne))
  have := Int.eq_zero_of_abs_lt_dvd this (by rw [abs_lt]; omega)
  omega

theorem her {p : ℕ} (hp : p.Prime) (h0 : χ p = 0) (F : (Fin 2 → Fin 2 → ℕ) → ℂ) :
    ∑ C ∈ HermiteNormalForms 2 p, χ (∏ a : Fin 1, C a.castSucc a.castSucc : ℕ) * F C = ∑ b : Fin p, F ![![1, b], ![0, p]] := by
  have := hp.two_le
  symm
  refine Finset.sum_bij_ne_zero (fun (b : Fin p) _ _ => ![![1, b.val], ![0, p]]) (fun b _ _ => ?_) (fun b _ _ c _ _ h => Fin.ext (congrFun₂ h 0 1)) (fun C hC n => ?_) fun b _ _ => by simp
  · simp [HermiteNormalForms, Fin.forall_fin_two]
    omega
  · simp only [HermiteNormalForms, Finset.mem_filter, Fin.prod_univ_two, Fin.forall_fin_two] at hC
    obtain ⟨-, e, ⟨-, -, l⟩, ⟨z, -⟩, -⟩ := hC
    have o : C 0 0 = 1 := ((Nat.dvd_prime hp).1 (Dvd.intro _ e)).resolve_right fun x => n (by simp [x, h0])
    rw [o, one_mul] at e
    have E : ![![1, C 0 1], ![0, p]] = C := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [o, e, z (by simp)]
    exact ⟨⟨C 0 1, e ▸ l (by simp)⟩, Finset.mem_univ _, by rw [E]; exact right_ne_zero_of_mul n, E⟩

end GeneralLinearForms.MainTheorems₃.MaassForms₂
