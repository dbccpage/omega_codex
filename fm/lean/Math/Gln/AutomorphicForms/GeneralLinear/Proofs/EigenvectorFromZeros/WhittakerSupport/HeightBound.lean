import Gln.AutomorphicForms.GeneralLinear.Proofs.EigenvectorFromZeros.WhittakerSupport.LocalFactorBound

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate ENNReal Topology Matrix.Norms.Operator

noncomputable section
namespace GeneralLinearForms.Proofs₂.WhittakerSupportGauge
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.EigenvectorFromZeros GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.MirabolicExpansion GeneralLinearForms.Proofs₂.BandIdentitySeriesBounds GeneralLinearForms.GodementJacquet.AdelicHeight

variable {k : Type} [Field k] [NumberField k] {n m : ℕ}

def IsPartAwayFromPlaces (S : Finset (Pl k)) (x x' : G k n) : Prop := glInfiniteComponent x' = 1 ∧ ∀ v, gv v x' = if v ∈ S then 1 else gv v x

theorem op_ex (hc : AdelicGLComponentProperties k n) (S : Finset (Pl k)) (x : G k n) : ∃ x', IsPartAwayFromPlaces S x x' :=
  hc.ex 1 (fun v => if v ∈ S then 1 else gv v x) (by
    filter_upwards [hc.ae x] with v hv
    split_ifs
    · exact one_mem _
    · exact hv)
theorem op_mul {S : Finset (Pl k)} {x x' z z' : G k n} (h : IsPartAwayFromPlaces S x x') (h' : IsPartAwayFromPlaces S z z') : IsPartAwayFromPlaces S (x * z) (x' * z') :=
  ⟨by rw [map_mul, h.1, h'.1, mul_one], fun v => by rw [map_mul, h.2, h'.2]; split_ifs <;> simp⟩
theorem isPartAwayFromPlaces_unique (hc : AdelicGLComponentProperties k n) {S : Finset (Pl k)} {x x' x'' : G k n} (h : IsPartAwayFromPlaces S x x') (h' : IsPartAwayFromPlaces S x x'') : x' = x'' :=
  hc.ext _ _ (h.1.trans h'.1.symm) fun v => (h.2 v).trans (h'.2 v).symm
theorem isPartAwayFromPlaces_adelicBlockEmbed {S : Finset (Pl k)} {x x' : G k m} (h : IsPartAwayFromPlaces S x x') : IsPartAwayFromPlaces S (uh x) (uh x') :=
  ⟨by rw [archComponent_adelicBlockEmbed, h.1, map_one], fun v => by rw [localComponent_adelicBlockEmbed₂, localComponent_adelicBlockEmbed₂, h.2]; split_ifs <;> simp⟩
theorem op_split {S : Finset (Pl k)} {a b : G k n} (ha : OnI S a) (hb : Ofs S b) (hb' : glInfiniteComponent b = 1) : IsPartAwayFromPlaces S (a * b) b :=
  ⟨hb', fun v => by
    split_ifs with h
    · exact hb v h
    · rw [map_mul, ha v h, one_mul]⟩
theorem op_uni (A : AdeleComponentProperties k) {S : Finset (Pl k)} {y y' : G k n} (hy : Uni y) (h : IsPartAwayFromPlaces S y y') : Uni y' := fun a b hab =>
  A.ext _ _ (by
    show (glInfiniteComponent y').val a b = _
    rw [h.1, Units.val_one, Matrix.one_apply]; split_ifs <;> simp) fun v => by
    show (gv v y').val a b = _
    rw [h.2 v]
    split_ifs with hv e e
    · simp [e]
    · simp [e]
    · show pv v (y.val a b) = _
      rw [hy a b hab, if_pos e]
    · show pv v (y.val a b) = _
      rw [hy a b hab, if_neg e]
theorem integral_of_isPartAwayFromPlaces (hc : AdelicGLComponentProperties k n) {S : Finset (Pl k)} {o o' : G k n} (ho : IO o) (h : IsPartAwayFromPlaces S o o') : IO o' := fun a b => by
  have : ∀ v, gv v o' ∈ KO v n := fun v => by
    rw [h.2 v]; split_ifs
    · exact one_mem _
    · exact localComponent_mem_KO_of_io hc ho v
  exact ⟨fun v => (((hc.ko v _).1 (this v)) a b).1, fun v => (((hc.ko v _).1 (this v)) a b).2⟩

theorem height_le_three_mul_height_of_OP (hc : AdelicGLComponentProperties k n) {S : Finset (Pl k)} {x x' : G k n} (h : IsPartAwayFromPlaces S x x') : hh x' ≤ 3 * hh x := by
  rw [adelicHeight_eq_mul_finiteHeight, adelicHeight_eq_mul_finiteHeight, h.1]
  have h1 : FiniteHeight₃ x' ≤ FiniteHeight₃ x := by
    have := fp_le (fin_supp hc x') (fin_supp hc x) (h := fun _ => 1) (by simp [Function.mulSupport])
      (fun v => zero_le_one.trans (one_le_localMatrixSize₂ v _)) (fun v => by
        rw [h.2 v, mul_one]
        split_ifs
        · rw [one_le_localMatrixSize hc]; exact one_le_localMatrixSize₂ v _
        · exact le_rfl)
    simpa [FiniteHeight₃] using this
  have h2 := P_nonneg hc x'
  have h3 := archimedeanSize_nonneg (glInfiniteComponent x)
  have h4 := archimedeanSize_one_le_two (k := k) (n := n)
  have h5 := archimedeanSize_nonneg (1 : GL (Fin n) (EE k))
  calc (1 + nm 1) * FiniteHeight₃ x' ≤ 3 * FiniteHeight₃ x := mul_le_mul (by linarith) h1 h2 (by norm_num)
    _ ≤ 3 * ((1 + nm (glInfiniteComponent x)) * FiniteHeight₃ x) := by nlinarith [P_nonneg hc x]

theorem height_le_three_of_io (hc : AdelicGLComponentProperties k n) {x : G k n} (h1 : glInfiniteComponent x = 1) (h : IO x) : hh x ≤ 3 := by
  rw [adelicHeight_eq_mul_finiteHeight, h1, show FiniteHeight₃ x = 1 from (finprod_congr fun v => szv_eq_one_of_mem_KO hc v _ (localComponent_mem_KO_of_io hc h v)).trans finprod_one, mul_one]
  linarith [archimedeanSize_one_le_two (k := k) (n := n)]

variable [AdeleTopologyProperties k]
theorem th_bd (A : AdeleComponentProperties k) (hc : AdelicGLComponentProperties k (m + 1)) (hc' : AdelicGLComponentProperties k m) (hp : St_psi) (hC : EisensteinSums.MirabolicCoefficientProperties) (ht : AdelicHeightRules k (m + 1)) (M : MatApi (Ad k) (m + 1)) (M' : MatApi (Ad k) m)
    {c : k} {Θ : G k (m + 1) → ℂ} (cF : Continuous Θ) (iF : IsInvariantRationalUnipotentFromRow (m + 1) Θ) {r : ℕ} {Cθ : ℝ} (hΘ : ∀ g, ‖co c 0 Θ g‖ ≤ Cθ * hh g ^ r)
    (S : Finset (Pl k)) (y₀ : G k (m + 1)) :
    ∀ (y o hO : G k m) t, Uni y → IO o → IsPartAwayFromPlaces S (y * dg t * o) hO → ‖co c 0 Θ (uh hO * y₀)‖ ≤ |Cθ| * (9 * hh y₀) ^ r * hh (dg (ex1 t) : G k (m + 1)) ^ r := by
  intro y o hO t hy ho h
  obtain ⟨yO, h1⟩ := op_ex hc' S y
  obtain ⟨dO, h2⟩ := op_ex hc' S (dg t)
  obtain ⟨oO, h3⟩ := op_ex hc' S o
  have p : ∀ g : G k (m + 1), 0 ≤ hh g := fun g => zero_le_one.trans (ht.one g).1
  rw [isPartAwayFromPlaces_unique hc' h (op_mul (op_mul h1 h2) h3), map_mul, map_mul, mul_assoc, mul_assoc, co_ne hC M c cF iF _ _ (unipotent_adelicBlockEmbed M M' (op_uni A hy h1)),
    norm_mul, (hp k).2.1, one_mul, mul_assoc, ← mul_pow]
  refine (hΘ _).trans (mul_le_mul (le_abs_self _) (pow_le_pow_left₀ (p _) ?_ r) (pow_nonneg (p _) r) (abs_nonneg _))
  have a1 := (ht.one (uh dO)).2.2.2 (uh oO * y₀)
  have a2 := (ht.one (uh oO)).2.2.2 y₀
  have a3 := height_le_three_mul_height_of_OP hc (isPartAwayFromPlaces_adelicBlockEmbed h2)
  have a4 := height_le_three_of_io hc (isPartAwayFromPlaces_adelicBlockEmbed h3).1 (io_uh_of_io M (integral_of_isPartAwayFromPlaces hc' ho h3))
  rw [show uh (dg t : G k m) = dg (ex1 t) from blockEmbed_succ_diagonal_eq_extension M t] at a3
  calc _ ≤ hh (uh dO) * (hh (uh oO) * hh y₀) := a1.trans (mul_le_mul_of_nonneg_left a2 (p _))
    _ ≤ (3 * hh (dg (ex1 t) : G k (m + 1))) * (3 * hh y₀) := mul_le_mul a3 (mul_le_mul_of_nonneg_right a4 (p _)) (mul_nonneg (p _) (p _)) (mul_nonneg (by norm_num) (p _))
    _ = _ := by ring

end GeneralLinearForms.Proofs₂.WhittakerSupportGauge
