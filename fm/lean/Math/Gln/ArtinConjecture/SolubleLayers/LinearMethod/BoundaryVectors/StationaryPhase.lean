import Gln.ArtinConjecture.SolubleLayers.LinearMethod.BoundaryVectors.TensorDefs
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.LocalModel.Properties
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.BoundaryVectors.LogDeterminant
noncomputable section
open Filter Topology Function
namespace ArtinSoluble.L.Vec
open C.Rec Loc
variable {p : ℕ} [Fact p.Prime] {𝔈 : Curve p} {K : PField p} [FiniteDimensional ℚ_[p] K] {N : ℕ}
  {I : Type} [Fintype I] [DecidableEq I]

def jacobian (e : I ≃ Emb p K × Fin N × Fin N) (b : I → Mat K N) : Matrix I I ℂ_[p] :=
  .of fun i j => embIn ℂ_[p] (e j).1 (b i (e j).2.1 (e j).2.2)

namespace MatrixStationaryPhase

def nq (x : ℚ_[p]) : ℂ_[p] := (p : ℂ_[p]) ^ (-x.valuation)
theorem nq_p_pow_eq_inv (n : ℕ) : nq ((p : ℚ_[p]) ^ n) = ((p : ℂ_[p]) ^ n)⁻¹ := by simp [nq]

open Classical in
theorem Small.main {A : Type} [NormedRing A] [NormedAlgebra ℚ_[p] A] [IsUltrametricDist A] [FiniteDimensional ℚ_[p] A] {τ : A →ₗ[ℚ_[p]] ℚ_[p]}
    {b : Module.Basis I ℚ_[p] A} {ε : ℝ} (h : Small τ b ε) (ψ : AddChar ℚ_[p] ℂ_[p]) (hψ : ∀ x, ψ x = 1 ↔ ‖x‖ ≤ 1) :
    ∃ (G : ℂ_[p]) (R : ℝ), nq (gram τ b).det * (G * G) = 1 ∧ ∀ t η : ℚ_[p], t ≠ 0 → ‖η‖ = 1 → ‖t‖ * R ≤ ε * ε → ∀ χ : A →* ℂ_[p],
      (∀ w, ‖w‖ ≤ R → χ (1 + t • w) = ψ (η * (τ w / t + -2⁻¹ * τ (w * w)))) → ∀ᶠ M : ℕ in atTop, ∀ g : A, ‖g‖ ≤ 1 →
      (∑ k : I → Fin (p ^ M), χ (1 + ∑ i, (k i : ℕ) • b i) * ψ (η * -(τ ((1 + ∑ i, (k i : ℕ) • b i) * g) / t ^ 2))) / (p ^ M) ^ Fintype.card I =
        if g - 1 ∈ MatrixStationaryPhase.lat b then nq t ^ Fintype.card I * (ψ (η * -(τ 1 / t ^ 2)) / χ g * G) else 0 := by
  borelize A
  have := FiniteDimensional.proper ℚ_[p] A
  obtain ⟨ι⟩ := exists_iso p
  obtain ⟨μ, _, st⟩ := exists_std b
  obtain ⟨G, G1, G2⟩ := h.gauss (ψ := ι.toMonoidHom.compAddChar ψ) (by simp [hψ]) st
  obtain ⟨R, hR⟩ := h.bdd
  have n {x : ℚ_[p]} (x0 : x ≠ 0) : ι (nq x) = ‖x‖ := by simp [nq, Padic.norm_eq_zpow_neg_valuation x0]
  refine ⟨ι.symm G, R, ι.injective (by simpa [n h.det] using G1), fun t η t0 η1 ht χ hχ => ?_⟩
  filter_upwards [h.phase (ψ := (ι.toMonoidHom.compAddChar ψ).mulShift η) (by simp [hψ, η1]) st t0
    (fun w k => h.sup _ (by grw [norm_smul, hR w k, ht])) (ι.toMonoidHom.comp χ) fun w k => congrArg ι (hχ w (hR w k))] with M H g g1
  have := H g g1
  simp only [AddChar.mulShift_apply, ← mul_assoc η, G2 (η * -2⁻¹) (by simp [η1, h.two])] at this
  exact ι.injective (by simpa [apply_ite ι, n t0] using this)

theorem exists_const (two : ‖(2 : ℚ_[p])‖ = 1) {D : ℚ_[p]} (D0 : D ≠ 0) {J G : ℂ_[p]} (hJ : ∃ s : ℤˣ, (s.1 : ℂ_[p]) * (J * J) = algebraMap _ _ D) (hG : nq D * (G * G) = 1) :
    ∃ c : (Z2 p)ˣ, inc c.1 * J = G := by
  obtain ⟨s, hJ⟩ := hJ
  obtain ⟨c, e⟩ := exists_sqrt two (u := p ^ D.valuation / D * s.1) (by
    rw [norm_mul, norm_div, Padic.norm_p_zpow, ← Padic.norm_eq_zpow_neg_valuation D0]
    rcases Int.units_eq_one_or s with rfl | rfl <;> simp [D0])
  have : inc c.1 * J * (inc c.1 * J) = G * G := by
    rw [mul_mul_mul_comm, ← sq, ← map_pow, show inc (c.1 ^ 2) = algebraMap ℚ_[p] ℂ_[p] (p ^ D.valuation / D * s.1) from congrArg (algebraMap _ ℂ_[p]) e,
      map_mul, map_intCast, mul_assoc, hJ, ← map_mul, div_mul_cancel₀ _ D0, eq_inv_of_mul_eq_one_right hG]
    simp [nq]
  rcases mul_self_eq_mul_self_iff.1 this with h | h
  exacts [⟨c, h⟩, ⟨-c, by simp [h]⟩]

variable (𝔈) in
def exC : AddChar ℚ_[p] ℂ_[p] := AddChar.toMonoidHomEquiv.symm
  ((algebraMap (PadicAlgCl p) ℂ_[p]).toMonoidHom.comp ((Units.coeHom _).comp 𝔈.e.toMonoidHom))
theorem additiveCharacter_apply (x) : exC 𝔈 x = ex 𝔈 x := rfl
theorem additiveCharacter_eq_one_iff (x) : exC 𝔈 x = 1 ↔ ‖x‖ ≤ 1 :=
  (map_eq_one_iff _ (algebraMap (PadicAlgCl p) ℂ_[p]).injective).trans (Units.val_eq_one.trans (𝔈.ker x))

def sm0 (x : Pt K) : K →* ℂ_[p] where
  toFun := ext0 fun u => (sm x.χ u : ℂ_[p])
  map_one' := (Units.val_injective.extend_apply _ _ (1 : Kˣ)).trans (by simp)
  map_mul' a b := by
    rcases GroupWithZero.eq_zero_or_unit a with rfl | ⟨a, rfl⟩
    · simp [ext0]
    rcases GroupWithZero.eq_zero_or_unit b with rfl | ⟨b, rfl⟩
    · simp [ext0]
    simp only [ext0, ← Units.val_mul, Units.val_injective.extend_apply, map_mul]
theorem smoothPart_extendZero_val (x : Pt K) (u : Kˣ) : sm0 x u = sm x.χ u := Units.val_injective.extend_apply (fun u => (sm x.χ u : ℂ_[p])) 0 u

variable (K N) in
def tau : Mat K N →ₗ[ℚ_[p]] ℚ_[p] := Algebra.trace ℚ_[p] K ∘ₗ Matrix.traceLinearMap _ _ _
theorem tau_apply (x) : tau K N x = Algebra.trace ℚ_[p] K x.trace := rfl

theorem exists_basis (e : I ≃ Emb p K × Fin N × Fin N) {b : I → Mat K N} (hb : LinearIndependent ℚ_[p] b) :
    ∃ B : Module.Basis I ℚ_[p] (Mat K N), ⇑B = b :=
  ⟨.mk hb (hb.span_eq_top_of_card_eq_finrank' (by simp [Fintype.card_congr e, Module.finrank_matrix, mul_comm])).ge, by simp⟩

theorem gram_ne (b : Module.Basis I ℚ_[p] (Mat K N)) : (Matrix.of fun i j => tau K N (b i * b j)).det ≠ 0 := by
  let B : LinearMap.BilinForm ℚ_[p] (Mat K N) := (LinearMap.mul ℚ_[p] _).compr₂ (tau K N)
  refine (congrArg Matrix.det (by ext; simp [B])).trans_ne ((B.nondegenerate_iff_det_ne_zero b).1 (.ofSeparatingLeft fun x h => ?_))
  refine Matrix.ext fun i j => (traceForm_nondegenerate ℚ_[p] K).1 _ fun y => ?_
  simpa [B, tau_apply, Matrix.trace_mul_single] using h (.single j i y)

theorem jacobian_sq (e : I ≃ Emb p K × Fin N × Fin N) (b : I → Mat K N) : ∃ s : ℤˣ,
    (s.1 : ℂ_[p]) * ((jacobian e b).det * (jacobian e b).det) = algebraMap _ _ (Matrix.of fun i j => tau K N (b i * b j)).det := by
  let π : Equiv.Perm I := e.symm.permCongr (.prodCongr (.refl _) (.prodComm _ _))
  have : (algebraMap ℚ_[p] ℂ_[p]).mapMatrix (.of fun i j => tau K N (b i * b j)) = jacobian e b * (jacobian e b).transpose.submatrix π id := by
    ext i j
    rw [Matrix.mul_apply, ← e.symm.sum_comp]
    refine (congrArg (algebraMap (PadicAlgCl p) ℂ_[p]) (trace_eq_sum_embeddings (K := ℚ_[p]) (PadicAlgCl p) (x := (b i * b j).trace))).trans ?_
    simp [π, jacobian, Fintype.sum_prod_type, Matrix.trace, Matrix.mul_apply, embIn]
  exact ⟨π.sign, by rw [RingHom.map_det, this, Matrix.det_mul, Matrix.det_permute, Matrix.det_transpose]; ring⟩

theorem emb_norm (σ : Emb p K) (x : K) : ‖σ x‖ = ‖x‖ :=
  congrArg spectralValue ((minpoly.algHom_eq σ σ.injective x).trans (IntermediateField.minpoly_eq x))

theorem trace_le (x : K) : ‖Algebra.trace ℚ_[p] K x‖ ≤ ‖x‖ := by
  rw [← norm_algebraMap' (PadicAlgCl p), trace_eq_sum_embeddings]
  exact IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (norm_nonneg _) fun σ _ => (emb_norm σ x).le

abbrev matRing : NormedRing (Mat K N) :=
  letI := Matrix.normedAddCommGroup (m := Fin N) (n := Fin N) (α := K)
  { Matrix.instRing, this with
    norm_mul_le := fun x y => (Matrix.norm_le_iff (by positivity)).2 fun _ _ => IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity)
      fun _ _ => norm_mul_le_of_le x.norm_entry_le_entrywise_sup_norm y.norm_entry_le_entrywise_sup_norm }
end MatrixStationaryPhase

attribute [local instance] MatrixStationaryPhase.matRing
local instance MatrixStationaryPhase.matAlg : NormedAlgebra ℚ_[p] (Mat K N) := ⟨fun c x => norm_smul_le (β := Fin N → Fin N → K) c x⟩
local instance MatrixStationaryPhase.matUltra : IsUltrametricDist (Mat K N) := ⟨IsUltrametricDist.dist_triangle_max (X := Fin N → Fin N → K)⟩

namespace MatrixStationaryPhase

theorem tau_le (x : Mat K N) : ‖tau K N x‖ ≤ ‖x‖ := (trace_le x.trace).trans
  (IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (norm_nonneg _) fun _ _ => x.norm_entry_le_entrywise_sup_norm)

theorem mat_sqrt (two : ‖(2 : ℚ_[p])‖ = 1) (F : Model 𝔈 K) (η : ℚ_[p]) (h : ‖η‖ = 1) : ∃ s : Mat K N, ‖s‖ ≤ 1 ∧ ∀ x, s * x * s = η • x := by
  obtain ⟨c, e⟩ := exists_sqrt two h
  obtain ⟨s, s1, s2⟩ : ∃ s : K, ‖s‖ ≤ 1 ∧ s ^ 2 = algebraMap _ _ η := ⟨ofUnramifiedQuadraticIntegers F c, c.1.2.2, Subtype.ext e⟩
  refine ⟨.diagonal fun _ => s, (Matrix.norm_diagonal _).trans_le ((pi_norm_const_le _).trans s1), fun x => Matrix.ext fun i j => ?_⟩
  rw [Matrix.mul_diagonal, Matrix.diagonal_mul, Matrix.smul_apply, Algebra.smul_def, ← s2]; ring

theorem first (c : ℚ_[p]) (z : Mat K N) (c0 : c ≠ 0) (c1 : ‖c‖ ≤ 1) (h : ‖z‖ ≤ ‖c‖) :
    ‖Algebra.norm ℚ_[p] (1 + z).det - 1 - tau K N z‖ ≤ ‖c‖ ^ 2 ∧ ‖(1 + z).det - 1‖ ≤ ‖c‖ := by
  classical
  have a := det_near (c := algebraMap _ K c) (z := z) ((map_ne_zero _).2 c0)
  rw [norm_algebraMap'] at a
  obtain ⟨a, a'⟩ := a c1 ((Matrix.norm_le_iff (norm_nonneg _)).1 h)
  generalize (1 + z).det = d at a a'
  have b := det_near (c := algebraMap _ (PadicAlgCl p) c) (z := .diagonal fun σ : Emb p K => σ (d - 1)) ((map_ne_zero _).2 c0)
  rw [norm_algebraMap'] at b
  replace b := (b c1 fun i j => by rw [Matrix.diagonal_apply]; split_ifs; exacts [(emb_norm _ _).trans_le a', by simp]).1
  rw [Matrix.trace_diagonal, ← trace_eq_sum_embeddings, ← Matrix.diagonal_one, Matrix.diagonal_add, Matrix.det_diagonal] at b
  have : ‖Algebra.norm ℚ_[p] d - 1 - Algebra.trace ℚ_[p] K (d - 1)‖ ≤ ‖c‖ ^ 2 := by
    rw [← norm_algebraMap' (PadicAlgCl p)]
    simpa only [map_sub, map_one, add_sub_cancel, Algebra.norm_eq_prod_embeddings] using b
  exact ⟨by simpa only [map_sub, sub_add_sub_cancel, tau_apply] using ule this ((trace_le _).trans a), a'⟩

variable (𝔈 K N) in
theorem ev_quad (two : ‖(2 : ℚ_[p])‖ = 1) (R : ℝ) {δ : ℝ} (δ0 : 0 < δ) : ∀ᶠ x in far 𝔈 K, letI t := (p : ℚ_[p]) ^ (x.n / 2)
    t ^ 2 = p ^ x.n ∧ ‖t‖ * R ≤ δ ∧ ∀ w : Mat K N, ‖w‖ ≤ R →
      sm0 x (1 + t • w).det = exC 𝔈 ((x.η : ℤ_[p]) * (tau K N w / t + -2⁻¹ * tau K N (w * w))) := by
  have p0 := (Fact.out : p.Prime).pos
  obtain ⟨R', R0, hR⟩ : ∃ R', 0 < R' ∧ R ≤ R' := ⟨max 1 R, by simp⟩
  have T (c : ℝ) {δ : ℝ} (δ0 : 0 < δ) : ∀ᶠ j : ℕ in atTop, ‖(p : ℚ_[p]) ^ j‖ * c ≤ δ :=
    ((tendsto_pow_atTop_nhds_zero_of_norm_lt_one (Padic.norm_p_lt_one (p := p))).norm.mul_const c).eventually_le_const (by simpa)
  refine eventually_far.2 fun j => ?_
  have q0 (n : ℕ) : (p : ℚ_[p]) ^ n ≠ 0 := pow_ne_zero _ (NeZero.ne _)
  have q1 : ‖(p : ℚ_[p]) ^ (j + 1)‖ < 1 := by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg _) Padic.norm_p_lt_one (by simp)
  obtain ⟨m, H⟩ := eventually_atTop.1 ((T R δ0).and ((T R' (norm_pos_iff.2 (q0 (j + 1)))).and ((T (p * R') one_pos).and (T ((p * R') ^ 3) one_pos))))
  refine ⟨2 * m, fun x l f => ?_⟩
  obtain ⟨a, b, c, d⟩ := H (x.n / 2) (by omega)
  have tt : ((p : ℚ_[p]) ^ (x.n / 2)) ^ 2 = p ^ x.n := by rw [← pow_mul, Nat.div_two_mul_two_of_even f.even]
  refine ⟨tt, a, fun w hw => ?_⟩
  have t0 := q0 (x.n / 2)
  generalize (p : ℚ_[p]) ^ (x.n / 2) = t at b c d tt t0
  have n : ‖t • w‖ ≤ ‖t‖ * R' := by grw [norm_smul, hw, hR]
  have u := (first _ _ (q0 _) q1.le (n.trans b)).2
  have s : ‖logNorm (1 + t • w).det - (tau K N (t • w) + -2⁻¹ * tau K N (t • w * t • w))‖ ≤ _ :=
    second two tau_le ((Algebra.norm ℚ_[p]).comp Matrix.detMonoidHom) (fun c z a b d => (first c z a b d).1) (z := t • w) (by positivity) c (by grw [n]; linarith)
  generalize (1 + t • w).det = y at u s
  obtain ⟨y, rfl⟩ : IsUnit y := Ne.isUnit (by rintro rfl; simpa using u.trans_lt q1)
  rw [smoothPart_extendZero_val, f.sm_eq y (by rwa [norm_pow, Padic.norm_p] at u), ← additiveCharacter_apply, ← tt]
  refine eq_of_div_eq_one ?_
  rw [← AddChar.map_sub_eq_div, additiveCharacter_eq_one_iff, mul_div_assoc, ← mul_sub]
  refine lmul x.η.1.2 (le_trans ?_ d)
  rw [← mul_le_mul_iff_right₀ (norm_pos_iff.2 (pow_ne_zero 2 t0)), ← norm_mul]
  refine (congrArg norm ?_).trans_le (s.trans_eq (by rw [norm_pow]; ring))
  simp only [Matrix.smul_mul, Matrix.mul_smul, map_smul, smul_eq_mul]; field_simp

end MatrixStationaryPhase

theorem det_jacobian_ne_zero (e : I ≃ Emb p K × Fin N × Fin N) {b : I → Mat K N} (hb : LinearIndependent ℚ_[p] b) :
    (jacobian e b).det ≠ 0 := fun h => by
  obtain ⟨b, rfl⟩ := MatrixStationaryPhase.exists_basis e hb
  obtain ⟨s, this⟩ := MatrixStationaryPhase.jacobian_sq e b
  rw [h, mul_zero, mul_zero, eq_comm, map_eq_zero] at this
  exact MatrixStationaryPhase.gram_ne b this

open Classical in
theorem phase (hp : 7 ≤ p) (F : Model 𝔈 K) (e : I ≃ Emb p K × Fin N × Fin N) {b₀ : I → Mat K N}
    (hb : LinearIndependent ℚ_[p] b₀) :
    ∀ᶠ j : ℕ in atTop, let b i := (p : ℚ_[p]) ^ (2 * j) • b₀ i
    ∃ c : (Z2 p)ˣ, ∀ᶠ x in far 𝔈 K, ∀ᶠ M : ℕ in atTop, ∀ g : Mat K N, (∀ r c, ‖g r c‖ ≤ 1) →
      avg (p ^ M) (fun k => ext0 (fun u => (sm x.χ u : ℂ_[p])) (latPt b k).det *
        ex 𝔈 (-(Algebra.trace ℚ_[p] K (latPt b k * g).trace / (p : ℚ_[p]) ^ x.n))) =
      if ((x.η : ℤ_[p]) : ℚ_[p])⁻¹ • g - 1 ∈ lattice b then
        inc c.1 * (jacobian e b).det * gauss F x ^ N / (p : ℂ_[p]) ^ (x.n / 2 * Fintype.card I) /
          ext0 (fun u => (sm x.χ u : ℂ_[p])) g.det
      else 0 := by
  have two : ‖(2 : ℚ_[p])‖ = 1 := (Padic.norm_natCast_eq_one_iff (n := 2)).2 ((Nat.coprime_primes Fact.out Nat.prime_two).2 (by omega))
  obtain ⟨b₀, rfl⟩ := MatrixStationaryPhase.exists_basis e hb
  filter_upwards [MatrixStationaryPhase.ev_small b₀] with j ⟨b, ε, hb, e0, e1, sub, sup⟩
  simp only [hb]
  have S : MatrixStationaryPhase.Small (MatrixStationaryPhase.tau K N) b ε := ⟨two, (Matrix.norm_le_iff zero_le_one).2 fun i j => by rw [Matrix.one_apply]; split_ifs <;> simp,
    fun x y => congrArg (Algebra.trace ℚ_[p] K) (Matrix.trace_mul_comm x y), MatrixStationaryPhase.tau_le, MatrixStationaryPhase.gram_ne b, MatrixStationaryPhase.mat_sqrt two F, e0, e1, sub, sup⟩
  obtain ⟨G, R, hG, H⟩ := S.main (MatrixStationaryPhase.exC 𝔈) MatrixStationaryPhase.additiveCharacter_eq_one_iff
  obtain ⟨c, hc⟩ := MatrixStationaryPhase.exists_const two (MatrixStationaryPhase.gram_ne b) (MatrixStationaryPhase.jacobian_sq e b) hG
  refine ⟨c, ?_⟩
  filter_upwards [MatrixStationaryPhase.ev_quad 𝔈 K N two R (mul_pos e0 e0)] with x ⟨tt, ht, hχ⟩
  have η1 : ‖((x.η : ℤ_[p]) : ℚ_[p])‖ = 1 := PadicInt.norm_units _
  have η0 := norm_ne_zero_iff.1 (ne_zero_of_eq_one η1)
  filter_upwards [H _ _ (pow_ne_zero _ (NeZero.ne _)) η1 ht ((MatrixStationaryPhase.sm0 x).comp Matrix.detMonoidHom) hχ] with M hM g g1
  replace g1 := (Matrix.norm_le_iff zero_le_one).2 g1
  obtain ⟨g, rfl⟩ : ∃ v, ((x.η : ℤ_[p]) : ℚ_[p]) • v = g := ⟨_, smul_inv_smul₀ η0 g⟩
  rw [norm_smul, η1, one_mul] at g1
  rw [inv_smul_smul₀ η0]
  refine Eq.trans ?_ ((hM g g1).trans (if_congr ?_ ?_ rfl))
  · simp only [tt, avg, latPt, Nat.cast_pow, Matrix.mul_smul, Matrix.trace_smul, map_smul, smul_eq_mul, mul_neg, mul_div_assoc]; rfl
  · rw [MatrixStationaryPhase.mem_lat]
    exact ⟨fun h => ⟨fun i => ⟨_, h i⟩, b.sum_equivFun _⟩, fun ⟨k, h⟩ i => by
      simp only [← h, ← b.equivFun_symm_apply, LinearEquiv.apply_symm_apply]; exact (k i).2⟩
  have a : ext0 (fun u => (sm x.χ u : ℂ_[p])) (((x.η : ℤ_[p]) : ℚ_[p]) • g).det =
      (sm x.χ (Units.map (ofUnramifiedQuadraticIntegers F).toMonoidHom x.η₂) : ℂ_[p]) ^ N * MatrixStationaryPhase.sm0 x g.det := by
    rw [← MatrixStationaryPhase.smoothPart_extendZero_val, ← map_pow, ← map_mul, ← algebraMap_smul K, Matrix.det_smul, Fintype.card_fin]; rfl
  have t1 : MatrixStationaryPhase.tau K N 1 = Module.finrank ℚ_[p] K * N := by
    rw [MatrixStationaryPhase.tau_apply, Matrix.trace_one, ← map_natCast (algebraMap ℚ_[p] K), Algebra.trace_algebraMap]; simp
  rw [a, hc, gauss, mul_pow, tt, t1, ← MatrixStationaryPhase.additiveCharacter_apply, ← AddChar.map_nsmul_eq_pow, nsmul_eq_mul, MatrixStationaryPhase.nq_p_pow_eq_inv, pow_mul, inv_pow]
  simp only [MonoidHom.comp_apply, Matrix.coe_detMonoidHom]
  have := (sm x.χ (Units.map (ofUnramifiedQuadraticIntegers F).toMonoidHom x.η₂)).ne_zero
  field_simp

end ArtinSoluble.L.Vec
