import Gln.ArtinConjecture.SolubleLayers.LinearMethod.BoundaryVectors.TensorDefs
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.LocalModel.Properties
noncomputable section
open Filter Topology Function
namespace ArtinSoluble.L.Vec
open C.Rec Loc
variable {p : ℕ} [Fact p.Prime] {𝔈 : Curve p} {K : PField p} [FiniteDimensional ℚ_[p] K] {N : ℕ}
  {F : Model 𝔈 K}

namespace ThinOrderLinearAlgebra
open IntermediateField (inclusion)
open IsUltrametricDist Module

theorem det_near {R n : Type} [NormedField R] [IsUltrametricDist R] [Fintype n] [DecidableEq n] (A B : Matrix n n R)
    (h : ∀ i j, ‖A i j‖ ≤ 1 ∧ ‖B i j - A i j‖ < 1) : ‖A.det‖ ≤ 1 ∧ ‖B.det - A.det‖ < 1 := by
  have lt {a b : R} (h : ‖a‖ < 1) (k : ‖b‖ < 1) := (norm_add_le_max a b).trans_lt (max_lt h k)
  have ml {a b : R} (h : ‖a‖ ≤ 1) (k : ‖b‖ < 1) := (norm_mul a b).trans_lt (mul_lt_one_of_nonneg_of_lt_one_right h (norm_nonneg _) k)
  let S : Subring (R × R) :=
    { carrier := {x | ‖x.1‖ ≤ 1 ∧ ‖x.2 - x.1‖ < 1}, zero_mem' := by simp, one_mem' := by simp
      neg_mem' := by simp [neg_add_eq_sub, norm_sub_rev]
      add_mem' := fun a b => ⟨(norm_add_le_max _ _).trans (max_le a.1 b.1), (congrArg norm (add_sub_add_comm ..)).trans_lt (lt a.2 b.2)⟩
      mul_mem' := fun a b => ⟨by simpa using norm_mul_le_of_le a.1 b.1,
        (congrArg norm (by simp; ring)).trans_lt (lt (lt (ml a.1 b.2) (ml b.1 a.2)) (ml a.2.le b.2))⟩ }
  let M : Matrix n n S := .of fun i j => ⟨(A i j, B i j), h i j⟩
  rw [show A.det = _ from (((RingHom.fst R R).comp S.subtype).map_det M).symm, show B.det = _ from (((RingHom.snd R R).comp S.subtype).map_det M).symm]
  exact M.det.2

theorem exists_basis {Q A ι : Type} [NontriviallyNormedField Q] [Ring A] [Nontrivial A] [Algebra Q A] [Finite ι] (b : Basis ι Q A) (P : A → Prop)
    (hP : ∀ a, ∀ᶠ t : Q in 𝓝 0, P (t • a)) {ε : ℝ} (hε : 0 < ε) :
    ∃ (b : Basis ι Q A) (o : ι), b o = 1 ∧ (∀ i ≠ o, P (b i)) ∧ ∀ l i j, i ≠ o → j ≠ o → ‖b.repr (b i * b j) l‖ ≤ ε := by
  classical
  obtain ⟨b, o, ho⟩ : ∃ (b : Basis ι Q A) (o : ι), b o = 1 := by
    have h : LinearIndepOn Q id {(1 : A)} := .singleton one_ne_zero
    have e := (Basis.extend h).indexEquiv b
    exact ⟨(Basis.extend h).reindex e, e ⟨1, h.subset_extend _ rfl⟩, by simp⟩
  have ev : ∀ᶠ t : Q in 𝓝 0, ∀ l i j, P (t • b i) ∧ ‖t ^ (if l = o then 2 else 1) * b.repr (b i * b j) l‖ ≤ ε := by
    simp only [eventually_all]
    exact fun l i j => (hP _).and ((((continuous_pow _).mul_const _).norm.tendsto 0).eventually (ge_mem_nhds (by simpa)))
  obtain ⟨t, h, t0 : t ≠ 0⟩ := ((ev.filter_mono nhdsWithin_le_nhds).and (eventually_mem_nhdsWithin (s := {0}ᶜ))).exists
  refine ⟨b.unitsSMul fun i => if i = o then 1 else .mk0 t t0, o, by simp [Basis.unitsSMul_apply, ho],
    fun i n => by simpa [Basis.unitsSMul_apply, n] using (h i i i).1, fun l i j m n => (congrArg norm ?_).trans_le (h l i j).2⟩
  by_cases e : l = o <;> simp [Basis.unitsSMul_apply, m, n, e, Units.smul_def, t0]; ring

theorem trace_sum {Q L E ι : Type} [Field Q] [CharZero Q] [Field L] [Algebra Q L] [FiniteDimensional Q L] [Field E] [IsAlgClosed E] [Fintype ι]
    (e : Q →+* E) (f : ι → L →+* E) (hf : Injective f) (h : ∀ i q, f i (algebraMap Q L q) = e q) (c : finrank Q L = Fintype.card ι) (x) :
    e (Algebra.trace Q L x) = ∑ i, f i x := by
  let _ := e.toAlgebra
  exact (trace_eq_sum_embeddings E).trans (Bijective.sum_comp (e := fun i => (⟨f i, h i⟩ : L →ₐ[Q] E))
    ((Fintype.bijective_iff_injective_and_card _).2 ⟨fun _ _ h => hf (congrArg (·.1) h), by simp [c]⟩) (· x)).symm

theorem exists_dual {Q L : Type} [Field Q] [CharZero Q] [Field L] [Algebra Q L] [FiniteDimensional Q L] (f : Matrix (Fin N) (Fin N) L →ₗ[Q] Q) :
    ∃ d, ∀ k, Algebra.trace Q L (d * k : Matrix (Fin N) (Fin N) L).trace = f k := by
  let B := (LinearMap.mul Q _).compr₂ (Algebra.trace Q L ∘ₗ Matrix.traceLinearMap (Fin N) Q L)
  refine ((B.injective_iff_surjective_of_finrank_eq_finrank Subspace.dual_finrank_eq.symm).1 ((injective_iff_map_eq_zero B).2 fun d h => ?_) f).imp
    fun _ => LinearMap.congr_fun
  ext i j
  exact (traceForm_nondegenerate Q L).1 _ fun y => by simpa [B, Matrix.trace_mul_single] using LinearMap.congr_fun h (.single j i y)

theorem exists_data {k Q L : Type} [Field k] [NontriviallyNormedField Q] [CharZero Q] [NormedField L] [Algebra k Q] [Algebra k L] (f : Q →ₐ[k] L)
    (hf : ∀ t, ‖f t‖ = ‖t‖) {a} (R : L ≃+ (Fin a → Q)) (hR : ∀ c x, R (f c * x) = fun i => c * R x i) (hN : 0 < N) {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ) :
    ∃ (B : Fin a × Fin N × Fin N → Matrix (Fin N) (Fin N) L) (o : _) (co : Matrix (Fin N) (Fin N) L ≃ₗ[k] Fin a × Fin N × Fin N → Q)
      (tr : Matrix (Fin N) (Fin N) L →ₗ[k] Q), B o = 1 ∧ (∀ i ≠ o, ∀ r c, ‖B i r c‖ ≤ ε) ∧ (∀ x, ∑ i, f (co x i) • B i = x) ∧
      (∀ l, ∃ d, ∀ x, tr (d * x) = co x l) ∧ (∀ l i, co (B i) l = if l = i then 1 else 0) ∧ (∀ l i j, i ≠ o → j ≠ o → ‖co (B i * B j) l‖ ≤ δ) ∧
      ∀ (e : Q →+* ℂ_[p]) (g : Fin a → L →+* ℂ_[p]), Injective g → (∀ i q, g i (f q) = e q) → ∀ x, e (tr x) = ∑ i, g i x.trace := by
  let _ := f.toRingHom.toAlgebra
  have := IsScalarTower.of_algHom f
  have c := Basis.ofEquivFun (R.toLinearEquiv (R := Q) hR)
  have := Module.Finite.of_basis c
  have : NeZero N := ⟨hN.ne'⟩
  obtain ⟨b, o, ho, h1, h2⟩ := exists_basis (c.smulTower (Matrix.stdBasis L (Fin N) (Fin N))) (fun k => ∀ r c, ‖k r c‖ ≤ ε) (fun k => by
    simp only [eventually_all]
    exact fun r c => (((continuous_norm.mul_const ‖k r c‖).tendsto' (0 : Q) 0 (by simp)).eventually (ge_mem_nhds hε)).mono fun t h =>
      (norm_mul (f t) _).trans_le (by rwa [hf])) hδ
  exact ⟨b, o, b.equivFun.restrictScalars k, (Algebra.trace Q L).restrictScalars k ∘ₗ Matrix.traceLinearMap _ k L, ho, h1, b.sum_equivFun,
    fun l => exists_dual (b.coord l), by simp [Finsupp.single_apply, eq_comm], h2, fun e g i h x => trace_sum e g i h (finrank_eq_card_basis c) _⟩

variable (F) in
set_option maxHeartbeats 600000 in
theorem nonempty (hp : 7 ≤ p) (hN : 0 < N) {ε : ℝ} (hε : 0 < ε) : ∃ 𝔉 : Frame N F, ∀ i ≠ 𝔉.o, ∀ r c, ‖𝔉.B i r c‖ ≤ ε := by
  obtain ⟨ω, hω⟩ : ∃ ω : Q2 p, ω ^ (p - 1) = -1 := by
    obtain ⟨ω, h⟩ := IsAlgClosed.exists_pow_nat_eq (-1 : PadicAlgCl p) (n := p - 1) (by omega)
    refine ⟨⟨ω, IntermediateField.subset_adjoin _ _ ((Polynomial.mem_nthRootsFinset (Nat.sub_pos_of_lt (by nlinarith)) _).2 ?_)⟩, Subtype.ext h⟩
    rw [show p ^ 2 - 1 = _ from Nat.sq_sub_sq p 1, pow_mul', h, (Nat.Prime.odd_of_ne_two Fact.out (by omega)).add_one.neg_one_pow]
  obtain ⟨b, o, co, tr, ho, h1, sum, hd, cb, h2, ht⟩ := exists_data (p := p) (k := ℚ_[p]) (Q := Q2 p) (L := K) (a := F.a) (inclusion F.le) (fun _ => rfl) F.repr.toAddEquiv F.repr_inclusion_mul hN
    (ε := min ε ((p : ℝ)⁻¹ ^ 2)) (δ := (p : ℝ)⁻¹) (by positivity) (by positivity)
  choose d hd using hd
  have inj : Injective (embIn (p := p) (K := K) ℂ_[p]) := fun σ τ h =>
    AlgHom.ext fun x => (algebraMap (PadicAlgCl p) ℂ_[p]).injective (RingHom.congr_fun h x)
  have e (s : Bool) := ht (e2 (p := p) s).toRingHom (fun i => embIn ℂ_[p] (F.emb (s, i))) (fun i j h => (Prod.mk.inj (F.emb.injective (inj h))).2)
    fun i q => by rw [embIn_inclusion, F.side_emb]; rfl
  have t : IsThin ω o fun l => .of fun i j => co (b i * b j) l :=
    ⟨hp, hω, fun _ _ => by rw [Matrix.of_apply, ho, Matrix.one_mul, cb], fun _ _ => by rw [Matrix.of_apply, ho, Matrix.mul_one, cb], h2⟩
  exact ⟨⟨o, ω, b, ho, fun i n r c => (h1 i n r c).trans inf_le_right, co, sum, tr, e, d, hd, t⟩, fun i n r c => (h1 i n r c).trans inf_le_left⟩

variable (𝔉 : Frame N F)
theorem co_sum (c : F.Idx N → Q2 p) : 𝔉.co (∑ i, inclusion F.le (c i) • 𝔉.B i) = c := by
  obtain ⟨k, rfl⟩ := 𝔉.co.surjective c; rw [𝔉.sum_co]
theorem co_smul_B (c i) : 𝔉.co (inclusion F.le c • 𝔉.B i) = Pi.single i c := by
  exact (congrArg 𝔉.co (by simp [Pi.single_apply, apply_ite (inclusion F.le)])).trans (co_sum 𝔉 (Pi.single i c))
theorem co_B (i) : 𝔉.co (𝔉.B i) = Pi.single i 1 := by simpa using co_smul_B 𝔉 1 i
theorem tr_smul (c k) : 𝔉.tr (inclusion F.le c • k) = c * 𝔉.tr k := (e2 true).injective (by
  simp [𝔉.e2_tr, embIn_inclusion, F.side_emb, Finset.mul_sum])
theorem tr_comm (a b) : 𝔉.tr (a * b) = 𝔉.tr (b * a) := (e2 true).injective (by simp [𝔉.e2_tr, Matrix.trace_mul_comm a b])
theorem tr_mul (κ a b) : 𝔉.tr (κ * (a * b)) = ∑ i, ∑ j, 𝔉.tr (κ * (𝔉.B i * 𝔉.B j)) * (𝔉.co a i * 𝔉.co b j) := by
  conv_lhs => rw [← 𝔉.sum_co a, ← 𝔉.sum_co b, Finset.sum_mul_sum]
  simp only [Finset.mul_sum, map_sum, Matrix.smul_mul, Matrix.mul_smul, tr_smul]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

theorem algebraMap_trace_eq_sum_embeddings (c : Q2 p) : algebraMap _ ℂ_[p] (Algebra.trace ℚ_[p] _ c) = ∑ s, e2 s c :=
  (trace_eq_sum_embeddings _).trans (e2_bijective.sum_comp fun τ : C.Rec.Emb p (Q2 p) => τ c).symm
theorem trace_tr (k : Mat K N) : Algebra.trace ℚ_[p] K k.trace = Algebra.trace ℚ_[p] _ (𝔉.tr k) := (algebraMap _ ℂ_[p]).injective (by
  rw [algebraMap_trace_eq_sum_embeddings, trace_eq_sum_embeddings, ← (cEmb_bijective.comp F.emb.bijective).sum_comp, Fintype.sum_prod_type]; simp only [𝔉.e2_tr]; rfl)

theorem e2_ω : e2 false 𝔉.ω = -e2 true 𝔉.ω := by
  have hp := 𝔉.isThin.seven
  have h : 𝔉.ω ^ p = -𝔉.ω := by rw [← pow_sub_one_mul (by omega), 𝔉.isThin.pow, neg_one_mul]
  have t : 𝔉.ω ^ p ^ 2 = 𝔉.ω := by rw [sq, pow_mul, h, (Nat.Prime.odd_of_ne_two Fact.out (by omega)).neg_pow, h, neg_neg]
  simp [e2_teich _ t, rot, ← map_pow, h]

theorem norm_comb {a b : ℚ_[p]} {r} : ‖a • 1 + b • 𝔉.ω‖ ≤ r ↔ ‖a‖ ≤ r ∧ ‖b‖ ≤ r := by
  have hp := 𝔉.isThin.seven
  have w : ‖e2 true 𝔉.ω‖ = 1 := (pow_eq_one_iff_of_nonneg (norm_nonneg _) (n := p - 1) (by omega)).1 (by rw [← norm_pow, ← map_pow, 𝔉.isThin.pow]; simp)
  have sm (s) (a : ℚ_[p]) (x : Q2 p) : e2 s (a • x) = a • e2 s x := (e2 (p := p) s).toLinearMap.map_smul a x
  have two : ‖(2 : ℚ_[p])‖ = 1 := Padic.norm_natCast_eq_one_iff.2 ((Nat.coprime_primes Fact.out Nat.prime_two).2 (by omega))
  have le {x y : ℂ_[p]} (h : ‖x‖ ≤ r) (k : ‖y‖ ≤ r) (z) (e : z = x + y) : ‖z‖ ≤ r := e ▸ (norm_add_le_max x y).trans (max_le h k)
  refine ⟨fun h => ?_, fun h => ?_⟩
  · have e (s) := (LF.norm_emb (e2 s) _).trans_le h
    exact ⟨by simpa [norm_smul, two] using le (e true) (e false) ((2 * a) • 1) (by simp [sm, e2_ω]; module),
      by simpa [norm_smul, two, w] using le (e true) ((norm_neg _).trans_le (e false)) ((2 * b) • e2 true 𝔉.ω) (by simp [sm, e2_ω]; module)⟩
  · rw [← LF.norm_emb (e2 true)]
    exact le (by simp [sm, norm_smul, h]) (by simp [sm, norm_smul, h, w]) _ (map_add ..)

theorem tr_comb (g : Two N F → ℚ_[p]) (l) : 𝔉.tr ((∑ i, g i • 𝔉.b₀ i) * 𝔉.B l) = g (.inl l) • 1 + g (.inr l) • 𝔉.ω := by
  rw [Finset.sum_mul]; simp [Frame.b₀, tr_smul, 𝔉.tr_dual, co_B, Pi.single_apply]

theorem indep : LinearIndependent ℚ_[p] 𝔉.b₀ := Fintype.linearIndependent_iff.2 fun g h => by
  have (l : F.Idx N) := (norm_comb 𝔉 (a := g (.inl l)) (b := g (.inr l)) (r := 0)).1 (by rw [← tr_comb, h]; simp)
  exact Sum.rec (fun l => norm_le_zero_iff.1 (this l).1) fun l => norm_le_zero_iff.1 (this l).2

theorem mem_lattice {j κ} : κ ∈ lattice (𝔉.b j) ↔ ∀ l, ‖𝔉.tr (κ * 𝔉.B l)‖ ≤ ‖(p : ℚ_[p]) ^ (2 * j)‖ := by
  simp only [lattice, Frame.b, smul_smul]
  refine ⟨by rintro ⟨g, rfl⟩ l; simp only [tr_comb, norm_comb, norm_mul]; constructor <;> exact mul_le_of_le_one_left (norm_nonneg _) (g _).2, fun h => ?_⟩
  obtain ⟨g, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun _).1 (((indep 𝔉).span_eq_top_of_card_eq_finrank'
    (by rw [𝔉.co.finrank_eq, finrank_pi_fintype]; simp [finrank_unramifiedQuadratic, mul_two])).ge (x := κ) trivial)
  simp only [tr_comb, norm_comb] at h
  refine ⟨fun i => ⟨g i / (p : ℚ_[p]) ^ (2 * j), ?_⟩, Finset.sum_congr rfl fun i _ => congrArg (· • 𝔉.b₀ i) (div_mul_cancel₀ _ (NeZero.ne _))⟩
  exact (norm_div _ _).trans_le (div_le_one_of_le₀ (i.rec (fun l => (h l).1) fun l => (h l).2) (norm_nonneg _))

theorem norm_B (i) : ‖𝔉.co (𝔉.B i)‖ = 1 := by rw [co_B, Pi.norm_single, norm_one]
theorem co_mul (a b) : ‖𝔉.co (a * b)‖ ≤ ‖𝔉.co a‖ * ‖𝔉.co b‖ := by
  have z : 0 ≤ ‖𝔉.co a‖ * ‖𝔉.co b‖ := by positivity
  refine (pi_norm_le_iff_of_nonneg z).2 fun l => ?_
  rw [← 𝔉.tr_dual, tr_mul]
  refine norm_sum_le_of_forall_le_of_nonneg z fun i _ => norm_sum_le_of_forall_le_of_nonneg z fun j _ =>
    (norm_mul_le_of_le ?_ (norm_mul_le_of_le (norm_le_pi_norm _ i) (norm_le_pi_norm _ j))).trans (one_mul _).le
  rw [𝔉.tr_dual]
  by_cases! h : i = 𝔉.o ∨ j = 𝔉.o
  · exact (norm_le_pi_norm _ l).trans (by rcases h with h | h <;> simp [h, 𝔉.B_o, norm_B])
  · exact (𝔉.isThin.small l i j h.1 h.2).trans (Nat.cast_inv_le_one p)

def ord : Submonoid (Mat K N) := ⟨⟨{k | ‖𝔉.co k‖ ≤ 1}, fun a b => (co_mul ..).trans (mul_le_one₀ a (norm_nonneg _) b)⟩, 𝔉.B_o ▸ (norm_B 𝔉 _).le⟩
theorem mem_ord {k} : k ∈ ord 𝔉 ↔ ∀ l, ‖𝔉.co k l‖ ≤ 1 := pi_norm_le_iff_of_nonneg zero_le_one

theorem entry_le {k} (h : k ∈ ord 𝔉) (r c) : ‖k r c‖ ≤ 1 := by
  rw [← 𝔉.sum_co k, Matrix.sum_apply]
  refine norm_sum_le_of_forall_le_of_nonneg zero_le_one fun i _ => (norm_mul (inclusion F.le _) _).trans_le (mul_le_one₀ ((mem_ord 𝔉).1 h i) (norm_nonneg _) ?_)
  obtain rfl | n := eq_or_ne i 𝔉.o
  · rw [𝔉.B_o, Matrix.one_apply]; split_ifs <;> simp
  · exact (𝔉.small i n r c).trans (pow_le_one₀ (by positivity) (Nat.cast_inv_le_one p))

theorem lat_mul {j κ a b} (h : κ ∈ lattice (𝔉.b j)) (ha : a ∈ ord 𝔉) (hb : b ∈ ord 𝔉) : a * κ * b ∈ lattice (𝔉.b j) := (mem_lattice 𝔉).2 fun l => by
  rw [mul_assoc, mul_assoc, tr_comm, mul_assoc, ← 𝔉.sum_co (_ * a), Finset.mul_sum, map_sum]
  refine norm_sum_le_of_forall_le_of_nonneg (norm_nonneg _) fun i _ => ?_
  rw [Matrix.mul_smul, tr_smul]
  exact (norm_mul_le_of_le ((mem_ord 𝔉).1 (mul_mem (mul_mem hb (norm_B 𝔉 l).le) ha) i) ((mem_lattice 𝔉).1 h i)).trans (one_mul _).le

theorem eventually_units : ∀ᶠ j in atTop, ∀ k, k ∈ 𝔉.U j ↔ k.1 ∈ (ord 𝔉).units ∧ k.2 ∈ (ord 𝔉).units ∧ k.1.1 * k.2.1 - 1 ∈ lattice (𝔉.b j) := by
  filter_upwards [eventually_all.2 fun i => ((((tendsto_pow_atTop_nhds_zero_of_norm_lt_one (Padic.norm_p_lt_one (p := p))).comp
    (tendsto_id.const_mul_atTop' two_pos)).smul_const (𝔉.co (𝔉.b₀ i))).norm).eventually (ge_mem_nhds (a := 1 / 2) (by simp))] with j hj k
  simp only [Frame.U, ← mem_ord]
  refine ⟨fun ⟨a, b, c⟩ => ?_, fun h => ⟨h.1.1, h.2.1.1, h.2.2⟩⟩
  have s : ‖𝔉.co (1 - (k.1 * k.2).1)‖ ≤ 1 / 2 := by
    obtain ⟨g, e⟩ := c
    rw [← neg_sub, map_neg, norm_neg, Units.val_mul, ← e, map_sum]
    refine norm_sum_le_of_forall_le_of_nonneg (by simp) fun i _ => ?_
    rw [Frame.b, map_smul, map_smul, norm_smul]; exact (mul_le_of_le_one_left (norm_nonneg _) (g i).2).trans (hj i)
  have v : (k.1 * k.2)⁻¹.1 ∈ ord 𝔉 := by
    generalize k.1 * k.2 = u at s
    have := norm_add_le_max (𝔉.co ((1 - u.1) * u⁻¹.1)) (𝔉.co 1)
    rw [← map_add, show (1 - u.1) * u⁻¹.1 + 1 = u⁻¹.1 by rw [sub_mul, u.mul_inv, one_mul, sub_add_cancel]] at this
    exact (le_max_iff.1 this).elim (fun h => show ‖_‖ ≤ 1 by nlinarith [h.trans (co_mul ..), norm_nonneg (𝔉.co u⁻¹.1)]) (·.trans (ord 𝔉).one_mem)
  rw [mul_inv_rev, Units.val_mul] at v
  exact ⟨(ord 𝔉).mem_units_of_val_mem_inv_val_mem a (k.2.mul_inv_cancel_left k.1⁻¹.1 ▸ mul_mem b v),
    (ord 𝔉).mem_units_of_val_mem_inv_val_mem b (k.1.inv_mul_cancel_right k.2⁻¹.1 ▸ mul_mem v a), c⟩

theorem clopen (j) : IsClopen (𝔉.U j) := by
  have key {f : F.Idx N → GG K N → Q2 p} (c : ∀ l, Continuous (f l)) {r : ℝ} (h : r ≠ 0) : IsClopen {k | ∀ l, ‖f l k‖ ≤ r} := by
    simp only [← mem_closedBall_zero_iff, Set.setOf_forall]; exact isClopen_iInter_of_finite fun l => (isClopen_closedBall _ h).preimage (c l)
  have a : Continuous 𝔉.co := 𝔉.co.toLinearMap.continuous_of_finiteDimensional
  have b : Continuous 𝔉.tr := 𝔉.tr.continuous_of_finiteDimensional
  simp only [Frame.U, mem_lattice, Set.setOf_and]
  exact (key (by fun_prop) one_ne_zero).inter ((key (by fun_prop) one_ne_zero).inter (key (by fun_prop) (norm_ne_zero_iff.2 (NeZero.ne _))))

theorem subgroup : ∀ᶠ j in atTop, ∃ U : Subgroup (GG K N), (∀ k, k ∈ U ↔ (k.1, k.2⁻¹) ∈ 𝔉.U j) ∧ IsOpen (𝔉.U j) ∧ IsCompact (𝔉.U j) ∧
    𝔉.U j ⊆ cpt K N ×ˢ cpt K N ∧ ∀ z, (cen N F z, cen N F z) ∈ U := by
  filter_upwards [eventually_units 𝔉] with j h
  have sub : 𝔉.U j ⊆ (ord 𝔉).units ×ˢ (ord 𝔉).units := fun k m => ((h k).1 m).imp_right (·.1)
  have := FiniteDimensional.proper ℚ_[p] (Q2 p)
  have cp := Submonoid.units_isCompact (S := ord 𝔉) (by
    convert 𝔉.co.toContinuousLinearEquiv.toHomeomorph.isCompact_preimage.2 (isCompact_closedBall 0 1); exact Set.ext fun _ => mem_closedBall_zero_iff.symm)
  have d {k} (m : k ∈ ord 𝔉) := (det_near k k fun r c => ⟨entry_le 𝔉 m r c, by simp⟩).1
  have le : ((ord 𝔉).units : Set _) ⊆ cpt K N := fun g m => ⟨entry_le 𝔉 m.1, (d m.1).antisymm (by
    have := mul_le_of_le_one_right (norm_nonneg g.1.det) (d (k := g⁻¹.1) m.2)
    rwa [← norm_mul, ← Matrix.det_mul, g.mul_inv, Matrix.det_one, norm_one] at this)⟩
  have dg {g} (m : g ∈ (ord 𝔉).units) : (g, g⁻¹) ∈ 𝔉.U j := (h _).2 ⟨m, inv_mem m, 0, by simp⟩
  have ce (z) : (cen N F z).1 ∈ ord 𝔉 := by
    rw [show (cen N F z).1 = inclusion F.le ⟨z.1, z.1.2.1⟩ • 1 from Algebra.algebraMap_eq_smul_one (ofUnramifiedQuadraticIntegers F z), ← 𝔉.B_o]
    change ‖_‖ ≤ _; rw [co_smul_B, Pi.norm_single]; exact z.1.2.2
  refine ⟨⟨⟨⟨{k | (k.1, k.2⁻¹) ∈ 𝔉.U j}, fun {x y} a b => ?_⟩, dg (one_mem _)⟩, fun {x} a => ?_⟩, fun _ => .rfl, (clopen 𝔉 j).2,
    (cp.prod cp).of_isClosed_subset (clopen 𝔉 j).1 sub, sub.trans (Set.prod_mono le le), fun z => dg ⟨ce z, ce z⁻¹⟩⟩
  all_goals obtain ⟨a1, a2, a3⟩ := (h (x.1, x.2⁻¹)).1 a
  · obtain ⟨b1, b2, b3⟩ := (h (y.1, y.2⁻¹)).1 b
    refine (h (x.1 * y.1, y.2⁻¹ * x.2⁻¹)).2 ⟨mul_mem a1 b1, mul_mem b2 a2, (mem_lattice 𝔉).2 fun l => (congrArg norm ?_).trans_le
      ((norm_add_le_max _ _).trans (max_le ((mem_lattice 𝔉).1 a3 l) ((mem_lattice 𝔉).1 (lat_mul 𝔉 (a := x.1.1) (b := x.2⁻¹.1) b3 a1.1 a2.1) l)))⟩
    rw [← map_add]; congr 1; simp only [Units.val_mul]; noncomm_ring
  · refine (h (x.1⁻¹, x.2)).2 ⟨inv_mem a1, inv_mem_iff.1 a2, ?_⟩
    convert lat_mul 𝔉 (a := x.1⁻¹.1) (b := -x.2.1) a3 a1.2 (show ‖_‖ ≤ _ by rw [map_neg, norm_neg]; exact a2.2) using 1
    simp only [mul_neg, mul_sub, sub_mul, Units.inv_mul_cancel_left, Units.inv_mul, mul_one, neg_sub, neg_sub_neg]

theorem zeros_pull {ι V : Type} [Fintype ι] [DecidableEq ι] [TopologicalSpace V] {A : Matrix ι ι (Q2 p)} (hA : IsUnit A) {f} {v : V → ι → 𝔈.X}
    (h : (𝔈.disc ι).IsZeros f fun a => 𝔈.lin A (v a)) : (𝔈.disc ι).IsZeros (f · ∘ 𝔈.lin A) v := by
  obtain ⟨B, hB⟩ := hA.exists_left_inv
  have key {S : Type} {l : Filter S} {x : S → ι → 𝔈.X} {y} (t : ∀ i b, Tendsto (fun s => (𝔈.disc ι).T (𝔈.lin A (x s)) i b) l (𝓝 ((𝔈.disc ι).T (𝔈.lin A y) i b))) (i b) :
      Tendsto (fun s => (𝔈.disc ι).T (x s) i b) l (𝓝 ((𝔈.disc ι).T y i b)) := by
    simpa only [← 𝔈.lin_mul, hB, LocalModelAction.lin_one, id] using Disc.tendsto_of_T (Disc.mem_hol (𝔈.isMor_lin B i b)) t
  have c (i b) : Continuous fun a => (𝔈.disc ι).T (v a) i b := continuous_iff_continuousAt.2 fun a => key (fun i b => (h.cont i b).tendsto a) i b
  refine ⟨fun i => ((𝔈.isMor_lin A).mono le_top).comp_mem (h.mem i), h.zero, .of_comp (f := 𝔈.lin A) h.inj, c, fun ρ r => ?_, fun ρ r U a b => ?_⟩
  all_goals obtain ⟨σ, s, le⟩ := (𝔈.isMor_lin A).rad_le r
  · exact (h.proper σ s).of_isClosed_subset (isClosed_le (continuous_pi (c · 1)).norm continuous_const) fun _ => le _
  · exact (h.near σ s (U.map (𝔈.lin A)) (a.mono le) b).imp fun _ t => key (x := id) t
end ThinOrderLinearAlgebra
end ArtinSoluble.L.Vec
