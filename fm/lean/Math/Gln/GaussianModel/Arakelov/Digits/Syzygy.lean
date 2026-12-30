import Gln.GaussianModel.Arakelov.Digits.ThickDiagonalResolution
import Gln.GaussianModel.Arakelov.Digits.DiagonalChains

noncomputable section
namespace Arakelov.Digit
open Finset Filter Matrix RamanujanBound RamanujanBound.Variety
open Fintype (card)
open MvPowerSeries (C monomial)

theorem kernel_map {R R' I : Type} [CommRing R] [CommRing R'] {u : I → ℕ} {V W : I → Type} [∀ i, Fintype (V i)] [∀ i, Fintype (W i)] [CardHasFewDigits u V] (φ : R →+* R')
    {g : ∀ i, Matrix (V i) (W i) R} (hg : Digits₂ u g) {s : ∀ i, _ →ₗ[R] _} (t : Tidy u (s ·)) (e : ∀ i v, s i (v ᵥ* g i) ᵥ* g i = v ᵥ* g i) [CardHasFewDigits u W] :
    Framed u (fun i => ((g i).map φ).vecMulLinear.ker) ∧ ∀ i v, v ᵥ* (g i).map φ = 0 → v ∈ Submodule.span R' ((φ ∘ ·) '' {v | v ᵥ* g i = 0}) := by
  classical
  obtain ⟨H, hH, eq⟩ := t.matrix
  have zero (i) : (1 - g i * H i) * g i = 0 := ext_iff_vecMul.2 (by simp [Matrix.sub_mul, vecMul_sub, ← vecMul_vecMul, eq, e])
  have fix (i v) (z : v ᵥ* (g i).map φ = 0) : v ᵥ* (1 - g i * H i).map φ = v := by simp [Matrix.map_sub, Matrix.map_mul, vecMul_sub, ← vecMul_vecMul, z]
  refine ⟨Framed.top.retract (fun i => ((1 - g i * H i).map φ).vecMulLinear) (fun _ => .id) (.vecMul ((Digits₂.one.sub (hg.mul hH)).map φ)) .id
    (fun i v _ => by simp [← Matrix.map_mul, zero]) fun i v z => ⟨trivial, fix i v z⟩, fun i v z => ?_⟩
  rw [← fix i v z, vecMul_eq_sum]
  exact sum_mem fun p _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, congrFun (zero i) p, rfl⟩)

namespace Setup
variable {k J : Type} [CommRing k] {d l t c N : ℕ} {X : Variety k} [e : Standard X] [base : Base X d] (S : Setup d X) (ω : S.square.ι) {a b g : X.G}

@[irreducible] def shift := (S.exists_shift ω).choose

theorem shift_inl (r) : (S.shift ω).θ (S.inl ω r) = ((S.T ω.1).θ r).map (S.inl ω) := by rw [shift]; exact (S.exists_shift ω).choose_spec.1 r
@[simp] theorem shift_inr (r) : (S.shift ω).θ (S.inr ω r) = C (S.inr ω r) := by rw [shift]; exact (S.exists_shift ω).choose_spec.2 r

def expand₂ (a) : (S.F.V a → S.square.R ω) →ₗ[S.square.R ω] Series d (S.square.R ω) := Fintype.linearCombination _ fun p => (S.shift ω).θ (S.square.π ω (left (S.F.vec a p)))

theorem expand₂_apply (v) : S.expand₂ ω a v = ∑ p, C (v p) * (S.shift ω).θ (S.inl ω (S.π ω.1 (S.F.vec a p))) := by
  simp only [expand₂, Fintype.linearCombination_apply, MvPowerSeries.smul_eq_C_mul, π_left]

theorem expand₂_coords {f} (m : f ∈ (X.prod X).deg (a, b)) : S.expand₂ ω a (fun p => S.inr ω (S.π ω.2 (S.F.coords a f p))) = (S.shift ω).θ (S.square.π ω f) := by
  conv_rhs => rw [← S.F.gather_coords m]
  simp only [expand₂_apply, Frame.gather_eq, map_sum, map_mul, π_left, π_right, shift_inr, mul_comm]

def taylor (α t a) : Matrix (S.F.V a) (Mono d t) (S.R α) := .of fun p => cut t ((S.T α).θ (S.π α (S.F.vec a p)))

theorem cut_expand (α v) : cut t (S.expand α a v) = v ᵥ* S.taylor α t a := by simp [expand, Fintype.linearCombination_apply, vecMul_eq_sum]; rfl

theorem cut_expand₂ (v) : cut t (S.expand₂ ω a v) = v ᵥ* (S.taylor ω.1 t a).map (S.inl ω) := by ext; simp [expand₂_apply, cut, taylor, shift_inl, vecMul, dotProduct]

theorem row_iff {W : Type} [Fintype W] {τ : Matrix (S.F.V a) W (S.R ω.1)} (big : S.Big t a) (ker : ∀ v, v ᵥ* τ = 0 ↔ v ∈ S.row t a ω.1) (s : _ →ₗ[S.R ω.1] _)
    (split : ∀ v, s (v ᵥ* τ) ᵥ* τ = v ᵥ* τ) (v) : v ᵥ* τ.map (S.inl ω) = 0 ↔ cut t (S.expand₂ ω a v) = 0 := by
  classical
  have key {U W : Type} [Fintype W] {f : Matrix (S.F.V a) W (S.R ω.1)} {g : Matrix _ U _} (s : _ →ₗ[S.R ω.1] _) (split : ∀ v, s (v ᵥ* f) ᵥ* f = v ᵥ* f)
      (le : ∀ v, v ᵥ* f = 0 → v ᵥ* g = 0) (z : v ᵥ* f.map (S.inl ω) = 0) : v ᵥ* g.map (S.inl ω) = 0 := by
    obtain ⟨H, rfl⟩ := LinearMap.toMatrixRight'.symm.surjective s
    rw [← show f * H * g = g from ext_iff_vecMul.2 fun v => by simpa [sub_vecMul, sub_eq_zero, Matrix.mul_assoc] using le _ ((sub_vecMul ..).trans (sub_eq_zero.2 (split v)))]
    simp [Matrix.map_mul, ← vecMul_vecMul, z]
  obtain ⟨r, -, inv⟩ := S.exists_jet ω.1 (u := fun _ : Unit => 0) (.const t) (.const a) fun _ => big
  rw [cut_expand₂]
  exact ⟨key s split fun v z => (S.cut_expand ..).symm.trans ((ker v).1 z), key (r ()) (by simp only [← cut_expand, inv, implies_true]) fun v z => (ker v).2 ((S.cut_expand ..).trans z)⟩

variable {S} {T : Fin (l + 1) → ℕ}

variable (S) in
structure Models (c : ℕ) (ω : S.square.ι) (T : Fin (l + 1) → ℕ) (K : ∀ n : ℕ+, Submodule (S.square.R ω) ((Fin l → S.F.V ((n : ℕ) • S.leg c)) → S.square.R ω)) : Prop where
  mem {n : ℕ+} {g b : X.G} {f : _} : S.High c g → S.High c b → S.F.Ker (T · * n) ((n : ℕ) • g) ((n : ℕ) • b) f → S.square.π ω ∘ f ∈ K n
  out : ∃ N : ℕ, ∀ {n : ℕ+} {g b} {f : _ → _}, S.High c g → S.High c b → (∀ z, f z ∈ (X.prod X).deg ((n : ℕ) • g, (n : ℕ) • b)) → S.square.π ω ∘ f ∈ K n →
    S.F.Ker (T · * n) ((n : ℕ) • (g + N • (S.𝒜.s ω.1).deg)) ((n : ℕ) • (b + N • (S.𝒜.s ω.2).deg)) ((S.square.s ω).val ^ (N * n) • f)

theorem High.chart (h : S.High c g) (α) (N : ℕ) : S.High c (g + N • (S.𝒜.s α).deg) := h.add (map_nsmul e.degree .. ▸ nsmul_nonneg (S.𝒜.pos α) _)

theorem square_mul {f} {n : ℕ} (m : f ∈ (X.prod X).deg (n • g, n • b)) (N) :
    (S.square.s ω).val ^ (N * n) * f ∈ (X.prod X).deg (n • (g + N • (S.𝒜.s ω.1).deg), n • (b + N • (S.𝒜.s ω.2).deg)) :=
  mul_deg (a := (N * n) • (S.𝒜.s ω.1).deg) (b := (N * n) • (S.𝒜.s ω.2).deg) ((X.prod X).pow_mem (S.square.s ω).mem _) m

theorem jet_of_thick {f} (m : f ∈ (X.prod X).deg (a, b)) (h : S.square.π ω f ∈ (S.shift ω).thick ((diagonal X).map (S.square.π ω)) t) (γ : Mono d t) :
    ∃ N : ℕ, S.π ω.1 (S.𝒜.s ω.2).val ^ N * cut t (S.jet ω.1 f) γ = 0 := by
  refine GaussianVarieties.Jets.exists_pow_mem (k := k) (J := ⊥) fun L _ _ p unit _ => ?_
  obtain ⟨q, hq⟩ := (S.𝒜.chart ω.2).desc L (p.comp (S.π ω.1)) unit
  choose w unit eq using hq
  simp only [AlgHom.comp_apply] at eq
  obtain ⟨φ, l, r⟩ : ∃ φ : S.square.R ω →+* L, (∀ r, φ (S.inl ω r) = p r) ∧ ∀ r, φ (S.inr ω r) = q r :=
    ⟨(Algebra.TensorProduct.productMap p q).toRingHom, Algebra.TensorProduct.productMap_left_apply p q, Algebra.TensorProduct.productMap_right_apply p q⟩
  have le : (diagonal X).map (S.square.π ω) ≤ RingHom.ker φ := Ideal.map_le_iff_le_comap.2 (diagonal_le fun g a ha b hb => by
    simp only [Ideal.mem_comap, RingHom.mem_ker, map_sub, map_mul, π_left, π_right, l, r, eq g a ha, eq g b hb]; ring)
  refine .trans ?_ (mul_eq_zero_of_right (w b) (le (Ideal.Quotient.eq_zero_iff_mem.1 (mem_high.1 h γ.1 γ.2)) : φ (cut t ((S.shift ω).θ (S.square.π ω f)) γ) = 0))
  refine pair_deg_induction m (fun x _ y hy => ?_) fun _ _ a b => by simp only [map_add, Pi.add_apply, mul_add, a, b]
  simp only [map_mul, π_left, π_right]; simp [cut, shift_inl, l, r, eq b y hy, mul_left_comm]

theorem Ample.first (h : S.Ample t c) {T : Fin 1 → ℕ} (le : T 0 ≤ t) (res : ∀ K : Submodule (S.square.R ω) (Unit → S.square.R ω), Resolved (fun n : ℕ+ => n) N fun _ => K) :
    ∃ K, S.Models c ω T K ∧ Resolved (fun n : ℕ+ => n) N K := by
  let J := (diagonal X).map (S.square.π ω)
  have minor {g a b} (p : a ∈ X.deg g) (q : b ∈ X.deg g) : S.inl ω (S.π _ a) * S.inr ω (S.π _ b) - S.inl ω (S.π _ b) * S.inr ω (S.π _ a) ∈ J := by
    simpa only [map_sub, map_mul, π_left, π_right] using Ideal.mem_map_of_mem (S.square.π ω) (minor_mem p q)
  have big := h.large high_leg t.zero_le
  obtain ⟨b, hb, ub, H⟩ := S.large.frac ω.1 _ big
  choose a ha eq using H
  obtain ⟨b', hb', ub'⟩ := S.𝒜.unit ω.2 _ big.nonneg
  obtain ⟨v, ev⟩ := ub.exists_left_inv; obtain ⟨v', ev'⟩ := (ub'.map (S.inr ω)).mul (ub.map (S.inl ω)) |>.exists_left_inv
  refine ⟨_, ?_, (S.shift ω).resolved_thick J (res _) (b := S.inr ω (S.π _ b)) (c := v' * S.inl ω (S.π _ b')) (ζ := fun j => S.inr ω (S.π _ (a j)) - S.inr ω (S.π _ b) * S.inl ω ((S.T _).z j))
    (by convert J.mul_mem_left v' (minor hb' hb) using 1; linear_combination ev') (S.shift_inr ..) (fun j => ⟨(J.unit_mul_mem_iff_mem (ub.map (S.inl ω))).1 (by
      convert minor hb (ha j) using 1; rw [eq, map_mul]; ring), by simp [shift_inl, Taylor.θ_z]; ring⟩) (.times (T 0))⟩
  obtain ⟨B, cancel⟩ := (eventually_all.2 fun α => eventually_all.2 fun β => eventually_cancel (S.π β (S.𝒜.s α).val)).exists
  refine ⟨fun _ _ k => Shift.pow_le_thick _ _ _ (Ideal.map_pow (S.square.π ω) .. ▸ Ideal.mem_map_of_mem _ ((Frame.link_iff (k.1 _)).1 (k.2 default))), T 0 + B,
    fun {n g b f} hg hb m mem => ⟨fun z => square_mul ω (m z) _, Unique.forall_iff.2 ((Frame.link_iff (square_mul ω (m _) _)).2 ?_)⟩⟩
  refine (Big.mem_iff ((h.large (hg.chart _ _) le).smul n) ((h.large (hb.chart _ _) le).smul n) (square_mul ω (m _) _)).2 fun δ => ?_
  have scal {α r f t} : S.jet α (right r * f) ∈ high t ↔ ∀ γ, S.π α r * cut t (S.jet α f) γ = 0 := by simp [mem_high, cut]
  obtain ⟨j, pow⟩ := (Big.exists_pow (α := ω.1) ((h.large hg le).smul n) (mul_deg (right_deg (X.pow_mem (S.𝒜.s ω.2).mem B)) (m default) (zero_add _) rfl)
    (scal.2 fun γ => have ⟨_, e⟩ := jet_of_thick ω (m _) mem γ; map_pow (S.π _) .. ▸ cancel _ _ _ _ e)).exists
  rw [← map_pow] at pow
  have near := (scal (r := (S.𝒜.s ω.1).val ^ B)).2 fun γ => map_pow (S.π δ) .. ▸ cancel ω.1 δ j _ (map_pow (S.π δ) .. ▸ scal.1 (S.jet_high δ pow) γ)
  obtain ⟨r, e⟩ := Nat.exists_eq_add_of_le (Nat.le_mul_of_pos_right B n.pos)
  rw [← cut_eq_zero, square_s, mul_pow, mul_assoc, map_mul, map_pow, jet_left, add_mul, ← cut_mul ((S.T δ).cut_binomial le_self_add _), cut_eq_zero, Nat.add_sub_cancel_left, e]
  exact Ideal.mem_of_dvd _ ⟨C (S.π δ (S.𝒜.s ω.1).val) ^ r * (S.T δ).binomial (T 0 * n + (B + r)) (T 0 * n) (S.π δ (S.𝒜.s ω.1).val) * C (S.π δ (S.𝒜.s ω.2).val) ^ (T 0 * n + r),
    by simp; ring⟩ near

omit e base in
theorem _root_.Arakelov.Digit.Frame.eq_of_coords (F : Frame X d) {f f'} (p : f ∈ (X.prod X).deg (a, b)) (q : f' ∈ (X.prod X).deg (a, b)) (h : ∀ p, F.coords a f p = F.coords a f' p) : f = f' := by
  rw [← F.gather_coords p, funext h, F.gather_coords q]

theorem digits_of_coords {n : J → ℕ+} {V : J → Type} {f : ∀ j, V j → (X.prod X).A} {b : J → X.G} (m : ∀ j z, f j z ∈ (X.prod X).deg ((n j : ℕ) • a, b j))
    (h : Digits₁ (n ·) fun j (z : V j × S.F.V ((n j : ℕ) • a)) => S.F.coords _ (f j z.1) z.2) : Digits₁ (n ·) f := .of fun φ z => by
  have := S.F.gather_digits (u := (n <| φ ·)) (.smul .refl a) (v := fun j => S.F.coords ((n (φ j) : ℕ) • a) (f (φ j) (z j)))
    (.of fun ψ q => (h.seq (φ <| ψ ·) fun j => (z (ψ j), q j) :))
  exact this.congr fun j => S.F.gather_coords (m (φ j) (z j))

namespace Ample
variable (h : S.Ample t c) (le : ∀ j, T j ≤ t)
include h le

theorem ker_iff' (hg : S.Big t g) (hb : S.High c b) {n : ℕ+} {f : _ → _} (m : ∀ z, f z ∈ (X.prod X).deg ((n : ℕ) • g, (n : ℕ) • b)) :
    S.F.Ker (T · * n) ((n : ℕ) • g) ((n : ℕ) • b) f ↔ (fun z => second (S.F.cov _ z.2) (f (z.1 ∘ Fin.rev))) ∈ Digit.sec (S.towers b c (T ∘ Fin.rev) n) ((n : ℕ) • g) :=
  Frame.ker_flip.symm.trans (h.ker_iff (T := T ∘ Fin.rev) (fun _ => le _) hb hg fun _ => turn_deg (m _))

theorem left_mul (hg : S.Big t g) (ha : S.Big t a) (hb : S.High c b) {n : ℕ+} {f : (Fin l → S.F.V ((n : ℕ) • S.leg c)) → _} {r}
    (ker : S.F.Ker (T · * n) ((n : ℕ) • g) ((n : ℕ) • b) f) (m : r ∈ X.deg ((n : ℕ) • (a - g))) : S.F.Ker (T · * n) ((n : ℕ) • a) ((n : ℕ) • b) (f · * left r) :=
  (h.ker_iff' le ha hb fun z => mul_deg (ker.1 z) (left_deg m)).2 (by convert smul_mem_sec (l := (n : ℕ) • a) ((h.ker_iff' le hg hb ker.1).1 ker) m using 1; ext; simp [mul_comm r])

theorem lower (hb : S.High c b) {n : J → ℕ+} {m : ℕ} {f : ∀ j, (Fin l → S.F.V ((n j : ℕ) • S.leg c)) → (X.prod X).A} (hf : Digits₁ (n ·) f)
    (ker : ∀ j, S.F.Ker (T · * n j) ((n j : ℕ) • (c • S.x.deg + (card S.σ + m + 1) • S.x.deg)) ((n j : ℕ) • b) (f j)) :
    ∃ y : S.σ → ∀ j, (Fin l → S.F.V ((n j : ℕ) • S.leg c)) → (X.prod X).A, (∀ s, Digits₁ (n ·) (y s) ∧
      ∀ j, S.F.Ker (T · * n j) ((n j : ℕ) • (c • S.x.deg + (card S.σ + m) • S.x.deg)) ((n j : ℕ) • b) (y s j)) ∧
      ∀ j z, f j z = ∑ s, y s j z * left ((Koszul.sign s univ : X.A) * S.x.val s ^ (n j : ℕ)) := by
  have big (m : ℕ) : S.Big t (c • S.x.deg + m • S.x.deg) := by convert h.big.add S (card S.σ + m) using 1; module
  obtain ⟨v, hv, eq⟩ := (h.positive (T := T ∘ Fin.rev) (fun _ => le _) hb).lower (n := n) (m := card S.σ + m)
    (v := fun j z => second (S.F.cov _ z.2) (f j (z.1 ∘ Fin.rev))) le_self_add
    (.of fun φ z => (S.F.coords_digits (u := (n <| φ ·)) (z · |>.2) (.smul .refl b) ((hf.seq φ fun j => (z j).1 ∘ Fin.rev).map (turn (X := X))) :))
    fun j => (h.ker_iff' le (big _) hb (ker j).1).1 (ker j)
  choose y ker' co using fun s j => (h.sec (T := T ∘ Fin.rev) (fun _ => le _) hb (big _)).1 ((hv s).2 j)
  refine ⟨fun s j z => turn (y s j (z ∘ Fin.rev)), fun s => ⟨.of fun φ z => ?_, fun j => by simpa only [Function.comp_def, Fin.rev_rev] using (ker' s j).flip⟩, fun j z => ?_⟩
  · exact ((S.digits_of_coords (ker' s · |>.1) ((congrArg _ (funext (co s))).mpr (hv s).1)).seq φ fun j => z j ∘ Fin.rev).map (turn (X := X))
  refine S.F.eq_of_coords (turn_deg ((ker j).1 z)) (turn_deg (sum_mem fun s _ => mul_deg (turn_deg ((ker' s j).1 _))
    (left_deg (X.mul_mem (SetLike.intCast_mem_graded X.deg _) (X.pow_mem (S.x.mem s) (n j)) (zero_add _))))) (fun q => ?_) |> Function.Involutive.injective fun _ => turn_turn
  refine .trans (by simp [Function.comp_def]; rfl) ((eq j (z ∘ Fin.rev, q)).trans ?_)
  rw [Frame.coords, map_sum, map_sum]
  exact sum_congr rfl fun s _ => by rw [map_mul turn, turn_turn, turn_left, eval_right, mul_comm, ← co]; rfl

theorem reach {K} (model : S.Models c ω T K) {s} (ls : s ≤ t) {n : J → ℕ+} {y} (hy : Digits₁ (n ·) y) (mem : ∀ j, y j ∈ K (n j)) {r : J → Series d _} (hr : Admits (n ·) r) :
    ∃ v : ∀ j, (Fin l → S.F.V ((n j : ℕ) • S.leg c)) × S.F.V ((n j : ℕ) • S.leg c) → S.square.R ω,
      Digits₁ (n ·) v ∧ ∀ j, v j ∈ Submodule.span (S.square.R ω) ((S.inr ω ∘ ·) '' S.towers (S.leg c) c T (n j) ω.2) ∧
      ∀ z, cut (s * n j) (S.expand₂ ω _ (v j ⟨z, ·⟩)) = cut _ (r j * (S.shift ω).θ (y j z)) := by
  obtain ⟨N, out⟩ := model.out
  obtain ⟨m, high, w, unit, f, hf, spec⟩ := ((eventually_le S.pos (c • S.x.deg + card S.σ • S.x.deg - N • (S.𝒜.s ω.1).deg - S.leg c) 0).and
    ((S.square.chart ω).eventually_lift (digits₁_iff.1 hy) (.smul .refl (c • S.x.deg + card S.σ • S.x.deg - N • (S.𝒜.s ω.1).deg, S.leg c)))).exists
  obtain ⟨b, hb, w, hw, f, hf, ker, rfl⟩ : ∃ b, S.High c b ∧ ∃ w : J → S.square.R ω, Digits (n ·) w ∧ ∃ f : ∀ j, _ → _, Digits₁ (n ·) f ∧
      (∀ j, S.F.Ker (T · * n j) ((n j : ℕ) • (c • S.x.deg + (card S.σ + m) • S.x.deg)) ((n j : ℕ) • b) (f j)) ∧ (fun j z => w j * S.square.π ω (f j z)) = y := by
    obtain ⟨v, hv, inv⟩ := ((Units.power (S.square.chart ω).unit (.times N)).mul unit).inv
    have hb := (high_leg (S := S) (c := c)).add (S.nonneg m)
    rw [sub_add_eq_add_sub] at high
    refine ⟨_, hb.chart ω.2 N, v, hv, _, ((digits₁_iff (f := fun j z => f ⟨j, z⟩)).2 hf).smul (.power (S.square.s ω).val (.times N)), fun j => ?_, funext₂ fun j z => ?_⟩
    · convert out (f := (f ⟨j, ·⟩)) high hb (fun z => by simpa only [← smul_add (n j : ℕ)] using! (spec ⟨j, z⟩).1)
        (by convert (K _).smul_mem (w j) (mem j) using 1; exact funext fun z => (spec ⟨j, z⟩).2) using 2
      module
    · rw [Pi.smul_apply, smul_eq_mul, map_mul, map_pow, (spec _).2]; linear_combination y j z * inv j
  simp only [map_mul (S.shift ω).θ, ← mul_assoc]
  replace hr := hr.mul ((S.shift ω).digits hw)
  obtain ⟨r, eq⟩ : ∃ r' : J → _, ∀ j, r j * (S.shift ω).θ (w j) = r' j := ⟨_, fun _ => rfl⟩
  simp only [eq] at hr ⊢
  clear * - h le ls hb hf ker hr
  induction m generalizing f r with
  | zero =>
    obtain ⟨σ, tidy, inv⟩ := S.exists_jet ω.1 (u := (n ·)) (.times s) (.smul .refl _) fun j => (h.big.mono le_rfl ls (by rw [sub_self, map_zero])).smul (n j)
    obtain ⟨H, hH, eq⟩ := tidy.matrix
    have := cardHasFewDigits_monomials_of_short (d := d) (u := (n ·)) (.times s)
    have up (j p) := h.left_mul le (by convert h.big.add S (2 * card S.σ) using 1; module) (h.large high_leg le_rfl) hb (ker j)
      (r := S.F.vec ((n j : ℕ) • (-(card S.σ • S.x.deg) + c • S.x.deg)) p) (by convert S.F.vec_mem _ p using 2; module)
    refine ⟨fun j => cut _ (r j) ᵥ* (H j).map (S.inl ω) ᵥ* .of fun p z => S.inr ω (S.π _ (S.F.coords _ (f j z.1 * left (S.F.vec _ p)) z.2)),
      .vecMul (.vecMul (.of fun φ γ => (hr.comp φ).cut (.times s) γ) (hH.map _)) (.of fun φ p z =>
        ((S.F.coords_digits _ (.smul .refl _) ((hf.seq ..).mul ((S.F.vec_digits p (.smul .refl _)).map left))).map (S.π _)).map (S.inr ω)), fun j => ⟨?_, fun z => ?_⟩⟩
    · beta_reduce; rw [vecMul_eq_sum]
      exact sum_mem fun p _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, (mem_sec.1 ((h.sec le high_leg (h.large hb le_rfl)).2 ⟨_, up j p, rfl⟩)).2 ω.2, rfl⟩)
    refine .trans (congrArg (cut _) ?_) (cut_mul (f := S.expand₂ ω _ (cut _ (r j) ᵥ* (H j).map (S.inl ω))) ?_ _)
    · refine (congrArg (S.expand₂ ω _) (vecMul_eq_sum _ (.of fun p q => S.inr ω (S.π _ (S.F.coords _ (f j z * left (S.F.vec _ p)) q))))).trans ?_
      rw [map_sum, expand₂_apply, sum_mul]
      exact sum_congr rfl fun p _ => (map_smul ..).trans ((congrArg _ (S.expand₂_coords ω ((up j p).1 z))).trans (by
        rw [MvPowerSeries.smul_eq_C_mul, map_mul, map_mul, π_left]; ring))
    · rw [cut_expand₂, vecMul_vecMul, ← Matrix.map_mul, show H j * S.taylor ω.1 (s * n j) ((n j : ℕ) • (-(card S.σ • S.x.deg) + c • S.x.deg)) = 1
        from ext_iff_vecMul.2 fun y => by rw [← vecMul_vecMul, ← cut_expand, eq, inv, vecMul_one]]; simp
  | succ m ih =>
    obtain ⟨y, hy, eq⟩ := h.lower le hb hf ker
    choose v hv mem spec using fun i => ih _ (hy i).1 (hy i).2 _ (hr.mul ((S.shift ω).digits ((((Digits.const (Koszul.sign i univ : X.A)).mul (.power (S.x.val i) .refl)).map left).map (S.square.π ω))))
    refine ⟨fun j z => ∑ i, v i j z, .of fun _ _ => .finset_sum fun i _ => (hv i).seq .., fun j => ?_⟩
    simp only [← sum_fn]
    exact ⟨sum_mem fun i _ => mem i j, fun z => by simp only [eq, map_sum, mul_sum, spec]; exact sum_congr rfl fun _ _ => congrArg _ (by simp only [map_mul]; ring)⟩

theorem step {K} (model : S.Models c ω T K) (res : Resolved (fun n : ℕ+ => n) N K) {s} (ls : s ≤ t) 
    {L : ∀ n : ℕ+, Submodule (S.square.R ω) ((Fin l → S.F.V ((n : ℕ) • S.leg c)) × S.F.V ((n : ℕ) • S.leg c) → S.square.R ω)} (framed : Framed (fun n : ℕ+ => n) L)
    (eq : ∀ n, L n = .span (S.square.R ω) ((S.inr ω ∘ ·) '' S.towers (S.leg c) c T n ω.2)) :
    Resolved (fun n : ℕ+ => n) (N - 1) fun n => L n ⊓ (each _ (cut (s * n) ∘ₗ S.expand₂ ω _)).ker := by
  have := cardHasFewDigits_monomials_of_short (d := d) (u := fun n : ℕ+ => n) (.times s)
  refine (res.jets (S.shift ω) (.times s)).inf framed (.each _ ?_) (fun n => ?_) fun J n w hw mem => ?_
  · convert Tidy.vecMul (((S.tidy_expand ω.1 (u := fun n : ℕ+ => n) (.times s) (.smul .refl (S.leg c))).rows .one).map (S.inl ω)) using 3
    exact (S.cut_expand₂ ..).trans (by congr; ext; simp [cut_expand, vecMul, dotProduct, Matrix.one_apply])
  · obtain ⟨r, g, maps, -, range⟩ := ((h.positive le high_leg).1.eventually_range (.smul .refl (S.leg c))).exists
    rw [eq, ← range]
    refine (Submodule.span_le (p := ((S.shift ω).jets _ (K n)).comap (each _ (cut (s * n) ∘ₗ S.expand₂ ω _)))).2 ?_
    rintro _ ⟨_, ⟨v, rfl⟩, rfl⟩
    refine (congrArg (· ∈ _) ((funext ((S.inr ω).map_vecMul _ v)).trans (vecMul_eq_sum ..))).mpr (sum_mem fun p _ => Submodule.smul_mem _ _ fun γ => ?_)
    have hb := (high_leg (S := S) (c := c)).add (S.nonneg r)
    obtain ⟨f, ker, co⟩ := (h.sec le high_leg (h.large hb le_rfl) (v := g n p)).1
      (mem_sec.2 ⟨smul_add (n : ℕ) (S.leg c) _ ▸ maps.2 n p, fun α => range n ▸ ⟨Pi.single p 1, single_one_vecMul ..⟩⟩)
    convert (K n).smul_mem (MvPowerSeries.coeff γ.1 1) (model.mem high_leg hb ker) using 1
    refine funext fun z => ((S.shift ω).twist_cut (fun z => S.expand₂ ω _ fun q => S.inr ω (S.π _ (g n p (z, q)))) γ z).trans ?_
    rw [← co, S.expand₂_coords ω (ker.1 z), Shift.σ_θ]; simp [MvPowerSeries.coeff_C, MvPowerSeries.coeff_one]
  obtain ⟨v, hv, p⟩ := h.reach ω le model ls ((S.shift ω).digits_twist (.times s) hw) (fun j => mem j.1 j.2) ((S.shift ω).σ_digits (.monomial (.const 1) (·.2.1)))
  refine ⟨fun j z => ∑ γ, v ⟨j, γ⟩ z, .of fun φ z => .univ_sum (hv.seq (fun j : Σ j, Mono d (s * n (φ j)) => ⟨φ j.1, j.2⟩) (z ·.1)) (this.1.comp _), fun j => ⟨?_, funext fun q =>
    congrFun (?_ : cut _ (S.expand₂ ω ((n j : ℕ) • S.leg c) fun u => ∑ γ, v ⟨j, γ⟩ (q.1, u)) = (w j ⟨q.1, ·⟩)) q.2⟩⟩
  · simp only [← sum_fn, eq]; exact sum_mem fun γ _ => (p ⟨j, γ⟩).1
  simp only [← sum_fn, map_sum, fun γ => (p ⟨j, γ⟩).2 q.1]
  refine .trans ?_ (funext fun γ => congrFun ((S.shift ω).untwist_twist (w j)) (q.1, γ) : cut _ ((S.shift ω).σ (poly ((S.shift ω).twist (w j) · q.1))) = _)
  simp only [poly_apply, map_sum]
  exact sum_congr rfl fun γ _ => congrArg _ (by simp [MvPowerSeries.monomial_eq', mul_comm])

end Ample
end Setup
end Arakelov.Digit
