import Gln.GaussianModel.AllRanks.Growth.ModelInvariants
import Gln.GaussianModel.AllRanks.Growth.ProductKernel
import Gln.GaussianModel.AllRanks.Heights.Pencil.Defs

noncomputable section

namespace Grand.Growth

open GaussianFoundations GaussianFoundations.Galois Maass Lin.Sub Filter Topology Finset

variable {k Ω L : Lin} [Tensor k] [Tensor Ω] [Complete Ω] [World L] {B Λ I ι P : Type} [Fintype I] [Finite ι] {ε w h a H : ℝ} {V : L.Div}

def IsNeutral (j : SitedFieldEmbedding k L) : Prop := ∀ ⦃ι : Type⦄ [Finite ι] (X : k.Sub ι), Neutral (j X)

theorem abs_rk_sub_le_distAt (p : PosDiv V) (X Y : L.Sub ι) : |rk X - rk Y| ≤ distAt V X Y := by
  simpa only [distAt_eq p, Spec.rk_eq] using abs_rk_sub_le (red V X) (red V Y)

theorem Uses.hasSize_input {s : Finset (B × Λ)} {Q : Layout B Λ} (u : Uses s w Q) {T : B → Λ → L.Sub Unit} (z : 0 ≤ H)
    (b : ∀ x ∈ s, HasSize (T x.1 x.2) H 0) (g) : HasSize (Q.input T g) (w * H) 0 :=
  ((HasSize.pi fun x => (hasSize_perm _).2 (b _ (u.mem x))).reindex _).mono (u.sum_le z fun _ => le_rfl) (by simp)

namespace Approx

variable {Y : Rule k B Λ ι} (A : Approx Y ε w) (j : SitedFieldEmbedding k L) {T T' : B → Λ → L.Sub Unit}

def loss (V : L.Div) (T : B → Λ → L.Sub Unit) : ℝ := atFresh A.frame (A.kernels T) fun Z => ∑ b, (red V).loss Z (j (A.coeffs b))

theorem eventually_loss (p : PosDiv V) (T) : ∀ᶠ g in fresh A.Frames, ∑ b, (red V).loss (A.input T g) (j (A.coeffs b)) = A.loss j V T := by
  obtain ⟨S, c, o⟩ := exists_on_family fun b => j (A.coeffs b)
  refine eventually_atFresh (Φ := fun Z => ∑ b, (red V).loss Z (j (A.coeffs b))) _ _ c fun π f Z => sum_congr rfl fun b _ => ?_
  conv_lhs => rw [← On.fixed (o b) f]
  simp only [loss_red_eq p, distAt_perm, Emb.dist_eq]

theorem loss_nonneg (p : PosDiv V) (T) : 0 ≤ A.loss j V T :=
  let ⟨_, e⟩ := (A.eventually_loss j p T).exists; e ▸ sum_nonneg fun _ _ => Spec.loss_nonneg ..

theorem dist_input_le (p : PosDiv V) (z : 0 ≤ h) (d : ∀ x ∈ Y.labels, distAt V (T x.1 x.2) (T' x.1 x.2) ≤ h) (g) :
    dist (red V (A.input T g)) (red V (A.input T' g)) ≤ w * h := by
  simpa only [Layout.input, spread, map_directSumSub, dist_directSum₂, ← distAt_eq p, distAt_perm] using A.uses.sum_le z fun x => d _ (A.uses.mem x)

theorem test_add_loss_le (p : PosDiv V) (z : 0 ≤ h) (d : ∀ x ∈ Y.labels, distAt V (T x.1 x.2) (T' x.1 x.2) ≤ h) :
    |A.test j T + A.loss j V T - (A.test j T' + A.loss j V T')| ≤ 2 * (w * h) := by
  obtain ⟨g, ⟨a, b⟩, c, e⟩ := (((A.eventually_test j T).and (A.eventually_loss j p T)).and ((A.eventually_test j T').and (A.eventually_loss j p T'))).exists
  have key (b) := abs_le.1 <| (GaussianFoundations.abs_rk_sub_le _ _).trans <| 
    (dist_inf_inf _ (red V (j (A.coeffs b))) _ (red V (j (A.coeffs b)))).trans (add_le_add (A.dist_input_le p z d g) (dist_self _).le)
  rw [← a, ← b, ← c, ← e, abs_le]
  simp only [Spec.loss, Fintype.sum_bool]
  constructor <;> linarith [key true, key false]

theorem sum_loss_le {J : Type*} {s : Finset J} {V : J → L.Div} (p : ∀ c ∈ s, PosDiv (V c)) (d : (s : Set J).Pairwise fun b c => V b ⊓ V c = 0) (z : 0 ≤ H)
    (b : ∀ x ∈ Y.labels, HasSize (T x.1 x.2) H 0) (n : IsNeutral j) : ∑ c ∈ s, ddeg (V c) * A.loss j (V c) T ≤ 2 * (w * H) := by
  obtain ⟨g, e⟩ := (s.eventually_all.2 fun c m => A.eventually_loss j (p c m) T).exists
  have ⟨x, l⟩ := hasSize_zero.1 (A.uses.hasSize_input z b g)
  have key (b) := Grand.sum_loss_le (fun c m => (p c m).nonneg) d x (n (A.coeffs b)).1
  rw [sum_congr rfl fun c m => by rw [← e c m, Fintype.sum_bool, mul_add], sum_add_distrib]
  linarith [key true, key false, (n (A.coeffs true)).2, (n (A.coeffs false)).2]

variable {j} (n : IsNeutral j)
include n

theorem loss_le (p : PosDiv V) (z : 0 ≤ H) (b : ∀ x ∈ Y.labels, HasSize (T x.1 x.2) H 0) (pos : 0 < a) (deep : 2 * (w * H) / a ≤ ddeg V) : A.loss j V T ≤ a := by
  have := A.sum_loss_le j (s := {()}) (V := fun _ => V) (fun _ _ => p) (by simp) z b n
  rw [sum_singleton] at this
  exact le_of_mul_le_mul_left (this.trans ((div_le_iff₀ pos).1 deep)) p.pos

theorem loss_neutral (p : PosDiv V) (h : ∀ b l, Neutral (T b l)) : A.loss j V T = 0 := by
  have := A.sum_loss_le j (s := {()}) (V := fun _ => V) (fun _ _ => p) (by simp) le_rfl (fun x _ => .of_neutral (h x.1 x.2)) n
  rw [sum_singleton] at this
  exact le_antisymm (by nlinarith [p.pos]) (A.loss_nonneg j p T)

theorem distAt_le (p : PosDiv V) (z : 0 ≤ h) (d : ∀ x ∈ Y.labels, distAt V (T x.1 x.2) (T' x.1 x.2) ≤ h) :
    distAt V (Y.val j T) (Y.val j T') ≤ 2 * ε + w * h + A.loss j V T + A.loss j V T' := by
  obtain ⟨g, ⟨a, b⟩, c, e⟩ := (((A.eventually_gap j T (Y.val j T)).and (A.eventually_loss j p T)).and
    ((A.eventually_gap j T' (Y.val j T')).and (A.eventually_loss j p T'))).exists
  have t := (abs_le.1 (abs_distAt_sub_le p (Y.val j T) (Y.val j T') (A.eval j T g) (A.eval j T' g))).2
  rw [a, c, distAt_eq p (A.eval ..), Formula.eval, Formula.eval] at t
  simp only [coeffs, Fintype.sum_bool, ite_true, Bool.false_eq_true, ite_false, Hom.map_map, Hom.map_comap] at b e
  linarith [(red V).dist_relImage_le (j A.rel) (A.input T g) (A.input T' g), A.dist_input_le p z d g, A.gap_le j T, A.gap_le j T',
    relLoss_red_le (n A.rel) V (A.input T g), relLoss_red_le (n A.rel) V (A.input T' g)]

include A in
theorem hasSize (z : 0 ≤ H) (b : ∀ x ∈ Y.labels, HasSize (T x.1 x.2) H 0) : HasSize (Y.val j T) (w * H) ε := by
  obtain ⟨g, a⟩ := (A.eventually_gap j T (Y.val j T)).exists
  simpa using ((HasSize.of_neutral (n A.rel)).relImage (A.uses.hasSize_input z b g)).move ((dist_comm ..).trans_le (a.trans_le (A.gap_le j T)))

end Approx

variable {Y : Rule k B Λ Unit} {ρ : ℝ}

def Factors.kernel (F : Factors I Y.sites) (j : SitedFieldEmbedding k Ω) (T : I → B → Λ → Ω.Sub Unit) : Ω.Sub Unit := F.join fun i => Y.val j (T i)

variable (Y ρ) in
structure Counter where
  (δ width slack : ℝ)
  approx : Approx Y δ width
  least : Bool → ℝ
  δ_pos : 0 < δ
  width_pos : 0 < width
  ρ_pos : 0 < ρ
  ρ_le : ρ ≤ 2
  corank : 1 - (least true - least false + rk (approx.rel.comap .inr)) + (2 * slack + 40) * δ ≤ ρ

namespace Counter

variable (𝒞 : Counter Y ρ) (j : SitedFieldEmbedding k Ω) {T T' : B → Λ → Ω.Sub Unit}

def depth : ℝ := 𝒞.δ / 𝒞.width

theorem depth_pos : 0 < 𝒞.depth := div_pos 𝒞.δ_pos 𝒞.width_pos

@[simp] theorem mul_depth : 𝒞.width * 𝒞.depth = 𝒞.δ := mul_div_cancel₀ _ 𝒞.width_pos.ne'

def Low (T : B → Λ → Ω.Sub Unit) : Prop := ∀ b, 𝒞.least b - 𝒞.δ ≤ solCount 𝒞.approx.frame (j (𝒞.approx.coeffs b)) (𝒞.approx.kernels T)

structure Regular (a : ℝ) (T : B → Λ → Ω.Sub Unit) : Prop where
  low : 𝒞.Low j T
  le : 𝒞.approx.test j T ≤ 𝒞.least true + 𝒞.least false + a * 𝒞.δ

variable {𝒞 j}

omit [Complete Ω] in
theorem Low.le_test (l : 𝒞.Low j T) : 𝒞.least true + 𝒞.least false - 2 * 𝒞.δ ≤ 𝒞.approx.test j T := by
  rw [Approx.test, Fintype.sum_bool]; linarith [l true, l false]

omit [Complete Ω] in
theorem Regular.mono {b} (r : 𝒞.Regular j a T) (l : a ≤ b) : 𝒞.Regular j b T := ⟨r.low, r.le.trans (by have := 𝒞.δ_pos; gcongr)⟩

theorem Regular.corank (r : 𝒞.Regular j a T) (l : a ≤ 𝒞.slack) : 1 - rk (Y.val j T) + (a + 37) * 𝒞.δ ≤ ρ := by
  have b := (abs_le.1 (𝒞.approx.abs_rk_sub_le j T)).1
  have c : 𝒞.least true - 𝒞.δ ≤ 𝒞.approx.domain.value j T := r.low true
  rw [Formula.rank] at b
  nlinarith [r.le, 𝒞.approx.test_eq j T, 𝒞.corank, 𝒞.δ_pos]

theorem Regular.corank' (r : 𝒞.Regular j a T) (l : a ≤ 𝒞.slack) : 1 - rk (Y.val j T) + 35 * 𝒞.δ ≤ ρ := by
  linarith [r.corank l, r.le, r.low.le_test]

omit [Complete Ω] in
theorem Regular.close (r : 𝒞.Regular j a T) (c : Close Y.labels 𝒞.depth T T') (low : 𝒞.Low j T') : 𝒞.Regular j (a + 2) T' :=
  ⟨low, by linarith [r.le, 𝒞.approx.test_le_of_close j c.symm 𝒞.depth_pos.le, 𝒞.mul_depth]⟩

omit [Complete Ω] in
theorem Low.congr (l : 𝒞.Low j T) (c : Close Y.labels 0 T T') : 𝒞.Low j T' := fun b => (l b).trans (by simpa using c.solCount_le le_rfl 𝒞.approx.uses _)

omit [Complete Ω] in
theorem Regular.congr (r : 𝒞.Regular j a T) (c : Close Y.labels 0 T T') : 𝒞.Regular j a T' :=
  ⟨r.low.congr c, by linarith [r.le, 𝒞.approx.test_le_of_close j c.symm le_rfl]⟩

end Counter

theorem Factors.kernel_congr (F : Factors I Y.sites) (j : SitedFieldEmbedding k Ω) {T T' : I → _} (c : ∀ i, Close Y.labels 0 (T i) (T' i)) : F.kernel j T = F.kernel j T' :=
  congrArg F.join (funext fun i => Y.val_of_close j (c i))

namespace Factors

variable (F : Factors I Y.sites) {𝒞 : Counter Y ρ} {j : SitedFieldEmbedding k Ω} {T T' : I → B → Λ → Ω.Sub Unit} (r : ∀ i, 𝒞.Regular j a (T i)) (l : a ≤ 𝒞.slack)
include r l

theorem corank_kernel [Nonempty I] : 1 - rk (F.kernel j T) ≤ 2 * unit I ρ := by
  refine (F.corank_le (ρ := ρ) (fun _ => Y.on_val ..) fun i => by linarith [(r i).corank' l, 𝒞.δ_pos]).trans ?_
  have : (1 : ℝ) ≤ Fintype.card I := mod_cast Fintype.card_pos
  rw [unit, ← mul_div_assoc, le_div_iff₀ 𝒞.ρ_pos]; nlinarith [𝒞.ρ_le, pow_pos 𝒞.ρ_pos (Fintype.card I)]

theorem dist_kernel_le (c : ∀ i, Close Y.labels 𝒞.depth (T i) (T' i)) : dist (F.kernel j T) (F.kernel j T') ≤ 6 * 𝒞.δ * unit I ρ :=
  F.dist_le (fun _ => Y.on_val ..) (fun _ => Y.on_val ..) (fun i => by linarith [(r i).corank' l, 𝒞.δ_pos]) 𝒞.ρ_pos fun i => by
    linarith [𝒞.approx.dist_le_of_close j (c i) 𝒞.depth_pos.le, 𝒞.mul_depth]

end Factors

def IsPencil (line : Pencil.Line Ω P) (s : Finset (B × Λ)) (h θ H : ℝ) (C : Set P) (T : P → B → Λ → Ω.Sub Unit) : Prop :=
  ∃ Z : B → Λ → line.Ω.Sub Unit, (∀ x ∈ s, HasSize (Z x.1 x.2) H 0) ∧
    ∀ c ∈ C, ∃ T', Close s h (T c) T' ∧ ∀ x ∈ s, distAt (θ • line.div c) (Z x.1 x.2) (line.emb (T' x.1 x.2)) ≤ h

theorem Factors.exists_mem [Nonempty I] (F : Factors I Y.sites) {𝒞 : Counter Y ρ} {j : SitedFieldEmbedding k Ω} {line : Pencil.Line Ω P} {T : P → I → B → Λ → Ω.Sub Unit}
    {c₀ θ} {C : Finset P} (r : ∀ i, 𝒞.Regular j a (T c₀ i)) (l : a ≤ 𝒞.slack) (θ0 : 0 < θ) (H0 : 0 < H)
    (pencil : ∀ i, IsPencil line Y.labels 𝒞.depth θ H (insert c₀ C) (T · i)) (low : ∀ c ∈ C, ∀ i, 𝒞.Low j (T c i))
    (many : 4 * Fintype.card I * H / (𝒞.depth * θ) ≤ #C) (X : Ω.Sub Unit) :
    ∃ c ∈ C, (∀ i, 𝒞.Regular j (a + 9) (T c i)) ∧ exc X (F.kernel j (T c₀)) ≤ exc X (F.kernel j (T c)) + (a + 35) * 𝒞.δ * unit I ρ := by
  choose Z size near using pencil
  have ⟨δ0, w0, h0, u0⟩ := And.intro 𝒞.δ_pos (And.intro 𝒞.width_pos (And.intro 𝒞.depth_pos (unit_pos I 𝒞.ρ_pos)))
  let A := 𝒞.approx
  let J := line.emb.comp j
  have n : IsNeutral J := fun _ _ _ => line.neutral _
  have v (c) := line.posDiv c θ0
  have key (i c) (m : c ∈ insert c₀ (C : Set P)) : |A.test J (Z i) + A.loss J (θ • line.div c) (Z i) - A.test j (T c i)| ≤ 4 * 𝒞.δ ∧
      distAt (θ • line.div c) (Y.val J (Z i)) (line.emb (Y.val j (T c i))) ≤ 9 * 𝒞.δ + A.loss J (θ • line.div c) (Z i) := by
    obtain ⟨T', cl, d⟩ := near i c m
    have x := A.test_add_loss_le J (T' := fun b l => line.emb (T' b l)) (v c) h0.le d
    have y := A.distAt_le (T' := fun b l => line.emb (T' b l)) n (v c) h0.le d
    rw [A.loss_neutral n (v c) fun _ _ => line.neutral _, 𝒞.mul_depth] at x y
    rw [A.test_map j T', abs_le] at x
    rw [← Y.val_map j T'] at y
    refine ⟨abs_le.2 ⟨?_, ?_⟩, (distAt_triangle (v c) _ (line.emb (Y.val j T')) _).trans ?_⟩
    · linarith [A.test_le_of_close j cl h0.le, 𝒞.mul_depth]
    · linarith [A.test_le_of_close j cl.symm h0.le, 𝒞.mul_depth]
    · grw [y, distAt_le_dist (v c), line.emb.dist_eq, A.dist_le_of_close j cl.symm h0.le, 𝒞.mul_depth]; linarith
  have loss (i) := A.sum_loss_le J (s := C) (fun c _ => v c) ((line.disjoint_smul θ0.le).set_pairwise _) H0.le (size i) n
  have k1 : (1 : ℝ) ≤ Fintype.card I := mod_cast Fintype.card_pos
  have mean (f : P → ℝ) (z : ∀ c, 0 ≤ f c) (b : ∑ c ∈ C, θ * f c ≤ 2 * (𝒞.width * H)) :
      ∃ c ∈ C, f c ≤ 𝒞.δ ∧ ∀ i, A.loss J (θ • line.div c) (Z i) ≤ 𝒞.δ := by
    obtain ⟨c, m, le⟩ := exists_le_of_sum_le (f := fun c => θ * (f c + ∑ i, A.loss J (θ • line.div c) (Z i))) (g := fun _ => θ * 𝒞.δ)
      (card_pos.1 (Nat.cast_pos.1 (many.trans_lt' (by positivity)))) <| by
        simp only [map_smul, line.divisorDegree_div, smul_eq_mul, mul_one] at loss
        simp only [mul_add, sum_add_distrib, mul_sum]
        grw [sum_comm, b, sum_le_sum fun i _ => loss i]
        rw [div_le_iff₀ (by positivity)] at many
        simp only [sum_const, card_univ, nsmul_eq_mul, ← 𝒞.mul_depth]
        nlinarith [mul_pos w0 H0]
    replace le := le_of_mul_le_mul_left le θ0
    have each (i) := single_le_sum (fun i _ => A.loss_nonneg J (v c) (Z i)) (mem_univ i)
    exact ⟨c, m, by linarith [sum_nonneg fun i (_ : i ∈ univ) => A.loss_nonneg J (v c) (Z i)], fun i => by linarith [each i, z c]⟩
  obtain ⟨c₁, m₁, -, small⟩ := mean 0 (fun _ => le_rfl) (by simp; positivity)
  have reg (c) (m : c ∈ C) (small : ∀ i, A.loss J (θ • line.div c) (Z i) ≤ 𝒞.δ) (i) : 𝒞.Regular j (a + 9) (T c i) := ⟨low c m i, by
    linarith [abs_le.1 (key i c (.inr m)).1, abs_le.1 (key i c₀ (.inl rfl)).1, small i, (r i).le, A.loss_nonneg J (v c₀) (Z i)]⟩
  have start (i) : distAt (θ • line.div c₀) (line.emb (Y.val j (T c₀ i))) (Y.val J (Z i)) ≤ (a + 20) * 𝒞.δ := by
    rw [distAt_comm (v _)]
    linarith [abs_le.1 (key i c₁ (.inr m₁)).1, abs_le.1 (key i c₀ (.inl rfl)).1, small i, (r i).le, (low c₁ m₁ i).le_test, (key i c₀ (.inl rfl)).2]
  have rank (i) : 1 - rk (Y.val J (Z i)) + 10 * 𝒞.δ ≤ ρ := by
    linarith [abs_le.1 ((abs_rk_sub_le_distAt (v _) ..).trans (start i)), (r i).corank l, line.emb.rk_eq (Y.val j (T c₀ i))]
  obtain ⟨M, b, tall, d⟩ := F.hasSize (fun i => Y.on_val J (Z i)) (fun i => by linarith [rank i]) 𝒞.ρ_pos (mul_pos w0 H0) fun i => A.hasSize n H0.le (size i)
  obtain ⟨c, m, lost, small⟩ := mean (fun c => (red (θ • line.div c)).loss (line.emb X) M / unit I ρ) (fun _ => div_nonneg (Spec.loss_nonneg ..) u0.le) <| by
    have := Grand.sum_loss_le (S := C) (fun c _ => (v c).nonneg) ((line.disjoint_smul θ0.le).set_pairwise _) (line.neutral X).1 b
    simp only [map_smul, line.divisorDegree_div, smul_eq_mul, mul_one, (line.neutral X).2] at this
    simp only [← mul_div_assoc, ← sum_div, div_le_iff₀ u0]; linarith
  refine ⟨c, m, reg c m small, ?_⟩
  have x := F.distAt_le (v c₀) (fun i => line.emb.on (Y.on_val ..)) (fun i => Y.on_val J (Z i))
    (fun i => by rw [line.emb.rk_eq]; linarith [(r i).corank l]) 𝒞.ρ_pos start
  have y := F.distAt_le (v c) (fun i => Y.on_val J (Z i)) (fun i => line.emb.on (Y.on_val j (T c i))) rank 𝒞.ρ_pos
    fun i => by linarith [(key i c (.inr m)).2, small i]
  rw [← F.map_join, ← kernel] at x y
  rw [div_le_iff₀ u0, Spec.loss_eq_exc_sub_exc] at lost
  have tri (V) (A B : line.Ω.Sub Unit) := (excess_triangle₄ (red V (line.emb X)) (red V B) (red V A)).trans
    (add_le_add le_rfl ((excess_le_dist₂ ..).trans_eq (dist_comm ..)))
  have eq (c) := (rankExcess_red_of_neutral (θ • line.div c) (line.neutral X) (line.neutral (F.kernel j (T c)))).trans (line.emb.excess_hom_eq ..)
  change dist M (F.kernel J Z) ≤ _ at d
  change dist _ (red _ (F.kernel J Z)) ≤ _ at x
  change dist (red _ (F.kernel J Z)) (red _ (line.emb (F.kernel j (T c)))) ≤ _ at y
  linarith [eq c, eq c₀, tri (θ • line.div c₀) (line.emb (F.kernel j (T c₀))) (F.kernel J Z), tri (θ • line.div c₀) (F.kernel J Z) M,
    tri (θ • line.div c) M (F.kernel J Z), tri (θ • line.div c) (F.kernel J Z) (line.emb (F.kernel j (T c))), dist_comm M (F.kernel J Z),
    (red (θ • line.div c₀)).dist_le (F.kernel J Z) M, (red (θ • line.div c)).dist_le M (F.kernel J Z), (red (θ • line.div c₀)).excess_spec_le (line.emb X) M]

end Grand.Growth
