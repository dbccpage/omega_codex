import Gln.GaussianModel.AllRanks.AmbientModel.Defs

noncomputable section
namespace GaussianFoundations.Spec
open Lin.Sub
variable {L K : Lin} {ι κ : Type} [Finite ι] [Finite κ] [Ranked L] [Ranked K] (φ : Spec L K) (f : Mat ι κ) (R : L.Sub (ι ⊕ κ)) (X Y X' Y' : L.Sub ι)

def loss : ℝ := rk (φ X ⊓ φ Y) - rk (X ⊓ Y)
def mapLoss : ℝ := rk (X.map f) - rk ((φ X).map f)
def relLoss : ℝ := dist (φ (R.relImage X)) ((φ R).relImage (φ X))

theorem loss_comm : φ.loss X Y = φ.loss Y X := by simp only [loss, inf_comm]
theorem loss_eq_exc_sub_exc : φ.loss X Y = exc X Y - exc (φ X) (φ Y) := by simp [loss, excess_eq_rank_sub_rank_inf₂]
theorem dist_inf_eq_loss : dist (φ (X ⊓ Y)) (φ X ⊓ φ Y) = φ.loss X Y := by rw [dist_of_le (φ.inf_le X Y), φ.rk_eq, loss]
theorem dist_sup_eq_loss : dist (φ (X ⊔ Y)) (φ X ⊔ φ Y) = φ.loss X Y := by rw [dist_comm, dist_of_le (φ.sup_le X Y), loss_eq_exc_sub_exc]; simp [exc]
theorem dist_map_eq_mapLoss : dist (φ (X.map f)) ((φ X).map f) = φ.mapLoss f X := by rw [dist_comm, dist_of_le (φ.map_le X f), φ.rk_eq, mapLoss]
theorem loss_eq_mapLoss : φ.loss X Y = φ.mapLoss (.fst + .snd) (X.prod Y) := by simp [loss_eq_exc_sub_exc, mapLoss, ← Lin.Sub.sup_eq_map, exc]

@[simp] theorem loss_nonneg : 0 ≤ φ.loss X Y := φ.dist_inf_eq_loss X Y ▸ dist_nonneg
@[simp] theorem mapLoss_nonneg : 0 ≤ φ.mapLoss f X := φ.dist_map_eq_mapLoss f X ▸ dist_nonneg
@[simp] theorem relLoss_nonneg : 0 ≤ φ.relLoss R X := dist_nonneg

theorem loss_le_of_near : φ.loss X Y ≤ φ.loss X' Y' + exc (φ X) (φ X') + exc (φ Y) (φ Y') + (rk (X' ⊓ Y') - rk (X ⊓ Y)) := by
  unfold loss; linarith [rk_le_rk_add_excess (φ X ⊓ φ Y) (φ X' ⊓ φ Y'), excess_inf_inf (φ X) (φ Y) (φ X') (φ Y')]

theorem loss_le_add : φ.loss X Y ≤ φ.loss X' Y' + dist X X' + dist Y Y' := by
  linarith [φ.loss_le_of_near X Y X' Y', φ.excess_spec_le X X', φ.excess_spec_le Y Y', rk_le_rk_add_excess (X' ⊓ Y') (X ⊓ Y), excess_inf_inf X' Y' X Y, dist_eq_excess_add_excess X X',
    dist_eq_excess_add_excess Y Y']

private theorem comap_fst_eq : φ (X.comap (.fst : Mat (ι ⊕ κ) ι)) = (φ X).comap .fst := by simpa [Lin.Sub.prod] using φ.map_prod X (⊤ : L.Sub κ)

theorem relLoss_le_graph : φ.relLoss R X ≤ φ.mapLoss .snd (X.comap .fst ⊓ R) + φ.loss (X.comap .fst) R := by
  rw [← dist_map_eq_mapLoss, ← dist_inf_eq_loss, comap_fst_eq]
  exact (dist_triangle ..).trans (add_le_add le_rfl (dist_map_le .snd ..))

theorem relLoss_le : φ.relLoss R X ≤ φ.loss X (R.map .fst) + φ.loss X (R.comap .inl) + φ.mapLoss .fst R + φ.mapLoss .snd R := by
  have ker {L : Lin} (X : L.Sub ι) (R : L.Sub (ι ⊕ κ)) : (X.comap .fst ⊓ R).comap .inl = X ⊓ R.comap .inl := by ext; simp
  have graph {L : Lin} [Ranked L] (X : L.Sub ι) (R : L.Sub (ι ⊕ κ)) : rk (X.comap .fst ⊓ R) = rk (X ⊓ R.map .fst) + rk R - rk (R.map .fst) := by
    have := rk_relImage R X
    rw [relImage, ← ker] at this; linarith [rk_map_snd_add (X.comap .fst ⊓ R), rk_map_fst_add R]
  have a := rk_mono (comap_mono .inl (φ.inf_le (X.comap .fst) R))
  have b := rk_mono (inf_le_inf_left (φ X) (φ.map_le R .fst))
  have c := (rk_le_rk_add_excess _ _).trans (add_le_add le_rfl (excess_inf_inf (φ X) ((φ R).comap .inl) (φ X) (φ (R.comap .inl))))
  have d := rk_map_snd_add (X.comap .fst ⊓ R)
  rw [comap_fst_eq, ker] at a; rw [excess_self₃, excess_of_ge₂ (φ.comap_le ..)] at c; rw [ker] at d
  grw [relLoss_le_graph]
  simp only [loss, mapLoss, comap_fst_eq, graph]
  linarith [rk_map_snd_add (φ (X.comap .fst ⊓ R)), rk_map_snd_add R, rk_map_snd_add (φ R), φ.rk_eq R, φ.rk_eq (R.comap .inl), φ.rk_eq (X.comap .fst ⊓ R)]

theorem dist_relImage_le : dist (φ (R.relImage X)) (φ (R.relImage Y)) ≤ dist (φ X) (φ Y) + φ.relLoss R X + φ.relLoss R Y := by
  have := dist_relImage (φ R) (φ R) (φ X) (φ Y)
  rw [dist_self] at this; unfold relLoss
  linarith [dist_triangle4_right (φ (R.relImage X)) (φ (R.relImage Y)) ((φ R).relImage (φ X)) ((φ R).relImage (φ Y))]

theorem dist_relImage_le_of_turn (σ : Emb L L) {Z} (r : σ R = R) (z : σ Z = Z) : dist (φ (R.relImage X)) (φ (R.relImage Y)) ≤
    2 * dist (R.relImage X) Z + dist (φ (σ X)) (φ Y) + φ.relLoss R (σ X) + φ.relLoss R Y := by
  have := σ.dist_eq (R.relImage X) Z
  rw [σ.map_relImage, r, z] at this
  linarith [φ.dist_relImage_le R (σ X) Y, dist_triangle (φ (R.relImage X)) (φ (R.relImage (σ X))) (φ (R.relImage Y)),
    φ.dist_le (R.relImage X) (R.relImage (σ X)), dist_triangle_right (R.relImage X) (R.relImage (σ X)) Z]

end GaussianFoundations.Spec

namespace Grand
open GaussianFoundations GaussianFoundations.Reduction Lin.Sub Filter Topology Finset
variable {L : Lin} [World L] {ι κ P : Type} {J : Type*} [Finite ι] [Finite κ] {R : L.Sub (ι ⊕ κ)} {X Y : L.Sub ι} {U : L.Div} {s t : ℝ}

theorem mapLoss_neutral (n : Neutral X) (U) (f : Mat ι κ) : (red U).mapLoss f X = 0 := by simp [Spec.mapLoss, ← red_map f n]

theorem relLoss_red_le (n : Neutral R) (U X) : (red U).relLoss R X ≤ (red U).loss X (R.map .fst) + (red U).loss X (R.comap .inl) := by
  simpa only [mapLoss_neutral n, add_zero] using (red U).relLoss_le R X

theorem loss_red_eq (p : PosDiv U) (X Y : L.Sub ι) : (red U).loss X Y = (dist X Y - distAt U X Y) / 2 := by simp [Spec.loss, rk_inf_red p]

theorem loss_red_anti (p : PosDiv U) (z : 0 < s) (l : s ≤ t) (X Y : L.Sub ι) : (red (t • U)).loss X Y ≤ (red (s • U)).loss X Y := by
  rw [loss_red_eq (p.smul z), loss_red_eq (p.smul (z.trans_le l))]; linarith [distAt_smul_mono X Y p.nonneg z l]

section
variable {S : Finset J} {V : J → L.Div} (p : ∀ j ∈ S, 0 ≤ V j) (d : (S : Set J).Pairwise fun j k => V j ⊓ V k = 0)
include p d

theorem sum_mapLoss_le (f : Mat ι κ) (x : Bdl X) : ∑ j ∈ S, ddeg (V j) * (red (V j)).mapLoss f X ≤ ht X - ht (X ⊓ ker f) - ht (X.map f) := by
  simpa only [Spec.mapLoss, mul_sub, sum_sub_distrib, lenAt_sum f X p d, map_sum, sum_mul, sum_congr rfl fun j m => mul_rk_map_red (p j m) f X]
    using lenAt_liouville f (∑ j ∈ S, V j) x

theorem sum_loss_le (x : Bdl X) (y : Bdl Y) : ∑ j ∈ S, ddeg (V j) * (red (V j)).loss X Y ≤ ht X + ht Y := by
  have b := Bdl.prod x y
  simp only [Spec.loss_eq_mapLoss]
  grw [sum_mapLoss_le p d _ b, ← ht_nonneg (Bdl.map b), ← ht_nonneg (X := _ ⊓ ker _) (by in_class), Degrees.ht_prod x y]; simp

theorem sum_relLoss_le (r : Bdl R) (x : Bdl X) : ∑ j ∈ S, ddeg (V j) * (red (V j)).relLoss R X ≤ 2 * (ht X + ht R) := by
  have b : Bdl (X.comap (.fst : Mat (ι ⊕ κ) ι)) := Bdl.comap x
  have e : ht (X.comap (.fst : Mat (ι ⊕ κ) ι)) = ht X := by simpa [Lin.Sub.prod] using Degrees.ht_prod x (Bdl.top (ι := κ))
  refine (sum_le_sum fun j m => mul_le_mul_of_nonneg_left ((red (V j)).relLoss_le_graph R X) (divisor_degree_nonneg (p j m))).trans ?_
  simp only [mul_add, sum_add_distrib]
  grw [sum_loss_le p d b r, sum_mapLoss_le p d _ (Bdl.inf b r), ← ht_nonneg (Bdl.map (Bdl.inf b r)), ← ht_nonneg (X := _ ⊓ ker _) (by in_class), ht_inf_le b r, e]
  linarith

end

theorem sum_loss_primes_le (D : PrimeDivisors L P) {S : Finset P} {θ : P → ℝ} (p : ∀ j ∈ S, 0 ≤ θ j) (x : Bdl X) (y : Bdl Y) :
    ∑ j ∈ S, θ j * (red (θ j • D.div j)).loss X Y ≤ ht X + ht Y := by
  simpa [D.divisorDegree_div] using sum_loss_le (fun j m => prime_nonneg D j (p j m)) (fun j m k n => prime_inf D (p j m) (p k n)) x y

theorem mul_loss_le (p : 0 ≤ U) (x : Bdl X) (y : Bdl Y) : ddeg U * (red U).loss X Y ≤ ht X + ht Y := by
  simpa using sum_loss_le (S := {()}) (V := fun _ => U) (by simpa) (by simp) x y

theorem exists_loss_bound (X Y : L.Sub ι) {ε : ℝ} (e : 0 < ε) : ∃ C, ∀ (S : Finset J) (V : J → L.Div), (∀ j ∈ S, 0 ≤ V j) →
    (S : Set J).Pairwise (fun j k => V j ⊓ V k = 0) → (∀ j ∈ S, ε ≤ (red (V j)).loss X Y) → ∑ j ∈ S, ddeg (V j) ≤ C := by
  obtain ⟨X', x, a⟩ := Degrees.dense.exists_dist_lt X (ε := ε / 3) (by positivity)
  obtain ⟨Y', y, b⟩ := Degrees.dense.exists_dist_lt Y (ε := ε / 3) (by positivity)
  refine ⟨(ht X' + ht Y') / (ε / 3), fun S V p d h => ?_⟩
  grw [le_div_iff₀ (by positivity), ← sum_loss_le p d x y, sum_mul]
  exact sum_le_sum fun j m => mul_le_mul_of_nonneg_left (by linarith [h j m, (red (V j)).loss_le_add X Y X' Y']) (divisor_degree_nonneg (p j m))

theorem eventually_loss_lt (D : PrimeDivisors L P) (X Y : L.Sub ι) {ε : ℝ} (e : 0 < ε) (z : 0 < s) :
    ∀ᶠ p in cofinite, ∀ t ≥ s, (red (t • D.div p)).loss X Y < ε := by
  suffices ∀ᶠ p in cofinite, (red (s • D.div p)).loss X Y < ε from
    this.mono fun p h t l => (loss_red_anti ⟨D.div_nonneg p, by simp [D.divisorDegree_div]⟩ z l X Y).trans_lt h
  obtain ⟨C, h⟩ := exists_loss_bound (J := P) X Y e
  obtain ⟨n, l⟩ := exists_lt_nsmul z C
  by_contra k
  obtain ⟨S, m, rfl⟩ := Set.Infinite.exists_subset_card_eq k n
  exact l.not_ge (by simpa [D.divisorDegree_div] using h S _ (fun j _ => prime_nonneg D j z.le) (fun _ _ _ _ => prime_inf D z.le z.le) fun _ j => not_lt.1 (m j))

end Grand
