import Gln.ArtinConjecture.AllFieldsProofs.EveryField.TriangularOffDiagonal.TriangularMatrices
import Gln.ArtinConjecture.AllFieldsProofs.EveryField.TriangularOffDiagonal.CocycleLift
set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
noncomputable section
open PowerSeries IsLocalRing
namespace ArtinAllFieldsProofs.TriangularFamilyFilling
variable {O : Type} [CommRing O] [IsDomain O] [IsLocalRing O] [IsNoetherianRing O]
  [IsAdicComplete (maximalIdeal O) O]
variable {G : Type} [Group G] [TopologicalSpace G] {n : ℕ}

abbrev SquareMatrixSucc (n : ℕ) (R : Type) : Type := Matrix (Fin (n + 1)) (Fin (n + 1)) R

structure Data (O G : Type) [CommRing O] [Group G] (n : ℕ) where
  b : Bool
  d : Fin (n + 1) → G → PowerSeries O
  e : Bool → (PowerSeries O →ₐ[O] O)
  r : Bool → G → SquareMatrixSucc n O
  D : PowerSeries O

namespace Data
variable (P : Data O G n)

def μ : PowerSeries O := P.D * C (P.e false X - P.e true X)
def κ : PowerSeries O := P.D * P.μ

structure Ok : Prop where
  he : ∀ t, IsLocalHom (P.e t)
  hx : P.e false X ≠ P.e true X
  diagonalMul₂ : ∀ i g h, P.d i (g * h) = P.d i g * P.d i h
  dcont : ∀ i, ArtinSoluble.IsCont (PowerSeries O) (P.d i)
  rmul : ∀ t g h, P.r t (g * h) = P.r t g * P.r t h
  rep_isTriangular : ∀ t g, IsTriangularOriented P.b (P.r t g)
  rep_isCont : ∀ t i k, ArtinSoluble.IsCont O (fun g => P.r t g i k)
  rdiag : ∀ t g i, P.e t (P.d i g) = P.r t g i i
  Dne : ∀ t, P.e t P.D ≠ 0
  kill : ∀ i k, i ≠ k → OrientedLe P.b i k → Kill (P.d i) (P.d k) P.D

structure Lvl (m : ℕ) (H : G → SquareMatrixSucc n (PowerSeries O)) : Prop where
  tri : ∀ g, IsTriangularOriented P.b (H g)
  far : ∀ g i k, m < dst i k → H g i k = 0
  diag : ∀ g i, H g i i = P.d i g
  mul : ∀ g h i k, dst i k ≤ m → H (g * h) i k = (H g * H h) i k
  cont : ∀ i k, ArtinSoluble.IsCont (PowerSeries O) (fun g => H g i k)
  res : ∀ g i k, i ≠ k → H g i k ∈ maximalIdeal (PowerSeries O)
  ends : ∀ t g i k, dst i k ≤ m → P.e t (H g i k) = P.e t (P.κ ^ m) ^ dst i k * P.r t g i k

variable {P}

theorem isT_map {R S : Type} [CommRing R] [CommRing S] {b : Bool} {M : SquareMatrixSucc n R} (h : IsTriangularOriented b M) (φ : R →+* S) :
    IsTriangularOriented b (M.map φ) := fun i k hik => by simp [Matrix.map_apply, h i k hik]

theorem isT_mapA {b : Bool} {M : SquareMatrixSucc n (PowerSeries O)} (h : IsTriangularOriented b M) (e : PowerSeries O →ₐ[O] O) :
    IsTriangularOriented b (M.map e) := fun i k hik => by simp [Matrix.map_apply, h i k hik]

theorem mid_mapA (e : PowerSeries O →ₐ[O] O) (M N : SquareMatrixSucc n (PowerSeries O)) (i k : Fin (n + 1)) :
    e (mid M N i k) = mid (M.map e) (N.map e) i k := by
  simp [mid, map_sum, map_mul]

theorem e_mu (t : Bool) : P.e t P.μ = P.e t P.D * (P.e false X - P.e true X) := by
  simp [Data.μ, map_mul, e_C]

theorem mu_ne (ok : P.Ok) (t : Bool) : P.e t P.μ ≠ 0 := by
  rw [e_mu]; exact mul_ne_zero (ok.Dne t) (sub_ne_zero.2 ok.hx)

theorem mu_mem (ok : P.Ok) : P.μ ∈ maximalIdeal (PowerSeries O) := by
  have := ok.he false; have := ok.he true
  exact Ideal.mul_mem_left _ _ (C_mem_max (Ideal.sub_mem _ (eX_mem (P.e false)) (eX_mem (P.e true))))

theorem lvl_zero (ok : P.Ok) : P.Lvl 0 (fun g => Matrix.of fun i k => if i = k then P.d i g else 0) where
  tri g i k hik := by
    have : i ≠ k := fun h => hik (h ▸ le_refl' P.b i)
    simp [this]
  far g i k h := by simp [ne_of_indexDist_pos h]
  diag g i := by simp
  mul g h i k hd := by
    have hik : i = k := by
      by_contra hne; have := indexDist_pos hne; omega
    subst hik
    rw [Matrix.mul_apply, Finset.sum_eq_single i]
    · simp [ok.diagonalMul₂]
    · intro j _ hj; simp [Ne.symm hj]
    · simp
  cont i k := by
    by_cases h : i = k
    · subst h; simpa using ok.dcont i
    · simpa [h] using isCont_const (T := G) (0 : PowerSeries O)
  res g i k h := by simp [h]
  ends t g i k hd := by
    have hik : i = k := by
      by_contra hne; have := indexDist_pos hne; omega
    subst hik
    simp [ok.rdiag]

theorem entry (ok : P.Ok) {m : ℕ} {H : G → SquareMatrixSucc n (PowerSeries O)} (L : P.Lvl m H) {i k : Fin (n + 1)}
    (hd : dst i k = m + 1) (hle : OrientedLe P.b i k) :
    ∃ B : G → PowerSeries O, ArtinSoluble.IsCont (PowerSeries O) B ∧ (∀ g, B g ∈ maximalIdeal (PowerSeries O)) ∧
      (∀ g h, B (g * h) = P.d i g * B h + B g * P.d k h + mid (scale P.κ (H g)) (scale P.κ (H h)) i k) ∧
      ∀ t g, P.e t (B g) = P.e t (P.κ ^ (m + 1)) ^ (m + 1) * P.r t g i k := by
  have hik : i ≠ k := ne_of_indexDist_pos (by omega)
  obtain ⟨S, hS⟩ : ∃ S : G → G → PowerSeries O, ∀ x y, S x y = mid (H x) (H y) i k := ⟨_, fun _ _ => rfl⟩
  obtain ⟨Φ, hΦ⟩ : ∃ Φ : G → G → SquareMatrixSucc n (PowerSeries O), ∀ x y, Φ x y = H (x * y) - H x * H y := ⟨_, fun _ _ => rfl⟩
  have hΦik : ∀ x y, Φ x y i k = -S x y := by
    intro x y
    rw [hΦ, Matrix.sub_apply, mul_apply_split _ _ hik, L.far _ i k (by omega), L.far _ i k (by omega),
      L.far _ i k (by omega), hS]
    ring
  have hΦz : ∀ x y j l, dst j l < dst i k → Φ x y j l = 0 := by
    intro x y j l hjl
    rw [hΦ, Matrix.sub_apply, L.mul x y j l (by omega), sub_self]
  have hΦt : ∀ x y, IsTriangularOriented P.b (Φ x y) := by
    intro x y j l hjl
    rw [hΦ, Matrix.sub_apply, L.tri _ j l hjl, (IsTriangularOriented.mul (L.tri x) (L.tri y)) j l hjl, sub_self]
  have hL : ∀ g x y, (H g * Φ x y) i k = P.d i g * Φ x y i k := by
    intro g x y
    rw [Matrix.mul_apply, Finset.sum_eq_single i, L.diag]
    · intro j _ hj
      by_cases h1 : OrientedLe P.b i j
      · by_cases h2 : OrientedLe P.b j k
        · have := indexDist_add h1 h2; have := indexDist_pos (Ne.symm hj)
          rw [hΦz x y j k (by omega), mul_zero]
        · rw [hΦt x y j k h2, mul_zero]
      · rw [L.tri g i j h1, zero_mul]
    · simp
  have hR : ∀ x y l, (Φ x y * H l) i k = Φ x y i k * P.d k l := by
    intro x y l
    rw [Matrix.mul_apply, Finset.sum_eq_single k, L.diag]
    · intro j _ hj
      by_cases h2 : OrientedLe P.b j k
      · by_cases h1 : OrientedLe P.b i j
        · have := indexDist_add h1 h2; have := indexDist_pos hj
          rw [hΦz x y i j (by omega), zero_mul]
        · rw [hΦt x y i j h1, zero_mul]
      · rw [L.tri l j k h2, mul_zero]
    · simp
  have hcoc : ∀ g h l, P.d i g * S h l - S (g * h) l + S g (h * l) - S g h * P.d k l = 0 := by
    intro g h l
    have hgen : H g * Φ h l - Φ (g * h) l + Φ g (h * l) - Φ g h * H l = 0 := by
      rw [hΦ, hΦ, hΦ, hΦ, mul_assoc g h l]
      simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]; abel
    have := congrFun (congrFun hgen i) k
    simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.zero_apply] at this
    rw [hL, hR, hΦik, hΦik, hΦik, hΦik] at this
    linear_combination -this
  have cS : ArtinSoluble.IsCont (PowerSeries O) (fun x : G × G => S x.1 x.2) := by
    have : (fun x : G × G => S x.1 x.2) =
        fun x => ∑ j ∈ Finset.univ.filter (fun j => j ≠ i ∧ j ≠ k), H x.1 i j * H x.2 j k := by
      funext x; rw [hS, mid]
    rw [this]
    exact isCont_sum _ fun j _ => isCont_mul (isCont_comp (L.cont i j) continuous_fst)
      (isCont_comp (L.cont j k) continuous_snd)
  obtain ⟨Y, cY, hY⟩ := ok.kill i k hik hle (fun x => S x.1 x.2) cS (fun g h l => hcoc g h l)
  simp only at hY
  have hmid : ∀ g h, mid (scale P.κ (H g)) (scale P.κ (H h)) i k = P.κ ^ (m + 1) * S g h := by
    intro g h; rw [mid_scale (L.tri g) (L.tri h), hd, hS]
  obtain ⟨Bp, hBpdef⟩ : ∃ Bp : G → PowerSeries O, ∀ g, Bp g = -(P.D ^ m * P.μ ^ (m + 1)) * Y g := ⟨_, fun _ => rfl⟩
  have hBp : ∀ g h, Bp (g * h) = P.d i g * Bp h + Bp g * P.d k h + P.κ ^ (m + 1) * S g h := by
    intro g h
    rw [hBpdef, hBpdef, hBpdef, Data.κ]
    linear_combination (-(P.D ^ m * P.μ ^ (m + 1))) * hY g h
  have hx : ∀ t, IsLocalHom (P.e t) := ok.he
  obtain ⟨a, ha⟩ : ∃ a : Bool → O, ∀ t, a t = P.e t (P.D * P.κ ^ m * (P.κ ^ (m + 1)) ^ m) := ⟨_, fun _ => rfl⟩
  obtain ⟨c, hc⟩ : ∃ c : Bool → G → O, ∀ t g, c t g = P.e t (-(P.D ^ m * P.μ ^ m) * Y g) := ⟨_, fun _ _ => rfl⟩
  have hA : ∀ t, P.e t P.μ * a t = P.e t (P.κ ^ (m + 1)) ^ (m + 1) := by
    intro t; rw [ha, ← map_mul, ← map_pow]; congr 1; rw [Data.κ]; ring
  have hB : ∀ t g, P.e t P.μ * c t g = P.e t (Bp g) := by
    intro t g; rw [hc, ← map_mul, hBpdef]; congr 1; ring
  have hpt : ∀ t g h, P.e t (P.κ ^ (m + 1)) ^ (m + 1) * P.r t (g * h) i k =
      P.e t (P.d i g) * (P.e t (P.κ ^ (m + 1)) ^ (m + 1) * P.r t h i k) +
      P.e t (P.κ ^ (m + 1)) ^ (m + 1) * P.r t g i k * P.e t (P.d k h) + P.e t (P.κ ^ (m + 1) * S g h) := by
    intro t g h
    have := hx t
    have hRm : scale (P.e t (P.κ ^ (m + 1))) (P.r t (g * h)) =
        scale (P.e t (P.κ ^ (m + 1))) (P.r t g) * scale (P.e t (P.κ ^ (m + 1))) (P.r t h) := by
      rw [ok.rmul, scale_mul (ok.rep_isTriangular t g) (ok.rep_isTriangular t h)]
    have h1 := congrFun (congrFun hRm i) k
    rw [mul_apply_split _ _ hik] at h1
    simp only [scale_apply, hd, indexDist_self, pow_zero, one_mul] at h1
    have hm : mid (scale (P.e t (P.κ ^ (m + 1))) (P.r t g)) (scale (P.e t (P.κ ^ (m + 1))) (P.r t h)) i k =
        P.e t (P.κ ^ (m + 1) * S g h) := by
      rw [← hmid, mid_mapA]
      refine mid_congr ((ok.rep_isTriangular t g).scale _) ((ok.rep_isTriangular t h).scale _) (isT_mapA ((L.tri g).scale _) _)
        (isT_mapA ((L.tri h).scale _) _) ?_ ?_ <;>
      · intro j l hjl
        simp only [Matrix.map_apply, scale_apply]
        rw [map_mul, L.ends t _ j l (by omega)]
        simp only [map_pow]
        ring
    rw [hm, ← ok.rdiag t g i, ← ok.rdiag t h k] at h1
    linear_combination h1
  have hBe : ∀ t g h, P.e t (Bp (g * h)) = P.e t (P.d i g) * P.e t (Bp h) + P.e t (Bp g) * P.e t (P.d k h) +
      P.e t (P.κ ^ (m + 1) * S g h) := by
    intro t g h; rw [hBp]; simp only [map_add, map_mul]
  obtain ⟨z, hz⟩ : ∃ z : Bool → G → O, ∀ t g, z t g = a t * P.r t g i k - c t g := ⟨_, fun _ _ => rfl⟩
  have hzc : ∀ t g h, z t (g * h) = P.e t (P.d i g) * z t h + z t g * P.e t (P.d k h) := by
    intro t g h
    have h0 : P.e t P.μ * (z t (g * h) - (P.e t (P.d i g) * z t h + z t g * P.e t (P.d k h))) = 0 := by
      rw [hz, hz, hz]
      linear_combination hpt t g h - hBe t g h +
        (P.r t (g * h) i k - P.e t (P.d i g) * P.r t h i k - P.r t g i k * P.e t (P.d k h)) * hA t
        - hB t (g * h) + P.e t (P.d i g) * hB t h + P.e t (P.d k h) * hB t g
    exact sub_eq_zero.1 ((mul_eq_zero.1 h0).resolve_left (mu_ne ok t))
  have czc : ∀ t, ArtinSoluble.IsCont O (z t) := by
    intro t
    have := hx t
    have : z t = fun g => a t * P.r t g i k - P.e t (-(P.D ^ m * P.μ ^ m) * Y g) := by
      funext g; rw [hz, hc]
    rw [this]
    exact isCont_sub (isCont_const_mul _ (ok.rep_isCont t i k)) (isCont_e (P.e t) (isCont_const_mul _ cY))
  obtain ⟨Z, cZ, hZ, mZ, eZ⟩ := twoLift (ok.diagonalMul₂ i) (ok.diagonalMul₂ k) (ok.dcont i) (ok.dcont k) (ok.kill i k hik hle)
    P.e ok.he z czc hzc
  refine ⟨fun g => Bp g + Z g, isCont_add ?_ cZ, fun g => Ideal.add_mem _ ?_ (mZ g), fun g h => ?_, fun t g => ?_⟩
  · have : Bp = fun g => -(P.D ^ m * P.μ ^ (m + 1)) * Y g := funext hBpdef
    rw [this]; exact isCont_const_mul _ cY
  · rw [hBpdef]
    exact Ideal.mul_mem_right _ _ ((Ideal.neg_mem_iff _).2 (Ideal.mul_mem_left _ _
      (Ideal.pow_mem_of_mem _ (mu_mem ok) _ (Nat.succ_pos m))))
  · rw [hmid]; linear_combination hBp g h + hZ g h
  · rw [map_add, eZ, hz, ← Data.μ]
    linear_combination hA t * P.r t g i k - hB t g

end Data
end ArtinAllFieldsProofs.TriangularFamilyFilling
