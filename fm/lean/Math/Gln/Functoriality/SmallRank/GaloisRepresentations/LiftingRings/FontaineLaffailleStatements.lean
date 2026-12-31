import Gln.Functoriality.SmallRank.GaloisRepresentations.LiftingRings.LocalStatements
import Gln.Functoriality.SmallRank.GaloisRepresentations.LocalLiftingRings.UniversalProperty
section

open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing

namespace TameTaylorWilesSystems.T
def FontaineLaffailleIrreducible : Prop := ∀ n h : ℕ, ∃ C : ℕ, ∀ (l : ℕ) [Fact l.Prime] (E : Cf l) (k : Fld) (P : Ideal Zb)
  (ρb : Rep n (kl l)) (R : CompleteNoetherianLocalAlgebra E) (ρ : Rep n R.R) (Z : Set (PolarisedDeformation.Pt R)), C < l → At l k P → Dec P ≤ Gal k →
  FiniteDimensional ℚ_[l] E → IsUniv E (loc k P) ρb R ρ →
  Z = {y : PolarisedDeformation.Pt R | ∃ σ, IsPt (loc k P) ρ (y : R.R →+* Ql l) σ ∧ Box n h k P σ} → Z.Nonempty →
  PolarisedDeformation.IsGeometricallyIrreducibleSet R Z ∧ ∃ μ : Fin n → ℕ, (∀ i, μ i ≤ h) ∧ ∀ σ ∈ Lifts (loc k P) ρb, Box n h k P σ →
    PadicHodge.D.dR n l k P σ fun _ => Finset.univ.val.map fun i => (μ i : ℤ)
end TameTaylorWilesSystems.T
end
section

open Polynomial Matrix Finset

namespace TameTaylorWilesSystems.TameRingJordanTypes
structure Sh (a : ℕ) : Type 1 where
  κ : Type
  [fin : Fintype κ]
  [dec : DecidableEq κ]
  ν : κ → ℕ
  pos : ∀ i, 0 < ν i
  blk : Fin a → κ
  lev : Fin a → ℕ
  lt : ∀ x, lev x < ν (blk x)
  inj : ∀ x y, blk x = blk y → lev x = lev y → x = y
  ex : ∀ i, ∀ j < ν i, ∃ x, blk x = i ∧ lev x = j
attribute [instance] Sh.fin Sh.dec

namespace Sh
variable {a : ℕ} (μ : Sh a) {S T : Type} [CommRing S] [CommRing T]
def J (S : Type) [CommRing S] (m : ℕ) : Matrix (Fin a) (Fin a) S :=
  fun x y => if μ.blk x = μ.blk y ∧ μ.lev x + m = μ.lev y then 1 else 0
def M (c : ℕ → S) : Matrix (Fin a) (Fin a) S := diagonal (fun x => c (μ.lev x)) + μ.J S 1
noncomputable def top (i : μ.κ) : Fin a := (μ.ex i (μ.ν i - 1) (by have := μ.pos i; omega)).choose
theorem blk_top (i) : μ.blk (μ.top i) = i := (μ.ex i _ (by have := μ.pos i; omega)).choose_spec.1
theorem lev_top (i) : μ.lev (μ.top i) + 1 = μ.ν i := by
  have := μ.pos i
  have h : μ.lev (μ.top i) = μ.ν i - 1 := (μ.ex i _ (by omega)).choose_spec.2
  omega
theorem J_map (f : S →+* T) (m) : (μ.J S m).map f = μ.J T m := by
  ext x y; simp [J, apply_ite f]
theorem M_map (f : S →+* T) (c) : (μ.M c).map f = μ.M (f ∘ c) := by
  rw [M, Matrix.map_add _ (map_add f), J_map, diagonal_map (map_zero f)]; rfl
theorem M_one : μ.M (fun _ => (1 : S)) = 1 + μ.J S 1 := rfl
theorem mul_J (X : Matrix (Fin a) (Fin a) S) {m} {w y} (h : μ.blk w = μ.blk y)
    (h' : μ.lev w + m = μ.lev y) (x) : (X * μ.J S m) x y = X x w := by
  rw [mul_apply, sum_eq_single w]
  · simp [J, h, h']
  · intro b _ hb
    rw [J, if_neg, mul_zero]
    exact fun e => hb (μ.inj _ _ (e.1.trans h.symm) (by omega))
  · simp
theorem mul_J0 (X : Matrix (Fin a) (Fin a) S) {m} {y} (h' : μ.lev y < m) (x) :
    (X * μ.J S m) x y = 0 := by
  rw [mul_apply]
  exact sum_eq_zero fun b _ => by rw [J, if_neg (by omega), mul_zero]
theorem J_vec (v : Fin a → S) {m} {w y} (h : μ.blk w = μ.blk y)
    (h' : μ.lev w + m = μ.lev y) : (μ.J S m *ᵥ v) w = v y := by
  rw [mulVec, dotProduct, sum_eq_single y]
  · simp [J, h, h']
  · intro b _ hb
    rw [J, if_neg, zero_mul]
    exact fun e => hb (μ.inj _ _ (e.1.symm.trans h) (by omega))
  · simp
theorem down (y) {j} (h : j ≤ μ.lev y) : ∃ w, μ.blk w = μ.blk y ∧ μ.lev w = j :=
  μ.ex _ _ (h.trans_lt (μ.lt y))
theorem J_pow (m) : μ.J S 1 ^ m = μ.J S m := by
  induction m with
  | zero =>
    ext x y
    rw [pow_zero, one_apply, J]
    exact if_congr ⟨fun e => by simp [e], fun e => μ.inj _ _ e.1 e.2⟩ rfl rfl
  | succ m ih =>
    ext x y
    rw [pow_succ, ih]
    rcases Nat.eq_zero_or_pos (μ.lev y) with h | h
    · rw [μ.mul_J0 _ (by omega), J, if_neg (by omega)]
    · obtain ⟨w, h1, h2⟩ := μ.down y (Nat.sub_le _ 1)
      rw [μ.mul_J _ h1 (by omega), J, J, h1]
      exact if_congr (and_congr Iff.rfl (by omega)) rfl rfl
theorem ker_J {m} {v : Fin a → S} : μ.J S m *ᵥ v = 0 ↔ ∀ x, m ≤ μ.lev x → v x = 0 := by
  refine ⟨fun h x hx => ?_, fun h => ?_⟩
  · obtain ⟨w, h1, h2⟩ := μ.down x (Nat.sub_le _ m)
    rw [← μ.J_vec v h1 (m := m) (by omega), h]; rfl
  · ext x
    rw [mulVec, dotProduct]
    refine sum_eq_zero fun b _ => ?_
    rw [J]; split_ifs with e
    · rw [h b (by omega), mul_zero]
    · simp

noncomputable def F (σ : Matrix (Fin a) (Fin a) S) (c : ℕ → S) (j m : ℕ) : Matrix (Fin a) (Fin a) S :=
  aeval σ (∏ i ∈ Ico j m, (X - C (c i)))
theorem F_bot (σ : Matrix (Fin a) (Fin a) S) (c) {j m} (h : j < m) :
    F σ c j m = (σ - scalar _ (c j)) * F σ c (j + 1) m := by
  rw [F, prod_eq_prod_Ico_succ_bot h, map_mul]; simp [F, algebraMap_eq_diagonal]; rfl
theorem F_top (σ : Matrix (Fin a) (Fin a) S) (c) (m) :
    F σ c 0 (m + 1) = F σ c 0 m * (σ - scalar _ (c m)) := by
  rw [F, prod_Ico_succ_top m.zero_le, map_mul]; simp [F, algebraMap_eq_diagonal]; rfl
theorem F_self (σ : Matrix (Fin a) (Fin a) S) (c) (m) : F σ c m m = 1 := by simp [F]
theorem F_one (σ : Matrix (Fin a) (Fin a) S) (m) : F σ (fun _ => 1) 0 m = (σ - 1) ^ m := by simp [F]
theorem aeval_map (f : S →+* T) (σ : Matrix (Fin a) (Fin a) S) (p : S[X]) :
    (aeval σ p).map f = aeval (σ.map f) (p.map f) := by
  have := p.map_aeval_eq_aeval_map (φ := f) (ψ := f.mapMatrix (m := Fin a)) (by
    ext1 s; simp [algebraMap_eq_diagonal, diagonal_map]) σ
  exact this
theorem F_map (f : S →+* T) (σ : Matrix (Fin a) (Fin a) S) (c j m) :
    (F σ c j m).map f = F (σ.map f) (f ∘ c) j m := by
  simp [F, aeval_map, Polynomial.map_prod]
theorem F_kill (c : ℕ → S) (m) : ∀ v : Fin a → S, (∀ x, m ≤ μ.lev x → v x = 0) →
    F (μ.M c) c 0 m *ᵥ v = 0 := by
  induction m with
  | zero => intro v h; rw [show v = 0 from funext fun x => h x (by omega), mulVec_zero]
  | succ m ih =>
    intro v h
    rw [F_top, ← mulVec_mulVec]
    refine ih _ fun x hx => ?_
    have h1 : (μ.J S 1 *ᵥ v) x = 0 := by
      rw [mulVec, dotProduct]
      refine sum_eq_zero fun b _ => ?_
      rw [J]; split_ifs with e
      · rw [h b (by omega), mul_zero]
      · simp
    rw [M, sub_mulVec, add_mulVec, Pi.sub_apply, Pi.add_apply, h1, mulVec_diagonal, scalar_apply,
      mulVec_diagonal]
    rcases hx.eq_or_lt with e | e
    · simp [e]
    · simp [h x e]
noncomputable def intertwinerOfGenerators (σ : Matrix (Fin a) (Fin a) S) (c : ℕ → S) (v : μ.κ → Fin a → S) :
    Matrix (Fin a) (Fin a) S := fun x y => (F σ c (μ.lev y + 1) (μ.ν (μ.blk y)) *ᵥ v (μ.blk y)) x
theorem map_bld_eq_bld_map (f : S →+* T) (σ c v) :
    (μ.intertwinerOfGenerators σ c v).map f = μ.intertwinerOfGenerators (σ.map f) (f ∘ c) (fun i => f ∘ v i) := by
  ext x y; rw [map_apply, intertwinerOfGenerators, intertwinerOfGenerators, RingHom.map_mulVec, F_map]
theorem bld_apply_top (σ : Matrix (Fin a) (Fin a) S) (c v x i) : μ.intertwinerOfGenerators σ c v x (μ.top i) = v i x := by
  rw [intertwinerOfGenerators, blk_top, lev_top, F_self, one_mulVec]
theorem mul_M (X : Matrix (Fin a) (Fin a) S) (c : ℕ → S) (x y) :
    (X * μ.M c) x y = X x y * c (μ.lev y) + (X * μ.J S 1) x y := by
  rw [M, mul_add, Matrix.add_apply, mul_diagonal]
theorem mul_bld_eq_bld_mul_M (σ : Matrix (Fin a) (Fin a) S) (c v) (h : ∀ i, F σ c 0 (μ.ν i) *ᵥ v i = 0) :
    σ * μ.intertwinerOfGenerators σ c v = μ.intertwinerOfGenerators σ c v * μ.M c := by
  ext x y
  have h1 : (σ * μ.intertwinerOfGenerators σ c v) x y - μ.intertwinerOfGenerators σ c v x y * c (μ.lev y) =
      (F σ c (μ.lev y) (μ.ν (μ.blk y)) *ᵥ v (μ.blk y)) x := by
    rw [F_bot _ _ (μ.lt y), ← mulVec_mulVec, sub_mulVec, Pi.sub_apply, scalar_apply, mulVec_diagonal,
      mul_comm (c _)]; rfl
  rw [mul_M, ← sub_eq_iff_eq_add', h1]
  rcases Nat.eq_zero_or_pos (μ.lev y) with h0 | h0
  · rw [μ.mul_J0 _ (by omega), h0, h]; rfl
  · obtain ⟨w, h1, h2⟩ := μ.down y (Nat.sub_le _ 1)
    rw [μ.mul_J _ h1 (by omega), intertwinerOfGenerators, h1, h2, Nat.sub_add_cancel h0]
theorem eq_bld_of_mul_eq_mul_M {σ X : Matrix (Fin a) (Fin a) S} {c} (h : σ * X = X * μ.M c) :
    X = μ.intertwinerOfGenerators σ c fun i x => X x (μ.top i) := by
  have key : ∀ k y, μ.lev y + 1 + k = μ.ν (μ.blk y) →
      (fun x => X x y) = F σ c (μ.lev y + 1) (μ.ν (μ.blk y)) *ᵥ fun x => X x (μ.top (μ.blk y)) := by
    intro k
    induction k with
    | zero =>
      intro y hy
      have : μ.top (μ.blk y) = y := μ.inj _ _ (μ.blk_top _) (by have := μ.lev_top (μ.blk y); omega)
      rw [this, ← hy, add_zero, F_self, one_mulVec]
    | succ k ih =>
      intro y hy
      obtain ⟨w, h1, h2⟩ := μ.ex (μ.blk y) (μ.lev y + 1) (by omega)
      have := ih w (by rw [h1]; omega)
      rw [h1, h2] at this
      rw [F_bot _ _ (by omega), ← mulVec_mulVec, ← this]
      ext x
      have h3 := congrFun (congrFun h x) w
      rw [mul_M, μ.mul_J _ h1.symm h2.symm, h2] at h3
      rw [sub_mulVec, Pi.sub_apply, scalar_apply, mulVec_diagonal, mul_comm (c _), eq_sub_iff_add_eq',
        ← h3]; rfl
  ext x y
  exact congrFun (key (μ.ν (μ.blk y) - (μ.lev y + 1)) y (by have := μ.lt y; omega)) x
abbrev ζ : Type := {p : Fin a × μ.κ // μ.lev p.1 < μ.ν p.2}
noncomputable def ρ (c : ℕ → S) (s : μ.ζ → S) : Matrix (Fin a) (Fin a) S :=
  μ.intertwinerOfGenerators (μ.M c) c fun i x => if h : μ.lev x < μ.ν i then s ⟨(x, i), h⟩ else 0
theorem ρ_map (f : S →+* T) (c s) : (μ.ρ c s).map f = μ.ρ (f ∘ c) (f ∘ s) := by
  rw [ρ, map_bld_eq_bld_map, M_map, ρ]; congr 1; ext i x; simp [apply_dite f]
theorem ρ_comm (c : ℕ → S) (s) : μ.M c * μ.ρ c s = μ.ρ c s * μ.M c :=
  μ.mul_bld_eq_bld_mul_M _ _ _ fun _ => μ.F_kill _ _ _ fun _ hx => dif_neg hx.not_gt
theorem ρ_top (c : ℕ → S) (s) (p : μ.ζ) : μ.ρ c s p.1.1 (μ.top p.1.2) = s p := by
  rw [ρ, bld_apply_top, dif_pos p.2]
theorem col_kill {N X : Matrix (Fin a) (Fin a) S} (h : N * X = X * μ.J S 1) (i) :
    N ^ μ.ν i *ᵥ (fun x => X x (μ.top i)) = 0 := by
  ext x
  have : N ^ μ.ν i * X = X * μ.J S 1 ^ μ.ν i := (SemiconjBy.pow_right h.symm _).symm
  rw [J_pow] at this
  exact (congrFun (congrFun this x) _).trans (μ.mul_J0 _ (by have := μ.lev_top i; omega) _)
theorem eq_ρ {X : Matrix (Fin a) (Fin a) S} (h : μ.J S 1 * X = X * μ.J S 1) :
    X = μ.ρ (fun _ => 1) fun p => X p.1.1 (μ.top p.1.2) := by
  refine (μ.eq_bld_of_mul_eq_mul_M (σ := μ.M fun _ => 1) (c := fun _ => 1) (by
    rw [M_one, add_mul, mul_add, h, one_mul, mul_one])).trans ?_
  rw [ρ]; congr 1; ext i x
  split_ifs with e
  · rfl
  · exact μ.ker_J.1 (μ.J_pow (S := S) _ ▸ μ.col_kill h i) x (not_lt.1 e)
def r (m : ℕ) : ℕ := #{x | m ≤ μ.lev x}
theorem rank_J (K : Type) [Field K] (m) : (μ.J K m).rank = μ.r m := by
  let p : (Fin a → K) →ₗ[K] ({x // m ≤ μ.lev x} → K) := LinearMap.funLeft K K Subtype.val
  have h1 : LinearMap.ker (μ.J K m).mulVecLin = LinearMap.ker p := by
    ext v
    rw [LinearMap.mem_ker, mulVecLin_apply, ker_J]
    simp only [LinearMap.mem_ker, p, funext_iff, Subtype.forall]; rfl
  have h2 := (μ.J K m).mulVecLin.finrank_range_add_finrank_ker
  have h3 := p.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.2 (LinearMap.funLeft_surjective_of_injective K K _ Subtype.val_injective),
    finrank_top, Module.finrank_fintype_fun_eq_card K, Fintype.card_subtype, ← h1] at h3
  rw [rank, r]; omega
theorem lev_lt (x) : μ.lev x < a := by
  choose w h1 h2 using fun j : Fin (μ.lev x + 1) => μ.down x (Nat.lt_succ_iff.1 j.2)
  simpa using Fintype.card_le_of_injective w fun i j e => Fin.ext (by rw [← h2, e, h2])
theorem J_a : μ.J S 1 ^ a = 0 := by
  rw [J_pow]; ext x y; exact if_neg (by have := μ.lev_lt y; omega)
theorem charpoly_M (c : ℕ → S) : (μ.M c).charpoly = ∏ x, (X - C (c (μ.lev x))) := by
  have hb : (μ.M c).BlockTriangular μ.lev := fun x y h => by
    rw [M, Matrix.add_apply, diagonal_apply_ne _ (fun e => by simp [e] at h), J, if_neg (by omega), add_zero]
  rw [hb.charpoly, ← prod_fiberwise_of_maps_to (fun x _ => mem_image_of_mem μ.lev (mem_univ x))]
  refine prod_congr rfl fun k _ => ?_
  have : (μ.M c).toSquareBlock μ.lev k = diagonal fun x => c (μ.lev x.1) := by
    ext ⟨x, hx⟩ ⟨y, hy⟩
    simp [toSquareBlock_def, M, J, hx, hy, diagonal_apply]
  rw [this, charpoly_diagonal]
  exact (prod_subtype _ (by simp) fun x => X - C (c (μ.lev x))).symm
end Sh
end TameTaylorWilesSystems.TameRingJordanTypes
end
section

open Polynomial Matrix Finset Module

namespace TameTaylorWilesSystems.TameRingJordanTypes
variable {a : ℕ} {K K' T : Type} [Field K] [Field K'] [CommRing T]

theorem ex_rows {m n : Type} [Fintype m] [Fintype n] (M : Matrix m n K) {r : ℕ} (h : r ≤ M.rank) :
    ∃ f : Fin r → m, LinearIndependent K (M.submatrix f id).row := by
  obtain ⟨κ, e, he, h1, h2⟩ := exists_linearIndependent' K M.row
  have : Finite κ := .of_injective e he
  have := Fintype.ofFinite κ
  rw [rank_eq_finrank_span_row, ← h1, finrank_span_eq_card h2] at h
  obtain ⟨j⟩ : Nonempty (Fin r ↪ κ) := Function.Embedding.nonempty_of_card_le (by simpa using h)
  exact ⟨e ∘ j, h2.comp j j.injective⟩
theorem ex_minor (M : Matrix (Fin a) (Fin a) K) {r : ℕ} (h : r ≤ M.rank) :
    ∃ f g : Fin r → Fin a, (M.submatrix f g).det ≠ 0 := by
  obtain ⟨f, hf⟩ := ex_rows M h
  obtain ⟨g, hg⟩ := ex_rows (M.submatrix f id)ᵀ (r := r) (by rw [rank_transpose, hf.rank_matrix, Fintype.card_fin])
  refine ⟨f, g, ?_⟩
  rw [← det_transpose]
  exact ((isUnit_iff_isUnit_det _).1 (linearIndependent_rows_iff_isUnit.1 hg)).ne_zero
theorem le_rank (M : Matrix (Fin a) (Fin a) K) {r : ℕ} {f g : Fin r → Fin a}
    (h : (M.submatrix f g).det ≠ 0) : r ≤ M.rank := by
  simpa [rank_of_det_ne_zero h] using M.rank_submatrix_le f g
theorem rkLe_iff (M : Matrix (Fin a) (Fin a) K) {r : ℕ} : RkLe M r ↔ M.rank ≤ r :=
  ⟨fun h => by_contra fun e => let ⟨f, g, h1⟩ := ex_minor M (not_le.1 e); h1 (h f g),
    fun h f g => by_contra fun e => absurd (le_rank M e) (by omega)⟩
theorem det_map {S : Type} [CommRing S] (φ : T →+* S) (M : Matrix (Fin a) (Fin a) T) {r : ℕ}
    (f g : Fin r → Fin a) : ((M.map φ).submatrix f g).det = φ (M.submatrix f g).det := by
  rw [RingHom.map_det]; rfl
theorem rank_mono (φ : T →+* K) (φ' : T →+* K') (h : RingHom.ker φ ≤ RingHom.ker φ')
    (M : Matrix (Fin a) (Fin a) T) : (M.map φ').rank ≤ (M.map φ).rank := by
  obtain ⟨f, g, h1⟩ := ex_minor (M.map φ') le_rfl
  refine le_rank _ (f := f) (g := g) fun e => h1 ?_
  rw [det_map] at e ⊢
  exact h e
theorem ker_lift (φ : T →+* K) (hφ : Function.Injective φ) (π : T →+* K') (hπ : Function.Surjective π)
    (hu : ∀ t, π t ≠ 0 → IsUnit t) (M : Matrix (Fin a) (Fin a) T)
    (h : (M.map φ).rank ≤ (M.map π).rank) (w : Fin a → K') (hw : M.map π *ᵥ w = 0) :
    ∃ v, M *ᵥ v = 0 ∧ π ∘ v = w := by
  obtain ⟨f, g, h1⟩ := ex_minor (M.map π) le_rfl
  rw [det_map] at h1
  have hD := hu _ h1
  choose v hv using fun i => hπ (w i)
  obtain rfl : π ∘ v = w := funext hv
  set P := M.submatrix f id
  set E := (1 : Matrix (Fin a) (Fin a) T).submatrix id g
  have hPE : P * E = M.submatrix f g := by
    rw [show E = (1 : Matrix (Fin a) (Fin a) T).submatrix id g from rfl,
      show P = M.submatrix f id from rfl, ← submatrix_mul _ _ f id g Function.bijective_id, mul_one]
  have hk : LinearMap.ker (M.map φ).mulVecLin = LinearMap.ker (P.map φ).mulVecLin := by
    refine Submodule.eq_of_le_of_finrank_le (fun u hu => ?_) ?_
    · ext i; exact congrFun hu (f i)
    · have h2 := (M.map φ).mulVecLin.finrank_range_add_finrank_ker
      have h3 := (P.map φ).mulVecLin.finrank_range_add_finrank_ker
      have h4 := rank_mul_le_left (P.map φ) (E.map φ)
      rw [← Matrix.map_mul, hPE, rank_of_det_ne_zero (by
        have := (hD.map φ).ne_zero; rwa [← det_map, submatrix_map] at this),
        Fintype.card_fin] at h4
      unfold Matrix.rank at *
      omega
  refine ⟨v - E *ᵥ ((M.submatrix f g)⁻¹ *ᵥ (P *ᵥ v)), ?_, ?_⟩
  · have h2 : P *ᵥ (v - E *ᵥ ((M.submatrix f g)⁻¹ *ᵥ (P *ᵥ v))) = 0 := by
      rw [mulVec_sub, mulVec_mulVec, hPE, mulVec_mulVec, mul_nonsing_inv _ hD, one_mulVec, sub_self]
    generalize v - _ = u at h2
    have h3 : φ ∘ u ∈ LinearMap.ker (P.map φ).mulVecLin := by
      ext i; rw [mulVecLin_apply, ← RingHom.map_mulVec, h2]; simp
    rw [← hk] at h3
    ext i
    have := congrFun h3 i
    rw [mulVecLin_apply, ← RingHom.map_mulVec] at this
    exact hφ (by simpa using this)
  · have h2 : π ∘ (P *ᵥ v) = 0 := by
      ext i; rw [Function.comp, RingHom.map_mulVec]; exact congrFun hw (f i)
    have h3 : ∀ {m n : Type} [Fintype n] (B : Matrix m n T) (u), π ∘ u = 0 → π ∘ (B *ᵥ u) = 0 :=
      fun B u hu => by ext i; rw [Function.comp, RingHom.map_mulVec, hu]; simp
    ext i
    simpa using congrFun (h3 E _ (h3 _ _ h2)) i

def IsConjugateToJordanModel (μ : Sh a) (N : Matrix (Fin a) (Fin a) T) : Prop := ∃ g, IsUnit g ∧ N * g = g * μ.J T 1
theorem IsConjugateToJordanModel.rank {μ : Sh a} {N : Matrix (Fin a) (Fin a) K} (h : IsConjugateToJordanModel μ N) (m) : (N ^ m).rank = μ.r m := by
  obtain ⟨g, hg, h⟩ := h
  have h1 : N ^ m * g = g * μ.J K 1 ^ m := (SemiconjBy.pow_right h.symm _).symm
  have hg' := (isUnit_iff_isUnit_det _).1 hg
  rw [← rank_mul_eq_left_of_isUnit_det g _ hg', h1, rank_mul_eq_right_of_isUnit_det _ _ hg', μ.J_pow,
    μ.rank_J]
theorem jordanMatrix_conj_self (μ : Sh a) : IsConjugateToJordanModel μ (μ.J T 1) := ⟨1, isUnit_one, by simp⟩
theorem IsConjugateToJordanModel.map {S : Type} [CommRing S] {μ : Sh a} {N : Matrix (Fin a) (Fin a) T} (h : IsConjugateToJordanModel μ N)
    (f : T →+* S) : IsConjugateToJordanModel μ (N.map f) := by
  obtain ⟨g, hg, h⟩ := h
  exact ⟨g.map f, hg.map f.mapMatrix, by rw [← μ.J_map f, ← Matrix.map_mul, h, Matrix.map_mul]⟩
theorem conj_jordan_of_rank_le_of_residual (φ : T →+* K) (hφ : Function.Injective φ) (π : T →+* K') (hπ : Function.Surjective π)
    (hu : ∀ t, π t ≠ 0 → IsUnit t) (μ : Sh a) (N : Matrix (Fin a) (Fin a) T)
    (h : ∀ m, (N.map φ ^ m).rank ≤ μ.r m) (h' : IsConjugateToJordanModel μ (N.map π)) : IsConjugateToJordanModel μ N := by
  have h1 := h'.rank
  obtain ⟨g, hg, h'⟩ := h'
  choose v hv hv' using fun i => ker_lift φ hφ π hπ hu (N ^ μ.ν i)
    (by rw [Matrix.map_pow, Matrix.map_pow, h1]; exact h _) _
    (by rw [Matrix.map_pow]; exact μ.col_kill h' i)
  have h2 := μ.mul_bld_eq_bld_mul_M (1 + N) (fun _ => 1) v (by simpa [Sh.F_one] using hv)
  refine ⟨μ.intertwinerOfGenerators (1 + N) (fun _ => 1) v, (isUnit_iff_isUnit_det _).2 (hu _ ?_), ?_⟩
  · rw [RingHom.map_det, RingHom.mapMatrix_apply, Sh.map_bld_eq_bld_map]
    have := μ.eq_bld_of_mul_eq_mul_M (σ := 1 + N.map π) (X := g) (c := fun _ => 1) (by
      rw [Sh.M_one, add_mul, mul_add, h', one_mul, mul_one])
    simp only [hv']
    rw [show (1 + N).map π = 1 + N.map π by simp [Matrix.map_add],
      show (π ∘ fun _ : ℕ => (1 : T)) = fun _ => 1 by ext; simp, ← this]
    exact ((isUnit_iff_isUnit_det _).1 hg).ne_zero
  · simpa [Sh.M_one, add_mul, mul_add] using h2

theorem jordan (N : Matrix (Fin a) (Fin a) K) {e : ℕ} (hN : N ^ e = 0) : ∃ μ : Sh a, IsConjugateToJordanModel μ N := by
  let φ := toLin' N
  obtain ⟨d, k, ⟨ε⟩⟩ := Module.torsion_by_prime_power_decomposition (R := K[X]) (M := AEval' φ)
    irreducible_X (fun x => ⟨⟨X ^ e, e, rfl⟩, by
      obtain ⟨x, rfl⟩ := (AEval'.of φ).surjective x
      refine (AEval'.X_pow_smul_of φ x e).trans ?_
      simp [φ, ← toLin'_pow, hN]⟩)
  let ε1 : AEval' φ ≃ₗ[K[X]] (∀ i, K[X] ⧸ (Ideal.span {X ^ k i} : Ideal K[X])) := ε.trans (DirectSum.linearEquivFunOnFintype K[X] (Fin d) _)
  let L : (Fin a → K) ≃ₗ[K] (∀ i, K[X] ⧸ (Ideal.span {X ^ k i} : Ideal K[X])) :=
    { toFun := fun x => ε1 (AEval'.of φ x)
      invFun := fun y => (AEval'.of φ).symm (ε1.symm y)
      map_add' := fun x y => by simp
      map_smul' := fun c x => by
        rw [map_smul, RingHom.id_apply, ← algebraMap_smul (A := K[X]), map_smul]
        ext i
        exact algebraMap_smul K[X] c _
      left_inv := fun x => by simp
      right_inv := fun y => by simp }
  let B : ∀ i, Basis (Fin (k i)) K (K[X] ⧸ (Ideal.span {X ^ k i} : Ideal K[X])) := fun i =>
    (AdjoinRoot.powerBasis' (monic_X_pow (R := K) (k i))).basis.reindex (finCongr (natDegree_X_pow _))
  have hB : ∀ i j, B i j = Ideal.Quotient.mk _ (X ^ j.1) := fun i j => by
    erw [Basis.reindex_apply, PowerBasis.basis_eq_pow]
    exact (map_pow (Ideal.Quotient.mk (Ideal.span {(X : K[X]) ^ k i})) X j.1).symm
  let b : Basis (Σ i, Fin (k i)) K (Fin a → K) := (Pi.basis B).map L.symm
  have hN : ∀ y, N *ᵥ L.symm y = L.symm ((X : K[X]) • y) := fun y => by
    change N *ᵥ (AEval'.of φ).symm (ε1.symm y) = (AEval'.of φ).symm (ε1.symm (X • y))
    rw [map_smul, AEval'.of_symm_X_smul]; rfl
  have hb : ∀ p, N *ᵥ b p = L.symm (Pi.single p.1 (Ideal.Quotient.mk _ (X ^ (p.2.1 + 1)))) := fun p => by
    simp only [b, Basis.map_apply, Pi.basis_apply, hB, hN]
    congr 1
    ext j
    by_cases h : j = p.1
    · subst h
      rw [Pi.smul_apply, Pi.single_eq_same, Pi.single_eq_same, pow_succ']
      rfl
    · simp [h]
  have hb' : ∀ i j (h : j + 1 < k i), N *ᵥ b ⟨i, j, by omega⟩ = b ⟨i, j + 1, h⟩ := fun i j h => by
    rw [hb]; simp only [b, Basis.map_apply, Pi.basis_apply, hB]
  have hb0 : ∀ p, p.2.1 + 1 = k p.1 → N *ᵥ b p = 0 := fun p h => by
    rw [hb, h, Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_span_singleton_self _)]; simp
  let η : Fin a ≃ Σ i, Fin (k i) := (Pi.basisFun K (Fin a)).indexEquiv b
  let μ : Sh a :=
    { κ := {i // 0 < k i}, ν := fun i => k i, pos := fun i => i.2
      blk := fun x => ⟨(η x).1, (η x).2.pos⟩, lev := fun x => k (η x).1 - 1 - (η x).2
      lt := fun x => by have := (η x).2.pos; dsimp only; omega
      inj := fun x y h h' => η.injective (by
        replace h := congrArg Subtype.val h
        generalize η x = p at *
        generalize η y = q at *
        obtain ⟨i, j⟩ := p
        obtain ⟨i', j'⟩ := q
        obtain rfl : i = i' := h
        have := j.2
        have := j'.2
        obtain rfl : j = j' := Fin.ext (by dsimp only at h'; omega)
        rfl)
      ex := fun i j h => ⟨η.symm ⟨i, k i - 1 - j, by omega⟩, by simp, by
        rw [η.apply_symm_apply]; dsimp only; omega⟩ }
  refine ⟨μ, of fun x y => b (η y) x, linearIndependent_cols_iff_isUnit.1
    (b.linearIndependent.comp η η.injective), ?_⟩
  ext x y
  have h0 : (N * of fun x y => b (η y) x) x y = (N *ᵥ b (η y)) x := rfl
  have h1 := (η y).2.2
  rw [h0]
  by_cases h : (η y).2.1 + 1 < k (η y).1
  · rw [μ.mul_J _ (w := η.symm ⟨(η y).1, (η y).2.1 + 1, h⟩) (by simp [μ]) (by
      simp only [μ]; rw [η.apply_symm_apply]; dsimp only; omega), of_apply, η.apply_symm_apply,
      ← hb']
  · rw [μ.mul_J0 _ (by simp only [μ]; omega), hb0 _ (by omega)]; rfl

namespace Sh
theorem card_lev (μ : Sh a) (j) : #{x | μ.lev x = j} = #{i | j < μ.ν i} := by
  refine card_bij (fun x _ => μ.blk x) (fun x hx => ?_) (fun x hx y hy e => ?_) fun i hi => ?_
  · simpa [← (mem_filter.1 hx).2] using μ.lt x
  · exact μ.inj _ _ e ((mem_filter.1 hx).2.trans (mem_filter.1 hy).2.symm)
  · obtain ⟨x, h1, h2⟩ := μ.ex i j (mem_filter.1 hi).2
    exact ⟨x, by simpa, h1⟩
theorem r_succ (μ : Sh a) (j) : μ.r j = μ.r (j + 1) + #{x | μ.lev x = j} := by
  rw [r, r, ← card_union_of_disjoint (disjoint_filter.2 fun x _ h => by omega), ← filter_or]
  congr 1; ext x; simp; omega
theorem card_ν (μ : Sh a) (j) : #{i | j < μ.ν i} = #{i | j + 1 < μ.ν i} + #{i | μ.ν i = j + 1} := by
  rw [← card_union_of_disjoint (disjoint_filter.2 fun x _ h => by omega), ← filter_or]
  congr 1; ext x; simp; omega
theorem of_r (μ μ' : Sh a) (h : ∀ m, μ.r m = μ'.r m) : IsConjugateToJordanModel μ' (μ.J T 1) := by
  have h1 : ∀ j, #{i | j < μ.ν i} = #{i | j < μ'.ν i} := fun j => by
    have := μ.r_succ j
    have := μ'.r_succ j
    have := h j
    have := h (j + 1)
    rw [← card_lev, ← card_lev]; omega
  have h2 : ∀ j, Nonempty ({i // μ.ν i = j} ≃ {i // μ'.ν i = j}) := fun j => by
    rw [← Fintype.card_eq, Fintype.card_subtype, Fintype.card_subtype]
    cases j with
    | zero => simp [(μ.pos _).ne', (μ'.pos _).ne']
    | succ j =>
      have := μ.card_ν j
      have := μ'.card_ν j
      have := h1 j
      have := h1 (j + 1)
      omega
  let ε := Equiv.ofFiberEquiv fun j => (h2 j).some
  have hε : ∀ i, μ'.ν (ε i) = μ.ν i := Equiv.ofFiberEquiv_map _
  choose p p1 p2 using fun x => μ'.ex (ε (μ.blk x)) (μ.lev x) (hε _ ▸ μ.lt x)
  have hp : Function.Injective p := fun x y e =>
    μ.inj _ _ (ε.injective (by rw [← p1, e, p1])) (by rw [← p2, e, p2])
  let P := Equiv.ofBijective p (Finite.injective_iff_bijective.1 hp)
  have h3 : μ.J T 1 = (μ'.J T 1).submatrix P P := by
    ext x y; simp [J, P, p1, p2]
  refine ⟨P.toPEquiv.toMatrix, (isUnit_iff_isUnit_det _).2 (by
    rw [det_permutation]; exact (Equiv.Perm.sign P).isUnit.map (Int.castRingHom T)), ?_⟩
  rw [h3, PEquiv.toMatrix_toPEquiv_mul, PEquiv.mul_toMatrix_toPEquiv]
  ext; simp
end Sh
theorem conj_jordan_of_rank_pow_eq (μ : Sh a) (N : Matrix (Fin a) (Fin a) K) (h : ∀ m, (N ^ m).rank = μ.r m) :
    IsConjugateToJordanModel μ N := by
  have h0 : N ^ a = 0 := by
    have := h a
    rw [← μ.rank_J K, ← μ.J_pow, μ.J_a, rank_zero, Matrix.rank, Submodule.finrank_eq_zero,
      LinearMap.range_eq_bot] at this
    exact toLin'.injective (by rw [map_zero]; exact this)
  obtain ⟨μ', h1⟩ := jordan N h0
  obtain ⟨p, hp, h2⟩ := μ'.of_r (T := K) μ fun m => by rw [← h1.rank, h]
  obtain ⟨g, hg, h1⟩ := h1
  exact ⟨g * p, hg.mul hp, by rw [← mul_assoc, h1, mul_assoc, h2, mul_assoc]⟩
end TameTaylorWilesSystems.TameRingJordanTypes
end
section

open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing

namespace TameTaylorWilesSystems.T
def KhareWintenbergerFiniteInertiaFamily : Prop := ∀ (l n e : ℕ) [Fact l.Prime] (E : Cf l) (k : Fld) (P : Ideal Zb) (ρb : Rep n (kl l))
  (R : CompleteNoetherianLocalAlgebra E) (ρ : Rep n R.R) (y : PolarisedDeformation.Pt R), Away l k P → FiniteDimensional ℚ_[l] E → 0 < e →
  IsUniv E (loc k P) ρb R ρ → (∀ g ∈ Ine P ⊓ Gal k, (ρ g ^ e).val.map y = 1) →
  (∀ g ∈ Ine P ⊓ Gal k, ∃ o : OE E, y (ρ g).val.trace = (o : Ql l)) →
  ∃ Z : Set (PolarisedDeformation.Pt R), y ∈ Z ∧ PolarisedDeformation.IsGeometricallyIrreducibleSet R Z ∧ (n ^ 2 + 1 : ℕ) ≤ PolarisedDeformation.quotientKrullDim R (PolarisedDeformation.van R Z) ∧
    ∀ y' ∈ PolarisedDeformation.V R (PolarisedDeformation.van R Z), ∀ g ∈ Ine P ⊓ Gal k,
      (ρ g ^ e).val.map y' = 1 ∧ y' (ρ g).val.trace = y (ρ g).val.trace
end TameTaylorWilesSystems.T
end
section

open Polynomial Matrix Finset IsLocalRing LocalLiftingRing CharactersWithLocalConditions AutomorphyLiftingStatement
open scoped TensorProduct

namespace TameTaylorWilesSystems.TameRingJordanTypes
def Spec : Prop := ∀ (a q : ℕ) (F : Type) [Field F] [IsAlgClosed F] (V : ValuationSubring F) (μ : Sh a)
  (Φ σ : Matrix (Fin a) (Fin a) V) (w : μ.κ → V),
  (∀ i j, i ≠ j → IsUnit (w i - w j)) → (q : V) - 1 ∈ maximalIdeal V → (σ - 1) ^ a = 0 →
  Φ * σ = σ ^ q * Φ →
  (Φ.map (residue V)).charpoly = ∏ x, (X - C (residue V (w (μ.blk x)))) →
  ∀ j, (((σ - 1) ^ j).map (algebraMap V F)).rank ≤ μ.r j
def GaloisStableZariskiDensity : Prop := ∀ (l : ℕ) [Fact l.Prime] (E : Cf l) (R : CompleteNoetherianLocalAlgebra E) (Z : Set (PolarisedDeformation.Pt R)),
  FiniteDimensional ℚ_[l] E →
  (∀ x ∈ Z, ∀ τ : Ql l ≃+* Ql l, (∀ e : E, τ e = e) → ∃ x' ∈ Z, ∀ r, x' r = τ (x r)) →
  ∀ c : Ql l ⊗[OE E] R.R, (∀ x ∈ Z, bar x c = 0) → ∀ x ∈ PolarisedDeformation.V R (PolarisedDeformation.van R Z), bar x c = 0
def ChiRk : Prop := ∀ (K : Type) [Field K] (a s : ℕ) (n : Fin s → ℕ) (c : Fin s → K)
  (σ : Matrix (Fin a) (Fin a) K), Function.Injective c →
  σ.charpoly = ∏ j, (X - C (c j)) ^ n j → aeval σ (∏ j, (X - C (c j))) = 0 →
  ∀ I : Finset (Fin s), (aeval σ (∏ j ∈ I, (X - C (c j)))).rank ≤ a - ∑ j ∈ I, n j
def TrUp : Prop := ∀ (a : ℕ) (k K : Type) [Field k] [Field K] [Algebra k K]
  (B N : Matrix (Fin a) (Fin a) K), B * N = N * B → N ^ a = 0 →
  Algebra.trdeg k (Algebra.adjoin k (Set.range (fun p : Fin a × Fin a => B p.1 p.2) ∪
    Set.range (fun p : Fin a × Fin a => N p.1 p.2))) ≤ a ^ 2
def TrLo : Prop := ∀ (a q : ℕ) (F : Type) [Field F] (μ : Sh a) (Φ₀ : Matrix (Fin a) (Fin a) F),
  IsUnit Φ₀ → Φ₀ * μ.M (fun _ => 1) = μ.M (fun _ => 1) ^ q * Φ₀ →
  ∀ (L : Type) [Field L] [Algebra (MvPolynomial (Fin a × Fin a ⊕ μ.ζ) F) L]
    [IsFractionRing (MvPolynomial (Fin a × Fin a ⊕ μ.ζ) F) L],
  let g : Matrix (Fin a) (Fin a) L := of fun i j => algebraMap (MvPolynomial (Fin a × Fin a ⊕ μ.ζ) F) L (MvPolynomial.X (Sum.inl (i, j) : Fin a × Fin a ⊕ μ.ζ))
  let s : μ.ζ → L := fun p => algebraMap (MvPolynomial (Fin a × Fin a ⊕ μ.ζ) F) L (MvPolynomial.X (Sum.inr p : Fin a × Fin a ⊕ μ.ζ))
  letI : Algebra F L := ((algebraMap (MvPolynomial (Fin a × Fin a ⊕ μ.ζ) F) L).comp MvPolynomial.C).toAlgebra
  (a ^ 2 : Cardinal) ≤ Algebra.trdeg F (Algebra.adjoin F
    (Set.range (fun p : Fin a × Fin a => (g * μ.M (fun _ => (1 : L)) * g⁻¹ : Matrix (Fin a) (Fin a) L) p.1 p.2) ∪
     Set.range (fun p : Fin a × Fin a =>
      (g * Φ₀.map (algebraMap F L) * μ.ρ (fun _ => (1 : L)) s * g⁻¹ : Matrix (Fin a) (Fin a) L) p.1 p.2)))
def UnivEx : Prop := ∀ (l : ℕ) [Fact l.Prime] (E : Cf l) (a q : ℕ) (z : OE E), FiniteDimensional ℚ_[l] E →
  ∃ (R : CompleteNoetherianLocalAlgebra E) (Φ σ : Matrix (Fin a) (Fin a) R.R), IsUniversalTameLiftingPair q z R Φ σ
end TameTaylorWilesSystems.TameRingJordanTypes
end
section

open Matrix Cardinal

namespace TameTaylorWilesSystems.TameRingJordanTypes
section
open scoped IntermediateField.algebraAdjoinAdjoin in
theorem trdeg_adj {F L : Type} [Field F] [Field L] [Algebra F L] (S : Set L) :
    Algebra.trdeg F (Algebra.adjoin F S) = Algebra.trdeg F (IntermediateField.adjoin F S) := by
  have := trdeg_add_eq F (Algebra.adjoin F S) (A := IntermediateField.adjoin F S)
  rwa [trdeg_eq_zero (R := Algebra.adjoin F S) (A := IntermediateField.adjoin F S), add_zero] at this

theorem trdeg_le_top {F L : Type} [Field F] [Field L] [Algebra F L] (S : Set L)
    (h : IntermediateField.adjoin F S = ⊤) : Algebra.trdeg F L ≤ #S := by
  have : Algebra.IsAlgebraic (Algebra.adjoin F S) L := ⟨fun x => by
    have hx : x ∈ IntermediateField.adjoin F S := h ▸ IntermediateField.mem_top
    obtain ⟨u, hu, v, hv, rfl⟩ := IntermediateField.mem_adjoin_iff_div.1 hx
    rw [div_eq_mul_inv]
    exact (isAlgebraic_algebraMap (A := L) (⟨u, hu⟩ : Algebra.adjoin F S)).mul
      (isAlgebraic_algebraMap (A := L) (⟨v, hv⟩ : Algebra.adjoin F S)).inv⟩
  exact Algebra.IsAlgebraic.trdeg_le_cardinalMk F S

theorem trdeg_frac {F L σ : Type} [Field F] [Field L] [Algebra F L]
    [Algebra (MvPolynomial σ F) L] [IsFractionRing (MvPolynomial σ F) L]
    [IsScalarTower F (MvPolynomial σ F) L] : Algebra.trdeg F L = #σ := by
  have : FaithfulSMul (MvPolynomial σ F) L :=
    (faithfulSMul_iff_algebraMap_injective _ _).2 (IsFractionRing.injective _ _)
  have : Algebra.IsAlgebraic (MvPolynomial σ F) L :=
    IsLocalization.isAlgebraic _ (nonZeroDivisors (MvPolynomial σ F))
  have := trdeg_add_eq F (MvPolynomial σ F) (A := L)
  rw [trdeg_eq_zero (R := MvPolynomial σ F) (A := L), add_zero, MvPolynomial.trdeg_of_isDomain] at this
  simpa using this.symm

theorem gen_top {F L σ : Type} [Field F] [Field L] [Algebra F L]
    [Algebra (MvPolynomial σ F) L] [IsFractionRing (MvPolynomial σ F) L]
    [IsScalarTower F (MvPolynomial σ F) L] :
    IntermediateField.adjoin F (Set.range fun i => algebraMap (MvPolynomial σ F) L (MvPolynomial.X i)) = ⊤ := by
  set W := IntermediateField.adjoin F (Set.range fun i => algebraMap (MvPolynomial σ F) L (MvPolynomial.X i))
  have h : ∀ p : MvPolynomial σ F, algebraMap (MvPolynomial σ F) L p ∈ W := fun p => by
    induction p using MvPolynomial.induction_on with
    | C c =>
      have : algebraMap (MvPolynomial σ F) L (MvPolynomial.C c) = algebraMap F L c := by
        rw [IsScalarTower.algebraMap_apply F (MvPolynomial σ F) L]; rfl
      rw [this]; exact W.algebraMap_mem c
    | add p q hp hq => rw [map_add]; exact W.add_mem hp hq
    | mul_X p i hp =>
      rw [map_mul]
      exact W.mul_mem hp (IntermediateField.subset_adjoin _ _ ⟨i, rfl⟩)
  refine eq_top_iff.2 fun x _ => ?_
  obtain ⟨u, v, -, rfl⟩ := IsFractionRing.div_surjective (A := MvPolynomial σ F) x
  exact W.div_mem (h u) (h v)

theorem sub_top {F L : Type} [Field F] [Field L] [Algebra F L] {T : Set L}
    (h : IntermediateField.adjoin F T = ⊤) (W : Subfield L) (h1 : ∀ x, algebraMap F L x ∈ W)
    (h2 : T ⊆ W) (x : L) : x ∈ W := by
  have : IntermediateField.adjoin F T ≤ W.toIntermediateField h1 :=
    IntermediateField.adjoin_le_iff.2 h2
  exact this (h ▸ IntermediateField.mem_top)

theorem card_cancel {c : Cardinal.{0}} {m n : ℕ} (h : c + n ≤ m + n) : c ≤ m := by
  have h1 : c < ℵ₀ := (self_le_add_right c _).trans_lt (h.trans_lt (by
    exact_mod_cast Cardinal.natCast_lt_aleph0 (n := m + n)))
  obtain ⟨c, rfl⟩ := Cardinal.lt_aleph0.1 h1
  have : c + n ≤ m + n := by exact_mod_cast h
  exact_mod_cast (by omega : c ≤ m)
theorem card_cancel' {c : Cardinal.{0}} {m n : ℕ} (h : (m + n : Cardinal.{0}) ≤ c + n) : (m : Cardinal.{0}) ≤ c := by
  rcases lt_or_ge c ℵ₀ with h1 | h1
  · obtain ⟨c, rfl⟩ := Cardinal.lt_aleph0.1 h1
    have : m + n ≤ c + n := by exact_mod_cast h
    exact_mod_cast (by omega : m ≤ c)
  · exact (Cardinal.natCast_lt_aleph0.le).trans h1
end

variable {a : ℕ} {L : Type} [Field L]
def EntriesInSubfield (W : Subfield L) (M : Matrix (Fin a) (Fin a) L) : Prop := ∀ i j, M i j ∈ W
namespace EntriesInSubfield
variable {W : Subfield L} {M M' : Matrix (Fin a) (Fin a) L}
theorem mul (h : EntriesInSubfield W M) (h' : EntriesInSubfield W M') : EntriesInSubfield W (M * M') := fun i j => by
  rw [mul_apply]; exact W.sum_mem fun b _ => W.mul_mem (h _ _) (h' _ _)
theorem lift (h : EntriesInSubfield W M) : ∃ M₁ : Matrix (Fin a) (Fin a) W, M₁.map W.subtype = M :=
  ⟨of fun i j => ⟨M i j, h i j⟩, by ext i j; rfl⟩
theorem map (f : Matrix (Fin a) (Fin a) W) : EntriesInSubfield W (f.map W.subtype) := fun i j => (f i j).2
theorem inv (h : EntriesInSubfield W M) : EntriesInSubfield W M⁻¹ := by
  obtain ⟨M₁, rfl⟩ := h.lift
  intro i j
  have h1 : (M₁.map W.subtype).det = W.subtype M₁.det := (W.subtype.map_det M₁).symm
  have h2 : (M₁.map W.subtype).adjugate = M₁.adjugate.map W.subtype := (W.subtype.map_adjugate M₁).symm
  rw [inv_def, Ring.inverse_eq_inv', Matrix.smul_apply, smul_eq_mul, h1, h2]
  exact W.mul_mem (W.inv_mem (M₁.det).2) (M₁.adjugate i j).2
theorem J (μ : Sh a) (m) : EntriesInSubfield W (μ.J L m) := fun i j => by
  rw [Sh.J]; split_ifs
  exacts [W.one_mem, W.zero_mem]
theorem ρ (μ : Sh a) {t : μ.ζ → L} (h : ∀ p, t p ∈ W) : EntriesInSubfield W (μ.ρ (fun _ => (1 : L)) t) := by
  have := μ.ρ_map W.subtype (fun _ => (1 : W)) (fun p => ⟨t p, h p⟩)
  have e : (W.subtype ∘ fun _ : ℕ => (1 : W)) = fun _ => (1 : L) := by ext; simp
  rw [e] at this
  have e' : (W.subtype ∘ fun p => (⟨t p, h p⟩ : W)) = t := rfl
  rw [e'] at this
  rw [← this]
  exact EntriesInSubfield.map _
end EntriesInSubfield
end TameTaylorWilesSystems.TameRingJordanTypes
end
section

open Matrix Cardinal

namespace TameTaylorWilesSystems.TameRingJordanTypes
variable {a : ℕ}

theorem inv_mul' {L : Type} [Field L] {g : Matrix (Fin a) (Fin a) L} (h : IsUnit g) : g⁻¹ * g = 1 :=
  nonsing_inv_mul _ ((isUnit_iff_isUnit_det _).1 h)
theorem mul_inv' {L : Type} [Field L] {g : Matrix (Fin a) (Fin a) L} (h : IsUnit g) : g * g⁻¹ = 1 :=
  mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).1 h)

theorem trLo_aux {F L : Type} [Field F] [Field L] [Algebra F L] (μ : Sh a)
    (Φ₀ : Matrix (Fin a) (Fin a) F) (hΦ₀ : IsUnit Φ₀)
    (g : Matrix (Fin a) (Fin a) L) (s : μ.ζ → L) (hg : IsUnit g)
    (hgen : IntermediateField.adjoin F
      (Set.range (fun p : Fin a × Fin a => g p.1 p.2) ∪ Set.range s) = ⊤)
    (hc : Algebra.trdeg F L = (a ^ 2 : ℕ) + #μ.ζ) :
    (a ^ 2 : Cardinal) ≤ Algebra.trdeg F (Algebra.adjoin F
    (Set.range (fun p : Fin a × Fin a => (g * μ.M (fun _ => (1 : L)) * g⁻¹ : Matrix (Fin a) (Fin a) L) p.1 p.2) ∪
     Set.range (fun p : Fin a × Fin a =>
      (g * Φ₀.map (algebraMap F L) * μ.ρ (fun _ => (1 : L)) s * g⁻¹ : Matrix (Fin a) (Fin a) L) p.1 p.2))) := by
  rw [trdeg_adj]
  set S := (Set.range (fun p : Fin a × Fin a => (g * μ.M (fun _ => (1 : L)) * g⁻¹ : Matrix (Fin a) (Fin a) L) p.1 p.2) ∪
     Set.range (fun p : Fin a × Fin a =>
      (g * Φ₀.map (algebraMap F L) * μ.ρ (fun _ => (1 : L)) s * g⁻¹ : Matrix (Fin a) (Fin a) L) p.1 p.2)) with hS
  set K := IntermediateField.adjoin F S with hK
  set Jm := μ.J L 1 with hJm
  set Nm : Matrix (Fin a) (Fin a) L := g * Jm * g⁻¹ with hNm
  have hM : g * μ.M (fun _ => (1 : L)) * g⁻¹ = 1 + Nm := by
    rw [μ.M_one, mul_add, add_mul, mul_one, mul_inv' hg]
  have hNK : ∀ i j, Nm i j ∈ K := fun i j => by
    have h1 : (g * μ.M (fun _ => (1 : L)) * g⁻¹) i j ∈ K :=
      IntermediateField.subset_adjoin _ _ (Or.inl ⟨(i, j), rfl⟩)
    have h2 : (1 : Matrix (Fin a) (Fin a) L) i j ∈ K := by
      rw [one_apply]; split_ifs
      exacts [K.one_mem, K.zero_mem]
    have := K.sub_mem h1 h2
    rwa [hM, Matrix.add_apply, add_sub_cancel_left] at this
  let ι : K →+* L := algebraMap K L
  have hι : Function.Injective ι := ι.injective
  let N₂ : Matrix (Fin a) (Fin a) K := of fun i j => ⟨Nm i j, hNK i j⟩
  have hN₂ : N₂.map ι = Nm := by ext i j; rfl
  have hCj : IsConjugateToJordanModel μ Nm := ⟨g, hg, by rw [hNm, mul_assoc, inv_mul' hg, mul_one]⟩
  have hrk : ∀ m, (N₂ ^ m).rank = μ.r m := fun m => by
    have h1 := hCj.rank m
    have h2 : (N₂ ^ m).map ι = Nm ^ m := by rw [Matrix.map_pow, hN₂]
    have h3 := rank_mono (RingHom.id K) ι (fun x hx => by
      have : x = 0 := hx
      simp [this]) (N₂ ^ m)
    have h4 := rank_mono ι (RingHom.id K) (fun x hx => by
      have : x = 0 := hι (by simpa using hx)
      simp [this]) (N₂ ^ m)
    simp only [h2] at h3 h4
    rw [show (N₂ ^ m).map (RingHom.id K) = N₂ ^ m from by ext; simp] at h3 h4
    omega
  obtain ⟨g₂, hg₂, e⟩ := conj_jordan_of_rank_pow_eq μ N₂ hrk
  set g₃ := g₂.map ι with hg₃
  have u₃ : IsUnit g₃ := hg₂.map ι.mapMatrix
  have e₃ : Nm * g₃ = g₃ * Jm := by
    rw [hJm, ← μ.J_map ι, hg₃, ← hN₂, ← Matrix.map_mul, e, Matrix.map_mul]
  set c := g₃⁻¹ * g with hc'
  have hcJ : μ.J L 1 * c = c * μ.J L 1 := by
    have h1 : Jm * g₃⁻¹ = g₃⁻¹ * Nm := by
      calc Jm * g₃⁻¹ = g₃⁻¹ * (g₃ * Jm) * g₃⁻¹ := by rw [← mul_assoc, inv_mul' u₃, one_mul]
        _ = g₃⁻¹ * Nm := by rw [← e₃, mul_assoc, mul_assoc, mul_inv' u₃, mul_one]
    have h2 : Nm * g = g * Jm := by rw [hNm, mul_assoc, inv_mul' hg, mul_one]
    rw [hc', ← hJm, ← mul_assoc, h1, mul_assoc, h2, mul_assoc]
  set t : μ.ζ → L := fun p => c p.1.1 (μ.top p.1.2) with ht
  have hcρ : c = μ.ρ (fun _ => 1) t := μ.eq_ρ hcJ
  have htop : IntermediateField.adjoin K (Set.range t) = ⊤ := by
    set W := (IntermediateField.adjoin K (Set.range t)).toSubfield with hW
    have hKW : ∀ x : K, (x : L) ∈ W := fun x => (IntermediateField.adjoin K (Set.range t)).algebraMap_mem x
    have hc1 : EntriesInSubfield W c := by
      rw [hcρ]; exact EntriesInSubfield.ρ μ fun p => IntermediateField.subset_adjoin _ _ ⟨p, rfl⟩
    have h3 : EntriesInSubfield W g₃ := fun i j => hKW (g₂ i j)
    have h4 : g = g₃ * c := by rw [hc', ← mul_assoc, mul_inv' u₃, one_mul]
    have hgW : EntriesInSubfield W g := h4 ▸ h3.mul hc1
    set P := g * Φ₀.map (algebraMap F L) * μ.ρ (fun _ => (1 : L)) s * g⁻¹ with hP
    have hPW : EntriesInSubfield W P := fun i j => hKW ⟨P i j, IntermediateField.subset_adjoin _ _ (Or.inr ⟨(i, j), rfl⟩)⟩
    have hFW : ∀ x, algebraMap F L x ∈ W := fun x => hKW (algebraMap F K x)
    have hΦW : EntriesInSubfield W (Φ₀.map (algebraMap F L)) := fun i j => hFW _
    have u₀ : IsUnit (Φ₀.map (algebraMap F L)) := hΦ₀.map (algebraMap F L).mapMatrix
    have h5 : μ.ρ (fun _ => (1 : L)) s = (Φ₀.map (algebraMap F L))⁻¹ * g⁻¹ * P * g := by
      rw [hP]
      simp only [Matrix.mul_assoc]
      rw [inv_mul' hg, Matrix.mul_one,
        nonsing_inv_mul_cancel_left _ _ ((isUnit_iff_isUnit_det _).1 hg),
        nonsing_inv_mul_cancel_left _ _ ((isUnit_iff_isUnit_det _).1 u₀)]
    have hρW : EntriesInSubfield W (μ.ρ (fun _ => (1 : L)) s) := by
      rw [h5]; exact ((hΦW.inv.mul hgW.inv).mul hPW).mul hgW
    have hsW : ∀ p, s p ∈ W := fun p => μ.ρ_top (fun _ => (1 : L)) s p ▸ hρW _ _
    have hall := sub_top hgen W hFW (Set.union_subset
      (Set.range_subset_iff.2 fun p => hgW _ _) (Set.range_subset_iff.2 hsW))
    exact eq_top_iff.2 fun x _ => hall x
  have h1 : Algebra.trdeg K L ≤ #μ.ζ := (trdeg_le_top _ htop).trans mk_range_le
  have h2 := trdeg_add_eq F K (A := L)
  rw [hc] at h2
  have h3 : ((a ^ 2 : ℕ) : Cardinal) + (Fintype.card μ.ζ : ℕ) ≤ Algebra.trdeg F K + (Fintype.card μ.ζ : ℕ) := by
    rw [← mk_fintype, ← h2]
    exact add_le_add le_rfl h1
  exact_mod_cast card_cancel' h3
end TameTaylorWilesSystems.TameRingJordanTypes
end
section

open Matrix Cardinal

namespace TameTaylorWilesSystems.TameRingJordanTypes
variable {a : ℕ}

theorem rho_unit {K L : Type} [Field K] [Field L] (μ : Sh a) [Algebra (MvPolynomial μ.ζ K) L]
    [IsFractionRing (MvPolynomial μ.ζ K) L] :
    IsUnit (μ.ρ (fun _ => (1 : L)) fun p => algebraMap (MvPolynomial μ.ζ K) L (MvPolynomial.X p)) := by
  set P := MvPolynomial μ.ζ K
  let Z : Matrix (Fin a) (Fin a) P := μ.ρ (fun _ => 1) fun p => MvPolynomial.X p
  have h1 : Z.map (algebraMap P L) = μ.ρ (fun _ => (1 : L)) fun p => algebraMap P L (MvPolynomial.X p) := by
    have := μ.ρ_map (algebraMap P L) (fun _ => 1) (fun p => MvPolynomial.X p)
    rwa [show (algebraMap P L ∘ fun _ : ℕ => (1 : P)) = fun _ => 1 by ext; simp] at this
  let s₀ : μ.ζ → K := fun p => (1 : Matrix (Fin a) (Fin a) K) p.1.1 (μ.top p.1.2)
  let ev : P →+* K := MvPolynomial.eval s₀
  have h2 : Z.map ev = 1 := by
    have := μ.ρ_map ev (fun _ => 1) (fun p => MvPolynomial.X p)
    rw [show (ev ∘ fun _ : ℕ => (1 : P)) = fun _ => 1 by ext; simp,
      show (ev ∘ fun p : μ.ζ => (MvPolynomial.X p : P)) = s₀ from funext fun p => MvPolynomial.eval_X p] at this
    rw [this]
    exact (μ.eq_ρ (X := (1 : Matrix (Fin a) (Fin a) K)) (by simp)).symm
  have h3 : Z.det ≠ 0 := fun e => by
    have : ev Z.det = 1 := by rw [ev.map_det]; exact (congrArg det h2).trans det_one
    rw [e, map_zero] at this
    exact zero_ne_one this
  rw [← h1, isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
  have : (Z.map (algebraMap P L)).det = algebraMap P L Z.det := ((algebraMap P L).map_det Z).symm
  rw [this]
  exact fun e => h3 (IsFractionRing.injective P L (by rw [e, map_zero]))

theorem J_comm_ρ {L : Type} [Field L] (μ : Sh a) (t : μ.ζ → L) :
    μ.J L 1 * μ.ρ (fun _ => 1) t = μ.ρ (fun _ => 1) t * μ.J L 1 := by
  have := μ.ρ_comm (fun _ => (1 : L)) t
  rw [Sh.M_one, add_mul, mul_add, one_mul, mul_one] at this
  exact add_left_cancel this

theorem trUp_aux {k K L : Type} [Field k] [Field K] [Field L] [Algebra k K] [Algebra K L] [Algebra k L]
    [IsScalarTower k K L] (μ : Sh a) (B N g : Matrix (Fin a) (Fin a) K) (hg : IsUnit g)
    (hN : N * g = g * μ.J K 1) (hBN : B * N = N * B)
    (hgen : IntermediateField.adjoin k (Set.range (fun p : Fin a × Fin a => B p.1 p.2) ∪
      Set.range (fun p : Fin a × Fin a => N p.1 p.2)) = ⊤)
    (t : μ.ζ → L) (ht : IsUnit (μ.ρ (fun _ => 1) t)) (htop : IntermediateField.adjoin K (Set.range t) = ⊤)
    (hc : Algebra.trdeg K L = #μ.ζ) : Algebra.trdeg k K ≤ (a ^ 2 : ℕ) := by
  let ι : K →+* L := algebraMap K L
  set BL := B.map ι with hBL
  set NL := N.map ι with hNL
  set gL := g.map ι with hgL
  set R := μ.ρ (fun _ => (1 : L)) t with hR
  set Jm := μ.J L 1 with hJm
  have ug : IsUnit gL := hg.map ι.mapMatrix
  have eN : NL * gL = gL * Jm := by
    rw [hJm, ← μ.J_map ι, hNL, hgL, ← Matrix.map_mul, hN, Matrix.map_mul]
  have eB : BL * NL = NL * BL := by
    rw [hBL, hNL, ← Matrix.map_mul, hBN, Matrix.map_mul]
  set h := gL * R with hh
  have uh : IsUnit h := ug.mul ht
  have e1 : NL * h = h * Jm := by
    rw [hh, ← mul_assoc, eN, mul_assoc, mul_assoc, hJm, hR, J_comm_ρ]
  have e2 : Jm * h⁻¹ = h⁻¹ * NL := by
    calc Jm * h⁻¹ = h⁻¹ * (h * Jm) * h⁻¹ := by rw [← mul_assoc, inv_mul' uh, one_mul]
      _ = h⁻¹ * NL := by rw [← e1, mul_assoc, mul_assoc, mul_inv' uh, mul_one]
  set B₁ := h⁻¹ * BL * h with hB₁
  have hJB : μ.J L 1 * B₁ = B₁ * μ.J L 1 := by
    change Jm * B₁ = B₁ * Jm
    calc Jm * B₁ = (Jm * h⁻¹) * BL * h := by rw [hB₁]; simp only [mul_assoc]
      _ = h⁻¹ * (NL * BL) * h := by rw [e2]; simp only [mul_assoc]
      _ = h⁻¹ * BL * (NL * h) := by rw [← eB]; simp only [mul_assoc]
      _ = B₁ * Jm := by rw [e1, hB₁]; simp only [mul_assoc]
  set s : μ.ζ → L := fun p => B₁ p.1.1 (μ.top p.1.2) with hs
  have hρ : B₁ = μ.ρ (fun _ => 1) s := μ.eq_ρ hJB
  set T : Set L := Set.range (fun p : Fin a × Fin a => h p.1 p.2) ∪ Set.range s with hT
  have htopT : IntermediateField.adjoin k T = ⊤ := by
    set W := (IntermediateField.adjoin k T).toSubfield with hW
    have hhW : EntriesInSubfield W h := fun i j => IntermediateField.subset_adjoin _ _ (Or.inl ⟨(i, j), rfl⟩)
    have hB₁W : EntriesInSubfield W B₁ := by
      rw [hρ]; exact EntriesInSubfield.ρ μ fun p => IntermediateField.subset_adjoin _ _ (Or.inr ⟨p, rfl⟩)
    have hBW : EntriesInSubfield W BL := by
      have : BL = h * B₁ * h⁻¹ := by
        rw [hB₁]; simp only [mul_assoc]
        rw [mul_inv' uh, mul_one, mul_nonsing_inv_cancel_left _ _ ((isUnit_iff_isUnit_det _).1 uh)]
      rw [this]; exact (hhW.mul hB₁W).mul hhW.inv
    have hNW : EntriesInSubfield W NL := by
      have : NL = h * Jm * h⁻¹ := by rw [← e1, mul_assoc, mul_inv' uh, mul_one]
      rw [this]; exact (hhW.mul (EntriesInSubfield.J μ 1)).mul hhW.inv
    have hFW : ∀ x, algebraMap k L x ∈ W := (IntermediateField.adjoin k T).algebraMap_mem
    have hKW : ∀ x, ι x ∈ W := sub_top hgen (W.comap ι)
      (fun x => by
        rw [Subfield.mem_comap]
        have : ι (algebraMap k K x) = algebraMap k L x := (IsScalarTower.algebraMap_apply k K L x).symm
        rw [this]; exact hFW x)
      (Set.union_subset (Set.range_subset_iff.2 fun p => hBW p.1 p.2)
        (Set.range_subset_iff.2 fun p => hNW p.1 p.2))
    have hgW : EntriesInSubfield W gL := fun i j => hKW _
    have hRW : EntriesInSubfield W R := by
      have : R = gL⁻¹ * h := by
        rw [hh, nonsing_inv_mul_cancel_left _ _ ((isUnit_iff_isUnit_det _).1 ug)]
      rw [this]; exact hgW.inv.mul hhW
    have htW : ∀ p, t p ∈ W := fun p => μ.ρ_top (fun _ => (1 : L)) t p ▸ hRW _ _
    have hall := sub_top htop W hKW (Set.range_subset_iff.2 htW)
    exact eq_top_iff.2 fun x _ => hall x
  have h1 : Algebra.trdeg k L ≤ (a ^ 2 : ℕ) + (Fintype.card μ.ζ : ℕ) := by
    refine (trdeg_le_top _ htopT).trans ((mk_union_le _ _).trans (add_le_add (mk_range_le.trans ?_) ?_))
    · simp [pow_two]
    · exact mk_range_le.trans (mk_fintype _).le
  have h2 := trdeg_add_eq k K (A := L)
  rw [hc, mk_fintype] at h2
  rw [← h2] at h1
  exact card_cancel h1
end TameTaylorWilesSystems.TameRingJordanTypes
end
section

open Matrix Cardinal

namespace TameTaylorWilesSystems.TameRingJordanTypes

theorem trUp : TrUp := by
  intro a k K _ _ _ B N hBN hN
  rw [trdeg_adj]
  set S := Set.range (fun p : Fin a × Fin a => B p.1 p.2) ∪ Set.range (fun p : Fin a × Fin a => N p.1 p.2) with hS
  set K₀ := IntermediateField.adjoin k S with hK₀
  let ι : K₀ →+* K := algebraMap K₀ K
  have hι : Function.Injective ι := ι.injective
  let B₀ : Matrix (Fin a) (Fin a) K₀ := of fun i j => ⟨B i j, IntermediateField.subset_adjoin _ _ (Or.inl ⟨(i, j), rfl⟩)⟩
  let N₀ : Matrix (Fin a) (Fin a) K₀ := of fun i j => ⟨N i j, IntermediateField.subset_adjoin _ _ (Or.inr ⟨(i, j), rfl⟩)⟩
  have hB₀ : B₀.map ι = B := by ext i j; rfl
  have hN₀ : N₀.map ι = N := by ext i j; rfl
  have hinj : Function.Injective (fun M : Matrix (Fin a) (Fin a) K₀ => M.map ι) := Matrix.map_injective hι
  have hBN₀ : B₀ * N₀ = N₀ * B₀ := hinj (by
    change (B₀ * N₀).map ι = (N₀ * B₀).map ι
    rw [Matrix.map_mul, Matrix.map_mul, hB₀, hN₀, hBN])
  have hNa : N₀ ^ a = 0 := hinj (by
    change (N₀ ^ a).map ι = (0 : Matrix (Fin a) (Fin a) K₀).map ι
    rw [Matrix.map_pow, hN₀, hN]; ext; simp)
  obtain ⟨μ, g₀, hg₀, e⟩ := jordan N₀ hNa
  have hgen : IntermediateField.adjoin k (Set.range (fun p : Fin a × Fin a => B₀ p.1 p.2) ∪
      Set.range (fun p : Fin a × Fin a => N₀ p.1 p.2)) = ⊤ := by
    set T := Set.range (fun p : Fin a × Fin a => B₀ p.1 p.2) ∪ Set.range (fun p : Fin a × Fin a => N₀ p.1 p.2)
    have h1 : (IntermediateField.adjoin k T).map K₀.val = K₀ := by
      rw [IntermediateField.adjoin_map]
      congr 1
      ext x
      constructor
      · rintro ⟨y, (⟨p, rfl⟩ | ⟨p, rfl⟩), rfl⟩
        exacts [Or.inl ⟨p, rfl⟩, Or.inr ⟨p, rfl⟩]
      · rintro (⟨p, rfl⟩ | ⟨p, rfl⟩)
        exacts [⟨B₀ p.1 p.2, Or.inl ⟨p, rfl⟩, rfl⟩, ⟨N₀ p.1 p.2, Or.inr ⟨p, rfl⟩, rfl⟩]
    refine eq_top_iff.2 fun x _ => ?_
    have hx : (x : K) ∈ (IntermediateField.adjoin k T).map K₀.val := h1.ge x.2
    obtain ⟨y, hy, e⟩ := hx
    obtain rfl : y = x := Subtype.ext e
    exact hy
  have := trUp_aux (L := FractionRing (MvPolynomial μ.ζ K₀)) μ B₀ N₀ g₀ hg₀ e hBN₀ hgen
    (fun p => algebraMap (MvPolynomial μ.ζ K₀) _ (MvPolynomial.X p)) (rho_unit μ)
    (by simpa using gen_top (F := K₀) (σ := μ.ζ)) (trdeg_frac (F := K₀))
  push_cast at this
  exact this

theorem trLo : TrLo := by
  intro a q F _ μ Φ₀ hΦ₀ _ L _ _ _ g s
  set P := MvPolynomial (Fin a × Fin a ⊕ μ.ζ) F with hP
  let i0 : Algebra F L := ((algebraMap P L).comp MvPolynomial.C).toAlgebra
  have i1 : IsScalarTower F P L := .of_algebraMap_eq' rfl
  have hg : IsUnit g := by
    let gp : Matrix (Fin a) (Fin a) P := of fun i j => MvPolynomial.X (Sum.inl (i, j))
    have h1 : gp.map (algebraMap P L) = g := by ext i j; rfl
    let ev : P →+* F := MvPolynomial.eval (Sum.elim (fun p => (1 : Matrix (Fin a) (Fin a) F) p.1 p.2) fun _ => 0)
    have h2 : gp.map ev = 1 := by ext i j; exact MvPolynomial.eval_X _
    have h3 : gp.det ≠ 0 := fun e => by
      have : ev gp.det = 1 := by rw [ev.map_det]; exact (congrArg det h2).trans det_one
      rw [e, map_zero] at this
      exact zero_ne_one this
    rw [← h1, isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
    have : (gp.map (algebraMap P L)).det = algebraMap P L gp.det := ((algebraMap P L).map_det gp).symm
    rw [this]
    exact fun e => h3 (IsFractionRing.injective P L (by rw [e, map_zero]))
  refine trLo_aux μ Φ₀ hΦ₀ g s hg ?_ ?_
  · have : (Set.range fun i => algebraMap P L (MvPolynomial.X i)) =
        Set.range (fun p : Fin a × Fin a => g p.1 p.2) ∪ Set.range s := by
      ext x
      constructor
      · rintro ⟨i | p, rfl⟩
        exacts [Or.inl ⟨i, rfl⟩, Or.inr ⟨p, rfl⟩]
      · rintro (⟨p, rfl⟩ | ⟨p, rfl⟩)
        exacts [⟨Sum.inl p, rfl⟩, ⟨Sum.inr p, rfl⟩]
    rw [← this]
    exact gen_top
  · rw [trdeg_frac (σ := Fin a × Fin a ⊕ μ.ζ)]
    simp [pow_two]
end TameTaylorWilesSystems.TameRingJordanTypes
end
section

open Matrix IsLocalRing LocalLiftingRing CharactersWithLocalConditions AutomorphyLiftingStatement
open scoped TensorProduct

namespace TameTaylorWilesSystems.TameRingJordanTypes
def zE {l : ℕ} [Fact l.Prime] {E E' : Cf l} (h : E ≤ E') (z : OE E) : OE E' := ⟨z, h z.2.1, z.2.2⟩
def ExS {l : ℕ} [Fact l.Prime] {E : Cf l} {a : ℕ} (R : CompleteNoetherianLocalAlgebra E) (σ : Matrix (Fin a) (Fin a) R.R)
    (ν : Sh a) : Set (PolarisedDeformation.Pt R) := {x | IsConjugateToJordanModel ν ((σ - 1).map x)}

def ExQ : Prop := ∀ (l : ℕ) [Fact l.Prime] (E : Cf l) (a q : ℕ) (z : OE E) (R : CompleteNoetherianLocalAlgebra E)
  (Φ σ : Matrix (Fin a) (Fin a) R.R), IsUniversalTameLiftingPair q z R Φ σ → FiniteDimensional ℚ_[l] E → a < l →
  q ≡ 1 [MOD l] → IsUnit z → ∀ (ν : Sh a) (y : PolarisedDeformation.Pt R), y ∈ ExS R σ ν →
  ∃ Q : Ideal R.R, Q.IsPrime ∧ Q ≤ RingHom.ker y ∧ (a ^ 2 + 1 : ℕ) ≤ PolarisedDeformation.quotientKrullDim R Q ∧
    ∀ j (f g : Fin (ν.r j + 1) → Fin a), (((σ - 1) ^ j).submatrix f g).det ∈ Q

def GIrrBC : Prop := ∀ (l : ℕ) [Fact l.Prime] (E : Cf l) (a q : ℕ) (z : OE E) (R : CompleteNoetherianLocalAlgebra E)
  (Φ σ : Matrix (Fin a) (Fin a) R.R) (ν : Sh a), IsUniversalTameLiftingPair q z R Φ σ → FiniteDimensional ℚ_[l] E →
  (∀ (E' : Cf l) (h : E ≤ E') (R' : CompleteNoetherianLocalAlgebra E') (Φ' σ' : Matrix (Fin a) (Fin a) R'.R),
    FiniteDimensional ℚ_[l] E' → IsUniversalTameLiftingPair q (zE h z) R' Φ' σ' →
    (ExS R' σ' ν).Nonempty → (PolarisedDeformation.van R' (ExS R' σ' ν)).IsPrime) →
  (ExS R σ ν).Nonempty → PolarisedDeformation.IsGeometricallyIrreducibleSet R (PolarisedDeformation.V R (PolarisedDeformation.van R (ExS R σ ν)))
end TameTaylorWilesSystems.TameRingJordanTypes
end
section

open Polynomial Matrix Finset

namespace TameTaylorWilesSystems.Tc

theorem card_blk_lev {a : ℕ} (μ : TameTaylorWilesSystems.TameRingJordanTypes.Sh a) (i : μ.κ) (j : ℕ) :
    #{x | μ.blk x = i ∧ j ≤ μ.lev x} = μ.ν i - j := by
  rw [← Nat.card_Ico j (μ.ν i)]
  refine card_bij (fun x _ => μ.lev x) (fun x hx => ?_) (fun x hx y hy e => ?_) fun m hm => ?_
  · obtain ⟨h1, h2⟩ := (mem_filter.1 hx).2
    have := μ.lt x; rw [h1] at this
    exact Finset.mem_Ico.2 ⟨h2, this⟩
  · exact μ.inj _ _ ((mem_filter.1 hx).2.1.trans (mem_filter.1 hy).2.1.symm) e
  · obtain ⟨h1, h2⟩ := Finset.mem_Ico.1 hm
    obtain ⟨x, hx1, hx2⟩ := μ.ex i m h2
    exact ⟨x, by simp [hx1, hx2, h1], hx2⟩

theorem r_eq {a : ℕ} (μ : TameTaylorWilesSystems.TameRingJordanTypes.Sh a) (j : ℕ) : μ.r j = ∑ i, (#{x | μ.blk x = i} - j) := by
  have h0 : ∀ i, #{x | μ.blk x = i} = μ.ν i := fun i => by
    simpa using card_blk_lev μ i 0
  rw [TameTaylorWilesSystems.TameRingJordanTypes.Sh.r, card_eq_sum_card_fiberwise (f := μ.blk) (t := univ) (fun _ _ => mem_univ _)]
  refine sum_congr rfl fun i _ => ?_
  rw [h0, ← card_blk_lev μ i j, filter_filter]
  congr 1; ext x; simp [and_comm]

theorem one_add_X_pow (R : Type) [CommRing R] (q : ℕ) :
    ∃ s : R[X], (1 + X) ^ q = 1 + C (q : R) * X + X ^ 2 * s := by
  have : (X : R[X]) ^ 2 ∣ (1 + X) ^ q - 1 - C (q : R) * X := by
    rw [X_pow_dvd_iff]
    intro d hd
    interval_cases d <;> simp [coeff_one_add_X_pow R, coeff_one, coeff_C_mul_X, coeff_C_mul, coeff_X]
  obtain ⟨s, hs⟩ := this
  exact ⟨s, by linear_combination hs⟩

theorem rel {R : Type} [CommRing R] {a : ℕ} (Φ σ : Matrix (Fin a) (Fin a) R) (q : ℕ)
    (h : Φ * σ = σ ^ q * Φ) : ∃ s : R[X], Φ * (σ - 1) = aeval (σ - 1) (C (q : R) * X + X ^ 2 * s) * Φ := by
  obtain ⟨s, hs⟩ := one_add_X_pow R q
  refine ⟨s, ?_⟩
  have e : aeval (σ - 1) ((1 + X : R[X]) ^ q) = σ ^ q := by simp
  rw [hs, map_add, map_add, map_one] at e
  rw [mul_sub, mul_one, h, ← e]
  simp only [map_add, add_mul, one_mul]
  abel
end TameTaylorWilesSystems.Tc
end
section

open LocalLiftingRing IsLocalRing

namespace TameTaylorWilesSystems.TameLiftingRingPresentation
variable {l : ℕ} [Fact l.Prime] {E : Cf l}

structure IsRootOfUnityRing (b : ℕ) (T : CompleteNoetherianLocalAlgebra E) (y : T.R) : Prop where
  mem : y ∈ maximalIdeal T.R
  rel : (1 + y) ^ l ^ b = 1
  up : ∀ (A : CompleteNoetherianLocalAlgebra E) (ζ : A.R), ζ - 1 ∈ maximalIdeal A.R → ζ ^ l ^ b = 1 →
    ∃! f : T.R →ₐ[OE E] A.R, f y = ζ - 1
  tf : PolarisedDeformation.QuotientEllTorsionFree T ⊥
  kd0 : PolarisedDeformation.quotientKrullDim T (PolarisedDeformation.lam T) ≤ (0 : ℕ)
  pts : ∀ x : PolarisedDeformation.Pt T, PolarisedDeformation.IsGeometricallyIrreducibleSet T {x} ∧ (1 : ℕ) ≤ PolarisedDeformation.quotientKrullDim T (PolarisedDeformation.van T {x})

def TEx : Prop := ∀ (l : ℕ) [Fact l.Prime] (E : Cf l) (b : ℕ), FiniteDimensional ℚ_[l] E →
  ∃ (T : CompleteNoetherianLocalAlgebra E) (y : T.R), IsRootOfUnityRing b T y

def Clauses : Prop := ∀ (l : ℕ) [Fact l.Prime] (E : Cf l) (b n : ℕ) (T : CompleteNoetherianLocalAlgebra E) (y : T.R) (R : CompleteNoetherianLocalAlgebra E)
  (f : ∀ _ : Unit, T.R →ₐ[OE E] R.R) (x : Fin (n ^ 2) → R.R), FiniteDimensional ℚ_[l] E → IsRootOfUnityRing b T y →
  PolarisedDeformation.IsCop (fun _ : Unit => T) (n ^ 2) R f x →
  FSmooth E R.R ∧ PolarisedDeformation.quotientKrullDim R (PolarisedDeformation.lam R) ≤ (n ^ 2 : ℕ) ∧ PolarisedDeformation.QuotientEllTorsionFree R ⊥ ∧
  (∀ z, PolarisedDeformation.IsGeometricallyIrreducibleSet R (PolarisedDeformation.Comp R ⊥ z) ∧ (n ^ 2 + 1 : ℕ) ≤ PolarisedDeformation.quotientKrullDim R (PolarisedDeformation.van R (PolarisedDeformation.Comp R ⊥ z))) ∧
  (b = 0 → IsPowerSeriesRing E R.R (n ^ 2)) ∧
  ∀ z z' : PolarisedDeformation.Pt R, z (f () y) = 0 → z' (f () y) = 0 → z' ∈ PolarisedDeformation.Comp R ⊥ z
end TameTaylorWilesSystems.TameLiftingRingPresentation
end
section

open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing

namespace TameTaylorWilesSystems.FontaineLaffailleLifts.T
def Glue : Prop := ∀ (l n : ℕ) [Fact l.Prime] (E : LocalLiftingRing.Cf l) (H : Subgroup G) (ρb : Rep n (kl l))
  (R : CompleteNoetherianLocalAlgebra E) (ρ : Rep n R.R) (A : Type) [CommRing A] [Algebra (LocalLiftingRing.OE E) A] (I : Ideal A)
  (σ : ∀ N : ℕ, Rep n (A ⧸ I ^ (N + 1))), FiniteDimensional ℚ_[l] E → IsClosed (H : Set G) →
  IsUniv E H ρb R ρ → IsAdicComplete I A → (∀ o : LocalLiftingRing.OE E, ‖(o : Ql l)‖ < 1 → algebraMap _ A o ∈ I) →
  (∀ N, IsLift E H ρb (I.map (Ideal.Quotient.mk (I ^ (N + 1)))) (σ N)) →
  (∀ N, ∀ g ∈ H, push (Ideal.Quotient.factor (Ideal.pow_le_pow_right (Nat.le_succ (N + 1)))) (σ (N + 1)) g = σ N g) →
  ∃ f : R.R →ₐ[LocalLiftingRing.OE E] A, (∀ r ∈ maximalIdeal R.R, f r ∈ I) ∧
    ∀ N, ∀ g ∈ H, push ((Ideal.Quotient.mk (I ^ (N + 1))).comp (f : R.R →+* A)) ρ g = σ N g
def PointDeterminedByRep : Prop := ∀ (l n : ℕ) [Fact l.Prime] (E : LocalLiftingRing.Cf l) (H : Subgroup G) (ρb : Rep n (kl l))
  (R : CompleteNoetherianLocalAlgebra E) (ρ : Rep n R.R), FiniteDimensional ℚ_[l] E → IsClosed (H : Set G) → IsUniv E H ρb R ρ →
  ∀ x y : R.R →ₐ[LocalLiftingRing.OE E] Ql l, (∀ g ∈ H, push (x : R.R →+* Ql l) ρ g = push (y : R.R →+* Ql l) ρ g) → x = y

def GIrrPull : Prop := ∀ (l : ℕ) [Fact l.Prime] (E E' : LocalLiftingRing.Cf l) (le : E ≤ E') (R : CompleteNoetherianLocalAlgebra E) (S : CompleteNoetherianLocalAlgebra E')
  (f : R.R →+* S.R) (Z : Set (PolarisedDeformation.Pt R)),
  (∀ o : LocalLiftingRing.OE E, f (algebraMap _ R.R o) = algebraMap (LocalLiftingRing.OE E') S.R
    ⟨(o : Ql l), LocalLiftingRing.mem_coefficientRing_iff.2 ⟨le (LocalLiftingRing.mem_coefficientRing_iff.1 o.2).1, (LocalLiftingRing.mem_coefficientRing_iff.1 o.2).2⟩⟩) →
  PolarisedDeformation.IsGeometricallyIrreducibleSet S Set.univ → (∀ z : PolarisedDeformation.Pt S, ∃ y ∈ Z, ∀ r, y r = z (f r)) →
  (∀ y ∈ Z, ∃ z : PolarisedDeformation.Pt S, ∀ r, y r = z (f r)) → PolarisedDeformation.IsGeometricallyIrreducibleSet R Z

def PsPt : Prop := ∀ (l : ℕ) [Fact l.Prime] (E : LocalLiftingRing.Cf l) (fd : FiniteDimensional ℚ_[l] E) (σ : Type) [Finite σ],
  (∀ z : PolarisedDeformation.Pt (LocalLiftingRing.A.mvPowerSeriesCompleteLocal fd σ), ∃ (E' : PadicHodge.PadicCoeffField l) (w : (LocalLiftingRing.A.mvPowerSeriesCompleteLocal fd σ).R →+* PadicHodge.OE E'), E ≤ E' ∧
    FiniteDimensional ℚ_[l] E' ∧ ∀ s, ((w s : PadicHodge.OE E') : Ql l) = z s) ∧
  ∀ (E' : PadicHodge.PadicCoeffField l) (a : σ → PadicHodge.OE E'), E ≤ E' → FiniteDimensional ℚ_[l] E' → (∀ i, ‖((a i : PadicHodge.OE E') : Ql l)‖ < 1) →
    ∃ w : (LocalLiftingRing.A.mvPowerSeriesCompleteLocal fd σ).R →+* PadicHodge.OE E', (∀ i, w (MvPowerSeries.X i) = a i) ∧
      ∀ o : LocalLiftingRing.OE E, ((w (algebraMap _ _ o) : PadicHodge.OE E') : Ql l) = o
end TameTaylorWilesSystems.FontaineLaffailleLifts.T
end
section

open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing LocalLiftingRing.A IsLocalRing Filter

namespace TameTaylorWilesSystems.FontaineLaffailleLifts

theorem pointDeterminedByRep_holds : T.PointDeterminedByRep := fun l n _ E H ρb R ρ fd hH u x y e => by
  ext r
  obtain ⟨-, ⟨c, c1, hc⟩, -⟩ := LocalLiftingRing.ptInt l E R x fd
  obtain ⟨-, ⟨d, d1, hd⟩, -⟩ := LocalLiftingRing.ptInt l E R y fd
  have k : ∀ N : ℕ, ‖x r - y r‖ ≤ |c| ^ N + |d| ^ N := fun N => by
    obtain ⟨b, hb, hr⟩ := (LocalLiftingRing.extendedUniversalProperty_holds l n E H ρb R ρ fd hH u).1 r N
    have : x b = y b := by
      refine (Algebra.adjoin_le (S := AlgHom.equalizer x y) ?_) hb
      rintro _ ⟨g, hg, i, j, rfl⟩
      exact congrArg (fun M : GL (Fin n) (Ql l) => M.val i j) (e g hg)
    have z : x r - y r = x (r - b) - y (r - b) := by simp [this]
    rw [z]
    refine (norm_sub_le _ _).trans (add_le_add ((hc N _ hr).trans ?_) ((hd N _ hr).trans ?_)) <;>
      rw [← abs_pow] <;> exact le_abs_self _
  have n1 : ∀ {x : R.R →ₐ[OE E] Ql l} {c : ℝ}, c < 1 →
      (∀ N : ℕ, ∀ r ∈ maximalIdeal R.R ^ N, ‖x r‖ ≤ c ^ N) → |c| < 1 := fun c1 h =>
    abs_lt.2 ⟨by have := h 1 0 (zero_mem _); simp at this; linarith, c1⟩
  have := ge_of_tendsto' ((tendsto_pow_atTop_nhds_zero_of_lt_one (abs_nonneg _) (n1 c1 hc)).add
    (tendsto_pow_atTop_nhds_zero_of_lt_one (abs_nonneg _) (n1 d1 hd))) k
  exact sub_eq_zero.1 (norm_le_zero_iff.1 (by simpa using this))

theorem glue : T.Glue := fun l n _ E H ρb R ρ A _ _ I σ fd _ hU hc lam hl hσ => by
  have hq : ∀ {m N : ℕ} (h : m ≤ N), I ^ (N + 1) ≤ I ^ (m + 1) := fun h =>
    Ideal.pow_le_pow_right (Nat.succ_le_succ h)
  choose f h1 h2 _ using fun N => universal_property_nilpotent_ideal fd hU (map_mk_pow I (N + 1))
    (fun o ho => Ideal.mem_map_of_mem (Ideal.Quotient.mk (I ^ (N + 1))) (lam o ho)) (hl N)
  have hs : ∀ {m N : ℕ} (h : m ≤ N), ∀ g ∈ H,
      push (Ideal.Quotient.factor (hq h)) (σ N) g = σ m g := by
    intro m N h
    induction N, h using Nat.le_induction with
    | base =>
      intro g _
      ext i j
      obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective ((σ m g).val i j)
      simp only [push_val, ← ha]
      rfl
    | succ N h ih =>
      intro g hg
      refine Eq.trans ?_ (ih g hg)
      ext i j
      have e := congrArg (fun M : GL (Fin n) _ => M.val i j) (hσ N g hg)
      obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective ((σ (N + 1) g).val i j)
      simp only [push_val, ← ha] at e ⊢
      rw [← e]
      rfl
  have hf : ∀ {m N : ℕ} (h : m ≤ N),
      (Ideal.Quotient.factorₐ (OE E) (hq h)).comp (f N) = f m := by
    intro m N h
    have := compl_nil (map_mk_pow I (m + 1))
    refine nil_uniq fd hU (𝔟 := I.map (Ideal.Quotient.mk (I ^ (m + 1)))) (fun r hr => ?_) (h1 m)
      fun g hg => ?_
    · obtain ⟨a, ha, e⟩ := (Ideal.mem_map_iff_of_surjective _ Ideal.Quotient.mk_surjective).1
        (h1 N r hr)
      rw [AlgHom.comp_apply, ← e]
      exact Ideal.mem_map_of_mem _ ha
    · have := congrArg (Matrix.GeneralLinearGroup.map (Ideal.Quotient.factor (hq h))) (h2 N g hg)
      exact (Eq.trans this (hs h g hg)).trans (h2 m g hg).symm
  let F : ∀ N, R.R →ₐ[OE E] A ⧸ I ^ N := fun N =>
    (Ideal.Quotient.factorₐ (OE E) (Ideal.pow_le_pow_right (Nat.le_succ N))).comp (f N)
  have hF : ∀ {m N : ℕ} (h : m ≤ N),
      (Ideal.Quotient.factorₐ (OE E) (Ideal.pow_le_pow_right h)).comp (F N) = F m := by
    intro m N h
    refine AlgHom.ext fun r => ?_
    change _ = Ideal.Quotient.factorₐ (OE E) (Ideal.pow_le_pow_right (Nat.le_succ m)) (f m r)
    rw [← hf h]
    obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective (f N r)
    simp only [F, AlgHom.comp_apply, ← ha]
    rfl
  have hL : ∀ N r, Ideal.Quotient.mk (I ^ (N + 1)) (IsAdicComplete.liftAlgHom I F hF r) = f N r :=
    fun N r => (IsAdicComplete.mk_liftAlgHom I F hF (N + 1) r).trans
      (AlgHom.congr_fun (hf (Nat.le_succ N)) r)
  refine ⟨IsAdicComplete.liftAlgHom I F hF, fun r hr => ?_, fun N g hg => ?_⟩
  · have h0 : Ideal.map (Ideal.Quotient.mk (I ^ (0 + 1))) I = ⊥ :=
      (pow_one _).symm.trans (map_mk_pow I 1)
    have := h1 0 r hr
    rw [h0, Ideal.mem_bot, ← hL, Ideal.Quotient.eq_zero_iff_mem] at this
    simpa using this
  · refine Eq.trans ?_ (h2 N g hg)
    ext i j
    exact hL N _
end TameTaylorWilesSystems.FontaineLaffailleLifts
end
