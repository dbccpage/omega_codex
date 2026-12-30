import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Blocks.Rank.Characters
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Blocks.Rank.TateGaloisCohomology
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Blocks.FiniteComplex
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Blocks.Shapiro
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Blocks.Divisor
import Gln.ArtinConjecture.SolubleLayers.Algebra.PluckerCharts.Rank
open Filter Topology
noncomputable section
namespace ArtinSoluble.L.Blk.BlockBundleRank
variable {p : ℕ} [Fact p.Prime] {K : PField p} [FiniteDimensional ℚ_[p] K] {R C : Type}
  [NormedCommRing R] [NormedAlgebra (PadicAlgCl p) R] [NormOneClass R] [IsUltrametricDist R] [CompleteSpace R]
  [NormedField C] [NormedAlgebra (PadicAlgCl p) C] [IsUltrametricDist C] [CompleteSpace C]
open Module
open scoped Classical

def h0 (δ : Kˣ →ₜ* Cˣ) : ℕ := if AvoidsH0Collisions δ then 0 else 1
def Top (δ : Kˣ →ₜ* Cˣ) : Prop := ∃ u, 0 < ord u ∧ 1 < ‖(δ u : C)‖

theorem count_aux {k V : Type} [Field k] [AddCommGroup V] [Module k V] {a b c : ℕ} {A : Matrix (Fin b) (Fin a) k} {B : Matrix (Fin c) (Fin b) k} (h : B * A = 0)
    (κ : LinearMap.ker B.mulVecLin →ₗ[k] V) (s : Function.Surjective κ) (z : ∀ x, κ x = 0 ↔ ∃ y, A.mulVec y = x.1) : finrank k V + A.rank + B.rank = b := by
  have h1 := κ.finrank_range_add_finrank_ker
  have h2 := B.mulVecLin.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.2 s, finrank_top, show LinearMap.ker κ = (LinearMap.range A.mulVecLin).comap (Submodule.subtype _) from Submodule.ext z,
    (Submodule.comapSubtypeEquivOfLe (by rintro _ ⟨x, rfl⟩; simp [h])).finrank_eq] at h1
  rw [finrank_fin_fun] at h2; unfold Matrix.rank; omega

theorem rank_idem {k : Type} [Field k] {c : ℕ} {e : Matrix (Fin c) (Fin c) k} (h : e * e = e) : e.rank + (1 - e).rank = c := by
  have := e.mulVecLin.finrank_range_add_finrank_ker
  rwa [finrank_fin_fun, show LinearMap.ker e.mulVecLin = LinearMap.range (1 - e).mulVecLin from
    le_antisymm (fun x hx => ⟨x, by simpa [Matrix.sub_mulVec] using hx⟩) (by rintro _ ⟨x, rfl⟩; simp [Matrix.mulVec_sub, mul_sub, h])] at this

theorem exists_rank_le {A k ι : Type} [CommRing A] [Field k] {f : A →+* k} {g : ι → A →+* k} (h : ∀ a, (∀ i, g i a = 0) → f a = 0) {a b : ℕ}
    (M : Matrix (Fin a) (Fin b) A) : ∃ i, (M.map f).rank ≤ (M.map (g i)).rank := by
  obtain ⟨x, y, n⟩ := (Charts.le_rank_iff (M.map f) _).1 le_rfl
  exact (not_forall.1 (mt (h _) ((f.map_det (M.submatrix x y)).trans_ne n))).imp fun i h => (Charts.le_rank_iff _ _).2 ⟨x, y, by rwa [RingHom.map_det] at h⟩

theorem norm_facts {A B : Type} [NormedField A] [NormedField B] [NormedAlgebra ℚ_[p] A] [NormedAlgebra ℚ_[p] B] [FiniteDimensional ℚ_[p] B] (j : A →ₐ[ℚ_[p]] B) :
    letI := j.toAlgebra; ∃ d, finrank ℚ_[p] A * d = finrank ℚ_[p] B ∧ (∀ u : B, Algebra.norm ℚ_[p] (Algebra.norm A u) = Algebra.norm ℚ_[p] u) ∧
      Algebra.norm A (p : B) = p ^ d ∧ Continuous (Algebra.norm A : B → A) := by
  let _ := j.toAlgebra
  have := Module.Finite.right ℚ_[p] A B
  refine ⟨_, finrank_mul_finrank _ A B, fun _ => Algebra.norm_norm, by rw [← map_natCast (algebraMap A B), Algebra.norm_algebraMap], ?_⟩
  exact ((Algebra.leftMulMatrix (finBasis A B)).toLinearMap.restrictScalars ℚ_[p]).continuous_of_finiteDimensional.matrix_det.congr fun x => (Algebra.norm_eq_matrix_det (finBasis A B) x).symm

variable (hp : p ≠ 2) {δ δ' : Kˣ →ₜ* Cˣ} {k : Emb p K → ℕ}
include hp

theorem finite_H (δ : Kˣ →ₜ* Cˣ) : Module.Finite C (H δ) := (nonempty_model hp (ofChar δ)).elim fun M => .of_surjective _ (M.surj (.refl _))

theorem count {Δ : Kˣ →ₜ* Rˣ} (M : Model (ofChar Δ)) {f : R →+* C} (s : Spec f Δ δ) :
    (finrank C (H δ) + (M.d₀.map f).rank + (M.d₁.map f).rank = M.b ∧ (M.d₀.map f).rank + h0 δ = M.a ∧ (M.d₁.map f).rank ≤ (M.e.map f).rank ∧
      (M.e.map f).rank + ((1 - M.e).map f).rank = M.c) ∧ (Top δ → (M.e.map f).rank ≤ (M.d₁.map f).rank) := by
  refine ⟨⟨count_aux (by rw [← Matrix.map_mul, M.d_d]; simp) _ (M.surj s.over) (M.κ_eq_zero s.over), ?_, ?_, ?_⟩, fun ⟨u, h1, h2⟩ => ?_⟩
  · have := (M.d₀.map f).mulVecLin.finrank_range_add_finrank_ker
    rwa [finrank_fin_fun, (M.h0 s.over).some.finrank_eq, finrank_eq_of_rank_eq (n := h0 δ) ((rank_h0 hp δ).trans (by simp [h0]))] at this
  · rw [← M.e_d, Matrix.map_mul]; exact Matrix.rank_mul_le_left _ _
  · rw [Matrix.map_sub _ f.map_sub, Matrix.map_one _ f.map_zero f.map_one]; exact rank_idem (by rw [← Matrix.map_mul, M.e_e])
  · obtain ⟨w, rfl⟩ := recip_surjective u
    obtain ⟨Y, e⟩ := M.top s.over (.inl ⟨w⁻¹, by simpa [ord_recip] using h1, by simpa using inv_lt_one_of_one_lt₀ h2⟩)
    rw [← e]; exact Matrix.rank_mul_le_left _ _

theorem linked (h : Shift k δ' δ) (l : ∀ σ, Pos δ' σ → Pos δ σ) : finrank C (H δ') = finrank C (H δ) := by
  have F : Frame K := (nonempty_frame _ hp).some
  refine (LinearEquiv.ofBijective _ (F.shift_bijective hp h ?_)).finrank_eq
  simp only [wtPoly, isUnit_iff_ne_zero, Finset.prod_ne_zero_iff, Finset.mem_range]
  intro σ _ i hi e
  have := l σ
  rw [pos_iff (n := k σ - i) (by rw [h.wt_eq]; push_cast; linear_combination e), pos_iff (n := -i) (by push_cast; linear_combination e)] at this
  omega

theorem finrank_le (F : Frame K) (h : Shift k δ' δ) (s : Finset (Emb p K)) (hs : ∀ σ ∉ s, k σ = 0) :
    finrank C (H δ') ≤ finrank C (LinearMap.range (F.shift h)) + s.card := by
  have := finite_H hp δ'
  rw [← (F.shift h).finrank_range_add_finrank_ker, add_le_add_iff_left, F.ker_shift hp h fun _ _ _ => (em _).imp_right Ne.isUnit]
  refine (Submodule.finrank_mono (Submodule.span_mono ?_)).trans ((finrank_span_finset_le_card (R := C) (s.image (F.exp δ'))).trans Finset.card_image_le)
  rw [Finset.coe_image]
  exact Set.image_mono fun σ a => by_contra fun n => a.2 (by simpa [Pos, h.wt_eq, hs σ n] using a.1)

variable [HasQuad K]

theorem line (δ : Kˣ →ₜ* Cˣ) (E : Subalgebra (PadicAlgCl p) C) (hE : ∀ u : Kˣ, ‖(u : K)‖ = 1 → (δ u : C) ∈ E) : finrank ℚ_[p] K + h0 δ ≤ finrank C (H δ) ∧
    (Top δ ∨ E = ⊥ ∧ δ (P K) ∉ Close p C → finrank C (H δ) ≤ finrank ℚ_[p] K + h0 δ) := by
  have V : Val K := Classical.ofNonempty
  have hE' : ∀ g, (δ g / δ V.ϖ ^ V.v g).1 ∈ E := fun g => by simpa only [map_div, map_zpow] using hE _ (V.unit g)
  obtain ⟨c, c1, c2⟩ : ∃ c ∈ U1 C, ∀ z : C, IsOfFinOrder z → c * z ≠ 1 ∧ c * z ≠ (X C 1 * Abs K C : Kˣ →ₜ* Cˣ) V.ϖ := by
    have := charZero_of_injective_algebraMap (algebraMap (PadicAlgCl p) C).injective
    obtain ⟨c, m, n⟩ : ∃ c ∈ U1 C, ¬ IsOfFinOrder c.1 := ⟨.mk0 _ (Nat.cast_add_one_ne_zero p), by simpa [U1, norm_p] using inv_lt_one_of_one_lt₀ (one_lt_p p), fun h => by
      obtain ⟨n, n0, h⟩ := h.exists_pow_eq_one
      rw [Units.val_mk0] at h; norm_cast at h; simp [n0.ne', NeZero.ne] at h⟩
    have t : ∀ {x z y : C}, IsOfFinOrder z → IsOfFinOrder y → x * z = y → IsOfFinOrder x := fun a b e =>
      a.exists_pow_eq_one.elim fun n h => .of_pow (n := n) (by simpa only [← e, mul_pow, h.2, mul_one] using b.pow (n := n)) h.1.ne'
    by_contra! H
    obtain ⟨a, a1, a2⟩ := H c m
    obtain ⟨b, b1, b2⟩ := H _ (pow_mem m 2)
    rw [Units.val_pow_eq_pow_val] at b2
    exact n (t b1 a1 (mul_left_cancel₀ c.ne_zero (by rw [a2 (mt (t a1 .one) n), ← b2 fun e => n ((t b1 .one e).of_pow two_ne_zero)]; ring)))
  obtain ⟨A, _, _, _, _, _, Δ, π, ev, cπ, cev, hπ, hev, id⟩ := exists_line δ V.v V.mul V.near E _ (c / δ V.ϖ) hE'
  replace id := id C (.id _ _) fun _ => le_rfl
  obtain ⟨M⟩ := nonempty_model hp (ofChar Δ)
  obtain ⟨a1, a2⟩ := count hp M (f := π.toRingHom) ⟨IsLin.isHom π.commutes cπ, hπ⟩
  have gal : ∀ ζ, finrank ℚ_[p] K + M.a + (M.d₁.map (ev ζ).toRingHom).rank = M.b ∧ (M.d₁.map (ev ζ).toRingHom).rank + ((1 - M.e).map (ev ζ).toRingHom).rank ≤ M.c := fun ζ => by
    obtain ⟨χ, s⟩ : ∃ χ, Spec (ev ζ).toRingHom Δ χ := ⟨_, (IsLin.isHom (ev ζ).commutes (cev ζ)).spec Δ⟩
    have e : (χ V.ϖ : C) = c * algebraMap _ C ζ.1 := (s.eq _).symm.trans ((hev ζ _ V.one).trans (by rw [← Units.val_mul, mul_div_cancel]))
    have z : IsOfFinOrder (algebraMap _ C ζ.1) := (algebraMap _ C).toMonoidHom.isOfFinOrder ζ.2
    obtain ⟨n, n0, hn⟩ := z.exists_pow_eq_one
    have u1 : χ (V.ϖ ^ n) ∈ U1 C := by rw [show χ (V.ϖ ^ n) = c ^ n from Units.ext (by simp [e, mul_pow, hn])]; exact pow_mem c1 n
    have n1 : χ ≠ X C 0 := fun h => (c2 _ z).1 (by simp [← e, h, X_val, mono])
    have r := finrank_gal hp ⟨_, mt ord_eq_zero.2 (by simp [ord_pow, n0.ne', V.pos.ne']), u1⟩ (avoids0.2 n1)
    rw [if_pos (avoids2.2 fun h => (c2 _ z).2 (by rw [← e, h]))] at r
    have r0 : h0 χ = 0 := if_pos fun m hm => avoids0.2 fun h => n1 (by
      have one : ∀ u (n : ℕ), 0 < n → χ (u ^ n) ∈ U1 C → ‖(χ u : C)‖ = 1 := fun u n n0 (h : ‖(χ (u ^ n) : C) - 1‖ < 1) => by
        have := IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm (h.trans_eq (norm_one (α := C)).symm).ne
        rw [sub_add_cancel, norm_one, max_eq_right h.le] at this
        exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) n0.ne').1 (by simpa using this)
      have t := (LocalCharacterWeights.tendsto_val χ).eventually (eventually_norm_sub_lt 1 one_pos)
      rw [Units.isEmbedding_val₀.nhds_eq_comap, eventually_comap] at t
      obtain ⟨j, j0, hj⟩ := exists_pow_mem (V.unit (P K)) t
      have := one _ j j0 (hj _ (Units.val_pow_eq_pow_val _ _))
      rw [map_div, map_zpow, Units.val_div_eq_div_val, Units.val_zpow_eq_zpow_val, norm_div, norm_zpow, one _ n n0 u1, one_zpow, div_one, h, X_P, norm_zpow, norm_p,
        zpow_eq_one_iff_right₀ (by simp) (inv_ne_one.2 (one_lt_p p).ne'), Fintype.sum_eq_zero_iff_of_nonpos hm] at this
      rw [h, this])
    have := (count hp M s).1; omega
  have le := @exists_rank_le A C _ _ _ π.toRingHom (fun ζ => (ev ζ).toRingHom) fun a => (id a).1
  refine ⟨(le M.d₁).elim fun ζ h => by have := gal ζ; omega, ?_⟩
  rintro (t | ⟨rfl, n⟩)
  · obtain ⟨ζ, h⟩ := le (1 - M.e)
    have := gal ζ; have := a2 t; omega
  · obtain ⟨x, hx⟩ := Algebra.mem_bot.1 (hE' (P K))
    have m : δ (P K) / δ V.ϖ ^ V.v (P K) ∈ Close p C := mem_close (c := -x) (by rw [map_neg, hx, add_neg_cancel, norm_zero]; exact Units.norm_pos _)
    obtain ⟨-, h⟩ := exists_rank_le (g := fun _ : Unit => π.toRingHom) (f := (ev ⟨1, .one⟩).toRingHom) (fun a z => (id a).2 rfl (fun c => not_lt.1 fun h =>
      n (by simpa using mul_mem m (zpow_mem (mem_close h) (V.v (P K))))) (z ())) M.d₁
    have := gal ⟨1, .one⟩; omega

theorem of_not_pos {σ : Emb p K} (n : ¬ Pos δ σ) : finrank C (H δ) ≤ finrank ℚ_[p] K + h0 δ := by
  obtain ⟨j, hj⟩ := exists_pow_lt_of_lt_one (δ (P K)).norm_pos (inv_lt_one_of_one_lt₀ (one_lt_p p))
  obtain ⟨χ, s⟩ := exists_down δ (Pi.single σ j)
  have l : ∀ τ, Pos δ τ → Pos χ τ := fun τ h => by simpa [Pos, s.wt_eq, show τ ≠ σ from fun e => n (e ▸ h)] using h
  rw [shift_P s, norm_mul, norm_pow, norm_p, Fintype.sum_pi_single'] at hj
  rw [linked hp s l]
  refine ((line hp χ ⊤ (by simp)).2 (.inl ⟨P K, by simp [ord_P, finrank_pos], lt_of_mul_lt_mul_right ((one_mul _).trans_lt hj) (by positivity)⟩)).trans ?_
  suffices AvoidsH0Collisions δ → AvoidsH0Collisions χ by unfold h0; split_ifs <;> first | omega | tauto
  refine fun h m hm => avoids0.2 fun e => ?_
  have e' := shift_iff.1 s
  rw [e, ← X_add] at e'
  exact avoids0.1 (h _ fun τ => not_lt.1 fun h => (hm τ).not_gt ((pos_iff_exponent_pos e).1 (l τ ((pos_iff_exponent_pos e').2 h)))) e'

theorem of_int (w : ∀ σ : Emb p K, wt δ σ = 1) (o : ∀ m, δ ≠ X C m * Abs K C) {n : ℕ} {j : ℤ} (n0 : 0 < n) (h : ‖((δ (P K) : C) / p ^ j) ^ n - 1‖ < 1) :
    finrank C (H δ) ≤ finrank ℚ_[p] K := by
  have F : Frame K := (nonempty_frame _ hp).some
  have := charZero_of_injective_algebraMap (algebraMap (PadicAlgCl p) C).injective
  obtain ⟨σ, τ, ne⟩ := exists_two (K := K)
  obtain ⟨k, r, k0, rfl⟩ : ∃ k r : ℕ, 0 < k ∧ j = k - r := ⟨j.toNat + 1, (-j).toNat + 1, by omega⟩
  obtain ⟨δ₁, s₁⟩ := exists_up δ (Pi.single τ r)
  obtain ⟨χ, s⟩ := exists_down δ₁ (Pi.single σ k)
  obtain ⟨ψ, e⟩ : ∃ ψ, χ * ψ = X C 1 * Abs K C := ⟨_, mul_div_cancel _ _⟩
  obtain ⟨ψ', s'⟩ := exists_down ψ (Pi.single σ k)
  have ws : wt χ σ + k = 1 := by simpa [w, ne] using (s.wt_eq σ).symm.trans (s₁.wt_eq σ)
  have np : ¬ Pos χ σ := by rw [pos_iff (n := 1 - k) (by push_cast; linear_combination ws)]; omega
  have pt : Pos χ τ := ⟨1 + r, by omega, by simpa [w, ne] using (s.wt_eq τ).symm.trans (s₁.wt_eq τ)⟩
  have n0χ : AvoidsH0Collisions χ := fun m hm => avoids0.2 fun e => (hm τ).not_gt ((pos_iff_exponent_pos e).1 pt)
  have wψ : wt ψ σ = k := add_left_cancel (a := wt χ σ) (by rw [ws, ← wt_mul', e, wt_mul', wt_X, wt_Abs]; simp)
  have ns : LinearMap.range (F.shift s) ≠ ⊤ := fun su => by
    have eP : (χ (P K) : C) = δ (P K) / p ^ (k - r : ℤ) := by
      rw [zpow_sub₀ (NeZero.ne _), div_div_eq_mul_div, eq_div_iff (by simp [NeZero.ne])]; simpa using (shift_P s).symm.trans (shift_P s₁)
    have inj := shift_dual F hp ⟨P K ^ n, mt ord_eq_zero.2 (by simp [ord_pow, ord_P, n0.ne', finrank_pos.ne']), by rwa [map_pow, Units.val_pow_eq_pow_val, eP]⟩
      (n0χ 0 fun _ => le_rfl) (avoids2.2 fun e => np ((pos2 e).2 one_pos)) (fun u => by rw [← mul_val, e, mul_val, X_val, Abs_val, map_mul]) s s' (LinearMap.range_eq_top.1 su)
    refine ((F.exp_independent hp (δ := ψ) (Set.singleton_nonempty σ) (by rintro _ rfl; exact ⟨k, k0, wψ⟩)).2 fun m _ => avoids0.2 fun h => ?_).ne_zero (i := σ) rfl
      ((LinearMap.ker_eq_bot.2 inj).le ?_)
    · refine o (1 - m + (fun i => ((Pi.single σ k : _ → ℕ) i : ℤ)) - fun i => ((Pi.single τ r : _ → ℕ) i : ℤ)) ?_
      rw [X_sub, X_add, X_sub, div_mul_eq_mul_div, mul_right_comm, div_mul_eq_mul_div (X C 1), ← e, h, mul_div_cancel_right, ← shift_iff.1 s, shift_iff.1 s₁, mul_div_cancel_right]
    · rw [F.ker_shift hp s' fun _ _ _ => (em _).imp_right Ne.isUnit]
      exact Submodule.subset_span ⟨σ, ⟨⟨k, k0, wψ⟩, by rw [pos_iff (n := 0) (by simpa [wψ] using s'.wt_eq σ)]; omega⟩, rfl⟩
  have := finite_H hp χ
  have a := Submodule.finrank_lt ns
  have b := of_not_pos hp np
  have c := finrank_le hp F s {σ} (by simp +contextual)
  have d := linked hp s₁ fun i _ => ⟨1, one_pos, by simp [w]⟩
  rw [h0, if_pos n0χ] at b; rw [Finset.card_singleton] at c; omega

omit hp [HasQuad K] in
theorem prod_emb (u : K) : ∏ σ : Emb p K, σ u ^ (1 : Emb p K → ℕ) σ = algebraMap ℚ_[p] _ (Algebra.norm ℚ_[p] u) := by
  rw [Algebra.norm_eq_prod_embeddings]; simp

theorem of_ext {K' : PField p} [FiniteDimensional ℚ_[p] K'] {η : K'ˣ →ₜ* Cˣ} {j : K →ₐ[ℚ_[p]] K'} (hj : ∀ x : K, gal (1 : Weil p) x = j x)
    (e : ∀ u, η u = δ (normAlong j u)) (N : ∀ u, Algebra.norm ℚ_[p] (normAlong j u : K) = Algebra.norm ℚ_[p] (u : K'))
    (w : ∀ σ : Emb p K', wt η σ = 1) (o : ∀ m, η ≠ X C m) (r : finrank C (H η) ≤ finrank ℚ_[p] K') : finrank C (H δ) ≤ finrank ℚ_[p] K := by
  have F : Frame K := (nonempty_frame _ hp).some
  have F' : Frame K' := (nonempty_frame _ hp).some
  obtain ⟨χ, s⟩ := exists_down δ 1
  obtain ⟨χ', s'⟩ := exists_down η 1
  have c := conj_ofChar hj e
  have c' := conj_ofChar hj (δ := χ) (δ' := χ') fun u => Units.ext (by
    have := s' u
    rw [e, s, prod_emb, prod_emb, N] at this
    exact mul_right_cancel₀ (by simp) this.symm)
  have := finite_H hp η
  have pos : ∀ σ, Pos η σ := fun σ => ⟨1, one_pos, by simp [w]⟩
  have li := linearIndepOn_univ_iff.1 ((F'.exp_independent hp (I := .univ) ⟨K'.val, trivial⟩ fun σ _ => pos σ).2 fun m _ => avoids0.2 (o m))
  have z : F'.shift s' = 0 := by
    rw [← LinearMap.ker_eq_top, F'.ker_shift hp s' fun _ _ _ => (em _).imp_right Ne.isUnit, eq_top_iff,
      ← li.span_eq_top_of_card_eq_finrank' (li.fintype_card_le_finrank.antisymm (r.trans card_emb.ge))]
    exact Submodule.span_mono (Set.range_subset_iff.2 fun σ => ⟨σ, ⟨pos σ, by rw [pos_iff (n := 0) (by simpa [w] using s'.wt_eq σ)]; omega⟩, rfl⟩)
  obtain ⟨a, ha⟩ := (F'.eigen_iff hp (k := 1) (∏ σ, F.ell C σ ^ (1 : Emb p K → ℕ) σ)).1 fun v => by
    have := (F.eigen_iff hp (k := 1) (∏ σ, F.ell C σ ^ (1 : Emb p K → ℕ) σ)).2 ⟨1, (one_smul C _).symm⟩ ⟨_, conj_mem hj v⟩
    rw [prod_emb, recip_conj hj, N] at this
    rw [prod_emb]; simpa only [inv_one, one_mul, mul_one] using this
  have z : F.shift s = 0 := LinearMap.ext fun x => c'.pull_injective (by
    suffices c'.pull (F.shift s x) = a • F'.shift s' (c.pull x) by simpa [z]
    obtain ⟨x, hx, rfl⟩ := x.exists_cls
    unfold Frame.shift
    rw [IsPeriod.mul_cls _ hx, c'.pull_cls ((F.isPeriod s).mem hx), c.pull_cls hx, IsPeriod.mul_cls _ (c.mem hx), ← cls_smul _ ((F'.isPeriod s').mem (c.mem hx)), ha]
    exact congrArg _ (by ext; simp [Matrix.mulVec, dotProduct]))
  have := finrank_le hp F s .univ (by simp)
  rwa [z, LinearMap.range_zero, finrank_bot, zero_add, Finset.card_univ, card_emb] at this

theorem of_one (w : ∀ σ : Emb p K, wt δ σ = 1) (o : ∀ m, δ ≠ X C m * Abs K C) : finrank C (H δ) ≤ finrank ℚ_[p] K := by
  have := charZero_of_injective_algebraMap (algebraMap (PadicAlgCl p) C).injective
  by_cases c : δ (P K) ∈ Close p C; swap
  · have := (line hp δ ⊥ fun _ => val_mem_bot (m := 1) (by simp [w])).2 (.inr ⟨rfl, c⟩)
    rwa [h0, if_pos (c := AvoidsH0Collisions δ) fun m hm => avoids0.2 fun e => (hm K.val).not_gt ((pos_iff_exponent_pos e).1 ⟨1, one_pos, by simp [w]⟩)] at this
  obtain ⟨n, n0, hn⟩ := close_pow c
  obtain ⟨K', _, le, dv⟩ := exists_ext K n0
  have : HasQuad K' := ⟨fun x h => le (HasQuad.mem x h)⟩
  obtain ⟨j, hj⟩ : ∃ j : K →ₐ[ℚ_[p]] K', ∀ x : K, gal (1 : Weil p) x = j x := ⟨IntermediateField.inclusion le, fun x => by simp⟩
  obtain ⟨d, hd, N, NP, cont⟩ : ∃ d, finrank ℚ_[p] K * d = finrank ℚ_[p] K' ∧ (∀ u, Algebra.norm ℚ_[p] (normAlong j u : K) = Algebra.norm ℚ_[p] (u : K')) ∧
      normAlong j (P K') = P K ^ d ∧ Continuous (normAlong j) := by
    obtain ⟨d, h1, h2, h3, h4⟩ := norm_facts j
    exact ⟨d, h1, fun u => h2 u, Units.ext h3, Continuous.units_map _ h4⟩
  obtain ⟨η, e⟩ : ∃ η : K'ˣ →ₜ* Cˣ, ∀ u, η u = δ (normAlong j u) := ⟨δ.comp ⟨_, cont⟩, fun _ => rfl⟩
  have w' : ∀ σ : Emb p K', wt η σ = 1 := by
    let _ := NormedAlgebra.restrictScalars ℚ_[p] (PadicAlgCl p) C
    have a := wt_eq_int_iff (p := p) δ 1; have b := wt_eq_int_iff (p := p) η 1
    simp only [Pi.one_apply, Int.cast_one, zpow_one, ← Algebra.norm_eq_prod_embeddings] at a b
    exact b.2 (((cont.tendsto' 1 1 (map_one _)).eventually (a.1 w)).mono fun u h => by rw [e, h, N])
  have eP : (η (P K') : C) = δ (P K) ^ d := by rw [e, NP, map_pow, Units.val_pow_eq_pow_val]
  have d0 : 0 < d := Nat.pos_of_mul_pos_left (finrank_pos.trans_eq hd.symm)
  by_cases! i : ∃ j : ℤ, (η (P K') : C) = p ^ (j * d)
  · exact i.elim fun j h => of_int hp w o (j := j) d0 (by rw [div_pow, ← eP, h, zpow_mul, zpow_natCast, div_self (pow_ne_zero _ (zpow_ne_zero _ (NeZero.ne _)))]; simp)
  obtain ⟨r, hr⟩ := hn d (Nat.dvd_of_mul_dvd_mul_left finrank_pos (dv.trans hd.symm.dvd))
  refine of_ext hp hj e N w' (fun m h => i (finrank ℚ_[p] K) ?_) (of_int hp w' (fun m h => i 0 ?_) (j := r) one_pos (by rwa [pow_one, eP]))
  all_goals simp only [h, wt_mul', wt_X, wt_Abs, add_zero, Int.cast_eq_one] at w'
  · rw [h, X_P, ← Nat.cast_mul, hd]; simp [w']
  · rw [h, mul_val, X_P, Abs_val, absK, ← ord, ord_P]; simp [w', NeZero.ne]

theorem finrank_H (δ : Kˣ →ₜ* Cˣ) : finrank C (H δ) = finrank ℚ_[p] K + h0 δ + (if AvoidsH2Collisions δ then 0 else 1) ∧ (AvoidsH0Collisions δ ∨ AvoidsH2Collisions δ) := by
  have := charZero_of_injective_algebraMap (algebraMap (PadicAlgCl p) C).injective
  have low := (line hp δ ⊤ (by simp)).1
  by_cases! pos : ∃ σ : Emb p K, ¬ Pos δ σ
  · obtain ⟨σ, n⟩ := pos
    have o : AvoidsH2Collisions δ := fun m hm => avoids2.2 fun e => n ((pos2 e).2 (hm σ))
    exact ⟨by rw [if_pos o]; exact (of_not_pos hp n).antisymm low, .inr o⟩
  have o : AvoidsH0Collisions δ := fun m hm => avoids0.2 fun e => (hm K.val).not_gt ((pos_iff_exponent_pos e).1 (pos _))
  refine ⟨?_, .inl o⟩
  choose k k0 hk using id pos
  obtain ⟨χ, s⟩ := exists_down δ (k · - 1)
  have w : ∀ σ : Emb p K, wt χ σ = 1 := fun σ => by have := s.wt_eq σ; rw [hk, Nat.cast_pred (k0 σ)] at this; linear_combination -this
  rw [h0, if_pos o, linked hp s fun σ _ => ⟨1, one_pos, by simp [w]⟩] at low ⊢
  by_cases! c : ∃ m, χ = X C m * Abs K C
  · obtain ⟨m, h⟩ := c
    simp only [h, wt_mul', wt_X, wt_Abs, add_zero, Int.cast_eq_one] at w
    obtain rfl : m = 1 := funext w
    have e := shift_iff.1 s
    rw [h, mul_right_comm, ← X_add] at e
    rw [if_neg fun n : AvoidsH2Collisions δ => avoids2.1 (n _ fun σ => (pos2 e).1 (pos σ)) e, finrank_gal hp ⟨P K, mt ord_eq_zero.2 (by simp [ord_P, finrank_pos.ne']), ?_⟩
      (avoids0.2 fun e => lt_irrefl 0 ((pos_iff_exponent_pos (σ := K.val) e).1 ((pos2 h).2 one_pos))), if_neg fun n => avoids2.1 n h, add_zero]
    rw [h, mul_val, X_P, Abs_val, absK, ← ord, ord_P]; simp [NeZero.ne]
  · rw [if_pos (c := AvoidsH2Collisions δ) fun m _ => avoids2.2 fun e => c (m - fun σ => ((k σ - 1 : ℕ) : ℤ)) (by rw [X_sub, div_mul_eq_mul_div, ← e, shift_iff.1 s, mul_div_cancel_right])]
    exact (of_one hp w c).antisymm low

end ArtinSoluble.L.Blk.BlockBundleRank
