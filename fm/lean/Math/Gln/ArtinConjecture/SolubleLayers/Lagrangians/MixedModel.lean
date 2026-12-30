import Gln.ArtinConjecture.SolubleLayers.Lagrangians.Heisenberg
import Gln.ArtinConjecture.SolubleLayers.Lagrangians.HermitianTensorProduct
set_option linter.unusedSectionVars false
noncomputable section
namespace ArtinSoluble.T.Weil
open Finset Module
open scoped Classical
variable {F R W V E Ω : Type} [Field F] [StarRing F] [Fintype F] [Quad F] [CommRing R]
  [AddCommGroup W] [Module F W] [Herm F W] [Fintype W] [AddCommGroup V] [Module F V] [Herm F V] [Fintype V]
  [AddCommGroup E] [Module F E] [Herm F E] [Fintype E] [AddCommGroup Ω] [Module R Ω]
  {ψ : Psi F R} (T : Tens F W V E) (H : Heis E Ω ψ) {A : Submodule F W} {b : ℕ} {φ v : Ω}

def transvection₂ {y : V} (hy : ⟪y, y⟫ = 0) (c : skewAdjoint F) : Uni F V :=
  Uni.of (LinearMap.id + c.1⁻¹ • (hermitianFormLinearLeft y).smulRight y : V →ₗ[F] V) fun x z => by simp [hy]; ring
@[simp] lemma transvection₂_apply {y : V} (hy : ⟪y, y⟫ = 0) (c : skewAdjoint F) (x : V) : (transvection₂ hy c).1 x = x + c.1⁻¹ • ⟪x, y⟫ • y := rfl

lemma weil_transvection₂ {y : V} (hy : ⟪y, y⟫ = 0) {c : skewAdjoint F} (hc : c.1 ≠ 0) :
    H.weil (T.map (1, transvection₂ hy c)) = ∑ w, ψ.χ (c * ⟪w, w⟫) • H.ρ (T.t w y) := by
  refine (H.isWeil _).unique ⟨H.normal_sum (T.t.flip y) _ (by simp) fun t x => by rw [form_unit], fun x => ?_⟩
  have e : (T.map (1, transvection₂ hy c)).1 x = x + c.1⁻¹ • T.t (T.flip.con y x) y :=
    T.induction x (fun w v => by rw [T.map_t, ← T.flip_t v w, Tens.con_t]; simp) fun _ _ a b => by simp [a, b]; abel
  have h1 : ∀ w, ⟪x, T.t w y⟫ = ⟪T.flip.con y x, w⟫ := fun w => (T.flip.form_con y x w).symm
  have h2 : ∀ w, ⟪T.t w y, x⟫ = ⟪w, T.flip.con y x⟫ := fun w => star_injective (by simp [h1])
  simp only [e, sum_mul, mul_sum, H.mul, smul_mul_assoc, mul_smul_comm, smul_smul, ← AddChar.map_add_eq_mul]
  exact Fintype.sum_equiv (Equiv.subRight (c.1⁻¹ • T.flip.con y x)) _ _ fun w =>
    H.congr (by simp; abel) (by simp [h1, h2, hy]; field_simp; ring)

lemma fixed_of_transvection₂ (hA : MaxIso A) {y : V} (hy : ⟪y, y⟫ = 0) (hf : H.Fixed (T.sub A ⊤) φ)
    (ht : ∀ c, H.weil (T.map (1, transvection₂ hy c)) φ = φ) {u : W} (hu : u ∈ perp A) : H.ρ (T.t u y) φ = φ := by
  by_cases! h0 : ∀ y', ⟪y, y'⟫ = 0
  · simp [Herm.nondeg (F := F) y h0]
  obtain ⟨y', h0⟩ := h0
  have hL : T.sub A ⊤ ≤ perp (T.sub A ⊤) := T.sub_le_perp (.inl hA.iso)
  have k := ψ.sum_gauss hA (fun w => H.proj (T.sub A ⊤) (H.ρ (T.t w y) φ)) φ
    (fun w hw => by rw [hf _ (T.mem_sub hw trivial), hf.proj_eq])
    fun w a ha h => H.proj_eq_zero hL hf (x := T.t a y') (T.mem_sub ha trivial) (T.mem_sub ha trivial) (by simp [h, h0])
  rw [← ψ.sum_skew, ← sub_eq_zero, ← sum_sub_distrib, Fintype.sum_eq_single 0, sub_eq_zero] at k
  · simp only [ZeroMemClass.coe_zero, zero_mul, AddChar.map_zero_eq_one, one_smul] at k
    rw [← k, map_sum]
    refine Fintype.sum_equiv (Equiv.addLeft u) _ _ fun w => ?_
    rw [← H.proj_comm (T.sub_le_perp (B := ⊤) (.inl le_rfl) (T.mem_sub hu trivial))]
    simp [H.add (x := T.t u y) (y := T.t w y) (by simp [hy])]
  · intro c hc
    have e := congrArg (H.proj (T.sub A ⊤)) (ht c)
    rw [weil_transvection₂ T H hy (by simpa using hc), hf.proj_eq] at e
    simpa [sub_eq_zero] using e

lemma fixed_of_span {L : Submodule F E} (hL : L ≤ perp L) {s : Set E} (e : Submodule.span F s = L)
    (h : ∀ x ∈ s, ∀ c : F, H.ρ (c • x) φ = φ) : H.Fixed L φ := by
  subst e; intro x hx
  induction hx using Submodule.closure_induction with
  | zero => simp
  | add x y hx hy a b => simp [H.add (hL hx y hy), a, b]
  | smul_mem c x hx => exact h x hx c
lemma fixed_lagrangian {B : Submodule F V} (hA : MaxIso A) (hB : MaxIso B) (h1 : ∀ w, ∀ y ∈ B, H.ρ (T.t w y) φ = φ)
    (h2 : ∀ w ∈ A, ∀ y ∈ perp B, H.ρ (T.t w y) φ = φ) : H.Fixed (T.lag A B) φ := by
  refine fixed_of_span H (T.maxIsotropic_lagrangian hA hB).iso ((Submodule.span_union _ _).trans
    (congrArg₂ _ (Submodule.map₂_eq_span_image2 _ _ _).symm (Submodule.map₂_eq_span_image2 _ _ _).symm)) ?_
  rintro _ (⟨w, hw, y, hy, rfl⟩ | ⟨w, hw, y, hy, rfl⟩) c <;> simp only [← map_smul]
  exacts [h1 w _ (B.smul_mem c hy), h2 w hw _ (Submodule.smul_mem _ c hy)]

theorem eq_zero_of_good (hW : finrank F W = 2 * b + 1) (hV : 2 * b < finrank F V) (hA : MaxIso A) (f : Frame A b)
    (hφ : ∀ (y : V) (hy : ⟪y, y⟫ = 0) c, H.weil (T.map (1, transvection₂ hy c)) φ = φ)
    (h : ∀ z : Fin b → V, finrank F V = 2 * b + 1 → LinearIndependent F z → MaxIso (Submodule.span F (Set.range z)) →
      H.proj (T.flip.lag (Submodule.span F (Set.range z)) A) (H.ρ (T.hat f z) φ) = 0) : φ = 0 := by
  have hL : T.sub A ⊤ ≤ perp (T.sub A ⊤) := T.sub_le_perp (.inl hA.iso)
  suffices k : ∀ z, H.proj (T.sub A ⊤) (H.ρ (T.hat f z) φ) = 0 by
    have k' : ∀ x, H.proj (T.sub A ⊤) (H.ρ x φ) = 0 := fun x => by
      have hx : x - T.hat f (fun i => T.con (f.a i) x) ∈ perp (T.sub A ⊤) :=
        mem_perp_iff_le.2 (T.sub_le.2 fun a ha y _ => orth_symm (T.form_hat f x ha y))
      have e := H.proj_comm hx (H.ρ (T.hat f fun i => T.con (f.a i) x) φ)
      rwa [k, map_zero, ← End.mul_apply (H.ρ _), H.mul, sub_add_cancel, LinearMap.smul_apply, map_smul, (ψ.χ.val_isUnit _).smul_eq_zero] at e
    simpa [k'] using (LinearMap.congr_fun (H.normal_proj (T.sub A ⊤)).avg φ).symm
  intro z
  have hf := H.fixed_proj hL (H.ρ (T.hat f z) φ)
  have fix : ∀ y ∈ perp (Submodule.span F (Set.range z)), ⟪y, y⟫ = 0 → ∀ u ∈ perp A,
      H.ρ (T.t u y) (H.proj (T.sub A ⊤) (H.ρ (T.hat f z) φ)) = H.proj (T.sub A ⊤) (H.ρ (T.hat f z) φ) := fun y hz hy u hu => by
    refine fixed_of_transvection₂ T H hA hy hf (fun c => ?_) hu
    have e : (T.sub A ⊤).map (T.map (1, transvection₂ hy c)).1.toLinearMap = T.sub A ⊤ :=
      Submodule.eq_of_le_of_finrank_eq (Submodule.map_le_iff_le_comap.2 (T.sub_le.2 fun a ha x _ => by
        simp only [Submodule.mem_comap, LinearEquiv.coe_coe, T.map_t]; exact T.mem_sub ha trivial)) (LinearEquiv.finrank_map_eq _ _)
    have o : ∀ i, ⟪z i, y⟫ = 0 := fun i => orth_symm (hz _ (Submodule.subset_span ⟨i, rfl⟩))
    rw [H.weil_proj, H.weil_ρ, hφ, e]; simp [Tens.hat, o]
  by_cases hp : NoPlane (perp (Submodule.span F (Set.range z)))
  · obtain ⟨h1, h2, h3⟩ := good_of_noPlane z hV hp
    have k := fixed_lagrangian T.flip H h3 hA (fun y a ha => hf _ (T.mem_sub ha trivial))
      fun y hy u hu => fix y (h3.iso hy) (h3.iso hy y hy) u hu
    rw [← k.proj_eq, H.proj_apply (L := T.sub A ⊤), map_sum]
    refine sum_eq_zero fun x _ => ?_
    rw [H.proj_ρ (T.flip.maxIsotropic_lagrangian h3 hA).iso (T.sub_le.2 (fun a ha y _ => T.flip.tensor_mem_lagrangian y ha) x.2), h z h1 h2 h3]
  · simp only [NoPlane, not_forall] at hp
    obtain ⟨x, hx, y, hy, x0, y0, xy⟩ := hp
    obtain ⟨u, hu, u0⟩ := hA.exists_aniso ⟨b, hW⟩
    generalize H.proj (T.sub A ⊤) (H.ρ (T.hat f z) φ) = φ' at fix
    refine ψ.eq_zero (mul_ne_zero Quad.two (mul_ne_zero u0 xy)) fun c => ?_
    have e := LinearMap.congr_fun (H.comm (T.t (c • u) x) (T.t u y)) φ'
    simp only [End.mul_apply, LinearMap.smul_apply, fix y hy y0 u hu, fix x hx x0 _ (Submodule.smul_mem _ c hu)] at e
    simpa [mul_left_comm] using e.symm

theorem no_invariants (hW : Odd (finrank F W)) (hV : finrank F W < finrank F V) (hφ : ∀ g, H.weil (T.map (1, g)) φ = φ) : φ = 0 := by
  obtain ⟨b, hW⟩ := hW
  obtain ⟨A⟩ : Nonempty (MaximalIsotropic F W) := inferInstance
  obtain ⟨f⟩ := exists_frame (k := b) (A.2.finrank.trans (by omega))
  exact eq_zero_of_good T H hW (by omega) A.2 f (fun _ _ _ => hφ _) fun z h => by omega

def hsum (A : MaximalIsotropic F W) (v : Ω) : Ω := ∑ B : MaximalIsotropic F V, H.proj (T.lag A B) v

lemma weil_canonical (hv : H.Inv v) (g : Uni F W × Uni F V) (A : MaximalIsotropic F W) (B : MaximalIsotropic F V) :
    H.weil (T.map g) (H.proj (T.lag A B) v) = H.proj (T.lag (g.1 • A).1 (g.2 • B).1) v := by
  rw [H.weil_proj, T.map_lagrangian, H.proj_normal (T.maxIsotropic_lagrangian (g.1 • A).2 (g.2 • B).2) hv (H.isWeil _).1]
lemma weil_hsum (hv : H.Inv v) (g : Uni F W × Uni F V) (A : MaximalIsotropic F W) : H.weil (T.map g) (hsum T H A v) = hsum T H (g.1 • A) v := by
  rw [hsum, map_sum]; exact Fintype.sum_equiv (MulAction.toPerm g.2) _ _ (weil_canonical T H hv g A)

theorem sum_canonical (hW : Odd (finrank F W)) (hV : finrank F V = finrank F W + 1) (hv : H.Inv v) :
    ∑ X : MaximalIsotropic F V, H.proj (T.sub ⊤ X) v = 0 := by
  obtain ⟨A⟩ : Nonempty (MaximalIsotropic F W) := inferInstance
  rw [← no_invariants T H hW (by omega) (φ := hsum T H A v) fun g => by rw [weil_hsum T H hv, one_smul]]
  exact sum_congr rfl fun X _ => by rw [T.lagrangian_eq_of_even_finrank X.2 (hV ▸ hW.add_one)]

theorem value_hsum (hv : H.Inv v) (hA : MaxIso A) (f : Frame A b) (Z : MaximalIsotropic F V) {z : Fin b → V} (hZ : Submodule.span F (Set.range z) = Z.1)
    (A' : MaximalIsotropic F W) : H.proj (T.flip.lag Z A) (H.ρ (T.hat f z) (hsum T H A' v)) = H.proj (T.flip.lag Z A) v := by
  have hz : ∀ i, z i ∈ Z.1 := fun i => hZ ▸ Submodule.subset_span ⟨i, rfl⟩
  have hM := T.flip.maxIsotropic_lagrangian Z.2 hA
  rw [hsum, map_sum, map_sum, Fintype.sum_eq_single Z, H.fixed_proj (T.maxIsotropic_lagrangian A'.2 Z.2).iso v (T.hat f z)
    (Submodule.sum_mem _ fun i _ => T.tensor_mem_lagrangian _ (hz i)), H.proj_proj hM hv]
  intro B hB
  obtain ⟨i, y, hy, h⟩ : ∃ i, ∃ y ∈ B.1, ⟪z i, y⟫ ≠ 0 := by
    by_contra! h
    exact hB (Subtype.ext (Z.2.eq_of_le B.2.iso (hZ ▸ Submodule.span_le.2 (Set.range_subset_iff.2 fun i =>
      B.2.max _ (h i) (Z.2.iso (hz i) _ (hz i))))).symm)
  exact H.proj_eq_zero hM.iso (H.fixed_proj (T.maxIsotropic_lagrangian A'.2 B.2).iso v) (T.flip.tensor_mem_lagrangian y (f.mem i)) (T.tensor_mem_lagrangian (f.a i) hy)
    (by simpa [Tens.hat, f.dual] using h)

lemma eq_of_good (hW : finrank F W = 2 * b + 1) (hV : finrank F V = 2 * b + 1) {φ φ' : Ω}
    (hφ : ∀ g, H.weil (T.map (1, g)) φ = φ) (hφ' : ∀ g, H.weil (T.map (1, g)) φ' = φ')
    (h : ∀ (A : MaximalIsotropic F W) (f : Frame A.1 b) (Z : MaximalIsotropic F V) z, LinearIndependent F z → Submodule.span F (Set.range z) = Z.1 →
      H.proj (T.flip.lag Z A) (H.ρ (T.hat f z) φ) = H.proj (T.flip.lag Z A) (H.ρ (T.hat f z) φ')) : φ = φ' := by
  obtain ⟨A⟩ : Nonempty (MaximalIsotropic F W) := inferInstance
  obtain ⟨f⟩ := exists_frame (k := b) (A.2.finrank.trans (by omega))
  refine sub_eq_zero.1 (eq_zero_of_good T H hW (by omega) A.2 f (fun _ _ _ => by rw [map_sub, hφ, hφ']) fun z _ h1 h2 => ?_)
  rw [map_sub, map_sub, h A f ⟨_, h2⟩ z h1 rfl, sub_self]

def hvec (v : Ω) : Ω := hsum T H (Classical.arbitrary _) v

variable (hW : finrank F W = 2 * b + 1) (hV : finrank F V = 2 * b + 1) (hv : H.Inv v)
include hW hV hv
lemma hsum_eq (A : MaximalIsotropic F W) : hsum T H A v = hvec T H v :=
  eq_of_good T H hW hV (fun g => by rw [weil_hsum T H hv, one_smul]) (fun g => by rw [hvec, weil_hsum T H hv, one_smul])
    fun A f Z z _ hZ => by rw [hvec, value_hsum T H hv A.2 f Z hZ, value_hsum T H hv A.2 f Z hZ]

theorem weil_map_hvec_eq_self (g : Uni F W × Uni F V) : H.weil (T.map g) (hvec T H v) = hvec T H v :=
  (weil_hsum T H hv g _).trans (hsum_eq T H hW hV hv _)

theorem hvec_flip_eq_neg_one_pow_smul : hvec T.flip H v = (-1 : R) ^ b • hvec T H v := by
  refine eq_of_good T H hW hV (fun g => ?_) (fun g => by rw [map_smul, weil_map_hvec_eq_self T H hW hV hv]) fun A f Z z hi hZ => ?_
  · rw [show T.map (1, g) = T.flip.map (g, 1) from T.uni_ext fun w y => (T.map_t _ w y).trans (T.flip.map_t (g, 1) y w).symm,
      weil_map_hvec_eq_self T.flip H hV hW hv]
  have hz : ∀ i, z i ∈ Z.1 := fun i => hZ ▸ Submodule.subset_span ⟨i, rfl⟩
  have hM := fun A : MaximalIsotropic F W => T.flip.maxIsotropic_lagrangian Z.2 A.2
  have key : ∀ A' : MaximalIsotropic F W, H.proj (T.flip.lag Z A) (H.ρ (T.hat f z) (H.proj (T.flip.lag Z A') v)) =
      if A.1 ⊓ A'.1 = ⊥ then H.proj (T.flip.lag Z A) v else 0 := fun A' => by
    split_ifs with h
    · have hd : ∀ i, ∃ x ∈ perp A.1, ∃ y ∈ perp A'.1, x + y = f.d i := fun i =>
        Submodule.mem_sup.1 (by rw [← perp_inf, h]; simp [mem_perp])
      choose x hx y hy e using hd
      rw [show T.hat f z = ∑ i, T.t (x i) (z i) + ∑ i, T.t (y i) (z i) by simp [Tens.hat, ← e, sum_add_distrib],
        H.add (by simp [Z.2.iso (hz _) _ (hz _)]), End.mul_apply, H.proj_ρ (hM A).iso, H.fixed_proj (hM A').iso, H.proj_proj (hM A) hv]
      exacts [Submodule.sum_mem _ fun i _ => T.flip.tensor_mem_lagrangian_of_perp (hz i) (hy i), Submodule.sum_mem _ fun i _ => T.flip.tensor_mem_lagrangian_of_perp (hz i) (hx i)]
    · obtain ⟨a, ha, a0⟩ := (Submodule.ne_bot_iff _).1 h
      obtain ⟨y, hy⟩ : ∃ y, ⟪T.hat f z, T.t a y⟫ ≠ 0 := by
        by_contra! k
        have e := Fintype.linearIndependent_iff.1 hi (fun i => ⟪f.d i, a⟫) (Herm.nondeg (F := F) _ fun y => by simpa [Tens.hat] using k y)
        exact a0 (by rw [← f.sum a ha.1]; simp [orth_symm (e _)])
      exact H.proj_eq_zero (hM A).iso (H.fixed_proj (hM A').iso v) (T.flip.tensor_mem_lagrangian y ha.1) (T.flip.tensor_mem_lagrangian y ha.2) hy
  rw [← hsum_eq T.flip H hV hW hv Z, map_smul, map_smul, hvec, value_hsum T H hv A.2 f Z hZ, hsum, map_sum, map_sum]
  simp only [key, ← sum_filter, sum_const, ← Nat.cast_smul_eq_nsmul R, ← Fintype.card_subtype]
  congr 1
  have c := congrArg (Nat.cast (R := R)) (card_opposite A (b := b) (by omega))
  have c1 := ψ.sum_skew (1 : R)
  have c2 := ψ.sum_const (E := Fin b → perp A.1) (1 : R)
  simp only [sum_const, card_univ, nsmul_one, ← Nat.card_eq_fintype_card] at c1 c2 ⊢
  rw [Nat.cast_mul, Nat.cast_pow, c1, c2] at c
  rcases Nat.even_or_odd b with h | h
  · rw [(h.mul_left b).neg_one_pow] at c; rw [h.neg_one_pow]; linear_combination c
  · rw [(h.mul h).neg_one_pow] at c; rw [h.neg_one_pow]; linear_combination -c
end ArtinSoluble.T.Weil
