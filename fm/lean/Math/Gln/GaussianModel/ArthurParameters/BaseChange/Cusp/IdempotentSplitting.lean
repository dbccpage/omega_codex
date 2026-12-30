import Gln.GaussianModel.ArthurParameters.BaseChange.Cusp.IwasawaHeight
import Gln.GaussianModel.ArthurParameters.BaseChange.Norm.Defs

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000
set_option synthInstance.maxHeartbeats 100000
noncomputable section
namespace ArthurParameters.Change.Cusp
open NumberField Matrix MeasureTheory Filter Topology Chevalley Cartan Arithmetic
open _root_.ArthurParameters.Spectrum.Induce hiding cut cell act dot conv sum
open GaussianFoundations.Ideles (Place arch cube Idele)
open scoped AdeleRing Pointwise MatrixGroups ENNReal
variable {ι ι' n R S E : Type} [Fintype ι] [DecidableEq ι] [Fintype ι'] [DecidableEq ι'] [Fintype n] [DecidableEq n] [CommRing R] [CommRing S] [Field E]
  [NumberField E] {C : Cartan ι} {C' : Cartan ι'} (G : Chevalley C n)
variable (σ : C'.Embedding C) {e f : R}

theorem levi_torus (z : ι' → Rˣ) : (G.levi σ).torus z = G.torus (Function.extend σ z 1) := Units.ext (congrArg diagonal (funext fun a => congrArg Units.val
  (Fintype.prod_of_injective σ σ.injective _ _ (fun i no => by simp [Function.extend_apply' _ _ i no]) fun j => by rw [σ.injective.extend_apply]; rfl)))

theorem map_rad (φ : R →+* S) {ν u} (m : u ∈ rad R G ν) : G.mapPoints φ u ∈ rad S G ν := G.map_mem_U _ _ m
theorem map_par (φ : R →+* S) {ν u} (m : u ∈ par R G ν) : G.mapPoints φ u ∈ par S G ν := G.map_mem_P _ _ m

theorem ev_part (h : IsIdempotentElem e) (X : Matrix n n R) (P) : ev (1 + e • (X - 1)) P = ev (1 : Matrix n n R) P + e * (ev X P - ev (1 : Matrix n n R) P) := by
  have := h.eq
  induction P using MvPolynomial.induction_on with
  | C => simp
  | add _ _ p q => simp only [map_add, p, q]; ring
  | mul_X _ _ p => simp only [map_mul, p]; simp; grind

theorem ev_one {P} (m : P ∈ G.ideal) : ev (1 : Matrix n n R) P = 0 := G.mem_scheme.1 (one_mem _) P m

def partHom (h : IsIdempotentElem e) : R →* R := ⟨⟨fun x => 1 + e * (x - 1), by simp⟩, fun x y => by linear_combination (1 - x) * (y - 1) * h.eq⟩

variable (R) in
def crown := horo R G σ ⊔ (toral G).range

theorem crown_le : crown R G σ ≤ par R G (face σ) := sup_le (horo_le G σ) (Set.range_subset_iff.2 (toral_mem G _))
theorem toral_mem_crown (z) : toral G z ∈ crown R G σ := Subgroup.mem_sup_right ⟨z, rfl⟩

theorem factor_crown [IsReduced R] (φ : ℚ →+* R) {u} (m : u ∈ rad R G (-C.reg)) : ∃ x ∈ rad R G (-face σ), x * u ∈ crown R G σ := by
  obtain ⟨x, p, y, q, rfl⟩ := exists_mul_of_conj (N := rad R G (-face σ)) (H := par R G (-face σ) ⊓ horo R G σ) (g := u)
    (fun g p x q => G.conj_mem_U _ (p := g.1) (u := x.1) p.1 q) <| (Subgroup.mem_map_iff_mem (Subgroup.subtype_injective _)).1 <| G.U_le _ (fun α neg c => by
      refine Subgroup.mem_map_of_mem (Subgroup.subtype _) (x := root G α c) ?_
      have := (face_dominant σ).nonneg (Root.Pos.mem_cone (α := -α) (by simpa [Root.Pos] using neg))
      rw [Root.neg_wt, neg_dotProduct] at this
      obtain lt | e := this.lt_or_eq
      · exact Subgroup.mem_sup_left (G.x_mem_U α _ (by rwa [dotProduct_neg]) c)
      refine Subgroup.mem_sup_right (Subgroup.mem_inf.2 ⟨G.x_mem_P α _ (by rwa [dotProduct_neg]) c, ?_⟩)
      convert commutator_mem (toral_mem G (face σ) (Units.map (φ : ℚ →* R) (.mk0 2 two_ne_zero) ^ α.co ·)) (q := root G α (φ 3⁻¹ * c)) (G.x_mem_P α _ (by omega) _)
      refine Subtype.ext ?_
      simp only [Subgroup.coe_mul, Subgroup.coe_inv, coe_root, coe_toral, torus_mul_x, mul_inv_cancel_right, ← x_neg, ← x_add, char_zpow, Root.wt_co]
      rw [← map_zpow, Units.coe_map, MonoidHom.coe_coe, ← mul_assoc, ← sub_eq_add_neg, ← sub_mul, ← map_mul, ← map_sub]; norm_num) (Subgroup.mem_subgroupOf.1 m)
  exact ⟨_, inv_mem p, by rw [inv_mul_cancel_left]; exact Subgroup.mem_sup_left (Subgroup.mem_inf.1 q).2⟩

theorem toral_mem_horo {i} [(G.levi (node C i)).Generates R] {z} : toral G z ∈ horo R G (node C i) ↔ z i = 1 := by
  have out (y : _ → Rˣ) : Function.extend (node C i) y 1 i = 1 := Function.extend_apply' _ _ _ fun ⟨j, e⟩ => j.2 e
  refine ⟨fun m => ?_, fun e => ?_⟩
  · have b : block G (node C i) (G.torus z).1 = (G.torus z).1 := Matrix.ext fun a b => by by_cases e : a = b <;> simp [block_apply, coe_torus, e]
    obtain ⟨u, hu, y, e⟩ := ((G.levi (node C i)).mem_P _ (isRegular_reg _) (g := G.torus z)).1 ((mem_P_iff _ _).2 ⟨(mem_scheme _).2 (b ▸ m.2), fun a b lt =>
      diagonal_apply_ne _ fun e => by simp [e] at lt⟩)
    suffices G.torus z = (G.levi (node C i)).torus y by rw [G.torus_injective (this.trans (levi_torus G _ y)), out]
    refine Units.ext (congrArg diagonal (funext fun a => ?_))
    simpa only [Units.val_mul, coe_torus, mul_diagonal, diag_U _ hu, one_mul, diagonal_apply_eq] using! congr(($e).1 a a)
  convert (ofLevi G (node C i) (toral _ (z ·))).2
  refine Subtype.ext (.trans (congrArg G.torus (funext fun j => ?_)) (levi_torus G _ _).symm)
  obtain rfl | ne := eq_or_ne j i
  exacts [e.trans (out _).symm, ((node C i).injective.extend_apply (z ·) _ ⟨j, ne⟩).symm]

variable [G.Generates R] [G.Generates S]

variable (e) in
theorem exists_part : ∃ φ : G.points R →* G.points R, IsIdempotentElem e → ∀ g, (φ g).1.1 = 1 + e • (g.1.1 - 1) := by
  by_cases h : IsIdempotentElem e
  swap
  · simp [h]
  choose φ k using fun g : G.points R => Norms.exists_of_zeros G (1 + e • (g.1.1 - 1)) fun P m => by
    simp [ev_part h, ev_one G m, G.mem_scheme.1 (G.points_le_scheme g.2) P m]
  replace k (g) : (φ g).1.1 = _ := Matrix.ext (k g)
  refine ⟨.mk' φ fun x y => Subtype.ext (Units.ext ?_), fun _ => k⟩
  simp only [Subgroup.coe_mul, Units.val_mul, k, add_mul, mul_add, smul_mul_smul, h.eq, sub_mul, mul_sub, mul_one, one_mul]; module

variable (e) in
@[irreducible] def piece : G.points R →* G.points R := (exists_part G e).choose

section
variable {G σ} (h : IsIdempotentElem e)
include h

theorem coe_piece (g) : (piece G e g).1.1 = 1 + e • (g.1.1 - 1) := by unfold piece; exact (exists_part G e).choose_spec h g

theorem piece_rad {ν u} (m : u ∈ rad R G ν) : piece G e u ∈ rad R G ν := Subgroup.mem_subgroupOf.2 ((G.mem_U _).2 ⟨G.points_le_scheme (piece G e u).2, fun a b lt => by
  rw [coe_piece h, add_sub_cancel_left, Matrix.smul_apply, ((G.mem_U _).1 (Subgroup.mem_subgroupOf.1 m)).2 a b lt, smul_zero]⟩)

theorem piece_toral (z) : piece G e (toral G z) = toral G (Units.map (partHom h) <| z ·) := Subtype.ext <| Units.ext <| by
  have (μ : ι → ℤ) : char μ (Units.map (partHom h) <| z ·) = Units.map (partHom h) (char μ z) := by simp [char]
  simp only [coe_piece h, coe_toral, coe_torus, this, ← diagonal_one, diagonal_sub, ← diagonal_smul, diagonal_add]; rfl

theorem piece_crown : crown R G σ ≤ (crown R G σ).comap (piece G e) := by
  refine sup_le (fun g m => Subgroup.mem_comap.2 (Subgroup.mem_sup_left ⟨fun a b lt => ?_, fun Q q => ?_⟩))
    fun _ ⟨z, o⟩ => Subgroup.mem_comap.2 (by rw [← o, piece_toral h]; exact toral_mem_crown G σ _)
  · simp [coe_piece h, m.1 a b lt, show a ≠ b from fun e => by simp [e] at lt]
  rw [coe_piece h, show block G σ (1 + e • (g.1.1 - 1)) = 1 + e • (block G σ g.1.1 - 1) from Matrix.ext fun a b => by by_cases o : a = b <;> simp [block_apply, o],
    ev_part h, m.2 Q q, ev_one _ q]; simp

theorem map_piece (φ : R →+* S) (g) : G.mapPoints φ (piece G e g) = piece G (φ e) (G.mapPoints φ g) :=
  Norms.ext_entries fun a b => by simp [coe_piece h, coe_piece (h.map φ), one_apply]

theorem piece_piece (k : IsIdempotentElem f) (g) : piece G e (piece G f g) = piece G (e * f) g :=
  Subtype.ext (Units.ext (by simp [coe_piece, h, k, h.mul k, mul_smul]))

end

theorem piece_zero (g) : piece G (0 : R) g = 1 := Subtype.ext (Units.ext (by simp [coe_piece (e := (0 : R)) .zero]))

def good (H : Subgroup (G.points R)) (A : Subring R) (h : ∀ e ∈ A, IsIdempotentElem e → ∀ u ∈ H, piece G e u ∈ H) (x : G.points R) : Submonoid R where
  carrier := {f | f ∈ A ∧ IsIdempotentElem f ∧ ∃ u ∈ H, piece G (1 - f) (u * x) ∈ crown R G σ}
  one_mem' := ⟨one_mem _, .one, 1, one_mem _, by simp [piece_zero]⟩
  mul_mem' := fun {f g} ⟨a, p, u, hu, q⟩ ⟨b, r, v, hv, s⟩ => by
    have k := p.mul r.one_sub
    have o : (1 - f) * (f * (1 - g)) = 0 := by rw [← mul_assoc, p.one_sub_mul_self, zero_mul]
    have add (y) : piece G (1 - f * g) y = piece G (1 - f) y * piece G (f * (1 - g)) y := Subtype.ext <| Units.ext <| by
      simp only [Subgroup.coe_mul, Units.val_mul, coe_piece, k, p.one_sub, (p.mul r).one_sub, add_mul, mul_add, smul_mul_smul, o, mul_one, one_mul]; module
    refine ⟨mul_mem a b, p.mul r, _, mul_mem (h _ (sub_mem (one_mem _) a) p.one_sub u hu) (h _ (mul_mem a (sub_mem (one_mem _) b)) k v hv), ?_⟩
    rw [add]
    simpa only [map_mul, piece_piece, k, p, p.one_sub, r.one_sub, k.eq, p.one_sub.eq, o, (mul_comm _ _).trans o, piece_zero, mul_one, one_mul] using
      mul_mem q (Subgroup.mem_comap.1 (piece_crown p s))

open GaussianFoundations.Ideles renaming ev → evAt in
theorem exists_idempotents {J : Type} [Fintype J] {x : J → 𝔸[E]} (sum : ∑ j, x j = 1) : ∃ y : J → 𝔸[E], (∀ j, IsIdempotentElem (y j * x j)) ∧ ∏ j, (1 - y j * x j) = 0 := by
  classical
  have ne {K : Type} [Field K] (φ : 𝔸[E] →+* K) : ∏ j, (1 - (φ (x j))⁻¹ * φ (x j)) = 0 := by
    obtain ⟨j, m, ne⟩ := Finset.exists_ne_zero_of_sum_ne_zero (s := .univ) (f := (φ <| x ·)) (by simp [← map_sum, sum])
    exact Finset.prod_eq_zero m (by simp [ne])
  have sq {K : Type} [Field K] (a : K) : IsIdempotentElem (a⁻¹ * a) := by by_cases h : a = 0 <;> simp [h]
  refine ⟨fun j => adele (arch (x j))⁻¹ (fun v => if 1 ≤ ‖evAt v (x j)‖ then (evAt v (x j))⁻¹ else 0) (.of_forall fun v => GaussianFoundations.Ideles.mem_integers.2 ?_),
    fun j => GaussianFoundations.Ideles.Adele.ext ?_ fun v => ?_, GaussianFoundations.Ideles.Adele.ext ?_ fun v => ?_⟩
  · split_ifs with h <;> simp [inv_le_one_of_one_le₀, h]
  all_goals simp only [map_mul, map_prod, map_sub, map_one, map_zero, arch_adele, ev_adele]
  · exact Prod.ext (funext fun _ => sq _) (funext fun _ => sq _)
  · split_ifs; exacts [sq _, by simp]
  · ext w
    · simpa [Prod.fst_prod] using ne ((Pi.evalRingHom _ w).comp ((RingHom.fst _ _).comp arch))
    · simpa [Prod.snd_prod] using ne ((Pi.evalRingHom _ w).comp ((RingHom.snd _ _).comp arch))
  have one : ∑ j, evAt v (x j) = 1 := by rw [← map_sum, sum, map_one]
  obtain ⟨j, m, le⟩ := IsUltrametricDist.exists_norm_finsetSum_le_of_nonempty (Finset.nonempty_of_sum_ne_zero (one.trans_ne one_ne_zero)) (evAt v <| x ·)
  rw [one, norm_one] at le
  exact Finset.prod_eq_zero m (by simp [le, norm_pos_iff.1 (one_pos.trans_le le)])

theorem exists_big (x : G.points 𝔸[E]) : ∃ f : C.Weyl → 𝔸[E], ∏ w, f w = 0 ∧ ∀ w, f w ∈ good G σ (rad _ G (-face σ)) ⊤ (fun _ _ h _ => piece_rad h) (weyl G w * x) := by
  obtain ⟨a, sum⟩ := Ideal.mem_span_range_iff_exists_fun.1 ((Ideal.eq_top_iff_one _).1 (G.span_minor (G.points_le_scheme x.2)))
  obtain ⟨y, h, zero⟩ := exists_idempotents sum
  refine ⟨_, zero, fun w => ⟨trivial, (h w).one_sub, ?_⟩⟩
  rw [sub_sub_cancel]
  replace h : IsIdempotentElem (y w * (a w * G.minor C.reg (weyl G w * x).1.1)) := h w
  have key (X : Matrix n n 𝔸[E]) : ev X (G.minor C.reg (generic n)) = G.minor C.reg X := by rw [map_minor, map_generic]
  obtain ⟨u, hu, z, v, hv, e⟩ := G.gauss C.isRegular_reg (G.points_le_scheme (piece G (y w * (a w * G.minor C.reg (weyl G w * x).1.1)) (weyl G w * x)).2) <| by
    rw [coe_piece h, ← key, ev_part h, key, key, minor_one]
    generalize G.minor C.reg (weyl G w * x).1.1 = m at h
    exact isUnit_of_mul_isUnit_right (x := partHom h (y w * a w)) (((partHom h).map_mul _ m).subst (by simp only [mul_assoc]; simp [partHom, mul_sub, h.eq]))
  obtain ⟨t, p, q⟩ := factor_crown G σ ((algebraMap E _).comp (Rat.castHom E)) (u := ⟨u, G.U_le_points _ hu⟩) (Subgroup.mem_subgroupOf.2 hu)
  replace e : piece G _ (weyl G w * x) = ⟨u, G.U_le_points _ hu⟩ * toral G z * ⟨v, G.U_le_points _ hv⟩ := Subtype.ext e
  have := Subgroup.mem_comap.1 (piece_crown h (mul_mem q (mul_mem (toral_mem_crown G σ z) (Subgroup.mem_sup_left (mem_horo_of_U (u := ⟨v, G.U_le_points _ hv⟩) hv)))))
  rw [mul_assoc t, ← mul_assoc _ (toral G z), ← e, map_mul, piece_piece h h, h.eq, ← map_mul] at this
  exact ⟨t, p, this⟩

end ArthurParameters.Change.Cusp
