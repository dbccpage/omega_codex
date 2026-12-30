import Gln.GaussianModel.AllRanks.Weight.Points.FactorExchange
import Gln.GaussianModel.QuaternionForms.ValuedField.Row.Main

namespace Grand.FunField

open GaussianFoundations GaussianFoundations.Laurent GaussianFoundations.Galois QuaternionForms

variable {E : Type} [VField E] {G : Maass.HaarGroup} {F : FunField (lin E) G}

theorem add_le_rks {s : ℝ} {a b c d : E} (h : QuaternionForms.Splits s a c) (l : 0 ≤ s) (i : 0 ≤ v d) (p : b ∣ᵥ a) (q : b ∣ᵥ d) :
    rks s a + rks 0 ((1 - a * c) * d) ≤ rks s b := by
  obtain ⟨c', k⟩ := exists_splits 0 ((1 - a * c) * d)
  obtain ⟨x, hx, ex⟩ := p
  obtain ⟨y, hy, ey⟩ := q
  have o := Valued.Basic.int_one_sub h.left
  have n : 0 ≤ v c' := by simpa using k.inv
  have xc := h.inv.trans (v_le_mul_left hx c)
  have w : (-s : ℝ) ≤ v (x * c + (y - x * c * d) * (c' * (1 - a * c))) := le_v_add xc <|
    (le_v_sub (hy.trans' (by simpa)) (xc.trans (v_le_mul_right i _))).trans (v_le_mul_right (v_mul_nonneg n o) _)
  have e : b * (x * c + (y - x * c * d) * (c' * (1 - a * c))) = a * c + (1 - a * c) * d * c' * (1 - a * c) := by rw [ex, ey]; noncomm_ring
  have z : a * c * ((1 - a * c) * d * c') = 0 := by rw [← mul_assoc, ← mul_assoc, mul_sub, h.idem_left]; simp
  have j := h.idem_left
  have j' := k.idem_left
  rw [← h.rank_left, ← k.rank_left]
  generalize (1 - a * c) * d * c' = g at z j' e
  generalize x * c + _ = t at w e
  generalize a * c = f at j z e
  have m : g * (1 - f) * g = g := by simp [mul_assoc, sub_mul, z, j']
  have u : g * (1 - f) * (g * (1 - f)) = g * (1 - f) := by rw [← mul_assoc, m]
  have z₁ : f * (g * (1 - f)) = 0 := by rw [← mul_assoc, z, zero_mul]
  have z₂ : g * (1 - f) * f = 0 := by simp [mul_assoc, sub_mul, j]
  grw [← Valued.Basic.rank_le_rks (by simp only [mul_add, add_mul, j, u, z₁, z₂, add_zero, zero_add]) e w, rank_add j u z₁ z₂,
    ← rank_mul_le_left (g * (1 - f)) g, m]

theorem min_le_rksQuot {k R : Type} [NRing k] [NRing R] {ι : k →ᵣ R} {A γ} (gen : IsGeneric ι A γ) (j : k →ᵣ 𝒪 E) {X : (lin E).Sub Unit} {a n h : 𝒪 E} {b : E} {s : ℝ}
    (x : ∀ p ∈ swapsOf ι A, ∀ u, ran u ≤ X → ran (j p.2 * u) ≤ p.1 • X) (sw : ∀ p ∈ swapsOf ι A, ∀ u ∈ ({a, n, h} : Set _), j p.2 * u = p.1 • u * j p.2)
    (row : IsRow (a : E) (n * j γ * h : 𝒪 E) b) (l : 0 ≤ s) : min (rks 0 (n : E) - rk X) (rksQuot s X a + rks 0 (h : E)) ≤ rksQuot s X b := by
  obtain ⟨p, P⟩ := exists_projAlong X
  obtain ⟨c, S⟩ := exists_splits s (p * a)
  obtain ⟨m, e⟩ : ∃ m : 𝒪 E, (m : E) = (1 - p * a * c) * p := ⟨.mk _ (v_mul_nonneg (Valued.Basic.int_one_sub S.left) P.int), rfl⟩
  have key : ‖red (m * n) * red (j γ) * red h‖ = min ‖red (m * n)‖ ‖red h‖ := gen.rank_mul_of_swaps (red.comp j) fun ⟨g, θ⟩ o => by
    simp only [NHom.comp_apply]
    refine ⟨⟨red (g • m * j θ), ?_⟩, _, Valued.Generic.smul_eq_conj (j := red.comp j) (A := {red h}) (p := (g, θ))
      ⟨o.1, by simpa using congrArg red (sw _ o h (by simp))⟩ rfl⟩
    have z : g • (m : E) * j θ * (1 - p) = 0 := by
      rw [e, smul_mul', mul_assoc, mul_assoc, (P.smul g).ran_le.1 (x _ o _ P.ker.le), mul_zero]
    have : red (g • m * j θ) = red (g • m * j θ * m) := red_eq_red.2 <| (rks_nonneg ..).antisymm' <| by
      have ha : (j θ * a : E) = g • (a : E) * j θ := congrArg 𝒪.val (sw _ o a (by simp))
      have : g • (m : E) * j θ - g • (m : E) * j θ * m = g • (m * a : E) * (j θ * c * p) := calc
        _ = g • (m : E) * j θ * (1 - p) * (1 - a * c * p) + g • (m : E) * (j θ * a) * c * p := by
          generalize g • (m : E) = t; rw [e]; noncomm_ring
        _ = _ := by rw [z, ha]; simp [mul_assoc]
      push_cast
      grw [this, rks_mul_le_of_right (Valued.Basic.le_v_mid (j θ).v_nonneg S.inv P.int)]
      simpa [-smul_mul', e, sub_mul, mul_assoc] using S.null.le
    rw [← map_smul, ← map_mul, smul_mul', mul_assoc, ← sw _ o n (by simp), ← mul_assoc, map_mul]
    nth_rw 1 [this]; simp only [map_mul, mul_assoc]
  have low : rks 0 (n : E) ≤ rks 0 (m * n : E) + rk X + rks s (p * a) := by
    nth_rw 1 [show (n : E) = m * n + (1 - p) * n + p * a * c * (p * n) by rw [e]; noncomm_ring]
    grw [rks_add_le, rks_add_le, rks_le_rank 0 ((1 - p) * _), rks_le_rank 0 (p * a * c * _), rank_mul_le_left (1 - p), rank_mul_le_left (p * a * c),
      S.rank_left, ← P.ker, rk_ran]
  have := add_le_rks S l (v_mul_nonneg P.int (n * j γ * h).v_nonneg) (row.left.mul_left p) (row.right.mul_left p)
  simp only [← map_mul, rank_red, 𝒪.coe_mul, ← mul_assoc, ← e] at key this
  rw [P.rksQuot, P.rksQuot]
  grw [← this, key, low, ← min_add_add_left]; exact le_of_eq (by congr 1; ring)

theorem System.exists_trim (S : F.System) {a : 𝒪 E} (l : ran (a : E) ≤ S.N) {τ : ℝ} (p : 0 ≤ τ) (q : τ ≤ 1) :
    ∃ (H : (lin E).Sub Unit) (b : 𝒪 E), H ≤ S.N ∧ rk H = τ * S.unit ∧ ran (b : E) = ran (a : E) ⊔ H ∧ b ∣ a ∧
      ∀ (E' : Type) [VField E'] (x : F.VPoint E'), ∀ s ≥ 0,
        rksQuot s (x.pt S.B) (x.hom b) = min S.unit (rksQuot s (x.pt S.B) (x.hom a) + τ * S.unit) := by
  obtain ⟨A, c, st⟩ := exists_steady S.B
  obtain ⟨n, vn, i, e⟩ := exists_int_idem S.N
  have rn : ‖n‖ = rk S.N := by rw [← e, rk_ran]
  obtain ⟨h, vh, j, -, -, r⟩ := exists_part_int (r := τ * S.unit) i vn (mul_nonneg p S.unit_pos.le)
    (by grw [mul_le_of_le_one_left S.unit_pos.le q]; simp [rn, System.unit])
  lift n to 𝒪 E using vn
  lift h to 𝒪 E using vh
  obtain ⟨γ, g⟩ := (CField.serves E).exists_generic (((c.insert (h : E)).insert (n : E)).insert (a : E))
  obtain ⟨d, ed⟩ : ∃ d, d = n * 𝒪.ofConst E γ * h := ⟨_, rfl⟩
  obtain ⟨b, row⟩ := exists_isRow (a : E) d
  lift b to 𝒪 E using by simp [row.v_eq]
  have rd : ‖(d : E)‖ = τ * S.unit := ed ▸ ((g.mono (B := {(n : E), (h : E)}) (by grind)).rank_mul).trans (by
    rw [r, rn, min_eq_right]; grw [mul_le_of_le_one_left S.unit_pos.le q]; simp [System.unit])
  have ld : ran (d : E) ≤ S.N := ed ▸ (ran_mul_le ..).trans ((ran_mul_le ..).trans e.le)
  have eb : ran (b : E) = ran (a : E) ⊔ ran (d : E) :=
    (ran_le_sup.2 (row.span.imp fun _ h => h.imp fun _ h => h.2.2)).antisymm
      (sup_le (ran_le_ran.2 (row.left.imp fun _ => And.right)) (ran_le_ran.2 (row.right.imp fun _ => And.right)))
  refine ⟨_, b, ld, by rwa [rk_ran], eb, 𝒪.coe_divides.1 row.left, fun E' _ x s o => le_antisymm (le_min ?_ ?_) ?_⟩
  · have := rk_mono (sup_le ((linEmb x.hom.toOpHom).mono (eb.trans_le (sup_le l ld))) ((x.pt.mono S.lt.le).trans (x.pt_emb _).le))
    grw [rksQuot_le_exc_ran]; simpa [exc, System.unit] using this
  · grw [rksQuot_le_of_isRow (row.map x.hom), rksQuot_le_rks s _ (x.hom d), rks_le_rank, x.hom.rank_map, rd]
  have := min_le_rksQuot g (x.hom.int.comp (𝒪.ofConst E)) (X := x.pt S.B) (a := x.hom.int a) (n := x.hom.int n) (h := x.hom.int h) (b := x.hom b)
    (fun p m u k => by simpa using x.ran_mul_le (st p (Valued.Generic.swapsOf_anti (by grind) m)) k)
    (fun p m => by
      have k u (i) := congrArg x.hom (m.2 u i)
      simp only [map_mul, map_smul] at k
      rintro _ (rfl | rfl | rfl) <;> exact 𝒪.ext (k _ (by simp)))
    (by simpa [ed] using row.map x.hom) o
  simpa only [ValuedFieldHom.coe_int, ValuedFieldHom.rks_map, rks_idem i le_rfl, rks_idem j le_rfl, r, rn, Spec.rk_eq, System.unit] using this

end Grand.FunField
