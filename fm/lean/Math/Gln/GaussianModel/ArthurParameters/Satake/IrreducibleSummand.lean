import Gln.GaussianModel.ArthurParameters.Satake.Idempotent

set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
noncomputable section
namespace ArthurParameters.Satake
open Matrix Cartan
open scoped Kronecker
variable {ι m : Type} [Fintype ι] [DecidableEq ι] {C : Cartan ι} [Fintype m] [DecidableEq m] {l : Level C}
  {V : Rep C m} {P : Matrix m m ℂ} {q : ℕ} {u u' : List C.Node} {x : Mat u u}

theorem dual_add (A B : Mat u u') : dual (A + B) = dual A + dual B := by ext; simp [dual, flip]; ring

theorem IsCyclic.close_dual {t} (h : IsCyclic (M := ℂ) q t) (big : 1 < q) {A B} (a : IsHom (H u) (H u) 0 A) (b : IsHom (H u) (H u) 0 B) (c : Close A B) :
    t u.reverse 0 (dual A) = t u.reverse 0 (dual B) := by
  obtain ⟨E, k, rfl⟩ := a.div_δ b c
  have p : IsHom _ _ (-1) _ := k.dual.cast
  rw [dual_add, show dual ((δ : Frac ι) • E) = (δ : Frac ι) • dual E by ext; simp [dual, flip]; ring, h.add b.dual.cast (p.left δ_mem), add_eq_left]
  exact eq_zero_of_zpow big one_ne_zero (by simpa using h.cyclic (IsHom.one.left (d := 1) δ_mem) p)

namespace Level.Summand
variable (S : l.Summand V P u) (maps : V.Maps V P) (prim : IsPrimitive x) (c : Close x (S.β * S.α)) (big : 1 < q)
include maps prim c big

theorem absorb_dual {t} (h : IsCyclic (M := ℂ) q t) (i) :
    t (u.reverse ++ [.inl i]) 0 ((dual x ⊗ₖ (1 : Mat [(.inl i : C.Node)] [.inl i])).submatrix Sub.append.symm Sub.append.symm) = (1 + q) * t u.reverse 0 (dual x) := by
  let s : C.Node := .inl i
  let X : Mat (s :: u) (s :: u) := (whisker s.aff x).submatrix Sub.cons.symm Sub.cons.symm
  have cast {w w' : List C.Node} (e : w = w') {A : Mat w w} {B : Mat w' w'} (k : ∀ (a b : Sub w) (a' b' : Sub w'), a.1 = a'.1 → b.1 = b'.1 → A a b = B a' b') : t w 0 A = t w' 0 B := by
    subst e; exact congrArg _ (Matrix.ext fun a b => k a b a b rfl rfl)
  refine (cast (List.reverse_cons (a := s)).symm (B := dual X) ?_).trans ?_
  · simp only [Sub.append.surjective.forall, Prod.forall, Sub.reverse.surjective.forall, Sub.cons.surjective.forall, Unique.forall_iff]
    intro a b a' b' c y c' y' p r
    obtain ⟨rfl, rfl⟩ : a = y ∧ b = c := by simpa [Sub.ext_iff, show (default : Sub ([] : List C.Node)).1 = [] from rfl] using p
    obtain ⟨rfl, rfl⟩ : a' = y' ∧ b' = c' := by simpa [Sub.ext_iff, show (default : Sub ([] : List C.Node)).1 = [] from rfl] using r
    rw [dual_apply, submatrix_apply, Equiv.symm_apply_apply, Equiv.symm_apply_apply]; have := root_ne_zero ((walkOf Node.aff u a.1)⁻¹ • s.aff)
    cases b <;> cases b' <;> simp [X, flip, walls, mul_smul, one_apply, Sub.ext_iff] <;> (try field_simp)
  obtain ⟨σ, τ, hσ, hτ, inv, refl⟩ := l.exists_refl V
  obtain ⟨n, r, comm⟩ := refl i
  obtain ⟨A, B, sum, k⟩ := r.exists_double l (comm P maps)
  have a := hσ.mul S.left rfl; have b := S.right.mul hτ rfl
  rw [← S.mul, ← Matrix.mul_assoc σ, Matrix.mul_assoc _ S.β] at sum k
  have c : Close x (S.β * τ * (σ * S.α)) := by rwa [Matrix.mul_assoc, ← Matrix.mul_assoc τ, inv, Matrix.one_mul]
  generalize σ * S.α = α at a sum k c; generalize S.β * τ = β at b sum k c
  have c := c.mul c; rw [prim.idem] at c
  choose J hJ cJ using fun z => ((((b.whisker l s).mul (k z).1 rfl).mul a (d := z.toNat)).submatrix (.refl _) (l.iso_cons ..).symm).lift
  choose Q hQ cQ using fun z => (((b.mul (k z).2.1 rfl).mul (a.whisker l s) (d := -z.toNat)).submatrix (l.iso_cons ..).symm (.refl _)).lift
  have jq (z) : IsHom _ _ 0 _ := (hJ z).mul (hQ z)
  have one (z) : t _ 0 (dual (J z * Q z)) = (q : ℂ) ^ (1 - z.toNat : ℤ) * t _ 0 (dual x) := by
    rw [h.close_dual big prim.hom ((hQ z).mul (hJ z)) (c.trans (.symm ?_)), dual_mul (hJ z).keeps (hQ z).keeps, dual_mul (hQ z).keeps (hJ z).keeps]
    · simpa only [sub_add_sub_cancel, sub_self, smul_eq_mul] using h.cyclic (i := 1 - z.toNat) (j := z.toNat - 1) ((hQ z).dual.cast (by simp; ring)) ((hJ z).dual.cast (by simp; ring))
    convert (cQ z).mul (cJ z) using 1; rw [submatrix_mul_equiv]
    simpa [Matrix.mul_assoc, ← whisker_mul, -whisker_apply] using congr(β * $((k z).2.2) * α).symm
  rw [h.close_dual big ((prim.hom.whisker _).submatrix (Same.word ..).symm (Same.word ..).symm) ((jq true).add (jq false)), dual_add,
    h.add (jq _).dual.cast (jq _).dual.cast, one, one]
  · simp [add_mul]
  refine .trans (B := (whisker (flat s) (β * α * (β * α))).submatrix Sub.cons.symm Sub.cons.symm) (fun _ _ => .ite _ ((c ..).act (step_lin (by rfl) _))) fun y z => .symm ?_
  convert ((cJ true).mul (cQ true) y z).add ((cJ false).mul (cQ false) y z) using 1; · rfl
  have := congr(whisker (flat s) β * $sum * whisker (flat s) α)
  rw [whisker_mul, whisker_mul] at this; simp only [Fintype.sum_bool, Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc] at this
  simp only [submatrix_mul_equiv, Matrix.mul_assoc, ← this]; rfl

theorem character_dual : HasCharacter q (dual x) fun g => ((q : ℝ) ^ (u.length + S.i) * l.poincare (q : ℝ)⁻¹ : ℝ) * (V.torus g⁻¹ * P).trace := by
  have ne : (q : ℂ) ≠ 0 := by simp; omega
  obtain ⟨y, p, k⟩ := prim.dual.hom.flat l
  obtain ⟨B, -⟩ := exists_base u.reverse
  obtain ⟨B', e⟩ := B.exists_dual
  obtain ⟨⟨F, f⟩, F', f'⟩ := And.intro (B.exists_frame l) (B'.exists_frame l)
  obtain ⟨G, val⟩ := l.exists_frame V false
  have := acts_of_absorb (l.soergel_word _) big p F fun T i => by
    obtain ⟨t, h, e⟩ := T.exists_isCyclic big
    have iso := (l.iso_append u.reverse [.inl i]).symm
    rw [← e _ _ _ prim.dual.hom p k, ← S.absorb_dual maps prim c big h i, e _ _ _ ((prim.dual.hom.kron_one _).submatrix (Same.append ..).symm (Same.append ..).symm)
      ((p.kron_one _).submatrix iso iso) fun _ _ => (k ..).mul (Close.one ..)]
    have := T.cyclic (l.soergel_word _) ((l.soergel_word _).append _) (IsMap.one.submatrix iso (.refl _)) ((p.kron_one _).submatrix (.refl _) iso) rfl
    rwa [submatrix_mul_equiv, submatrix_mul_equiv, zpow_zero, one_mul, one_mul, mul_one] at this
  convert this.hasCharacter big prim.dual.hom p k with g
  have val := val (q : ℝ)⁻¹ g⁻¹ P maps; push_cast at val ⊢
  rw [f _ _ _ _ prim.dual.hom p k, e _ ne _ _ prim.hom.keeps, ← f' _ _ _ _ prim.hom (S.right.mul S.left) c, ← S.left.1.keeps.turn_mul,
    G.cyclic F' (inv_ne_zero ne) (S.right.side _) (S.left.side _), S.right.1.keeps.turn_mul, S.mul, val]
  simp [zpow_add₀ ne, mul_assoc]

end Level.Summand

theorem IsPrimitive.moment_dual (prim : IsPrimitive x) (l n) :
    moment l (Satake.dual x) n = ∑ ε : Sub u, x ε ε * (sgn (walk u ε.1)⁻¹.lin * l (walk u ε.1)⁻¹ ^ n) := by
  classical
  rw [moment, ← Sub.reverse.sum_comp]; simp only [sign_eq_sgn]
  simp only [Sub.moves_reverse, walk_reverse, dual_apply, Satake.flip, of_apply, mul_div_cancel_right₀ _ (walls_ne_zero _ _),
    ← Finset.sum_fiberwise_of_maps_to (s := .univ) fun ε => Finset.mem_image_of_mem (a := ε) fun ε : Sub u => walk u ε.1]
  congr! 1 with y
  obtain ⟨r, e, -⟩ := exists_block_trace prim.idem (fun ε => walk u ε.1 = y) fun a b ne => by have := prim.hom.ep a b ne; simp only [wordOf_endpoint] at this; simp only [walk, this]
  have : y⁻¹ • (r : Frac ι) * (sgn y⁻¹.lin * l y⁻¹ ^ n) = r * (sgn y⁻¹.lin * l y⁻¹ ^ n) := by rw [← Int.cast_natCast, smul_int]
  rw [← e, Finset.smul_sum, Finset.sum_mul, Finset.sum_mul] at this
  convert this using 2 with ε m ε m <;> rw [(Finset.mem_filter.1 m).2]; ring

theorem trace_star (h : V.Maps V P) (idem : P * P = P) (g) : starRingEnd ℂ (V.torus g * P).trace = (V.torus (star g) * P).trace := by
  choose r e _ using fun ν => exists_block_trace idem (V.wt · = ν) fun _ _ ne => by rw [h.wt ne]
  have sum (g) : (V.torus g * P).trace = ∑ ν ∈ .image V.wt .univ, value g ν * r ν :=
    (Finset.sum_image' _ fun k _ => by rw [← e, Finset.mul_sum]; exact Finset.sum_congr rfl (by simp +contextual [DualRep.torus])).symm
  simp [sum, value]

theorem isCut (good : ∀ l : Level C, l.Good V) (min : V.IsMinimal P) : IsCut V.toDualRep P := fun l ample => by
  obtain ⟨L⟩ := ample.parts
  have good := good L.toLevel
  obtain ⟨u, nodes, S, fix⟩ := good.exists_summand min
  obtain ⟨x, prim, c⟩ := S.exists_primitive min fix
  obtain ⟨z, ne, mom⟩ := L.moments (m := m)
  obtain ⟨r, tr, r0⟩ := exists_trace min.idem
  have key (n) (le : n ≤ (positive C).card) : moment l x n = (if n = (positive C).card then (z * r : ℂ) • Δ C else 0) ∧
      moment l (dual x) n = if n = (positive C).card then (z * r : ℂ) • Δ C else 0 := by
    rw [← tr]; constructor
    · refine .trans ?_ (mom P.diag (-V.wt ·) (fun w f => by simpa using L.sum_weights min.maps w (f <| -·)) n le)
      exact .trans (by simp only [moment, sign_eq_sgn, mul_comm (x _ _)]) (S.ranks min.maps prim c fun y => sgn y.lin * l y ^ n)
    · refine .trans ?_ (mom P.diag V.wt (L.sum_weights (P := P) min.maps) n le)
      rw [prim.moment_dual, S.ranks min.maps prim c fun y => sgn y⁻¹.lin * l y⁻¹ ^ n]
      refine Fintype.sum_equiv (.inv _) _ _ fun w => .trans ?_ (L.sum_weights min.maps w⁻¹ fun ν => sgn w⁻¹ * l ⟨ν, w⁻¹⟩ ^ n)
      congr! 5; ext1 <;> simp
  refine ⟨u, x, prim, nodes, trace_star min.maps min.idem, fun big len => ⟨killedBy L good min.maps min.idem big len prim.hom (S.isPower min.maps c fix _),
    killedBy L good min.maps min.idem big len prim.dual.hom (S.isPower_dual min.maps prim c fix _)⟩, fun {q} big => ?_,
    fun n lt => by simpa [lt.ne] using key n lt.le, z * r, by simp [ne, r0, min.ne_zero], by simpa [-Complex.coe_smul] using key _ le_rfl⟩
  have pos : (0 : ℝ) < q := by simp; omega
  obtain ⟨p, le⟩ := L.poincare_pos pos
  refine ⟨q ^ (-S.i) * L.poincare q, _, by positivity, ?_, ?_, S.character_dual min.maps prim c big⟩
  · rw [mul_mul_mul_comm, ← zpow_add₀ pos.ne']; simpa [pos] using le
  · have a := good.acts big min.maps; rw [← S.mul] at a
    simpa [mul_assoc] using (a.swap (L.soergel_word u) good.soergel S.left S.right (by simp)).hasCharacter big prim.hom (S.right.mul S.left) c

end ArthurParameters.Satake
