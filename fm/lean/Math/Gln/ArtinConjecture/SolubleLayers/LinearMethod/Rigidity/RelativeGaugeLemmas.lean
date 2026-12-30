import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Rigidity.RigidMatrices
import Gln.ArtinConjecture.SolubleLayers.TwistPolynomials.CanonicalMatrices.Lifting
import Gln.ArtinConjecture.SolubleLayers.TwistPolynomials.RankBound.Lemmas

namespace ArtinSoluble.L.GaugeRigidity.Rel
open Matrix Charts G G.Can G.TwistRankBound Finset

set_option linter.unusedSectionVars false
variable {K k Q H ι : Type} [Field K] [Field k] [Fintype Q] [DecidableEq Q] [Fintype ι] [DecidableEq ι]
  [Fintype H] [DecidableEq H] [Group H] {p r R : ℕ} [Fact p.Prime]

theorem exists_fixed [CharP k p] (hp : IsPGroup p H) (W : Submodule k (H × ι → k)) (hW : ∀ n, ∀ v ∈ W, (fun z => v (n * z.1, z.2)) ∈ W)
    {v} (hv : v ∈ W) (v0 : v ≠ 0) : ∃ u : ι → k, u ≠ 0 ∧ (fun z => u z.2) ∈ W := by
  let := ZMod.algebra k p
  let A := Submodule.span (ZMod p) (Set.range fun n (z : H × ι) => v (n * z.1, z.2))
  have hA n : A ≤ A.comap (LinearMap.funLeft _ k fun z => (n * z.1, z.2)) := Submodule.span_le.2 <| by
    rintro _ ⟨m, rfl⟩; exact Submodule.subset_span ⟨m * n, by ext; simp [mul_assoc]⟩
  have AW : A ≤ W.restrictScalars _ := Submodule.span_le.2 (Set.range_subset_iff.2 fun n => hW n v hv)
  let : MulAction H A :=
    { smul n a := ⟨fun z => a.1 (n⁻¹ * z.1, z.2), hA _ a.2⟩
      one_smul a := Subtype.ext (funext fun z => congrArg a.1 (by simp))
      mul_smul _ _ a := Subtype.ext (funext fun z => congrArg a.1 (by simp [mul_assoc])) }
  have : Module.Finite (ZMod p) A := .span_of_finite _ (Set.finite_range _)
  have : Finite A := Module.finite_of_finite (ZMod p)
  have : Nontrivial A := ⟨⟨v, Submodule.subset_span ⟨1, by simp⟩⟩, 0, by simpa⟩
  obtain ⟨a, ha, a0⟩ := hp.exists_fixed_point_of_prime_dvd_card_of_fixed_point A
    (by rw [Module.natCard_eq_pow_finrank (K := ZMod p)]; exact dvd_pow (by simp) Module.finrank_pos.ne') (a := 0) fun _ => rfl
  have e : (fun z => a.1 (1, z.2)) = a.1 := funext fun z => Eq.trans (congrArg a.1 (by simp)) (congrFun (congrArg Subtype.val (ha z.1)) z)
  exact ⟨fun i => a.1 (1, i), fun h => a0 (Subtype.ext ((funext fun z => (congrFun h z.2).symm).trans e)), by rw [e]; exact AW a.2⟩

theorem le_rank [CharP k p] (h2 : (2 : k) ≠ 0) {ω : H →* ℤˣ} (hω : Function.Surjective ω) (hp : IsPGroup p ω.ker)
    {D : Matrix (ι × H) (ι × H) k} (inv : ∀ n q q' x y, D (q, n * x) (q', n * y) = D (q, x) (q', y))
    (r1 : r ≤ (branch D 1).rank) (r2 : r ≤ (branch D ω).rank) : r * Fintype.card H ≤ D.rank := by
  choose σ hσ using hω
  have ker (n : ω.ker) : ω n = 1 := n.2
  let E : ℤˣ × ω.ker ≃ H := ⟨fun z => z.2 * σ z.1, fun x => (ω x, ⟨x * (σ (ω x))⁻¹, by simp [hσ]⟩), fun z => by simp [hσ, ker], fun x => by simp⟩
  let B : Matrix (ι × H) (ι × H) k := of fun z w => ∑ n : ω.ker, D z (w.1, n * w.2)
  have col (χ : H →* ℤˣ) (hχ : ∀ n : ω.ker, χ n = 1) (q) :
      (fun z => (χ z.2 : ℤ) * branch D χ z.1 q) ∈ Submodule.span k (Set.range B.col) := by
    convert Submodule.sum_smul_mem (Submodule.span k (Set.range B.col)) (t := univ) (fun ε => ((χ (σ ε) : ℤ) : k))
      fun ε _ => Submodule.subset_span ⟨(q, σ ε), rfl⟩ using 1
    ext ⟨i, x⟩
    trans ∑ y, (χ y : ℤ) * D (i, x) (q, y)
    · simp only [branch, of_apply, Finset.mul_sum]
      exact Fintype.sum_equiv (.mulLeft x) _ _ fun y => by rw [← inv x]; simp; ring
    · rw [← E.sum_comp, Fintype.sum_prod_type]
      simp [B, E, hχ, Finset.mul_sum]
  have hB : r + r ≤ B.rank := by
    obtain ⟨a₁, b₁, d₁⟩ := (le_rank_iff _ _).1 r1
    obtain ⟨a₂, b₂, d₂⟩ := (le_rank_iff _ _).1 r2
    rw [rank_eq_finrank_span_cols]
    suffices h : LinearIndependent k (M := Submodule.span k (Set.range B.col))
      (Sum.elim (fun j => ⟨_, col 1 (fun _ => rfl) (b₁ j)⟩) fun j => ⟨_, col ω ker (b₂ j)⟩) by simpa using h.fintype_card_le_finrank
    refine Fintype.linearIndependent_iff.2 fun c hc => ?_
    have e1 i := congrFun (congrArg Subtype.val hc) (i, 1)
    have e2 i := congrFun (congrArg Subtype.val hc) (i, σ (-1))
    simp [hσ, mul_comm (c _)] at e1 e2
    refine Sum.forall.2 ⟨congrFun (eq_zero_of_mulVec_eq_zero (v := fun j => c (.inl j)) d₁ ?_),
      congrFun (eq_zero_of_mulVec_eq_zero (v := fun j => c (.inr j)) d₂ ?_)⟩ <;>
      refine funext fun i => mul_left_cancel₀ h2 ?_ <;> simp only [mulVec, dotProduct, submatrix_apply, Pi.zero_apply]
    · linear_combination e1 (a₁ i) + e2 (a₁ i)
    · linear_combination e1 (a₂ i) - e2 (a₂ i)
  obtain ⟨a, b, d⟩ := (le_rank_iff _ _).1 hB
  let C := D.submatrix id fun z : ω.ker × Fin (r + r) => ((b z.2).1, z.1 * (b z.2).2)
  have hC : LinearMap.ker C.mulVecLin = ⊥ := (Submodule.eq_bot_iff _).2 fun v hv => by_contra fun v0 => by
    obtain ⟨u, u0, hu⟩ := exists_fixed hp (LinearMap.ker C.mulVecLin) (fun n v hv => funext fun z =>
      (Fintype.sum_equiv ((Equiv.mulLeft n).prodCongr (.refl _)) _ _ fun w => by simp [C, mul_assoc, inv, Prod.map]).trans
        (congrFun hv (z.1, n * z.2))) hv v0
    refine u0 (eq_zero_of_mulVec_eq_zero d (funext fun i => ?_))
    simpa [mulVec, dotProduct, B, C, Finset.sum_mul, Fintype.sum_prod_type_right] using congrFun hu (a i)
  have := rank_null C
  rw [hC, finrank_bot, add_zero] at this
  refine le_trans (le_of_eq ?_) (this.ge.trans (rank_submatrix_le _ _ _))
  rw [← Fintype.card_congr E]; simp only [Fintype.card_prod, Fintype.card_units_int, Fintype.card_fin]; ring

variable [IsAlgClosed k] {g : Pair Q K} {G : Pair (Q × H) K} {U : Pair Q k}

theorem exists_reduction [IsAlgClosed K] {S : Sp K k} (hs : ∀ t, Sums (g t) (G t))
    (inv : ∀ t h q q' x y, G t (q, h * x) (q', h * y) = G t (q, x) (q', y)) (int : ∀ x, ∃ y, S.R (polys G x) y)
    (hg : ∀ t, S.M (g t) (U t)) (ne : ∀ t a b, a ≠ b → U t a b ≠ 0) :
    ∃ (T : Sp K k) (G' : Pair (Q × H) k), (∀ {x x'}, S.R x x' → T.R x x') ∧ ∀ t, T.M (G t) (G' t) := by
  obtain ⟨T, y, h1, h2⟩ := exists_specialisation_extension S (ents G) fun V hV ⟨t, a, b⟩ => by
    suffices h : G t a b ∈ (algebraMap V K).range by obtain ⟨v, e⟩ := h; exact (e ▸ v.2 : G t a b ∈ V)
    refine integral_of_pushes (g := of fun a b => ⟨g t a b, hV (hg t a b)⟩) Prod.fst_surjective
      (fun J => ⟨⟨_, hV (int (t, J)).choose_spec⟩, rfl⟩) (fun a b e => ?_) (fun a q => ?_) (fun X ⟨a, ha⟩ ⟨b, hb⟩ => ⟨a, ha, b, hb, ?_⟩) a b
    · exact ⟨(Equiv.refl _).prodCongr (.mulLeft (b.2 * a.2⁻¹)), Prod.ext e (by simp), rfl, Matrix.ext fun _ _ => inv _ _ _ _ _ _⟩
    · simp [sum_filter, Fintype.sum_prod_type_right, (hs t).row]
    · have n := ne t a b fun e => hb (e ▸ ha)
      exact (IsLocalRing.residue_ne_zero_iff_isUnit _).2 (isUnit_iff_exists_inv.2
        ⟨⟨_, hV ((hg t a b).inv n)⟩, Subtype.ext (mul_inv_cancel₀ ((hg t a b).ne_zero n))⟩)
  exact ⟨T, Gauge.pairOfEntries y, h1, fun t a b => h2 (t, a, b)⟩

theorem indep (hU : IsUniv id r U) (sp : Spec (ents g) (ents U)) : Gauge.Indep (⊥ : Subring K) (g false) := fun n a b h =>
  Gauge.indep_of_forall_spec (Ω := k) fun x => by
    refine ((sp.trans (hU.spec_sk (fun _ => rfl) (of fun i j => Function.extend (Prod.map a b) x 0 (i, j)))).comp
      fun t : Fin n × Fin n => (false, a t.1, b t.2)).congr (fun _ => rfl) fun t => ?_
    have e : Function.extend (Prod.map a b) x 0 (a t.1, b t.2) = x t := (a.injective.prodMap b.injective).extend_apply x 0 t
    simp [ents, Sk.sk, dagger, e, h]

theorem not_transposed (h2 : (2 : k) ≠ 0) (hU : IsUniv id r U) (sp : Spec (ents g) (ents U)) (hR : r ≤ R) (big : 24 * R + 16 ≤ Fintype.card Q)
    {d : Q → K} (hd : ∀ i, d i ≠ 0) (h : (g false - ArtinSoluble.G.gauge d (g true)ᵀ).rank ≤ R) : False := by
  rw [show g false = ArtinSoluble.G.gauge 1 (g false) by ext; simp [ArtinSoluble.G.gauge]] at h
  obtain ⟨V, Ω, _, j, f, y, _, e1, e2⟩ := Gauge.exists_place sp
  obtain rfl := Gauge.pmap_pairOfEntries e1
  have B := ((Gauge.Bound.one h).gauge (by simp) hd).reduce (G := Gauge.pairOfEntries y false) (G' := (Gauge.pairOfEntries y true)ᵀ) f
  have := B.sign (e := -1) (h := 0) (indep (g := Gauge.pmap f (Gauge.pairOfEntries y)) hU
    ((Gauge.spec_inj j.injective _).congr (fun s => (e2 s).symm) fun _ => rfl)) (by simp)
    (Gauge.rank_scale ((Gauge.rank_pmap j hU.rank).trans hR) id id 1 1 fun a b => by
      have : U true b a = -U true a b := by first | exact hU.skew true a b | exact hU.skew true b a
      simp [Gauge.pairOfEntries, e2, ents, diff, this]; ring) big
  exact h2 (j.injective (by rw [map_ofNat, map_zero]; linear_combination -this))

theorem exists_const (h2 : (2 : k) ≠ 0) (hU : IsUniv id r U) (sp : Spec (ents g) (ents U)) (good : ∀ t, Good (g t) (G t))
    (hg : (diff g).rank ≤ r) (big : lineCountBound r (Fintype.card H) ≤ Fintype.card Q) {δ : Q × H → K} (hδ : ∀ z, δ z ≠ 0) {b : Bool}
    (h : (G false - act b δ (G true)).rank ≤ r * Fintype.card H) :
    b = false ∧ ∃ (X : Finset Q) (c : K), enough r < X.card ∧ ∀ q ∈ X, ∀ x, δ (q, x) = c := by
  have pos := Fintype.card_pos (α := H)
  have hR : r ≤ r * Fintype.card H := Nat.le_mul_of_pos_right _ pos
  replace big : (r * Fintype.card H + r) * Fintype.card H + 24 * (r * Fintype.card H) + 16 + enough r ≤ Fintype.card Q := by
    unfold lineCountBound at big; unfold enough
    nlinarith [Nat.mul_le_mul_right (Fintype.card H) hR, Nat.mul_pos pos pos]
  generalize r * Fintype.card H = R, enough r = n at *
  let g' : Pair Q K := fun t => cond b (g t)ᵀ (g t)
  have hg' : (g' true - g' false).rank ≤ r := (rank_swap _ _).trans <| by
    cases b
    exacts [hg, (rank_transpose _).trans_le hg]
  obtain ⟨A, hA, eA⟩ : ∃ A : Matrix (Q × H) Q K, A.rank ≤ R ∧ ∀ z j, A z j = ∑ y, G false z (j, y) * δ (j, y) - δ z * g' true z.1 j := by
    refine ⟨_, (rank_mul_le_left _ (of fun z j => if z.1 = j then δ z else 0)).trans h, fun z j => ?_⟩
    cases b <;> simp [mul_apply, Fintype.sum_prod_type_right, sub_mul, act, ArtinSoluble.G.gauge, hδ, ← Finset.mul_sum, g', (good true).row, (good true).col]
  obtain ⟨Y, hY, cst⟩ := (good false).tight (g' false) (by cases b; exacts [rfl, ArtinSoluble.G.pminor_transpose _]) Q (.refl _) (R + r)
    (.span K (Set.range (A + diagonal δ * (g' true - g' false).submatrix (Prod.fst : Q × H → Q) id).row))
    (by rw [← rank_eq_finrank_span_row]
        exact (rank_add _ _).trans (add_le_add hA ((rank_mul_le_right _ _).trans ((rank_submatrix_le _ _ _).trans hg'))))
    (by omega) (fun q x => δ (q, x)) fun i x => Submodule.subset_span ⟨(i, x), by ext; simp [eA]; ring⟩
  obtain ⟨e, he⟩ := Function.Embedding.exists_of_card_le_finset (α := Fin (24 * R + 16 + n)) (s := Yᶜ) (by simp [card_compl]; omega)
  have hU' := hU.submatrix (fun _ => rfl) e.injective (c' := id) fun _ => rfl
  have sp' : Spec (ents fun t => (g t).submatrix e e) (ents fun t => (U t).submatrix e e) := sp.comp (Prod.map id (Prod.map e e))
  obtain ⟨d, hd, ed⟩ : ∃ d : _ → K, (∀ i, d i ≠ 0) ∧ ∀ i x, δ (e i, x) = d i :=
    ⟨fun i => δ (e i, 1), fun _ => hδ _, fun i x => cst _ (mem_compl.1 (he ⟨i, rfl⟩)) x 1⟩
  have rk : ((g false).submatrix e e - ArtinSoluble.G.gauge d ((g' true).submatrix e e)).rank ≤ R := by
    convert! (rank_mul_le_left _ (diagonal d⁻¹)).trans ((rank_submatrix_le A (fun i => (e i, 1)) e).trans hA) using 2
    ext; simp [eA, ed, ← Finset.sum_mul, (good false).row, ArtinSoluble.G.gauge, sub_mul, hd, div_eq_mul_inv]
  cases b
  swap
  · exact (not_transposed h2 hU' sp' hR (by simp) hd rk).elim
  obtain ⟨Z, hZ, c⟩ := Gauge.const_of_rank (indep hU' sp') hd rk ((rank_submatrix_le (diff g) e e).trans (hg.trans hR))
  have lt : n < Zᶜ.card := by simp [card_compl]; omega
  obtain ⟨m, hm⟩ := card_pos.1 lt.pos
  exact ⟨rfl, Zᶜ.map e, d m, by simpa, forall_mem_map.2 fun i hi x => (ed i x).trans (c i (mem_compl.1 hi) m (mem_compl.1 hm))⟩

theorem exists_ker (hU : IsUniv id r U) (sp : Spec (ents g) (ents U)) (ev : Even r) (hg : (diff g).rank ≤ r) (e : ι ↪ Q)
    (big : r < Fintype.card ι) {q : Q} (hq : ∀ i, e i ≠ q) : ∃ x, (diff g).submatrix id e *ᵥ x = 0 ∧ ∑ i, g true q (e i) * x i ≠ 0 := by
  by_contra! h
  have rk : (fromRows ((diff g).submatrix id e) ((g true).submatrix (fun _ : Unit => q) e)).rank ≤ r :=
    (rank_of_ker (B := (diff g).submatrix id e) fun x hx => funext (Sum.rec (congrFun hx) fun _ => h x hx)).trans ((rank_submatrix_le _ _ _).trans hg)
  obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le (α := Fin r) (β := ι) (by simpa using big.le)
  have ge : r ≤ ((diff U).submatrix id e).rank := (le_rank_iff _ _).2
    ⟨f.trans e, f, hU.det_ne (fun _ => rfl) ev (by simp) (f.trans e).injective (f.trans e).injective⟩
  refine big.not_ge (le_trans ?_ ((rank_submatrix_le _ id e).trans hU.rank))
  rw [← rank_one (R := k) (n := ι)]
  refine rank_of_ker fun x hx => ?_
  have key (C : Matrix Q Q k) : ∑ i, (U true + (C - Cᵀ)) q (e i) * x i = 0 := by
    have d : diff (fun t => U t + (C - Cᵀ)) = diff U := by simp [diff]
    obtain ⟨S, hS⟩ := Sp.of_spec (sp.trans (hU.spec (fun t => U t + (C - Cᵀ)) ⟨fun t a b => by
      have := hU.skew t a b
      simp only [id, Matrix.add_apply, Matrix.sub_apply, transpose_apply] at this ⊢
      linear_combination this, d ▸ hU.rank⟩))
    refine congrFun (ker_of_rank (B := (U true + (C - Cᵀ)).submatrix (fun _ : Unit => q) e) (le_trans (Sp.M.rank_le (S := S) ?_) (rk.trans ge)) hx) ()
    rw [← d]
    rintro (a | _) i
    exacts [(hS (false, a, e i)).sub (hS (true, a, e i)), hS (true, q, e i)]
  ext i
  have k0 : ∑ i, U true q (e i) * x i = 0 := by simpa using key 0
  simpa [add_mul, sum_add_distrib, k0, single_apply, hq] using key (single q (e i) 1)

theorem eq_const (hU : IsUniv id r U) (sp : Spec (ents g) (ents U)) (ev : Even r) (hs : ∀ t, Sums (g t) (G t)) (hg : (diff g).rank ≤ r)
    {δ : Q × H → K} (hδ : ∀ z, δ z ≠ 0) (h : (G false - ArtinSoluble.G.gauge δ (G true)).rank ≤ R) (e : ι ↪ Q) (big : r < Fintype.card ι) {c : K}
    (hc : ∀ i x, δ (e i, x) = c) (ge : R ≤ ((diff G).submatrix (Prod.map e id) (Prod.map e id)).rank) (w : Q × H) (hw : ∀ i, e i ≠ w.1) :
    δ w = c := by
  obtain ⟨x, hx, n⟩ := exists_ker hU sp ev hg e big hw
  obtain ⟨i⟩ := Fintype.card_pos_iff.1 big.pos
  have c0 : c ≠ 0 := hc i 1 ▸ hδ _
  let M := (G false - ArtinSoluble.G.gauge δ (G true)).submatrix id (Prod.map e id)
  have hM z : (M *ᵥ fun a => x a.1) z = (1 - δ z / c) * ∑ i, g true z.1 (e i) * x i := by
    refine sub_eq_zero.1 (Eq.trans ?_ (congrFun hx z.1))
    simp only [mulVec, dotProduct, Fintype.sum_prod_type, Finset.mul_sum, ← sum_sub_distrib]
    refine sum_congr rfl fun j _ => ?_
    simp [M, diff, ArtinSoluble.G.gauge, hc, ← Finset.sum_mul, ← Finset.sum_div, ← Finset.mul_sum, (hs _).row]; ring
  have := congrFun (ker_of_rank (A := M.submatrix (Prod.map e id) id) (B := M) (x := fun a => x a.1) (by
    convert! ((rank_submatrix_le _ (Sum.elim (Prod.map e id) id) (Prod.map e id)).trans h).trans ge using 2
    · ext (_ | _) _ <;> rfl
    · ext; simp [M, diff, ArtinSoluble.G.gauge, Prod.map, hc, c0]) (funext fun a => (hM (e a.1, a.2)).trans (by simp [hc, c0]))) w
  rw [hM] at this
  exact eq_of_div_eq_one (sub_eq_zero.1 ((mul_eq_zero.1 this).resolve_right n)).symm

end ArtinSoluble.L.GaugeRigidity.Rel
