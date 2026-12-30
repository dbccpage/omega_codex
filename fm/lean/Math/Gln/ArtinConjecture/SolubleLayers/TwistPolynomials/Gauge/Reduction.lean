import Gln.ArtinConjecture.SolubleLayers.TwistPolynomials.Gauge.RelativeGauge
import Gln.ArtinConjecture.SolubleLayers.TwistPolynomials.Gauge.Valuations
import Gln.ArtinConjecture.SolubleLayers.TwistPolynomials.Minors
namespace ArtinSoluble.G.Gauge
open Matrix Charts
variable {ι B k R R' K K' : Type} [CommRing R] [CommRing R'] [Field K] [Field K'] [Field k] [Fintype ι] [DecidableEq ι] {r : ℕ}

noncomputable def gen (c : B → B) (π : ι → B) (H₀ : Pair ι k) : Pair ι (MvPolynomial (B × B) k) :=
  fun e => of fun a b => .C (H₀ e a b) + (.X (π a, π b) - .X (c (π b), c (π a)))

structure Gen (r : ℕ) (H : Pair ι K) (c : B → B) (π : ι → B) (I : Finset B) (H₀ : Pair ι k) : Prop where
  two : (2 : k) ≠ 0
  invol : Function.Involutive c
  surj : Function.Surjective π
  fix : ∀ i ∈ I, c i = i
  card : 24 * r + 16 ≤ I.card
  spec : Spec (ents H) (ents (gen c π H₀))
  minor : ∀ X ⊆ I, X.card = r → ∃ a b : Fin r → ι, (∀ i, π (a i) ∈ X ∧ π (b i) ∈ X) ∧ ((diff H₀).submatrix a b).det ≠ 0

variable {G : Pair ι K} {H : Pair ι K'} {c : B → B} {π : ι → B} {I : Finset B} {H₀ : Pair ι k} {ρ : ι → ι → K' → Prop}

theorem exists_gen (h : General r H) : ∃ (k B : Type) (_ : Field k) (c : B → B) (π I : _) (H₀ : Pair ι k), Gen r H c π I H₀ := by
  obtain ⟨k, B, _, _, _, _, c, π, I, H₀, h1, h2, h3, h4, h5, h6, h7⟩ := h.spec
  refine ⟨k, B, _, c, π, I, H₀, h1, h2, h3, h4, by unfold enough at h5; omega, fun P hP => MvPolynomial.funext fun x => ?_, h7⟩
  rw [map_aeval, map_zero]
  convert h6 (of fun a b => x (a, b) - x (c b, c a)) (fun a b => by simp [h2 _]) P hP using 3
  ext; simp [ents, gen]

theorem rank_eq (h : General r H) : (diff H).rank = r := by
  obtain ⟨k, B, _, _, _, _, c, π, I, H₀, -, -, -, -, h5, h6, h7⟩ := h.spec
  obtain ⟨X, hX, e⟩ := I.exists_subset_card_eq (n := r) (by unfold enough at h5; omega)
  obtain ⟨a, b, -, e⟩ := h7 X hX e
  exact h.rank_le.antisymm (((le_rank_iff _ _).2 ⟨a, b, e⟩).trans (Spec.rank_le (by simpa using h6 0 (by simp [IsSkew]))))

theorem of_spec (h : General r H) (s : Spec (ents G) (ents H)) (hr : (diff G).rank ≤ r) : General r G := by
  obtain ⟨k, B, _, i1, i2, i3, c, π, I, H₀, h1, h2, h3, h4, h5, h6, h7⟩ := h.spec
  exact ⟨fun e => (h.rigid e).of_spec (s.polys.comp (e, ·)), hr, k, B, _, i1, i2, i3, c, π, I, H₀, h1, h2, h3, h4, h5,
    fun C hC => s.trans (h6 C hC), h7⟩

theorem rank_pmap (j : K →+* K') (h : (diff G).rank ≤ r) : (diff (pmap j G)).rank ≤ r :=
  (Spec.rank_le (H := pmap j G) (spec_map j (ents G))).trans h

theorem general_map (h : General r H) (j : K' →+* K) : General r (pmap j H) :=
  of_spec h (spec_inj j.injective (ents H)) (rank_pmap j h.rank_le)

theorem general_transpose (h : General r H) : General r fun e => (H e)ᵀ := by
  obtain ⟨k, B, _, i1, i2, i3, c, π, I, H₀, h1, h2, h3, h4, h5, h6, h7⟩ := h.spec
  refine ⟨fun e => (h.rigid e).of_spec (by rw [pminor_transpose]; exact .refl _), (rank_transpose (diff H)).le.trans h.rank_le,
    k, B, _, i1, i2, i3, c, π, I, fun e => (H₀ e)ᵀ, h1, h2, h3, h4, h5,
    fun C hC => (h6 Cᵀ fun a b => hC b a).comp fun x : Bool × ι × ι => (x.1, x.2.2, x.2.1), fun X hX e => ?_⟩
  obtain ⟨a, b, m, e⟩ := h7 X hX e
  exact ⟨b, a, fun i => (m i).symm, by rwa [← det_transpose]⟩

theorem two_ne (h : General r H) : (2 : K') ≠ 0 := fun e => by
  obtain ⟨k, B, _, _, _, _, c, π, I, H₀, h1, -, -, -, -, h6, -⟩ := h.spec
  exact h1 (by simpa using h6 0 (by simp [IsSkew]) 2 (by simpa using e))

theorem ne_transpose (h : General r H) (e) {d : ι → K'} (hd : ∀ i, d i ≠ 0) : H e ≠ gauge d (H e)ᵀ := fun eq => by
  classical
  obtain ⟨k, B, _, c, π, I, H₀, g⟩ := exists_gen h
  obtain ⟨a, ha, b, hb, z, hz, ab, az, bz⟩ := Finset.two_lt_card.1 (lt_of_lt_of_le (by omega) g.card)
  obtain ⟨⟨a, rfl⟩, ⟨b, rfl⟩, z, rfl⟩ := And.intro (g.surj a) (And.intro (g.surj b) (g.surj z))
  have t : ∀ a b, H e a b = d a * H e b a / d b := fun a b => congrFun₂ eq a b
  have := g.spec (.X (e, a, b) * .X (e, b, z) * .X (e, z, a) - .X (e, b, a) * .X (e, z, b) * .X (e, a, z)) (by
    simp only [map_sub, map_mul, MvPolynomial.aeval_X, ents, sub_eq_zero]
    rw [t a b, t b z, t z a]; field_simp [hd])
  have E : ∀ x y w : k, (H₀ e a b + x) * (H₀ e b z + y) * (H₀ e z a + w) - (H₀ e b a + -x) * (H₀ e z b + -y) * (H₀ e a z + -w) = 0 := by
    intro x y w
    simpa [ents, gen, g.fix _ ha, g.fix _ hb, g.fix _ hz, ab, az, bz, ab.symm, az.symm, bz.symm] using
      congrArg (MvPolynomial.eval fun s => if s = (π a, π b) then x else if s = (π b, π z) then y else if s = (π z, π a) then w else 0) this
  exact g.two (by linear_combination E 1 1 1 - E 1 1 0 - E 1 0 1 - E 0 1 1 + E 1 0 0 + E 0 1 0 + E 0 0 1 - E 0 0 0)

theorem Gen.indep (g : Gen r H c π I H₀) {s : I → ι} (hs : ∀ i, π (s i) = i) {n} (a b : Fin n ↪ I) (h : ∀ i j, a i ≠ b j) :
    AlgebraicIndependent k fun t : Fin n × Fin n => gen c π H₀ false (s (a t.1)) (s (b t.2)) := by
  let m (t : Fin n × Fin n) : B × B := (a t.1, b t.2)
  have hm : Function.Injective m := (Subtype.val_injective.comp a.injective).prodMap (Subtype.val_injective.comp b.injective)
  let E : B × B → MvPolynomial (Fin n × Fin n) k := Function.extend m (fun t => .X t - .C (H₀ false (s (a t.1)) (s (b t.2)))) 0
  refine .of_comp (MvPolynomial.aeval E) ?_
  convert MvPolynomial.algebraicIndependent_X (Fin n × Fin n) k using 1
  funext t
  have e1 : E (a t.1, b t.2) = _ := hm.extend_apply _ _ t
  have e2 : E (b t.2, a t.1) = 0 := Function.extend_apply' _ _ _ fun ⟨u, e⟩ => h u.1 t.2 (Subtype.ext (congrArg Prod.fst e))
  simp [gen, hs, g.fix, e1, e2]

theorem not_transposed (h : General r H) (b : Bound ρ (H false) (H true)ᵀ r) : False := by
  obtain ⟨k, B, _, c, π, I, H₀, g⟩ := exists_gen h
  obtain ⟨V, Ω, _, j, f, y, _, h1, h2⟩ := exists_place (g.spec.trans (spec_map (algebraMap _ (FractionRing (MvPolynomial (B × B) k))) _))
  obtain ⟨_, φ, inj, h2⟩ : ∃ (_ : Algebra k Ω) (φ : MvPolynomial (B × B) k →ₐ[k] Ω), Function.Injective φ ∧
      ∀ e a b, f (pairOfEntries y e a b) = φ (gen c π H₀ e a b) :=
    letI := ((j.comp (algebraMap (MvPolynomial (B × B) k) _)).comp MvPolynomial.C).toAlgebra
    ⟨this, ⟨j.comp (algebraMap _ _), fun _ => rfl⟩, j.injective.comp (IsFractionRing.injective _ _), fun e a b => h2 (e, a, b)⟩
  rw [← pmap_pairOfEntries h1] at b
  choose s hs using fun i : I => g.surj i
  have := ((Bound.reduce (G := pairOfEntries y false) (G' := (pairOfEntries y true)ᵀ) b f).comp s).sign (F := k) (e := -1)
    (h := (H₀ false + (H₀ true)ᵀ).submatrix s s)
    (fun n a b d => by simp only [submatrix_apply, map_apply, h2]; exact (g.indep hs a b d).map' inj) (by simp)
    (rank_scale (M := (0 : Matrix I I Ω)) (by simp) id id 0 0 fun a b => by simp [h2, gen, hs, g.fix]; ring) (by simpa using g.card)
  exact g.two ((map_eq_zero (algebraMap k Ω)).1 (by rw [map_ofNat]; linear_combination -this))

theorem Gen.fibres (g : Gen r H c π I H₀) (hr : (diff H).rank ≤ r) (b : Bound ρ (H false) (H true) r) :
    ∃ m, ∃ W ⊆ I, r + 2 ≤ W.card ∧ ∀ a, π a ∈ W → ρ a m 1 := by
  classical
  have most (s : I → ι) (hs : ∀ i, π (s i) = i) := (b.comp s).most (F := (⊥ : Subring K'))
    (fun n a b d => indep_of_spec (g.spec.comp fun t : Fin n × Fin n => (false, s (a t.1), s (b t.2))) (g.indep hs a b d))
    ((rank_submatrix_le (diff H) s s).trans hr) (by have := g.card; simp; omega)
  choose s hs using fun i : I => g.surj i
  obtain ⟨m, Y, hY, hm⟩ := most s hs
  let Bad : Finset I := {i | ∃ a, π a = i ∧ ¬ ρ a (s m) 1}
  have hc := g.card
  suffices ¬ 8 * r + 5 ≤ Bad.card by
    refine ⟨s m, Badᶜ.map (.subtype _), fun _ a => Finset.property_of_mem_map_subtype _ a,
      by rw [Finset.card_map, Finset.card_compl, Fintype.card_coe]; omega, fun a ha => by_contra fun n => ?_⟩
    obtain ⟨i, hi, e⟩ := Finset.mem_map.1 ha
    exact Finset.mem_compl.1 hi (Finset.mem_filter.2 ⟨Finset.mem_univ _, a, e.symm, n⟩)
  intro big
  obtain ⟨X, hX, cX⟩ := Finset.exists_subset_card_eq big
  choose t ht nt using fun i hi => (Finset.mem_filter.1 (@hX i hi)).2
  obtain ⟨m', Y', hY', hm'⟩ := most (fun i => if h : i ∈ X then t i h else s i) fun i => by split; exacts [ht _ _, hs _]
  obtain ⟨y, y1, y2⟩ := Finset.exists_mem_notMem_of_card_lt_card (s := Y') (t := X) (by omega)
  obtain ⟨z, -, hz⟩ := Finset.exists_mem_notMem_of_card_lt_card (s := X ∪ (Y ∪ Y')) (t := .univ) (by
    grw [Finset.card_union_le, Finset.card_union_le]; simp; omega)
  simp only [Finset.mem_union, not_or] at hz
  have := b.trans (hm' y y2) (b.inv (hm' z hz.2.2) one_ne_zero)
  rw [dif_pos y1, dif_neg hz.1] at this
  exact nt y y1 (by simpa using b.trans this (hm z hz.2.1))

def cof (D : Matrix ι ι R) (a : Fin (r + 1) → ι) (b : Fin r → ι) (i : Fin (r + 1)) : R :=
  (-1) ^ (i : ℕ) * (D.submatrix (a ∘ i.succAbove) b).det

theorem map_cof (f : R →+* R') {D : Matrix ι ι R} {D' : Matrix ι ι R'} (h : ∀ a b, f (D a b) = D' a b) (a) (b : Fin r → ι) (i) :
    f (cof D a b i) = cof D' a b i := by
  obtain rfl : D.map f = D' := Matrix.ext h
  simp [cof, RingHom.map_det, submatrix_map]

theorem sum_cof {M : Matrix (Fin (r + 1)) (Fin (r + 1)) K} (h : M.rank ≤ r) (D : Matrix ι ι K) (a) (b : Fin r → ι)
    (e : ∀ i l, M i l.succ = D (a i) (b l)) : ∑ i, cof D a b i * M i 0 = 0 := by
  have : M.det = 0 := by_contra fun n => by have := (le_rank_iff M _).2 ⟨id, id, n⟩; omega
  rw [← this, det_succ_column_zero]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [cof, mul_right_comm]; congr 2; ext; simp [e]

theorem all_one (h : General r H) (b : Bound ρ (H false) (H true) r) (i j : ι) : ρ i j 1 := by
  classical
  obtain ⟨k, B, _, c, π, I, H₀, g⟩ := exists_gen h
  obtain ⟨m, W, hW, cW, good⟩ := g.fibres h.rank_le b
  suffices key : ∀ j o x y, ρ j o x → ρ m o y → x = y by
    have : ∀ j, ρ j m 1 := fun j => by
      obtain ⟨x, a⟩ | ⟨x, a⟩ := b.total j m
      · exact key _ _ _ _ a (b.refl m) ▸ a
      · obtain rfl := key _ _ _ _ (b.refl j) a
        simpa using b.inv a one_ne_zero
    simpa using b.trans (this i) (b.inv (this j) one_ne_zero)
  intro j o x y hx hy
  obtain ⟨X', hX, cX⟩ := (W.erase (π j)).exists_subset_card_eq (n := r + 1) (le_trans (by omega) Finset.pred_card_le_card_erase)
  obtain ⟨z, X, hz, rfl, cX'⟩ := Finset.card_eq_succ.1 cX
  obtain ⟨z, rfl⟩ := g.surj z
  rw [Finset.insert_subset_iff, Finset.mem_erase, Finset.subset_erase] at hX
  obtain ⟨u, v, huv, hd⟩ := g.minor X (hX.2.1.trans hW) cX'
  have row : ∀ i, ρ (vecCons z u i) m 1 := Fin.cases (good _ hX.1.2) fun i => good _ (hX.2.1 (huv i).1)
  have e1 := sum_cof (b.rank (vecCons z u) (vecCons j v) (vecCons o fun _ => m) (vecCons x 1) (fun _ => vecCons y 1)
    (Fin.cases hx fun l => good _ (hX.2.1 (huv l).2)) fun i => Fin.cases (by simpa using b.trans (row i) hy) fun _ => row i)
    (diff H) (vecCons z u) v (by simp [diff])
  have e2 := sum_cof ((rank_submatrix_le _ (vecCons z u) (vecCons j v)).trans h.rank_le) (diff H) (vecCons z u) v fun _ _ => rfl
  have e3 : (x - y) * ∑ i, cof (diff H) (vecCons z u) v i * H false (vecCons z u i) j = 0 := by
    have := congrArg₂ (· - y * ·) e1 e2
    simp only [Finset.mul_sum, ← Finset.sum_sub_distrib, mul_zero, sub_zero] at this ⊢
    refine Eq.trans (Finset.sum_congr rfl fun i _ => ?_) this
    simp only [of_apply, submatrix_apply, cons_val_zero, diff, Matrix.sub_apply]; ring
  refine sub_eq_zero.1 ((mul_eq_zero.1 e3).resolve_right fun e => hd ?_)
  obtain ⟨A, _, α, f, P, s, h1, h2⟩ := exists_pmap g.spec
  have := s (∑ i, cof (diff P) (vecCons z u) v i * P false (vecCons z u i) j)
    (by simpa only [map_sum, map_mul, map_cof α (D := diff P) (D' := diff H) (by simp [diff, h1]), h1] using e)
  simp only [map_sum, map_mul, map_cof f (D := diff P) (D' := (diff H₀).map MvPolynomial.C) (by simp [diff, h2, gen]), h2,
    ← map_cof (MvPolynomial.C (σ := B × B)) (D := diff H₀) (D' := (diff H₀).map MvPolynomial.C) fun _ _ => rfl] at this
  have n1 : c (π j) ≠ π z := fun e => hX.1.1 (g.invol.injective (by rw [e, g.fix _ (hW hX.1.2)]))
  have n2 : ∀ i, π (u i) ≠ π z := fun i e => hz (e ▸ (huv i).1)
  have : cof (diff H₀) (vecCons z u) v 0 = 0 := by
    simpa [gen, Fin.sum_univ_succ, n1, n2] using congrArg (MvPolynomial.pderiv (π z, π j)) this
  simpa [cof, Function.comp_def] using this

theorem gauge_inv {d : ι → K} (hd : ∀ i, d i ≠ 0) {M N : Matrix ι ι K} (h : N = gauge d M) : M = gauge d⁻¹ N := by
  ext; simp only [h, gauge, of_apply, Pi.inv_apply]; field_simp [hd]

theorem reduce [IsDomain R] [ValuationRing R] [Algebra R K] [IsFractionRing R K] [Infinite (IsLocalRing.ResidueField R)] (h : General r H)
    (f : R →+* K') [IsLocalHom f] (hr : (diff G).rank ≤ r) (s : ∀ x, ∃ b, algebraMap R K b = polys G x ∧ f b = polys H x) :
    ∃ (d : ι → K) (G' : Pair ι R), (∀ i, d i ≠ 0) ∧ (∀ e, (G' e).map (algebraMap R K) = gauge d (G e)) ∧ Equivalent H (pmap f G') := by
  choose d P hd hP using fun e => exists_integral_gauge (R := R) (G := G e) fun J => (s (e, J)).imp fun _ a => a.1
  have hp : ∀ e, pminor ((P e).map f) = pminor (H e) := fun e => funext fun J => by
    obtain ⟨b, b1, b2⟩ := s (e, J)
    rwa [principalMinor_map₂, show pminor (P e) J = b from IsFractionRing.injective R K (by rw [← principalMinor_map₂, hP, pminor_gauge (hd e), b1]; rfl)]
  have b := Bound.one hr
  rw [gauge_inv (hd _) (hP false), gauge_inv (hd _) (hP true)] at b
  replace b := (b.gauge (by simp [hd]) (by simp [hd])).reduce f
  have main : ∀ H : Pair ι K', General r H → pminor ((P true).map f) = pminor (H true) → ∀ u : ι → K', (∀ i, u i ≠ 0) →
      (P false).map f = gauge u (H false) →
      ∃ G' : Pair ι R, (∀ e, (G' e).map (algebraMap R K) = gauge (d false) (G e)) ∧ ∀ e, (G' e).map f = gauge u (H e) := by
    intro H h hp u hu e0
    obtain ⟨v, hv, e1 | e1⟩ := hartfiel_loewy (h.rigid true) hp <;> rw [e0, e1] at b
    swap
    · exact (not_transposed h (b.gauge hu hv)).elim
    choose w w1 w2 using all_one h (b.gauge hu hv)
    refine ⟨fun e => cond e (of fun i j => w i j * P true i j) (P false), Bool.forall_bool.2 ⟨hP _, ?_⟩, Bool.forall_bool.2 ⟨e0, ?_⟩⟩ <;> ext i j
    · have : algebraMap R K (P true i j) = _ := congrFun₂ (hP true) i j
      simp only [cond_true, map_apply, of_apply, map_mul, this, eq_inv_of_mul_eq_one_left (w1 i j), gauge, Pi.inv_apply]
      field_simp [hd]
    · have : f (P true i j) = _ := congrFun₂ e1 i j
      simp only [cond_true, map_apply, of_apply, map_mul, this, w2, gauge]
      field_simp [hu, hv]
  obtain ⟨u, hu, e | e⟩ := hartfiel_loewy (h.rigid false) (hp false)
  · obtain ⟨G', a, b⟩ := main H h (hp true) u hu e
    exact ⟨_, G', hd _, a, u, hu, .inl b⟩
  · obtain ⟨G', a, b⟩ := main _ (general_transpose h) ((hp true).trans (pminor_transpose _).symm) u hu e
    exact ⟨_, G', hd _, a, u, hu, .inr b⟩

end ArtinSoluble.G.Gauge
