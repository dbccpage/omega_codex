import Gln.ArtinConjecture.SolubleLayers.TwistPolynomials.Gauge.Reduction
namespace ArtinSoluble.G.Gauge
open Matrix Charts
variable {σ ι R K K' : Type} [CommRing R] [Field K] [Field K'] [Fintype ι] [DecidableEq ι] {r : ℕ}
  {G G' G'' : Pair ι K} {H : Pair ι K'} {y : σ → K} {y' : σ → K'} {a : Bool × Finset ι → K}

theorem equiv_symm (h : Equivalent G G') : Equivalent G' G := by
  obtain ⟨d, hd, h | h⟩ := h
  · exact ⟨d⁻¹, by simp [hd], .inl fun e => gauge_inv hd (h e)⟩
  · exact ⟨d, hd, .inr fun e => by ext; simp only [h, gauge, of_apply, transpose_apply]; field_simp [hd]⟩

theorem equiv_trans (h : Equivalent G G') (h' : Equivalent G' G'') : Equivalent G G'' := by
  obtain ⟨d, hd, h⟩ := h
  obtain ⟨u, hu, h' | h'⟩ := h'
  · refine ⟨u * d, by simp [hu, hd], h.imp ?_ ?_⟩ <;> intro h e <;> ext <;> simp [h, h', gauge] <;> ring
  · refine ⟨u / d, by simp [hu, hd], h.symm.imp ?_ ?_⟩ <;> intro h e <;> ext <;> simp [h, h', gauge] <;> field_simp [hu, hd]

theorem equiv_polys (h : Equivalent G G') : polys G' = polys G := by
  obtain ⟨d, hd, h | h⟩ := h <;> ext <;> simp only [polys, h, pminor_gauge hd, pminor_transpose]

theorem equiv_rank (h : Equivalent G G') (hr : (diff G).rank ≤ r) : (diff G').rank ≤ r := by
  obtain ⟨d, hd, h | h⟩ := h
  · exact rank_scale hr id id d d⁻¹ fun _ _ => by simp [diff, h, gauge]; ring
  · exact rank_scale ((rank_transpose _).le.trans hr) id id d d⁻¹ fun _ _ => by simp [diff, h, gauge]; ring

theorem irred_ind {M : Matrix ι ι K} (h : Irred M) (P : ι → Prop) (step : ∀ a b, M a b ≠ 0 → P a → P b) (i j) (hi : P i) : P j :=
  by_contra fun hj => let ⟨a, ha, b, hb, e⟩ := h {i | P i} ⟨i, hi⟩ ⟨j, hj⟩; hb (step a b e ha)

theorem nonempty (h : General r H) : Nonempty ι := (Nat.card_pos_iff.1 (lt_of_lt_of_le four_pos (h.rigid true).four)).1

section Valuation
variable [IsDomain R] [ValuationRing R] [Algebra R K] [IsFractionRing R K] [IsAlgClosed K] {f : R →+* K'} [IsLocalHom f]
  {b : Bool × Finset ι → R} {P P' : Pair ι R}

theorem polys_eq (h : ∀ x, algebraMap R K (b x) = polys (pmap (algebraMap R K) P) x) : polys P = b :=
  funext fun x => IsFractionRing.injective R K (by rw [h, polys_pmap])

theorem exists_integral (h : General r H) (f : R →+* K') [IsLocalHom f] (hr : (diff G).rank ≤ r) (b : Bool × Finset ι → R)
    (h1 : ∀ x, algebraMap R K (b x) = polys G x) (h2 : ∀ x, f (b x) = polys H x) :
    ∃ P : Pair ι R, Equivalent G (pmap (algebraMap R K) P) ∧ ∃ u : ι → K', (∀ i, u i ≠ 0) ∧ ∀ e, H e = gauge u (pmap f P e) := by
  have := infinite_residue R K
  obtain ⟨d, P, hd, e, E⟩ := reduce h f hr fun x => ⟨_, h1 x, h2 x⟩
  obtain ⟨u, hu, E | E⟩ := equiv_symm E
  · exact ⟨P, ⟨d, hd, .inl e⟩, u, hu, E⟩
  · exact ⟨fun e => (P e)ᵀ, equiv_trans (G' := pmap _ P) ⟨d, hd, .inl e⟩ ⟨1, by simp, .inr fun e => by ext; simp [gauge]⟩, u, hu, E⟩

variable (K r H f b) in
structure Lift (P : Pair ι R) : Prop where
  red : ∀ e i j, f (P e i j) = H e i j
  polys : polys P = b
  rank : (diff (pmap (algebraMap R K) P)).rank ≤ r

def unitGauge (d : ι → Rˣ) (P : Pair ι R) : Pair ι R := fun e => of fun i j => ↑(d i * (d j)⁻¹) * P e i j

theorem map_unitGauge {R : Type} [CommRing R] (f : R →+* K') (d : ι → Rˣ) (P : Pair ι R) (e) :
    pmap f (unitGauge d P) e = gauge (fun i => f (d i)) (pmap f P e) := by
  ext; simp [unitGauge, gauge]; ring

theorem equiv_unitGauge {R : Type} [CommRing R] (f : R →+* K') (d : ι → Rˣ) (P : Pair ι R) :
    Equivalent (pmap f P) (pmap f (unitGauge d P)) := ⟨_, fun i => ((d i).isUnit.map f).ne_zero, .inl (map_unitGauge f d P)⟩

theorem equiv_of_general (h : General r G) (hr : (diff G').rank ≤ r) (e : polys G' = polys G) : Equivalent G G' := by
  obtain ⟨P, E, u, hu, E'⟩ := exists_integral (K := K) h (.id K) hr (polys G') (fun _ => rfl) (congrFun e)
  exact equiv_symm (equiv_trans E ⟨u, hu, .inl E'⟩)

theorem Lift.near (h : General r H) (l : Lift K r H f b P) (l' : Lift K r H f b P') :
    ∃ d : ι → Rˣ, (∀ i, f (d i) = 1) ∧ P' = unitGauge d P := by
  obtain ⟨o⟩ := nonempty h
  have irr := (h.rigid true).irred
  have inj := IsFractionRing.injective R K
  obtain ⟨d, hd, E⟩ := equiv_of_general (of_spec h (G := pmap (algebraMap R K) P)
    ((spec_inj inj (ents P)).trans (by simpa only [ents, l.red] using! spec_map f (ents P))) l.rank) l'.rank
    (by rw [polys_pmap, polys_pmap, l.polys, l'.polys])
  have key : ∀ Q : Pair ι R, (∀ e, pmap (algebraMap R K) P' e = gauge d (pmap (algebraMap R K) Q e)) →
      ∃ u : ι → Rˣ, f (u o) = 1 ∧ P' = unitGauge u Q := by
    intro Q E
    replace E : ∀ e i j, algebraMap R K (P' e i j) = d i * algebraMap R K (Q e i j) / d j := fun e => congrFun₂ (E e)
    choose u hu using fun j => irred_ind irr (fun i => ∃ u, algebraMap R K u = d i / d o) (fun i j n ⟨u, hu⟩ => by
      obtain ⟨v, hv⟩ := isUnit_of_map_unit f (P' true i j) (l'.red .. ▸ n.isUnit)
      refine ⟨u * Q true i j * ↑v⁻¹, ?_⟩
      rw [map_mul, map_mul, map_units_inv, mul_inv_eq_iff_eq_mul₀ (by simp), hv, E, hu]; field_simp [hd]) o j ⟨1, by simp [hd]⟩
    have e : ∀ e i j, P' e i j * u j = u i * Q e i j := fun e i j => inj (by simp only [map_mul, E, hu]; field_simp [hd])
    have uo : f (u o) = 1 := by rw [show u o = 1 from inj (by simp [hu, hd]), map_one]
    have ne : ∀ i, f (u i) ≠ 0 := fun i z => one_ne_zero (uo ▸ irred_ind irr (fun i => f (u i) = 0)
      (fun i j n z => by simpa [l'.red, n, z] using congrArg f (e true i j)) i o z)
    lift u to ι → Rˣ using fun i => isUnit_of_map_unit f _ (ne i).isUnit
    refine ⟨u, uo, ?_⟩
    ext t i j
    rw [unitGauge, of_apply, Units.val_mul, mul_right_comm, Units.eq_mul_inv_iff_mul_eq]; exact e t i j
  obtain E | E := E
  · obtain ⟨u, uo, rfl⟩ := key P E
    exact ⟨u, fun j => irred_ind irr (fun i => f (u i) = 1) (fun i j n z => by simpa [unitGauge, l.red, z, n] using l'.red true i j) o j uo, rfl⟩
  · obtain ⟨u, uo, rfl⟩ := key (fun e => (P e)ᵀ) E
    refine (ne_transpose h true (d := fun i => f (u i)) (fun i => ((u i).isUnit.map f).ne_zero) ?_).elim
    ext i j
    rw [← l'.red]; simp [unitGauge, gauge, l.red]; ring

theorem Lift.mean (h : General r H) (l : Lift K r H f b P) {Δ : Type} [Fintype Δ] (hN : (Fintype.card Δ : K') ≠ 0)
    {Q : Δ → Pair ι R} (lQ : ∀ δ, Lift K r H f b (Q δ)) :
    ∃! M, Lift K r H f b M ∧ ∀ e i j, M e i j ^ Fintype.card Δ = ∏ δ, Q δ e i j := by
  refine existsUnique_of_exists_of_unique ?_ fun M M' ⟨m, e⟩ ⟨m', e'⟩ => ?_
  · choose d hd E using fun δ => l.near h (lQ δ)
    choose u hu fu using fun i => exists_root K f (n := Fintype.card Δ) (fun e => hN (by simp [e])) (∏ δ, d δ i) (by simp [hd])
    have eq := equiv_unitGauge (algebraMap R K) u P
    refine ⟨unitGauge u P, ⟨by simp [unitGauge, fu, l.red], polys_eq (K := K) fun x => by rw [equiv_polys eq, polys_pmap, l.polys],
      equiv_rank eq l.rank⟩, fun e i j => ?_⟩
    simp only [E, unitGauge, of_apply, mul_pow, Finset.prod_mul_distrib, ← Units.val_pow_eq_pow_val, ← Units.coe_prod, inv_pow, hu,
      Finset.prod_inv_distrib, Finset.prod_const, Finset.card_univ]
  obtain ⟨d, hd, rfl⟩ := m.near h m'
  ext t i j
  have := (e' t i j).trans (e t i j).symm
  simp only [unitGauge, of_apply, mul_pow] at this ⊢
  by_cases z : M t i j = 0
  · simp [z]
  rw [mul_eq_right₀ (pow_ne_zero _ z), ← sub_eq_zero, ← geom_sum_mul] at this
  rw [sub_eq_zero.1 ((mul_eq_zero.1 this).resolve_left fun a => hN (by simpa [hd] using congrArg f a)), one_mul]

theorem Lift.skew (h : General r H) (l : Lift K r H f b P) {c : ι → ι} (hc : Function.Involutive c) (hH : ∀ e, IsSkew c (H e))
    (fe : ∀ e (J : Finset ι), b (e, J.image c) = (-1) ^ J.card * b (e, J)) : ∃ M, Lift K r H f b M ∧ ∀ e, IsSkew c (M e) := by
  have dag {P} (l : Lift K r H f b P) : Lift K r H f b fun e => dagger c (P e) :=
    ⟨fun e i j => by simp [dagger, l.red, hH e i j], funext fun x => by
      rw [ArtinSoluble.G.polys, pminor_dagger hc.injective, show pminor (P x.1) (x.2.image c) = _ from congrFun l.polys (x.1, x.2.image c), fe, ← mul_assoc, ← mul_pow]; simp,
      rank_scale ((rank_transpose _).le.trans l.rank) c c (-1) 1 fun _ _ => by simp [diff, dagger]; ring⟩
  obtain ⟨M, ⟨m, e⟩, uq⟩ := l.mean h (Δ := Bool) (by simpa using two_ne h) (Q := fun t => cond t (fun e => dagger c (P e)) P)
    (Bool.forall_bool.2 ⟨l, dag l⟩)
  rw [Fintype.card_bool] at e
  have := uq _ ⟨dag m, fun t i j => by simp [dagger, e, hc _, mul_comm]⟩
  exact ⟨M, m, fun t i j => neg_eq_iff_eq_neg.1 (congrFun₃ this t i j)⟩

theorem Lift.invariant [CharZero K'] (h : General r H) (l : Lift K r H f b P) : ∃ M, Lift K r H f b M ∧
    ∀ δ : Equiv.Perm ι, (∀ e J, b (e, J.image δ) = b (e, J)) → (∀ e i j, H e (δ i) (δ j) = H e i j) → ∀ e, (M e).submatrix δ δ = M e := by
  classical
  let Δ : Submonoid (Equiv.Perm ι) :=
    { carrier := {δ | ∀ P, Lift K r H f b P → Lift K r H f b fun e => (P e).submatrix δ δ}
      one_mem' := fun _ => id
      mul_mem' := fun x y P l => y _ (x P l) }
  obtain ⟨M, ⟨m, e⟩, uq⟩ := l.mean h (Δ := Δ) (Nat.cast_ne_zero.2 Fintype.card_ne_zero) fun δ => δ.2 P l
  refine ⟨M, m, fun δ hb hH => ?_⟩
  have hδ : δ ∈ Δ := fun P l => ⟨by simp [l.red, hH], funext fun x => by
    rw [ArtinSoluble.G.polys, ← part_pminor_eq_pminor_submatrix δ.injective]; exact (congrFun l.polys (x.1, _)).trans (hb _ _),
    rank_scale l.rank δ δ 1 1 (by simp [diff])⟩
  refine congrFun (uq _ ⟨hδ M m, fun t i j => (e t _ _).trans ?_⟩)
  exact Fintype.prod_bijective (· * (⟨δ, hδ⟩ : Δ)) (Finite.injective_iff_bijective.1 (mul_left_injective _)) _ _ fun _ => rfl

end Valuation

theorem exists_pair₀ [IsAlgClosed K] (h : General r H) (hC : InC r a) (s : Spec a (polys H)) :
    ∃ G : Pair ι K, polys G = a ∧ (diff G).rank ≤ r := by
  obtain ⟨k, _, _, G, hr, s'⟩ := exists_pair_spec_polys_of_inC hC
  obtain ⟨V, Ω, _, j, f, y, _, y1, y2⟩ := exists_place s'
  obtain ⟨V', Ω', _, j', f', z, _, z1, z2⟩ := exists_place ((spec_inj j.injective a).trans s)
  obtain ⟨W, i, g, _, hi, hw⟩ := exists_comp V f V'
  choose w w1 w2 using fun x => hw (y x) (z x) ((y2 x).trans (z1 x).symm)
  have h1 : ∀ x, algebraMap W k (w x) = polys G x := fun x => by rw [← y1, ← w1]; exact (hi _).symm
  obtain ⟨P, E, -⟩ := exists_integral (general_map h j') (f'.comp g) hr w h1 fun x => by simp [polys_pmap, w2, z2]
  have e : polys P = w := polys_eq (K := k) (by rwa [equiv_polys E])
  obtain ⟨G', e', r'⟩ := exists_down j (a := a) (G := pmap (f.comp i) P) fun x => by rw [polys_pmap, e]; simp [w1, y2]
  refine ⟨G', e', r'.trans (le_trans ?_ (equiv_rank E hr))⟩
  rw [diff_pmap, diff_pmap]; exact rank_map_le _ _ (IsFractionRing.injective W k) _

theorem spec_of_hom {Ω : Type} [Field Ω] {i : R →+* K} (hi : Function.Injective i) (f : R →+* Ω) (j : K' →+* Ω) (P : Pair ι R) (z : σ → R)
    (h1 : ∀ s, i (z s) = y s) (h2 : ∀ s, f (z s) = j (y' s)) (hP : ∀ e a b, f (P e a b) = j (H e a b)) :
    Spec (Sum.elim (ents (pmap i P)) y) (Sum.elim (ents H) y') := by
  refine Spec.trans ?_ (spec_inj j.injective _)
  convert (spec_inj hi (Sum.elim (ents P) z)).trans (spec_map f _) using 1 <;> ext (s | s) <;> simp [ents, h1, h2, hP]

theorem exists_equiv [IsAlgClosed K] [Uncountable K] [Finite σ] (h : General r H) (hr : (diff G).rank ≤ r)
    (s : Spec (Sum.elim (polys G) y) (Sum.elim (polys H) y')) :
    ∃ G', Equivalent G G' ∧ Spec (Sum.elim (ents G') y) (Sum.elim (ents H) y') := by
  obtain ⟨V, Ω, _, j, f, z, _, z1, z2⟩ := exists_place s
  obtain ⟨P, E, u, hu, e⟩ := exists_integral (general_map h j) f hr (z ∘ .inl) (fun _ => z1 _) fun x => by simp [polys_pmap, z2]
  obtain ⟨t : ι → K, ht⟩ := exists_generic (σ' := ι) (Sum.elim (ents (pmap (algebraMap V K) P)) y)
  obtain ⟨A, _, i, g, w, inj, un, w1, w2⟩ := (ht Ω _ u (spec_of_hom (H := pmap f P) (y' := j ∘ y') (IsFractionRing.injective V K) f (.id Ω) P
    (z ∘ .inr) (fun _ => z1 _) (fun _ => z2 _) fun _ _ _ => rfl)).exists_hom
  choose d hd using fun a => un (w (.inr a)) (by rw [w2]; exact hu a)
  let Q : Pair ι A := pairOfEntries fun s => w (.inl (.inl s))
  have q1 : pmap i Q = pmap (algebraMap V K) P := pmap_pairOfEntries fun _ => w1 _
  have q2 : pmap g Q = pmap f P := pmap_pairOfEntries fun _ => w2 _
  rw [← q1] at E
  refine ⟨_, equiv_trans E (equiv_unitGauge i d Q), spec_of_hom inj g j _ (fun s => w (.inl (.inr s))) (fun _ => w1 _) (fun _ => w2 _) fun t => ?_⟩
  have : pmap g (unitGauge d Q) t = pmap j H t := by rw [map_unitGauge, e, q2]; simp only [hd, w2]; rfl
  exact congrFun₂ this

theorem spec_empty {x : σ → K} {x' : σ → K'} (s : Spec x x') : Spec (Sum.elim x Empty.elim) (Sum.elim x' Empty.elim) := by
  convert s.comp (Sum.elim id Empty.elim) using 1 <;> ext (_ | ⟨⟨⟩⟩) <;> rfl

theorem exists_general (h : General r H) (s : Spec (polys G) (polys H)) (hr : (diff G).rank ≤ r) :
    ∃ (L : Type) (_ : Field L) (_ : IsAlgClosed L) (j : K →+* L) (M : _), Equivalent (pmap j G) M ∧ General r M := by
  obtain ⟨L, _, _, _, ⟨j⟩⟩ := exists_big K
  obtain ⟨M, E, s⟩ := exists_equiv h (rank_pmap j hr) (spec_empty (by rw [polys_pmap]; exact (spec_inj j.injective _).trans s))
  exact ⟨L, _, ‹_›, j, M, E, of_spec h (s.comp .inl) (equiv_rank E (rank_pmap j hr))⟩

theorem le_rank (h : General r H) (s : Spec (polys G) (polys H)) : r ≤ (diff G).rank := (le_total _ _).elim id fun hr => by
  obtain ⟨L, _, _, j, M, E, g⟩ := exists_general h s hr
  exact (rank_eq g).ge.trans (equiv_rank E (rank_pmap j le_rfl))

theorem unique (h : General r H) (s : Spec (polys G) (polys H)) (hr : (diff G).rank ≤ r) (hr' : (diff G').rank ≤ r)
    (e : polys G' = polys G) : Equivalent G G' := by
  obtain ⟨L, _, _, j, M, E, g⟩ := exists_general h s hr
  obtain ⟨d, hd, E⟩ := equiv_trans E (equiv_of_general g (rank_pmap j hr') (by rw [equiv_polys E, polys_pmap, polys_pmap, e]))
  obtain ⟨o⟩ := nonempty h
  rw [← e] at s
  have key : ∀ Q : Pair ι K, (∀ e, pmap j G' e = gauge d (pmap j Q e)) → ∃ u : ι → K, (∀ i, u i ≠ 0) ∧ ∀ e, G' e = gauge u (Q e) := by
    intro Q E
    replace E : ∀ e a b, j (G' e a b) = d a * j (Q e a b) / d b := fun e => congrFun₂ (E e)
    choose u hu using fun b => irred_ind ((h.rigid true).of_spec (G := G' true) (s.comp (true, ·))).irred (fun i => ∃ u, j u = d i / d o)
      (fun a b n ⟨u, hu⟩ => ⟨u * Q true a b / G' true a b, by
        rw [map_div₀, map_mul, div_eq_iff (by simpa using n), E, hu]; field_simp [hd]⟩) o b ⟨1, by simp [hd]⟩
    exact ⟨u, fun i => (map_ne_zero j).1 (by rw [hu]; simp [hd]), fun e => Matrix.ext fun a b => j.injective (by
      simp only [gauge, of_apply, map_div₀, map_mul, E, hu]; field_simp [hd])⟩
  exact E.elim (fun E => (key G E).imp fun _ a => ⟨a.1, .inl a.2⟩) fun E => (key (fun e => (G e)ᵀ) E).imp fun _ a => ⟨a.1, .inr a.2⟩

variable [IsAlgClosed K] [Uncountable K] [Finite σ]

theorem exists_pair (h : General r H) (hC : InC r a) (s : Spec (Sum.elim a y) (Sum.elim (polys H) y')) :
    ∃ G : Pair ι K, polys G = a ∧ (diff G).rank ≤ r ∧ Spec (Sum.elim (ents G) y) (Sum.elim (ents H) y') := by
  obtain ⟨G, rfl, hr⟩ := exists_pair₀ h hC (s.comp .inl)
  obtain ⟨G', E, s⟩ := exists_equiv h hr s
  exact ⟨G', equiv_polys E, equiv_rank E hr, s⟩

theorem exists_lift (h : General r H) (hC : InC r a) (s : Spec (Sum.elim a y) (Sum.elim (polys H) y')) :
    ∃ (V : ValuationSubring K) (Ω : Type) (_ : Field Ω) (j : K' →+* Ω) (f : V →+* Ω) (b P : _), IsLocalHom f ∧
      Lift K r (pmap j H) f b P ∧ (a = fun x => algebraMap V K (b x)) ∧
      ∀ M, Lift K r (pmap j H) f b M → Spec (Sum.elim (ents (pmap (algebraMap V K) M)) y) (Sum.elim (ents H) y') := by
  obtain ⟨G, rfl, hr, s⟩ := exists_pair h hC s
  obtain ⟨V, Ω, _, j, f, z, hf, z1, z2⟩ := exists_place s
  obtain rfl : pmap (algebraMap V K) (pairOfEntries (z ∘ .inl)) = G := pmap_pairOfEntries fun _ => z1 _
  exact ⟨V, Ω, _, j, f, _, pairOfEntries (z ∘ .inl), hf, ⟨fun _ _ _ => z2 _, rfl, hr⟩, polys_pmap _ _, fun M m =>
    spec_of_hom (IsFractionRing.injective V K) f j M (z ∘ .inr) (fun _ => z1 _) (fun _ => z2 _) m.red⟩

theorem exists_invariant [CharZero K'] (h : General r H) (hC : InC r a) (s : Spec (Sum.elim a y) (Sum.elim (polys H) y')) :
    ∃ G : Pair ι K, polys G = a ∧ (diff G).rank ≤ r ∧ Spec (Sum.elim (ents G) y) (Sum.elim (ents H) y') ∧
      ∀ δ : Equiv.Perm ι, (∀ e J, a (e, J.image δ) = a (e, J)) → (∀ e, (H e).submatrix δ δ = H e) → ∀ e, (G e).submatrix δ δ = G e := by
  obtain ⟨V, Ω, _, j, f, b, P, _, l, rfl, sp⟩ := exists_lift h hC s
  have : CharZero Ω := (RingHom.charZero_iff j.injective).1 ‹_›
  obtain ⟨M, m, inv⟩ := l.invariant (general_map h j)
  exact ⟨_, by rw [polys_pmap, m.polys], m.rank, sp M m, fun δ hb hH e => congrArg (Matrix.map · (algebraMap V K))
    (inv δ (fun e J => Subtype.ext (hb e J)) (fun e a b => congrArg j (congrFun₂ (hH e) a b)) e)⟩

theorem exists_skew_field (h : General r H) (hC : InC r a) (s : Spec (Sum.elim a y) (Sum.elim (polys H) y')) {c : ι → ι}
    (hc : Function.Involutive c) (hH : ∀ e, IsSkew c (H e)) (fe : ∀ e (J : Finset ι), a (e, J.image c) = (-1) ^ J.card * a (e, J)) :
    ∃ G : Pair ι K, polys G = a ∧ (diff G).rank ≤ r ∧ Spec (Sum.elim (ents G) y) (Sum.elim (ents H) y') ∧ ∀ e, IsSkew c (G e) := by
  obtain ⟨V, Ω, _, j, f, b, P, _, l, rfl, sp⟩ := exists_lift h hC s
  obtain ⟨M, m, sk⟩ := l.skew (general_map h j) hc (fun e a b => by simp [hH e a b]) fun e J => Subtype.ext (fe e J)
  exact ⟨_, by rw [polys_pmap, m.polys], m.rank, sp M m, fun e a b => by simp [sk e a b]⟩

variable (K) in
theorem exists_skew [IsDomain R] [ValuationRing R] [Algebra R K] [IsFractionRing R K] [IsAlgClosed K'] [Uncountable K'] (h : General r H)
    (f : R →+* K') [IsLocalHom f] (hf : Function.Surjective f) {c : ι → ι} (hc : Function.Involutive c) (hH : ∀ e, IsSkew c (H e))
    {a : Bool × Finset ι → R} (hC : InC r a) (fe : ∀ e (J : Finset ι), a (e, J.image c) = (-1) ^ J.card * a (e, J))
    (s : Spec (fun x => f (a x)) (polys H)) :
    ∃ G : Pair ι R, polys G = a ∧ (∀ e, IsSkew c (G e)) ∧ ((diff G).map (algebraMap R K)).rank ≤ r ∧ Spec (fun x => f (ents G x)) (ents H) := by
  obtain ⟨H', e, hr, s', sk⟩ := exists_skew_field h (inC_map hC f) (spec_empty s) hc hH (by simp [fe])
  have h' : General r H' := of_spec h (s'.comp .inl) hr
  obtain ⟨G, eG, rG⟩ := exists_pair₀ h (inC_map hC (algebraMap R K)) (((spec_inj (IsFractionRing.injective R K) a).trans (spec_map f a)).trans s)
  obtain ⟨P, E, u, hu, eu⟩ := exists_integral h' f rG a (by simp [eG]) (by simp [e])
  choose d hd using fun i => hf (u i)
  lift d to ι → Rˣ using fun i => isUnit_of_map_unit f _ (hd i ▸ (hu i).isUnit)
  replace E := equiv_trans E (equiv_unitGauge _ d P)
  have l : Lift K r H' f a (unitGauge d P) := ⟨fun e => congrFun₂ ((map_unitGauge f d P e).trans (by rw [eu, ← funext hd])),
    polys_eq (K := K) fun x => by rw [equiv_polys E, eG], equiv_rank E rG⟩
  obtain ⟨M, m, sk⟩ := l.skew h' hc sk fe
  exact ⟨M, m.polys, sk, diff_pmap (algebraMap R K) M ▸ m.rank, by simp only [ents, m.red]; exact s'.comp .inl⟩

end ArtinSoluble.G.Gauge
