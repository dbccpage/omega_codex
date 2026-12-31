import Gln.GaussianModel.ArthurParameters.AmbientVariety.Lattice.Forms
import Gln.GaussianModel.ArthurParameters.AmbientVariety.Lattice.PluckerCoordinates
import Gln.GaussianModel.Ramanujan.Lattice.Plucker

noncomputable section

namespace ArthurParameters.Ambient

open RamanujanBound

open Matrix Submodule Function Module Minors ArthurParameters.Ambient.Pair

variable {F : Local} {k S : Type} [Field k] [IsAlgClosed k] [Algebra F.𝔽 k] {n d r t a b : ℕ} {𝒯 : Kind F k n}

structure Pair.Embeds {ι : Type} (T : Set (Pair 𝒯)) (a b : ℕ) (c : ι → Marked 𝒯 → k) : Prop where
  isForm (i : ι) : IsForm T a b (c i)
  ne {m : Marked 𝒯} : m.pair ∈ T → ∃ i, c i m ≠ 0
  inj {m m' : Marked 𝒯} : m.pair ∈ T → m'.pair ∈ T → (∀ i, c i m = c i m') → m.pair = m'.pair
  closed {S : Type} {A : Affine k F.p S} {χ : ι → S → k} : (∀ i, χ i ∈ A.ring) →
    A.Closed {s | (∃ i, χ i s ≠ 0) → ∃ m, m.pair ∈ T ∧ ∀ i, c i m = χ i s}
  reflect {S : Type} {A : Affine k F.p S} {m : S → Marked 𝒯} : (∀ s ∈ A.pts, (m s).pair ∈ T) →
    (∀ s ∈ A.pts, ∃ t : S → k, t s ≠ 0 ∧ ∀ i, t * c i ∘ m ∈ A.ring) → Pairs A fun s => (m s).pair

namespace Plucker

open RamanujanBound.Plucker

variable {g : GL (Fin n) F.K} {x y : Fin n → F.UnramifiedCompletion k} {U V : Submodule k (Fin n → k)} {v : Fin d → Fin n → k} {w : Fin (𝒯.T.card + d) → Fin n → k} {m : Marked 𝒯}
  {z : Pair 𝒯} {A : Affine k F.p S}

theorem exists_lift (o : z.LiesOnComponent (g • .std ..)) (h : x ∈ z.upper.sub) : ∃ y, lift g y = x :=
  (Lat.mem_std'.1 (Lat.mem_smul.1 (Lat.extend_smul_std (F := F) (k := k) ▸ o.2 h))).imp fun _ e => by rw [lift, e]; exact smul_inv_smul (F.extendGL k g) x

theorem mem_iff (o : z.LiesOnComponent (g • .std ..)) (h : x ∈ z.upper.sub) : x ∈ (Lat.ofSub (F.W k) (F.extendGL k g) U).sub ↔ red g x ∈ U := by
  obtain ⟨y, rfl⟩ := exists_lift o h; rw [lift_mem, red_lift]

variable (𝒯 g) in
def gens (x : GL (Fin n) (F.UnramifiedCompletion k)) (j : Fin 𝒯.T.card) : Fin n → k := red g (x.1.col (𝒯.T.equivFin.symm j))

theorem red_sub (o : z.LiesOnComponent (g • .std ..)) {x} (h : Adapted 𝒯.T (lat g v) z.upper x) (c : Fin n → F.W k) :
    red g (x.1 *ᵥ (algebraMap _ _ ∘ c)) - ∑ j, (c (𝒯.T.equivFin.symm j)).res • gens 𝒯 g x j ∈ span k (.range v) := by
  choose y e using fun j => exists_lift o (h.col_mem j)
  have a : x.1 *ᵥ (algebraMap _ _ ∘ c) = lift g (of (flip y) *ᵥ c) := by
    rw [show x.1 = (F.extendGL k g).1 * (of (flip y)).map (algebraMap (F.W k) (F.UnramifiedCompletion k)) from Matrix.ext fun i j => (congrFun (e j) i).symm, ← mulVec_mulVec]
    exact congrArg ((F.extendGL k g).1 *ᵥ ·) (funext fun _ => (RingHom.map_mulVec ..).symm)
  have b : red g (x.1 *ᵥ (algebraMap _ _ ∘ c)) = ∑ j, (c j).res • red g (x.1.col j) := by
    ext; simp [a, ← e, mulVec, dotProduct, mul_comm, flip]
  rw [b, ← Finset.sum_add_sum_compl 𝒯.T, ← 𝒯.T.sum_coe_sort, ← 𝒯.T.equivFin.symm.sum_comp]
  simp only [gens, add_sub_cancel_left]
  exact Submodule.sum_mem _ fun j m => smul_mem _ _ ((mem_iff o (h.col_mem j)).1 (h.col_mem_lower (by simpa using m)))

theorem alt_scale (o : z.LiesOnComponent (g • .std ..)) {x} (h : Adapted 𝒯.T (lat g v) z.upper x) (u) (ω : Alt k n (𝒯.T.card + d)) :
    ω (Fin.append (gens 𝒯 g (x * whole u)) v) = corner 𝒯.T u * ω (Fin.append (gens 𝒯 g x) v) :=
  (alt_append ω ((of fun i j : 𝒯.T => (u i j).res)ᵀ.submatrix 𝒯.T.equivFin.symm 𝒯.T.equivFin.symm) 1
    (fun j => red_sub o h (u · (𝒯.T.equivFin.symm j))) (by simp [one_apply])).trans (by rw [det_one, mul_one, det_submatrix_equiv_self, det_transpose]; rfl)

theorem upper_eq_lat (o : z.LiesOnComponent (g • .std ..)) {x} (h : Adapted 𝒯.T (lat g v) z.upper x) (e : z.upper = lat g w) :
    z.upper = lat g (Fin.append (gens 𝒯 g x) v) := by
  have a (j) : gens 𝒯 g x j ∈ span k (.range (Fin.append (gens 𝒯 g x) v)) := subset_span ⟨j.castAdd _, by simp⟩
  have b : span k (.range v) ≤ span k (.range (Fin.append (gens 𝒯 g x) v)) := span_mono (Set.range_subset_iff.2 fun j => ⟨j.natAdd _, by simp⟩)
  refine le_antisymm (Lat.le_def.2 fun y m => (mem_iff o m).2 ?_) ?_
  · obtain ⟨c, e⟩ := Lat.mem_std'.1 (Lat.mem_smul.1 (h.1 ▸ m))
    obtain rfl := eq_inv_smul_iff.1 e
    exact (sub_mem_iff_left _ (Submodule.sum_mem _ fun j _ => smul_mem _ _ (a j))).1 (b (red_sub o h c))
  · rw [e, Lat.ofSub_le_ofSub, span_le, Set.range_subset_iff]
    exact Fin.addCases (fun j => by rw [Fin.append_left]; exact (mem_iff o (h.col_mem _)).1 (e.le (h.col_mem _)))
      fun j => by rw [Fin.append_right]; exact Lat.ofSub_le_ofSub.1 (h.le.trans e.le) (subset_span ⟨j, rfl⟩)

theorem adapted_right (e : m.pair.lower = lat g v) : Adapted 𝒯.T (lat g (fr F k ∘ v ·)) m.pair.upper m.y := by rw [← frob_lat, ← e]; exact m.right

variable (g a) in
def basic (P : Fin r → Alt k n d) (Q : Fin t → Alt k n (𝒯.T.card + d)) (m : Marked 𝒯) : k :=
  Classical.epsilon fun c => ∀ v, lat g v ≤ m.pair.lower → ∀ ω : Alt k n (𝒯.T.card + d),
    c * ω (Fin.append (gens 𝒯 g m.y) (fr F k ∘ v ·)) ^ a = ω (Fin.append (gens 𝒯 g m.x) v) ^ a * ((∏ l, P l v) * ∏ l, Q l (Fin.append (gens 𝒯 g m.x) v))

variable (lev : (g • Lat.std F.O F.K n).level + d = n)
include lev

theorem exists_bases (o : z.LiesOnComponent (g • .std ..)) : ∃ (v : Fin d → Fin n → k) (w : Fin (𝒯.T.card + d) → Fin n → k), z.lower = lat g v ∧ z.upper = lat g w := by
  simp only [LiesOnComponent, Between, Lat.map_scale, Lat.extend_smul_std] at o
  obtain ⟨U, u⟩ := Lat.exists_ofSub k o.1 (z.le.trans o.2)
  obtain ⟨V, v⟩ := Lat.exists_ofSub k (o.1.trans z.le) o.2
  exact exists_and_exists_comm.1 ⟨exists_lat (by simp; omega) u.symm, exists_lat (by simp; omega) v.symm⟩

theorem independent_lower (e : z.lower = lat g v) : LinearIndependent k v := (level_lat (g := g)).1 (by simp [← e]; omega)

theorem independent_upper (e : z.upper = lat g w) : LinearIndependent k w := (level_lat (g := g)).1 (by simp [← e]; omega)

theorem upper_eq (o : m.pair.LiesOnComponent (g • .std ..)) (e : m.pair.lower = lat g v) :
    m.pair.upper = lat g (Fin.append (gens 𝒯 g m.x) v) ∧ m.pair.upper = lat g (Fin.append (gens 𝒯 g m.y) (fr F k ∘ v ·)) := by
  obtain ⟨-, w, -, u⟩ := exists_bases lev o
  exact ⟨upper_eq_lat o (e ▸ m.left) u, upper_eq_lat o (adapted_right e) u⟩

theorem exists_ratio (o : m.pair.LiesOnComponent (g • .std ..)) (e : m.pair.lower = lat g v) : ∃ u ≠ 0,
    (∀ ω : Alt k n (𝒯.T.card + d), ω (Fin.append (gens 𝒯 g m.x) v) = u * ω (Fin.append (gens 𝒯 g m.y) (fr F k ∘ v ·))) ∧
      ∃ ω : Alt k n (𝒯.T.card + d), ω (Fin.append (gens 𝒯 g m.y) (fr F k ∘ v ·)) ≠ 0 := by
  obtain ⟨p, q⟩ := upper_eq lev o e
  obtain ⟨u, h, -⟩ := exists_factor fun i => (Lat.ofSub_inj.1 (p.symm.trans q)).le (subset_span ⟨i, rfl⟩)
  obtain ⟨I, z⟩ := exists_minor (independent_upper lev p)
  rw [h, mul_ne_zero_iff] at z
  exact ⟨u, z.1, h, _, z.2⟩

variable (sum : a + r + t = F.q * a) {P : Fin r → Alt k n d} {Q : Fin t → Alt k n (𝒯.T.card + d)}
include sum

theorem basic_spec (o : m.pair.LiesOnComponent (g • .std ..)) : ∀ v, lat g v ≤ m.pair.lower → ∀ ω : Alt k n (𝒯.T.card + d),
    basic a g P Q m * ω (Fin.append (gens 𝒯 g m.y) (fr F k ∘ v ·)) ^ a =
      ω (Fin.append (gens 𝒯 g m.x) v) ^ a * ((∏ l, P l v) * ∏ l, Q l (Fin.append (gens 𝒯 g m.x) v)) := by
  obtain ⟨v, -, e, -⟩ := exists_bases lev o
  obtain ⟨u, -, h, -⟩ := exists_ratio lev o e
  refine Classical.epsilon_spec (p := fun c => ∀ v, lat g v ≤ m.pair.lower → ∀ ω : Alt k n (𝒯.T.card + d), c * ω (Fin.append (gens 𝒯 g m.y) (fr F k ∘ v ·)) ^ a =
    ω (Fin.append (gens 𝒯 g m.x) v) ^ a * ((∏ l, P l v) * ∏ l, Q l (Fin.append (gens 𝒯 g m.x) v)))
    ⟨u ^ a * ((∏ l, P l v) * ∏ l, Q l (Fin.append (gens 𝒯 g m.x) v)), fun w l ω => ?_⟩
  obtain ⟨c, p, q⟩ := exists_factors 𝒯.T.card (w := w) fun i => Lat.ofSub_le_ofSub.1 (l.trans e.le) (subset_span ⟨i, rfl⟩)
  simp only [p, q, show ∀ x (ω : Alt k n (𝒯.T.card + d)), ω (Fin.append x w) = c * ω (Fin.append x v) from q (.id k), Finset.prod_mul_distrib, Fin.prod_const]
  rw [h, show fr F k c = c ^ F.q by rw [F.q_eq]; rfl, mul_pow, ← pow_mul, ← sum]; ring

theorem basic_eq (o : m.pair.LiesOnComponent (g • .std ..)) (e : m.pair.lower = lat g v) (e' : m.pair.upper = lat g w) :
    ∃ κ ≠ 0, ∀ (P : Fin r → Alt k n d) (Q : Fin t → Alt k n (𝒯.T.card + d)), basic a g P Q m = κ * ((∏ l, P l v) * ∏ l, Q l w) := by
  obtain ⟨u, z, h, ω, y⟩ := exists_ratio lev o e
  have p := (upper_eq lev o e).1
  obtain ⟨c, q, -⟩ := exists_factor fun i => (Lat.ofSub_inj.1 (p.symm.trans e')).le (subset_span ⟨i, rfl⟩)
  obtain ⟨I, x⟩ := exists_minor (independent_upper lev p)
  refine ⟨u ^ a * c ^ t, by simp [z, left_ne_zero_of_mul (q _ ▸ x)], fun P Q => mul_right_cancel₀ (pow_ne_zero a y) ?_⟩
  rw [basic_spec lev sum o v e.ge, h]; simp only [q, Finset.prod_mul_distrib, Fin.prod_const]; ring

theorem isForm_basic : IsForm {z | z.LiesOnComponent (g • .std ..)} a (a + t) (basic a g P Q) where
  weight m m' u u' o p x y := by
    obtain ⟨v, -, e, -⟩ := exists_bases lev o
    obtain ⟨-, -, -, ω, z⟩ := exists_ratio lev (m := m') (p ▸ o) (p ▸ e)
    have h := basic_spec lev sum (P := P) (Q := Q) o v e.ge ω
    refine mul_right_cancel₀ (pow_ne_zero a z) ((basic_spec lev sum (p ▸ o) v (p ▸ e.ge) ω).trans ?_)
    simp only [x, y, alt_scale o (e ▸ m.left), alt_scale o (adapted_right e), Finset.prod_mul_distrib, Fin.prod_const,
      mul_pow] at z ⊢
    rw [mul_mul_mul_comm (_ / _), h, div_mul_cancel₀ _ (pow_ne_zero _ (left_ne_zero_of_mul z))]; ring
  regular {S A m} f o := A.of_local fun s₀ p => by
    obtain ⟨v, -, e, -⟩ := exists_bases lev (o s₀ p)
    obtain ⟨-, -, -, ω, z⟩ := exists_ratio lev (o s₀ p) e
    choose x r l h using fun j => f.pairs.lower s₀ p (x := lift g fun i => .teich _ (v j i)) (by
      beta_reduce; rw [e, lift_mem]; exact subset_span ⟨j, rfl⟩)
    replace r j := red_mem (g := g) (r j) fun s p => exists_lift (o s p) ((m s).pair.le (l j s p))
    have X (j) : ∀ i, (fun s => gens 𝒯 g (m s).x j i) ∈ A.ring := red_mem (f.x · _) fun s p => exists_lift (o s p) ((m s).left.col_mem _)
    have Y (j) : ∀ i, (fun s => gens 𝒯 g (m s).y j i) ∈ A.ring := red_mem (f.y · _) fun s p => exists_lift (o s p) ((m s).right.col_mem _)
    refine ⟨_, pow_mem (alt_append_mem ω Y (v := fun s j => fr F k ∘ red g (x j s)) fun j i => pow_mem (r j i) _) a,
      A.congr (mul_mem (pow_mem (alt_append_mem ω X r) a) (mul_mem (fun_prod_mem (I := .univ) fun l => alt_mem (P l) r)
        (fun_prod_mem (I := .univ) fun l => alt_append_mem (Q l) X r))) fun s p => ?_, pow_ne_zero _ (by simpa [h] using z)⟩
    refine (basic_spec lev sum (o s p) _ ?_ ω).symm.trans (mul_comm ..)
    obtain ⟨v, -, e, -⟩ := exists_bases lev (o s p)
    rw [e, Lat.ofSub_le_ofSub, span_le, Set.range_subset_iff]
    exact fun j => (mem_iff (o s p) ((m s).pair.le (l j s p))).1 (e.le (l j s p))

omit sum
variable (total : a + (r + 1) + (t + 1) = F.q * a)
include total

section

variable {c : Index n d r × Index n (𝒯.T.card + d) t → Marked 𝒯 → k} (hc : c = fun I => basic a g (minor ∘ I.1) (minor ∘ I.2))
include hc

theorem rows_lat (o : m.pair.LiesOnComponent (g • .std ..)) (u : k) (h) :
    letI v := rows (fun I => u * c (I, h.2) m) h.1; letI w := rows (fun J => u * c (h.1, J) m) h.2
    (lat g v ≤ m.pair.lower ∧ lat g w ≤ m.pair.upper) ∧ (u * c h m ≠ 0 → m.pair.lower = lat g v ∧ m.pair.upper = lat g w) := by
  obtain ⟨v, w, e, e'⟩ := exists_bases lev o
  obtain ⟨κ, -, b⟩ := basic_eq lev total o e e'
  replace b (I) : u * c I m = u * κ * mon I v w := by simp [hc, b, mon, mul_assoc]
  obtain ⟨⟨p, x⟩, q, y⟩ := And.intro (left_spec b h) (right_spec b h)
  simp only [e, e', Lat.ofSub_le_ofSub, Lat.ofSub_inj, span_le, Set.range_subset_iff]
  exact ⟨⟨p, q⟩, fun z => ⟨(span_eq_of_independent (independent (x ▸ pow_ne_zero _ z)) p).symm,
    (span_eq_of_independent (independent (y ▸ pow_ne_zero _ z)) q).symm⟩⟩

theorem closed_cone {χ : _ → S → k} (h : ∀ I, χ I ∈ A.ring) :
    A.Closed {s | (∃ I, χ I s ≠ 0) → ∃ m : Marked 𝒯, m.pair.LiesOnComponent (g • .std ..) ∧ ∀ I, c I m = χ I s} := by
  have cone {s} (h : (∃ I, χ I s ≠ 0) → ∃ m : Marked 𝒯, m.pair.LiesOnComponent (g • .std ..) ∧ ∀ I, c I m = χ I s) : InCone (fr F k) (χ · s) := by
    by_cases! z : ∀ I, χ I s = 0
    · exact ⟨0, 0, 0, by simp [funext_iff], by simpa only [zero_mul]⟩
    obtain ⟨m, o, h⟩ := h z
    obtain ⟨v, w, e, e'⟩ := exists_bases lev o
    obtain ⟨κ, -, b⟩ := basic_eq lev total o e e'
    have l := And.intro m.pair.le m.pair.frob_le
    simp only [e, e', frob_lat, Lat.ofSub_le_ofSub, span_le, Set.range_subset_iff] at l
    exact ⟨κ, v, w, forall_and.2 l, fun I => (h I).symm.trans (hc ▸ b ..)⟩
  have C := closed_inCone (fr F k) (fun _ h => pow_mem h _) h
  intro s p out
  by_cases i : InCone (fr F k) (χ · s)
  case neg => exact (C s p i).imp fun _ h => ⟨h.1, h.2.1, fun t p m => h.2.2 t p (cone m)⟩
  obtain ⟨⟨H, z⟩, out⟩ := Classical.not_imp.1 out
  let B := C.sub.away (C.le_sub (h H))
  let V s := lat g (rows (χ ⟨·, H.2⟩ s) H.1)
  let W s := lat g (rows (χ ⟨H.1, ·⟩ s) H.2)
  have pair (s) (p : s ∈ B.pts) : IsPair 𝒯.T (V s) (W s) ∧ (𝒯.good (V s) (W s) → ∃ m : Marked 𝒯, m.pair.LiesOnComponent (g • .std ..) ∧ ∀ I, c I m = χ I s) := by
    obtain ⟨⟨-, κ, v, w, l, e⟩, z⟩ := p
    obtain ⟨⟨p, x⟩, q, y⟩ := And.intro (left_spec e H) (right_spec e H)
    rw [show V s = lat g v from Lat.ofSub_inj.2 (span_eq_of_independent (independent (x ▸ pow_ne_zero _ z)) p),
      show W s = lat g w from Lat.ofSub_inj.2 (span_eq_of_independent (independent (y ▸ pow_ne_zero _ z)) q)]
    simp only [e, mon, mul_ne_zero_iff, Finset.prod_ne_zero_iff, Finset.mem_univ, true_imp_iff] at z
    have i := (level_lat (g := g)).2 (independent (z.2.1 0))
    have j := (level_lat (g := g)).2 (independent (z.2.2 0))
    have o : ((g • Lat.std F.O F.K n).scale 1).extend k ≤ lat g v ∧ lat g w ≤ (g • Lat.std F.O F.K n).extend k := by
      simp only [Lat.map_scale, Lat.extend_smul_std]; exact ⟨Lat.le_ofSub, Lat.ofSub_le⟩
    have le : lat g v ≤ lat g w ∧ (lat g v).frob ≤ lat g w := by
      simp only [frob_lat, Lat.ofSub_le_ofSub, span_le, Set.range_subset_iff]; exact forall_and.1 l
    have P : IsPair 𝒯.T (lat g v) (lat g w) := ⟨le.1, le.2, by omega, by omega, _, o⟩
    refine ⟨P, fun good => ?_⟩
    let y : Pair 𝒯 := ⟨_, _, P, good⟩
    replace o : y.LiesOnComponent (g • .std ..) := o
    obtain ⟨κ', z', b⟩ := basic_eq lev total (m := y.mark) (v := v) (w := w) o rfl rfl
    obtain ⟨m, u, s, x⟩ := y.mark.exists_rescale (div_ne_zero z.1 z') (b := a + (t + 1)) (by omega)
    refine ⟨m, s.pair ▸ o, fun I => ?_⟩
    subst hc; beta_reduce
    rw [s.eq (isForm_basic lev total).1 o, x, b, show χ I _ = _ from e I]; simp [mon]; field_simp
  obtain ⟨f, ⟨N, φ, r, e⟩, n, v⟩ := 𝒯.closed (A := B) (L := V) (L' := W)
    (spanned fun _ _ => ⟨_, fun _ _ => Affine.le_away _ (C.le_sub (h _)), fun _ _ => le_rfl, rfl⟩)
    (spanned fun _ _ => ⟨_, fun _ _ => Affine.le_away _ (C.le_sub (h _)), fun _ _ => le_rfl, rfl⟩)
    (fun s p => (pair s p).1.left) (fun s p => (pair s p).1.right) (fun s p => (pair s p).1.level_lower) s ⟨⟨p, i⟩, z⟩ (mt (pair s ⟨⟨p, i⟩, z⟩).2 out)
  refine ⟨_, mul_mem (h H) r, by simp [e s p i, z, n], fun s p j => or_iff_not_imp_left.2 (fun z => ?_) |> mul_eq_zero.2⟩
  obtain ⟨m, o, b : ∀ I, c I m = _⟩ := j ⟨H, z⟩
  have := (rows_lat lev total hc o 1 H).2
  simp only [one_mul, b] at this
  have good := m.pair.good
  rw [(this z).1, (this z).2] at good
  rw [e s p (cone j), Pi.mul_apply, v s ⟨⟨p, cone j⟩, z⟩ good, mul_zero]

end

theorem embeds : Embeds {z : Pair 𝒯 | z.LiesOnComponent (g • .std ..)} a (a + (t + 1))
    fun I : Index n d r × Index n (𝒯.T.card + d) t => basic a g (minor ∘ I.1) (minor ∘ I.2) := by
  let c (I : Index n d r × Index n (𝒯.T.card + d) t) : Marked 𝒯 → k := basic a g (minor ∘ I.1) (minor ∘ I.2)
  have ne {m : Marked 𝒯} (o : m.pair.LiesOnComponent (g • .std ..)) : ∃ I, c I m ≠ 0 := by
    obtain ⟨v, w, e, e'⟩ := exists_bases lev o
    obtain ⟨κ, z, h⟩ := basic_eq lev total o e e'
    obtain ⟨⟨I, x⟩, J, y⟩ := And.intro (exists_minor (independent_lower lev e)) (exists_minor (independent_upper lev e'))
    exact ⟨⟨fun _ => I, fun _ => J⟩, by simp [c, h, x, y, z]⟩
  have key {m : Marked 𝒯} := rows_lat (m := m) lev total (c := c) rfl
  refine ⟨fun _ => isForm_basic lev total, ne, fun {m m'} o o' (e : ∀ I, c I m = c I m') => ?_, fun {S A χ} h => ?_, fun {S A m} o h => ?_⟩
  · obtain ⟨h, z⟩ := ne o
    obtain ⟨p, q⟩ := And.intro ((key o 1 h).2 (by simpa)) ((key o' 1 h).2 (by simpa [← e]))
    ext1 <;> simp only [p, q, e]
  · exact closed_cone lev total (c := c) rfl h
  · choose! u z r using h
    constructor <;> [apply spanned (g := g) (d := d); apply spanned (g := g) (d := 𝒯.T.card + d)] <;> intro s₀ p <;> obtain ⟨h, y⟩ := ne (o s₀ p)
    · exact ⟨fun s => rows (fun I => u s₀ s * c (I, h.2) (m s)) h.1, fun j i => r s₀ p (update h.1 0 (update (h.1 0) j i), h.2), fun s p => (key (o s p) ..).1.1,
        ((key (o s₀ p) ..).2 (mul_ne_zero (z s₀ p) y)).1⟩
    · exact ⟨fun s => rows (fun J => u s₀ s * c (h.1, J) (m s)) h.2, fun j i => r s₀ p (h.1, update h.2 0 (update (h.2 0) j i)), fun s p => (key (o s p) ..).1.2,
        ((key (o s₀ p) ..).2 (mul_ne_zero (z s₀ p) y)).2⟩

end Plucker

theorem Pair.exists_embeds (l : a < b) (l' : b < F.q * a) (B : Lat F.O F.K n) :
    ∃ (ι : Type) (_ : Finite ι) (c : ι → Marked 𝒯 → k), Embeds {z | z.LiesOnComponent B} a b c := by
  by_cases! h : ∃ z : Pair 𝒯, z.LiesOnComponent B
  · obtain ⟨g, rfl⟩ := MulAction.exists_smul_eq (GL (Fin n) F.K) (Lat.std ..) B
    obtain ⟨d, e⟩ := Int.le.dest (Finset.mem_Icc.1 h.choose_spec.level_mem).2
    obtain ⟨⟨t, rfl⟩, r, _⟩ := And.intro (Nat.exists_eq_add_of_lt l) (Nat.exists_eq_add_of_lt l')
    exact ⟨_, inferInstance, _, Plucker.embeds (r := r) e (by omega)⟩
  · exact ⟨Empty, inferInstance, nofun, nofun, fun o => (h _ o).elim, fun o => (h _ o).elim, by simp [Affine.Closed],
      fun o _ => ⟨fun s p => (h _ (o s p)).elim, fun s p => (h _ (o s p)).elim⟩⟩

end ArthurParameters.Ambient
