import Gln.GaussianModel.ArthurParameters.Degeneration.FormalChart.CompletionIsomorphism
import Gln.GaussianModel.ArthurParameters.Degeneration.FormalChart.LeadingTerm
import Gln.GaussianModel.Ramanujan.Variety.Dimension.ClosedMaps

set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
noncomputable section
namespace ArthurParameters.Limit
open Function IsLocalRing RamanujanBound Variety Cut Cut.Jet
variable {k K R S : Type} [Field k] [Field K] [Algebra k K] [CommRing R] [Algebra k R] [CommRing S] {X : Variety k} [X.Projective] {T : Cone k}

def Around (x : X.Point) (l : X.A → S) : Prop := ∀ s : X.Form, s.val ∉ x.ideal → IsUnit (l s.val)

theorem Around.relevant {x : X.Point} {l : X.A →ₐ[k] R} (h : Around x l) : X.irr.map l = ⊤ :=
  have ⟨s, m, n⟩ := x.exists_form; Ideal.eq_top_of_isUnit_mem _ (Ideal.mem_map_of_mem l m) (h s n)

theorem exists_around [IsLocalRing R] {l : X.A →ₐ[k] R} (h : X.irr.map l = ⊤) : ∃ x : X.Point, ∀ s : X.Form, s.val ∉ x.ideal ↔ IsUnit (l s.val) :=
  ⟨Coords.pt ⟨(IsScalarTower.toAlgHom k R (ResidueField R)).comp l, fun le => RingHom.ker_ne_top (residue R) (top_unique (h.ge.trans (Ideal.map_le_iff_le_comap.2 le)))⟩,
    fun s => (Coords.mem_pt _ s.mem).not.trans (residue_ne_zero_iff_isUnit _)⟩

@[elab_as_elim] theorem form_induction {P : X.A → Prop} (a : X.A) (mem : ∀ s : X.Form, P s.val) (add : ∀ a b, P a → P b → P (a + b)) : P a :=
  X.O.sum_proj a ▸ Finset.sum_induction _ P add (mem ⟨0, 0, zero_mem _⟩) fun g _ => mem ⟨g, _, X.O.proj_mem g a⟩

abbrev Loc (x : X.Point) := Localization (denoms x)

theorem Around.exists_loc {x : X.Point} {l : X.A →+* S} (h : Around x l) : ∃ i : Loc x →+* S, ∀ a, i (algebraMap _ _ a) = l a :=
  ⟨IsLocalization.lift (M := denoms x) (g := l) fun ⟨_, s, n, e⟩ => e ▸ h s n, by simp⟩

theorem around_loc (x : X.Point) : Around x (algebraMap X.A (Loc x)) := fun s n => IsLocalization.map_units (M := denoms x) _ ⟨_, s, n, rfl⟩

theorem exists_trivial (x : X.Point) : ∃ χ : AddChar X.G (Loc x), ∀ g, ∃ a b : X.Form,
    a.val ∉ x.ideal ∧ b.val ∉ x.ideal ∧ a.deg + g = b.deg ∧ χ g * algebraMap _ _ b.val = algebraMap _ _ a.val := by
  obtain ⟨s, no, c⟩ := x.exists_chart
  obtain ⟨χ, h⟩ := c.exists_char
  refine ⟨(IsLocalization.Away.lift (S := s.Away) s.val (around_loc x s no)).toMonoidHom.compAddChar χ⁻¹, fun g => ?_⟩
  obtain ⟨n, a, m, e⟩ := h (-g)
  refine ⟨⟨_, a, m⟩, s ^ n, x.isUnit_ring_iff.1 ?_, by simpa using mt (x.isPrime.mem_of_pow_mem n) no, by simp,
    by simpa using congr(IsLocalization.Away.lift s.val (around_loc x s no) $e)⟩
  simpa [e] using ((χ.val_isUnit (-g)).mul ((IsLocalization.Away.algebraMap_isUnit s.val).pow n)).map (IsLocalization.Away.lift s.val (x.isUnit_ring_iff.2 no))

theorem exists_hom {A : Type} [CommRing A] [Algebra k A] (Γ : Subalgebra k (A × R)) (all : ∀ a, ∃ r, (a, r) ∈ Γ) (one : ∀ r, (0, r) ∈ Γ → r = 0) :
    ∃ f : A →ₐ[k] R, ∀ a, (a, f a) ∈ Γ := by
  let e := AlgEquiv.ofBijective ((AlgHom.fst k A R).comp Γ.val) ⟨(injective_iff_map_eq_zero _).2 (by
    rintro ⟨⟨a, r⟩, m⟩ (rfl : a = 0); exact Subtype.ext (Prod.ext rfl (one r m))), fun a => ⟨⟨_, (all a).choose_spec⟩, rfl⟩⟩
  exact ⟨((AlgHom.snd k A R).comp Γ.val).comp e.symm, e.surjective.forall.2 fun z => Set.mem_of_eq_of_mem (y := z.1) (Prod.ext rfl (by simp)) z.2⟩

theorem exists_model (v : X.Coords K) (V : ValuationSubring K) [Algebra k V] [IsScalarTower k V K] :
    ∃ (l : X.A →ₐ[k] V) (χ : AddChar X.G K), X.irr.map l = ⊤ ∧ ∀ s : X.Form, l s.val = χ s.deg * v.eval s.val := by
  obtain ⟨x, c⟩ := exists_centre (V.valuation.comap v.eval.toRingHom) (fun c => by
    simpa [IsScalarTower.algebraMap_apply k V K] using V.valuation_le_one (algebraMap k V c)) fun h => v.relevant fun _ m => V.valuation.zero_iff.1 (h m)
  have ne (s : X.Form) (n : s.val ∉ x.ideal) : v.eval s.val ≠ 0 := V.valuation.ne_zero_iff.1 (ne_zero_of_lt ((c (zero_mem _) s.mem n).2 (zero_mem _)))
  obtain ⟨χ, h⟩ := exists_trivial x
  obtain ⟨i, hi⟩ := Around.exists_loc (x := x) (l := v.eval.toRingHom) fun s n => (ne s n).isUnit
  have le (u : X.Form) : V.valuation (i (χ u.deg) * v.eval u.val) ≤ 1 ∧ (u.val ∉ x.ideal → 1 ≤ V.valuation (i (χ u.deg) * v.eval u.val)) := by
    obtain ⟨a, b, p, q, d, e⟩ := h u.deg
    have pos := V.valuation.pos_iff.2 (ne b q)
    rw [show i (χ u.deg) = v.eval a.val / v.eval b.val from eq_div_of_mul_eq (ne b q) (by simpa [hi] using congr(i $e)), div_mul_eq_mul_div, ← map_mul, map_div₀,
      div_le_one₀ pos, one_le_div₀ pos]
    exact ⟨(c (X.mul_mem a.mem u.mem d) b.mem q).1, fun n => (c b.mem (X.mul_mem a.mem u.mem d) (x.isPrime.mul_notMem p n)).1⟩
  let e := Variety.scale v.eval (i.toMonoidHom.compAddChar χ)
  have eq (u : X.Form) : e u.val = i (χ u.deg) * v.eval u.val := Variety.scale_apply _ _ u.mem
  have mem (a) : e a ∈ V := form_induction a (fun u => eq u ▸ (V.valuation_le_one_iff _).1 (le u).1) fun a b p q => map_add e a b ▸ add_mem p q
  refine ⟨⟨e.toRingHom.codRestrict V mem, fun c => Subtype.ext ((e.commutes c).trans (IsScalarTower.algebraMap_apply k V K c))⟩, i.toMonoidHom.compAddChar χ,
    Around.relevant (x := x) fun u n => (V.valuation_eq_one_iff _).2 ((congrArg _ (eq u)).trans ((le u).1.antisymm ((le u).2 n))), eq⟩

variable [IsDomain X.A]

omit [X.Projective] in
theorem exists_sat {θ : X.Form} {x : X.Point} {l : X.A →ₐ[k] R} (h : Around x l) (n : θ.val ∉ x.ideal) : ∃ e : Sat θ →ₐ[k] R, ∀ a, e (Sat.of θ a) = l a := by
  obtain ⟨e, p⟩ := exists_extension (Sat.of θ).toRingHom l.toRingHom (fun a z => by simp [(map_eq_zero_iff _ (Sat.of_injective θ)).1 z])
    fun f => have ⟨s, n, a, e⟩ := Sat.exists_den f n; ⟨_, a, h s n, e⟩
  exact ⟨⟨e, fun c => by simpa using p (algebraMap k _ c)⟩, p⟩

variable (ψ : Chart X T)

def Matches (l : T.B.A → S) (e : X.A → S) : Prop := ∃ (n : ℕ) (φ : Jet T.core n →+* S), (∀ a, φ (of T.core n a) = l a) ∧
  ∀ g, ∃ c, IsUnit c ∧ ∀ a ∈ X.deg g, e a = c * φ (tr T.core n (ψ.hom a))

variable {ψ} [IsAlgClosed k] [X.Integral] {y : T.B.Point}

theorem matches_of_ratios (hy : y ∈ T.B.zeros T.core) {l : T.B.A →+* S} {e : X.A →+* S} (p : Around y l) (q : Around (ψ.pt y) e) {n} (z : ∀ a ∈ T.core ^ n, l a = 0)
    (h : ∀ (b : X.Form) (v : T.B.Form), b.val ∉ (ψ.pt y).ideal → v.val ∉ y.ideal → ∀ a ∈ X.deg b.deg, ∀ u ∈ T.B.deg v.deg,
      ψ.jet n b.val * of T.core n u = ψ.jet n a * of T.core n v.val → e b.val * l u = e a * l v.val) : Matches ψ l e := by
  obtain ⟨φ, hφ⟩ := exists_eval l y p z
  have key (b : X.Form) (no : b.val ∉ (ψ.pt y).ideal) : IsUnit (φ (ψ.jet n b.val)) ∧ ∀ a ∈ X.deg b.deg, e b.val * φ (ψ.jet n a) = e a * φ (ψ.jet n b.val) := by
    obtain ⟨s, hs, v, mv, (f : _ * ψ.jet n _ = _), i⟩ := ψ.exists_frac b.mem n y
    have nv := mt (i y hy hs).2 no
    refine ⟨isUnit_of_dvd_unit (map_dvd φ (Dvd.intro_left _ f)) (hφ v ▸ p ⟨_, v, mv⟩ nv), fun a m => ?_⟩
    obtain ⟨t, ht, u, mu, (g : _ * ψ.jet n _ = _), -⟩ := ψ.exists_frac m n y
    have := h b (t * ⟨_, v, mv⟩) no (y.isPrime.mul_notMem ht nv) a m _ (T.B.mul_mem s.mem mu (add_left_comm ..)) (by simp only [Form.val_mul, map_mul, ← f, ← g]; ring)
    refine ((p s hs).mul (p t ht)).mul_left_cancel ?_
    simp only [← hφ, Form.val_mul, map_mul, ← f, ← g] at this ⊢; linear_combination this
  refine ⟨n, φ, hφ, fun g => ?_⟩
  obtain ⟨d, ⟨s, hs, ns⟩, b, hb, nb⟩ := (ψ.pt y).exists_add_mem_cone g
  obtain ⟨u, f⟩ := key ⟨_, b, hb⟩ nb
  obtain ⟨c, eq⟩ := ((q ⟨_, s, hs⟩ ns).mul u).dvd (a := e b * φ (ψ.jet n s))
  refine ⟨c, isUnit_of_dvd_unit (Dvd.intro_left _ eq.symm) ((q ⟨_, b, hb⟩ nb).mul (key ⟨_, s, hs⟩ ns).1), fun a m => ((q ⟨_, s, hs⟩ ns).mul u).mul_left_cancel ?_⟩
  have := f _ (X.mul_mem m hs)
  simp only [map_mul] at this; change _ = _ * (c * φ (ψ.jet n a))
  linear_combination φ (ψ.jet n a) * eq - this

variable (ψ y) in
def values (n : ℕ) (e : X.A →ₐ[k] R) : Subalgebra k (Loc y × R) where
  carrier := {z | ∃ (b : X.Form) (v : T.B.Form), b.val ∉ (ψ.pt y).ideal ∧ v.val ∉ y.ideal ∧ ∃ a ∈ X.deg b.deg, ∃ u ∈ T.B.deg v.deg,
    ψ.jet n b.val * of T.core n u = ψ.jet n a * of T.core n v.val ∧ algebraMap _ _ u = z.1 * algebraMap _ _ v.val ∧ e a = z.2 * e b.val}
  algebraMap_mem' c := ⟨1, 1, Ideal.one_notMem _, Ideal.one_notMem _, _, SetLike.algebraMap_mem_graded _ c, _, SetLike.algebraMap_mem_graded _ c, by
    simp [← IsScalarTower.algebraMap_apply, of]⟩
  mul_mem' := fun ⟨b, v, p, q, a, m, u, l, e, f⟩ ⟨b', v', p', q', a', m', u', l', e', f'⟩ => ⟨b * b', v * v', (ψ.pt y).isPrime.mul_notMem p p', y.isPrime.mul_notMem q q',
    _, X.mul_mem m m', _, T.B.mul_mem l l', by
      simp only [Form.val_mul, map_mul, f, f', Prod.fst_mul, Prod.snd_mul]; exact ⟨by linear_combination congr($e * $e'), by ring, by ring⟩⟩
  add_mem' := fun ⟨b, v, p, q, a, m, u, l, e, f⟩ ⟨b', v', p', q', a', m', u', l', e', f'⟩ => ⟨b * b', v * v', (ψ.pt y).isPrime.mul_notMem p p', y.isPrime.mul_notMem q q',
    _, add_mem (X.mul_mem m b'.mem) (X.mul_mem b.mem m'), _, add_mem (T.B.mul_mem l v'.mem) (T.B.mul_mem v.mem l'), by
      simp only [Form.val_mul, map_mul, map_add, f, f', Prod.fst_add, Prod.snd_add]
      exact ⟨by linear_combination ψ.jet n b'.val * of T.core n v'.val * e + ψ.jet n b.val * of T.core n v.val * e', by ring, by ring⟩⟩

theorem values_zero (p : ℕ) [Fact p.Prime] [CharP k p] (smooth : ∀ x ∈ ψ.core, Algebra.IsSmoothAt k x.ideal) (hy : y ∈ T.B.zeros T.core) (max : IsMax y)
    {e : X.A →ₐ[k] R} (ae : Around (ψ.pt y) e) {N} (nil : X.vanishing ψ.core ^ N ≤ RingHom.ker e) (j r) : (0, r) ∈ values ψ y (N + j) e → r = 0 := fun ⟨b, v, nb, nv, a, m, u, _, f, z, g⟩ => by
  obtain rfl : u = 0 := (IsLocalization.to_map_eq_zero_iff (M := denoms y) (Loc y) fun _ ⟨_, n, e⟩ => e ▸ mem_nonZeroDivisors_of_ne_zero (ne_zero_of_notMem n)).1 (z.trans (zero_mul _))
  obtain ⟨c, nc, f⟩ := ψ.exists_cancel hy max nv (u := ψ.jet (N + j) a) (v := 0) (by rw [mul_comm, ← f]; simp)
  obtain ⟨d, nd, f⟩ := Point.mem_near.1 (ψ.near_of_jet p smooth (n := N + j) (X.mul_mem c.mem m) (by simpa using f) ⟨y, hy, rfl⟩)
  simpa [g, (ae _ nd).mul_right_eq_zero, (ae _ nc).mul_right_eq_zero, (ae _ nb).mul_left_eq_zero] using nil (Ideal.pow_le_pow_right (N.le_add_right j) f)

theorem values_near {l : T.B.A →ₐ[k] R} {e : X.A →ₐ[k] R} (al : Around y l) (ae : Around (ψ.pt y) e) {N j} {π : R →+* S} {φ : Jet T.core j →+* S}
    (hφ : ∀ a, φ (of T.core j a) = π (l a)) (h : ∀ g, ∃ c, IsUnit c ∧ ∀ a ∈ X.deg g, π (e a) = c * φ (tr T.core j (ψ.hom a))) {i : Loc y →+* R}
    (hi : ∀ a, i (algebraMap _ _ a) = l a) {z r} : (z, r) ∈ values ψ y (N + j) e → π r = π (i z) := fun ⟨b, v, nb, nv, a, m, u, _, f, z, g⟩ => by
  obtain ⟨c, -, h⟩ := h b.deg
  have := congrArg φ (tr_mono (F := ψ.hom b.val * algebraMap _ _ u) (G := ψ.hom a * algebraMap _ _ v.val) (by simpa using f) (j.le_add_left N))
  have z := congr(π (i $z)); have g := congr(π $g); have ha := h a m; have hb := h _ b.mem
  simp only [map_mul, tr_algebraMap, hφ, hi, comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe] at this z g ha hb
  exact (((ae b nb).map π).mul ((al v nv).map π)).mul_left_cancel (by linear_combination π (l v.val) * (ha - g) - c * this - π (l u) * hb + π (e b.val) * z)

set_option maxHeartbeats 800000 in
theorem Matches.exists_lift (p : ℕ) [Fact p.Prime] [CharP k p] (smooth : ∀ x ∈ ψ.core, Algebra.IsSmoothAt k x.ideal) (hy : y ∈ T.B.zeros T.core) (max : IsMax y)
    {l : T.B.A →ₐ[k] R} {e : X.A →ₐ[k] R} (al : Around y l) (ae : Around (ψ.pt y) e) {N} (nil : X.vanishing ψ.core ^ N ≤ RingHom.ker e) {π : R →+* S} [IsLocalHom π]
    (h : Matches ψ (π ∘ l) (π ∘ e)) : ∃ l' : T.B.A →ₐ[k] R, Around y l' ∧ (∀ a, π (l' a) = π (l a)) ∧ Matches ψ l' e := by
  obtain ⟨j, φ, hφ, h⟩ := h
  obtain ⟨χ, triv⟩ := exists_trivial y
  obtain ⟨i, hi⟩ := Around.exists_loc (l := l.toRingHom) al
  let Γ := values ψ y (N + j) e
  have one := values_zero p smooth hy max ae nil j
  have unique {z r r'} (p : (z, r) ∈ Γ) (q : (z, r') ∈ Γ) : r = r' := sub_eq_zero.1 (one _ (by simpa using Γ.sub_mem p q))
  have near {z r} : (z, r) ∈ Γ → π r = π (i z) := values_near al ae hφ h hi
  let ν := Variety.scale (IsScalarTower.toAlgHom k T.B.A (Loc y)) χ
  have hν {g u} (m : u ∈ T.B.deg g) : ν u = χ g * algebraMap _ _ u := Variety.scale_apply _ _ m
  obtain ⟨f, hf⟩ : ∃ f : T.B.A →ₐ[k] R, ∀ a, (ν a, f a) ∈ Γ := exists_hom (Γ.comap (ν.prodMap (.id k R))) (fun a => form_induction a (fun u => by
    obtain ⟨s, v, -, nv, d, f⟩ := triv u.deg
    obtain ⟨b, nb, a, ma, g⟩ := ψ.exists_ratio hy max (N + j) (T.B.mul_mem s.mem u.mem d) v.mem nv
    exact (exists_eq_mul_left_of_dvd ((ae b nb).dvd (a := e a))).imp fun _ q =>
      ⟨b, v, nb, nv, a, ma, _, T.B.mul_mem s.mem u.mem d, g, show _ = ν u.val * _ by rw [hν u.mem, map_mul, ← f]; ring, q⟩)
    fun _ _ ⟨_, p⟩ ⟨_, q⟩ => ⟨_, add_mem p q⟩) fun r (m : (ν 0, r) ∈ Γ) => one r (map_zero ν ▸ m)
  let l' := Variety.scale f (i.toMonoidHom.compAddChar χ⁻¹)
  have hl {g u} (m : u ∈ T.B.deg g) : l' u = i (χ (-g)) * f u := Variety.scale_apply _ _ m
  have same (a) : π (l' a) = π (l a) := form_induction a (fun u => by
    rw [hl u.mem, map_mul, near (hf _), ← map_mul, ← map_mul, hν u.mem, ← mul_assoc, ← χ.map_add_eq_mul]; simp [hi]) (by simp +contextual only [map_add, implies_true])
  have al' : Around y l' := fun s n => (isUnit_map_iff π _).1 (same _ ▸ (al s n).map π)
  refine ⟨l', al', same, matches_of_ratios (l := l'.toRingHom) (e := e.toRingHom) (n := N + j) hy al' ae (fun a m => ?_) fun b v nb nv a ma u mu g => ?_⟩
  · rw [← T.B.O.sum_proj a]
    refine (map_sum l' ..).trans (Finset.sum_eq_zero fun g _ => (hl (T.B.O.proj_mem g a)).trans (mul_eq_zero_of_right _ (unique (hf _) ?_)))
    obtain ⟨s, v, -, nv, d, f⟩ := triv g
    exact ⟨1, v, Ideal.one_notMem _, nv, 0, zero_mem _, _, T.B.mul_mem s.mem (T.B.O.proj_mem g a) d,
      by simp [of_mem (T.B.O.proj_mem_of_mem (S := T.core ^ (N + j)) m g)], by rw [hν (T.B.O.proj_mem g a), map_mul, ← f]; ring, by simp⟩
  obtain ⟨⟨r, p⟩, z, q⟩ := And.intro (exists_eq_mul_left_of_dvd ((ae b nb).dvd (a := e a))) (exists_eq_mul_left_of_dvd ((around_loc y v nv).dvd (a := algebraMap _ _ u)))
  have : f u = r * f v.val := unique (hf u) (Set.mem_of_eq_of_mem (by rw [hν mu, q, hν v.mem, mul_left_comm]; rfl)
    (Γ.mul_mem (x := (z, r)) ⟨b, v, nb, nv, a, ma, u, mu, g, q, p⟩ (hf v.val)))
  change e _ * l' u = e a * l' _
  rw [hl mu, hl v.mem, this, p]; ring

end ArthurParameters.Limit
