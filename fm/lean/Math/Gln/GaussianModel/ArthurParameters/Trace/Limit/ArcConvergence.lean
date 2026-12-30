import Gln.GaussianModel.ArthurParameters.Trace.Limit.Perturbation

set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
noncomputable section
namespace ArthurParameters.Limit
open Function IsLocalRing RamanujanBound Variety Cut Cut.Jet Filter
variable {k K R S S' : Type} [Field k] [IsAlgClosed k] [Field K] [Algebra k K] [CommRing R] [Algebra k R] [CommRing S] [CommRing S'] {X : Variety k}
  [X.Projective] [X.Integral] [IsDomain X.A] {V : ValuationSubring K} [Algebra k V] [IsScalarTower k V K] {T : Cone k} {ψ : Chart X T} {g : X.G} {f : Sec X}

namespace Matches

theorem map {l : T.B.A → S} {e} (h : Matches ψ l e) (π : S →+* S') : Matches ψ (π ∘ l) (π ∘ e) :=
  have ⟨n, φ, p, h⟩ := h; ⟨n, π.comp φ, by simp [p], fun g => have ⟨c, u, h⟩ := h g; ⟨_, u.map π, fun a m => by simp [h a m]⟩⟩

theorem pt {l : T.B.Coords K} {e : X.Coords K} (h : Matches ψ l.eval e.eval) : l.pt ∈ T.B.zeros T.core ∧ ψ.pt l.pt = e.pt := by
  obtain ⟨n, φ, p, h⟩ := h
  have core : l.pt ∈ T.B.zeros T.core := l.mem_zeros.2 fun a m => eq_zero_of_pow_eq_zero (n := n) (by rw [← map_pow, ← p, of_mem (Ideal.pow_mem_pow m n), map_zero])
  refine ⟨core, Point.ext_forms fun a => ?_⟩
  obtain ⟨⟨s, no, u, m, f, i⟩, c, unit, h⟩ := And.intro (ψ.exists_frac a.mem n l.pt) (h a.deg)
  rw [i _ core no, l.mem_pt m, e.mem_pt a.mem, h _ a.mem, ← p, ← f]; simp [unit.ne_zero, p, mt (l.mem_pt s.mem).2 no]

theorem exists_pow {l : T.B.A →ₐ[k] R} {e : X.A →ₐ[k] R} (hl : T.B.irr.map l = ⊤) (he : X.irr.map e = ⊤) {J : Ideal R}
    (h : Matches ψ (Ideal.Quotient.mk J ∘ l) (Ideal.Quotient.mk J ∘ e)) : ∃ N, X.vanishing ψ.core ^ N ≤ J.comap e := by
  refine Ideal.exists_pow_le_of_le_radical_of_fg (fun a m => ?_) (IsNoetherian.noetherian _)
  rw [← Ideal.comap_radical, Ideal.mem_comap, Ideal.radical_eq_sInf, Ideal.mem_sInf]
  rintro P ⟨le, _⟩
  let i := IsScalarTower.toAlgHom k R P.ResidueField
  have := pt (l := fibre hl i) (e := fibre he i) (h.map (Ideal.Quotient.lift J i.toRingHom fun _ m => Ideal.algebraMap_residueField_eq_zero.2 (le m)))
  exact Ideal.algebraMap_residueField_eq_zero.1 ((fibre he i).mem_zeros.1 (le_vanishing.1 le_rfl (show _ ∈ ψ.core from ⟨_, this⟩)) a m)

theorem sections {y : T.B.Point} (hy : y ∈ T.B.zeros T.core) {x : X.Point} {l : T.Sec →+* S} {e : Sec X →+* S} (p : Around y (l ∘ T.toSec)) (q : Around x (e ∘ toSec X))
    (h : Matches ψ (l ∘ T.toSec) (e ∘ toSec X)) : ∃ n, ∀ g, ∃ c, IsUnit c ∧ ∀ f ∈ sec X g, ∀ u, tr T.core n (ψ.pull f) = tr T.core n (T.germ u) → e f = c * l u := by
  obtain ⟨n, φ, hφ, h⟩ := h
  choose c unit h using h
  simp only [comp_apply] at hφ h
  have mul (s t : X.Form) (a : s.val ∉ x.ideal) (b : t.val ∉ x.ideal) : c (s.deg + t.deg) = c s.deg * c t.deg := ((q s a).mul (q t b)).mul_left_cancel <| by
    have := h _ _ (X.mul_mem s.mem t.mem rfl)
    simp only [map_mul, comp_apply, h _ _ s.mem, h _ _ t.mem] at this ⊢; linear_combination -(c s.deg * c t.deg) * this
  refine ⟨n, fun g => ?_⟩
  obtain ⟨d, ⟨s, hs, ns⟩, b, hb, nb⟩ := x.exists_add_mem_cone g
  obtain ⟨r, eq⟩ := (unit d).dvd (a := c (g + d))
  refine ⟨r, isUnit_of_dvd_unit (Dvd.intro_left _ eq.symm) (unit _), fun f m u j => ?_⟩
  obtain ⟨t, no, a, frac⟩ := Sat.exists_den f (x := x) (Ideal.one_notMem _)
  obtain ⟨v, nv, w, frac'⟩ := Sat.exists_den (θ := T.θ) u (Cone.Pt.of y (Cone.unitForm_notMem hy)).off
  have : φ (tr T.core n (T.germ u)) = l u := (p ⟨_, v.val, T.part_le _ v.mem⟩ (mt (T.forget.mem_pt v.mem).2 nv)).mul_left_cancel <| by
    replace frac' : T.toSec v.val * u = T.toSec w := frac'
    simpa [hφ, ← congr(l $frac')] using congr(φ (tr T.core n (T.germ $frac')))
  have k := h _ _ (X.mul_mem (Sat.num_mem t.mem m frac) hs (add_assoc ..))
  rw [mul t ⟨_, b, hb⟩ no nb, map_mul, map_mul ψ.hom, ← ψ.pull_toSec a, ← frac] at k
  refine ((q t no).mul (q ⟨_, s, hs⟩ ns)).mul_left_cancel ?_
  simp only [map_mul, comp_apply, h _ _ hs, h _ _ t.mem, Chart.pull_toSec, j, this, eq] at k ⊢; linear_combination k

end Matches

theorem exists_jet {n} (m : f ∈ sec X g) (h : f ∈ ψ.fil n) (j) : ∃ N, tr T.core j (ψ.pull f) = tr T.core j (T.germ (∑ i ∈ .range (N + 1), ψ.coeff (n + i) f)) := by
  obtain ⟨N, deep⟩ := T.exists_depth (ψ.deg g) j
  have (N : ℕ) : let F := ψ.pull f - T.germ (∑ i ∈ .range N, ψ.coeff (n + i) f); F ∈ T.formalDegree (ψ.deg g) ∧
      ∀ i, (T.expand (ψ.deg g) F).coeff i = if i < n + N then 0 else ψ.coeff i f := by
    induction N with
    | zero => simpa [ψ.pull_mem m, ← ψ.series_eq m, ψ.coeff_apply] using Chart.mem_fil.1 h
    | succ N p =>
      have c := ψ.coeff_mem m (n + N)
      rw [Finset.sum_range_succ, map_add, ← sub_sub]
      refine ⟨sub_mem p.1 (Cone.germ_mem c), fun i => ?_⟩
      rw [Cone.expand_sub p.1 (Cone.germ_mem c), Cone.expand_germ c, HahnSeries.coeff_sub, p.2, HahnSeries.coeff_single]
      split_ifs <;> first | omega | simp [*]
  obtain ⟨p, q⟩ := this ((N - n).toNat + 1)
  exact ⟨_, sub_eq_zero.1 ((map_sub ..).symm.trans (deep _ p fun i l => (q i).trans (ite_eq_left (by omega))))⟩

theorem Flows.sections {τ : K} (ne : τ ≠ 0) {c} {l y : T.Sec →+* K} (h : Flows (action T) τ c (l ∘ T.toSec) (y ∘ T.toSec)) {x : T.B.Point}
    (off : T.unitForm.val ∉ x.ideal) (a : Around x (y ∘ T.toSec)) {γ n u} (m : u ∈ T.sec (γ, n)) : l u = τ ^ n * (c γ * y u) := by
  obtain ⟨⟨d, j⟩, s, ms, no, b, mb, e⟩ := (Cone.Pt.of x off).exists_den m
  have p := h _ _ _ ms; have q := h (d + γ) (j + n) _ mb
  simp only [comp_apply, ← e, map_mul, zpow_add₀ ne, c.map_add_eq_mul] at p q
  refine mul_left_cancel₀ (mul_ne_zero (zpow_ne_zero j ne) ((c.val_isUnit d).mul (a ⟨_, s, T.part_le _ ms⟩ (mt (Cone.Pt.mem_of ms).2 no))).ne_zero) ?_
  simp only [comp_apply]; linear_combination q - l u * p

theorem scale_sections {x : X.Point} {e v : Sec X →+* K} (a : Around x (e ∘ toSec X)) {χ : AddChar X.G K} (h : ∀ s : X.Form, e (toSec X s.val) = χ s.deg * v (toSec X s.val))
    (m : f ∈ sec X g) : e f = χ g * v f := by
  obtain ⟨s, no, b, frac⟩ := Sat.exists_den f (x := x) (Ideal.one_notMem _)
  have := h ⟨_, b, Sat.num_mem s.mem m frac⟩
  refine (a s no).mul_left_cancel ?_
  simp only [comp_apply, toSec, ← frac, map_mul, χ.map_add_eq_mul] at this h ⊢; linear_combination this - χ g * v f * h s

theorem Matches.exists_centre [IsLocalRing R] {l : T.B.A →ₐ[k] R} {e : X.A →ₐ[k] R} (hl : T.B.irr.map l = ⊤) (he : X.irr.map e = ⊤) {J : Ideal R} (ne : J ≠ ⊤)
    (h : Matches ψ (Ideal.Quotient.mk J ∘ l) (Ideal.Quotient.mk J ∘ e)) : ∃ y ∈ T.B.zeros T.core, IsMax y ∧ Around y l ∧ Around (ψ.pt y) e := by
  let i := IsScalarTower.toAlgHom k R (ResidueField R)
  obtain ⟨core, eq⟩ := pt (l := fibre hl i) (e := fibre he i) (h.map (Ideal.Quotient.factor (le_maximalIdeal ne)))
  obtain ⟨y, le, max⟩ := (fibre hl i).pt.exists_isMax
  exact ⟨y, mem_zeros_of_le core le, max, fun s n => (residue_ne_zero_iff_isUnit _).1 fun z => n (le (((fibre hl i).mem_pt s.mem).2 z)),
    fun s n => (residue_ne_zero_iff_isUnit _).1 fun z => n (eq.ge.trans (ψ.pt_mono core le) (((fibre he i).mem_pt s.mem).2 z))⟩

theorem exists_cone {x : T.B.Point} (θ : T.unitForm.val ∉ x.ideal) {l : T.B.A →ₐ[k] R} (a : Around x l) : ∃ e : T.Sec →ₐ[k] R, ∀ a, e (T.toSec a) = l a :=
  exists_sat (θ := T.θ) (l := l) (fun s n => a ⟨_, s.val, T.part_le _ s.mem⟩ (mt (T.forget.mem_pt s.mem).2 n)) (Cone.Pt.of x θ).off

variable (T) in
def Lifts : Prop := ∀ (R : Type) [CommRing R] [Algebra k R] [IsLocalRing R] (J : Ideal R), J ≠ ⊤ → ∀ l : T.B.A →ₐ[k] R ⧸ J, T.B.irr.map l = ⊤ →
  ∃ l', (Ideal.Quotient.mkₐ k J).comp l' = l

theorem converges (smoothly : Lifts T) (p : ℕ) [Fact p.Prime] [CharP k p] (smooth : ∀ x ∈ ψ.core, Algebra.IsSmoothAt k x.ideal) {N} (pos : N ≠ 0) (rad : IsRadius (action T) N)
    {τ : V} (ne : τ.1 ≠ 0) (zero : residue V τ = 0) {l y : T.B.A →ₐ[k] V} {e : X.A →ₐ[k] V} (hl : T.B.irr.map l = ⊤) (hy : T.B.irr.map y = ⊤) (he : X.irr.map e = ⊤)
    (off : IsUnit (y T.unitForm.val)) {c} (flows : Flows (action T) τ.1 c (l ·) (y ·))
    (h : Matches ψ (Ideal.Quotient.mk (.span {τ ^ N}) ∘ l) (Ideal.Quotient.mk _ ∘ e)) {v : Sec X →ₐ[k] K} {χ : AddChar X.G K}
    (hv : ∀ s : X.Form, e s.val = χ s.deg * v (toSec X s.val)) : ∃ w : T.Sec →+* _, (∀ a, w (T.toSec a) = residue V (y a)) ∧ Converges ψ τ.1 v V w := by
  have proper {N} (pos : N ≠ 0) : Ideal.span {τ ^ N} ≠ ⊤ := Ideal.span_singleton_ne_top (mt (isUnit_pow_iff pos).1 ((residue_eq_zero_iff τ).1 zero))
  have loc {N} (pos : N ≠ 0) : IsLocalHom (Ideal.Quotient.mk (.span {τ ^ N})) := have := Ideal.Quotient.nontrivial_iff.2 (proper pos); .of_surjective _ Ideal.Quotient.mk_surjective
  obtain ⟨z, core, max, al, ae⟩ := h.exists_centre hl he (proper pos)
  obtain ⟨x, ax⟩ := exists_around hy
  have θ := (ax T.unitForm).2 off
  have ext {x : T.B.Point} (θ : T.unitForm.val ∉ x.ideal) {l : T.B.A →ₐ[k] V} (a : Around x l) : ∃ e : T.Sec →ₐ[k] V, ∀ a, e (T.toSec a) = l a := exists_cone θ a
  obtain ⟨⟨Y, hY⟩, E, hE⟩ := And.intro (ext θ fun s => (ax s).1) (exists_sat (θ := 1) ae (Ideal.one_notMem _))
  refine ⟨(residue V).comp Y, by simp [hY], fun {g m n f f'} a b a' b' => ?_⟩
  obtain ⟨C, bound⟩ := exists_bound (action T) (ψ.deg g)
  obtain ⟨M, hM⟩ : ∃ M : ℕ, N ≤ M ∧ C + m + 1 ≤ M ∧ C + n + 1 ≤ M := ⟨N + (C + m + 1).toNat + (C + n + 1).toNat, by omega⟩
  let π := Ideal.Quotient.mkₐ k (.span {τ ^ M})
  have le := Ideal.span_singleton_le_span_singleton.2 (pow_dvd_pow τ hM.1)
  have : IsLocalHom (Ideal.Quotient.factor le) := ⟨Ideal.Quotient.mk_surjective.forall.2 fun a u => ((loc pos).1 a u).map _⟩
  have := loc (N := M) (by omega)
  obtain ⟨j, nil⟩ := h.exists_pow hl he
  obtain ⟨l₁, a₁, near, h⟩ := Matches.exists_lift p smooth core max (l := π.comp l) (e := π.comp e) (fun s n => (al s n).map π) (fun s n => (ae s n).map π) (N := j * M)
    (fun a m => Ideal.Quotient.eq_zero_iff_mem.2 ((Ideal.span_singleton_pow ..).trans_le (Ideal.span_singleton_le_span_singleton.2 (pow_dvd_pow_of_dvd (dvd_pow_self τ pos) M))
      (Ideal.le_comap_pow e M (Ideal.pow_right_mono nil M (pow_mul (X.vanishing ψ.core) j M ▸ m))))) (π := Ideal.Quotient.factor le) h
  obtain ⟨l', rfl⟩ := smoothly V (.span {τ ^ M}) (proper (by omega)) l₁ a₁.relevant
  have al' : Around z l' := fun s n => this.1 _ (a₁ s n)
  obtain ⟨y', flows', res⟩ := rad K V τ c l y l' ne zero hl hy al'.relevant flows fun a => Ideal.mem_span_singleton.1 (Ideal.Quotient.eq.1 (near a))
  have ay : Around x y' := fun s n => (residue_ne_zero_iff_isUnit _).1 (res _ ▸ (residue_ne_zero_iff_isUnit _).2 ((ax s).1 n))
  obtain ⟨⟨L, hL⟩, Y', hY'⟩ := And.intro (ext (Cone.unitForm_notMem core) al') (ext θ ay)
  have same {d u} (m : u ∈ T.sec d) : residue V (Y u) = residue V (Y' u) := by
    obtain ⟨_, s, ms, no, b, -, e⟩ := (Cone.Pt.of x θ).exists_den m
    refine ((ay ⟨_, s, T.part_le _ ms⟩ (mt (Cone.Pt.mem_of ms).2 no)).map (residue V)).mul_left_cancel ?_
    have p := congr(residue V (Y $e)); have q := congr(residue V (Y' $e))
    simp only [map_mul, hY, hY', res] at p q ⊢; rw [p, q]
  obtain ⟨j, h⟩ := Matches.sections (ψ := ψ) core (x := ψ.pt z) (l := π.toRingHom.comp L) (e := π.toRingHom.comp E) (fun s n => by simpa [hL] using (al' s n).map π)
    (fun s n => by simpa [hE] using (ae s n).map π) (by convert h <;> ext <;> simp [hL, hE, π])
  obtain ⟨d, unit, h⟩ := h g
  obtain ⟨d, rfl⟩ := Ideal.Quotient.mk_surjective d
  obtain ⟨d', inv⟩ := (this.1 d unit).exists_right_inv
  have key {n f} (a : f ∈ sec X g) (b : f ∈ ψ.fil n) (le : C + n + 1 ≤ M) :
      ∃ r : V, v f = τ.1 ^ n * ((χ g)⁻¹ * d * c (ψ.deg g) * r) ∧ residue V (Y (ψ.coeff n f)) = residue V r := by
    obtain ⟨I, jet⟩ := exists_jet a b j
    obtain ⟨s, p⟩ := Ideal.mem_span_singleton.1 (Ideal.Quotient.eq.1 ((h f a _ jet).trans (map_mul π ..).symm))
    obtain ⟨r, q⟩ := bound K V τ c l y ne hl hy flows (M - n - 1) (by omega)
    refine ⟨∑ i ∈ .range (I + 1), τ ^ i * Y' (ψ.coeff (n + i) f) + τ * r * s * d', ?_, by simp [Finset.sum_range_succ', zero, same (ψ.coeff_mem a n)]⟩
    have val (i : ℕ) : (L (ψ.coeff (n + i) f) : K) = τ.1 ^ n * c (ψ.deg g) * (τ ^ i * Y' (ψ.coeff (n + i) f)) :=
      (Flows.sections (c := c) (l := V.subtype.comp L) (y := V.subtype.comp Y') ne (by simpa [comp_def, hL, hY'] using flows') θ
        (fun s n => by simpa [hY'] using (ay s n).ne_zero) (ψ.coeff_mem a _)).trans (by simp [zpow_add₀ ne]; ring)
    have scale : (E f : K) = χ g * v f := scale_sections (x := ψ.pt z) (e := V.subtype.comp E) (v := v.toRingHom)
      (fun s n => by simpa [hE] using (ae s n).ne_zero) (by simpa [hE] using hv) a
    have p := congr(($p).1); have pow : τ.1 ^ M = τ.1 ^ n * τ * τ.1 ^ (M - n - 1) := by rw [← zpow_add_one₀ ne, ← zpow_add₀ ne, ← zpow_natCast]; congr 1; ring
    simp [val, scale, pow, q, ← Finset.mul_sum] at p
    have := (χ.val_isUnit g).ne_zero
    have inv : d.1 * d' = 1 := congrArg Subtype.val inv
    push_cast; field_simp; linear_combination p - τ.1 ^ n * τ * c (ψ.deg g) * r * s * inv
  exact ⟨_, by simp [(χ.val_isUnit g).ne_zero, (c.val_isUnit _).ne_zero, (this.1 d unit).ne_zero], key a b hM.2.1, key a' b' hM.2.2⟩

end ArthurParameters.Limit
