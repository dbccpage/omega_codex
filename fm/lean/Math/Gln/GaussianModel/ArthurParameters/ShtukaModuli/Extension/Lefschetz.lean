import Gln.GaussianModel.ArthurParameters.ShtukaModuli.Extension.Completion
import Gln.GaussianModel.ArthurParameters.ShtukaModuli.Extension.ValuationCentres
import Gln.GaussianModel.Ramanujan.FormalSchemes.Completion.WeakLefschetz
import Gln.GaussianModel.Ramanujan.Variety.Lefschetz.Main

set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
noncomputable section
namespace ArthurParameters.Carrier.Extend
open RamanujanBound Variety Filter
variable {k : Type} [Field k] [IsAlgClosed k] [hp : Fact (ringChar k).Prime] {X : Variety k} [X.Projective]
  {R : Type} [CommRing R] [IsDomain R] [Algebra k R] [Algebra.FiniteType k R] {T : Set X.Point} {g : X.G} {f : Jets X}

section
variable {Y : Variety k} [Y.Projective] [Y.Integral] [IsDomain Y.A] (π : Map Y X) [π.Linear] (nice : Nice T)

theorem exists_field (Ψ : Y.A →ₐ[k] R) (inj : ∀ g, ∀ a ∈ Y.deg g, Ψ a = 0 → a = 0) : ∃ (K : Type) (_ : Field K) (_ : Algebra k K) (ρ : R →ₐ[k] K)
    (ψ : Y.A →+* K) (χ : AddChar Y.G K), Function.Injective ψ ∧ ∀ {g a}, a ∈ Y.deg g → ψ a = χ g * ρ (Ψ a) := by
  have : UniqueSums Y.G := have ⟨_, _⟩ := RamanujanBound.exists_linearOrder Y.G; inferInstance
  let B := AddMonoidAlgebra R Y.G
  let χ : AddChar Y.G B := ⟨(.single · 1), rfl, by simp [B, AddMonoidAlgebra.single_mul_single]⟩
  let ψ := scale ((IsScalarTower.toAlgHom k R B).comp Ψ) χ
  have this (a g) : (ψ a).coeff g = Ψ (Y.O.proj g a) := by
    induction a using Y.O.induction with
    | add a b p q => simp [← p, ← q, B]
    | mem l a m => rw [scale_apply _ _ m, Y.O.proj_eq_ite m]; simp [χ, B, Finsupp.single_apply, apply_ite Ψ, AddMonoidAlgebra.single_mul_single]
  exact ⟨FractionRing B, inferInstance, inferInstance, (IsScalarTower.toAlgHom k B _).comp (IsScalarTower.toAlgHom k R B), (algebraMap B _).comp ψ,
    (algebraMap B (FractionRing B)).toMonoidHom.compAddChar χ, (IsFractionRing.injective B _).comp ((injective_iff_map_eq_zero ψ).2 fun a z =>
      Y.O.mem_of_proj_mem (S := ⊥) fun g => inj g _ (Y.O.proj_mem g a) (by rw [← this, z]; rfl)),
    fun m => (congrArg (algebraMap B _) (scale_apply _ _ m)).trans (map_mul ..)⟩

include nice in
theorem exists_rational (lef : Y.WeakLefschetz₃ ((X.vanishing T).map π.ring)) (g) : ∃ s : Y.Form, s.val ≠ 0 ∧ ∀ f, IsFormal T g f →
    ∃ r ∈ Y.deg (s.deg + π.deg g), (∀ y, π.pt y ∈ T → ∃ t : Y.Form, t.val ∉ y.ideal ∧ ∃ u ∈ Y.deg (t.deg + π.deg g), t.val * r = s.val * u) ∧
      ∀ n (x : X.Point), ∃ a : X.Form, a.val ∉ x.ideal ∧ ∃ m ∈ X.deg (a.deg + g), Near T f n a.val m ∧
        ∀ t u, t * r = s.val * u → ∀ y, π.pt y ∈ T → π.ring a.val * u - t * π.ring m ∈ y.near (y.ideal ^ n) := by
  have above {y} (h : π.pt y ∈ T) : y ∈ Y.zeros ((X.vanishing T).map π.ring) := π.le_pt.1 (le_vanishing.1 le_rfl h)
  obtain ⟨y₀, z⟩ := lef.nonempty
  obtain ⟨s, hs, H⟩ := lef.out (π.deg g) y₀ z
  refine ⟨s, fun e => hs (e ▸ zero_mem _), fun f h => ?_⟩
  obtain ⟨F, deg, approx⟩ := h.exists_formal nice rfl
  replace deg := π.formal_mem subset_rfl (M := X.O) (N := Y.O) π.ring.toSemilinearMap (fun _ _ => π.map_mem) deg
  have pull := π.formal_approx π.ring.toSemilinearMap subset_rfl F
  generalize π.formal π.ring.toSemilinearMap subset_rfl F = F' at deg pull
  obtain ⟨r, hr, e⟩ := Mod.exists_numerator deg s.mem (H _ deg)
  refine ⟨r, hr, fun y m => ?_, fun n x => ?_⟩
  · obtain ⟨t, ht, H⟩ := lef.out (π.deg g) y (above m)
    obtain ⟨u, hu, e'⟩ := Mod.exists_numerator deg t.mem (H _ deg)
    obtain ⟨c, ne, z⟩ := (toFormal_eq_zero (N := Y.O) (m := t.val • r - s.val • u)).1 (by
      rw [map_sub, map_smul, map_smul, ← e, ← e', smul_comm, sub_self]) y₀ z
    exact ⟨t, ht, u, hu, sub_eq_zero.1 ((mul_eq_zero.1 z).resolve_left fun e => ne (e ▸ zero_mem _))⟩
  obtain ⟨N, pull, le⟩ := ((pull n).and (eventually_ge_atTop n)).exists
  obtain ⟨a, ha, m, hm, near⟩ := h N x
  refine ⟨a, ha, m, hm, near.of_le le, fun t u eq y mem => ?_⟩
  have : t • F' = Y.toFormal _ _ u := formal_cancel Lefschetz₂.torsionFree_O (fun h => hs (y₀.torsion_le h)) (by
    rw [smul_comm, e, ← map_smul, ← map_smul]; exact congrArg _ eq)
  exact Point.near_mono (by simpa using Ideal.pow_right_mono (above mem) n) ((smul_eq_toFormal.1 this n).compat (pull _ _ (approx _ _ _ near)) y)

variable (T) in
def limits {K : Type} [Field K] [Algebra X.A K] (ψ : Y.A →+* K) (comm : ∀ a, algebraMap X.A K a = ψ (π.ring a)) (y : Y.Point) :
    Subalgebra X.A (Jets X × K) where
  carrier := {p | ∃ s ≠ 0, ∃ r, ψ s * p.2 = ψ r ∧
    ∀ n, ∃ a m, π.ring a ∉ y.ideal ∧ Near T p.1 n a m ∧ π.ring a * r - s * π.ring m ∈ y.near (y.ideal ^ n)}
  algebraMap_mem' a := ⟨1, one_ne_zero, π.ring a, by simp [comm], fun _ => ⟨1, a, by simpa using y.ideal.one_notMem, near_const a, by simp⟩⟩
  add_mem' := fun ⟨s, hs, r, e, p⟩ ⟨t, ht, u, e', q⟩ => ⟨_, mul_ne_zero hs ht, t * r + s * u, by simp [← e, ← e']; ring, fun n =>
    have ⟨⟨a, _, ha, p, i⟩, b, _, hb, q, j⟩ := And.intro (p n) (q n)
    ⟨_, _, map_mul π.ring a b ▸ y.isPrime.mul_notMem ha hb, p.add q, by
      convert add_mem (Ideal.mul_mem_left _ (t * π.ring b) i) (Ideal.mul_mem_left _ (s * π.ring a) j) using 1; simp only [map_add, map_mul]; ring⟩⟩
  mul_mem' := fun ⟨s, hs, r, e, p⟩ ⟨t, ht, u, e', q⟩ => ⟨_, mul_ne_zero hs ht, r * u, by simp [← e, ← e']; ring, fun n =>
    have ⟨⟨a, m, ha, p, i⟩, b, _, hb, q, j⟩ := And.intro (p n) (q n)
    ⟨_, _, map_mul π.ring a b ▸ y.isPrime.mul_notMem ha hb, p.mul q, by
      convert add_mem (Ideal.mul_mem_left _ (u * π.ring b) i) (Ideal.mul_mem_left _ (s * π.ring m) j) using 1; simp only [map_mul]; ring⟩⟩

variable {π} {φ : Param X R} {Ψ : Param Y R} (comp : ∀ a, Ψ.eval (π.ring a) = φ.eval a)
include comp

theorem Param.Centre.pt {Ω : Type} [Field Ω] [Algebra k Ω] {α : R →ₐ[k] Ω} {V y} (c : Ψ.Centre α V y) : φ.Centre α V (π.pt y) :=
  fun _ _ _ p q ne => by simpa [comp] using c.map π p q ne

omit comp in
include nice in
theorem Param.IsCell.value (cell : φ.IsCell T) {K : Type} [Field K] [Algebra k K] [Algebra X.A K] {ρ : R →ₐ[k] K} {χ : AddChar X.G K}
    (H : ∀ {g a}, a ∈ X.deg g → algebraMap X.A K a = χ g * ρ (φ.eval a)) (v : X.Coords k) :
    (∀ V, Above (RingHom.ker v.eval) V → φ.Centre ρ V v.pt) ∧
      (v.pt ∉ T → ∀ g r, ∃ s m, v.eval s ≠ 0 ∧ Vanishes (RingHom.ker v.eval) (s • (χ g * ρ r) - algebraMap X.A K m)) := by
  have centre (V) (A : Above (RingHom.ker v.eval) V) : φ.Centre ρ V v.pt := fun g a b p q ne => by
    have := And.intro (A.le a) fun m => A.lt ((v.mem_pt p).1 m)
    rw [← A.eq_one (isMaximal_ker v) ((v.mem_pt q).not.1 ne), H p, H q, map_mul, map_mul] at this
    have pos := V.valuation.pos_iff.2 (χ.val_isUnit g).ne_zero
    rwa [mul_le_mul_iff_right₀ pos, mul_lt_mul_iff_right₀ pos] at this
  refine ⟨centre, fun out g r => ?_⟩
  obtain ⟨l, ⟨s, hs, ns⟩, b, hb, nb⟩ := v.pt.exists_add_mem_cone g
  obtain ⟨c, z⟩ : ∃ c : k, ∀ a : R →ₐ[k] k, v.pt = φ.pt a → a (φ.eval s * r - φ.eval (c • b)) = 0 := by
    by_cases! h : ∃ a : R →ₐ[k] k, v.pt = φ.pt a
    · obtain ⟨a, e⟩ := h
      exact ⟨a (φ.eval s * r) / a (φ.eval b), fun _ e' => by simp [cell.injective (e'.symm.trans e), (φ.mem_pt hb).not.1 (e ▸ nb)]⟩
    · exact ⟨0, fun a e => (h a e).elim⟩
  refine ⟨s, c • b, (v.mem_pt hs).not.1 ns, fun V A => ?_⟩
  have int := cell.proper (centre V A) out
  have le := A.le b
  rw [H hb, map_mul] at le
  convert Right.mul_lt_one_of_le_of_lt ((le_mul_of_one_le_right' (not_lt.1 (((centre V A).mem_iff int hb).not.1 nb))).trans le)
    (by_contra fun ne => have ⟨a, p, ne⟩ := exists_special int _ ne; ne (z a (v.isMax_pt.eq_of_le ((centre V A).le int p)))) using 1
  rw [← map_mul, Algebra.smul_def, H hs, H (Submodule.smul_mem _ c hb), χ.map_add_eq_mul, map_sub ρ, map_mul ρ]; congr 1; ring

include nice in
theorem nonempty_graph (cell : φ.IsCell T) (hartogs : Hartogs k R) (lef : Y.WeakLefschetz₃ ((X.vanishing T).map π.ring)) (mono : Function.Injective π.deg)
    (zero : ∀ g, ∀ a ∈ Y.deg g, Ψ.eval a = 0 → a = 0) : ∃ (K : Type) (_ : Field K) (_ : Algebra X.A K), Nonempty (Graph φ.generic T K) := by
  obtain ⟨K, _, _, ρ, ψ, χ, inj, H⟩ := exists_field Ψ.eval zero
  obtain ⟨_, comm⟩ : ∃ _ : Algebra X.A K, ∀ a, algebraMap X.A K a = ψ (π.ring a) := ⟨(ψ.comp π.ring).toAlgebra, fun _ => rfl⟩
  obtain ⟨y, hy⟩ := lef.nonempty
  have above : π.pt y ∈ T := zeros_vanishing nice.1 ▸ π.le_pt.2 hy
  have proj (g a) : Y.O.proj (π.deg g) (π.ring a) = π.ring (X.O.proj g a) := X.O.proj_comm Y.O π.ring mono (fun _ _ => π.map_mem) ..
  choose s ne rat using exists_rational π nice lef
  choose gens span using Y.fg_deg
  refine ⟨K, _, _, limits T π ψ comm y, ?_, fun {h} ⟨s, ne, r, e, p⟩ => ?_, fun z => ⟨1, one_ne_zero, 0, by simp, fun _ =>
    ⟨1, 0, by simpa using y.ideal.one_notMem, (near_const 0).same z, by simp⟩⟩, fun g => .span _ ((ψ · / ψ (s g).val) '' gens ((s g).deg + π.deg g)),
    fun _ => Submodule.fg_span (Set.toFinite _), fun {g f} F => ?_⟩
  · ext a
    rw [RingHom.mem_ker, comm, map_eq_zero_iff _ inj]
    exact ⟨fun z => X.O.mem_of_proj_mem fun g => (φ.mem_generic (X.O.proj_mem g a)).2 (by simp [← comp, ← proj, z]),
      fun m => le_of_forms (J := RingHom.ker π.ring) (fun s m => zero _ _ (π.map_mem s.mem) ((comp _).trans ((φ.mem_generic s.mem).1 m))) m⟩
  · obtain ⟨c, hc, z⟩ := Lefschetz₂.krull (I := y.ideal) (x := y) (S := ⊥) (m := r) (le_refl y.ideal) fun n => by
      obtain ⟨a, m, ha, near, p⟩ := p n
      obtain ⟨t, ht, q⟩ := nice.near (m := m) (n := n) (fun v z => by simpa using (near v z).exists) (π.pt y)
      have : π.ring m ∈ y.near (y.ideal ^ n) := ⟨π.form t, (π.mem_pt t.mem).not.1 ht, Ideal.pow_right_mono hy n (by
        simpa [Ideal.map_pow] using Ideal.mem_map_of_mem π.ring (thick_le_pow q))⟩
      obtain ⟨u, hu, q⟩ := add_mem p (Ideal.mul_mem_left _ s this)
      exact ⟨_, y.isPrime.mul_notMem hu ha, by simpa [mul_assoc] using q⟩
    simpa [(mul_eq_zero.1 z).resolve_left fun e => hc (e ▸ zero_mem _), map_eq_zero_iff _ inj, ne] using e
  obtain ⟨r, hr, regular, approx⟩ := rat g f F
  replace ne := ne g
  generalize s g = s at ne hr regular approx
  have ne' := (map_ne_zero_iff _ inj).2 ne
  refine ⟨ψ r / ψ s.val, ⟨_, ne, r, mul_div_cancel₀ _ ne', fun n => have ⟨a, ha, m, _, p, q⟩ := approx n (π.pt y)
    ⟨_, m, (π.mem_pt a.mem).not.1 ha, p, q _ _ rfl y above⟩⟩, ?_, fun a m l e => ?_, fun v => ?_⟩
  · beta_reduce; generalize e : Submodule.span X.A (_ : Set K) = N
    refine Submodule.span_induction (p := fun r _ => ψ r / ψ s.val ∈ N) (fun _ m => e.le (Submodule.subset_span ⟨_, m, rfl⟩)) (by simp)
      (fun _ _ _ _ p q => by simpa [add_div] using add_mem p q) (fun c _ _ p => ?_) ((span _).ge hr)
    simpa [Algebra.smul_def, comm, Map.Linear.commutes, mul_div_assoc] using Submodule.smul_mem _ (algebraMap k X.A c) p
  · rw [Algebra.smul_def, comm, comm, ← mul_div_assoc, div_eq_iff ne', ← map_mul, ← map_mul, inj.eq_iff] at e ⊢
    have := (Y.O.proj_smul_right hr (π.deg l + (s.deg + π.deg g)) _).symm.trans ((congrArg _ e).trans (Y.O.proj_smul_right s.mem _ _))
    rwa [add_sub_cancel_right, add_left_comm, add_sub_cancel_left, ← map_add, proj, proj] at this
  obtain ⟨centre, inner⟩ := cell.value nice (ρ := ρ) (χ := χ.compAddMonoidHom π.deg) (fun m => by rw [comm, H (π.map_mem m), comp]; rfl) v
  by_cases mem : v.pt ∈ T
  · obtain ⟨a, ha, m, hm, near, p⟩ := approx 1 v.pt
    obtain ⟨l, ⟨c, hc, nc⟩, b, hb, nb⟩ := v.pt.exists_add_mem_cone (a.deg + g)
    refine ⟨_, m, (v.mem_pt a.mem).not.1 ha, (near.of_le zero_le_one).mono Set.inter_subset_left, fun V A => ?_⟩
    obtain ⟨y, C⟩ := Ψ.exists_centre ρ (centre V A).const
    have eq := (centre V A).unique (C.pt comp)
    obtain ⟨t, ht, u, hu, e⟩ := regular y (eq ▸ mem)
    obtain ⟨z, nz, p⟩ := p _ _ e y (eq ▸ mem)
    have d := Y.mul_mem t.mem (π.map_mem hb) rfl
    have d' : (π.ring a.val * u - t.val * π.ring m) * π.ring c ∈ Y.deg (t.deg + π.deg (a.deg + g + l)) := Y.mul_mem
      (sub_mem (Y.mul_mem (π.map_mem a.mem) hu (by rw [map_add]; abel)) (Y.mul_mem t.mem (π.map_mem hm) rfl)) (π.map_mem hc) (by simp [add_assoc])
    have lt : V.valuation (ψ ((π.ring a.val * u - t.val * π.ring m) * π.ring c)) < V.valuation (ψ (t.val * π.ring b)) := by
      rw [H d, H d', V.valuation.map_mul, V.valuation.map_mul, mul_lt_mul_iff_right₀ (V.valuation.pos_iff.2 (χ.val_isUnit _).ne_zero)]
      exact (C d' d (y.isPrime.mul_notMem ht ((π.mem_pt hb).not.1 (eq ▸ nb)))).2
        (Ideal.mul_mem_right _ _ ((y.isPrime.mem_or_mem ((pow_one y.ideal).le p)).resolve_left nz))
    rw [map_mul, map_mul, map_mul, map_mul, ← comm, ← comm, A.eq_one (isMaximal_ker v) ((v.mem_pt hc).not.1 nc),
      A.eq_one (isMaximal_ker v) ((v.mem_pt hb).not.1 nb), mul_one] at lt
    refine lt_of_mul_lt_mul_left' (Eq.trans_lt ?_ lt)
    have := congr(ψ $e)
    rw [← map_mul]; congr 1
    simp only [Algebra.smul_def, comm, map_sub, map_mul] at this ⊢
    field_simp; linear_combination ψ (π.ring a.val) * this
  obtain ⟨c, e⟩ := hartogs.dvd (b := Ψ.eval r) (mt (zero _ _ s.mem) ne) fun P _ le c => by_contra fun h => by
    obtain ⟨V, int, pole⟩ := exists_pole h
    obtain ⟨y, C⟩ := Ψ.exists_centre (IsScalarTower.toAlgHom k R _) int
    obtain ⟨t, ht, u, -, e⟩ := regular y (by_contra fun out => pole (cell.proper (C.pt comp) out c))
    exact C.ne_zero t.mem ht (Ideal.algebraMap_residueField_eq_zero.2 (le _ ⟨Ψ.eval u, by rw [← map_mul, e, map_mul]⟩))
  obtain ⟨a, m, ha, p⟩ := inner mem g c
  refine ⟨a, m, ha, fun _ z => (mem (z.2 ▸ z.1)).elim, ?_⟩
  convert p using 3
  rw [div_eq_iff ne', H hr, H s.mem, e, χ.map_add_eq_mul]; simp; ring

end

theorem eq_zero_of_affine {σ : Type} [Fintype σ] {p : MvPolynomial (Option σ) k} {n : ℤ} (h : p.IsWeightedHomogeneous (fun _ => 1) n)
    (z : p.aeval (Option.elim · (1 : MvPolynomial σ k) .X) = 0) : p = 0 := by
  classical
  have mon (e : Option σ →₀ ℕ) (c : k) : (MvPolynomial.monomial e c).aeval (Option.elim · 1 .X) = MvPolynomial.monomial e.some c := by
    rw [MvPolynomial.aeval_monomial]; simp [MvPolynomial.monomial_eq]
  refine MvPolynomial.ext _ _ fun e => by_contra fun ne => ne ?_
  replace z := congr(($z).coeff e.some)
  rw [p.as_sum, map_sum, MvPolynomial.coeff_sum, Finset.sum_eq_single_of_mem e (by simpa using ne) fun e' m n => ?_] at z
  · rw [mon] at z; simpa using z
  rw [mon, MvPolynomial.coeff_monomial, ite_eq_right fun eq => n ?_]
  have some (i) : e' (some i) = e (some i) := congr($eq i)
  have := (h (MvPolynomial.mem_support_iff.1 m)).trans (h ne).symm
  exact Finsupp.ext (Option.rec (by simpa [Finsupp.weight_apply, Finsupp.sum_fintype, some] using this) some)

theorem weakLef_space {d : ℕ} (two : 2 ≤ d) : ∃ s : (space k (Option (Fin d))).Form, s.val = MvPolynomial.X none ∧
    (space k (Option (Fin d))).WeakLefschetz₃ (.span {s.val}) := by
  have key (P : Variety k) [P.Projective] [P.Integral] (_ : IsDomain P.A) (_ : Algebra.FormallySmooth k P.A) (s : P.Form) (amp : P.Ample s.deg)
      (ne : s.val ≠ 0) (dim : P.dim = d) : P.WeakLefschetz₃ (.span {s.val}) := by
    refine Formal.Example.weakLefschetz_of_ample (D := d - 2) (t := fun _ : Fin 1 => s) (SmoothAlong.regular fun _ _ => inferInstance) amp
      (fun _ => ⟨1, one_pos, (one_smul ..).symm⟩) (by omega) (fun x h => ?_) (congrArg _ Set.range_const.symm)
    have := x.dim_lt_of_ne fun e => ne (P.generic_eq_bot.le (e ▸ h 0))
    omega
  exact ⟨⟨(1 : ℤ), MvPolynomial.X none, MvPolynomial.isWeightedHomogeneous_X k (fun _ => (1 : ℤ)) _⟩, rfl, key _ (inferInstanceAs (IsDomain (MvPolynomial _ k)))
    (inferInstanceAs (Algebra.FormallySmooth k (MvPolynomial _ k))) _ (ordinary_space k _).polarises.ample (MvPolynomial.X_ne_zero _) ((dim_space _).trans (by simp))⟩

set_option backward.isDefEq.respectTransparency true in
theorem Hartogs.two_le (h : Hartogs k R) {d} (τ : MvPolynomial (Fin d) k →ₐ[k] R) (inj : Function.Injective τ) (int : τ.IsIntegral) : 2 ≤ d := by
  have key {B : Type} [CommRing B] [IsDomain B] [Algebra k B] (τ : B →ₐ[k] R) (inj : Function.Injective τ) (int : τ.IsIntegral) :
      Algebra.trdeg k R = Algebra.trdeg k B := by
    algebraize [τ.toRingHom]
    have := (faithfulSMul_iff_algebraMap_injective B R).2 inj
    rw [← trdeg_add_eq k B (A := R), trdeg_eq_zero (A := R), add_zero]
  simpa [key τ inj int] using h.two

set_option maxHeartbeats 800000 in
theorem Param.IsCell.extend {φ : Param X R} (cell : φ.IsCell T) (hartogs : Hartogs k R) (nice : Nice T) (reg : Nice (.Ici φ.generic))
    (F : IsFormal T g f) : ∃ f', IsFormal (.Ici φ.generic) g f' ∧ Same (.Ici φ.generic ∩ T) f' f := by
  obtain ⟨d, τ, inj, int⟩ := exists_integral_inj_algHom_of_fg k R
  obtain ⟨s, hs, lef⟩ := weakLef_space (k := k) (hartogs.two_le τ inj int)
  let P := space k (Option (Fin d))
  let affine : P.A →ₐ[k] MvPolynomial (Fin d) k := MvPolynomial.aeval (Option.elim · 1 .X)
  have one : affine s.val = 1 := hs ▸ MvPolynomial.aeval_X ..
  have irr : P.irr = Ideal.span (.range MvPolynomial.X) := (by simp : ∏ _ : Unit, Ideal.span (MvPolynomial.X (R := k) (σ := Option (Fin d)) '' .univ) = Ideal.span (.range MvPolynomial.X))
  let Φ : Param (X.prod P) R := ⟨Algebra.TensorProduct.productMap φ.eval (τ.comp affine), by
    change Ideal.map (Algebra.TensorProduct.productMap φ.eval (τ.comp affine)) (X.irr.map (Algebra.TensorProduct.includeLeft (S := k)) *
      P.irr.map Algebra.TensorProduct.includeRight) = _
    rw [Ideal.map_mul, Ideal.map_mapₐ, Ideal.map_mapₐ, Algebra.TensorProduct.productMap_left, Algebra.TensorProduct.productMap_right, φ.top,
      Ideal.top_mul, Ideal.eq_top_iff_one, ← map_one τ, ← one]
    exact Ideal.mem_map_of_mem (τ.comp affine) (irr.ge (Ideal.subset_span ⟨_, hs.symm⟩))⟩
  obtain ⟨Y, _, _, _, π, q, _, _, Ψ, mono, comp, comp', zero⟩ : ∃ (Y : Variety k) (_ : Y.Projective) (_ : Y.Integral) (_ : IsDomain Y.A) (π : Map Y X)
      (q : Map Y P) (_ : π.Linear) (_ : q.Linear) (Ψ : Param Y R), Function.Injective π.deg ∧ (∀ a, Ψ.eval (π.ring a) = φ.eval a) ∧
      (∀ a, Ψ.eval (q.ring a) = τ (affine a)) ∧ ∀ g, ∀ a ∈ Y.deg g, Ψ.eval a = 0 → a = 0 := by
    refine ⟨(X.prod P).cut Φ.generic.ideal, inferInstance, inferInstance, Ideal.Quotient.isDomain _, (X.fst P).comp (cutMap ..), (X.snd P).comp (cutMap ..),
      inferInstance, inferInstance, ⟨Ideal.Quotient.liftₐ _ Φ.eval (le_of_forms (J := RingHom.ker Φ.eval) fun s => (Φ.mem_generic s.mem).1),
      (Ideal.map_mapₐ (Ideal.Quotient.mkₐ k _) _).trans Φ.top⟩, fun _ _ => congrArg Prod.fst, Algebra.TensorProduct.productMap_left_apply φ.eval (τ.comp affine),
      Algebra.TensorProduct.productMap_right_apply φ.eval (τ.comp affine), ?_⟩
    rintro g _ ⟨a, m, rfl⟩ z
    exact Ideal.Quotient.eq_zero_iff_mem.2 ((Φ.mem_generic m).2 z)
  have least (y) : Ψ.generic ≤ y := le_of_forms fun s m => zero _ _ s.mem ((Ψ.mem_generic s.mem).1 m) ▸ zero_mem _
  have onto := q.surjective_of_le fun x => ⟨Ψ.generic, le_of_forms fun s m => by
    rw [q.mem_pt s.mem, Ψ.mem_generic (q.map_mem s.mem), comp', map_eq_zero_iff _ inj] at m
    exact (eq_zero_of_affine s.mem m).symm ▸ zero_mem x.ideal⟩
  obtain ⟨K, _, _, ⟨G⟩⟩ := nonempty_graph nice comp cell hartogs ((lef.comap q onto).of_zeros_eq <| Set.ext fun y => by
    obtain ⟨V, C⟩ := Ψ.exists_valuation (least y)
    rw [π.zeros_map, zeros_vanishing nice.1, Set.mem_preimage, ← not_iff_not, cell.iff nice.1 (C.pt comp), mem_zeros, Ideal.map_le_iff_le_comap,
      Ideal.span_singleton_le_iff_mem, Ideal.mem_comap]
    refine ⟨fun ne r => ?_, fun int => (C.mem_iff int (q.map_mem s.mem)).not.2 (by rw [comp', one]; simp)⟩
    have mem (c) : algebraMap R _ (τ c) ∈ V := by
      induction c using MvPolynomial.induction_on with
      | C c => rw [MvPolynomial.algHom_C]; exact C.const c
      | add _ _ p q => simpa using add_mem p q
      | mul_X _ i p =>
        have X (i) : MvPolynomial.X i ∈ P.deg (1 : ℤ) := MvPolynomial.isWeightedHomogeneous_X k (fun _ => (1 : ℤ)) i
        rw [map_mul, map_mul]
        refine mul_mem p ?_
        simpa [comp', one, V.valuation_le_one_iff, show affine (.X (some i)) = .X i from MvPolynomial.aeval_X ..]
          using (C (q.map_mem (X (some i))) (q.map_mem (hs ▸ X none : s.val ∈ _)) ne).1
    exact LocalSubring.mem_of_isMax_of_isIntegral V.isMax_toLocalSubring
      (RingHom.IsIntegralElem.of_comp (f := ((algebraMap R _).comp τ.toRingHom).codRestrict V.toSubring mem) ((int r).map (algebraMap R _)))) mono zero
  exact G.extend reg F

end ArthurParameters.Carrier.Extend
