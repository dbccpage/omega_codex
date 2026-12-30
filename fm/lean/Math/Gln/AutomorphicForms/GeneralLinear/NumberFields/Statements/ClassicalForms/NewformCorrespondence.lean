import Gln.AutomorphicForms.GeneralLinear.NumberFields.Statements.ClassicalForms.Parameters
import Gln.AutomorphicForms.GeneralLinear.NumberFields.Parts.Footing

open NumberField Filter Complex RamanujanSelberg
open UpperHalfPlane hiding I
open scoped Classical ComplexConjugate

noncomputable section
namespace GeneralLinearForms.MainStatements₂.Classical2
open GeneralLinearForms.ClassicalNewforms (sys WeakFunctionalEquation)
open GeneralLinearForms.Local (Has lr)
open GeneralLinearForms.Main.Top

theorem off {N : ℕ} (h : N ≠ 0) : ∀ᶠ v : Pl ℚ in cofinite, ¬nm v ∣ N := by
  refine (Ideal.finite_factors (I := Ideal.span {(N : 𝓞 ℚ)}) (by simpa using h)).subset fun v h => ?_
  exact Ideal.dvd_span_singleton.2 ((s_ClassicalHecke_St_q3a.2.2 v _ (Examples₂.prime_placeNorm v) rfl _).2 (by simpa using h))

variable {κ : Kind} {N : ℕ} {χ : DirichletCharacter ℂ N} {f : ℍ → ℂ} {b : ℕ → ℂ} {e : ℕ} {η : ℂ}
theorem roots_good {p : ℕ} (hp : p.Prime) (d : ¬p ∣ N) : roots χ b p = two (b p) (χ p) := by
  refine Multiset.filter_eq_self.2 fun z hz z0 => ?_
  have := Examples₂.prod_two (b p) (χ p)
  rw [Multiset.prod_eq_zero (show 0 ∈ Examples₂.two (b p) (χ p) from z0 ▸ hz)] at this
  exact (((ZMod.isUnit_prime_iff_not_dvd hp).2 d).map χ).ne_zero this.symm

theorem ofForm [Footing] {s k φ} (n : N ≠ 0) (a : IsAdelisation₂ χ b s k f φ) : ∃ σ : CuspidalRep ℚ, σ.n = 2 ∧ (FiniteLevel φ → ∃ ψ ∈ σ.forms, HEq ψ φ) ∧ (∀ τ, σ.exponents τ = {s, -s}) ∧
    ∀ v, ¬nm v ∣ N → Satake {σ} v (two (b (nm v)) (χ (nm v))) := by
  let F : RamanujanSelberg.Form ℚ := ⟨2, two_pos, φ, a.cusp⟩
  have g : SatakeSystemBackground.Eigen F := (off n).mono fun v d => ⟨_, (a.sat v _ d).2 rfl⟩
  obtain ⟨σ, sa, -⟩ := Form.ex F g
  obtain ⟨c, -, x⟩ := Form.max σ
  have y := (Form.same σ F g).1 sa
  refine ⟨σ, (Sigma.mk.inj y).1, ?_, fun τ => (((dictionary_rat.level.invariants σ).infinite τ _).1 ⟨_, (Form.cl σ _).2 c, (x F sa).2 τ _ ((a.inf τ _).2 rfl)⟩).symm, fun v d => ?_⟩
  · obtain ⟨n, _, V, _, _⟩ := σ
    cases y
    exact fun l => ⟨φ, ⟨(Form.strong _ two_pos φ a.cusp).1, g, l⟩, .rfl⟩
  · simpa [Satake, Isobaric.conductor, Isobaric.roots] using (dictionary_rat.level.sat σ v _).1 ((x F sa).1 v _ ((a.sat v _ d).2 rfl))

theorem rank_eq [Footing] {P : Isobaric ℚ} {β d} (h : P.roots =ᶠ[cofinite] sys β) (c : ∀ᶠ v in cofinite, (sys β v).card = d) : P.rank = d :=
  (Sum.size dictionary_rat.shift P).2.symm.trans (ClassicalNewforms.RationalAutomorphy.rank (Sum.has dictionary_rat.level dictionary_rat.shift P h) c)

theorem sym_ev [Footing] {σ : CuspidalRep ℚ} (n : N ≠ 0) (h : ∀ v, ¬nm v ∣ N → Satake {σ} v (two (b (nm v)) (χ (nm v)))) (m) :
    (symPow m σ).roots =ᶠ[cofinite] sys (fun p => symmetric m (roots χ b p)) ∧ (symPow m σ).rank = m + 1 := by
  have e : (symPow m σ).roots =ᶠ[cofinite] sys (fun p => symmetric m (roots χ b p)) := (off n).mono fun v d =>
    (dictionary_rat.lifts.of_powers σ m v _ (h v d)).1.2.trans (congrArg _ (roots_good (Examples₂.prime_placeNorm v) d).symm)
  refine ⟨e, rank_eq e ((off n).mono fun v d => ?_)⟩
  change (symmetric m (roots χ b (nm v))).card = _
  rw [symmetric, Multiset.card_map, Finset.card_val, Finset.card_univ, Sym.card_sym_eq_multichoose, Multiset.card_coe, roots_good (Examples₂.prime_placeNorm v) d]
  erw [Examples₂.card_two, Nat.multichoose_two]

section
open GeneralLinearForms.ClassicalNewforms.Auto GeneralLinearForms.ClassicalNewforms
variable (sq : Squarefree N) (h : Classical2.Normal κ (1 : DirichletCharacter ℂ N) f b e η)
include h
include sq in
theorem bd {p : ℕ} (hp : p.Prime) (d : p ∣ N) (m) : p * b p ^ 2 = 1 ∧ sym m (ClassicalNewforms.roots (1 : DirichletCharacter ℂ N) b p) = {b p ^ m} := by
  have := (Classical2.newforms.powers _ _ _ _ _ _ sq h).1 p (Nat.mem_primeFactors.2 ⟨hp, d, h.pos.ne'⟩)
  rw [Symm.roots_bad _ _ (MulChar.map_nonunit _ (by rwa [ZMod.isUnit_prime_iff_not_dvd hp, not_not])), ite_eq_right (by rintro z; simp [z] at this), Symm.single]
  exact ⟨this, rfl⟩
theorem gd {p : ℕ} (hp : p.Prime) (d : ¬p ∣ N) (m) : let β := sym m (ClassicalNewforms.roots (1 : DirichletCharacter ℂ N) b p); β.card = m + 1 ∧ β.prod = 1 ∧ ∀ z ∈ β, ‖z‖ = 1 := by
  have o : (1 : DirichletCharacter ℂ N) p = 1 := MulChar.one_apply ((ZMod.isUnit_prime_iff_not_dvd hp).2 d)
  obtain ⟨x, y, -, xy, r⟩ := Symm.roots_good 1 b (o ▸ one_ne_zero)
  have n := (Classical2.newforms.table κ N 1 f b e η h).2 p hp d
  rw [roots_eq, r] at n
  rw [r]
  refine ⟨by rw [Symm.pair_range]; simp, Symm.pair_prod (xy.trans o) m, fun z hz => ?_⟩
  rw [Symm.pair_range] at hz
  obtain ⟨i, -, rfl⟩ := Multiset.mem_map.1 hz
  simp [n x (by simp), n y (by simp)]
include sq

theorem wk {m} (hm : m ≥ 1) : ∃ ε, WeakFunctionalEquation (fun p => sym m (ClassicalNewforms.roots (1 : DirichletCharacter ℂ N) b p)) (κ.shifts e m) (N ^ m : ℕ) ε := by
  obtain ⟨ε, Λ, hε, C, -⟩ := (Classical2.newforms.powers _ _ _ _ _ _ sq h).2 m hm
  refine ⟨ε, ⟨m + 1, fun p => ?_⟩, shifts_eq κ e m ▸ shifts_re _ e m, by have := h.pos; positivity, by rcases hε with rfl | rfl <;> simp, 0, Λ, C.1, C.2.1, fun s hs => ?_⟩
  · have p1 : (1 : ℝ) < √((p : ℕ) : ℝ) := Real.lt_sqrt_of_sq_lt (by exact_mod_cast p.2.one_lt)
    by_cases d : (p : ℕ) ∣ N
    · obtain ⟨x, y⟩ := bd sq h p.2 d m
      have n : ((p : ℕ) : ℝ) * ‖b p‖ ^ 2 = 1 := by simpa using congrArg norm x
      have : (1 : ℝ) < (p : ℕ) := by exact_mod_cast p.2.one_lt
      have n1 : ‖b p‖ ≤ 1 := by by_contra c; nlinarith [not_le.1 c, sq_nonneg ‖b p‖]
      simp only [y, Multiset.card_singleton, Multiset.mem_singleton, forall_eq, norm_pow]
      exact ⟨by omega, pow_ne_zero _ (by rintro z; simp [z] at x), (pow_le_one₀ (norm_nonneg _) n1).trans_lt p1⟩
    · obtain ⟨x, -, y⟩ := gd h p.2 d m
      exact ⟨x.le, fun z hz => ⟨norm_ne_zero_iff.1 (y z hz ▸ one_ne_zero), y z hz ▸ p1⟩⟩
  · convert C.2.2 s hs using 1
    · rfl
    rw [SelbergMembership.ig, Multiset.prod_map_inv, Multiset.map_zero, Multiset.prod_zero, mul_one, ofReal_natCast, div_mul_eq_div_div_swap, div_eq_mul_inv _ (Multiset.prod _)]

theorem root [Footing] {α : CuspidalRep ℚ} {m} (rk : α.n = m + 1) (v) (r : α.roots v = sym m (ClassicalNewforms.roots (1 : DirichletCharacter ℂ N) b (nm v))) :
    α.rootNumber v = (if nm v ∣ N then -rt (nm v) * b (nm v) else 1) ^ m := by
  have := s_Ra_adelesLocallyCompact ℚ
  obtain ⟨lo, iw, -⟩ := atQ.2.product
  have eg := Form.eigen α
  have L := (congrFun ((s_factor s_form ℚ).roots α) v).symm.trans r
  have hp := Examples₂.prime_placeNorm v
  rw [show α.rootNumber v = (EpsilonFactors₂.epsilonExponentAndRootNumber v α.form).2 by rw [dictionary_rat.level.data]]
  split_ifs with d
  · exact bad lo iw eg rk (by simpa [q] using (bd sq h hp d m).1) (L.trans (bd sq h hp d m).2)
  · rw [one_pow]; exact Auto.good lo iw eg (by rw [L, (gd h hp d m).1]; exact rk.symm) (by rw [L, (gd h hp d m).2.1])
end

theorem exists_attached [Footing] (h : Normal κ χ f b e η) : ∃ σ, Attached κ χ f b e η σ := by
  have n := h.pos.ne'
  have h' := (normal_iff ..).1 h
  obtain ⟨φ, a, lv⟩ := dictionary.eigenforms κ N χ f b h.toIsEigenform
  obtain ⟨σ, rk, ve, ex, sa⟩ := ofForm n a
  have ev : Isobaric.roots {σ} =ᶠ[cofinite] sys (roots χ b) := (off n).mono fun v d => (sa v d).2.trans (roots_good (Examples₂.prime_placeNorm v) d).symm
  have w := (ClassicalNewforms.equation _ N χ h.pos f b e η h').1
  rw [← shifts_eq, ← sign_eq] at w
  obtain ⟨r, -, ep, -, u⟩ := core ev w
  obtain ⟨co, cp⟩ := core' ev w rfl (by simp [Isobaric.rank, rk])
  simp only [Sum.roots_single, Isobaric.conductor, Isobaric.rootNumber, Multiset.map_singleton, Multiset.sum_singleton, Multiset.prod_singleton] at r ep co
  have fr : η = ∏ᶠ v, σ.rootNumber v := by
    rw [sign_eq, ClassicalNewforms.Auto.sign_eq h', ← shifts_eq] at ep
    exact mul_left_cancel₀ (zpow_ne_zero _ I_ne_zero) ep
  obtain ⟨B, au, -⟩ := base
  refine ⟨σ, ⟨rk, φ, a, lv, ve lv.1⟩, ex, fun v => ⟨r v, co v⟩, fr, ⟨cp, u⟩, fun m hm v => ?_, fun sq => ?_⟩
  · obtain ⟨ψ, β, μ, x, ε, c, D, k⟩ := (ClassicalNewforms.s_table B (ClassicalNewforms.matching B)).2 _ N χ f b e η h' m hm
    obtain ⟨-, l, -⟩ := core (P := symPow m σ) (β := β) (((sym_ev n sa m).1.and (off n)).mono fun v z => z.1.trans ((k _ (Examples₂.prime_placeNorm v)).2 z.2).symm) (WeakFunctionalEquation.of_eqn D.2.1)
    obtain ⟨M, -, l', cn⟩ := level (symPow m σ)
    have := (k _ (Examples₂.prime_placeNorm v)).1
    rw [ClassicalNewforms.seven B c D (l.symm.trans l') _ (Examples₂.prime_placeNorm v)] at this
    rw [cn]
    exact_mod_cast this
  · rintro rfl m hm
    obtain ⟨ev', rk'⟩ := sym_ev n sa m
    obtain ⟨ρ, ir, hρ⟩ := (ClassicalNewforms.powers B).2.2 _ N f b e η m sq h'
    obtain ⟨Y, hY, one⟩ := au _ ρ (fun p => symmetric m (roots (1 : DirichletCharacter ℂ N) b p)) hρ ir
    have one := (dictionary_rat.sum.max _ Y _ hY ev').1.symm.trans one
    obtain ⟨ε, w'⟩ := wk sq h hm
    obtain ⟨r', -, ep', -⟩ := core ev' w'
    obtain ⟨co', cp'⟩ := core' ev' w' one (by omega)
    have rn (v) : (symPow m σ).rootNumber v = (if nm v ∣ N then -rt (nm v) * b (nm v) else 1) ^ m := by
      obtain ⟨α, eα⟩ := Multiset.card_eq_one.1 one
      rw [eα] at r' rk' ⊢
      simpa [Isobaric.rootNumber] using root sq h (α := α) (by simpa [Isobaric.rank] using rk') v (by rw [← Sum.roots_single]; exact r' v)
    have r1 (v) := root sq h (m := 1) rk v (by rw [ClassicalNewforms.Symm.one]; exact r v)
    have fin : Function.HasFiniteMulSupport σ.rootNumber := (dictionary_rat.level.invariants σ).unramified.mono fun _ x => x.2
    refine ⟨one, fun v => ⟨r' v, by rw [co', Nat.factorization_pow]; rfl, by rw [rn, ite_pow, one_pow]⟩, ?_⟩
    rw [fr, finprod_pow fin]
    simpa only [ep', rn, r1, pow_one] using cp'

theorem eq_of [Footing] {σ σ' : CuspidalRep ℚ} (h : σ.roots =ᶠ[cofinite] σ'.roots) : σ = σ' :=
  Multiset.singleton_inj.1 (dictionary_rat.sum.foundations.unique {σ} {σ'} (by rwa [Sum.roots_single, Sum.roots_single]))

theorem back [Footing] (σ : CuspidalRep ℚ) (κ : Kind) (e T Λ) (rk : σ.n = 2) (fo : FiniteOrder σ) (he : e = 0 ∨ e = 1 ∧ κ.k = 0) (c : IsCompletion {σ} (κ.shifts e 1) T Λ) :
    ∃ N, ∃ χ : DirichletCharacter ℂ N, ∃ f b η, Normal κ χ f b e η ∧ Attached κ χ f b e η σ := by
  obtain ⟨B, -, on⟩ := base
  let β' (p : ℕ) : Multiset ℂ := if h : p.Prime then σ.roots (pl ⟨p, h⟩) else 0
  have e1 (p : Nat.Primes) : β' p = σ.roots (pl p) := dite_eq_left p.2
  have e2 : sys β' = σ.roots := funext (pl.surjective.forall.2 fun p => (congrArg β' (nm_pl_prime p)).trans (e1 p))
  obtain ⟨ρ, st, irr, ev⟩ : ∃ ρ : ClassicalNewforms.Rep B.Z 2, (∀ t, ρ (B.Z.real t) = 1) ∧ (ModelCorollaries.Statement.IsIrreducible fun z => (ρ z).1) ∧
      ∀ᶠ p : Nat.Primes in cofinite, (ρ (B.θ p)).1.charpoly.roots = β' p := by
    have s := (Sum.of_form dictionary_rat.level σ _).2 .rfl
    have k := σ.form.cusp
    obtain ⟨n, _, V, _, _⟩ := σ
    obtain rfl : n = 2 := rk
    exact on _ β' k (e2 ▸ s) (e2 ▸ fo)
  have E := eqn c
  obtain ⟨N, hN, l, -⟩ := level {σ}
  rw [l, Sum.roots_single] at E
  have ch : Automorphic.IsChar 2 fun z => (ρ z).1.trace := ⟨(Submonoid.subtype _).comp ρ.toMonoidHom, continuous_subtype_val.comp ρ.continuous, fun z => (ρ z).2, fun _ => rfl⟩
  obtain ⟨β, μ, a, ε, D⟩ := B.exists_data ch
  obtain ⟨_, r1⟩ := D.2.1.roots
  obtain ⟨_, r2⟩ := E.roots
  have eβ : ∀ᶠ p : Nat.Primes in cofinite, β p = σ.roots (pl p) := ((ClassicalNewforms.s_data B _ _ _ _ _ _ ch D).1.and ev).mono fun p ⟨x, y⟩ =>
    vandermonde_moment_uniqueness.2 _ _ (fun m => (Multiset.mem_add.1 m).elim (fun m => ((r1 p).2 0 m).1 rfl) (fun m => ((r2 p).2 0 m).1 rfl)) fun j _ =>
      (x j).symm.trans (by rw [← e1, ← y, ← GaussianFoundations.Motives.Induction.trace_pow, map_pow]; rfl)
  obtain ⟨h1, rfl, h3, -⟩ := EpsilonFactors₂.eqnApi.uniq D.2.1 E eβ
  have h4 : ∀ p : Nat.Primes, a p = N.factorization p := fun p => ClassicalNewforms.seven B ch D h3 p p.2
  obtain ⟨χ, f, b, ξ, h, -, hr⟩ := ClassicalNewforms.modular B κ.nf ρ β e ε N hN (k_eq κ ▸ he) st irr (by simpa only [ClassicalNewforms.Base.Data, h4, shifts_eq] using D)
  have h := (normal_iff ..).2 h
  obtain ⟨σ', t⟩ := exists_attached h
  obtain rfl : σ' = σ := eq_of (.of_forall (pl.surjective.forall.2 fun p => by rw [(t.finite _).1, nm_pl_prime]; exact (hr p p.2).trans (congrFun h1 p)))
  exact ⟨N, χ, f, b, ξ, h, t⟩

theorem correspondence [Footing] : Correspondence := by
  refine ⟨fun κ N χ f b e η h => (exists_attached h).imp fun σ t => ⟨t, fun σ' t' => eq_of (.of_forall fun v => (t'.finite v).1.trans (t.finite v).1.symm)⟩, back,
    fun σ w rk fo hw ex => ?_⟩
  obtain ⟨μ, T, Λ, c, -⟩ := dictionary_rat.completed {σ}
  have m := c.shifts.1
  simp only [Isobaric.exponents, Multiset.singleton_bind, ex] at m
  rw [Finset.sum_const, Finset.card_univ, Embeddings.card ℚ ℂ, Module.finrank_self, one_smul] at m
  obtain rfl := Examples₂.RankTwoFunctionalEquation.shifts hw c.shifts.2 m
  exact back σ (.hol w) 0 T Λ rk fo (.inl rfl) c

theorem shape [Footing] (W : CommonWitness) : Shape W.L := ⟨fun κ N χ f b e η σ ε t => by
  obtain ⟨μ, T, Λ, c, s⟩ := ((W.laws ℚ gq).infinite {σ}).gamma
  rw [← t.completion.2 μ T Λ c]
  simpa only [Fintype.sum_subsingleton _ ε] using s⟩

end GeneralLinearForms.MainStatements₂.Classical2
