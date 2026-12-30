import Gln.AutomorphicForms.GeneralLinear.NumberFields.Statements.Spectrum.ArtinTypeForms
import Gln.AutomorphicForms.GeneralLinear.NumberFields.Statements.ClassicalForms.NewformCorrespondence
import Gln.AutomorphicForms.GeneralLinear.NumberFields.Parts.Footing

open NumberField Filter RamanujanSelberg Matrix
open GeneralLinearForms.Local (lr Has)
open GeneralLinearForms.Main.Top GeneralLinearForms.ClassicalForms
open GeneralLinearForms.Least (Setup pl)
open GeneralLinearForms.Least.LeastEigenvalueGoodField (gq)
open GeneralLinearForms.Newforms (CuspEigenformOfRank Full)
open scoped Classical ComplexConjugate

noncomputable section
namespace GeneralLinearForms.MainStatements₂.Least2

def old : Data ≃ Least.Data := ⟨fun x => ⟨x.f, x.e, x.β, x.pos, x.le, x.off⟩, fun x => ⟨x.f, x.e, x.β, x.pos, x.le, x.off⟩, fun _ => rfl, fun _ => rfl⟩
theorem sys_iff {m l x} : IsSystem m l x ↔ Least.IsSystem m l (old x) := ⟨fun h => ⟨h.1, h.2, h.3, h.4⟩, fun h => ⟨h.1, h.2, h.3, h.4⟩⟩
theorem belongs_iff {E : Type} [Field E] [NumberField E] {d : ℕ} {r : Gal(E/ℚ) →* GL (Fin d) ℂ} {x : Data} : x.Belongs r ↔ Least.Belongs r (old x) := by
  refine and_congr_left' (.trans ?_ (Least.Conj.isArtin_iff (𝔠 := Least.idealOfNat x.f) (b := fun v => x.β v.asIdeal.absNorm) fun p => by rw [Least.idl_pl_eq_factorization, Least.absNorm_placeOfPrime]; exact ⟨rfl, rfl⟩))
  rw [show (fun v : Pl ℚ => x.f.factorization v.asIdeal.absNorm) = Least.idealOfNat x.f from funext (pl.surjective.forall.2 fun p => by rw [Least.idl_pl_eq_factorization, Least.absNorm_placeOfPrime])]
  rfl

theorem names [Footing] [RankinSelbergDefinitions.AdeleTopologyProperties ℚ] {m : ℕ} {π : CuspidalRep ℚ} {F : CuspEigenformOfRank ℚ m} (e : F.f = π.form) (X : Setup F) : π.conductor = X.𝔠 ∧ π.roots = X.b := full gq e X.full.choose_spec

theorem newforms [Footing] (m : ℕ) (hm : 0 < m) : Newforms m := by
  have := s_Ra_adelesLocallyCompact ℚ
  refine ⟨fun N n χ l => ?_, fun l x h => ?_, fun π l e T Λ n he im z c => ?_⟩
  · obtain ⟨U, S, a, b, c, d, e⟩ := Least.atkinLehner m hm N n χ l
    refine ⟨U, S.map old.symm.toEmbedding, a, b, fun x => Finset.mem_map_equiv.trans ((c _).trans (and_congr_left' sys_iff.symm)), d.trans (congrArg _ ?_), by rw [Finset.sum_map]; exact e⟩
    ext φ
    simp only [Set.mem_iUnion, Finset.mem_map_equiv]
    exact old.surjective.exists
  · rw [sys_iff] at h
    obtain ⟨F, X, ⟨-, rfl, -, f, β, p⟩, i⟩ := (Least.systems.2 m hm l _).1 h
    obtain ⟨π, s, n, -, -, inf⟩ := cusp_of gq F.f (Least.full_sat X.full.choose_spec)
    obtain ⟨F', e⟩ := eig_of π n
    obtain ⟨a, b : _ = X.b⟩ := names e (X.move (Least.same_symm (e ▸ s)))
    obtain ⟨μ, T, Λ, c, -⟩ := (GoodField₂.formProperties_of_good gq).completed {π}
    obtain ⟨ε, y⟩ := eqn gq c
    rw [Sum.roots_single, b] at y
    obtain ⟨_, -, φ, -, o⟩ := h.form
    obtain rfl : T = 0 := Multiset.ext.2 fun u => (c.poles u).trans ((goodOf.fields ℚ gq).riemann.standard π u (n ▸ Nat.succ_le_succ hm))
    refine ⟨π, n, fun τ => inf τ _ (i τ), fun p v k => ?_, Λ, ?_⟩
    · rw [a, b]
      exact ⟨(X.names.2.2 p v k).1.symm.trans (congrArg (·.factorization p) f), (X.names.2.2 p v k).2.symm.trans (congrFun β p)⟩
    · rw [Setup.l, Multiset.map_map, ← Multiset.map_congr rfl fun a ha => ?_, ← Least.LeastEigenvalueGoodField.shift X ((Least.LeastEigenvalueGoodField.lp ..).1 _ o.2.1) _ _ _ y]
      · exact c
      · simp [(X.parity.1 p) a ha, old]
  · obtain ⟨F, k⟩ := eig_of π n
    obtain ⟨X⟩ := Least.setup F
    obtain ⟨a, b⟩ := names k X
    obtain ⟨ε, y⟩ := eqn gq c
    rw [Sum.roots_single, b] at y
    obtain ⟨x, s, f, p, β⟩ := Least.LeastEigenvalueGoodField.ofShifts m hm F l _ ε e he im z (Least.LeastEigenvalueGoodField.b_lr X ▸ y)
    have f : x.f = X.f := Nat.cast_injective (f.trans (Least.LeastEigenvalueGoodField.cond X y))
    refine ⟨old.symm x, sys_iff.2 s, p, fun p v k => ?_⟩
    rw [a, b, Least.LeastEigenvalueGoodField.b_lr X, ← β p v k]
    exact ⟨(X.names.2.2 p v k).1.symm.trans (congrArg (·.factorization p) f.symm), rfl⟩

theorem bottom_eq (m : ℕ) : ((bottom m : ℝ) : ℂ) = (((m : ℂ) + 1) ^ 3 - (m + 1)) / 24 := by simp [bottom]

theorem least [Footing] (m : ℕ) (hm : 0 < m) : Bottom m := by
  have B := Least.LeastEigenvalueGoodField.bottomAt m hm
  refine ⟨Least.LeastEigenvalueGoodField.lap m, B.space, fun N χ l φ h Δ => ?_, fun x => sys_iff.trans ((B.system _).trans ?_), fun E _ _ _ r e ir c => ?_, Least.LeastEigenvalueGoodField.strict m hm,
    bottom_eq m ▸ Least.LeastEigenvalueGoodField.attained m hm⟩
  · obtain ⟨-, R, A, ⟨le, -⟩, -⟩ := Footing.fields
    obtain ⟨z, f, β, r, s, hr, he⟩ := le m N χ l φ h (bottom_eq m ▸ Δ)
    have s' := (Maass.away h.2.1.2.1).mono s
    obtain ⟨π, -, n, -, -, -, sat, -⟩ := Maass.core (GoodField₂.formProperties_of_good gq).sum (fun r => ((goodOf.fields ℚ gq).strongArtin r).exists) hr s'
    refine ⟨z, π, r, n, attached_of gq π r hr.1 ⟨m.succ_pos, hr.2.1⟩ (s'.mono fun v k => (sat v _ k).2 ▸ hr.2.2.1 v _ k), fun p v x y => ?_⟩
    obtain ⟨a, b⟩ := sat v _ (s v (mt (Maass.mem x N).1 y))
    refine ⟨a, fun c k => ?_⟩
    obtain ⟨w, z, o⟩ := he p c (Maass.prime x) k
    rwa [b, Maass.place_eq z x]
  · exact ⟨fun ⟨E, _, _, _, r, a, b⟩ => ⟨E, _, ‹_›, ‹_›, r, ⟨m.succ_pos, a⟩, belongs_iff.2 b⟩, fun ⟨E, _, _, _, r, a, b⟩ => ⟨E, _, ‹_›, ‹_›, r, a.2, belongs_iff.1 b⟩⟩
  · obtain ⟨x, h⟩ := B.data E r e ir.2 c
    exact ⟨old.symm x, belongs_iff.2 h⟩

theorem tied [Footing] {N : ℕ} (n0 : N ≠ 0) {χ : DirichletCharacter ℂ N} {l φ f β} (T : MainTheorems₃.Tied χ l φ f β) :
    ∃ π, Tied χ l φ π ∧ ∀ᶠ v in cofinite, Sat v f.φ (π.roots v) := by
  have := s_Ra_adelesLocallyCompact ℚ
  have s := (Maass.away n0).mono fun v k => (T.sat _ v rfl (mt (Maass.mem rfl N).2 k)).1
  obtain ⟨π, -, n, e, sat, inf⟩ := cusp_of gq f s
  refine ⟨π, ⟨n.trans T.rank, fun τ => inf τ _ (T.inf τ), fun p v x => ?_, fun p v x y => ?_, fun p v c x y k => e ▸ T.level p v c x y k⟩, s.mono fun v k => (sat v _ k).2 ▸ k⟩
  · obtain ⟨F, k⟩ := eig_of π (n.trans T.rank)
    obtain ⟨X⟩ := Least.setup F
    obtain ⟨a, b⟩ := names k X
    obtain ⟨μ, ε, -, y, -⟩ := Least.LeastEigenvalueGoodField.whole X one_pos
    obtain ⟨j, o, dv⟩ := T.conductor μ _ ε (by rwa [e, b])
    obtain rfl : X.f = j := Nat.cast_injective o
    rw [a, ← (X.names.2.2 p v x).1]
    exact (Nat.factorization_le_iff_dvd X.names.1.ne' n0).2 dv p
  · rw [(sat v _ (T.sat p v x y).1).2]
    exact ⟨(T.sat p v x y).2, T.hecke p v x y⟩

theorem weights [Footing] (π : CuspidalRep ℚ) (τ) (n : 2 ≤ π.n) (im : ∀ z ∈ π.exponents τ, z.re = 0) : ∃ k, HasWeight π k ∧ (∀ μ T Λ, IsCompletion {π} μ T Λ → μ.countP (·.re = 1) = k) ∧
    (π.exponents τ = Multiset.replicate π.n 0 → ∀ (E : Type) [Field E] [NumberField E] [IsGalois ℚ E] (r : Gal(E/ℚ) →* GL (Fin π.n) ℂ),
      IsArtin (fun σ => (r σ).val) π.conductor π.roots → AtInfinity (fun σ => (r σ).val) (π.n - 2 * k)) := by
  have := s_Ra_adelesLocallyCompact ℚ
  have fo := s_form ℚ
  have cl := fo.cl π
  have e := (Level.mem fo π).2.1
  obtain ⟨_ | m, pos, V, ne, gen⟩ := π
  · exact absurd pos (lt_irrefl _)
  set π : CuspidalRep ℚ := ⟨m + 1, pos, V, ne, gen⟩
  let F : CuspEigenformOfRank ℚ m := ⟨π.form.φ, π.form.cusp, e⟩
  obtain ⟨X⟩ := Least.setup F
  obtain ⟨a, b⟩ := names (π := π) rfl X
  rw [X.inf_eq (Least.same_refl F) (fo.inf π τ)] at im ⊢
  have eq (k) (𝔫 : Pl ℚ →₀ ℕ) : ofWeight π k 𝔫 = Least.Forms F k 𝔫 := Set.ext fun Φ => and_congr
    ⟨fun h τ e o x g u => h _ e o x g (conjTranspose_eq_transpose_of_trivial o.val ▸ u), fun h w => by
      rw [← w.mk_embedding]
      exact fun e o x g u => h _ e o x g ((congrArg _ (conjTranspose_eq_transpose_of_trivial o.val)).trans u)⟩
    (forall_congr' fun x => and_congr (or_congr_right (cl _)) (forall_congr' fun v => Level.hasLevel_iff ..))
  have w := Least.s_weight Least.s_sort (Least.s_low (Least.s_proj Least.s_cyc) Least.s_mul Least.spherical) Least.s_mean m F X (Nat.lt_of_succ_lt_succ n) im
  refine ⟨X.L.countP fun x => Odd x.1, ⟨fun j => ?_, fun k 𝔫 Φ h z => ?_⟩, fun μ T Λ c => ?_, fun z E _ _ _ r i => ?_⟩
  · rw [a, ← Finsupp.coe_add, eq]
    exact w.1 j
  · rw [a]
    exact w.2 k 𝔫 Φ (eq k 𝔫 ▸ h) z
  · obtain ⟨ε, y⟩ := eqn gq c
    rw [Sum.roots_single, b] at y
    rw [Least.LeastEigenvalueGoodField.shift X im _ _ _ y, Multiset.map_coe, Multiset.coe_countP, List.countP_map]
    refine List.countP_congr fun x hx => ?_
    simp only [Function.comp, decide_eq_true_eq, Complex.add_re, im _ (Multiset.mem_map_of_mem _ hx), add_zero, Complex.intCast_re, Int.odd_iff]
    norm_cast
  · rw [a, b] at i
    have := Least.LeastEigenvalueGoodField.trace_conj X z i
    rw [Least.sign_sum, X.length] at this
    exact this

theorem powers [Footing] (C : Classical2.Correspondence) : Powers := fun t N f b e η sq h k hk => by
  obtain ⟨σ, A, -⟩ := C.forth _ N _ f b e η h
  obtain ⟨c, loc, Λ, co, -⟩ := A.squarefree sq rfl k hk
  obtain ⟨π, eq⟩ := Multiset.card_eq_one.1 c
  rw [eq] at loc co
  generalize hβ : (fun p => symmetric k (Classical2.roots (1 : DirichletCharacter ℂ N) b p)) = β
  have gd : ∀ᶠ p : ℕ in atTop, p.Prime → (β p).card = k + 1 ∧ (β p).prod = 1 ∧ p.Coprime N := (eventually_gt_atTop N).mono fun p l hp => by
    have co := (Nat.coprime_of_lt_prime h.pos.ne' l hp)
    have o : (1 : DirichletCharacter ℂ N) p = 1 := MulChar.one_apply ((ZMod.isUnit_iff_coprime ..).2 co)
    obtain ⟨x, y, -, u, v⟩ := ClassicalNewforms.Symm.roots_good (χ := (1 : DirichletCharacter ℂ N)) (b := b) (p := p) (o ▸ one_ne_zero)
    have : β p = ClassicalNewforms.sym k {x, y} := v ▸ (congrFun hβ p).symm
    rw [this]
    exact ⟨by rw [ClassicalNewforms.Symm.pair_range]; simp, ClassicalNewforms.Symm.pair_prod (u.trans o) k, co⟩
  have lo (p : Nat.Primes) : π.roots (pl p) = β p ∧ π.conductor (pl p) = k * N.factorization p := by
    simpa [Isobaric.roots, Isobaric.conductor, Least.absNorm_placeOfPrime, ← hβ] using And.intro (loc (pl p)).1 (loc (pl p)).2.1
  have := (numberFieldPlaces_residueCard_holds ℚ).2.1
  have lv := (GoodField₂.formProperties_of_good gq).level
  obtain ⟨v, u, w, -⟩ := ((lv.invariants π).unramified.and (Least.ae_iff.1 gd)).exists
  rw [← (lo _).1, pl.apply_symm_apply, ((lv.sat π v _).2 ⟨u.1, rfl⟩).1] at w
  obtain ⟨x, s, h2, h3⟩ := (newforms k hk).ofCusp π ((Multiset.range (k + 1)).map fun j : ℕ => ((k : ℂ) - 2 * j) * t * Complex.I) (e * k % 2) 0 Λ w (by omega) (by simp)
    (by
      have : (∑ i ∈ Finset.range (k + 1), (i : ℂ)) * 2 = (k + 1) * k := by simpa using congrArg (Nat.cast : ℕ → ℂ) (Finset.sum_range_id_mul_two (k + 1))
      rw [Multiset.sum_map_mul_right, Multiset.sum_map_mul_right, ← Finset.range_val, ← Finset.sum_eq_multiset_sum, Finset.sum_sub_distrib, ← Finset.mul_sum, mul_comm 2, this]
      simp) (by rw [Multiset.map_map]; exact co)
  have h4 (p : ℕ) (hp : p.Prime) : x.β p = β p := (h3 p _ (Least.residueCard_placeOfPrime ⟨p, hp⟩)).2.symm.trans (lo ⟨p, hp⟩).1
  have h1 : x.f = N ^ k := Nat.eq_of_factorization_eq x.pos.ne' (pow_pos h.pos k).ne' fun p => by
    by_cases hp : p.Prime
    · rw [← (h3 p _ (Least.residueCard_placeOfPrime ⟨p, hp⟩)).1, (lo ⟨p, hp⟩).2, Nat.factorization_pow]; rfl
    · simp [Nat.factorization_eq_zero_of_not_prime _ hp]
  exact ⟨x, s, h1, h2, gd.mono fun p u hp => by rw [h4 p hp, (u hp).2.1, MulChar.one_apply ((ZMod.isUnit_iff_coprime ..).2 (h1 ▸ (u hp).2.2.pow_right k))],
    fun p hp => (h4 p hp).trans (congrFun hβ p).symm⟩

theorem free [Footing] : Free := by
  obtain ⟨-, R, A, ⟨-, ma, qu⟩, -⟩ := Footing.fields
  refine ⟨newforms, least, fun N χ l φ h => ?_, fun N χ l φ h Δ => ?_, weights, powers Classical2.correspondence⟩
  · obtain ⟨f, β, T⟩ := ma N χ l φ h
    exact (tied h.2.1.2.1 T).imp fun _ => And.left
  · obtain ⟨f, β, r, T, hr, dt, ev, -⟩ := qu N χ l φ h Δ
    obtain ⟨π, t, s⟩ := tied h.2.1.2.1 T
    exact ⟨π, r, t, attached_of gq π r hr.1 ⟨two_pos, hr.2.1⟩ (s.mono fun v => hr.2.2.1 v _), dt, ev⟩

end GeneralLinearForms.MainStatements₂.Least2
