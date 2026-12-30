import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CurvesOverTowers.ArtinSchreierCurves.DegreeFiltration
import Gln.ForMathlib.Compatibility.MemLp
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CurvesOverTowers.ArtinSchreierCurves.RankFromGrowth

noncomputable section
namespace ProPGrothendieck.CurvesOverTowers.N
open Polynomial Module AbsoluteGrothendieck.ClassGroupPTorsion
open scoped Classical
variable {p : ℕ} [hp : Fact p.Prime] {κ : ArtinSchreierExponent₂ p}
theorem ncard_fixed_filtration_eq_pow_finrank {V : Type} [AddCommGroup V] [Module (PrimeFieldAlgClosure p) V] {w : V → ℕ} {M} (f : IsDegreeFiltration w M) (I : Submodule (PrimeFieldAlgClosure p) V) {r : ℕ} (r0 : r ≠ 0) (σ : V →+ V) (s1 : ∀ (c : PrimeFieldAlgClosure p) g, σ (c • g) = c ^ p ^ r • σ g) (s2 : ∀ g ∈ I, σ g ∈ I)
    (s3 : ∀ g ≠ 0, σ g ≠ 0 ∧ w (σ g) = w g) (n : ℕ) : ((∀ h ∈ I ⊓ M n, ∃ g ∈ I ⊓ M n, σ g - g = h) ∧ {g ∈ I ⊓ M n | σ g = g}.ncard = (p ^ r) ^ finrank (PrimeFieldAlgClosure p) ↥(I ⊓ M n)) ∧
    ((∃ g ∈ I, g ≠ 0 ∧ w g = n) → ∃ g ∈ I, g ≠ 0 ∧ g ∉ M n ∧ σ g = g ∧ g ∈ M (n + 1)) := by
  have Q1 := one_lt_pow₀ hp.1.one_lt r0
  have nx : ∀ n, (∀ h ∈ I ⊓ M n, ∃ g ∈ I ⊓ M n, σ g - g = h) → (∃ g ∈ I, g ≠ 0 ∧ w g = n) → ∃ g ∈ I, g ≠ 0 ∧ g ∉ M n ∧ σ g = g ∧ g ∈ M (n + 1) := by
    rintro _ su ⟨g, m, o, rfl⟩
    obtain ⟨a, ha⟩ := f.2 g o (σ g) ((f.1 _ _).2 (.inr (by simp [s3 g o])))
    have a0 : a ≠ 0 := fun e => by simpa [e, f.1, s3 g o] using ha
    obtain ⟨c, hc⟩ := IsAlgClosed.exists_pow_nat_eq a⁻¹ (Nat.sub_pos_of_lt Q1)
    have c0 : c ≠ 0 := fun e => inv_ne_zero a0 (by rw [← hc, e, zero_pow (Nat.sub_ne_zero_of_lt Q1)])
    obtain ⟨y, my, e⟩ := su _ (Submodule.smul_mem _ (c ^ p ^ r) ⟨sub_mem (s2 g m) (I.smul_mem a m), ha⟩)
    have n : c • g - y ∉ M (w g) := fun q => ((f.1 _ _).1 (((M _).smul_mem_iff c0).1 (by simpa using add_mem q my.2))).elim o (lt_irrefl _)
    refine ⟨_, sub_mem (I.smul_mem c m) my.1, fun q => n (q ▸ zero_mem _), n, ?_, sub_mem ((M _).smul_mem c ((f.1 _ _).2 (.inr (by simp)))) (f.mo _ my.2)⟩
    rw [map_sub, s1, eq_add_of_sub_eq e, smul_sub, smul_smul, show c ^ p ^ r * a = c by rw [← pow_sub_one_mul (by omega), hc]; field_simp]; abel
  refine (and_iff_left_of_imp fun o => nx n o.1).2 ?_
  induction n with
  | zero => rw [show I ⊓ M 0 = ⊥ from bot_unique fun g m => by simpa using (f.1 _ _).1 m.2]; exact ⟨fun h m => ⟨0, rfl, by simpa using m.symm⟩, by rw [finrank_bot, pow_zero]; exact Set.ncard_eq_one.2 ⟨0, by ext; simp +contextual⟩⟩
  | succ n ih =>
    by_cases h : ∃ g ∈ I, g ≠ 0 ∧ w g = n
    swap; · rwa [f.no I h]
    obtain ⟨g, m, o, n1, e, n2⟩ := nx n ih.1 h
    obtain rfl : w g = n := by simp only [f.1, o, false_or] at n1 n2; omega
    have dg : (X ^ p ^ r - X : (PrimeFieldAlgClosure p)[X]).natDegree = p ^ r := FiniteField.X_pow_card_sub_X_natDegree_eq _ Q1
    have sM : ∀ y ∈ M (w g), σ y ∈ M (w g) := fun y q => (eq_or_ne y 0).elim (by simp [·]) fun u => by simpa only [f.1, s3 y u, u] using q
    have mm : ∀ (c : PrimeFieldAlgClosure p), ∀ y ∈ I ⊓ M (w g), c • g + y ∈ I ⊓ M (w g + 1) := fun c y q => add_mem (Submodule.smul_mem _ c ⟨m, n2⟩) ⟨q.1, f.mo _ q.2⟩
    have z : ∀ c : PrimeFieldAlgClosure p, c • g ∈ M (w g) → c = 0 := fun c q => by_contra fun u => n1 (((M _).smul_mem_iff u).1 q)
    refine ⟨fun y q => ?_, ?_⟩
    · obtain ⟨a, ha⟩ := f.2 g o y q.2
      obtain ⟨c, hc⟩ := IsAlgClosed.exists_root (X ^ p ^ r - X - C a) fun u => by have := natDegree_eq_zero_iff_degree_le_zero.2 u.le; rw [natDegree_sub_C, dg] at this; omega
      obtain ⟨x, mx, ex⟩ := ih.1 _ ⟨sub_mem q.1 (I.smul_mem a m), ha⟩
      exact ⟨_, mm c x mx, by rw [map_add, s1, e, eq_add_of_sub_eq ex, show c ^ p ^ r = a + c by simpa [sub_eq_zero, sub_eq_iff_eq_add] using hc, add_smul]; abel⟩
    have cq : {c : PrimeFieldAlgClosure p | c ^ p ^ r = c}.ncard = p ^ r := by
      refine .trans ?_ dg
      rw [← card_rootSet_eq_natDegree (K := PrimeFieldAlgClosure p) (galois_poly_separable p _ (dvd_pow_self p r0)) (IsAlgClosed.splits _), ← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]
      exact congrArg _ (Set.ext fun c => by simp [mem_rootSet, sub_eq_zero, sub_ne_zero.1 (FiniteField.X_pow_card_sub_X_ne_zero (PrimeFieldAlgClosure p) Q1)])
    rw [(f.st I _).2, if_pos h, pow_succ', ← ih.2]
    refine .trans ?_ ((Set.ncard_prod ..).trans (congrArg (· * _) cq))
    symm
    refine Set.ncard_congr (fun x _ => x.1 • g + x.2) (fun x q => ⟨mm _ _ q.2.1, by rw [map_add, s1, e, q.1, q.2.2]⟩) (fun x y a b u => ?_) fun y q => ?_
    · have := sub_eq_zero.1 (z (x.1 - y.1) (by rw [sub_smul, sub_eq_sub_iff_add_eq_add.2 (u.trans (add_comm ..))]; exact sub_mem b.2.1.2 a.2.1.2))
      exact Prod.ext this (by simpa [this] using u)
    obtain ⟨a, ha⟩ := f.2 g o y q.1.2
    have := sub_eq_zero.1 (z (a ^ p ^ r - a) (by convert sub_mem ha (sM _ ha) using 1; rw [map_sub, s1, e, q.2, sub_smul]; abel))
    exact ⟨(a, _), ⟨this, ⟨sub_mem q.1.1 (I.smul_mem a m), ha⟩, by rw [map_sub, s1, e, q.2, this]⟩, add_sub_cancel ..⟩
theorem nr_cl {M} (f : IsDegreeFiltration (a1_d (κ := κ)) M) {r : ℕ} (r0 : r ≠ 0) {E : ArtinSchreierPoint₂ κ →₀ ℤ} (e : 0 ≤ E) (i : E.mapDomain (a0_f 0 r) = E) {c n : ℕ} (hc : E.degree = c) :
    {D : ArtinSchreierPoint₂ κ →₀ ℤ | (0 ≤ D ∧ D.mapDomain (a0_f 0 r) = D ∧ D.degree = n) ∧ (D : ArtinSchreierClassGroup κ) = -E}.ncard = if ∃ g ∈ mE E, g ≠ 0 ∧ a1_d g = n + c then (p ^ r) ^ finrank (PrimeFieldAlgClosure p) ↥((mE E).restrictScalars (PrimeFieldAlgClosure p) ⊓ M (n + c)) else 0 := by
  have dg {D : ArtinSchreierPoint₂ κ →₀ ℤ} {g} (d : 0 ≤ D) (g0 : g ≠ 0) (q : mE D = Ideal.span {g}) : (a1_d g : ℤ) = D.degree := by rw [← a1_df g0, ← q, a1_deg _ d]
  have ex : ∀ D : ArtinSchreierPoint₂ κ →₀ ℤ, 0 ≤ D → D.degree = n → (D : ArtinSchreierClassGroup κ) = -E → ∃ g, (g ∈ mE E ∧ g ≠ 0 ∧ a1_d g = n + c) ∧ mE (E + D) = .span {g} := fun D d a b => by
    obtain ⟨g, g0, q⟩ := exists_divisorIdeal_eq_span_of_principal₂ (add_nonneg e d) ((QuotientAddGroup.eq_zero_iff _).1 (by rw [QuotientAddGroup.mk_add, b, add_neg_cancel]))
    exact ⟨g, ⟨Ideal.mul_le_left ((q.symm.trans (a1_add e d)).le (Ideal.mem_span_singleton_self g)), g0, by have := dg (add_nonneg e d) g0 q; rw [map_add] at this; omega⟩, q⟩
  split_ifs with h
  swap; · exact (congrArg _ (Set.eq_empty_of_forall_notMem fun D q => h ((ex D q.1.1 q.1.2.2 q.2).imp fun _ => And.left))).trans (Set.ncard_empty _)
  obtain ⟨θ, t1, t2⟩ := a0_th (κ := κ) 0 r
  have t3 : ∀ {D g}, mE D = .span {g} → mE (D.mapDomain (a0_f 0 r)) = .span {θ g} := fun q => by rw [t2, q, Ideal.map_span, Set.image_singleton]
  have s3 : ∀ g ≠ 0, θ g ≠ 0 ∧ a1_d (θ g) = a1_d g := fun g o => by
    obtain ⟨D, d, q⟩ := a1_fac (.span {g}) (by simpa)
    have n : θ g ≠ 0 := fun z => (exists_divisorIdeal_mul_eq_span_singleton _ (Finsupp.mapDomain_nonneg (f := a0_f 0 r) d)).elim fun n ⟨_, g0, u⟩ => g0 (by simpa [t3 q, z] using u.symm)
    exact ⟨n, Nat.cast_injective (R := ℤ) (by rw [dg (Finsupp.mapDomain_nonneg d) n (t3 q), dg d o q, Finsupp.degree_mapDomain])⟩
  obtain ⟨⟨-, ct⟩, l⟩ := ncard_fixed_filtration_eq_pow_finrank f ((mE E).restrictScalars _) r0 θ.toAddMonoidHom (fun c g => by simp [Algebra.smul_def, t1]) (fun g m => ((t2 E).symm.trans (congrArg mE i)).le (Ideal.mem_map_of_mem θ m)) s3 (n + c)
  obtain ⟨g, m, o, n1, fx, n2⟩ := l h
  have wg : ∀ y ∈ M (n + c), g + y ≠ 0 ∧ a1_d (g + y) = n + c := fun y q => by
    have a := mt (add_mem_cancel_right q).1 n1
    have b := add_mem n2 (f.mo _ q)
    rw [f.1] at a b; exact ⟨mt .inl a, by have := b.resolve_left (mt .inl a); have := mt Or.inr a; omega⟩
  have uq : ∀ y ∈ M (n + c), ∀ z ∈ M (n + c), Ideal.span {g + y} = .span {g + z} → y = z := fun y a z b q => by
    obtain ⟨u, hu⟩ := Ideal.span_singleton_eq_span_singleton.1 q
    have d1 := artinSchreier_degree_mul (κ := κ) one_ne_zero one_ne_zero
    have d2 := artinSchreier_degree_mul (wg y a).1 u.ne_zero
    rw [mul_one] at d1; rw [hu, (wg y a).2, (wg z b).2] at d2
    obtain ⟨k, hk⟩ := f.2 1 one_ne_zero u ((f.1 _ _).2 (.inr (by omega)))
    rw [sub_eq_zero.1 (((f.1 _ _).1 hk).resolve_right (by omega)), mul_smul_comm, mul_one] at hu
    obtain rfl : k = 1 := sub_eq_zero.1 (by_contra fun v => n1 (((M _).smul_mem_iff v).1 (by convert sub_mem b ((M _).smul_mem k a) using 1; rw [smul_add] at hu; rw [sub_smul, one_smul]; linear_combination hu)))
    simpa using hu
  choose! D d1 d2 d3 using fun y (q : y ∈ (mE E).restrictScalars (PrimeFieldAlgClosure p) ⊓ M (n + c)) => exists_effective_complement_class_eq_neg e (wg y q.2).1 (add_mem m q.1)
  have iv : ∀ {D g}, mE (E + D) = .span {g} → mE (E + D.mapDomain (a0_f 0 r)) = .span {θ g} := fun q => by rw [← t3 q, Finsupp.mapDomain_add, i]
  rw [← ct]
  symm
  refine Set.ncard_congr (fun y _ => D y) (fun y q => ⟨⟨d1 y q.1, add_left_cancel (a1_inj (add_nonneg e (Finsupp.mapDomain_nonneg (d1 y q.1))) (add_nonneg e (d1 y q.1)) ?_), ?_⟩, d3 y q.1⟩)
    (fun y z a b u => uq y a.1.2 z b.1.2 (by rw [← d2 y a.1, ← d2 z b.1, show D y = D z from u])) fun F q => ?_
  · rw [iv (d2 y q.1), d2 y q.1, map_add, show θ g = g from fx, show θ y = y from q.2]
  · have := dg (add_nonneg e (d1 y q.1)) (wg y q.1.2).1 (d2 y q.1)
    rw [map_add, (wg y q.1.2).2] at this; omega
  obtain ⟨x, ⟨x1, x0, x2⟩, x3⟩ := ex F q.1.1 q.1.2.2 q.2
  obtain ⟨k, hk⟩ := f.2 x x0 g (x2 ▸ n2)
  rw [x2, ← neg_mem_iff, neg_sub] at hk
  have sp : mE (E + F) = .span {g + (k • x - g)} := by
    rw [x3, add_sub_cancel, Algebra.smul_def, Ideal.span_singleton_mul_left_unit ((Ne.isUnit fun z => n1 (by simpa [z] using hk)).map _)]
  have my : k • x - g ∈ (mE E).restrictScalars (PrimeFieldAlgClosure p) ⊓ M (n + c) := ⟨sub_mem (Submodule.smul_of_tower_mem _ k x1) m, hk⟩
  generalize k • x - g = y at hk sp my
  refine ⟨y, ⟨my, uq _ ((eq_or_ne y 0).elim (by simp [·]) fun u => by simpa only [f.1, s3 y u, u] using hk : θ y ∈ _) _ hk ?_⟩, add_left_cancel (a1_inj (add_nonneg e (d1 y my)) (add_nonneg e q.1.1) ((d2 y my).trans sp.symm))⟩
  have := iv sp
  rw [q.1.2.1, map_add, show θ g = g from fx] at this
  exact this.symm.trans sp
variable (κ) in
theorem nr_rk : ∃ t : ℤ, t ≠ 0 ∧ ∀ q : ℕ, q.Prime → ¬ (q : ℤ) ∣ t → {c : ArtinSchreierClassGroup κ | q • c = 0}.Finite → q ^ ((p - 1) * (κ.ν - 1)) ≤ {c : ArtinSchreierClassGroup κ | q • c = 0}.ncard := by
  obtain ⟨M, G, u, f, eu, lt, H⟩ := exists_degreeFiltration_finrank_genus κ
  have ad : ∀ a b (x : ArtinSchreierPoint₂ κ), a0_f 0 a (a0_f 0 b x) = a0_f 0 (b + a) x := fun a b x => Subtype.ext (by simp [a0_f, a3_p, iterateFrobenius_def, pow_add, pow_mul])
  have f0 : ∀ x : ArtinSchreierPoint₂ κ, a0_f 0 0 x = x := fun x => Subtype.ext (by simp [a0_f, a3_p])
  have pp : ∀ x : ArtinSchreierPoint₂ κ, ∃ s ≠ 0, a0_f 0 s x = x := fun x => by
    obtain ⟨s, s1, a⟩ := const_per p 1 x.1.1
    obtain ⟨t, t1, b⟩ := const_per p s x.1.2
    refine ⟨s * t, by positivity, Subtype.ext (Prod.ext ?_ (by simpa [a0_f, a3_p, iterateFrobenius_def, pow_mul] using b))⟩
    rw [pow_one] at a
    exact (congrArg (x.1.1 ^ ·) (pow_mul p s t)).trans (t.rec (by simp) fun t q => by rw [pow_succ, pow_mul, q, a])
  let τ : Equiv.Perm (ArtinSchreierPoint₂ κ) := .ofBijective (a0_f 0 1) ⟨artinSchreier_map_aux 0 1, fun x => (pp x).elim fun s o => ⟨a0_f 0 (s - 1) x, by rw [ad, Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.2 o.1), o.2]⟩⟩
  have tp : ∀ r, ⇑(τ ^ r) = a0_f 0 r := fun r => r.rec (funext f0).symm fun r q => funext fun x => by rw [pow_succ', Equiv.Perm.mul_apply, q]; exact ad 1 r x
  obtain ⟨F, -, hF⟩ := a0_mv κ 0 1
  have Fp : ∀ r (E : ArtinSchreierPoint₂ κ →₀ ℤ), (F ^ r) E = E.mapDomain (a0_f 0 r) := fun r E => r.rec (by rw [funext f0]; exact congrArg QuotientAddGroup.mk Finsupp.mapDomain_id.symm) fun r q => by
    rw [pow_succ', Module.End.mul_apply, q, hF, ← Finsupp.mapDomain_comp]; exact congrArg (fun g => ((E.mapDomain g : ArtinSchreierPoint₂ κ →₀ ℤ) : ArtinSchreierClassGroup κ)) (funext (ad 1 r))
  have fi : ∀ r ≠ 0, {c | (F ^ r) c = c}.Finite := fun r r0 => a1_holds r r0 _ fun x y e => by rw [Fp, Finsupp.mapDomain_single, show y = a0_f 0 r x from Subtype.ext (e.trans (by simp [a0_f, a3_p, iterateFrobenius_def]))]
  have fx : ∀ m, 1 ≤ m → {x | (τ ^ m) x = x}.Finite := fun m o => by
    have fz : {a : PrimeFieldAlgClosure p | a ^ p ^ m = a}.Finite := (finite_setOfPred_isRoot (FiniteField.X_pow_card_sub_X_ne_zero (PrimeFieldAlgClosure p) (one_lt_pow₀ hp.1.one_lt (Nat.one_le_iff_ne_zero.1 o)))).subset fun a h => by simpa [sub_eq_zero] using h
    exact ((fz.prod fz).preimage Subtype.val_injective.injOn).subset fun x h => by simpa [tp, a0_f, a3_p, iterateFrobenius_def, Prod.ext_iff] using congrArg Subtype.val h
  have cn := fun r (o : 1 ≤ r) => mul_ncard_effective_eq_sum zn (τ ^ r) ℂ fun m q => pow_mul τ r m ▸ fx _ (Nat.mul_pos o q)
  choose E e1 e2 e3 e4 using fun c : ArtinSchreierClassGroup κ => a1_min (-c)
  have fin : ∀ c, Module.Finite (PrimeFieldAlgClosure p) (Rb κ ⧸ mE (E c)) := fun c => (exists_divisorIdeal_mul_eq_span_singleton _ (e1 c)).elim fun n ⟨g, g0, h⟩ => a0_fin g0 (Ideal.mul_le_left (h.ge (Ideal.mem_span_singleton_self g)))
  obtain ⟨d, hd⟩ : ∃ d : ArtinSchreierClassGroup κ → ℕ, ∀ c, d c = finrank (PrimeFieldAlgClosure p) (Rb κ ⧸ mE (E c)) := ⟨_, fun _ => rfl⟩
  obtain ⟨l, hl⟩ : ∃ l : ArtinSchreierClassGroup κ → ℕ → ℕ, ∀ c n, finrank (PrimeFieldAlgClosure p) ↥((mE (E c)).restrictScalars (PrimeFieldAlgClosure p) ⊓ M (n + d c)) = l c n := ⟨_, fun _ _ => rfl⟩
  have H' := fun c n => (H _ (d c) (n + d c) (hd c)).2
  simp only [hl] at H'
  have an : ∀ r (o : r ≠ 0) n, (Eff (τ ^ r) n).ncard = ∑ c ∈ (fi r o).toFinset, if ∃ g ∈ mE (E c), g ≠ 0 ∧ a1_d g = n + d c then (p ^ r) ^ l c n else 0 := fun r o n => by
    have ef : ∀ D, D ∈ Eff (τ ^ r) n ↔ 0 ≤ D ∧ D.mapDomain (a0_f 0 r) = D ∧ D.degree = n := fun D => and_congr_right' (and_congr_left' (by
      rw [← tp]; exact ⟨fun q => Finsupp.ext ((τ ^ r).surjective.forall.2 fun x => (Finsupp.mapDomain_apply_of_injective (τ ^ r).injective D x).trans (q x).symm), fun q x => (DFunLike.congr_fun q _).symm.trans (Finsupp.mapDomain_apply_of_injective (τ ^ r).injective D x)⟩))
    rw [Set.ncard_eq_toFinset_card _ ((cn r o.bot_lt).1 n), Finset.card_eq_sum_card_fiberwise (f := fun D : ArtinSchreierPoint₂ κ →₀ ℤ => (D : ArtinSchreierClassGroup κ)) (t := (fi r o).toFinset) fun D q => by simpa [Fp] using congrArg _ ((ef D).1 (by simpa using q)).2.1]
    refine Finset.sum_congr rfl fun c q => ?_
    rw [← hl, ← nr_cl f o (e1 c) (e4 c _ (Finsupp.mapDomain_nonneg (e1 c)) (by rw [← Fp, e2, map_neg, show (F ^ r) c = c by simpa using q]) (Finsupp.degree_mapDomain ..)) (by rw [hd, a1_deg _ (e1 c)]), ← Set.ncard_coe_finset]
    exact congrArg _ (Set.ext fun D => by simp [ef, e2])
  have hc : ∀ r, 1 ≤ r → ∀ n ≥ G + u + 1, (Eff (τ ^ r) n).ncard * (p ^ r) ^ G = {c | (F ^ r) c = c}.ncard * (p ^ r) ^ n := fun r o n q => by
    rw [an r (by omega), Finset.sum_mul, Set.ncard_eq_toFinset_card _ (fi r (by omega)), ← smul_eq_mul, ← Finset.sum_const]
    exact Finset.sum_congr rfl fun c _ => by have := (H' c n).2 (by omega); rw [if_pos this.1, ← pow_add]; congr 1; omega
  obtain ⟨t, t0, ht⟩ := exists_prime_pow_dvd_classNumber_growth (m := u + 1) hp.1.ne_zero (fun r n => (Eff (τ ^ r) n).ncard) (fun m => {x | (τ ^ m) x = x}.ncard) _ (fun r o => ⟨(cn r o).2.1, fun n => by simpa only [pow_mul] using (cn r o).2.2 n⟩) hc (by
    by_contra! k
    replace hc := hc 1 le_rfl
    replace an := an 1 one_ne_zero
    rw [Set.ncard_eq_toFinset_card _ (fi 1 one_ne_zero)] at hc
    have z : (0 : ArtinSchreierClassGroup κ) ∈ (fi 1 one_ne_zero).toFinset := by simp
    generalize (fi 1 one_ne_zero).toFinset = T at an hc z
    simp only [pow_one p] at an hc
    have st : ∀ n, ∑ c ∈ T, p ^ l c (n + 1) + (Eff (τ ^ 1) n).ncard = ∑ c ∈ T, p ^ l c n + (Eff (τ ^ 1) n).ncard * p := fun n => by
      rw [an, Finset.sum_mul, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun c _ => ?_
      rw [← hl c (n + 1), add_right_comm, (f.st _ _).2, hl]
      simp only [Submodule.restrictScalars_mem]
      split_ifs <;> ring
    have dn : ∀ j n, n + j = G + u + 1 → u ≤ n → (Eff (τ ^ 1) n).ncard * p ^ G = T.card * p ^ n ∧ (∑ c ∈ T, p ^ l c n) * p ^ G = T.card * p ^ n := fun j => by
      induction j with
      | zero => exact fun n e _ => ⟨hc n (by omega), by
          rw [Finset.sum_mul, ← smul_eq_mul, ← Finset.sum_const]; exact Finset.sum_congr rfl fun c _ => by have := (H' c n).2 (by omega); rw [← pow_add]; congr 1; omega⟩
      | succ j ih =>
        intro n e o
        obtain ⟨a, b⟩ := ih (n + 1) (by omega) (by omega)
        rw [k n (by omega), mul_right_comm, pow_succ p, ← mul_assoc] at a
        replace a := Nat.eq_of_mul_eq_mul_right hp.1.pos a
        have := congrArg (· * p ^ G) (st n)
        simp only [add_mul, b, mul_right_comm _ p, a, pow_succ p, ← mul_assoc] at this
        exact ⟨a, by omega⟩
    refine (dn (G + 1) u (by omega) le_rfl).2.not_gt ?_
    rw [Finset.sum_mul, ← smul_eq_mul, ← Finset.sum_const]
    refine Finset.sum_lt_sum (fun c _ => pow_add p _ G ▸ Nat.pow_le_pow_right hp.1.pos (by have := (H' c u).1; omega)) ⟨0, z, pow_add p _ G ▸ Nat.pow_lt_pow_right hp.1.one_lt ?_⟩
    obtain ⟨g, g0, q⟩ := exists_divisorIdeal_eq_span_of_principal₂ (e1 0) ((QuotientAddGroup.eq_zero_iff _).1 ((e2 0).trans neg_zero))
    refine lt.trans_le (Nat.add_le_add_right (hl 0 u ▸ ?_) G)
    have := (f.st ((mE (E 0)).restrictScalars (PrimeFieldAlgClosure p)) (u + d 0)).1
    rw [(Submodule.equivMapOfInjective (LinearMap.mulLeft (PrimeFieldAlgClosure p) g) (mul_right_injective₀ g0) _).finrank_eq]
    refine Submodule.finrank_mono ?_
    rintro _ ⟨y, m, rfl⟩
    refine ⟨q.ge (Ideal.mem_span_singleton.2 ⟨y, rfl⟩), (eq_or_ne y 0).elim (by simp [·]) fun o => (f.1 _ _).2 (.inr ?_)⟩
    have := ((f.1 _ _).1 m.2).resolve_left o
    rw [LinearMap.mulLeft_apply, artinSchreier_degree_mul g0 o, hd, q, a1_df g0]; omega)
  refine ⟨t, t0, fun q hq nd T => (ht q hq nd).elim fun r o => eu ▸ nz_gl T hq F (QuotientAddGroup.mk_surjective.forall.2 fun D => ?_) fi o.1 o.2⟩
  choose s s0 hs using id pp
  refine ⟨∏ x ∈ D.support, s x, Finset.prod_ne_zero_iff.2 fun x _ => s0 x, (Fp _ _).trans (congrArg _ ((Finsupp.mapDomain_congr fun x m => ?_).trans Finsupp.mapDomain_id))⟩
  obtain ⟨c, e⟩ := Finset.dvd_prod_of_mem s m
  rw [e, ← tp, pow_mul]; exact Equiv.Perm.pow_apply_eq_self_of_apply_eq_self ((congrFun (tp _) x).trans (hs x)) c
end ProPGrothendieck.CurvesOverTowers.N
