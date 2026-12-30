import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CurvesOverTowers.GraphsAndZeros.PairsNearIdentity.IsolatedZeros

noncomputable section
namespace ProPGrothendieck.CurvesOverTowers
open Filter Polynomial ProPGrothendieck.SenTheoryCharts ProPGrothendieck.PadicSimpsonCocycles AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal
open scoped Topology Pointwise
section
variable {D T : Type} [AddCommGroup D] [AddCommGroup T] {q N : ℕ}
theorem card_torsion_range_le (s : D →+ T) (fi : {x : D | q • x = 0}.Finite) (pr : ∀ x : D, ∃ k, q ^ k • x = 0) : Nat.card {t ∈ s.range | q • t = 0} ≤ {x : D | q • x = 0}.ncard := by
  obtain ⟨k, hk⟩ := ((Filter.eventually_all_finite (l := Filter.atTop) (s5_fin s fi pr) (p := fun t k => ∃ x, s x = t ∧ q ^ k • x = 0)).2 fun t m => m.1.elim fun x hx =>
      (pr x).elim fun k h => Filter.eventually_atTop.2 ⟨k, fun b hb => ⟨x, hx, f2_mono hb h⟩⟩).exists
  let A := f2_t (q ^ k) D ⊓ s.ker.comap (nsmulAddMonoidHom q)
  have fA : (A : Set D).Finite := Set.Finite.subset (s := (f2_t (q ^ k) D : Set D)) (f2_fin fi k) fun x hx => hx.1
  have fK : Finite (A ⊓ s.ker : AddSubgroup D) := fA.subset fun x hx => hx.1
  have h1 := (f2_cnt s A).symm.trans (f2_cnt (nsmulAddMonoidHom q) A)
  have a1 : Nat.card (A.map (nsmulAddMonoidHom q)) ≤ Nat.card (A ⊓ s.ker : AddSubgroup D) := AddSubgroup.card_le_of_le (by
    rintro _ ⟨x, hx, rfl⟩
    exact ⟨A.nsmul_mem hx q, hx.2⟩)
  have fq : Finite (f2_t q D) := fi
  have a2 : Nat.card (A ⊓ (nsmulAddMonoidHom q).ker : AddSubgroup D) ≤ Nat.card (f2_t q D) := AddSubgroup.card_le_of_le inf_le_right
  have fm : Finite (A.map s) := fA.image s
  have a4 : ∀ t ∈ {t ∈ s.range | q • t = 0}, t ∈ A.map s := fun t m => (hk t m).elim fun x o => ⟨x, ⟨o.2, (map_nsmul s q x).trans ((congrArg (q • ·) o.1).trans m.2)⟩, o.1⟩
  have a3 : Nat.card {t ∈ s.range | q • t = 0} ≤ Nat.card (A.map s) := Nat.card_le_card_of_injective (fun t => ⟨t.1, a4 _ t.2⟩) fun _ _ e => Subtype.ext (Subtype.mk.inj e)
  have key : ∀ a b c d e : ℕ, a * b = c * d → d ≤ a → c ≤ e → 0 < a → b ≤ e := fun a b c d e i j k n =>
    Nat.le_of_mul_le_mul_left (i.trans_le ((Nat.mul_le_mul k j).trans_eq (mul_comm e a))) n
  exact (a3.trans (key _ _ _ _ _ h1 a1 a2 Nat.card_pos)).trans_eq (Nat.card_coe_set_eq _)
theorem le_of_ncard_cyclotomic_torsion_eq {O : Module.End ℤ D} (hq : q.Prime) (nd : ¬ q ∣ N) (on : O ^ N = 1) (pr : ∀ x : D, ∃ k, q ^ k • x = 0) {σ : Module.End ℤ T} {k r : ℕ} (s : D →+ Fin k → T) (si : ∀ i x, s (O x) i = σ (s x i)) (h : Fin k → T) (an : ∀ i, HasCyclotomicAnnihilator q N σ (h i))
    (su : ∀ t : Fin k → T, q • t = 0 → (∀ i, ∃ f : ℤ[X], t i = aeval σ f (h i)) → ∃ y, s y = t) (c : {x : D | q • x = 0 ∧ aeval O (cyclotomic N ℤ) x = 0}.ncard = q ^ (r * N.totient)) : k ≤ r := by
  have := Fact.mk hq
  let F := (aeval O (cyclotomic N ℤ)).toAddMonoidHom.ker
  have c' : {x : F | q • x = 0}.ncard = q ^ (r * N.totient) := by
    rw [← c, ← Set.ncard_image_of_injective _ Subtype.val_injective]
    exact congrArg _ (Set.ext fun x => ⟨fun ⟨y, a, b⟩ => b ▸ ⟨congrArg Subtype.val a, y.2⟩, fun o => ⟨⟨x, o.2⟩, Subtype.ext o.1, rfl⟩⟩)
  have fi := Set.finite_of_ncard_ne_zero (c' ▸ (pow_pos hq.pos _).ne')
  have pr' : ∀ x : F, ∃ k, q ^ k • x = 0 := fun x => (pr x.1).imp fun _ => Subtype.ext
  have fr : Finite {t ∈ (s.comp F.subtype).range | q • t = 0} := s5_fin _ fi pr'
  choose L hL using polynomial_reduction_mod_surjective (q := q)
  let t : (Fin k → degreeLT (ZMod q) N.totient) → Fin k → T := fun c i => aeval σ (L (c i)) (h i)
  have t1 : ∀ c, q • t c = 0 := fun c => funext fun i => by
    have : q • h i = 0 := by simpa using (an i q).2 (by simp)
    exact (map_nsmul _ _ _).symm.trans (by rw [this, map_zero]; rfl)
  have t2 : ∀ c, t c ∈ (s.comp F.subtype).range := fun c => by
    obtain ⟨y, e⟩ := su _ (t1 c) fun i => ⟨_, rfl⟩
    obtain ⟨e', he⟩ := s5_e hq nd 1
    refine ⟨⟨_, (he D O y).1 on⟩, funext fun i => (s5_int ((Pi.evalAddMonoidHom _ i).comp s) (si i) e' y).trans ?_⟩
    show aeval σ e' (s y i) = _
    rw [e]
    refine (he T σ _).2 (by rw [pow_one]; exact congrFun (t1 c) i) ?_
    rw [← f3_mul, mul_comm, f3_mul, (an i _).2 (by rw [map_cyclotomic]), map_zero]
  have l := ((Nat.card_le_card_of_injective (β := {t ∈ (s.comp F.subtype).range | q • t = 0}) (fun c => ⟨t c, t2 c, t1 c⟩) fun a b e => funext fun i => by
    have d := (an i (L (a i) - L (b i))).1 (by rw [map_sub, LinearMap.sub_apply, sub_eq_zero]; exact congrFun (congrArg Subtype.val e) i)
    rw [show (L (a i) - L (b i)).map (Int.castRingHom (ZMod q)) = (a i - b i).1 from (map_sub (f3_r q) _ _).trans (by rw [hL, hL]; rfl)] at d
    exact sub_eq_zero.1 (Subtype.ext (eq_zero_of_dvd_of_degree_lt d (by rw [degree_cyclotomic]; exact mem_degreeLT.1 (a i - b i).2)))).trans (card_torsion_range_le _ fi pr')).trans_eq c'
  rw [Nat.card_fun, Nat.card_congr (degreeLTEquiv (ZMod q) _).toEquiv, Nat.card_fun, Nat.card_zmod, Nat.card_fin, Nat.card_fin, ← pow_mul, mul_comm, Nat.pow_le_pow_iff_right hq.one_lt] at l
  exact Nat.le_of_mul_le_mul_right l (Nat.totient_pos.2 (Nat.pos_of_ne_zero fun e => nd (e ▸ dvd_zero q)))
end
theorem card_vertices_le_rank : ForallCharactersAndVertexData fun _ _ _ A _ _ _ _ _ k _ => ∀ R c, A.RankCuspCondition R c → k ≤ R := by
  intro p hp X p2 A U q n χ o k v hq nd hχ le hU om o1 vx R c₀ ek
  obtain ⟨r, rd⟩ := (wildInertiaAndTameGroup_holds p p2 1).2.2.1
  obtain ⟨ξ, xi⟩ := mu_xi (Qb p)
  have s3 := u3_of p X p2 A U q n χ o k v hq nd hχ le hU om o1 vx r ξ
  have s4 := fun i (x : s5D U q) => sheetPlaces_property_holds p X p2 A U q n χ o k v hq nd hχ le hU om o1 vx r ξ i x.1 rd xi x.2
  have pp := hp.out
  have n0 : n ≠ 0 := fun e => nd (by simp [e])
  have N1 : 1 < n * p := pp.one_lt.trans_le (Nat.le_mul_of_pos_left p n0.bot_lt)
  have := Fact.mk N1
  obtain ⟨ρ, hρ⟩ := s5_rho (q := q) hχ le hU
  obtain ⟨o, rfl⟩ : ∃ o' : A.J, o'.1 = o := ⟨⟨o, om⟩, rfl⟩
  have on : ρ o ^ (n * p) = 1 := LinearMap.ext fun x => Subtype.ext (by
    rw [← map_pow, hρ]
    exact s5_in x.2.1 ((hU _).2 ⟨pow_mem om _, by rw [Subgroup.coe_pow, additiveMap_pow hχ om, nsmul_eq_mul, ZMod.natCast_self, zero_mul]⟩))
  have pr : ∀ x : s5D U q, ∃ k, q ^ k • x = 0 := fun x => x.2.2.imp fun _ => Subtype.ext
  have cnt := ncard_torsion_ker_cyclotomic_eq_pow_totient (ρ o) hq nd N1 (ncard_torsion_fixed_pow_eq_pow hχ le hU (levelsRanksParameters_holds p X p2 A).1 ek hq nd o1 hρ)
  choose sp h1 h2 using fun i x => (s4 i x).1
  have ad : ∀ i x y, sp i (x + y) = sp i x + sp i y := fun i x y => (h2 i _ _ (((s4 i x).2 _ (h1 i x)).1 _ _ y.2 (h1 i y))).symm
  obtain ⟨s, hs⟩ : ∃ s : s5D U q →+ Fin k → ℤ → DivisorClassGroup₂ p, ∀ x i a, s x i a = sp i (ρ (o ^ a) x) :=
    ⟨.mk' (fun x i a => sp i (ρ (o ^ a) x)) fun x y => funext fun i => funext fun a => (congrArg (sp i) (map_add _ x y)).trans (ad i _ _), fun _ _ _ => rfl⟩
  obtain ⟨τ, mv, -⟩ := (a0_holds p p2).1 1 1 0 (by simp)
  replace mv : InducesDivisorClassMap (fun x => (x.1, x.2 + 1)) τ := by simpa using mv
  obtain ⟨tp, c, an⟩ := a3_of a0_holds a2_holds p p2 q hq (fun e => nd (e ▸ dvd_mul_left _ _)) τ mv
  have ac := fun i => s5_ac hχ (vx i).1 (pow_mem om n) (by rw [additiveMap_pow hχ om, smul_smul, mul_comm p, nsmul_eq_mul, ZMod.natCast_self, zero_mul]) (by
    rw [additiveMap_pow hχ om, o1, nsmul_one, ne_eq, ZMod.natCast_eq_zero_iff]
    exact Nat.not_dvd_of_pos_of_lt n0.bot_lt (lt_mul_of_one_lt_right n0.bot_lt pp.one_lt))
  choose ig j j1 j2 using ac
  choose h p1 p3 using fun i => (f4_holds p q n (j i) _ τ c pp hq nd (j1 i) tp an).1
  have ti : ∀ i, Function.Injective (τ ^ j i :) := fun i => ((Module.End.isUnit_iff _).1 ((IsUnit.of_pow_eq_one tp pp.ne_zero).pow _)).1
  have pe : ∀ x i a, s x i (a + n) = (τ ^ j i) (s x i a) := fun x i a => by
    rw [hs, hs, add_comm, zpow_add, zpow_natCast, map_mul, Module.End.mul_apply]
    refine (h2 i _ _ ?_).symm
    rw [hρ]
    exact ((s4 i _).2 _ (h1 i _)).2 _ _ τ (ig i) (j2 i) mv
  have sq : ∀ (x : s5D U q) i (a : ℕ) c, IsReducedClassOfCharacter U (v i) r ξ (cj RatModInt₂ (o.1 ^ a) x.1) c → s x i a = c := fun x i a c e => by
    rw [hs, zpow_natCast]
    refine (h2 i _ _ ?_).symm
    rw [hρ]
    exact e
  have si : ∀ i x, s (ρ o x) i = LinearMap.funLeft ℤ (DivisorClassGroup₂ p) (· + (1 : ℤ)) (s x i) := fun i x => funext fun a => by
    rw [LinearMap.funLeft_apply, hs, hs, zpow_add_one, map_mul, Module.End.mul_apply]
  refine le_of_ncard_cyclotomic_torsion_eq hq nd on pr s si h p3 (fun t t1 t2 => ?_) cnt
  obtain ⟨y, y1, y2⟩ := s3 (fun i a => t i a.1) 1 rd xi (funext fun i => funext fun a => by rw [pow_one]; exact congrFun (congrFun t1 i) a.1)
  refine ⟨⟨y, y1⟩, funext fun i => s5_per n0 (ti i) (pe _ i) (fun a => ?_) fun a => sq _ i a _ (y2 i a)⟩
  obtain ⟨f, e⟩ := t2 i
  rw [e]
  exact s5_sh (p1 i) f a
variable {p : ℕ} [hp : Fact p.Prime] {X : ClosedCurveField p} {A : CurveWithCusps X} {e : X.Au → ℤ_[p]} {k r c : ℕ} {d : Fin k → SheetWithZero 2 X}
theorem card_simple_zeros_le_rank_of_surjective (p2 : p ≠ 2) (z : IsZeroFamilyOffCusps A e d) (he : A.IsPadicClass p e) (se : e.Surjective) (ev : A.RankCuspCondition r c) : k ≤ r := by
  obtain ⟨η, zs⟩ := (kummerExponentsExist_holds p p2 2).1
  have hf : A.IsPadicClass 2 0 := l2_h0 (pure_le_nhds 0)
  choose w hw using fun i => IsAlgClosed.exists_pow_nat_eq (ser (CurvesOverTowers.th (CurvesOverTowers.th (d i).φ)) (d i).z) two_pos
  choose O hO using fun i => vertexAtZero_holds p X p2 A 2 η e 0 (d i) p2.symm zs ((z i).1.1 η zs) (w i) (hw i)
  obtain ⟨m, a⟩ := (eventually_all.2 fun i => hO i 0).exists
  obtain ⟨γ, hγ⟩ := exists_ringHom_prod_zmod_chineseRemainder (l := 2) p2.symm 0 (m + 1) (2 ^ 0 * p ^ m * p) (by rw [pow_succ, mul_assoc])
  have M0 : 2 ^ 0 * p ^ m * p ≠ 0 := mul_ne_zero (mul_ne_zero (pow_ne_zero _ two_ne_zero) (pow_ne_zero _ hp.out.ne_zero)) hp.out.ne_zero
  choose v v1 v2 _ using fun i => a i (fun s => γ (e s, (0 : X.Au → ℤ_[2]) s)) fun s _ t => by rw [← hγ, ← map_intCast γ t]; rfl
  have x := Hm_pair_congruence_class he hf γ hγ
  generalize (0 : X.Au → ℤ_[2]) = f at *
  obtain ⟨o, b⟩ := se 1
  have om : o ∈ A.J := by_contra fun n => one_ne_zero (b.symm.trans (he.2.1 o n))
  obtain ⟨K, k1, k2⟩ := x.2.2 {0} rfl
  have x1 : γ (e 1, f 1) = 0 := k2 1 (one_mem _)
  let K₀ : Subgroup X.Au :=
    { carrier := {s | s ∈ A.J ∧ γ (e s, f s) = 0}
      mul_mem' := fun a b => ⟨mul_mem a.1 b.1, (x.1 _ a.1 _ b.1).trans (by simp only [a.2, b.2, add_zero])⟩
      one_mem' := ⟨one_mem _, x1⟩
      inv_mem' := fun a => ⟨inv_mem a.1, by simpa only [a.2, add_zero, inv_mul_cancel, x1] using (x.1 _ (inv_mem a.1) _ a.1).symm⟩ }
  obtain ⟨U, u1, u2⟩ := (levelsRanksParameters_holds p X p2 A).1 K₀ (l1_up k1 (fun s a => ⟨k1.1 a, k2 s a⟩) fun s a => a.1)
  obtain ⟨q, q1, q2⟩ := Nat.exists_infinite_primes (2 ^ 0 * p ^ m * p + 1)
  exact card_vertices_le_rank p X p2 A U q _ _ o k v q2 (Nat.not_dvd_of_pos_of_lt (Nat.pos_of_ne_zero M0) q1) x u1 (fun s => u2 ▸ Iff.rfl) om
    (((hγ _ _ 1 1).2 ⟨by simp [b], by simp⟩).trans (map_one γ)) (fun i => ⟨v1 i, fun j s m W a b => (z i).2 j s m W (v2 i a) (v2 j b)⟩) r c ev
theorem card_simple_zeros_le_rank (p2 : p ≠ 2) (z : IsZeroFamilyOffCusps A e d) (ev : A.RankCuspCondition r c) : k ≤ r := by
  rcases eq_or_ne k 0 with rfl | k0
  · exact Nat.zero_le r
  obtain ⟨a, b⟩ := localExpansionLemma_holds p X p2 A e k d A z (curveWithCusps_le_refl A)
  obtain ⟨j, f, u, v, w⟩ := a k0
  obtain ⟨d₁, z₁, -⟩ := b j f u w
  simpa using card_simple_zeros_le_rank_of_surjective p2 z₁ u v ev
end ProPGrothendieck.CurvesOverTowers
