import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CurvesOverTowers.ArtinSchreierCurves.PointReduction
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CurvesOverTowers.ArtinSchreierCurves.TorsionClassRank

noncomputable section
namespace ProPGrothendieck.CurvesOverTowers.N
open Filter Polynomial ProPGrothendieck.SenTheoryCharts ProPGrothendieck.PadicSimpsonCocycles AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal
open scoped Topology Pointwise
theorem nu_ker {D T T' : Type} [AddCommGroup D] [AddCommGroup T] {q N k : ℕ} {O : Module.End ℤ D} (hq : q.Prime) (nd : ¬ q ∣ N) (on : O ^ N = 1) (pr : ∀ x : D, ∃ k, q ^ k • x = 0) (dv : ∀ x : D, ∃ y, q • y = x) {σ : Module.End ℤ T} (s : D →+ T) (si : ∀ x, s (O x) = σ (s x))
    (kl : ∀ x, aeval σ (cyclotomic N ℤ) (s x) = 0) (π : T → T') (C : Set T') (su : ∀ c ∈ C, ∃ y, q • s y = 0 ∧ π (s y) = c) (c : {x : D | q • x = 0 ∧ aeval O (cyclotomic N ℤ) x = 0}.ncard = q ^ (k * N.totient)) (l : C.Finite → q ^ (k * N.totient) ≤ C.ncard) :
    {x : D | aeval O (cyclotomic N ℤ) x = 0 ∧ s x = 0}.Finite := by
  have := Fact.mk hq
  let F := (aeval O (cyclotomic N ℤ)).toAddMonoidHom.ker
  have c' : {x : F | q • x = 0}.ncard = q ^ (k * N.totient) := by
    rw [← c, ← Set.ncard_image_of_injective _ Subtype.val_injective]
    exact congrArg _ (Set.ext fun x => ⟨fun ⟨y, a, b⟩ => b ▸ ⟨congrArg Subtype.val a, y.2⟩, fun o => ⟨⟨x, o.2⟩, Subtype.ext o.1, rfl⟩⟩)
  have fi := Set.finite_of_ncard_ne_zero (c' ▸ (pow_pos hq.pos _).ne')
  have pr' : ∀ x : F, ∃ k, q ^ k • x = 0 := fun x => (pr x.1).imp fun _ => Subtype.ext
  have fr : Finite {t ∈ (s.comp F.subtype).range | q • t = 0} := s5_fin _ fi pr'
  have : Set.Finite ((s.comp F.subtype).ker : Set F) := f2_holds q F _ (s.comp F.subtype) hq ⟨fun x => let ⟨y, a, b⟩ := exists_nsmul_eq_of_aeval_cyclotomic_eq_zero hq nd on pr dv x.1 x.2; ⟨⟨y, a⟩, Subtype.ext b⟩, fi⟩ pr' (by
    have t : C ⊆ π '' {t ∈ (s.comp F.subtype).range | q • t = 0} := fun c m => by
      obtain ⟨y, a, e⟩ := su c m
      obtain ⟨e', he⟩ := s5_e hq nd 1
      exact ⟨_, ⟨⟨⟨_, (he D O y).1 on⟩, (s5_int s si e' y).trans ((he T σ _).2 (by rwa [pow_one]) (kl y))⟩, a⟩, e⟩
    exact c'.trans_le ((l ((Set.toFinite _).subset t)).trans ((Set.ncard_le_ncard t).trans Set.ncard_image_le)))
  exact (this.image Subtype.val).subset fun x o => ⟨⟨x, o.1⟩, o.2, rfl⟩
theorem s5_ac {p N ν : ℕ} [Fact p.Prime] {X : ClosedCurveField p} {A : CurveWithCusps X} {s : X.Au} {χ : X.Au → ZMod N} (hχ : A.IsHomExtendedByZero (pure 0) χ) {v : SheetVertexData X} (vx : IsArtinSchreierVertexOfOrder A ν v χ) (m : s ∈ A.J) (e : p • χ s = 0) (n : χ s ≠ 0) : IsInertiaFixingCharacter A χ s ∧ ∃ j, ¬ p ∣ j ∧ v.ShiftsReductionBy s j := by
  have st : ∀ s ∈ A.J, p • χ s = 0 → ∀ W ∈ v.P, s • W ∈ v.P := fun s m e W w => ⟨smul_mem_PP_of_mem_Fx_insert_Cs (mem_Fx_insert_Cs_iff.2 ⟨mem_Fx_iff_forall_apply_eq.1 (vx.2.1 m) _ rfl, s5_cs m⟩) w.1, by
    rw [s5_ev m (vx.2.2.1.2.2.1 s ⟨m, e⟩)]; exact w.2⟩
  obtain ⟨j, j1, j2⟩ := (vx.2.2.2.2.2 s m e).2 n
  refine ⟨⟨⟨fun t => (A.J.mul_mem_cancel_right (inv_mem m)).trans (A.J.mul_mem_cancel_left m), fun V => ⟨fun o => by simpa using (A.st _ o).2 _ (inv_mem m), fun o => (A.st _ o).2 _ m⟩⟩, ?_, s5_in hχ m⟩,
    j, j1, Set.ext fun W => ⟨?_, fun w => ⟨_, st s⁻¹ (inv_mem m) (by rw [← zpow_neg_one, additiveMap_zpow hχ m, smul_comm, e, smul_zero]) W w, smul_inv_smul s W⟩⟩, fun W w => ⟨?_, j2 W w⟩⟩
  · rw [res_eq_one_iff_fixes_Cs.2 (mem_Fx_iff_forall_apply_eq.2 (Set.forall_mem_range.2 (s5_cs m)))]
    exact one_mem _
  · rintro ⟨W, w, rfl⟩
    exact st s m e W w
  · rw [SheetVertexData.S, SheetVertexData.S, s5_ev m (mem_Fx_iff_forall_apply_eq.1 (vx.2.1 m) _ rfl), sub_self, norm_zero]
    exact one_pos
theorem finite_faithfulTorsionCharacters_trivial_class : ForallArtinSchreierVertexData fun p _ _ A U q n _ o _ v κ => ∀ m, n = p ^ m → A.C = ∅ → (∀ i, {c : ArtinSchreierClassGroup (κ i) | q • c = 0}.Finite → q ^ ((p - 1) * ((κ i).ν - 1)) ≤ {c : ArtinSchreierClassGroup (κ i) | q • c = 0}.ncard) → ∀ r (ξ : AddChar RatModInt₂ (Qb p)) c, IsResidueReductionMap p r → Function.Injective ξ → A.RankCuspCondition (∑ i, ((κ i).ν - 1)) c →
    (∀ h, IsFaithfulTorsionCharacter U q (n * p) o h → ∃ h', IsFaithfulTorsionCharacter U q (n * p) o h' ∧ q • h' = h) ∧ {h | IsFaithfulTorsionCharacter U q (n * p) o h ∧ ∀ i (a : ℕ), IsReducedArtinSchreierClass U (v i) r ξ (cj RatModInt₂ (o ^ a) h) (0 : ArtinSchreierClassGroup (κ i))}.Finite := by
  intro p hp X p2 A U q n χ o k v κ hq nd hχ le hU om o1 vx m nm ne rk r ξ c₀ rd xi ek
  replace s3 := u3_of p X p2 A U q n χ o k v κ hq nd hχ le hU om o1 vx ne r ξ
  replace s4 := fun i (x : s5D U q) => sheetPlaces_property_holds p X p2 A U q n χ o k v κ hq nd hχ le hU om o1 vx r ξ i x.1 rd xi x.2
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
  have ae : ∀ x : s5D U q, aeval (ρ o) (cyclotomic (n * p) ℤ) x = 0 ↔ aeval (cj RatModInt₂ o.1) (cyclotomic (n * p) ℤ) x.1 = 0 := fun x =>
    Subtype.ext_iff.trans (iff_of_eq (congrArg (· = 0) (s5_int (s5D U q).subtype.toAddMonoidHom (hρ o) _ x)))
  have dv := s5_div hq.pos (ncard_torsion_eq_pow le ek hq) pr
  refine ⟨fun h a => ?_, ?_⟩
  · obtain ⟨y, b, c⟩ := exists_nsmul_eq_of_aeval_cyclotomic_eq_zero hq nd on pr dv ⟨h, a.1⟩ ((ae _).2 a.2)
    exact ⟨y.1, ⟨y.2, (ae y).1 b⟩, congrArg Subtype.val c⟩
  have cnt := ncard_torsion_ker_cyclotomic_eq_pow_totient (ρ o) hq nd N1 (ncard_torsion_fixed_pow_eq_pow hχ le hU (levelsRanksParameters_holds p X p2 A).1 ek hq nd o1 hρ)
  choose sp h1 h2 using fun i x => (s4 i x).1
  have ad : ∀ i x y, sp i (x + y) = sp i x + sp i y := fun i x y => (h2 i _ _ (((s4 i x).2 _ (h1 i x)).1 _ _ y.2 (h1 i y))).symm
  obtain ⟨s, hs⟩ : ∃ s : s5D U q →+ ∀ i, ℤ → ArtinSchreierClassGroup (κ i), ∀ x i a, s x i a = sp i (ρ (o ^ a) x) :=
    ⟨.mk' (fun x i a => sp i (ρ (o ^ a) x)) fun x y => funext fun i => funext fun a => (congrArg (sp i) (map_add _ x y)).trans (ad i _ _), fun _ _ _ => rfl⟩
  choose τ mv _ using fun i => a0_mv (κ i) 1 0
  simp only [pow_zero, pow_one, Nat.cast_one] at mv
  have ac := fun i => s5_ac hχ (vx i).1 (pow_mem om n) (by rw [additiveMap_pow hχ om, smul_smul, mul_comm p, nsmul_eq_mul, ZMod.natCast_self, zero_mul]) (by
    rw [additiveMap_pow hχ om, o1, nsmul_one, ne_eq, ZMod.natCast_eq_zero_iff]
    exact Nat.not_dvd_of_pos_of_lt n0.bot_lt (lt_mul_of_one_lt_right n0.bot_lt pp.one_lt))
  choose ig j j1 j2 using ac
  have ti : ∀ i, Function.Injective (τ i ^ j i :) := fun i => ((Module.End.isUnit_iff _).1 ((IsUnit.of_pow_eq_one (a3_tau (mv i)).2.2 pp.ne_zero).pow _)).1
  have pe : ∀ x i a, s x i (a + n) = (τ i ^ j i) (s x i a) := fun x i a => by
    rw [hs, hs, add_comm, zpow_add, zpow_natCast, map_mul, Module.End.mul_apply]
    refine (h2 i _ _ ?_).symm
    rw [hρ]
    exact ((s4 i _).2 _ (h1 i _)).2 _ _ _ (ig i) (j2 i) (mv i)
  have sq : ∀ (x : s5D U q) i (a : ℕ) c, IsReducedArtinSchreierClass U (v i) r ξ (cj RatModInt₂ (o.1 ^ a) x.1) c → s x i a = c := fun x i a c e => by
    rw [hs, zpow_natCast]
    refine (h2 i _ _ ?_).symm
    rw [hρ]
    exact e
  let σ : Module.End ℤ (∀ i, ℤ → ArtinSchreierClassGroup (κ i)) := ⟨⟨fun t i a => t i (a + 1), fun _ _ => rfl⟩, fun _ _ => rfl⟩
  have sp : ∀ (l : ℕ) t i a, (σ ^ l) t i a = t i (a + l) := fun l => l.rec (by simp) fun l ih t i a => by rw [pow_succ, Module.End.mul_apply, ih, Nat.cast_succ, ← add_assoc]; rfl
  refine ((nu_ker hq nd on pr dv s (σ := σ) (fun x => funext₂ fun i a => by rw [hs, ← Module.End.mul_apply, ← map_mul, ← zpow_add_one, ← hs]; rfl) (fun x => funext₂ fun i a => ?_) (fun t i (a : Fin n) => t i a.1) {c | q • c = 0} (fun c e => ?_) cnt fun f => ?_).image Subtype.val).subset
    fun x m => ⟨⟨x, m.1.1⟩, ⟨(ae _).2 m.1.2, funext fun i => s5_per n0 (ti i) (pe _ i) (fun _ => (map_zero _).symm) fun a => sq _ i a _ (m.2 i a)⟩, rfl⟩
  · have z := Complex.isPrimitiveRoot_exp p pp.ne_zero
    obtain ⟨g, e⟩ : cyclotomic p ℤ ∣ expand ℤ (j i) (cyclotomic p ℤ) := (cyclotomic_eq_minpoly z pp.pos).dvd.trans (minpoly.isIntegrallyClosed_dvd (z.isIntegral pp.pos) (by
      rw [expand_aeval, aeval_def, ← eval_map, map_cyclotomic]; exact (z.pow_of_coprime _ (pp.coprime_iff_not_dvd.2 (j1 i)).symm).isRoot_cyclotomic pp.pos))
    have : aeval (τ i) (expand ℤ (j i) (cyclotomic p ℤ)) = 0 := by rw [e, map_mul, (a3_tau (mv i)).2.1, zero_mul]
    rw [expand_aeval, cyclotomic_prime] at this
    have pl : ∀ l : ℕ, s x i (a + (n * l : ℕ)) = ((τ i ^ j i) ^ l) (s x i a) := fun l => l.rec (by simp) fun l ih => by rw [Nat.mul_succ, Nat.cast_add, ← add_assoc, pe, ih, pow_succ', Module.End.mul_apply]
    rw [show cyclotomic (n * p) ℤ = ∑ l ∈ Finset.range p, Polynomial.X ^ (n * l) by simp only [nm, ← pow_succ, cyclotomic_prime_pow_eq_geom_sum pp, pow_mul]]
    simpa only [map_sum, map_pow, aeval_X, LinearMap.sum_apply, Finset.sum_apply, sp, pl, Pi.zero_apply, LinearMap.zero_apply] using LinearMap.congr_fun this (s x i a)
  · obtain ⟨y, y1, y2⟩ := s3 c 1 rd xi (by rwa [pow_one])
    have k := fun i (a : Fin n) => sq ⟨y, y1⟩ i a _ (y2 i a)
    exact ⟨⟨y, y1⟩, (map_nsmul s ..).symm.trans (funext fun i => s5_per n0 (ti i) (pe _ i) (fun _ => (map_zero _).symm) fun a => by rw [map_nsmul]; exact (congrArg (q • ·) (k i a)).trans (congrFun (congrFun e i) a)), funext₂ k⟩
  classical
  have := fun i => rk i ((f.preimage (f := fun c : ArtinSchreierClassGroup (κ i) => (Pi.single i fun _ => c : ∀ i, Fin n → ArtinSchreierClassGroup (κ i))) fun a _ b _ e => congrFun (Pi.single_injective i e) ⟨0, n0.bot_lt⟩).subset fun c e => (Pi.single_smul (f := fun i => Fin n → ArtinSchreierClassGroup (κ i)) i q fun _ => c).symm.trans (Pi.single_eq_zero_iff.2 (_root_.funext fun _ => e)))
  rw [show {c : ∀ i, Fin n → ArtinSchreierClassGroup (κ i) | q • c = 0}.ncard = Nat.card (∀ i, Fin n → {c : ArtinSchreierClassGroup (κ i) | q • c = 0}) from Nat.card_congr ⟨fun c i a => ⟨_, congrFun (congrFun c.2 i) a⟩, fun c => ⟨fun i a => c i a, funext₂ fun i a => (c i a).2⟩, fun _ => rfl, fun _ => rfl⟩,
    Nat.card_pi, Finset.sum_mul, ← Finset.prod_pow_eq_pow_sum]
  refine Finset.prod_le_prod' fun i _ => ?_
  rw [Nat.card_pi, Finset.prod_const, Finset.card_univ, Fintype.card_fin, show ((κ i).ν - 1) * (n * p).totient = (p - 1) * ((κ i).ν - 1) * n by rw [nm, ← pow_succ, Nat.totient_prime_pow_succ pp]; ring, pow_mul]
  exact Nat.pow_le_pow_left (this i) n
theorem upperHalfVerticesAnyOrder_holds : UpperHalfVerticesAnyOrder := by
  intro p pp hp
  choose! t t0 ht using fun (μ : ℕ) (h : μ ≠ 0 ∧ μ + 1 < p) => nr_rk ⟨μ + 1, by omega, Nat.not_dvd_of_pos_of_lt μ.succ_pos h.2⟩
  obtain ⟨q, lq, c2⟩ := Nat.exists_infinite_primes (p + 1 + ∑ μ ∈ Finset.range p, (t μ).natAbs)
  refine ⟨q, c2, by omega, fun X A U n m χ o k v μ c₀ ne nm a l kk mo c4 c6 eu g u i hu => ?_⟩
  have c3 : ¬ q ∣ n * p := fun d => by have := Nat.le_of_dvd pp.1.pos (c2.dvd_of_dvd_pow (pow_succ p m ▸ nm ▸ d)); omega
  let κ : Fin k → ArtinSchreierExponent₂ p := fun i => ⟨μ i + 1, by have := (c6 i).1; omega, Nat.not_dvd_of_pos_of_lt (μ i).succ_pos (c6 i).2.1⟩
  have c5 := fun i => (c6 i).2.2
  have rk := fun i => ht (μ i) ⟨(c6 i).1, (c6 i).2.1⟩ q c2 fun d => by
    have := Nat.le_of_dvd (Int.natAbs_pos.2 (t0 _ ⟨(c6 i).1, (c6 i).2.1⟩)) (Int.natCast_dvd.1 d)
    have := Finset.single_le_sum (f := fun μ => (t μ).natAbs) (fun _ _ => zero_le) (Finset.mem_range.2 (c6 i).2.1.le)
    omega
  obtain ⟨r, hr⟩ := (wildInertiaAndTameGroup_holds p hp 1).2.2.1
  obtain ⟨ξ, hξ⟩ := mu_xi (Qb p)
  choose τ hτ _ using fun i => a0_mv (κ i) 1 0
  simp only [pow_zero, pow_one, Nat.cast_one] at hτ
  have s4 := fun j h => sheetPlaces_property_holds p X hp A U q n χ o k v κ c2 c3 a l kk mo c4 c5 r ξ j h hr hξ
  obtain ⟨dv, fi⟩ := finite_faithfulTorsionCharacters_trivial_class p X hp A U q n χ o k v κ c2 c3 a l kk mo c4 c5 m nm ne rk r ξ c₀ hr hξ eu
  have L := fun h => mu_list (q := q) (h := h) a l kk i (List.ofFn u) (by simpa [List.mem_ofFn] using fun j => (hu j).1)
  rw [List.map_ofFn] at L
  unfold KillsFaithfulPart
  set P := (List.ofFn fun j => cj RatModInt₂ g - cj RatModInt₂ (u j)).prod
  replace L : ∀ h, IsPrimaryTorsionCharacter U q h → IsPrimaryTorsionCharacter U q (P h) ∧ (∀ x ∈ A.J, cj RatModInt₂ x (P h) = P (cj RatModInt₂ x h)) ∧ ∀ w ∈ List.ofFn u, ∃ y, IsPrimaryTorsionCharacter U q y ∧ P h = cj RatModInt₂ g y - cj RatModInt₂ w y := L
  have ae {h} (d : IsPrimaryTorsionCharacter U q h) (f : ℤ[X]) : aeval (cj RatModInt₂ o) f (P h) = P (aeval (cj RatModInt₂ o) f h) := by
    induction f using Polynomial.induction_on' with
    | add f f' x y => simp only [map_add, LinearMap.add_apply, x, y]
    | monomial e z => simp only [aeval_monomial, mu_pow, Module.End.mul_apply, Module.algebraMap_end_apply, map_zsmul, (L h d).2.1 _ (pow_mem mo e)]
  have key {h} (d : IsFaithfulTorsionCharacter U q (n * p) o h) : IsFaithfulTorsionCharacter U q (n * p) o (P h) ∧ ∀ j (e : ℕ), IsReducedArtinSchreierClass U (v j) r ξ (cj RatModInt₂ (o ^ e) (P h)) (0 : ArtinSchreierClassGroup (κ j)) := by
    refine ⟨⟨(L h d.1).1, by rw [ae d.1, d.2, map_zero]⟩, fun j e => ?_⟩
    have d' := isPrimaryTorsionCharacter_conjAction d.1 (normalizes_kernel_level_of_isInertiaFixingCharacter l kk (isInertiaFixingCharacter_of_mem_group a (pow_mem mo e)))
    obtain ⟨y, dy, ey⟩ := (L _ d').2.2 (u j) (List.mem_ofFn.2 ⟨j, rfl⟩)
    have ig := Ig_mul_of_Ig (isInertiaFixingCharacter_of_mem_group a (inv_mem (hu j).1)) i
    have du := isPrimaryTorsionCharacter_conjAction dy (normalizes_kernel_level_of_isInertiaFixingCharacter l kk (isInertiaFixingCharacter_of_mem_group a (hu j).1))
    have dg := isPrimaryTorsionCharacter_conjAction dy (normalizes_kernel_level_of_isInertiaFixingCharacter l kk i)
    obtain ⟨⟨c, hc, -⟩, t⟩ := s4 j _ du
    have t2 := (t c hc).2 _ 0 _ ig (hu j).2 (hτ j)
    rw [mu_cm a kk ig (hu j).1 dy, ← mu_mul, mul_inv_cancel_left, pow_zero, Module.End.one_apply] at t2
    obtain ⟨⟨c0, h0, -⟩, t0⟩ := s4 j _ (mu_sub dg du)
    have t3 := (t0 c0 h0).1 _ _ du hc
    rw [sub_add_cancel] at t3
    have : c0 = 0 := by simpa using (s4 j _ dg).1.unique t3 t2
    rwa [(L h d.1).2.1 _ (pow_mem mo e), ey, ← this]
  have dk (e : ℕ) : ∀ h, IsFaithfulTorsionCharacter U q (n * p) o h → ∃ y, IsFaithfulTorsionCharacter U q (n * p) o y ∧ q ^ e • y = h := by
    induction e with
    | zero => exact fun h d => ⟨h, d, by simp⟩
    | succ e ih =>
      intro h d
      obtain ⟨y, dy, rfl⟩ := ih h d
      obtain ⟨z, dz, rfl⟩ := dv y dy
      exact ⟨z, dz, by rw [pow_succ, mul_smul]⟩
  have ev := (eventually_all_finite (l := atTop) fi (p := fun x (e : ℕ) => q ^ e • x = 0)).2 fun x m => by
    obtain ⟨e, he⟩ := m.1.1.2
    filter_upwards [eventually_ge_atTop e] with b hb
    obtain ⟨b, rfl⟩ := Nat.exists_eq_add_of_le' hb
    rw [pow_add, mul_smul, he, smul_zero]
  obtain ⟨e, he⟩ := ev.exists
  intro h d
  obtain ⟨y, dy, rfl⟩ := dk e h d
  rw [map_nsmul]
  exact he _ (key dy)
end ProPGrothendieck.CurvesOverTowers.N
