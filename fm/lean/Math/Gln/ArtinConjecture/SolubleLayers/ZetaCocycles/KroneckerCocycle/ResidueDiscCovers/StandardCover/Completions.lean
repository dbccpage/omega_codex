import Gln.ArtinConjecture.SolubleLayers.ZetaCocycles.KroneckerCocycle.ResidueDiscCovers.StandardCover.Defs
import Gln.ArtinConjecture.SolubleLayers.ZetaCocycles.KroneckerCocycle.KatzMeasures.OrdinaryPlaces
import Gln.ArtinConjecture.SolubleLayers.ZetaCocycles.KroneckerCocycle.HahnBanachIngleton
import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.Zeta.FlippedTypes.LubinTateCovers.UnramifiedClosure
import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.ExplicitReciprocity.LocalFields.Main
noncomputable section
open Matrix NumberField Filter Topology Function
namespace ArtinSoluble.Z.K.ResidueDiscCover.StandardCover.AdeleSplitting
open C.Rec (Emb Unif)
open Ad (ev val)
variable {k : Type} [Field k] [NumberField k] {p : ℕ} [hp : Fact p.Prime] {ι : ℂ →+* ℂ_[p]} {n J : Type} [Fintype n] [Fintype J]
open C.Rec.LF C.Zeta.Flip.LubinTateCoverComparison.Fld

theorem emb_alg (σ : k →+* ℂ) (a : k) : padicEmb ι σ (algebraMap k _ a) = ι (σ a) := by
  obtain ⟨w, h, -⟩ := existsUnique_induces ι σ
  obtain ⟨e, -, he, -, eq⟩ := padicEmb_spec h
  exact (eq _).trans (he a)

open Classical in
theorem emb_idem {σ : k →+* ℂ} {w} (h : Induces ι σ w) (S) : padicEmb ι σ (idem S) = if w ∈ S then 1 else 0 := by
  obtain ⟨e, -, -, -, eq⟩ := padicEmb_spec h
  exact (eq _).trans ((congrArg e Ad.ev_idem).trans (by simp))

section
variable (F : Fld k ι) {x y : Af k}

theorem induces (τ) : Induces ι (F.σ τ) F.w := (F.induces _).2 ⟨τ, rfl⟩

theorem norm_le : ‖F.j x‖ ≤ ‖F.j y‖ ↔ val F.w x ≤ val F.w y := by
  obtain ⟨τ⟩ := nonempty_emb p F.K
  obtain ⟨e, -, -, le, eq⟩ := padicEmb_spec (induces F τ)
  rw [← norm_emb τ, ← norm_emb τ, F.eq, F.eq, eq, eq]; exact le _ _

theorem le_one : ‖F.j x‖ ≤ 1 ↔ val F.w x ≤ 1 := by simpa only [map_one, norm_one] using norm_le F (x := x) (y := 1)
theorem lt_one : ‖F.j x‖ < 1 ↔ val F.w x < 1 := by simpa only [map_one, norm_one, not_le] using (norm_le F (y := x) (x := 1)).not

theorem j_zero (h : ev F.w x = 0) : F.j x = 0 := by
  simpa only [map_zero, norm_zero, norm_le_zero_iff] using (norm_le F (x := x) (y := 0)).2 (by simp [Ad.val_eq, h])

theorem continuous_j : Continuous F.j := (nonempty_emb p F.K).elim fun τ =>
  (closedEmb τ).continuous_iff.2 ((Ad.continuous_padicEmb _ _).congr fun x => (F.eq τ x).symm)

theorem σ_inj : Injective F.σ := fun a b e => AlgHom.ext (F.onto.forall.2 fun x => by rw [F.eq, F.eq, e])

open Classical in
theorem j_idem (S) : F.j (idem S) = if F.w ∈ S then 1 else 0 := (nonempty_emb p F.K).elim fun τ =>
  (closedEmb τ).injective (by rw [F.eq, emb_idem (induces F τ)]; simp)

theorem near (y : F.K) {ε : ℝ} (h : 0 < ε) : ∃ a : k, ‖y - F.j (algebraMap k _ a)‖ < ε := by
  simpa only [dist_eq_norm, Function.comp] using (F.onto.denseRange.comp denseRange_algebraMap (continuous_j F)).exists_dist_lt y h

theorem absNorm (U : Unif p F.K) : F.w.asIdeal.absNorm = p ^ U.f := by
  have := ultra p F.K
  let r := (IsLocalRing.residue (O F.K)).comp (((F.j.comp (algebraMap k _)).comp (algebraMap (𝓞 k) k)).codRestrict (O F.K)
    fun a => mem_O.2 ((le_one F).2 (Ad.alg_mem a _)))
  have ker : RingHom.ker r = F.w.asIdeal := Ideal.ext fun a => (residue_eq_zero _).trans ((lt_one F (x := algebraMap k _ a)).trans
    (by rw [Ad.val_alg]; exact F.w.valuation_lt_one_iff_mem a))
  rw [← card_residue U, ← ker]
  refine Nat.card_congr (r.quotientKerEquivOfSurjective (IsLocalRing.residue_surjective.forall.2 fun y => ?_)).toEquiv
  obtain ⟨a, ha⟩ := near F y one_pos
  obtain ⟨b, hb⟩ := F.w.exists_valuation_sub_lt_of_integer ((Ad.val_alg a).ge.trans ((le_one F).1 (norm_le_of_near (mem_O.1 y.2) ha))) 1
  rw [← Ad.val_alg, Units.val_one, ← lt_one, map_sub, map_sub] at hb
  exact ⟨b, (residue_eq _ _).2 ((norm_sub_le_max _ _ _).trans_lt (max_lt hb (by rwa [norm_sub_rev])))⟩

theorem fourier_eq (z : P.Roots p) {m : ℕ} (hm : m ≠ 0) : C.Rec.fourier z (F.ball x m) =
    Set.indicator {y | ∀ a : F.K, ‖a‖ ≤ ‖(m : F.K)‖ → C.Rec.psi z (a * y) = 1}
      fun y => ι (FinitePlace.mk F.w (m : k) : ℝ) * C.Rec.psi z (-(F.j x * y)) := by
  obtain ⟨ϖ, h⟩ := F.w.valuation_exists_uniformizer k
  obtain ⟨U, e⟩ := exists_unif (p := p) (π := F.j (algebraMap k _ ϖ)) (by rw [lt_one, Ad.val_alg, h]; decide) (F.onto.forall.2 fun x => by
    rw [lt_one, norm_le, Ad.val_alg, h, ← WithZero.lt_mul_exp_iff_le WithZero.exp_ne_zero]; exact id)
  obtain ⟨j, hj⟩ : ∃ j : ℤ, F.w.valuation k m = .exp (-j) := ⟨-WithZero.log (F.w.valuation k m), by rw [neg_neg, WithZero.exp_log (by simpa)]⟩
  have : ‖(m : F.K)‖ = ‖U.π‖ ^ j := by
    rw [e, ← norm_zpow, ← RingHom.comp_apply, ← map_zpow₀, RingHom.comp_apply, ← map_natCast F.j, le_antisymm_iff, norm_le, norm_le,
      Ad.val_nat, Ad.val_alg, map_zpow₀, h, hj, ← WithZero.exp_zsmul]; simp
  have v : FinitePlace.mk F.w (m : k) = (F.w.asIdeal.absNorm : ℝ) ^ (-j) := by
    rw [FinitePlace.mk_apply, FinitePlace.norm_embedding', hj, WithZeroMulInt.toNNReal_neg_apply _ WithZero.exp_ne_zero]; rfl
  rw [Fld.ball, this, C.Rec.fourier_ball U, v, absNorm F U]
  simp only [Complex.ofReal_zpow, map_zpow₀, Complex.ofReal_natCast, map_natCast]; rw [Nat.cast_pow]
end

theorem isClosed_range {w : Pl k} (e : w.adicCompletion k →+* ℂ_[p]) (c : Continuous e) (le : ∀ x y, ‖e x‖ ≤ ‖e y‖ ↔ Valued.v x ≤ Valued.v y) :
    IsClosed (Set.range e) := isClosed_of_closure_subset fun y hy => by
  obtain ⟨x, hx⟩ := Metric.mem_closure_range_iff.1 hy 1 one_pos
  obtain ⟨z, h⟩ := closure_minimal (by
    rintro _ ⟨h, z, rfl⟩
    exact ⟨⟨z - x, ((le _ 1).1 (by simpa using (mem_ball_iff_norm.1 h).le)).trans (map_one _).le⟩, by simp⟩)
    (isCompact_range (f := fun z : (w.adicCompletionIntegers k : Set (w.adicCompletion k)) => e (z + x)) (by fun_prop)).isClosed
    (Metric.isOpen_ball.inter_closure ⟨hx, hy⟩)
  exact ⟨_, h⟩

theorem exists_inter {A : Type} [Field A] (e : A →+* ℂ_[p]) (cl : IsClosed (Set.range e)) (s : k →+* PadicAlgCl p)
    (d : ∀ x, e x ∈ closure (.range fun a => algebraMap _ ℂ_[p] (s a))) :
    ∃ (K : IntermediateField ℚ_[p] (PadicAlgCl p)) (_ : FiniteDimensional ℚ_[p] K) (j : A ≃+* K) (τ : Emb p K), ∀ x, τ (j x) = e x := by
  let i := IsScalarTower.toAlgHom ℚ_[p] (PadicAlgCl p) ℂ_[p]
  obtain ⟨K, hK⟩ : ∃ K : IntermediateField ℚ_[p] (PadicAlgCl p), ∀ x, x ∈ K ↔ i x ∈ Set.range e :=
    ⟨(e.fieldRange.comap i.toRingHom).toIntermediateField fun q => show i _ ∈ Set.range e by
      rw [i.commutes]
      exact (Padic.denseRange_ratCast p).induction_on q (cl.preimage (continuous_algebraMap _ _)) fun r => ⟨r, by simp⟩, fun _ => Iff.rfl⟩
  let b := Module.finBasis ℚ k
  let S := Submodule.span ℚ_[p] (.range fun i => s (b i))
  have : FiniteDimensional ℚ_[p] S := .span_of_finite _ (Set.finite_range _)
  have sub (x) : ∃ y ∈ S, i y = e x := closure_minimal (s := .range fun a => i (s a)) (t := S.map i.toLinearMap) (Set.range_subset_iff.2 fun a => ⟨s a, by
    rw [← b.sum_repr a, map_sum]
    exact S.sum_mem fun j _ => by rw [map_rat_smul]; exact S.smul_of_tower_mem _ (Submodule.subset_span ⟨j, rfl⟩), rfl⟩)
    (Submodule.closed_of_finiteDimensional _) (d x)
  obtain ⟨j, hj⟩ := exists_lift e (i.comp K.val).toRingHom fun x => let ⟨y, _, h⟩ := sub x; ⟨⟨y, (hK y).2 ⟨x, h.symm⟩⟩, h⟩
  refine ⟨K, Submodule.finiteDimensional_of_le (S₁ := K.toSubalgebra.toSubmodule) (S₂ := S) fun y h => ?_,
    .ofBijective j ⟨j.injective, fun y => ((hK y).1 y.2).imp fun x h => RingHom.injective _ ((hj x).trans h)⟩, _, hj⟩
  obtain ⟨x, h⟩ := (hK y).1 h; obtain ⟨z, m, q⟩ := sub x
  exact i.injective (q.trans h) ▸ m

theorem exists_emb {K : Type} [NormedField K] [NormedAlgebra ℚ_[p] K] (f : K →+* ℂ_[p]) (h : ∀ x y, ‖x‖ ≤ ‖y‖ → ‖f x‖ ≤ ‖f y‖) :
    ∃ τ : Emb p K, ∀ x, τ x = f x := by
  have c : Continuous f := continuous_of_tendsto_nhds_zero f (Metric.tendsto_nhds_nhds.2 fun ε pos => by
    obtain ⟨N, l⟩ := exists_pow_lt_of_lt_one pos (norm_p_lt p ℂ_[p])
    simp only [dist_zero_right]
    exact ⟨_, norm_pos_iff.2 (pow_ne_zero N (p_ne p K)), fun x k => (h _ _ k.le).trans_lt (by simpa)⟩)
  exact ⟨⟨f, RingHom.congr_fun (padic_ext (f.comp (algebraMap ℚ_[p] K)) _ (c.comp (continuous_algebraMap _ _)) (continuous_algebraMap _ _))⟩, fun _ => rfl⟩

theorem exists_fld (X : CMTypeData k p) {σ w} (h : Induces X.ι σ w) : ∃ F : Fld k X.ι, F.w = w := by
  obtain ⟨e, c, he, le, -⟩ := padicEmb_spec h
  obtain ⟨K, _, j, τ₀, hj⟩ := exists_inter e (isClosed_range e c le) (X.j.toRingHom.comp σ) fun x =>
    map_mem_closure c (w.denseRange_algebraMap k x) (by rintro _ ⟨a, rfl⟩; exact ⟨a, (he a).symm⟩)
  have cj : Continuous j := (closedEmb τ₀).continuous_iff.2 (c.congr fun x => (hj x).symm)
  have nj (x) : ‖j x‖ = ‖e x‖ := by rw [← hj, norm_emb]
  have (τ : Emb p K) : ∃ s : k →+* ℂ, ∀ a, X.ι (s a) = τ (j (algebraMap k _ a)) :=
    (((Fintype.bijective_iff_injective_and_card fun s : k →+* ℂ => X.ι.comp s).2 ⟨fun _ _ => (RingHom.cancel_left X.ι.injective).1,
      by rw [Embeddings.card, Embeddings.card]⟩).2 (τ.toRingHom.comp (j.toRingHom.comp (algebraMap k _)))).imp fun _ => RingHom.congr_fun
  choose s hs using this
  refine ⟨⟨w, K, j.toRingHom.comp (ev w), j.surjective.comp fun x => ?_, s, fun t => ⟨fun ht => ?_, ?_⟩, fun τ => congrFun
    (denseRange_algebraMap.equalizer ((closedEmb τ).continuous.comp (cj.comp (Ad.continuous_ev w))) (Ad.continuous_padicEmb _ _)
      (funext fun a => ((emb_alg _ a).trans (hs τ a)).symm))⟩, rfl⟩
  · classical
    exact ⟨⟨Pi.single w x, (eventually_cofinite_ne w).mono fun _ h => by rw [Pi.single_eq_of_ne h]; exact zero_mem _⟩,
      Pi.single_eq_same (M := fun w : Pl k => w.adicCompletion k) w x⟩
  · obtain ⟨e', -, he', le', -⟩ := padicEmb_spec ht
    obtain ⟨τ, q⟩ := exists_emb (e'.comp j.symm.toRingHom) (j.surjective.forall₂.2 fun x y => by rw [nj, nj, le, ← le']; simp)
    exact ⟨τ, RingHom.ext fun a => X.ι.injective (by rw [hs, q, ← he']; simp)⟩
  · rintro ⟨τ, rfl⟩ a; rw [hs, norm_emb, nj, he]; exact h a

variable (p) in
def away {A : Type} [CommRing A] (R : Subring A) : Subring A where
  carrier := {x | ∃ N : ℕ, p ^ N * x ∈ R}
  zero_mem' := by simp
  one_mem' := ⟨0, by simp⟩
  neg_mem' := by simp
  mul_mem' := fun ⟨M, a⟩ ⟨N, b⟩ => ⟨M + N, by convert mul_mem a b using 1; ring⟩
  add_mem' := fun ⟨M, a⟩ ⟨N, b⟩ => ⟨M + N, by convert add_mem (nsmul_mem a (p ^ N)) (nsmul_mem b (p ^ M)) using 1; simp; ring⟩

theorem eQ_one {r : ℚ} (h : r ∈ away p ⊥) : Ad.eQ r = 1 ↔ ‖(r : ℚ_[p])‖ ≤ 1 := by
  refine Ad.eQ_eq_one.trans ⟨by rintro ⟨a, rfl⟩; simpa using Padic.norm_int_le_one a, fun l => ?_⟩
  obtain ⟨N, m, e : (m : ℚ) = _⟩ := h
  obtain ⟨a, rfl⟩ := (Padic.norm_int_le_pow_iff_dvd (p := p) m N).1 (by
    rw [← Rat.cast_intCast, e, ← Padic.norm_p_pow]; push_cast; rw [norm_mul]; exact mul_le_of_le_one_right (norm_nonneg _) l)
  exact ⟨a, by simpa [hp.out.ne_zero] using e⟩

theorem exists_e (j : ℂ →+* PadicAlgCl p) : ∃ z : P.Roots p, ∀ x : ℚ_[p], ∀ r ∈ away p (⊥ : Subring ℚ), ‖x - r‖ ≤ 1 →
    z.e (.ofAdd x) = j (Ad.eQ r) := by
  let q := QuotientAddGroup.mk' (PadicInt.subring p).toAddSubgroup
  have hq (x y) : ‖x - y‖ ≤ 1 ↔ q x = q y := (QuotientAddGroup.eq_iff_sub_mem (N := (PadicInt.subring p).toAddSubgroup)).symm
  have p0 := hp.out.pos
  have (x : ℚ_[p]) : ∃ r ∈ away p (⊥ : Subring ℚ), q x = q r := by
    obtain ⟨N, l⟩ := pow_unbounded_of_one_lt ‖x‖ (Nat.one_lt_cast.2 hp.out.one_lt)
    have ne := pow_ne_zero N (p_ne p ℚ_[p])
    obtain ⟨m, h⟩ := PadicInt.denseRange_intCast.exists_dist_lt (⟨x * p ^ N, by simpa using mul_inv_le_one_of_le₀ l.le (by positivity)⟩ : ℤ_[p]) (norm_pos_iff.2 ne)
    refine ⟨m / p ^ N, ⟨N, m, (mul_div_cancel₀ _ (by positivity)).symm⟩, (hq _ _).1 ?_⟩
    push_cast; rw [sub_div' ne, norm_div]; exact div_le_one_of_le₀ ((dist_eq_norm _ _).ge.trans h.le) (norm_nonneg _)
  choose r m hr using this
  have key (x s) (h : s ∈ away p (⊥ : Subring ℚ)) (e : q x = q s) : Ad.eQ (r x) = Ad.eQ s := by
    rw [← sub_add_cancel (r x) s, AddChar.map_add_eq_mul, (eQ_one (sub_mem (m x) h)).2 (by rwa [Rat.cast_sub, hq, ← hr]), one_mul]
  have ker (x) : j (Ad.eQ (r x)) = 1 ↔ ‖x‖ ≤ 1 := by
    have h0 := fun x => hq x 0; simp only [sub_zero] at h0
    rw [map_eq_one_iff j j.injective, eQ_one (m x), h0, h0, ← hr]
  let e : AddChar ℚ_[p] (PadicAlgCl p) := ⟨fun x => j (Ad.eQ (r x)), by simp [ker], fun x y => by
    rw [key _ _ (add_mem (m x) (m y)) (by simp only [Rat.cast_add, map_add, ← hr]), AddChar.map_add_eq_mul, map_mul]⟩
  exact ⟨⟨⟨e.toMonoidHom.toHomUnits, continuous_of_tendsto_nhds_one e.toMonoidHom.toHomUnits (tendsto_nhds_of_eventually_eq
    (mem_of_superset (Metric.closedBall_mem_nhds (0 : ℚ_[p]) one_pos) fun x h => Units.ext ((ker x).2 (mem_closedBall_zero_iff.1 h))))⟩,
    fun x => Units.ext_iff.trans (ker x)⟩, fun x s h l => congrArg j (key x s h ((hq _ _).1 l))⟩

theorem exists_roots (X : CMTypeData k p) : ∃ z, IsRoots k X.ι z := by
  obtain ⟨z, hz⟩ := exists_e X.j.toRingHom
  refine ⟨z, fun F x => ?_⟩
  obtain ⟨a, ha⟩ := Ad.approx (idem {F.w} * x)
  rw [← sub_add_cancel (_ * x) (algebraMap k _ a), AddChar.map_add_eq_mul, Katz.psi_eq_one_of_integral ha, one_mul, Ad.psi_spec.2]
  refine congrArg (algebraMap (PadicAlgCl p) ℂ_[p]) (hz _ _ ?_ ?_)
  · obtain ⟨N, l⟩ := pow_unbounded_of_one_lt ‖F.j x‖ (Nat.one_lt_cast.2 hp.out.one_lt)
    have : idem {F.w} * (p ^ N * x) ∈ Ad.integralFiniteAdeles₈ k := Katz.idem_mul_mem.2 (by
      rintro _ rfl; rw [← le_one, map_mul, map_pow, map_natCast, norm_mul, norm_pow, C.Rec.LF.norm_p, inv_pow]
      exact inv_mul_le_one_of_le₀ l.le (by positivity))
    obtain ⟨b, e⟩ := Ad.of_alg_mem (x := p ^ N • a) (by convert sub_mem this (nsmul_mem ha (p ^ N)) using 1; simp; ring)
    exact ⟨N, _, (Algebra.coe_trace_int b).trans (by rw [e, map_nsmul]; simp)⟩
  rw [← norm_algebraMap' ℂ_[p], map_sub, trace_eq_sum_embeddings]
  refine le_of_eq_of_le (congrArg _ ?_) (IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (s := .univ) zero_le_one fun σ _ => Katz.norm_padicEmbHom_le_one X σ ha)
  simp only [map_sub, map_mul, Finset.sum_sub_distrib, Katz.padicEmbHom_algebraMap]
  simp only [← Katz.padicEmb_eq_padicEmbHom]
  refine congrArg₂ _ (Fintype.sum_of_injective _ (σ_inj F) _ _ (fun σ h => ?_) fun τ => by simp [emb_idem (induces F τ), F.eq]) ?_
  · obtain ⟨w, i, -⟩ := existsUnique_induces X.ι σ
    rw [emb_idem i, if_neg (by rintro rfl; exact h ((F.induces σ).1 i)), zero_mul]
  · rw [← map_sum, Fintype.sum_equiv (RingHom.equivRatAlgHom k ℂ) (fun σ => σ a) (fun σ => σ a) fun _ => rfl, ← trace_eq_sum_embeddings]; simp

theorem eq_witt_of_uniformiser_eq_prime {K : Type} [NormedField K] [NormedAlgebra ℚ_[p] K] [FiniteDimensional ℚ_[p] K] (U : Unif p K) (e : U.π = p) : C.Rec.CompletedUnramifiedIntegers p K = Witt p := by
  have cl : IsClosed (Witt p : Set ℂ_[p]) := Subring.isClosed_topologicalClosure _
  have root {x : ℂ_[p]} {f : ℕ} (pos : 0 < f) (h : x ^ p ^ f = x) : x ∈ Witt p := by
    rcases eq_or_ne x 0 with rfl | ne; · exact zero_mem _
    obtain ⟨m, q⟩ := Nat.exists_eq_add_one_of_ne_zero (pow_ne_zero f hp.out.ne_zero)
    exact subset_closure (Subring.subset_closure ⟨m, fun d => hp.out.not_dvd_one ((Nat.dvd_add_right d).1 (q ▸ dvd_pow_self p pos.ne')),
      by rwa [q, pow_succ, mul_eq_right₀ ne] at h⟩)
  have int (τ : Emb p K) (a) (h : ‖a‖ ≤ 1) : τ a ∈ Witt p := cl.closure_subset (Metric.mem_closure_iff.2 fun ε pos => by
    have (N : ℕ) : ∃ b, ‖b‖ ≤ 1 ∧ τ (a - U.π ^ N * b) ∈ Witt p := by
      induction N with
      | zero => exact ⟨a, by simpa⟩
      | succ N ih =>
        obtain ⟨b, l, m⟩ := ih; obtain ⟨t, ht, -⟩ := existsUnique_digit U l
        refine ⟨(b - t) / U.π, by rw [norm_div]; exact div_le_one_of_le₀ (U.max _ ht.2) (norm_nonneg _), ?_⟩
        convert add_mem m (nsmul_mem (root (x := τ t) (f_pos U) (by rw [← map_pow, ht.1])) (p ^ N)) using 1
        rw [pow_succ, mul_assoc, mul_div_cancel₀ _ U.ne]; simp [e]; ring
    obtain ⟨N, l⟩ := exists_pow_lt_of_lt_one pos U.lt; obtain ⟨b, k, m⟩ := this N
    exact ⟨_, m, by simpa [dist_eq_norm, norm_emb] using (mul_le_of_le_one_right (by positivity) k).trans_lt l⟩)
  refine le_antisymm (fun x h => closure_minimal ?_ cl
    ((IsUltrametricDist.isOpen_closedBall (0 : ℂ_[p]) one_ne_zero).inter_closure ⟨mem_closedBall_zero_iff.2 h.2, h.1⟩))
    (le_inf (closure_mono (Subring.closure_mono fun x ⟨m, d, h⟩ => .inr ⟨m.totient, Nat.totient_pos.2 (Nat.pos_of_ne_zero (by rintro rfl; simp at d)),
      (pow_eq_pow_of_modEq (Nat.ModEq.pow_totient (hp.out.coprime_iff_not_dvd.2 d)) h).trans (pow_one x)⟩)) fun x h => Witt.norm_le ⟨x, h⟩)
  rintro y ⟨l, m⟩
  obtain ⟨N, m⟩ : y ∈ away p (Witt p) := by
    refine Subring.closure_le.2 ?_ m
    rintro x (⟨τ, a, rfl⟩ | ⟨f, pos, h⟩)
    · obtain ⟨N, l⟩ := pow_unbounded_of_one_lt ‖a‖ (Nat.one_lt_cast.2 hp.out.one_lt)
      exact ⟨N, by simpa using int τ (p ^ N * a) (by simpa [C.Rec.LF.norm_p] using inv_mul_le_one_of_le₀ l.le (by positivity))⟩
    · exact ⟨0, by simpa using root pos h⟩
  obtain ⟨c, q⟩ := (Witt.dvd_iff (a := p ^ N) (b := ⟨_, m⟩)).2 ((norm_mul_le_of_le le_rfl (mem_closedBall_zero_iff.1 l)).trans (by simp))
  rw [mul_left_cancel₀ (b := y) (c := c.1) (pow_ne_zero N (p_ne p ℂ_[p])) (congrArg Subtype.val q :)]; exact c.2

theorem unr {X : CMTypeData k p} (F : Fld k X.ι) : (∃ U : Unif p F.K, U.π = p) ∧ C.Rec.rootDisc p F.K = 1 ∧ C.Rec.CompletedUnramifiedIntegers p F.K = Witt p := by
  obtain ⟨τ⟩ := nonempty_emb p F.K
  obtain ⟨U, e⟩ := exists_unif (p := p) (norm_p_lt p F.K) fun y => by
    rcases eq_or_ne y 0 with rfl | ne; · simp
    obtain ⟨a, h⟩ := near F y (norm_pos_iff.2 ne)
    rw [← norm_eq_of_near h, lt_one, ← map_natCast F.j, norm_le, Ad.val_nat, Ad.val_alg]
    exact val_le_p X.unr ((exists_induces _ _).1 ⟨_, induces F τ⟩)
  refine ⟨⟨U, e⟩, ?_, eq_witt_of_uniformiser_eq_prime U e⟩
  obtain ⟨z, hz⟩ := exists_roots X
  obtain ⟨m, h, ann⟩ := exists_ann z U
  obtain ⟨y, hy⟩ := F.onto (U.π ^ (-(m + 0 : ℤ)))
  have := Katz.norm_pe_le_one_of_psi_eq_one X (z := idem {F.w} * y) (F.σ τ) fun t ht => X.ι.injective (by
    rw [mul_assoc, ← hz, map_one, map_mul, mul_comm]
    exact (ann 0 _).2 (by rw [hy, norm_zpow]) _ ((le_one F).2 (ht _)))
  rw [← Katz.padicEmb_eq_padicEmbHom, ← F.eq, norm_emb, map_mul, j_idem, if_pos (Set.mem_singleton _), one_mul, hy, norm_zpow,
    zpow_le_one_iff_right_of_lt_one₀ (norm_pos_iff.2 U.ne) U.lt] at this
  rwa [show m = 0 by omega, pow_zero, mul_one, pow_eq_one_iff_of_nonneg rootDisc_pos.le two_ne_zero] at h

end ArtinSoluble.Z.K.ResidueDiscCover.StandardCover.AdeleSplitting
