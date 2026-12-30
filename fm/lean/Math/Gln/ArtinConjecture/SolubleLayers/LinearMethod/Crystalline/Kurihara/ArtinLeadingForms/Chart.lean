import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Crystalline.Kurihara.Chart
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Crystalline.WideLevels.AuxiliaryPrimes
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Crystalline.WideLevels.JetRepresentation
noncomputable section
namespace ArtinSoluble.L.Crys.Root.ArtinLeadingForms
open Lines Filter Topology
open Fix (Lev)
variable {p : ℕ} [Fact p.Prime] {C A n : Type} [NontriviallyNormedField C] [NormedAlgebra ℚ_[p] C] [NormedAlgebra (PadicAlgCl p) C]
  [NormedAlgebra ℂ_[p] C] [IsUltrametricDist C] [CompleteSpace C] [IsAlgClosed C] [NormedCommRing A] [NormedAlgebra C A] [IsJet C A]
  [NormedAlgebra (PadicAlgCl p) A] [IsScalarTower (PadicAlgCl p) C A] [NormOneClass A] [IsUltrametricDist A] [CompleteSpace A]
  [IsLocalRing A] [NormedAlgebra ℂ_[p] A] [IsScalarTower ℂ_[p] C A] [IsScalarTower (PadicAlgCl p) ℂ_[p] C] [Fintype n] [DecidableEq n]
  {R : Root p C A} {D D' : Setting p} (Z : R.Zeta D) (L : R.Level D) {Q : n → Marked p} {S T : Lev D.K} {v w : Place p}

theorem frob_conj {M : Type} [Monoid M] (f : D.GK →* M) (u : ∀ g : D.GK, g.1 ∈ w.I → f g = 1) (m : w ∈ v.prime D.K) {a b : D.GK}
    (ha : v.IsFrob D.K a) (hb : w.IsFrob D.K b) : IsConj (f a) (f b) := by
  obtain ⟨s, hs, rfl⟩ := m
  rw [← mul_inv_cancel_left (⟨s, hs⟩ * a * ⟨s, hs⟩⁻¹) b, map_mul, u (_ * b) ((ha.smul hs).isFrob_iff.1 hb).1, mul_one]
  exact f.map_isConj (isConj_iff.2 ⟨_, rfl⟩)

theorem frob_up {M : Type} [Monoid M] (f : D.GK →* M) (u : ∀ g : D.GK, g.1 ∈ w.I → f g = 1) (le : D'.K.toSubgroup ≤ D.K.toSubgroup)
    (b : D.GK) (hb : w.IsFrob D'.K b) : ∃ a : D.GK, w.IsFrob D.K a ∧ ∃ m > 0, f b = f a ^ m := by
  obtain ⟨a, ha⟩ := w.exists_isFrob D.K
  lift a to D.K.toSubgroup using ha.1
  have k := (ha.of_le hb le).1
  refine ⟨a, ha, _, Nat.div_pos (Nat.le_of_dvd (w.resDeg_pos D'.K) (w.resDeg_dvd le)) (w.resDeg_pos D.K), ?_⟩
  generalize w.resDeg D'.K / w.resDeg D.K = m at k
  rw [← mul_inv_cancel_left (a ^ m) b, map_mul, u (_ * b) k, mul_one, map_pow]

def W (χ : Chars L.G C) : D.GK →* Matrix (ZMod p) (ZMod p) A where
  toFun g := (χ (L.tor g) : C) • (R.ρ.res L.le).map R.ι g
  map_one' := by simp only [map_one, Units.val_one, one_smul]
  map_mul' _ _ := by simp only [map_mul, Units.val_mul, smul_mul_smul_comm]

theorem ρ_ram {g : D.GK} (h : g.1 ∈ ramKer D.K D.pR) : (R.ρ.res L.le).map R.ι g = 1 :=
  (congrArg R.ι.mapMatrix (L.geo.rep.ramKer D.isGoodModulus_basePlaces.stable h)).trans (map_one _)

theorem W_ram (χ) {g : D.GK} (h : g.1 ∈ ramKer D.K L.T) : W L χ g = 1 := by
  have : L.tor g = 1 := by
    rw [← KuriharaTheta.proj_apply L (T := KuriharaTheta.lev L) subset_rfl, ← Torus.ofCl_toCl, ← cl_coe, cl_eq_one_of_mem_ramKer h, map_one, map_one]
  change (χ (L.tor g) : C) • (R.ρ.res L.le).map R.ι g = 1
  rw [ρ_ram L (ramKer_mono le_rfl (KuriharaTheta.pR_subset_level L) h), this]; simp

theorem W_unr (χ) (h : w ∉ L.T) (g : D.GK) (m : g.1 ∈ w.I) : W L χ g = 1 := W_ram L χ (I_le_ramKer _ h ⟨m, g.2⟩)

theorem eul_unit (h : L.geo.AreLines Q) (good : D.IsGoodModulus T.S) {χ}
    (k : ∀ w ∈ T.S \ (L.T ∪ primes D.K Q), ∀ φ : D.GK, w.IsFrob D.K φ → IsUnit (W L χ φ - 1)) : IsUnit (ev R.ι (Z.eul L Q T) χ) := by
  let U := (IsUnit.submonoid A).comap (R.point.evHom χ)
  refine U.mul_mem (?_ : IsUnit (ev _ _ _)) (finprod_mem_induction (· ∈ U) U.one_mem (fun _ _ => U.mul_mem) fun v m => ?_)
  · rw [ev_algebraMap, map_prod]; exact IsUnit.prod_univ_iff.2 fun i => (KuriharaTheta.line Z h i).2.2
  have hφ : v.out.IsFrob D.K (Classical.epsilon (v.out.IsFrob D.K)) := Classical.epsilon_spec (v.out.exists_isFrob D.K)
  generalize Classical.epsilon (v.out.IsFrob D.K) = φ at hφ
  lift φ to D.K.toSubgroup using hφ.1
  have o : v.out ∉ D.pR := fun a => m.2 (.inl (KuriharaTheta.pR_subset_level L a))
  change IsUnit (R.point.evHom χ _)
  rw [inK_coe, ← Z.frob _ (o ∘ .inr) (good.good _ m.1 (o ∘ .inl)) (good.deep _ m.1 (o ∘ .inl)) φ hφ, KuriharaTheta.poly_map Z L, Polynomial.aeval_def,
    Polynomial.hom_eval₂, show (R.point.evHom χ).comp (algebraMap R.Λ _) = R.ι from RingHom.ext fun _ => ev_algebraMap ..,
    IsPoint.evHom_apply, ev_of, Amitsur.eval₂_charpolyRev, ← Matrix.isUnit_iff_isUnit_det, algebraMap_smul, IsUnit.sub_iff]
  exact k _ m φ hφ

theorem exists_aux (h : L.T ⊆ S.S) {χ} (c : χ ∈ L.clean) : ∃ Y, IsPrimeSet D.K.toSubgroup Y ∧ Aux.Onto D.K.toSubgroup ℤ_[p] S.S Y ∧
    ∀ w ∈ Y, (D.Good w ∧ w.IsDeep D.K) ∧ ∀ φ : D.GK, w.IsFrob D.K φ → D.B.ellRestrict D.K φ ≠ 1 ∧ ∀ N > 0, IsUnit (W L χ φ ^ N - 1) := by
  obtain ⟨g, g1, -, g3⟩ := Lead.exists_unit S (Lead.tori D.K) D.B
  obtain ⟨v, hv, hτ⟩ := L.τ_mem
  have ram (m : ℕ) : (L.τ ^ m).1 ∈ ramKer D.K D.pR := pow_mem (I_le_ramKer _ hv.2 ⟨hτ, L.τ.2⟩) m
  let P (a : D.GK) : Prop := D.B.ellRestrict D.K a ≠ 1 ∧ ∀ N > 0, IsUnit (W L χ a ^ N - 1)
  have far (a : D.GK) : ∀ᶠ n : ℤ in cofinite, ∀ᶠ m : ℕ in atTop, P (a * (g ^ n * L.τ ^ m)) := by
    filter_upwards [Lead.eventually_inf (fun f => g3 f.eq_one') (D.B.ellRestrict D.K a)] with n e
    rw [← map_zpow, ← map_mul] at e
    simp only [← mul_assoc]
    generalize a * g ^ n = a at e
    filter_upwards [WideLevels.ev_wild (χ (L.tor a)) (WideLevels.red L.toAbove a) (L.clean_τ χ c)] with m k
    refine ⟨fun z => e ((KuriharaTheta.ell_eq (a := a) (by simpa using ram m)).trans z ▸ .one), ?_⟩
    change ∀ N > 0, IsUnit (((χ (L.tor _) : C) • (R.ρ.res L.le).map R.ι (a * L.τ ^ m)) ^ N - 1)
    rw [map_mul, map_mul, map_mul, ρ_ram L (ram m), mul_one, map_pow, map_pow]
    exact (WideLevels.wild_red _).1 k
  obtain ⟨Y, h1, h2, h3⟩ := Aux.exists_onto L.site.odd L.geo.complex S.level (𝒜 := Subtype.val '' {a | P a}) <| .of_mul fun a ha => by
    obtain ⟨n, e, e'⟩ := ((far 1).and (far ⟨a, ha.1⟩)).exists
    obtain ⟨m, e, e'⟩ := (e.and e').exists
    exact ⟨g.1 ^ n * L.τ.1 ^ m, mul_mem (Subgroup.zpow_mem _ (by exact ⟨g.2, g1⟩) n)
      (pow_mem (by exact ⟨L.τ.2, Place.eps_eq_one_of_mem_I (hv.2 ∘ .inl) hτ⟩) m), ⟨_, e, one_mul _⟩, _, e', rfl⟩
  refine ⟨Y, h1.primeSet, h3, fun w m => ?_⟩
  have o : w ∉ L.T := fun k => h1.avoid _ m 1 (by simpa only [one_smul] using h k)
  obtain ⟨q, q1, q2, q3, -, ⟨_, ⟨a, a1, rfl⟩, -, a3⟩, -⟩ := h1.frob w m
  let b : D.GK := ⟨_, q3.isFrob.1⟩
  have l := (KuriharaTheta.ell_eq (b := b) (ramKer_mono le_rfl ((KuriharaTheta.pR_subset_level L).trans h) a3)).symm.trans_ne a1.1
  have np : w ∉ pPlaces p := fun k => o (L.level.pPlaces_subset k)
  refine ⟨Lead.good_of_gen ⟨q, ⟨q3, h2 _ q1⟩, q2, l⟩ np, fun φ hφ => ⟨(isConj_iff_eq.1 (frob_conj (D.B.ellRestrict D.K).toMonoidHom
    (fun _ i => D.B.ell_unr np i) q2 (a := b) q3.isFrob hφ)).symm.trans_ne l, fun N pos => ?_⟩⟩
  obtain ⟨u, e⟩ := frob_conj _ (W_unr L χ o) q2 (a := b) q3.isFrob hφ
  rw [← mul_inv_cancel_left a b, map_mul, W_ram L χ (g := a⁻¹ * b) (ramKer_mono le_rfl h a3), mul_one] at e
  rw [← Units.isUnit_mul_units _ u, ← ((e.pow_right N).sub_right (.one_right _)).eq]
  exact u.isUnit.mul (a1.2 N pos)

theorem exists_dir {Y} (o : Aux.Onto D.K.toSubgroup ℤ_[p] S.S Y) (sub : Y ⊆ T.S) {U : Lev D.K} (h : IsNew D.K U.S Q) (hS : ∀ i, (Q i).w ∈ S.S)
    (hT : ∀ i, (Q i).w ∈ T.S) (x : n ⊕ n → ℤ_[p]) : ∃ l : Torus D.K.toSubgroup T.S →ₜ* Multiplicative ℤ_[p],
    (∀ w ∈ pPlaces p, ∀ g : D.GK, g.1 ∈ w.D → l (toTorus _ _ g) = 1) ∧
    (∀ j : n ⊕ n, (l (toTorus _ _ (inK _ (j.elim (Q · |>.τ) (Q · |>.φ))))).toAdd = x j) ∧
    ∀ w ∈ S.S \ T.S, ∀ φ : D.GK, w.IsFrob D.K φ → l (toTorus _ _ φ) ≠ 1 := by
  have m (j : n ⊕ n) : j.elim (Q · |>.τ) (Q · |>.φ) ∈ D.K.toSubgroup := j.rec (fun i => (h.deep i).isTau.1.2) fun i => (h.deep i).isFrob.1
  have this (k : n ⊕ n) : ∃ a : Torus D.K.toSubgroup T.S →ₜ* Multiplicative ℤ_[p], (∀ w ∈ pPlaces p, ∀ g : D.GK, g.1 ∈ w.D → a (toTorus _ _ g) = 1) ∧
      ∀ j : n ⊕ n, (a (toTorus _ _ ⟨_, m j⟩)).toAdd = if j = k then 1 else 0 := by
    obtain ⟨a, a1, a2, a3⟩ := Lead.exists_coord (Lead.tori D.K) o sub h hS k fun i _ => hT i
    refine ⟨a, a3, fun j => ?_⟩
    rw [← Torus.ofCl_toCl, ← cl_coe]
    split_ifs with e
    exacts [by subst e; exact a1, a2 j e]
  choose a tame e using this
  have ps := S.level.toIsPrimeSet.diff T.level.stable
  obtain ⟨r, v, hv⟩ := ps.exists_reps
  choose f f0 f1 using fun i => (v i).exists_unramChar D.K
  choose φ hφ using fun i => (v i).exists_isFrob D.K
  obtain ⟨F, unr, triv, eF⟩ := WideLevels.glue o hv ps.stable Set.diff_subset f
  obtain ⟨b, eb⟩ := Aux.exists_cl (S := T.S) F fun w n => by
    refine (em (w ∈ S.S)).elim (fun m => ?_) fun m => unr w (not_or_intro (m ·.1) (n <| sub ·))
    obtain ⟨i, k⟩ := hv.surj w ⟨m, n⟩
    exact Aux.unram_of_mem_prime F k fun g m => (eF i g (Place.I_le_D _ m)).trans (f0 i _ m)
  obtain ⟨c, hc⟩ := (Set.finite_range fun i => ∑ k, x k * (a k (toTorus _ _ ⟨_, (hφ i).1⟩)).toAdd).exists_notMem
  obtain ⟨l, hl⟩ : ∃ l : Torus D.K.toSubgroup T.S →ₜ* Multiplicative ℤ_[p],
      ∀ g, l (toTorus _ _ g) = .ofAdd (∑ k, x k * (a k (toTorus _ _ g)).toAdd - c * (F g).toAdd) :=
    ⟨⟨.mk' (fun g => .ofAdd (∑ k, x k * (a k g).toAdd - c * (Torus.lift b g).toAdd)) fun _ _ => by
      simp only [map_mul, toAdd_mul, mul_add, Finset.sum_add_distrib, add_sub_add_comm, ofAdd_add], IsFiniteZpModule.continuous (p := p) _⟩,
      fun g => by rw [← show _ = F g from eb g g.2, cl_coe]; rfl⟩
  refine ⟨l, fun w m g d => ?_, fun j => ?_, fun w m ψ hψ z => ?_⟩
  · simp [hl, tame _ w m g d, triv w ⟨S.level.pPlaces_subset m, fun k => k.2 (T.level.pPlaces_subset m)⟩ g d]
  · rw [inK_of_mem (m j), hl, triv (Q (j.elim id id)).w ⟨hS _, fun k => k.2 (hT _)⟩ _ (by
      cases j; exacts [Place.I_le_D _ (h.deep _).isTau.1.1, (h.deep _).isFrob.mem_D])]
    simp only [e, toAdd_ofAdd]; simp
  obtain ⟨i, k⟩ := hv.surj w m
  have : l (toTorus _ _ ⟨_, (hφ i).1⟩) = 1 := (isConj_iff_eq.1 (frob_conj (l.comp (toTorus _ _)).toMonoidHom
    (fun g i => by simp [toTorus, toCl_inertia m.2 i]) k (a := ⟨_, (hφ i).1⟩) (hφ i) hψ)).trans z
  rw [hl, eF i _ (hφ i).mem_D, f1 i _ (hφ i), toAdd_ofAdd, mul_one, ofAdd_eq_one, sub_eq_zero] at this
  exact hc ⟨i, this⟩

include Z in
theorem covers (h : L.geo.AreLines Q) {Y} (e : T.S = L.T ∪ primes D.K Q ∪ Y) (k : ∀ w ∈ Y, D.Good w ∧ w.IsDeep D.K) : L.Covers Q T := by
  have le : L.T ⊆ T.S := fun _ m => e.ge (.inl (.inl m))
  have good (w) (m : w ∈ T.S) (n : w ∉ pPlaces p) : D.Good w ∧ w.IsDeep D.K := by
    obtain (a | a) | a := e.le m
    · exact ⟨L.modulus.good w a n, L.modulus.deep w a n⟩
    · obtain ⟨i, g, hg, rfl⟩ := Set.mem_iUnion.1 a
      exact ⟨(D.good_smul (D.K_le_F hg)).2 (KuriharaTheta.line Z h i).1, (h.deep i).deep.smul hg⟩
    · exact k w a
  exact ⟨le, ⟨⟨T.level, L.modulus.R_subset.trans le⟩, fun w m n => (good w m n).1, fun w m n => (good w m n).2⟩,
    fun i => e.ge (.inl (.inr (Set.mem_iUnion_of_mem i (Place.mem_prime_self _ _))))⟩

variable {L} {L' : R.Level D'} (E : L.geo.Step L'.geo)

include E in
open ArtinSoluble.R in
theorem good_up (c : D.c⁻¹ * D'.c ∈ D.K) (h : D.Good w) : D'.Good w := by
  obtain ⟨np, g, d, m, n⟩ := h
  refine ⟨np, _, w.D.pow_mem d p, (E.ker (⟨g, m⟩ ^ p)).1 ((map_pow ..).trans (E.pow _)),
    fun e => n ((pow_eq_one_iff_left (Fact.out : p.Prime).ne_zero).1 ?_)⟩
  rw [← map_pow]
  refine toTor_eq_one.2 fun a ha => toTor_eq_one.1 e (fun g => a ⟨g, E.le g.2⟩)
    ⟨ha.continuous.comp (by fun_prop), fun g h => ha.map_mul ⟨g, E.le g.2⟩ ⟨h, E.le h.2⟩, fun w hw g hg => ha.unram w hw _ hg, fun g h e => ?_⟩
  let k : D.GK := ⟨_, c⟩
  have := ha.map_mul (k * ⟨g, E.le g.2⟩ * k⁻¹) k
  rw [inv_mul_cancel_right, ha.map_mul k] at this
  linear_combination this + ha.conj (k * ⟨g, E.le g.2⟩ * k⁻¹) ⟨h, E.le h.2⟩ (by simp [k, e, mul_assoc])

theorem primes_above : primes D.K Q ⊆ primes D'.K (E.above Q) := Set.iUnion_subset fun i => by
  rintro _ ⟨g, m, rfl⟩
  obtain ⟨k, lt, e⟩ := (IsPrimitiveRoot.iff_orderOf.2 (orderOf_eq_prime (E.pow _) E.ω_σ)).eq_pow_of_mem_rootsOfUnity (E.pow ⟨g, m⟩)
  refine Set.mem_iUnion_of_mem (i, ⟨k, lt⟩) ⟨_, (E.ker (⟨g, m⟩ * (L.geo.dec _ E.σ ^ k)⁻¹)).1 (by rw [map_mul, map_inv, map_pow, e, mul_inv_cancel]), ?_⟩
  simp [Geo.Step.above, mul_smul]

theorem poly_zero (k : Type) {B : Type} [Field k] [CharZero k] [CommRing B] [Algebra k B] (P : MvPolynomial n B)
    (h : ∀ t : n → ℕ, P.eval (t · : n → B) = 0) : P = 0 := MvPolynomial.ext _ _ fun m => (Module.forall_dual_apply_eq_zero_iff k _).1 fun f => by
  have : ∑ m ∈ P.support, MvPolynomial.monomial m (f (P.coeff m)) = 0 :=
    MvPolynomial.funext_set (fun _ => .range Nat.cast) (fun _ => Set.infinite_range_of_injective Nat.cast_injective) fun x hx => by
      choose t e using Set.mem_univ_pi.1 hx
      rw [map_zero, ← f.map_zero, ← h t, P.eval_eq, map_sum, map_sum]
      refine Finset.sum_congr rfl fun m _ => ?_
      simp only [MvPolynomial.eval_monomial, Finsupp.prod, ← e, ← Nat.cast_pow, ← Nat.cast_prod, ← nsmul_eq_mul', map_nsmul]
  by_cases z : P.coeff m = 0
  · simp [z]
  simpa [MvPolynomial.coeff_sum, z] using congrArg (MvPolynomial.coeff m) this

end ArtinSoluble.L.Crys.Root.ArtinLeadingForms
