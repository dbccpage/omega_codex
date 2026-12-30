import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.SeriesRings
import Gln.ArtinConjecture.AllFields.GaloisPoints.DeepPrimeGenerators
import Gln.ArtinConjecture.AllFields.GaloisPoints.LargeLevels
import Gln.ArtinConjecture.AllFields.EisensteinDivisor.Ladder.ProPGroup
noncomputable section
namespace ArtinAllFields.EF.RankInduction₂.Purity₃.TriangularConjugateMinors
open ArtinSoluble ArtinSoluble.CA Gal IsLocalRing Polynomial Filter
variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {F : Fld E} {S T : F.Lev} {v : F.Prime}

scoped instance compact_dec : CompactSpace (Dec v) :=
  isCompact_iff_compactSpace.1 (show IsClosed (Dec v : Set F.G) from v.place.isClosed_D.preimage continuous_subtype_val).isCompact

abbrev fr (v : F.Prime) : Dec v := ⟨frob v, frob_mem v⟩

theorem dec_mem (d : Deep v) (M : Submonoid (Dec v)) (c : IsClosed (M : Set (Dec v))) (a : fr v ∈ M) (b : ⟨_, tau_mem d.not_wild⟩ ∈ M) (g) : g ∈ M := by
  obtain ⟨H, rfl⟩ : ∃ H : Subgroup (Dec v), H.toSubmonoid = M := ⟨(Subgroup.closure (M : Set (Dec v))).topologicalClosure, SetLike.coe_injective <|
    (closure_submonoidClosure_eq_closure_subgroupClosure _).symm.trans (by rw [M.closure_eq, c.closure_eq])⟩
  have c' : IsClosed (H.map (Dec v).subtype : Set F.G) := (c.isCompact.image continuous_subtype_val).isClosed
  obtain ⟨_, ⟨y, m, rfl⟩, e⟩ := d.marked.toIsOver.D_le (isClosed_map_subtype c') ⟨_, ⟨_, b, rfl⟩, rfl⟩ ⟨_, ⟨_, a, rfl⟩, rfl⟩ ⟨g.2, g.1.2⟩
  exact (Subtype.ext (Subtype.ext e) : y = g) ▸ m

section
variable {Λ A B Y Z σ : Type} [CommRing Λ] [IsCNL Λ] [CommRing A] [CommRing B] [IsNoetherianRing A] [IsNoetherianRing B]

theorem lin_compact [AddCommGroup Y] [Module Λ Y] {M : Submodule Λ Y} (fg : M.FG) :
    ∀ (N : ℕ → Submodule Λ Y) y, Antitone N → (∀ k, y ∈ M ⊔ N k) → ∃ m ∈ M, ∀ k, y - m ∈ N k := by
  classical
  obtain ⟨s, rfl⟩ := fg
  induction s using Finset.induction with
  | empty => simp
  | insert x s _ ih =>
    intro N y an h
    simp only [Finset.coe_insert, Submodule.span_insert, sup_assoc] at h ⊢
    let P k := Submodule.span Λ (s : Set Y) ⊔ N k
    have ap : Antitone P := fun _ _ l => sup_le_sup_left (an l) _
    have ex (k) : ∃ r : Λ, y - r • x ∈ P k := by
      obtain ⟨_, a, z, b, rfl⟩ := Submodule.mem_sup.1 (h k)
      obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.1 a
      exact ⟨r, by rwa [add_sub_cancel_left]⟩
    choose r hr using ex
    obtain ⟨a, -, ha⟩ := exists_mem_cosets (fun k => (P k).comap (LinearMap.toSpanSingleton Λ Y x)) (Antitone.directed_ge fun _ _ l => Submodule.comap_mono (ap l)) r
      (fun i j => (le_total i j).elim (fun l => Ideal.mem_sup_left (by simpa [sub_smul] using sub_mem (ap l (hr j)) (hr i)))
        fun l => Ideal.mem_sup_right (by simpa [sub_smul] using sub_mem (hr j) (ap l (hr i)))) 0 0 (by simp)
    obtain ⟨m, hm, e⟩ := ih N (y - a • x) an fun k => by simpa [sub_smul] using sub_mem (hr k) (Submodule.mem_comap.1 (ha k))
    exact ⟨a • x + m, Submodule.add_mem_sup (Submodule.mem_span_singleton.2 ⟨a, rfl⟩) hm, by rwa [← sub_sub]⟩

variable [Ring Y] [Ring Z] [Algebra A Y] [Algebra B Z] (d : Deep v)

structure Charted (Q η : A[X]) (x : Dec v →* Y) : Prop where
  cont : IsCont A x
  root : aeval (x (fr v) - 1) Q = 0
  chart : x ⟨_, tau_mem d.not_wild⟩ = 1 + aeval (x (fr v) - 1) η

variable {x : Dec v →* Y} {y : Dec v →* Z}

theorem exists_poly₀ (α : Λ →+* A) (β : Λ →+* B) {Q η : Λ[X]} (mo : Q.Monic) (a : Charted d (Q.map α) (η.map α) x) (b : Charted d (Q.map β) (η.map β) y) (g) :
    ∃ q : Λ[X], x g = aeval (x (fr v) - 1) (q.map α) ∧ y g = aeval (y (fr v) - 1) (q.map β) := by
  let := α.toAlgebra; let := β.toAlgebra; let := Algebra.compHom Y α; let := Algebra.compHom Z β
  have : IsScalarTower Λ A Y := .of_algebraMap_eq' rfl
  have : IsScalarTower Λ B Z := .of_algebraMap_eq' rfl
  let z := (x (fr v) - 1, y (fr v) - 1)
  have ev (q : Λ[X]) : aeval z q = (aeval (x (fr v) - 1) (q.map α), aeval (y (fr v) - 1) (q.map β)) :=
    (aeval_prod_apply z q).trans (Prod.ext (aeval_map_algebraMap A _ q).symm (aeval_map_algebraMap B _ q).symm)
  have fg := IsIntegral.fg_adjoin_singleton (R := Λ) (x := z) ⟨Q, mo, (ev Q).trans (Prod.ext a.root b.root)⟩
  rw [Algebra.adjoin_singleton_eq_range_aeval] at fg
  refine Exists.imp (fun q e => Prod.ext_iff.1 (Eq.trans (Eq.symm e) (ev q))) (dec_mem d ((aeval (R := Λ) z).range.toSubmonoid.comap (x.prod y)) ?_
    ⟨X + 1, (ev _).trans (by simp)⟩ ⟨1 + η, (ev _).trans (by simp [a.chart, b.chart])⟩ g)
  obtain ⟨M, fM, -, hM⟩ := a.cont
  obtain ⟨N, fN, -, hN⟩ := b.cont
  refine isClosed_iff_frequently.2 fun g f => ?_
  obtain ⟨m, hm, e⟩ := lin_compact fg (fun k => ((Ring.jacobson A ^ k • M).restrictScalars Λ).prod ((Ring.jacobson B ^ k • N).restrictScalars Λ)) (x g, y g)
    (fun _ _ l _ m => ⟨Submodule.smul_mono_left (N := M) (Ideal.pow_le_pow_right l) m.1, Submodule.smul_mono_left (N := N) (Ideal.pow_le_pow_right l) m.2⟩) fun k => by
      obtain ⟨h, m, e⟩ := (f.and_eventually ((hM k g).and (hN k g))).exists
      rw [← sub_sub_cancel (x h, y h) (x g, y g)]; exact Submodule.sub_mem_sup m e
  obtain rfl : (x g, y g) = m := sub_eq_zero.1 (Prod.ext (IsCont.krull fM fun k => (e k).1) (IsCont.krull fN fun k => (e k).2))
  exact hm

theorem exists_poly (α : Ser Λ σ →+* A) (β : Ser Λ σ →+* B) {Q η : (Ser Λ σ)[X]} (mo : Q.Monic) (a : Charted d (Q.map α) (η.map α) x) (b : Charted d (Q.map β) (η.map β) y) (g) :
    ∃ q : (Ser Λ σ)[X], x g = aeval (x (fr v) - 1) (q.map α) ∧ y g = aeval (y (fr v) - 1) (q.map β) := by
  have lift (q : (Ser Λ σ)[X]) : ∀ᶠ s in atTop, (q.map (SerAux.res Λ s).toRingHom).map (SerAux.inc Λ s).toRingHom = q := by
    induction q using Polynomial.induction_on' with
    | add _ _ a b => filter_upwards [a, b] with s a b; rw [Polynomial.map_add, Polynomial.map_add, a, b]
    | monomial m a => filter_upwards [SerAux.inc_res a] with s e; simp [e]
  obtain ⟨s, e, e'⟩ := ((lift Q).and (lift η)).exists
  rw [← e, ← e'] at a b
  simp only [Polynomial.map_map (SerAux.inc Λ s).toRingHom] at a b
  have : IsCNL (MvPowerSeries s Λ) := isCNL_of_surjective_of_nontrivial (.id _) Function.surjective_id
  obtain ⟨q, h⟩ := exists_poly₀ d _ _ (mo.map _) a b g
  exact ⟨q.map (SerAux.inc Λ s).toRingHom, by simpa only [Polynomial.map_map] using h⟩
end

theorem descend {M : Type} [CommMonoid M] (χ : F.G → M) (m : ∀ g h, χ (g * h) = χ g * χ h) (k : ∀ g : F.G, ↑g ∈ EisensteinLadder.pKer S → χ g = 1) :
    ∃ ω : S.LevelClassGroup →* M, ∀ g, ω (S.toCl g) = χ g :=
  let ψ : F.G →* M := ⟨⟨χ, k 1 (EisensteinLadder.pKer S).one_mem⟩, m⟩
  ⟨(Units.coeHom M).comp (S.desc ψ.toHomUnits), fun g => congrArg Units.val (S.desc_toCl (EisensteinLadder.has_of_pKer ψ.toHomUnits fun g h => Units.ext (k g h)) g)⟩

variable (S)
abbrev Els : Type := ∀ v : S.primes, Dec v.1
def ar : Els S →* S.LevelClassGroup := .mk' (fun g => ∏ v, S.toCl (g v)) fun _ _ => by simp only [Pi.mul_apply, Subgroup.coe_mul, map_mul, Finset.prod_mul_distrib]
def tame : Subgroup (Els S) := .pi {v | Wild v.1} fun _ => ⊥
def toH (g : Els S) : S.H := ∏ v : S.primes, S.loc v.1.place (g v).1
variable {S}

theorem ar_eq_prod_toCl (g) : ar S g = ∏ v, S.toCl (g v) := rfl
theorem ar_mulSingle (v g) : ar S (Pi.mulSingle v g) = S.toCl g.1 := by rw [ar_eq_prod_toCl, Fintype.prod_eq_single v fun u ne => by simp [ne]]; simp
theorem artin_loc_eq_toCl (v : S.primes) (g : Dec v.1) : S.art (S.loc v.1.place g.1) = S.toCl g := S.artin_loc (S.mem_primes.1 v.2) _ g.2
theorem toH_mem_iff_artin_eq_one {g} : toH S g ∈ S.U ↔ ar S g = 1 := by simp only [S.mem_U, toH, map_prod, artin_loc_eq_toCl, ar_eq_prod_toCl]
theorem toH_surjective₂ (a) : ∃ g, toH S g = a := let ⟨g, m, e⟩ := S.exists_prod_loc a; ⟨fun v => ⟨⟨g v, (m v).2⟩, (m v).1⟩, e.symm⟩

theorem part_toH_eq_prod (V : Set S.primes) [DecidablePred (· ∈ V)] (g) : S.part V (toH S g) = ∏ v, if v ∈ V then S.loc v.1.place (g v).1 else 1 := by
  rw [toH, map_prod]
  refine Finset.prod_congr rfl fun v _ => S.ext_proj fun u => ?_
  rw [S.proj_part, apply_ite (S.proj u), map_one]
  obtain rfl | ne := eq_or_ne u v
  · split_ifs <;> rfl
  · rw [S.loc_place, S.proj_incl_of_ne (Subtype.coe_ne_coe.2 ne), ite_self, ite_self]

theorem loc_one (v : F.Prime) : S.loc v.place (1 : Dec v).1 = 1 := map_one (S.locHom v.place)

theorem part_wild {a} : S.part {v | Wild v.1} a = 1 ↔ ∃ g ∈ tame S, toH S g = a := by
  constructor
  · obtain ⟨g, rfl⟩ := toH_surjective₂ a
    refine fun h => ⟨fun v => if Wild v.1 then 1 else g v, fun v (w : Wild v.1) => Subgroup.mem_bot.2 (if_pos w), ?_⟩
    rw [← mul_one (toH S _), ← h, part_toH_eq_prod, toH, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun v _ => by by_cases w : Wild v.1 <;> simp only [Set.mem_setOf_eq, w, if_true, if_false, loc_one, one_mul, mul_one]
  · rintro ⟨g, m, rfl⟩
    rw [part_toH_eq_prod]; exact Finset.prod_eq_one fun v _ => ite_eq_right_iff.2 fun w => by rw [show g v = 1 from m v w, loc_one]

theorem prod_torusElementOfFamily_toH {N : ℕ} {M : Type} [CommMonoid M] (δ : Fin N → S.H →* M) (I g) :
    ∏ i, δ i (S.torusElementOfFamily I (toH S g) i) = ∏ v : S.primes, ∏ i ∈ I v, δ i (S.loc v.1.place (g v).1) := by
  show ∏ i, δ i (S.part {v | i ∈ I v} _) = _
  simp only [part_toH_eq_prod, map_prod, apply_ite (δ _), map_one]
  rw [Finset.prod_comm]; exact Finset.prod_congr rfl fun v _ => Fintype.prod_ite_mem (I v) _

theorem exists_rel {V : Type} [AddCommGroup V] (ch : ∀ x : V, p • x = 0) (le : S ≤ T) (l1 : T.L1) (θ : F.Prime → F.G → V) (one : ∀ v (g : F.G), ↑g ∈ EisensteinLadder.pKer S → θ v g = 0)
    (mul : ∀ v ∈ T.primes, ¬ Wild v → ∀ g h : Dec v, θ v (g.1 * h.1) = θ v g + θ v h) (v : T.primes) (d : Deep v.1) (φ : Dec v.1) (pw : S.toCl φ ∈ DeepPrimeGenerators.pows p S.LevelClassGroup) :
    ∃ g ∈ tame T, ar T g = 1 ∧ ∑ u : T.primes, θ u (g u) = θ v φ := by
  have o (v) := one v 1 (EisensteinLadder.pKer S).one_mem
  obtain ⟨Θ, hΘ⟩ : ∃ Θ : tame T →* Multiplicative V, ∀ g, Θ g = .ofAdd (∑ u : T.primes, θ u (g.1 u)) := ⟨.mk' (fun g => .ofAdd (∑ u : T.primes, θ u (g.1 u))) fun g h => by
    rw [← ofAdd_add, ← Finset.sum_add_distrib]
    refine congrArg _ (Finset.sum_congr rfl fun u _ => ?_)
    by_cases w : Wild u.1
    · simp [show g.1 u = 1 from g.2 u w, o]
    · exact mul u u.2 w (g.1 u) (h.1 u), fun _ => rfl⟩
  have sing (v : T.primes) (w : ¬ Wild v.1) (g : Dec v.1) : ∃ x : tame T, ar T x = T.toCl g ∧ Θ x = .ofAdd (θ v g) :=
    ⟨⟨Pi.mulSingle v g, fun u (k : Wild u.1) => Subgroup.mem_bot.2 (Pi.mulSingle_eq_of_ne (by rintro rfl; exact w k) _)⟩, ar_mulSingle v g, by
      rw [hΘ, Fintype.sum_eq_single v fun u ne => by simp [ne, o]]; simp⟩
  obtain ⟨c, m, -, -, z, -⟩ := F.exists_cyc
  obtain ⟨f, hf⟩ := T.mem_homs_iff.1 (m T)
  simp only [hf, toAdd_eq_zero] at z
  let K := Θ.ker.map ((ar T).comp (tame T).subtype) ⊓ f.ker ⊔ DeepPrimeGenerators.pows p T.LevelClassGroup
  have ker := DeepPrimeGenerators.ker_le le (K := K) (K.isClosed_of_isOpen (Subgroup.isOpen_mono le_sup_right (DeepPrimeGenerators.isOpen_pows _))) fun w a b g i => by
    let μ : F.G := ⟨_, F.mover_mem w⟩
    have k : ↑g ∈ EisensteinLadder.pKer S := EisensteinLadder.inertia_le_pKer b ⟨i, g.2⟩
    obtain ⟨x, e, t⟩ := sing ⟨_, T.prime_mem_primes.2 a⟩ (fun h => b (S.prime_mem_primes.1 (h.mem S)))
      ⟨μ * g * μ⁻¹, ((Fld.Lev.mover_conj_mem (F := F) (w := w) (a := g.1)).2 ⟨w.I_le_D i, g.2⟩).1⟩
    exact Subgroup.mem_sup_left ⟨⟨x, t.trans (ofAdd_eq_one.2 (one _ _ (EisensteinLadder.conj_mem_pKer μ.2 k))), e.trans (by simp)⟩,
      (z g).2 (S.has_ε g ((QuotientGroup.eq_one_iff g).1 (EisensteinLadder.toCl_pKer k)))⟩
  have mem : T.toCl φ ∈ K := by
    obtain ⟨y, hy⟩ := pw
    obtain ⟨y, rfl⟩ := toCl_surjective _ _ y
    rw [← div_mul_cancel (T.toCl φ) (T.toCl y ^ p)]
    refine K.mul_mem (ker (show Fld.Lev.lower le _ = 1 from ?_)) (Subgroup.mem_sup_right ⟨_, rfl⟩)
    rw [_root_.map_div, map_pow, DeepPrimeGenerators.lower_toCl, DeepPrimeGenerators.lower_toCl]; exact div_eq_one.2 hy.symm
  obtain ⟨_, ⟨⟨x, tx, rfl⟩, fx⟩, _, ⟨y, rfl⟩, e⟩ := Subgroup.mem_sup.1 mem
  obtain ⟨y, rfl⟩ := toCl_surjective _ _ y
  replace e : ar T x * T.toCl y ^ p = T.toCl φ := e
  have fy := (z φ).2 (d.2 ⟨φ.2, φ.1.2⟩)
  rw [← e, map_mul, show f (ar T x) = 1 from fx, one_mul, map_pow, ← toAdd_eq_zero, toAdd_pow] at fy
  have cl : IsClosed ((tame T).map (ar T) : Set T.LevelClassGroup) := (IsCompact.image (isClosed_set_pi fun _ _ => isClosed_singleton).isCompact
    (show Continuous fun g : Els T => ∏ v, T.toCl (g v) by fun_prop)).isClosed
  obtain ⟨s, ts, hs⟩ := DeepPrimeGenerators.gamma_of_l1 l1 cl (fun v a d g m => let ⟨x, e, _⟩ := sing ⟨v, a⟩ d.not_wild ⟨g, m⟩; ⟨x, x.2, e⟩)
    ((z y).1 (toAdd_eq_zero.1 ((smul_eq_zero.1 fy).resolve_left (NeZero.ne p))))
  obtain ⟨r, hr, tr⟩ := sing v d.not_wild φ
  refine ⟨_, (r / (x * ⟨s, ts⟩ ^ p)).2, ?_, Multiplicative.ofAdd.injective ?_⟩
  · rw [Subgroup.coe_div, Subgroup.coe_mul, Subgroup.coe_pow, _root_.map_div, map_mul, map_pow, hs, e, hr, div_self']
  · rw [← hΘ, _root_.map_div, map_mul, map_pow, tr, show Θ x = 1 from tx, show Θ ⟨s, ts⟩ ^ p = 1 from ch _, mul_one, div_one]

set_option synthInstance.maxHeartbeats 80000 in
theorem exists_val {Λ U M : Type} [CommRing Λ] [CommRing U] [CommRing M] [Algebra Λ M] [Algebra.IsIntegral Λ M] (α : Λ →+* U) {𝔭 𝔶 : Ideal U} [𝔭.IsPrime] [𝔶.IsPrime]
    (le : 𝔭 ≤ 𝔶) (k : RingHom.ker (algebraMap Λ M) ≤ 𝔭.comap α) : ∃ (R : Type) (_ : CommRing R) (_ : IsLocalRing R) (f : U →+* R) (ψ : M →+* R),
      RingHom.ker f = 𝔭 ∧ RingHom.ker ((residue R).comp f) = 𝔶 ∧ ψ.comp (algebraMap Λ M) = f.comp α := by
  obtain ⟨Ω, _, _, f, hf⟩ : ∃ (Ω : Type) (_ : Field Ω) (_ : IsAlgClosed Ω) (f : U →+* Ω), ∀ a, f a = 0 ↔ a ∈ 𝔭 :=
    ⟨AlgebraicClosure 𝔭.ResidueField, inferInstance, inferInstance, (algebraMap 𝔭.ResidueField _).comp (algebraMap U _), by simp⟩
  obtain ⟨ψ, hψ⟩ : ∃ ψ : M →+* Ω, ∀ a, ψ (algebraMap Λ M a) = f (α a) := by
    obtain ⟨Q, -, _, e⟩ := Ideal.exists_ideal_over_prime_of_isIntegral (𝔭.comap α) (⊥ : Ideal M) k
    let := (Ideal.Quotient.lift (Q.under Λ) (f.comp α) fun a m => (hf _).2 (e.le m)).toAlgebra
    have : FaithfulSMul (Λ ⧸ Q.under Λ) Ω := (faithfulSMul_iff_algebraMap_injective _ _).2 (RingHom.lift_injective_of_ker_le_ideal (Q.under Λ) (f := f.comp α) (fun a m => (hf _).2 (e.le m)) fun a m => e.ge ((hf _).1 m))
    have : Algebra.IsIntegral (Λ ⧸ Q.under Λ) (M ⧸ Q) := .tower_top Λ
    have l (A B : Type) [CommRing A] [CommRing B] [IsDomain A] [IsDomain B] [Algebra A B] [Algebra A Ω] [FaithfulSMul A B] [FaithfulSMul A Ω] [Algebra.IsIntegral A B] :
      B →ₐ[A] Ω := IsAlgClosed.lift
    have l := l (Λ ⧸ Q.under Λ) (M ⧸ Q)
    exact ⟨l.toRingHom.comp (Ideal.Quotient.mk Q), fun a => l.commutes (Ideal.Quotient.mk _ a)⟩
  obtain ⟨φ, rfl⟩ : ∃ φ : Localization.AtPrime 𝔶 →+* Ω, φ.comp (algebraMap U _) = f :=
    ⟨_, IsLocalization.lift_comp (M := 𝔶.primeCompl) fun a => Ne.isUnit fun z => a.2 (le ((hf _).1 z))⟩
  obtain ⟨R, h, l⟩ := exists_factor_valuationRing φ
  obtain ⟨χ, _, rfl⟩ : ∃ χ : Localization.AtPrime 𝔶 →+* R, IsLocalHom χ ∧ (algebraMap R Ω).comp χ = φ := ⟨_, l, rfl⟩
  have mem (x) : ψ x ∈ R := by
    obtain ⟨a, e⟩ := IsIntegrallyClosed.isIntegral_iff.1 ((Algebra.IsIntegral.isIntegral (R := Λ) x).map_of_comp_eq ((χ.comp (algebraMap U _)).comp α) ψ (RingHom.ext fun a => (hψ a).symm))
    exact e ▸ a.2
  exact ⟨R, _, inferInstance, χ.comp (algebraMap U _), ψ.codRestrict R mem, Ideal.ext fun a => Subtype.ext_iff.trans (hf a),
    Ideal.ext fun a => (residue_eq_zero_iff _).trans ((isUnit_map_iff χ _).not.trans (IsLocalization.AtPrime.to_map_mem_maximal_iff (Localization.AtPrime 𝔶) 𝔶 a)), RingHom.ext fun a => Subtype.ext (hψ a)⟩

end ArtinAllFields.EF.RankInduction₂.Purity₃.TriangularConjugateMinors
