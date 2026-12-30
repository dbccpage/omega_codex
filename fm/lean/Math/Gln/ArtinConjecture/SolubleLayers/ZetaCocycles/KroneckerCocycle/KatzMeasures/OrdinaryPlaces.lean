import Gln.ArtinConjecture.SolubleLayers.ZetaCocycles.KroneckerCocycle.Adele
import Gln.ArtinConjecture.SolubleLayers.ZetaCocycles.KroneckerCocycle.HahnBanachIngleton
noncomputable section
open NumberField Filter Topology Set
open NumberField.ComplexEmbedding (conjugate)
namespace ArtinSoluble.Z.K.Katz
open Ad (val ev)
variable {k : Type} [Field k] [NumberField k] {p : ℕ} [Fact p.Prime] (X : CMTypeData k p) {P : Set (Pl k)} {σ : k →+* ℂ} {z : Af k}

theorem exists_ringHom_padicEmb_norm_le_one (σ : k →+* ℂ) : ∃ f : Af k →+* ℂ_[p], padicEmb X.ι σ = f ∧ (∀ a, f (algebraMap k _ a) = X.ι (σ a)) ∧
    (∀ z ∈ Ad.integralFiniteAdeles₈ k, ‖f z‖ ≤ 1) ∧ (X.mixed = ∅ → f (idem X.conn) = if σ ∈ X.Φ then 1 else 0) := by
  obtain ⟨w, h, -⟩ := existsUnique_induces X.ι σ
  obtain ⟨e, -, a, b, c⟩ := padicEmb_spec h
  refine ⟨e.comp (ev w), funext c, a, fun z m => ?_, fun hX => ?_⟩
  · simpa using (b (ev w z) 1).2 ((m w).trans (map_one _).ge)
  · have : w ∈ X.conn ↔ σ ∈ X.Φ := ⟨fun m => by_contra fun n => hX.subset ⟨m, σ, n, h⟩, fun m => ⟨σ, m, h⟩⟩
    by_cases m : σ ∈ X.Φ <;> simp [Ad.ev_idem, this, m]

def pe (σ : k →+* ℂ) : Af k →+* ℂ_[p] := (exists_ringHom_padicEmb_norm_le_one X σ).choose

theorem padicEmb_eq_padicEmbHom (σ) : padicEmb X.ι σ = pe X σ := (exists_ringHom_padicEmb_norm_le_one X σ).choose_spec.1
theorem padicEmbHom_algebraMap (σ a) : pe X σ (algebraMap k _ a) = X.ι (σ a) := (exists_ringHom_padicEmb_norm_le_one X σ).choose_spec.2.1 a
theorem norm_padicEmbHom_le_one (σ) (h : z ∈ Ad.integralFiniteAdeles₈ k) : ‖pe X σ z‖ ≤ 1 := (exists_ringHom_padicEmb_norm_le_one X σ).choose_spec.2.2.1 z h
theorem padicEmbHom_idem_conn (hX : X.mixed = ∅) (σ) : pe X σ (idem X.conn) = if σ ∈ X.Φ then 1 else 0 := (exists_ringHom_padicEmb_norm_le_one X σ).choose_spec.2.2.2 hX
@[fun_prop] theorem continuous_padicEmbHom (σ) : Continuous (pe X σ) := padicEmb_eq_padicEmbHom X σ ▸ Ad.continuous_padicEmb _ _
theorem padicEmbHom_unit_ne_zero (σ) (b : (Af k)ˣ) : pe X σ b ≠ 0 := (b.isUnit.map _).ne_zero

theorem idem_mul_mem : idem P * z ∈ Ad.integralFiniteAdeles₈ k ↔ ∀ w ∈ P, val w z ≤ 1 :=
  forall_congr' fun w => by by_cases h : w ∈ P <;> simp [Ad.val_eq, Ad.ev_idem, h]

theorem idem_mem (P : Set (Pl k)) : idem P ∈ Ad.integralFiniteAdeles₈ k := mul_one (idem P) ▸ idem_mul_mem.2 (by simp)

theorem idem_mul_of {Q} (h : Q ⊆ P) : idem P * idem Q = idem Q := Ad.ev_ext fun w => by
  by_cases m : w ∈ Q
  · simp [Ad.ev_idem, m, h m]
  · simp [Ad.ev_idem, m]

theorem idem_diff {Q} (h : Q ⊆ P) : idem (P \ Q) = idem P - idem Q := Ad.ev_ext fun w => by
  by_cases m : w ∈ Q
  · simp [Ad.ev_idem, m, h m]
  · by_cases n : w ∈ P <;> simp [Ad.ev_idem, m, n]

theorem psi_eq_one_of_integral (h : z ∈ Ad.integralFiniteAdeles₈ k) : psi k z = 1 :=
  Ad.of_dense denseRange_algebraMap Ad.isOpen_integral_finiteAdeles₂ (psi_const.isClosed_fiber 1) (fun a m => by
    obtain ⟨a, rfl⟩ := Ad.of_alg_mem m
    exact (Ad.psi_spec.2 _).trans (Ad.eQ_eq_one.2 ⟨_, Algebra.coe_trace_int a⟩)) h

theorem norm_pe_le_one_of_psi_eq_one (σ) (h : ∀ t ∈ Ad.integralFiniteAdeles₈ k, psi k (z * t) = 1) : ‖pe X σ z‖ ≤ 1 := by
  obtain ⟨a, m⟩ := Ad.approx z
  have d : a ∈ Submodule.traceDual ℤ ℚ (1 : Submodule (𝓞 k) k) := Submodule.mem_traceDual.2 fun t ht => by
    obtain ⟨t, rfl⟩ := Submodule.mem_one.1 ht
    have := h _ (Ad.alg_mem t)
    rw [← sub_add_cancel z (algebraMap k _ a), add_mul, AddChar.map_add_eq_mul, psi_eq_one_of_integral (mul_mem m (Ad.alg_mem t)), one_mul, ← map_mul,
      Ad.psi_spec.2] at this
    exact Ad.eQ_eq_one.1 this
  obtain ⟨c, hc⟩ := Submodule.mem_one.1 ((coeSubmodule_differentIdeal ℤ ℚ (L := k) (𝓞 k)).le ⟨_, discr_mem_differentIdeal k (𝓞 k), rfl⟩ a d)
  have n : ‖(discr k : ℂ_[p])‖ = 1 := by
    rw [← map_intCast (algebraMap ℚ_[p] ℂ_[p]), norm_algebraMap']
    exact (Padic.norm_int_le_one _).antisymm (not_lt.1 (mt Padic.norm_intCast_lt_one_iff.1 X.unr))
  have := norm_padicEmbHom_le_one X σ (add_mem (mul_mem (intCast_mem _ (discr k)) m) (Ad.alg_mem c))
  rw [show (c : k) = discr k * a from hc] at this
  simpa [mul_sub, n] using this

variable (P) in
structure Tamely : Prop where
  le : X.conn ⊆ P
  den : ∀ z : Af k, ∃ l : ℕ, ¬ p ∣ l ∧ ∀ w ∈ P \ X.conn, val w (l * z) ≤ 1

theorem tamely {w : Pl k} (h : w ∈ X.mult) : Tamely X (insert w X.conn) := by
  refine ⟨subset_insert _ _, fun z => ?_⟩
  have hp : p.Prime := Fact.out
  by_cases m : w ∈ X.conn
  · exact ⟨1, hp.not_dvd_one, by simp [m]⟩
  have np : (p : 𝓞 k) ∉ w.asIdeal := fun a => ((exists_induces X.ι w).2 a).elim fun σ i => h σ (fun s => m ⟨σ, s, i⟩) i
  obtain ⟨j, hj⟩ := ((Ad.tendsto_factorial.mul_const z).eventually_mem (Ad.isOpen_integral_finiteAdeles₂.mem_nhds (by simp))).exists
  obtain ⟨e, l, n, eq⟩ := Nat.exists_eq_pow_mul_and_not_dvd j.factorial_ne_zero p hp.ne_one
  refine ⟨l, n, fun v hv => ?_⟩
  obtain rfl := hv.1.resolve_right hv.2
  have one : val v (p : Af k) = 1 := (Ad.val_nat p).trans
    ((v.valuation_le_one (K := k) p).antisymm (not_lt.1 (mt (v.valuation_lt_one_iff_mem (K := k) _).1 np)))
  simpa [eq, one] using hj v

variable {X}

theorem Tamely.psi_mem (h : Tamely X P) (z) : X.ι (psi k ((idem P - idem X.conn) * z)) ∈ Witt p := by
  obtain ⟨l, n, m⟩ := h.den z
  refine Subring.le_topologicalClosure _ (Subring.subset_closure ⟨l, n, ?_⟩)
  rw [← map_pow, ← AddChar.map_nsmul_eq_pow, nsmul_eq_mul, mul_left_comm, ← idem_diff h.le, psi_eq_one_of_integral (idem_mul_mem.2 m), map_one]

theorem mem_of_le {m : ℕ} {I : Ideal (𝓞 k)} (mk : (m : k) ≠ 0) (hI : ∀ a : 𝓞 k, a ∈ I ↔ ∀ w ∈ P, w.valuation k a ≤ w.valuation k m)
    (mI : (m : 𝓞 k) ∈ I) (w : Pl k) (le : I ≤ w.asIdeal) : w ∈ P := by
  obtain ⟨a, i, b⟩ := Ad.dense_diag.exists_mem_open ((Ad.isOpen_integral_finiteAdeles₂.preimage (continuous_apply ())).inter
    (isClopen_box univ (fun _ : Unit => idem P) mk).2) ⟨_, idem_mem P, Ad.mem_box_self _ _⟩
  obtain ⟨c, e⟩ := Ad.of_alg_mem (x := a ()) i
  have b := fun v => Ad.mem_box.1 b () v trivial
  simp only [Ad.diag_apply, ← e] at b
  by_contra n
  refine w.isPrime.one_notMem (sub_sub_cancel c 1 ▸ sub_mem ((w.valuation_lt_one_iff_mem (K := k) _).1
    (lt_of_le_of_lt ?_ ((w.valuation_lt_one_iff_mem (K := k) _).2 (le mI)))) (le ((hI _).2 fun v hv => ?_)))
  · exact ((Ad.val_alg _).symm.trans (by simp only [Ad.val_eq, map_sub, Ad.ev_idem, if_neg n, sub_zero])).trans_le (b w)
  · exact ((Ad.val_alg _).symm.trans (by simp only [Ad.val_eq, map_sub, Ad.ev_idem, if_pos hv, map_one])).trans_le (b v)

theorem absNorm_nat (X : CMTypeData k p) (l : ℕ) : (Ideal.span {(l : 𝓞 k)}).absNorm = (l ^ X.Φ.card) ^ 2 := by
  have := X.isCM
  rw [Ideal.absNorm_span_singleton, ← map_natCast (algebraMap ℤ (𝓞 k)), Algebra.norm_algebraMap, RingOfIntegers.rank, X.card_Φ,
    IsTotallyComplex.finrank k]
  simp [← pow_mul, mul_comm]

theorem absNorm_conn (hX : X.mixed = ∅) {m : ℕ} {I : Ideal (𝓞 k)} (mI : (m : 𝓞 k) ∈ I) (ov : ∀ w : Pl k, I ≤ w.asIdeal → w ∈ X.conn) :
    I.absNorm ∣ m ^ X.Φ.card := by
  have := X.isCM
  obtain ⟨c, hc⟩ : ∃ c : 𝓞 k ≃+* 𝓞 k, ∀ (σ : k →+* ℂ) a, σ (c a) = conjugate σ a :=
    ⟨(IsCMField.ringOfIntegersComplexConj k).toRingEquiv, fun σ a => IsCMField.complexEmbedding_complexConj k σ a⟩
  have co : I ⊔ I.map c = ⊤ := by_contra fun n => by
    obtain ⟨M, mx, le⟩ := Ideal.exists_le_maximal _ n
    obtain ⟨σ, s, i⟩ := ov ⟨M, mx.isPrime, NeZero.ne M⟩ (le_sup_left.trans le)
    obtain ⟨w, j, -⟩ := existsUnique_induces X.ι (conjugate σ)
    exact hX.subset ⟨ov w fun a ha => (j a).2 (hc σ a ▸ (i _).1 (le (Ideal.mem_sup_right (Ideal.mem_map_of_mem c ha)))), _,
      fun t => (X.type σ).1 t s, j⟩
  have := Ideal.absNorm_dvd_absNorm_of_le ((Ideal.span_singleton_le_iff_mem (I ⊓ I.map c)).2 ⟨mI, map_natCast c m ▸ Ideal.mem_map_of_mem c mI⟩)
  rwa [← Ideal.mul_eq_inf_of_coprime co, map_mul, absNorm_nat X, ← show I.absNorm = (I.map c).absNorm from
    Nat.card_congr (Ideal.quotientEquiv I (I.map c) c rfl).toEquiv, ← sq, Nat.pow_dvd_pow_iff two_ne_zero] at this

theorem Tamely.small (h : Tamely X P) {m : k} (mk : m ≠ 0) :
    ∃ l : ℕ, ¬ p ∣ l ∧ ∀ w ∈ P \ X.conn, w.valuation k l ≤ w.valuation k m := by
  refine (h.den (algebraMap k (Af k) m⁻¹)).imp fun l h => ⟨h.1, fun w hw => ?_⟩
  have := h.2 w hw
  rwa [map_mul, Ad.val_nat, Ad.val_alg, map_inv₀, mul_inv_le_iff₀ ((w.valuation k).pos_iff.2 mk), one_mul] at this

theorem absNorm_dvd (X : CMTypeData k p) {l : ℕ} {I J : Ideal (𝓞 k)} (le : ∀ a ∈ I, (l : 𝓞 k) * a ∈ J) :
    J.absNorm ∣ (l ^ X.Φ.card) ^ 2 * I.absNorm := by
  rw [← absNorm_nat X, ← map_mul]
  exact Ideal.absNorm_dvd_absNorm_of_le (Ideal.span_singleton_mul_le_iff.2 le)

theorem Tamely.vol_mem (h : Tamely X P) (hX : X.mixed = ∅) {m : ℕ} (m0 : m ≠ 0) :
    X.ι ((∏ᶠ w ∈ P, FinitePlace.mk w (m : k) : ℝ) : ℂ) * m ^ X.Φ.card ∈ Witt p := by
  have mk : (m : k) ≠ 0 := Nat.cast_ne_zero.2 m0
  obtain ⟨I, hI, -⟩ := Ad.exists_ideal X.conn (m := m) (Nat.cast_ne_zero.2 m0)
  obtain ⟨J, hJ, vol⟩ := Ad.exists_ideal P (m := m) (Nat.cast_ne_zero.2 m0)
  rw [show ((m : 𝓞 k) : k) = m from rfl] at vol
  have mI : (m : 𝓞 k) ∈ I := (hI _).2 fun _ _ => le_rfl
  have d1 := absNorm_conn hX mI (mem_of_le mk hI mI)
  obtain ⟨l, n, hl⟩ := h.small mk
  have le : ∀ a ∈ I, (l : 𝓞 k) * a ∈ J := fun a ha => by
    rw [hJ]; intro w hw
    obtain c | c := Classical.em (w ∈ X.conn)
    · exact (Ad.v_dvd (w := w) (dvd_mul_left a (l : 𝓞 k))).trans ((hI a).1 ha w c)
    exact (Ad.v_dvd (w := w) (dvd_mul_right (l : 𝓞 k) a)).trans (hl w ⟨hw, c⟩)
  obtain ⟨q, hq⟩ := (absNorm_dvd X le).trans (mul_dvd_mul_left _ d1)
  obtain ⟨u, hu⟩ := (Witt.dvd_iff (a := (l : Witt p)) (b := 1)).2 (by simpa using mt (Ad.norm_nat (p := p)).1 n)
  generalize (∏ᶠ w ∈ P, FinitePlace.mk w (m : k) : ℝ) = V at vol
  have e1 : X.ι V * J.absNorm = 1 := by simpa using congrArg (fun r : ℝ => X.ι r) vol
  have e2 : ((l : ℂ_[p]) ^ X.Φ.card) ^ 2 * m ^ X.Φ.card = J.absNorm * q := by exact_mod_cast hq
  have e3 : ((l * u.1) ^ X.Φ.card) ^ 2 = 1 := by rw [← show 1 = l * u.1 from congrArg Subtype.val hu]; simp
  suffices X.ι V * m ^ X.Φ.card = (u.1 ^ X.Φ.card) ^ 2 * q by rw [this]; exact mul_mem (pow_mem (pow_mem u.2 _) 2) (natCast_mem _ q)
  linear_combination (u.1 ^ X.Φ.card) ^ 2 * (q * e1 + X.ι V * e2) - X.ι V * m ^ X.Φ.card * e3

end ArtinSoluble.Z.K.Katz
