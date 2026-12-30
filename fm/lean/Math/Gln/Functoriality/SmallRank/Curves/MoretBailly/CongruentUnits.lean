import Gln.Functoriality.SmallRank.Curves.DiagonalCurves.CharacterCounting
import Gln.Functoriality.SmallRank.EllipticCurves.TotallyRealModularity.ChebotarevDegreeOne
section
open NumberField IsDedekindDomain
open scoped Classical
set_option linter.unusedSectionVars false
noncomputable section
namespace MoretBaillyTheory.HeckeCharacterFromIdealChar
variable {K : Type} [Field K] [NumberField K] {M : 𝓞 K}

theorem ex_cong (hM : M ≠ 0) {I : Ideal (𝓞 K)} (hI : I ≠ ⊥)
    (h : ∀ w : HeightOneSpectrum (𝓞 K), M ∈ w.asIdeal → ¬ I ≤ w.asIdeal) : ∃ y ∈ I, y ≠ 0 ∧ M ∣ y - 1 := by
  have t : I ⊔ Ideal.span {M} = ⊤ := by
    by_contra n
    obtain ⟨m, hm, le⟩ := Ideal.exists_le_maximal _ n
    have mM : M ∈ m := le (Ideal.mem_sup_right (Ideal.mem_span_singleton_self M))
    exact h ⟨m, hm.isPrime, fun e => hM (by simpa [e] using mM)⟩ mM (le_sup_left.trans le)
  obtain ⟨y, hy, z, hz, e⟩ := Submodule.mem_sup.1 ((Ideal.eq_top_iff_one _).1 t)
  have d : M ∣ y - 1 := by
    rw [show y - 1 = -z by rw [← e]; ring]
    exact (Ideal.mem_span_singleton.1 hz).neg_right
  by_cases y0 : y = 0
  · obtain ⟨p, hp, p0⟩ := (Submodule.ne_bot_iff _).1 hI
    refine ⟨p, hp, p0, ?_⟩
    rw [y0, zero_sub, dvd_neg] at d
    exact d.trans (one_dvd _)
  · exact ⟨y, hy, y0, d⟩

theorem ex_quot (hM : M ≠ 0) {q : K} (hq : q ≠ 0)
    (h : ∀ w : HeightOneSpectrum (𝓞 K), M ∈ w.asIdeal → w.valuation K ((q - 1) / M) ≤ 1) :
    ∃ x y : 𝓞 K, x ≠ 0 ∧ y ≠ 0 ∧ M ∣ x - 1 ∧ M ∣ y - 1 ∧ (x : K) = y * q := by
  have M0 : (M : K) ≠ 0 := by simpa using hM
  let D : Ideal (𝓞 K) := (1 : Submodule (𝓞 K) K).comap (LinearMap.toSpanSingleton (𝓞 K) K q)
  have mD : ∀ d, d ∈ D ↔ ∃ x : 𝓞 K, (x : K) = d * q := fun d => by
    simp [D, Submodule.mem_one, Algebra.smul_def]
  have vi : ∀ (w : HeightOneSpectrum (𝓞 K)) (a : 𝓞 K), w.valuation K (a : K) ≤ 1 := fun w a => w.valuation_le_one a
  obtain ⟨y, hy, y0, dy⟩ := ex_cong hM (I := D) (by
    obtain ⟨a, b, hb, rfl⟩ := IsFractionRing.div_surjective (A := 𝓞 K) q
    have b0 := nonZeroDivisors.ne_zero hb
    have : (b : K) ≠ 0 := by simpa using b0
    exact (Submodule.ne_bot_iff _).2 ⟨b, (mD b).2 ⟨a, by field_simp⟩, b0⟩) fun w hw le => by
      have : w.valuation K q ≤ 1 := by
        rw [show q = 1 + M * ((q - 1) / M) by field_simp; ring]
        refine Valuation.map_add_le _ (by simp) ?_
        rw [map_mul]; exact mul_le_one' (vi w M) (h w hw)
      obtain ⟨n, d, e⟩ := w.exists_primeCompl_mul_eq_of_integer q this
      exact d.2 (le ((mD d).2 ⟨n, by rw [mul_comm]; exact e.symm⟩))
  obtain ⟨x, hx⟩ := (mD y).1 hy
  obtain ⟨z, hz⟩ := HeightOneSpectrum.mem_integers_of_valuation_le_one (R := 𝓞 K) K (y * ((q - 1) / M)) fun w => by
    by_cases hw : M ∈ w.asIdeal
    · rw [map_mul]; exact mul_le_one' (vi w y) (h w hw)
    · have : w.valuation K (M : K) = 1 := by
        exact le_antisymm (vi w M) (not_lt.1 fun c => hw ((w.valuation_lt_one_iff_mem M).1 c))
      rw [show y * ((q - 1) / M) = ((x - y : 𝓞 K) : K) / M by
        rw [show ((x - y : 𝓞 K) : K) = x - y from map_sub (algebraMap (𝓞 K) K) x y, hx]; ring, map_div₀, this, div_one]
      exact vi w _
  refine ⟨x, y, fun e => ?_, y0, ?_, dy, hx⟩
  · rw [e] at hx
    exact mul_ne_zero (by simpa using y0) hq hx.symm
  · have : x - 1 = M * z + (y - 1) := RingOfIntegers.ext (by
      have hz' : (z : K) = y * ((q - 1) / M) := hz
      show (x : K) - 1 = M * z + (y - 1)
      rw [hz', hx]; field_simp; ring)
    rw [this]; exact dvd_add (dvd_mul_right _ _) dy

theorem val_ord (w : HeightOneSpectrum (𝓞 K)) {x : 𝓞 K} (hx : x ≠ 0) :
    w.valuation K (x : K) = WithZero.exp (-(DiagonalCurves.placeOrder₃ w x : ℤ)) :=
  (w.valuation_of_algebraMap x).trans (w.intValuation_eq_exp_neg_multiplicity hx)

theorem ord_zero (w : HeightOneSpectrum (𝓞 K)) {x : 𝓞 K} (hx : x ≠ 0) : DiagonalCurves.placeOrder₃ w x = 0 ↔ x ∉ w.asIdeal := by
  rw [← w.valuation_lt_one_iff_mem (K := K), not_lt]
  change _ ↔ 1 ≤ w.valuation K (x : K)
  rw [val_ord w hx, ← WithZero.exp_zero, WithZero.exp_le_exp]; omega

theorem fin_mem {x : 𝓞 K} (hx : x ≠ 0) : {w : HeightOneSpectrum (𝓞 K) | x ∈ w.asIdeal}.Finite := by
  refine (Ideal.finite_factors (I := Ideal.span {x}) (by simpa using hx)).subset fun w hw => ?_
  exact Ideal.dvd_span_singleton.2 hw

theorem beta_ne (hM : M ≠ 0) {β : RamanujanSelberg.Pl K → ℂ} {ν : (K →+* ℂ) → ℕ}
    (h : ∀ x : 𝓞 K, x ≠ 0 → M ∣ x - 1 → ∏ᶠ w, β w ^ DiagonalCurves.placeOrder₃ w x = ∏ τ, τ x ^ ν τ) {w : RamanujanSelberg.Pl K}
    (hw : M ∉ w.asIdeal) : β w ≠ 0 := fun b0 => by
  obtain ⟨x, hx, x0, d⟩ := ex_cong hM w.ne_bot fun v hv le =>
    hw (w.isMaximal.eq_of_le v.isPrime.ne_top le ▸ hv)
  have e := h x x0 d
  rw [finprod_eq_zero _ w (by rw [b0, zero_pow fun c => (ord_zero w x0).1 c hx])
    ((fin_mem x0).subset fun v hv => by
      by_contra c
      exact hv (by simp [(ord_zero v x0).2 c]))] at e
  exact Finset.prod_ne_zero_iff.2 (fun τ _ => pow_ne_zero _ (by simpa using x0)) e.symm

theorem not_mem {x : 𝓞 K} (d : M ∣ x - 1) {w : RamanujanSelberg.Pl K} (hw : M ∈ w.asIdeal) : x ∉ w.asIdeal := fun c => by
  obtain ⟨t, ht⟩ := d
  refine w.isPrime.ne_top ((Ideal.eq_top_iff_one _).2 ?_)
  rw [show (1 : 𝓞 K) = x - M * t by rw [← ht]; ring]
  exact sub_mem c (Ideal.mul_mem_right _ _ hw)
end MoretBaillyTheory.HeckeCharacterFromIdealChar
end
end
section
open NumberField IsDedekindDomain Filter Topology
open scoped Classical
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace MoretBaillyTheory.HeckeCharacterFromIdealChar
open AutomorphicRepresentationsGL WeilDeligneTheory WeilDeligneTheory.F
open AdelicSymplecticBasics (toV Fv)
variable {K : Type} [Field K] [NumberField K] {M : 𝓞 K}

theorem norm_eq_residueCard_zpow_neg_order {v : RamanujanSelberg.Pl K} (a : (Fv K v)ˣ) : ‖a.val‖ = SymplecticTransfer.qv v ^ (-od a) := SymplecticTransfer.norm_of_val v (completion_valued_eq_exp_neg_ord₂ a)
theorem order_eq_of_norm_eq {v : RamanujanSelberg.Pl K} {a : (Fv K v)ˣ} {n : ℤ} (h : ‖a.val‖ = SymplecticTransfer.qv v ^ (-n)) : od a = n := by
  rw [norm_eq_residueCard_zpow_neg_order] at h
  exact neg_injective (zpow_right_injective₀ (SymplecticTransfer.residueCard_pos₃ v) (SymplecticTransfer.one_lt_residueCard₇ v).ne' h)
theorem finite_od_evI_ne_zero (a : IdeleGroup₃ K) : {v : RamanujanSelberg.Pl K | od (evI v a) ≠ 0}.Finite :=
  (finite_mulSupport_norm_ev a.2).subset fun v hv c => hv (order_eq_of_norm_eq (a := evI v a) (by rw [neg_zero, zpow_zero]; exact c))
theorem b_fin (b : RamanujanSelberg.Pl K → ℂˣ) (a : IdeleGroup₃ K) : (Function.mulSupport fun v => b v ^ od (evI v a)).Finite :=
  (finite_od_evI_ne_zero a).subset fun v hv c => hv (by simp [c])

def cF (b : RamanujanSelberg.Pl K → ℂˣ) : IdeleGroup₃ K →* ℂˣ := MonoidHom.mk' (fun a => ∏ᶠ v, b v ^ od (evI v a)) fun x y => by
  rw [← finprod_mul_distrib (b_fin b x) (b_fin b y)]
  simp only [map_mul, completion_ord_mul, zpow_add]
theorem cF_eq_finprod (b : RamanujanSelberg.Pl K → ℂˣ) (a) : cF b a = ∏ᶠ v, b v ^ od (evI v a) := rfl
theorem cF_eq_one_of_mem_units (b : RamanujanSelberg.Pl K → ℂˣ) {a : IdeleGroup₃ K} (h : a.2 ∈ IntegralFiniteAdeleUnits K) : cF b a = 1 :=
  finprod_eq_one_of_forall_eq_one fun v => by
    rw [order_eq_of_norm_eq (a := evI v a) (n := 0) (by rw [neg_zero, zpow_zero]; exact mem_integralFiniteAdeleUnits_iff.1 h v), zpow_zero]
theorem continuous_auxIdeleCharacter (b : RamanujanSelberg.Pl K → ℂˣ) : Continuous (cF b) := continuous_of_continuousAt_one _
  (continuousAt_const.congr (Filter.mem_of_superset ((isOpen_integralFiniteAdeleUnits.preimage continuous_snd).mem_nhds (one_mem (IntegralFiniteAdeleUnits K)))
    fun _ h => (cF_eq_one_of_mem_units b h).symm))
theorem cF_jI_eq_zpow (b : RamanujanSelberg.Pl K → ℂˣ) (v) (x : (Fv K v)ˣ) : cF b (localIdeleEmbedding₂ v x) = b v ^ od x := by
  rw [cF_eq_finprod, finprod_eq_single _ v fun w h => by
    rw [show evI w (localIdeleEmbedding₂ v x) = 1 from Units.ext (ev_update_ne h 1 _)]; simp [od]]
  rw [show evI v (localIdeleEmbedding₂ v x) = x from Units.ext (ev_update_self v 1 _)]
theorem od_evI_ratI_eq_ordW (v : RamanujanSelberg.Pl K) {x : 𝓞 K} (hx : x ≠ 0) (u : Kˣ) (e : (u : K) = x) :
    od (evI v (principalIdele₂ K u)) = DiagonalCurves.placeOrder₃ v x := completion_ord_eq_iff.2 (by
  rw [← val_ord v hx, ← e, ← HeightOneSpectrum.valuedAdicCompletion_eq_valuation']; rfl)

theorem norm_eq_one_of_norm_sub_one_lt₆ {v : RamanujanSelberg.Pl K} {x : Fv K v} (h : ‖x - 1‖ < ‖toV v (M : K)‖) : ‖x‖ = 1 := by
  have h1 : ‖x - 1‖ < 1 := h.trans_le ((LocalHarmonicAnalysis.WeilRepresentationPresentation.norm_toV_le_one_iff v _).2 (v.valuation_le_one M))
  have := IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm (x := x - 1) (y := 1) (by rw [norm_one]; exact h1.ne)
  rwa [sub_add_cancel, norm_one, max_eq_right h1.le] at this
def IdelesCongruentOne (hM : M ≠ 0) : Subgroup (IdeleGroup₃ K) where
  carrier := {a | ∀ v : RamanujanSelberg.Pl K, M ∈ v.asIdeal → ‖ev v a.2.val - 1‖ < ‖toV v (M : K)‖}
  one_mem' v _ := by simpa using hM
  mul_mem' {a b} ha hb v hv := by
    rw [Prod.snd_mul, Units.val_mul, map_mul, show ev v a.2.val * ev v b.2.val - 1 =
      ev v a.2.val * (ev v b.2.val - 1) + (ev v a.2.val - 1) by ring]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt ?_ (ha v hv))
    rw [norm_mul, norm_eq_one_of_norm_sub_one_lt₆ (ha v hv), one_mul]; exact hb v hv
  inv_mem' {a} ha v hv := by
    have e : ev v (a.2⁻¹).val * ev v a.2.val = 1 := by rw [← map_mul]; simp
    have n := congrArg (‖·‖) e
    beta_reduce at n
    rw [norm_mul, norm_eq_one_of_norm_sub_one_lt₆ (ha v hv), mul_one, norm_one] at n
    rw [Prod.snd_inv, show ev v (a.2⁻¹).val - 1 = -(ev v (a.2⁻¹).val * (ev v a.2.val - 1)) by rw [mul_sub, e]; ring,
      norm_neg, norm_mul, n, one_mul]
    exact ha v hv
theorem isOpen_congruentUnits (hM : M ≠ 0) : IsOpen (IdelesCongruentOne hM : Set (IdeleGroup₃ K)) :=
  (show (⋂ v ∈ {w : RamanujanSelberg.Pl K | M ∈ w.asIdeal}, {a : IdeleGroup₃ K | ‖ev v a.2.val - 1‖ < ‖toV v (M : K)‖}) = IdelesCongruentOne hM from
    Set.ext fun _ => Set.mem_iInter₂) ▸ ((fin_mem hM).isOpen_biInter (f := fun v => {a : IdeleGroup₃ K | ‖ev v a.2.val - 1‖ < ‖toV v (M : K)‖}) fun v _ =>
    isOpen_lt (((ev_cont v).comp (Units.continuous_val.comp continuous_snd)).sub continuous_const).norm
      continuous_const)

theorem exists_eta (hM : M ≠ 0) {β : RamanujanSelberg.Pl K → ℂ} {ν : (K →+* ℂ) → ℕ}
    (h : ∀ x : 𝓞 K, x ≠ 0 → M ∣ x - 1 → ∏ᶠ w, β w ^ DiagonalCurves.placeOrder₃ w x = ∏ τ, τ x ^ ν τ) :
    ∃ η : Hecke K, LocalCoefficients.Alg η (fun τ => ν τ) ∧ ∀ w : RamanujanSelberg.Pl K, M ∉ w.asIdeal →
      η.Unr w ∧ (η.loc w (SymplecticTransfer.unif w) : ℂ) = β w := by
  let b : RamanujanSelberg.Pl K → ℂˣ := fun w => if hw : M ∈ w.asIdeal then 1 else Units.mk0 _ (beta_ne hM h hw)
  let c : IdeleGroup₃ K →* ℂˣ := cF b * ∏ τ, R.archimedeanComponentAt τ ^ (-(ν τ : ℤ))
  have cv : ∀ a, c a = cF b a * ∏ τ, R.archimedeanComponentAt τ a ^ (-(ν τ : ℤ)) := fun a => by simp [c]
  have cc : Continuous c := (funext cv : ⇑c = _) ▸
    (continuous_auxIdeleCharacter b).mul (continuous_finsetProd _ fun τ _ => (R.iAt_cont τ).zpow _)
  have ci : ∀ (x : 𝓞 K) (u : Kˣ), (u : K) = x → M ∣ x - 1 → c (principalIdele₂ K u) = 1 := fun x u e d => by
    have x0 : x ≠ 0 := fun c => u.ne_zero (by simp [e, c])
    have e1 : (cF b (principalIdele₂ K u) : ℂ) = ∏ τ, τ x ^ ν τ := by
      rw [← h x x0 d, cF_eq_finprod, ← Units.coeHom_apply, map_finprod _ (b_fin b _)]
      refine finprod_congr fun v => ?_
      rw [od_evI_ratI_eq_ordW v x0 u e]
      by_cases hv : M ∈ v.asIdeal
      · simp [(ord_zero v x0).2 (not_mem d hv)]
      · simp [b, hv]
    have e2 : ∀ τ, (R.archimedeanComponentAt τ (principalIdele₂ K u) : ℂ) = τ x := fun τ => e ▸ R.archimedeanComponentAt_principal τ u
    apply Units.ext
    rw [cv, Units.val_mul, e1, Units.coe_prod, ← Finset.prod_mul_distrib]
    refine Finset.prod_eq_one fun τ _ => ?_
    have : τ x ≠ 0 := by simpa using x0
    rw [Units.val_zpow_eq_zpow_val, e2, zpow_neg, zpow_natCast, mul_inv_cancel₀ (pow_ne_zero _ this)]
  obtain ⟨χ, c1, c2, c3⟩ := extend_char (IdelesCongruentOne hM) (principalIdele₂ K).range (isOpen_congruentUnits hM) (c.comp (IdelesCongruentOne hM).subtype)
    (cc.comp continuous_subtype_val) (by
      rintro ⟨u, hu⟩ ⟨q, rfl⟩
      obtain ⟨x, y, x0, y0, dx, dy, e⟩ := ex_quot hM q.ne_zero fun w hw => by
        have := hu w hw
        have p := (norm_nonneg _).trans_lt this
        rw [← LocalHarmonicAnalysis.WeilRepresentationPresentation.norm_toV_le_one_iff, map_div₀, norm_div, div_le_one p, map_sub, map_one]
        exact this.le
      have x1 : (x : K) ≠ 0 := by simpa using x0
      have y1 : (y : K) ≠ 0 := by simpa using y0
      have := ci x (Units.mk0 _ x1) rfl dx
      rwa [show Units.mk0 _ x1 = Units.mk0 _ y1 * q from Units.ext e, map_mul, map_mul, ci y _ rfl dy, one_mul] at this)
  have l : ∀ w : RamanujanSelberg.Pl K, M ∉ w.asIdeal → ∀ x, χ (localIdeleEmbedding₂ w x) = b w ^ od x := fun w hw x => by
    refine (c3 ⟨localIdeleEmbedding₂ w x, fun v hv => ?_⟩).trans ?_
    · rw [show ev v (localIdeleEmbedding₂ w x).2.val = 1 from ev_update_ne (fun e : v = w => hw (e ▸ hv)) 1 _]
      simpa using hM
    · show c _ = _
      simp [cv, cF_jI_eq_zpow, R.iAt_fin _ (x := localIdeleEmbedding₂ w x) rfl]
  refine ⟨⟨χ, c1, fun q => c2 _ ⟨q, rfl⟩⟩, fun x h2 _ => ?_, fun w hw => ⟨fun u hu => ?_, ?_⟩⟩
  · refine (c3 ⟨x, fun v hv => by simpa [h2] using hM⟩).trans ?_
    show c x = _
    rw [cv, cF_eq_one_of_mem_units b (a := x) (by rw [h2]; exact one_mem _), one_mul]
  · rw [Hecke.loc_apply]
    refine (l w hw u).trans ?_
    rw [order_eq_of_norm_eq (n := 0) (by rw [neg_zero, zpow_zero]; exact hu), zpow_zero]
  · rw [Hecke.loc_apply]
    refine (congrArg Units.val (l w hw _)).trans ?_
    rw [order_eq_of_norm_eq (n := 1) (by rw [zpow_neg_one]; exact SymplecticTransfer.norm_unif w), zpow_one]
    simp [b, hw]
end MoretBaillyTheory.HeckeCharacterFromIdealChar
end
end
