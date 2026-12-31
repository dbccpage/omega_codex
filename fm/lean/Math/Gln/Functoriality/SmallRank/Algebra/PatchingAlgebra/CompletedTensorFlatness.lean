import Gln.Functoriality.SmallRank.Algebra.PatchingAlgebra.Defs
import Gln.ForMathlib.Compatibility.ShortNames
import Gln.Functoriality.SmallRank.Algebra.Ultrapatching.Ultralimits
section

open scoped TensorProduct
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing LocalLiftingRing.A IsLocalRing PolarisedDeformation.ca1

namespace PolarisedDeformation.ca2
variable {l : ℕ} [Fact l.Prime] {E : Cf l}

theorem valuationRing_integers₂ : ValuationRing (OE E) := ValuationRing.iff_dvd_total.2 ⟨fun a b => by
  by_cases ha : (a : Ql l) = 0
  · exact .inr (by rw [show a = 0 from Subtype.ext ha]; exact dvd_zero _)
  by_cases hb : (b : Ql l) = 0
  · exact .inl (by rw [show b = 0 from Subtype.ext hb]; exact dvd_zero _)
  exact (le_total _ _).imp (dvd_of_norm ha) (dvd_of_norm hb)⟩
theorem ps_ex {σ : Type} [Finite σ] (A : CompleteNoetherianLocalAlgebra E) (a : σ → A.R) (ha : ∀ i, a i ∈ maximalIdeal A.R) :
    ∃ f : MvPowerSeries σ (OE E) →ₐ[OE E] A.R, ∀ i, f (.X i) = a i := by
  have := A.complete
  obtain ⟨f, h1, h2⟩ := Ultrapatching.exists_lift (maximalIdeal A.R) (algebraMap (OE E) A.R) a ha
  exact ⟨⟨f, h1⟩, h2⟩
theorem X_mem (fd : FiniteDimensional ℚ_[l] E) {σ : Type} [Finite σ] (i : σ) :
    (MvPowerSeries.X i : (mvPowerSeriesCompleteLocal fd σ).R) ∈ maximalIdeal (mvPowerSeriesCompleteLocal fd σ).R := mem_max.2 (by simp)
theorem ps_ext (fd : FiniteDimensional ℚ_[l] E) {σ : Type} [Finite σ] {A : CompleteNoetherianLocalAlgebra E}
    {f f' : MvPowerSeries σ (OE E) →ₐ[OE E] A.R} (h : ∀ i, f (.X i) = f' (.X i)) : f = f' := by
  have := A.complete
  exact AlgHom.coe_ringHom_injective (Ultrapatching.ringHom_ext_of_hausdorff (maximalIdeal A.R)
    (fun a => (f.commutes a).trans (f'.commutes a).symm) h
    fun i => map_max (R := mvPowerSeriesCompleteLocal fd σ) f (X_mem fd i))
theorem dom_ps (fd : FiniteDimensional ℚ_[l] E) (σ : Type) :
    IsDomain (Ql l ⊗[OE E] MvPowerSeries σ (OE E)) := by
  have := noethO fd
  have := valuationRing_integers₂ (E := E)
  have : IsDomain (MvPowerSeries σ (Ql l)) := NoZeroDivisors.to_isDomain _
  let ψ : Ql l ⊗[OE E] MvPowerSeries σ (OE E) →ₐ[OE E] MvPowerSeries σ (Ql l) :=
    Algebra.TensorProduct.lift (IsScalarTower.toAlgHom _ _ _)
      (MvPowerSeries.mapAlgHom (Algebra.ofId _ _)) fun _ _ => Commute.all _ _
  refine Function.Injective.isDomain ψ ((injective_iff_map_eq_zero ψ).2 fun t ht => ?_)
  obtain ⟨J, hJ, y, rfl⟩ := Submodule.exists_fg_le_eq_rTensor_subtype t
  have := Module.Finite.iff_fg.2 hJ
  have : IsPrincipalIdealRing (OE E) := inferInstance
  have : Module.IsTorsionFree (OE E) (Ql l) := .of_smul_eq_zero fun a b h =>
    (mul_eq_zero.1 h).imp_left Subtype.ext
  have : Module.Free (OE E) J := Module.free_of_finite_type_torsion_free'
  let b := Module.Free.chooseBasis (OE E) J
  obtain ⟨c, rfl⟩ := TensorProduct.eq_repr_basis_left b y
  have h1 : ∀ n, ∑ i, MvPowerSeries.coeff n (c i) • b i = 0 := fun n => Subtype.ext (by
    have := congrArg (MvPowerSeries.coeff n) ht
    rw [Finsupp.sum_fintype _ _ (by simp)] at this
    rw [map_sum, map_sum, map_sum, map_zero] at this
    rw [Submodule.coe_sum]
    refine Eq.trans (Finset.sum_congr rfl fun i _ => ?_) this
    rw [LinearMap.rTensor_tmul, Algebra.TensorProduct.lift_tmul]
    change _ = MvPowerSeries.coeff n (MvPowerSeries.C (b i : Ql l) *
      MvPowerSeries.map (algebraMap (OE E) (Ql l)) (c i))
    rw [MvPowerSeries.coeff_C_mul, MvPowerSeries.coeff_map, mul_comm]
    rfl)
  have : c = 0 := Finsupp.ext fun i => MvPowerSeries.ext fun n => by
    simpa using Fintype.linearIndependent_iff.mp b.linearIndependent _ (h1 n) i
  simp [this]

theorem nilp {S R : Type} [CommRing S] [CommRing R] [IsLocalRing S] [IsLocalRing R] (φ : S →+* R)
    {q : Ideal R} (hq : q.IsPrime) (h : maximalIdeal S ≤ q.comap φ) {t : R}
    (ht : t ∈ maximalIdeal R) {p : Polynomial S} (hp : p.Monic) (h1 : p.eval₂ φ t ∈ q) : t ∈ q := by
  by_contra h2
  have : Nontrivial (S ⧸ q.comap φ) := Ideal.Quotient.nontrivial_iff.2 (Ideal.comap_ne_top _ hq.ne_top)
  obtain ⟨i, h3, h4⟩ := Ideal.exists_coeff_mem_comap_sdiff_comap_of_root_mem_sdiff
    (le_maximalIdeal hq.ne_top) ⟨ht, h2⟩ (hp.map _).ne_zero h1
  exact h4 (h (le_maximalIdeal (Ideal.comap_ne_top _ (maximalIdeal.isMaximal R).ne_top) h3))
theorem gen_top (B : CompleteNoetherianLocalAlgebra E) (W : Subalgebra (OE E) B.R) [Module.Finite W B.R]
    (h : ∀ I : Ideal B.R, (∀ w ∈ W, w ∈ maximalIdeal B.R → w ∈ I) → maximalIdeal B.R ≤ I)
    (b : B.R) : b ∈ W := by
  have : IsLocalRing W := (algebraMap W B.R).domain_isLocalRing
  have h1 := h ((maximalIdeal W).map (algebraMap W B.R)) fun w hw hm =>
    Ideal.mem_map_of_mem (algebraMap W B.R) ((mem_maximalIdeal (⟨w, hw⟩ : W)).2
      fun hu => hm (hu.map (algebraMap W B.R)))
  have h2 : (⊤ : Submodule W B.R) ≤ 1 := Submodule.le_of_le_smul_of_le_jacobson_bot
    Module.Finite.fg_top (maximalIdeal_le_jacobson _) fun b _ => by
      obtain ⟨o, ho⟩ := B.res b
      refine Submodule.mem_sup.2 ⟨_, Submodule.mem_one.2 ⟨algebraMap _ _ o, rfl⟩, _, ?_,
        add_sub_cancel _ _⟩
      rw [Ideal.smul_top_eq_map]
      exact h1 ho
  obtain ⟨w, rfl⟩ := Submodule.mem_one.1 (h2 (Submodule.mem_top (x := b)))
  exact w.2
theorem mem_van {A : CompleteNoetherianLocalAlgebra E} {Z : Set (Pt A)} {r : A.R} : r ∈ van A Z ↔ ∀ z ∈ Z, z r = 0 := by
  simp [van]
theorem van_le {A : CompleteNoetherianLocalAlgebra E} {Z : Set (Pt A)} (h : Z.Nonempty) : van A Z ≤ maximalIdeal A.R :=
  le_maximalIdeal fun e => h.elim fun z hz => by simpa using mem_van.1 (e.ge (Submodule.mem_top (x := 1))) z hz
theorem bar_tmul {A : Type} [CommRing A] [Algebra (OE E) A] (x : A →ₐ[OE E] Ql l) (a : Ql l) (r : A) :
    bar x (a ⊗ₜ r) = a * x r := by simp [bar]

section
variable {ι : Type} {Rv : ι → CompleteNoetherianLocalAlgebra E} {R : CompleteNoetherianLocalAlgebra E} {f : ∀ v, (Rv v).R →ₐ[OE E] R.R}
theorem sepReg (hm : maximalIdeal R.R ≤ loI f (fun _ => maximalIdeal _) ⊔ lam R) (z₀ : Pt R) (v : ι)
    (c : Ql l ⊗[OE E] R.R) : ∃ c' : Ql l ⊗[OE E] (Rv v).R, ∀ z : Pt R,
      (∀ w ≠ v, z.comp (f w) = z₀.comp (f w)) → bar z c = bar (z.comp (f v)) c' := by
  let Z : Set (Pt R) := {z | ∀ w ≠ v, z.comp (f w) = z₀.comp (f w)}
  let W : Subalgebra (OE E) R.R :=
    { carrier := {r | ∃ c', ∀ z ∈ Z, z r = bar (z.comp (f v)) c'}
      mul_mem' := fun ⟨a, ha⟩ ⟨b, hb⟩ => ⟨a * b, fun z hz => by simp [ha z hz, hb z hz]⟩
      add_mem' := fun ⟨a, ha⟩ ⟨b, hb⟩ => ⟨a + b, fun z hz => by simp [ha z hz, hb z hz]⟩
      algebraMap_mem' := fun o => ⟨1 ⊗ₜ algebraMap _ _ o, fun z _ => by
        rw [bar_tmul, one_mul, AlgHom.commutes, AlgHom.commutes]⟩ }
  have hW : ∀ w a, f w a ∈ W := fun w a => by
    by_cases e : w = v
    · subst e
      exact ⟨1 ⊗ₜ a, fun z _ => by simp [bar_tmul]⟩
    · exact ⟨z₀ (f w a) ⊗ₜ 1, fun z hz => by simpa [bar_tmul] using AlgHom.congr_fun (hz w e) a⟩
  let B := quotientCompleteLocal R (van R Z) (van_le ⟨z₀, fun _ _ => rfl⟩)
  let π : R.R →ₐ[OE E] B.R := Ideal.Quotient.mkₐ (OE E) _
  have hπ : ∀ q : Ideal B.R, (∀ w, ∀ a ∈ maximalIdeal (Rv w).R, π (f w a) ∈ q) → lam B ≤ q →
      maximalIdeal B.R ≤ q := fun q h1 h2 => (quot_max R _ _).le.trans
    (Ideal.map_le_iff_le_comap.2 (hm.trans (sup_le (iSup_le fun w => Ideal.map_le_iff_le_comap.2
      (h1 w)) (Ideal.map_le_iff_le_comap.1 ((lam_map π).le.trans h2)))))
  have fin := fin_hom (π.comp (f v)) fun q hq h => by
    have h2 : lam B ≤ q := (lam_map _).ge.trans ((Ideal.map_mono lam_le).trans h)
    refine hπ q (fun w a ha => ?_) h2
    by_cases e : w = v
    · subst e
      exact h (Ideal.mem_map_of_mem _ ha)
    obtain ⟨p, hp, h3⟩ := integral_of_norm (E := E) (pt_le R z₀ (f w a))
    refine nilp (algebraMap (OE E) B.R) hq (Ideal.map_le_iff_le_comap.1 (lam_eq.ge.trans h2))
      (map_max π (map_max _ ha)) hp ?_
    have : Polynomial.aeval (f w a) p ∈ van R Z := mem_van.2 fun z hz => by
      rw [← Polynomial.aeval_algHom_apply, show z (f w a) = _ from AlgHom.congr_fun (hz w e) a]
      exact h3
    rw [← Polynomial.aeval_def, Polynomial.aeval_algHom_apply,
      show π _ = 0 from Ideal.Quotient.eq_zero_iff_mem.2 this]
    exact q.zero_mem
  have : Module.Finite (W.map π) B.R := RingHom.finite_algebraMap.1 (.of_comp_finite
    (f := ((π.comp (f v)).codRestrict (W.map π) fun a => ⟨_, hW v a, rfl⟩).toRingHom) fin)
  have top : ∀ r, r ∈ W := fun r => by
    obtain ⟨w, ⟨c', hw⟩, e⟩ := gen_top B (W.map π) (fun I hI => hπ I (fun w a ha =>
      hI _ ⟨_, hW w a, rfl⟩ (map_max π (map_max _ ha))) (Ideal.span_le.2 fun _ ⟨o, ho, e⟩ =>
        e ▸ hI _ (algebraMap_mem _ o) (B.lam o ho))) (π r)
    refine ⟨c', fun z hz => (hw z hz).symm ▸ ?_⟩
    have := mem_van.1 (Ideal.Quotient.eq.1 e) z hz
    rw [map_sub, sub_eq_zero, hw z hz] at this
    rw [← this, hw z hz]
  induction c with
  | zero => exact ⟨0, by simp⟩
  | tmul a r => exact (top r).elim fun c' h => ⟨a • c', fun z hz => by
      rw [bar_tmul, h z hz, map_smul, smul_eq_mul]⟩
  | add a b ha hb => exact ha.elim fun a' ha => hb.elim fun b' hb => ⟨a' + b', fun z hz => by
      rw [map_add, map_add, ha z hz, hb z hz]⟩
end
end PolarisedDeformation.ca2
end
section

open scoped TensorProduct
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing LocalLiftingRing.A IsLocalRing PolarisedDeformation.ca1 Filter

namespace PolarisedDeformation.ca2
variable {l : ℕ} [Fact l.Prime] {E : Cf l}

theorem flat_of {B : Type} [CommRing B] [Algebra (OE E) B] (h : ∀ b : B, l * b = 0 → b = 0) :
    Module.Flat (OE E) B := by
  have := valuationRing_integers₂ (E := E)
  refine Module.Flat.flat_iff_torsion_eq_bot_of_isBezout.2 (eq_bot_iff.2 fun b ⟨o, ho⟩ => ?_)
  have h0 : (o.1 : Ql l) ≠ 0 := fun e => nonZeroDivisors.coe_ne_zero o (Subtype.ext e)
  obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one (norm_pos_iff.2 h0) (norm_l (l := l))
  obtain ⟨c, hc⟩ := dvd_of_norm (b := (l : OE E) ^ N) h0 (by simpa using hN.le)
  have h1 : (l : B) ^ N * b = 0 := by
    rw [← map_natCast (algebraMap (OE E) B), ← map_pow, hc, ← Algebra.smul_def, mul_comm, mul_smul,
      show o.1 • b = 0 from ho, smul_zero]
  clear hN hc
  induction N with
  | zero => simpa using h1
  | succ N ih => exact ih (h _ (by rw [← h1]; ring))

theorem tens (A B : CompleteNoetherianLocalAlgebra E) [Finite A.R]
    (hA : ∀ a ∈ maximalIdeal A.R, IsNilpotent a) (hB : ∀ b : B.R, l * b = 0 → b = 0) :
    ∃ (C : CompleteNoetherianLocalAlgebra E) (i : A.R →ₐ[OE E] C.R) (j : B.R →ₐ[OE E] C.R), ∀ (D : CompleteNoetherianLocalAlgebra E)
      (a : A.R →ₐ[OE E] D.R) (b : B.R →ₐ[OE E] D.R), ∃ θ : C.R →ₐ[OE E] D.R,
      θ.comp i = a ∧ θ.comp j = b ∧
        ((∀ k : A.R, l * k = 0 → a k = 0) → ∀ c : C.R, l * c = 0 → θ c = 0) := by
  let T := B.R ⊗[OE E] A.R
  have : IsNoetherianRing T := Algebra.FiniteType.isNoetherianRing B.R T
  have : Nontrivial T := by
    let : Algebra (OE E) (kl l) := (rs E).toAlgebra
    exact (Algebra.TensorProduct.productMap (R := OE E) (S := kl l) ⟨rr B, residueMap_algebraMap₃ B⟩
      ⟨rr A, residueMap_algebraMap₃ A⟩).domain_nontrivial
  let i : A.R →ₐ[OE E] T := Algebra.TensorProduct.includeRight
  let J := (maximalIdeal B.R).map (algebraMap B.R T)
  let M := (maximalIdeal A.R).map i ⊔ J
  have lm : ∀ o : OE E, ‖(o : Ql l)‖ < 1 → algebraMap _ T o ∈ M := fun o ho =>
    Ideal.mem_sup_left (i.commutes o ▸ Ideal.mem_map_of_mem i (A.lam o ho))
  have res : ∀ t : T, ∃ o : OE E, t - algebraMap _ _ o ∈ M := fun t => by
    induction t using CompatibilityTheory.TensorProduct.induction_on with
    | zero => exact ⟨0, by simp⟩
    | add a b ha hb =>
      obtain ⟨a', ha⟩ := ha
      obtain ⟨b', hb⟩ := hb
      exact ⟨a' + b', by convert add_mem ha hb using 1; rw [map_add]; ring⟩
    | tmul b a =>
      obtain ⟨o, ho⟩ := A.res a
      obtain ⟨o', ho'⟩ := B.res b
      refine ⟨o * o', ?_⟩
      convert add_mem (M.mul_mem_left (algebraMap _ _ b) (Ideal.mem_sup_left
        (Ideal.mem_map_of_mem i ho))) (M.mul_mem_left (algebraMap _ _ o) (Ideal.mem_sup_right
        (Ideal.mem_map_of_mem (algebraMap B.R T) ho'))) using 1
      rw [map_sub, map_sub, i.commutes, ← IsScalarTower.algebraMap_apply, map_mul,
        show b ⊗ₜ[OE E] a = algebraMap B.R T b * i a by simp [i, T]]
      ring
  have rad : M ≤ J.radical := sup_le (Ideal.map_le_iff_le_comap.2 fun a ha =>
    let ⟨n, h⟩ := (hA a ha).map i; ⟨n, h ▸ J.zero_mem⟩) Ideal.le_radical
  have key : ∀ N : Ideal T, N.IsMaximal → N = M := fun N hN => by
    have h1 : J ≤ N := Ideal.map_le_iff_le_comap.2 (eq_maximalIdeal
      (CompatibilityTheory.Ideal.isMaximal_comap_of_isIntegral_of_isMaximal (R := B.R) N)).ge
    have h2 : M ≤ N := rad.trans (hN.isPrime.radical_le_iff.2 h1)
    refine le_antisymm (fun t ht => ?_) h2
    obtain ⟨o, ho⟩ := res t
    have h3 : o ∈ maximalIdeal (OE E) := fun hu => hN.ne_top
      (N.eq_top_of_isUnit_mem (by simpa using N.sub_mem ht (h2 ho)) (hu.map (algebraMap _ T)))
    simpa using M.add_mem ho (lm o (mem_lam.1 h3))
  obtain ⟨N, hN⟩ := Ideal.exists_maximal T
  have : IsLocalRing T := .of_unique_max_ideal ⟨N, hN, fun N' h' => (key _ h').trans (key _ hN).symm⟩
  have e : maximalIdeal T = M := key _ (maximalIdeal.isMaximal T)
  have := B.complete
  have : IsPrecomplete J T := IsPrecomplete.map_algebraMap_iff.2 (prec_fin _)
  obtain ⟨k, hk⟩ := Ideal.exists_pow_le_of_le_radical_of_fg rad (Ideal.fg_of_isNoetherianRing _)
  have : IsPrecomplete (maximalIdeal T) T :=
    e ▸ prec_cof k ((Ideal.pow_le_pow_right k.le_succ).trans hk) le_sup_right
  refine ⟨{ R := T, complete := ⟨⟩, res := e ▸ res, lam := e ▸ lm }, i,
    Algebra.TensorProduct.includeLeft, fun D a b => ⟨Algebra.TensorProduct.productMap b a,
    Algebra.TensorProduct.productMap_right b a, Algebra.TensorProduct.productMap_left b a,
    fun h (c : T) hc => ?_⟩⟩
  have := flat_of (E := E) hB
  obtain ⟨y, rfl⟩ := (Module.Flat.lTensor_exact B.R
    (LinearMap.exact_subtype_ker_map ((l : OE E) • LinearMap.id (M := A.R))) c).1 (by
      rw [LinearMap.lTensor_smul, LinearMap.lTensor_id, LinearMap.smul_apply, Algebra.smul_def,
        map_natCast]; exact hc)
  clear hc
  induction y with
  | zero => exact map_zero _
  | add x y hx hy => rw [map_add]; exact (map_add _ _ _).trans (by rw [hx, hy, add_zero])
  | tmul x y =>
    have := h y (by simpa [Algebra.smul_def] using y.2)
    exact (Algebra.TensorProduct.productMap_apply_tmul b a x y).trans (by rw [this, mul_zero])

theorem artin_rees_maximalIdeal_pow (fd : FiniteDimensional ℚ_[l] E) (A : CompleteNoetherianLocalAlgebra E) (h : ∀ a : A.R, l * a = 0 → a = 0)
    (m : ℕ) : ∃ n, ∀ a : A.R, l * a ∈ maximalIdeal A.R ^ (m + n) → a ∈ maximalIdeal A.R ^ m := by
  by_contra! H
  choose a h1 h2 using H
  obtain ⟨L, hL⟩ := ulim fd A a
  have := A.complete
  obtain rfl : L = 0 := h _ (haus_eq (I := maximalIdeal A.R) fun n => by
    obtain ⟨N, h3, h4⟩ := ((hL n).and
      ((eventually_ge_atTop n).filter_mono Nat.hyperfilter_le_atTop)).exists
    have := add_mem (Ideal.mul_mem_left _ (l : A.R) h3)
      (Ideal.pow_le_pow_right (h4.trans (Nat.le_add_left N m)) (h1 N))
    simpa [mul_sub] using this)
  obtain ⟨N, h3⟩ := (hL m).exists
  exact h2 N (by simpa using h3)

theorem ell_torsionFree_of_isCop (fd : FiniteDimensional ℚ_[l] E) (g : ℕ) (ι : Type) [Finite ι] :
    ∀ (Rv : ι → CompleteNoetherianLocalAlgebra E) R f x, IsCop Rv g R f x → (∀ v (a : (Rv v).R), l * a = 0 → a = 0) →
      ∀ r : R.R, l * r = 0 → r = 0 := by
  induction ι using Finite.induction_empty_option with
  | of_equiv e ih =>
    refine fun Rv R f x h hv => ih (fun a => Rv (e a)) R (fun a => f (e a)) x
      ⟨h.mem, fun A fA a ha => ?_⟩ fun a => hv _
    let P := fun b => (Rv b).R →ₐ[OE E] A.R
    obtain ⟨φ, ⟨h1, h2⟩, h3⟩ := h.up A (e.piCongrLeft P fA) a ha
    refine ⟨φ, ⟨fun v => (h1 _).trans (e.piCongrLeft_apply_apply P fA v), h2⟩,
      fun φ' h => h3 φ' ⟨fun v => ?_, h.2⟩⟩
    obtain ⟨v, rfl⟩ := e.surjective v
    exact (h.1 v).trans (e.piCongrLeft_apply_apply P fA v).symm
  | h_empty =>
    intro Rv R f x h _ r hr
    obtain ⟨φ, ⟨-, h1⟩, -⟩ := h.up (mvPowerSeriesCompleteLocal fd (Fin g)) (·.elim) _ (X_mem fd)
    obtain ⟨ψ, h2⟩ := ps_ex R x h.mem
    have e : ψ.comp φ = AlgHom.id _ _ := (h.up R f x h.mem).unique
      ⟨(·.elim), fun i => (congrArg ψ (h1 i)).trans (h2 i)⟩ ⟨(·.elim), fun _ => rfl⟩
    have h3 : (l : (mvPowerSeriesCompleteLocal fd (Fin g)).R) * φ r = 0 := by simpa using congrArg φ hr
    have h4 : φ r = 0 := ((mul_eq_zero (M₀ := PS E g)).1 h3).resolve_left fun e => l_ne (l := l) (by
      change (l : PS E g) = 0 at e
      simpa using congrArg (fun s : PS E g => (MvPowerSeries.constantCoeff s : OE E).1) e)
    exact (AlgHom.congr_fun e r).symm.trans ((congrArg ψ h4).trans (map_zero _))
  | h_option ih =>
    intro Rv R f x h hv r hr
    obtain ⟨B, fB, xB, hB⟩ := cop_ex fd (fun v => Rv (some v)) g
    obtain ⟨b, ⟨b1, b2⟩, -⟩ := hB.up R (fun v => f (some v)) x h.mem
    have := R.complete
    refine haus_eq (I := maximalIdeal R.R) fun m => Ideal.pow_le_pow_right m.le_succ ?_
    obtain ⟨n, hn⟩ := artin_rees_maximalIdeal_pow fd (Rv none) (hv none) (m + 1)
    let A := quotientCompleteLocal (Rv none) _ (Ideal.pow_le_self (n := m + 1 + n) (by omega))
    let D := quotientCompleteLocal R _ (Ideal.pow_le_self m.succ_ne_zero)
    let p : (Rv none).R →ₐ[OE E] A.R := Ideal.Quotient.mkₐ _ _
    let π : R.R →ₐ[OE E] D.R := Ideal.Quotient.mkₐ _ _
    have hπ : ∀ r ∈ maximalIdeal (Rv none).R ^ (m + 1), π (f none r) = 0 := fun r hr =>
      Ideal.Quotient.eq_zero_iff_mem.2 (map_pow_max _ hr)
    have : Finite A.R := fin_pow fd _ _
    obtain ⟨C, i, j, hC⟩ := tens A B (fun a ha => ⟨m + 1 + n, by
      have := Ideal.pow_mem_pow ((quot_max _ _ _).le ha) (m + 1 + n)
      exact (map_mk_pow _ _).le this⟩) (ih _ B fB xB hB fun v => hv _)
    obtain ⟨θ, h1, h2, h3⟩ := hC D (Ideal.Quotient.liftₐ _ (π.comp (f none)) fun a ha =>
      hπ a (Ideal.pow_le_pow_right (by omega) ha)) (π.comp b)
    let F := fun A : CompleteNoetherianLocalAlgebra E => A.R →ₐ[OE E] C.R
    obtain ⟨ψ, ⟨h4, h5⟩, -⟩ := h.up C (fun o => Option.rec (motive := fun o => F (Rv o)) (i.comp p)
      (fun v => j.comp (fB v)) o) (fun k => j (xB k)) fun k => map_max j (hB.mem k)
    have e : θ.comp ψ = π := (h.up D (fun v => π.comp (f v)) (fun k => π (x k))
      fun k => map_max π (h.mem k)).unique ⟨fun o => by
        rw [AlgHom.comp_assoc, h4]
        cases o with
        | none => exact congrArg (AlgHom.comp · p) h1
        | some v => exact (congrArg (AlgHom.comp · (fB v)) h2).trans (congrArg π.comp (b1 v)),
      fun k => (congrArg θ (h5 k)).trans ((AlgHom.congr_fun h2 _).trans (congrArg π (b2 k)))⟩
      ⟨fun _ => rfl, fun _ => rfl⟩
    have h6 := h3 (fun k hk => by
      obtain ⟨k, rfl⟩ := Ideal.Quotient.mk_surjective k
      exact hπ k (hn k (Ideal.Quotient.eq_zero_iff_mem.1 ((map_mul p _ _).trans (by
        rw [map_natCast]; exact hk))))) (ψ r) (by simpa using congrArg ψ hr)
    rw [sub_zero]
    exact Ideal.Quotient.eq_zero_iff_mem.1 ((AlgHom.congr_fun e r).symm.trans h6)
theorem quotientEllTorsionFree_iff {A : CompleteNoetherianLocalAlgebra E} {I : Ideal A.R} (h) :
    QuotientEllTorsionFree A I ↔ ∀ a : (quotientCompleteLocal A I h).R, l * a = 0 → a = 0 := by
  refine Iff.trans ?_ (Ideal.Quotient.mk_surjective (I := I)).forall.symm
  refine forall_congr' fun a => imp_congr ?_ Ideal.Quotient.eq_zero_iff_mem.symm
  rw [← Ideal.Quotient.eq_zero_iff_mem, map_mul, map_natCast]
  rfl
end PolarisedDeformation.ca2

open PolarisedDeformation.ca2 in
theorem PolarisedDeformation.C.copFlat : PolarisedDeformation.C.CopFlat := fun l _ E ι _ Rv g R f x I fd h hI => by
  by_cases e : ∃ v, I v = ⊤
  · obtain ⟨v, e⟩ := e
    exact fun r _ => le_iSup (fun v => (I v).map (f v)) v (by rw [e, Ideal.map_top]; trivial)
  have h1 : ∀ v, I v ≤ maximalIdeal _ := fun v => le_maximalIdeal fun h => e ⟨v, h⟩
  have h2 : loI f I ≤ maximalIdeal _ :=
    iSup_le fun v => Ideal.map_le_iff_le_comap.2 fun a ha => map_max _ (h1 v ha)
  let π : R.R →ₐ[OE E] (quotientCompleteLocal R _ h2).R := Ideal.Quotient.mkₐ _ _
  let p : ∀ v, (Rv v).R →ₐ[OE E] (quotientCompleteLocal _ _ (h1 v)).R := fun v => Ideal.Quotient.mkₐ _ _
  refine (quotientEllTorsionFree_iff h2).2 (ell_torsionFree_of_isCop fd g ι (fun v => quotientCompleteLocal _ _ (h1 v)) _ (fun v => Ideal.Quotient.liftₐ _
    (π.comp (f v)) fun a ha => Ideal.Quotient.eq_zero_iff_mem.2
      (le_iSup (fun v => (I v).map (f v)) v (Ideal.mem_map_of_mem _ ha))) (fun i => π (x i))
    ⟨fun i => map_max π (h.mem i), fun A fA a ha => ?_⟩ fun v => (quotientEllTorsionFree_iff (h1 v)).1 (hI v))
  obtain ⟨φ, ⟨h3, h4⟩, h5⟩ := h.up A (fun v => (fA v).comp (p v)) a ha
  have h6 : loI f I ≤ RingHom.ker φ := iSup_le fun v => Ideal.map_le_iff_le_comap.2 fun b hb =>
    (AlgHom.congr_fun (h3 v) b).trans ((congrArg (fA v)
      (Ideal.Quotient.eq_zero_iff_mem.2 hb)).trans (map_zero _))
  exact ⟨Ideal.Quotient.liftₐ _ φ h6, ⟨fun v => Ideal.Quotient.algHom_ext _ (h3 v), h4⟩,
    fun φ' h => Ideal.Quotient.algHom_ext _ (h5 (φ'.comp π)
      ⟨fun v => congrArg (AlgHom.comp · (p v)) (h.1 v), h.2⟩)⟩
end
