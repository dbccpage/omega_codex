import Gln.ArtinConjecture.SolubleLayers.ZetaCocycles.KroneckerCocycle.DolbeaultComparison.DolbeaultVanishing
import Gln.ArtinConjecture.SolubleLayers.ZetaCocycles.KroneckerCocycle.DolbeaultComparison.RegularisedSum
import Gln.ArtinConjecture.SolubleLayers.ZetaCocycles.KroneckerCocycle.ThetaFunctions.FiniteDimension
import Gln.ArtinConjecture.SolubleLayers.ZetaCocycles.KroneckerCocycle.Fraction.ZetaPolynomials

noncomputable section
open Filter Topology Set Metric

namespace ArtinSoluble.Z.K.DolbeaultComparison

open Matrix

variable {J : Type} [Fintype J] [DecidableEq J] {U : Set (J → ℂ)} {a : J → ℂ} {f g : (J → ℂ) → ℂ} {L : Submodule ℤ (J → ℂ)}

def Periodic (L : Submodule ℤ (J → ℂ)) (U : Set (J → ℂ)) : Prop := ∀ a ∈ L, ∀ z ∈ U, z - a ∈ U

theorem Periodic.iff (h : Periodic L U) (ha : a ∈ L) (z) : z - a ∈ U ↔ z ∈ U := ⟨fun k => by simpa using h _ (neg_mem ha) _ k, h a ha z⟩

theorem periodic_meet {I : Type} {U : I → Set (J → ℂ)} (h : ∀ i, Periodic L (U i)) (s) : Periodic L (meet U s) :=
  fun a ha z hz i m => h i a ha z (hz i m)

theorem ind_nil {T : Module.End ℂ ((J → ℂ) → ℂ)} (h : ∀ f, ind U (T f) = T (ind U f)) : ind U f ∈ nil T ↔ ∃ r : ℕ, ∀ z ∈ U, (T ^ r) f z = 0 :=
  mem_nil.trans (exists_congr fun r => by
    rw [← Module.End.mul_apply, ← (Commute.pow_right (a := ind U) (b := T) (LinearMap.ext h) r).eq, funext_iff]; simp)

theorem nil_mul (hf : f ∈ nil (sh a - 1)) (hg : g ∈ nil (sh a - 1)) : f * g ∈ nil (sh a - 1) := by
  obtain ⟨⟨r, e⟩, s, k⟩ := And.intro (mem_nil.1 hf) (mem_nil.1 hg)
  clear hf hg
  induction r generalizing f g s with
  | zero => simp [show f = 0 from e]
  | succ r ih =>
    induction s generalizing g with
    | zero => simp [show g = 0 from k]
    | succ s ih' =>
      obtain ⟨n, h⟩ := mem_nil.1 (add_mem (add_mem (ih (f := sh a f - f) e _ k) (ih (f := sh a f - f) (g := sh a g - g) e s k)) (ih' (g := sh a g - g) k))
      refine mem_nil.2 ⟨n + 1, ?_⟩
      rw [← h, pow_succ, Module.End.mul_apply]; congr 1; ext; simp; ring

def uni (a : J → ℂ) : Subalgebra ℂ ((J → ℂ) → ℂ) where
  carrier := {f | ∀ᶠ m : ℕ in atTop, f ∈ nil (sh (m.factorial • a) - 1)}
  mul_mem' a b := (Eventually.and a b).mono fun _ h => nil_mul h.1 h.2
  add_mem' a b := (Eventually.and a b).mono fun _ h => add_mem h.1 h.2
  algebraMap_mem' _ := Eventually.of_forall fun _ => mem_nil.2 ⟨1, by ext; simp⟩

theorem ind_uni (per : Periodic L U) (ha : a ∈ L) {m : ℕ} (hm : m ≠ 0) (c : ℂ) (h : ∀ z ∈ U, f (z + m • a) = f z + c) : ind U f ∈ uni a := by
  refine (eventually_ge_atTop m).mono fun n l => (ind_nil fun f => by
    simp only [LinearMap.sub_apply, map_sub, ind_sh (per.iff (nsmul_mem ha _))]; rfl).2 ⟨2, fun z hz => ?_⟩
  obtain ⟨k, e⟩ := Nat.dvd_factorial hm.bot_lt l
  have : ∀ k : ℕ, ∀ z ∈ U, f (z - (m * k) • a) = f z - k * c := fun k z hz => by
    induction k with
    | zero => simp
    | succ k ih =>
      have := h _ (per _ (nsmul_mem ha (m * (k + 1))) z hz)
      rw [show z - (m * (k + 1)) • a + m • a = z - (m * k) • a by module] at this
      push_cast; linear_combination ih - this
  simp only [e, sq, Module.End.mul_apply, LinearMap.sub_apply, Module.End.one_apply, Pi.sub_apply, LinearMap.funLeft_apply,
    this k _ (per _ (nsmul_mem ha _) z hz), this k z hz]; ring

theorem nat_uni (per : Periodic L U) (hU : IsOpen U) (ha : a ∈ L) (h : f ∈ natAlg (tors L) U) : ind U f ∈ uni a := by
  induction h using Algebra.adjoin_induction with
  | algebraMap c => exact ind_uni per ha one_ne_zero 0 (by simp)
  | add _ _ _ _ a b => rw [map_add]; exact add_mem a b
  | mul f g _ _ a b => rw [show ind U (f * g) = ind U f * ind U g from indicator_mul U f g]; exact mul_mem a b
  | mem f h =>
    obtain ⟨L', e, h⟩ := h
    obtain ⟨m, m0, hm⟩ : a ∈ tors L' := e ▸ ⟨1, by simpa⟩
    have pu : ∀ z ∈ U, z + m • a ∈ U := fun z hz => (per.iff (nsmul_mem ha m) _).1 (by simpa)
    suffices ∃ c, ∀ z ∈ U, f (z + m • a) = f z + c from this.elim (ind_uni per ha m0)
    generalize m • a = b at *
    have th : ∀ {H θ}, θ ∈ theta L' H → ∀ z, θ (z + b) = Complex.exp (Real.pi * herm H z b + Real.pi * herm H b b / 2) * θ z := fun h z => by
      rw [← inv_mul_eq_iff_eq_mul₀ (Complex.exp_ne_zero _), ← Complex.exp_neg]; exact congrFun (h.2 b hm) z
    obtain ⟨H, -, θ, t, θ', t', h⟩ | ⟨H, -, θ, t, v, h⟩ := h
    · exact ⟨0, fun z hz => by rw [(h z hz).2, (h _ (pu z hz)).2, th t, th t', mul_div_mul_left _ _ (Complex.exp_ne_zero _), add_zero]⟩
    refine ⟨Real.pi * herm H v b, fun z hz => ?_⟩
    obtain ⟨φ, hφ⟩ : ∃ φ : (J → ℂ) →L[ℂ] ℂ, ∀ z, herm H z b = φ z := ⟨((dotProductBilin ℂ ℂ).flip (H *ᵥ star b)).toContinuousLinearMap, fun _ => rfl⟩
    rw [(h z hz).2, (h _ (pu z hz)).2, ← fderiv_comp_add_right]
    simp only [th t, hφ]
    rw [(((φ.hasFDerivAt.const_mul _).add_const _).cexp.fun_mul (t.1 z).differentiableAt.hasFDerivAt).fderiv]
    have := (h z hz).1
    simp; field_simp

theorem isClosed_lat [DiscreteTopology L] : IsClosed (L : Set (J → ℂ)) := @AddSubgroup.isClosed_of_discrete _ _ _ _ _ L.toAddSubgroup ‹_›

theorem exists_periodic (lat : IsLat L) (per : Periodic L U) (hU : IsOpen U) :
    ∃ h : (J → ℂ) → ℝ, ContDiff ℝ (⊤ : ℕ∞) h ∧ (∀ a ∈ L, ∀ z, h (z - a) = h z) ∧ ∀ z, 0 < h z ↔ z ∈ U := by
  have := lat.discrete
  obtain ⟨R, hR⟩ := Th.cover lat
  obtain ⟨g, sg, s, rg⟩ := (hU.inter (isOpen_ball (x := 0) (ε := R + 1))).exists_contDiff_support_eq (n := ⊤)
  rw [Function.support_eq_iff] at sg
  obtain ⟨F, hF⟩ := exists_sum (fun g : L → _ => ∃ f ∈ tiny (R + 1), ∀ l, g l = tr l.1 f)
    (fun g ⟨f, a, e⟩ v => ⟨pd v f, fun z hz => by
      rw [partialDeriv_congr_of_eventuallyEq (g := 0) (eventually_of_mem (isClosed_closedBall.compl_mem_nhds hz) a)]; simp, by simp [e, translate_partialDeriv]⟩)
    (fun g ⟨f, a, e⟩ r => ⟨_, summable_zero, (tendsto_lat.eventually (eventually_cobounded_le_norm (R + r + 2))).mono fun l h z hz => by
      simpa [e] using mem_tiny.1 a (z - l.1) (by linarith [norm_le_insert z l.1])⟩)
    ⟨ofReal g s, fun z hz => by simpa using sg.2 z fun h => hz (ball_subset_closedBall h.2), fun _ => rfl⟩
  have hs : ∀ z, HasSum (fun l : L => g (z - l.1)) (F z).re := fun z => Complex.hasSum_re (hF z).1
  refine ⟨fun z => (F z).re, Complex.reCLM.contDiff.comp F.smooth, fun a ha z => (hs _).unique ?_, fun z => ⟨fun p => by_contra fun n => ?_, fun hz => ?_⟩⟩
  · simpa [Function.comp_def, sub_sub] using (Equiv.addLeft (⟨a, ha⟩ : L)).hasSum_iff.2 (hs z)
  · exact p.not_ge ((hs z).nonpos fun l => (sg.2 _ fun h => n ((per.iff l.2 z).1 h.1)).le)
  · obtain ⟨a, ha, l⟩ := hR z
    exact ((rg ⟨_, rfl⟩).1.lt_of_ne' (sg.1 _ ⟨per _ (neg_mem ha) z hz, by simp; linarith⟩)).trans_le
      (le_hasSum (hs z) ⟨_, neg_mem ha⟩ fun _ _ => (rg ⟨_, rfl⟩).1)

theorem exists_partition (lat : IsLat L) {ι : Type} [Fintype ι] (U : ι → Set (J → ℂ)) (hU : ∀ i, Periodic L (U i) ∧ IsOpen (U i))
    (cov : ∀ z, ∃ i, z ∈ U i) : ∃ σ : ι → SmoothFunctionRing (J → ℂ), (∀ i, tsupport (σ i) ⊆ U i) ∧ (∀ i, ∀ a ∈ L, ∀ z, σ i (z - a) = σ i z) ∧ ∀ z, ∑ i, σ i z = 1 := by
  choose h s per pos using fun i => exists_periodic lat (hU i).1 (hU i).2
  have se := expNegInvGlue.contDiff (n := ⊤)
  have sp : ∀ x : ι → ℝ, (∃ i, 0 < x i) → 0 < ∑ i, expNegInvGlue (x i) := fun x ⟨i, p⟩ =>
    Finset.sum_pos' (fun _ _ => expNegInvGlue.nonneg _) ⟨i, Finset.mem_univ _, expNegInvGlue.pos_of_pos p⟩
  have p1 := fun z => sp (h · z) (by simpa [pos] using cov z)
  let k := fun i z => (Fintype.card ι + 1) * expNegInvGlue (h i z) - ∑ j, expNegInvGlue (h j z)
  have sk : ∀ i, ContDiff ℝ (⊤ : ℕ∞) (k i) := fun i => (contDiff_const.mul (se.comp (s i))).sub (.sum fun j _ => se.comp (s j))
  have p2 := fun z => sp (k · z) (by
    by_contra! n
    have := Finset.sum_nonpos (s := .univ) fun i _ => n i
    simp [k, ← Finset.mul_sum] at this; linarith [p1 z])
  refine ⟨fun i => ofReal (fun z => expNegInvGlue (k i z) / ∑ j, expNegInvGlue (k j z)) ((se.comp (sk i)).div (.sum fun j _ => se.comp (sk j))
    fun z => (p2 z).ne'), fun i => (closure_minimal (t := {z | 0 ≤ k i z}) (Function.support_subset_iff'.2 fun z n => ?_)
      (isClosed_le continuous_const (sk i).continuous)).trans fun z l => (pos i z).1 (not_le.1 fun n => ?_),
    fun i a ha z => by simp [k, per _ a ha], fun z => ?_⟩
  · simp [expNegInvGlue.zero_of_nonpos (not_le.1 n).le]
  · simp [k, expNegInvGlue.zero_of_nonpos n, (p1 z).not_ge] at l
  · simp only [ofReal_apply, ← Complex.ofReal_sum, ← Finset.sum_div, div_self (p2 z).ne', Complex.ofReal_one]

variable {Γ I : Type} [Group Γ] [MulAction Γ I] {ρ : Γ →* GL J ℂ} (A : Atlas ρ I)

abbrev per : Per (J → ℂ) := ⟨A.L, A.kill, A.kill_mem⟩

theorem mem_Z {z} : z ∈ A.Z ↔ ∀ i, z ∉ A.U i := by rw [← compl_compl A.Z, ← A.cover]; simp
include A in
theorem nonempty : Nonempty I := (not_forall.1 ((mem_Z A).not.1 A.Z_zero)).nonempty
theorem lat : IsLat A.L := let ⟨_, h, _⟩ := A.aff (nonempty A).some; h.lat
theorem per_U (i) : Periodic A.L (A.U i) := fun a ha z hz => ((A.aff i).add_mem_iff ha).1 (by simpa)
theorem per_Z : Periodic A.L A.Z := fun a ha z => by simp [mem_Z, (per_U A _).iff ha]

theorem exists_big : ∃ Λ : Submodule ℤ (J → ℂ), DiscreteTopology Λ ∧ A.Z ⊆ Λ := by
  obtain ⟨s, h, e⟩ := A.Z_eq
  choose! m m0 hm using h
  have := (lat A).discrete
  refine ⟨A.L.comap (DistribSMul.toLinearMap ℤ _ (s.prod m)), DiscreteTopology.preimage_of_continuous_injective (A.L : Set (J → ℂ))
    (continuous_nsmul (s.prod m)) (nsmul_right_injective (Finset.prod_ne_zero_iff.2 m0)), e ▸ fun z ⟨x, hx, h⟩ => ?_⟩
  obtain ⟨k, e⟩ : _ ∣ s.prod m := Finset.dvd_prod_of_mem m hx
  change s.prod m • z ∈ A.L
  convert add_mem (nsmul_mem h (m x * k)) (nsmul_mem (hm x hx) k) using 1; rw [e]; module

theorem exists_gap : ∃ r > 0, ∀ x ∈ A.Z, ∀ y ∈ A.Z, dist x y < r → x = y := by
  obtain ⟨Λ, _, h⟩ := exists_big A
  obtain ⟨r, p, k⟩ := isOpen_singleton_iff.1 (isOpen_discrete {(0 : Λ)})
  exact ⟨r, p, fun x a y b l => by simpa [sub_eq_zero] using k ⟨_, sub_mem (h a) (h b)⟩ (by simpa [dist_eq_norm] using l)⟩

theorem closed_Z : IsClosed A.Z := let ⟨_, p, h⟩ := exists_gap A; isClosed_of_pairwise_le_dist p fun x a y b n => not_lt.1 (mt (h x a y b) n)

theorem sep_Z : ∀ᶠ δ in 𝓝[>] 0, Sep A.Z δ := let ⟨r, p, h⟩ := exists_gap A
  eventually_of_mem (Ioo_mem_nhdsGT (div_pos p four_pos)) fun δ l x a y b z _ _ => h x a y b (by linarith [l.2, dist_triangle_left x y z])

theorem zero_off : ∃ δ > 0, 0 ∈ off A.Z δ :=
  let ⟨δ, p, h⟩ := nhds_basis_closedBall.mem_iff.1 ((closed_Z A).compl_mem_nhds A.Z_zero); ⟨δ, p, fun _ hx => not_le.1 fun l => h (mem_closedBall'.2 l) hx⟩

theorem off_smul (γ : Γ) {δ} (p : 0 < δ) : ∃ η > 0, ∀ z ∈ off A.Z δ, (ρ γ)⁻¹.val *ᵥ z ∈ off A.Z η := by
  obtain ⟨η, q, h⟩ := uniformContinuous_iff_le.1 (ρ γ).val.mulVecLin.toContinuousLinearMap.uniformContinuous δ p
  exact ⟨η, q, fun z hz x hx => not_le.1 fun l => (hz ((ρ γ).val *ᵥ x) ((mem_Z A).2 fun i m =>
    (mem_Z A).1 hx (γ⁻¹ • i) (by simpa using A.U_smul γ⁻¹ i _ m))).not_ge (by simpa using h l)⟩

theorem act_good (γ : Γ) {f} (h : f ∈ good (per A) tr) : act (ρ γ) f ∈ good (per A) tr :=
  (isRel_map (act (ρ γ)).toLinearMap).good' (P := per A) (ρ γ⁻¹).val.mulVecLin.toAddMonoidHom (A.L_smul γ⁻¹) (A.kill_smul γ⁻¹)
    (fun a _ x y e => by simp [e, act_tr]) rfl h

theorem fracs_le {Λ : Submodule ℤ (J → ℂ)} (le : A.Z ⊆ Λ) {α} (h : α ∈ A.fracs) : α ∈ tame Λ ⊓ good (per A) sh ∧ ∀ l ∉ A.Z, α l = 0 := by
  suffices α ∈ tame Λ ⊓ good ⟨A.L, ∅, nofun⟩ sh ⊓ .pi A.Zᶜ ⊥ from
    ⟨⟨this.1.1, this.1.2.1, fun ν n => (Submodule.mem_iInf _).1 ((Submodule.mem_iInf _).1 h.2 ν) n⟩, this.2⟩
  refine Submodule.span_le.2 ?_ h.1
  rintro β ⟨φ, m, e, e', m0, p, s, eq⟩
  let ψ := φ * ∏ j, (fun l : J → ℂ => star (l j)) ^ e' j
  obtain rfl : β = fun l => ψ l • mon e := by ext; simp [eq, ψ, mon, Finset.prod_mul_distrib]; ring
  refine ⟨⟨?_, good_map (t := sh) (x := ψ) ((LinearMap.toSpanSingleton ℂ _ (mon e)).compLeft _) (fun _ _ _ => rfl) ⟨fun a ha => ?_, nofun⟩⟩,
    fun l hl => by simp [ψ, s l hl]⟩
  · obtain ⟨R, hR⟩ := Th.cover (lat A)
    obtain ⟨Λ', _, le'⟩ := exists_big A
    obtain ⟨C, c, hC⟩ := ((finite_isBounded_inter_isClosed (s := (Λ' : Set (J → ℂ))) ⟨‹_›⟩ (isBounded_closedBall (x := 0) (r := m * R))
      isClosed_lat).image φ).isBounded.exists_pos_norm_le
    refine Submodule.subset_span ⟨ψ, _, C, ∑ j, e' j, poly_mon e, fun l hl => by simp [ψ, s l (mt (le ·) hl)], fun l => norm_mul_le_of_le ?_ ?_, rfl⟩
    · obtain ⟨a, ha, b⟩ := hR ((m : ℂ)⁻¹ • l)
      rw [← p l a ha]
      by_cases z : l + m • a ∈ A.Z
      · refine hC _ ⟨_, ⟨?_, le' z⟩, rfl⟩
        grw [mem_closedBall_zero_iff, ← b, ← norm_nsmul_le, smul_add, ← Nat.cast_smul_eq_nsmul ℂ m (_ • l), smul_inv_smul₀ (mod_cast m0)]
      · rw [s _ z]; simpa using c.le
    · simp only [Finset.prod_apply, Pi.pow_apply, norm_prod, norm_pow, norm_star, ← Finset.prod_pow_eq_pow_sum]
      gcongr; exact norm_le_pi_norm _ _
  have u : ∀ (f : (J → ℂ) → ℂ) c, (∀ z, f (z + m • a) = f z + c) → f ∈ uni a := fun f c h => by
    simpa using ind_uni (U := univ) (fun _ _ _ h => h) ha m0 c fun z _ => h z
  exact mul_mem (u φ 0 fun z => by rw [p z a ha, add_zero]) (prod_mem fun j _ => pow_mem (u (fun l => star (l j)) _ fun z => star_add (z j) _) _)

variable {d : ℕ} (o : Fin d ≃ J) (N : Submodule ℂ (Frac J))

theorem IsInv.op_sub {δ x τ τ' Q} (h : IsInv δ o x 0 τ) (h' : IsInv δ o x 0 τ') (hQ : Poly Q) :
    toFn (op Q (jac (bs o) τ - jac (bs o) τ')) ∈ triv (bs o) x δ :=
  hQ.mem (S := ((triv (bs o) x δ).comap toFn).comap (LinearMap.proj ())) (f := fun _ => jac (bs o) τ - jac (bs o) τ') (fun v _ h => triv_wd h _ v) (h.sub o h')

structure IsCutOffTotalCocycle (val : (Fin d → I) → Frac J → ℂ) (z : ℕ → List (I ⊕ (J → ℂ)) → Frac J →ₗ[ℂ] SmoothFunctionRing (J → ℂ)) : Prop where
  none : ∀ n l, fv l = none → z n l = 0
  mem : ∀ α ∈ N, ∀ n l, z n l α ∈ good (per A) tr
  closed : ∀ α ∈ N, ∀ l, l.length = d + 1 → ∀ δ > 0, ∀ᶠ n in atTop, koszulCoboundary₂ (tot db) (z n · α) l ∈ van (off A.Z δ)
  smul : ∀ α ∈ N, ∀ γ n l, z n (l.map (Sum.map (γ • ·) ((ρ γ).val *ᵥ ·))) (push (ρ γ) α) = act (ρ γ) (z n l α)
  head : ∀ α ∈ N, ∀ v, ∀ᶠ n in atTop, z n ((List.ofFn v).map .inl) α 0 = val v α
  foot : ∀ α ∈ N, ∀ i, ∀ δ > 0, Sep A.Z δ → ∀ᶠ n in atTop, ∀ x ∈ A.Z, ∃ τ, IsInv δ o x 0 τ ∧
    toFn (koszulCoboundary₂ (tot db) (z n · α) (.inl i :: (List.ofFn (bs o)).map .inr) - ((-1) ^ d * d.factorial : ℂ) • op (α x) (jac (bs o) τ)) ∈ triv (bs o) x δ

structure IsHolCocycle (c : List I → Frac J →ₗ[ℂ] (J → ℂ) → ℂ) : Prop where
  le : N ≤ A.fracs
  stable : ∀ γ, ∀ α ∈ N, push (ρ γ) α ∈ N
  hol : ∀ α ∈ N, IsHol A.U d (c · α)
  uni : ∀ α ∈ N, ∀ s, s.length = d → ∀ a ∈ A.L, ind (meet A.U s) (c s α) ∈ uni a
  kill : ∀ α ∈ N, ∀ s, s.length = d → ∀ ν ∈ A.kill, ∃ r : ℕ, ∀ z ∈ meet A.U s, (conv (A := ℂ) ν ^ r) (c s α) z = 0
  smul : ∀ α ∈ N, ∀ s, s.length = d → ∀ γ : Γ, ∀ z ∈ meet A.U s, c (s.map (γ • ·)) (push (ρ γ) α) ((ρ γ).val *ᵥ z) = c s α z
  polar : ∀ α ∈ N, ∀ x ∈ A.Z, ∀ (ι : Type) [Fintype ι] (π : ι → I), HasRes o (fun i => A.U (π i)) (fun s => c (s.map π) α) x (α x)

theorem isHolCocycle {c} (h : A.IsCocycle o N c) : IsHolCocycle A o N c := by
  have op := isOpen_meet fun i => (A.aff i).isOpen
  refine ⟨h.le, h.stable, fun α a => ⟨fun s e z hz => Fr.analyticAt_of_mem_natAlg ((op s).mem_nhds hz) (h.mem α a s e), by simpa only [cob_apply] using h.cocycle α a⟩,
    fun α a s e _ ha => nat_uni (periodic_meet (per_U A) s) (op s) ha (h.mem α a s e), h.kill, h.smul, fun α hα x hx ι _ π => ?_⟩
  obtain ⟨U, F, a, p, t, e, ht, t1, he, hc⟩ := h.polar α hα
  obtain ⟨L, eL, aff, reg⟩ := p.reg
  have n := aff.isOpen.mem_nhds (p.subset hx)
  refine .of_polar o n (Fr.analyticAt_of_mem_natAlg n p.mem) (fun i => Fr.analyticAt_of_mem_natAlg n ((reg i).mem_natAlg eL)) (p.polar x hx) ?_
  simp only [← meet_map]
  refine ⟨fun i => t (π i), fun s => e (s.map π), fun i j z hz => Fr.analyticAt_of_mem_natAlg ((aff.isOpen.inter (op _)).mem_nhds hz) (ht _ j), fun i => t1 _,
    fun s l z hz => Fr.analyticAt_of_mem_natAlg ((aff.isOpen.inter (op _)).mem_nhds hz) (he _ (by simpa)), fun v => ?_⟩
  simp only [← cob_map, List.map_ofFn]; exact hc _

end ArtinSoluble.Z.K.DolbeaultComparison
