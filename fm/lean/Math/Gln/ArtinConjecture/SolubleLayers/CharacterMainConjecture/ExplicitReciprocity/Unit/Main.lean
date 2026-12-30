import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.ExplicitReciprocity.Reciprocity.ExponentialDeterminant
import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.ExplicitReciprocity.Families.Hartogs
import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.ExplicitReciprocity.Families.Values
import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.ExplicitReciprocity.Unit.Determinants
import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.ExplicitReciprocity.Galois.LocalClassFieldTheory
import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.ExplicitReciprocity.Galois.Demushkin
import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.ExplicitReciprocity.Galois.Exponentials
import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.ExplicitReciprocity.Reciprocity.OneLegForms
import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.ExplicitReciprocity.Covers.TowerExistence
import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.ExplicitReciprocity.Covers.TateModules
open PadicHodge Filter Topology
open Matrix (vecCons)
namespace ArtinSoluble.C.Rec
open IwasawaFamilies
variable {p : ℕ} [Fact p.Prime] {K : IntermediateField ℚ_[p] (PadicAlgCl p)} [FiniteDimensional ℚ_[p] K]
  {𝒢 : Type} [CommGroup 𝒢] [TopologicalSpace 𝒢] [IsFiniteZpModule p 𝒢]

namespace UnitDeterminants
variable {A : Ab K 𝒢} {z : P.Roots p} {U : Unif p K} {n : ℕ} {s : Fin n → Γ p} {C c : ℂ_[p]} {χ η : Char p 𝒢}
  {h : Fin n → Γ p → ℂ_[p]} {k : Emb p K → ℤ} {y g : Γ p}

theorem toGal_eq (hg : g ∈ K.fixingSubgroup) : (A.toGal χ g : ℂ_[p]) = χ.toC (A.gal ⟨g, hg⟩) := by
  rw [Ab.toGal, dif_pos hg]; rfl

theorem on_eq {a : K} (h : a ≠ 0) : χ.on A.art a = χ.toC (A.art (.mk0 a h)) := by simp [Char.on, h]

theorem on_mul (a : K) : (χ * η).on A.art a = χ.on A.art a * η.on A.art a := by
  rcases eq_or_ne a 0 with rfl | h
  · simp
  · simp only [on_eq h, toC_mul]

theorem comm_ker (hg : g ∈ comm K) : g ∈ K.fixingSubgroup ∧ (A.toGal χ g : ℂ_[p]) = 1 := by
  rw [comm, ← Subgroup.map_subtype_commutator] at hg
  obtain ⟨g, h, rfl⟩ := hg
  exact ⟨g.2, (toGal_eq g.2).trans ((congrArg χ.toC (Abelianization.commutator_subset_ker A.gal.toMonoidHom h)).trans (map_one _))⟩

variable (A χ) in
noncomputable abbrev cb (g : Γ p) : ℂ_[p] := A.toGal χ g - 1

theorem isCocycle_characterCochain : IsCocycle K (A.toGal χ) (cb A χ) := by
  refine ⟨fun a ha b hb => ?_, continuousOn_iff_continuous_restrict.2
    ((((continuous_toC χ).comp A.gal.continuous).congr fun g => (toGal_eq g.2).symm).sub continuous_const)⟩
  simp only [cb]
  rw [toGal_eq ha, toGal_eq hb, toGal_eq (mul_mem ha hb), ← MulMemClass.mk_mul_mk _ _ _ ha hb, map_mul, map_mul]
  ring

theorem apply_comm {h} (H : IsCocycle K (A.toGal χ) h) (hy : y ∈ K.fixingSubgroup) (hg : g ∈ K.fixingSubgroup) :
    h (y * g * y⁻¹ * g⁻¹) = cb A χ y * h g - h y * cb A χ g := by
  obtain ⟨h1, h2⟩ := comm_ker (A := A) (χ := χ) (g := y * g * y⁻¹ * g⁻¹) (Subgroup.commutator_mem_commutator hy hg)
  have := H.mul _ h1 _ (mul_mem hg hy)
  rw [h2, show y * g * y⁻¹ * g⁻¹ * (g * y) = y * g by group, H.mul y hy g hg, H.mul g hg y hy] at this
  simp only [cb]
  linear_combination -this

variable (A χ h) in
noncomputable def wd (g : Fin (n + 1) → Γ p) : ℂ_[p] := (Matrix.of (vecCons (fun j => cb A χ (g j)) fun i => h i ∘ g)).det

theorem wd_comm (H : ∀ i, IsCocycle K (A.toGal χ) (h i)) (hy : y ∈ K.fixingSubgroup) {g : Fin (n + 1) → Γ p}
    (hg : ∀ j, g j ∈ K.fixingSubgroup) : cb A χ y ^ n * wd A χ h g =
      (Matrix.of (vecCons (fun j => cb A χ (g j)) fun i j => h i (y * g j * y⁻¹ * (g j)⁻¹))).det := by
  simp only [apply_comm (H _) hy (hg _)]
  exact (det_comm _ _ _ _).symm

theorem norm_span {S : Set (Char p 𝒢 → ℂ_[p])} {ε : ℝ} (h0 : 0 ≤ ε) (h : ∀ f ∈ S, ‖f χ‖ ≤ ε) {f}
    (hf : f ∈ Submodule.span (iwasawaFunctionRing₂ 𝒢 (CompletedUnramifiedIntegers p K)) S) : ‖f χ‖ ≤ ε := by
  induction hf using Submodule.span_induction with
  | mem f hf => exact h f hf
  | zero => simpa
  | add x y _ _ a b => exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le a b)
  | smul x y _ a => exact norm_mul_le_of (iwasawaFunctionRing₂.norm_le x.2 χ) a

variable (R : A.Pres n)

theorem r_ne (hχ : χ ≠ A.eps) : R.r χ ≠ 0 := fun e => hχ (toC_ext fun g => by
  simpa [sub_eq_zero] using norm_span (χ := χ) le_rfl (by simp [e]) (R.span_r.ge (Submodule.subset_span ⟨g, rfl⟩)))

theorem r_dot (H : ∀ i, IsCocycle K (A.toGal χ) (h i)) :
    ∀ i, R.r χ ⬝ᵥ vecCons (fun j => cb A χ (R.x j)) (fun i => h i ∘ R.x) i = 0 :=
  Fin.cases ((R.iff _ _).1 isCocycle_characterCochain).1 fun i => ((R.iff _ _).1 (H i)).1

theorem fox_dotProduct_vecCons (H : ∀ i, IsCocycle K (A.toGal χ) (h i)) (hg : g ∈ K.fixingSubgroup) :
    ∀ i, R.fox χ g ⬝ᵥ vecCons (fun j => cb A χ (R.x j)) (fun i => h i ∘ R.x) i = vecCons (cb A χ) h i g :=
  Fin.cases (((R.iff _ _).1 isCocycle_characterCochain).2 g hg).symm fun i => (((R.iff _ _).1 (H i)).2 g hg).symm

theorem norm_wd (H : ∀ i, IsCocycle K (A.toGal χ) (h i)) (hχ : χ ≠ A.eps) (hc : R.IsWedge χ h c) {ε : ℝ}
    (hε : ∀ g, ‖χ.toC g - A.eps.toC g‖ ≤ ε) {g : Fin (n + 1) → Γ p} (hg : ∀ j, g j ∈ K.fixingSubgroup) :
    ‖wd A χ h g‖ ≤ ‖c‖ * ε := by
  have h0 := (norm_nonneg _).trans (hε 1)
  have h1 := det_dot (r_ne R hχ) (r_dot R H) hc fun j => R.fox χ (g j)
  simp only [fox_dotProduct_vecCons R H (hg _)] at h1
  rw [wd, show (vecCons (fun j => cb A χ (g j)) fun i => h i ∘ g) = fun i j => vecCons (cb A χ) h i (g j) from
    funext (Fin.cases rfl fun _ => rfl), h1, norm_mul, det_cons]
  gcongr
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg h0 fun j _ => norm_mul_le_of ?_
    (norm_span (χ := χ) (f := (R.r · j)) h0 (Set.forall_mem_range.2 (by exact hε)) (R.span_r.le (Submodule.subset_span ⟨j, rfl⟩)))
  simp only [← mem_integers_iff_norm_le_one₅, Matrix.det_apply']
  exact mul_mem (pow_mem (neg_mem (one_mem _)) _) (sum_mem fun _ _ => mul_mem (intCast_mem _ _)
    (prod_mem fun _ _ => iwasawaFunctionRing₂.norm_le (R.foxDerivative_mem _ _) χ))

theorem exists_chart (d : (Fin n → comm K) → iwasawaFunctionRing₂ 𝒢 (CompletedUnramifiedIntegers p K)) (hd : ∀ g χ k h, A.IsExps z χ k s h →
    (d g).1 χ = C * gammaStar z U (χ.on A.art) k * (Matrix.of fun i j => h i (g j)).det) (a b : 𝒢) :
    ∃ e ∈ Ideal.span (Set.range d), ∀ χ k h c, A.IsExps z χ k s h → R.IsWedge χ h c →
      e.1 χ = (χ.toC a - 1) ^ n * (χ.toC b - A.eps.toC b) * (C * gammaStar z U (χ.on A.art) k * c) := by
  refine Submodule.span_induction (p := fun (f : Char p 𝒢 → ℂ_[p]) _ => ∃ e ∈ Ideal.span (Set.range d), ∀ χ k h c,
    A.IsExps z χ k s h → R.IsWedge χ h c → e.1 χ = (χ.toC a - 1) ^ n * f χ * (C * gammaStar z U (χ.on A.art) k * c))
    ?_ ⟨0, zero_mem _, by simp⟩ ?_ ?_ (R.span_r.ge (Submodule.subset_span ⟨b, rfl⟩))
  · rintro _ ⟨j, rfl⟩
    obtain ⟨⟨y, hy⟩, rfl⟩ := A.gal_surj a
    let B (i) : iwasawaFunctionRing₂ 𝒢 (CompletedUnramifiedIntegers p K) := ⟨fun χ => cb A χ (R.x i), by
      simp only [cb, toGal_eq (R.x_mem i)]; exact sub_mem (iwasawaFunctionRing₂.toC_mem_iwasawa _) (one_mem _)⟩
    let x (i) : comm K := ⟨y * R.x i * y⁻¹ * (R.x i)⁻¹, Subgroup.commutator_mem_commutator hy (R.x_mem i)⟩
    refine ⟨∑ l : Fin (n + 1), (-1) ^ j.1 * (-1) ^ l.1 * B (j.succAbove l) * d fun i => x (j.succAbove (l.succAbove i)),
      sum_mem fun l _ => Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨_, rfl⟩), fun χ k h c H hc => ?_⟩
    have h1 : c * R.r χ j = (-1) ^ j.1 * wd A χ h fun l => R.x (j.succAbove l) := by
      rw [← dotProduct_single_one (R.r χ) j, ← hc, det_cons, dotProduct_single_one, wd]
      congr 3
      exact funext (Fin.cases rfl fun _ => rfl)
    trans (-1) ^ j.1 * (C * gammaStar z U (χ.on A.art) k) * (cb A χ y ^ n * wd A χ h fun l => R.x (j.succAbove l))
    · rw [wd_comm (fun i => (H.exp i).isCocycle) hy fun _ => R.x_mem _, det_cons, dotProduct, Finset.mul_sum,
        AddSubmonoidClass.coe_finset_sum, Finset.sum_apply]
      refine Finset.sum_congr rfl fun l _ => ?_
      simp only [Subring.coe_mul, Subring.coe_pow, Subring.coe_neg, Subring.coe_one, Pi.mul_apply, Pi.pow_apply, Pi.neg_apply,
        Pi.one_apply, hd _ χ k h H, B, x]
      ring
    · rw [← toGal_eq hy, ← cb]
      linear_combination -(cb A χ y ^ n * C * gammaStar z U (χ.on A.art) k) * h1
  · rintro f f' - - ⟨e, h1, h2⟩ ⟨e', h3, h4⟩
    exact ⟨e + e', add_mem h1 h3, fun χ k h c H hc => by
      simp only [Subring.coe_add, Pi.add_apply, h2 χ k h c H hc, h4 χ k h c H hc]; ring⟩
  · rintro f f' - ⟨e, h1, h2⟩
    exact ⟨f * e, Ideal.mul_mem_left _ _ h1, fun χ k h c H hc => by
      simp only [Subring.coe_mul, Pi.mul_apply, h2 χ k h c H hc, Subring.smul_def, smul_eq_mul]; ring⟩

theorem tendsto_pair {ι : Type} {μ : Char p 𝒢 → Pole p ι → ℂ_[p]} (hμ : ∀ a, (μ · a) ∈ iwasawaFunctionRing₂ 𝒢 (CompletedUnramifiedIntegers p K)) (α : M p ι)
    {χ : ℕ → Char p 𝒢} (h : ∀ g, Tendsto (fun s => (χ s).toC g) atTop (𝓝 (η.toC g))) :
    Tendsto (fun s => M.pair (μ (χ s)) α) atTop (𝓝 (M.pair (μ η) α)) := by
  have sm : ∀ χ, Summable fun a => μ χ a * α a := fun χ => NonarchimedeanAddGroup.summable_of_tendsto_cofinite_zero
    (squeeze_zero_norm (fun a => norm_mul_le_of (iwasawaFunctionRing₂.norm_le (hμ a) χ) le_rfl) (tendsto_norm_zero.comp (M.tendsto α)))
  refine Metric.tendsto_nhds.2 fun ε hε => ?_
  obtain ⟨ρ, h0, h1⟩ := exists_pos_mul_lt hε ‖α‖
  filter_upwards [IwasawaFamilies.uniform h h0] with s hs
  rw [dist_eq_norm, M.pair, M.pair, ← (sm _).tsum_sub (sm _)]
  refine (IsUltrametricDist.norm_tsum_le_of_forall_le_of_nonneg (by positivity) fun a => ?_).trans_lt h1
  rw [← sub_mul, mul_comm]
  exact norm_mul_le_of_le (M.norm_le_iff.1 le_rfl a) (iwasawaFunctionRing₂.norm_sub_le (hμ a) hs)

variable (A η) in
def Unr : Prop := ∀ a : K, ‖a‖ = 1 → η.on A.art a = 1

theorem hasIntegerWeights_eps_mul (h : ∀ᶠ a in 𝓝 1, η.on A.art a = 1) : HasIntegerWeights ((A.eps * η).on A.art) 1 := by
  filter_upwards [h, A.hasIntegerWeights_eps] with a h1 h2
  rw [on_mul, h1, h2, mul_one]

theorem Unr.hasIntegerWeights_eps_mul₂ (h : Unr A η) : HasIntegerWeights ((A.eps * η).on A.art) 1 := hasIntegerWeights_eps_mul (by
  filter_upwards [Metric.ball_mem_nhds _ one_pos] with a ha
  rw [mem_ball_iff_norm, ← norm_emb (emb K 1), map_sub, map_one] at ha
  exact h a (by simpa [norm_emb] using IwasawaFamilies.norm_eq (ha.trans_eq norm_one.symm)))

variable (A z) in
theorem exists_exps (s : Γ p) : ∃ h : Char p 𝒢 → Γ p → ℂ_[p], (∀ χ, HasIntegerWeights (χ.on A.art) 1 → IsExp K z (A.toGal χ) s 1 (h χ)) ∧
    ∀ η : ℕ → Char p 𝒢, (∀ m, Unr A (η m)) → (∀ g, Tendsto (fun m => (A.eps * η m).toC g) atTop (𝓝 (A.eps.toC g))) →
      ∀ g ∈ comm K, Tendsto (fun m => h (A.eps * η m) g) atTop (𝓝 (h A.eps g)) := by
  obtain ⟨U⟩ : Nonempty (Unif p K) := inferInstance
  have := A.two_le_finrank
  obtain ⟨T⟩ := exists_tower U (N := Module.finrank ℚ_[p] K - 1) (by omega) (by omega)
  obtain ⟨v, hv⟩ := T.exists_bases
  obtain ⟨μ, hμ, -, H⟩ := A.exists_oneLeg z (T.isStd 0 T.pos)
  obtain ⟨a, H⟩ := H s _ (hv 0 _ (fun _ => emb K s) fun _ _ _ => by omega)
  choose! h h1 h2 using fun χ w => H χ 1 w le_rfl
  refine ⟨h, h1, fun η un lim g hg => ?_⟩
  have ne (χ : Char p 𝒢) := ((Group.isUnit a).map χ.toC).ne_zero
  have e m : onUnits (smooth ((A.eps * η m).on A.art) 1) = onUnits (smooth (A.eps.on A.art) 1) :=
    funext fun b => ite_congr rfl (fun k => by rw [smooth, on_mul, un m b k, mul_one, smooth]) fun _ => rfl
  have h3 χ w := (eq_inv_mul_iff_mul_eq₀ (ne χ)).2 (h2 χ w g hg).symm
  simp only [h3 _ A.hasIntegerWeights_eps, h3 _ (un _).hasIntegerWeights_eps_mul₂, Cover.F, e]
  exact ((lim a).inv₀ (ne _)).mul (tendsto_pair (hμ g hg) _ lim)

theorem exists_isWedge (H : A.IsExps z χ k s h) (hχ : χ ≠ A.eps) : ∃ c, R.IsWedge χ h c :=
  exists_wedge (r_ne R hχ) (r_dot R fun i => (H.exp i).isCocycle)

variable (z s) in
theorem eq_of_exps {f f'} (hf : f ∈ iwasawaFunctionRing₂ 𝒢 (CompletedUnramifiedIntegers p K)) (hf' : f' ∈ iwasawaFunctionRing₂ 𝒢 (CompletedUnramifiedIntegers p K))
    (H : ∀ χ k h, χ ≠ A.eps → A.IsExps z χ k s h → f χ = f' χ) (χ) : f χ = f' χ := by
  obtain ⟨γ, hγ⟩ := A.exists_free
  choose h h1 _ using exists_exps A z
  have := iwasawaFunctionRing₂.eq_zero (mul_mem (sub_mem (iwasawaFunctionRing₂.toC_mem_iwasawa (γ 0)) (iwasawaFunctionRing₂.const_mem (A.eps_mem (γ 0)))) (sub_mem hf hf')) A.eps fun θ hθ => by
    by_cases e : A.eps * θ = A.eps
    · rw [e]; simp
    · have w := hasIntegerWeights_eps_mul (A := A) (η := θ) ((A.hasIntegerWeights_of_finite hθ).mono fun a h => by simpa [algChar] using h)
      simp [H _ 1 _ e ⟨w, fun i => h1 (s i) _ w⟩]
  exact sub_eq_zero.1 (congrFun (IwasawaFamilies.cancel hγ 0 (Polynomial.monic_X_sub_C ⟨_, A.eps_mem (γ 0)⟩) (sub_mem hf hf')
    fun χ => by rw [map_sub, Polynomial.aeval_X, Polynomial.aeval_C]; exact congrFun this χ) χ)

theorem norm_natCast_lt (L : Type) [NormedField L] [NormedAlgebra ℚ_[p] L] : ‖(p : L)‖ < 1 := by
  rw [← map_natCast (algebraMap ℚ_[p] L), norm_algebraMap']; exact Padic.norm_p_lt_one

theorem exists_ne_one (w : HasIntegerWeights (χ.on A.art) k) (hk : ∀ τ, 1 ≤ k τ) : ∃ a, χ.toC a ≠ 1 := by
  by_contra! h
  have t : Tendsto (fun m : ℕ => ((p ^ m + 1 : ℕ) : K)) atTop (𝓝 1) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_norm_lt_one (norm_natCast_lt (p := p) K)).add_const 1
  obtain ⟨m, hm⟩ := (t.eventually w).exists
  lift k to Emb p K → ℕ using fun τ => zero_le_one.trans (hk τ)
  rw [on_eq (Nat.cast_ne_zero.2 (Nat.succ_ne_zero _)), h, eq_comm] at hm
  simp only [algChar, map_natCast, zpow_natCast, ← Nat.cast_pow, ← Nat.cast_prod, Nat.cast_eq_one, Finset.prod_eq_one_iff] at hm
  have h1 : k (emb K 1) = 0 := by simpa [NeZero.ne p] using hm (emb K 1)
  simpa [h1] using hk (emb K 1)

variable (A n) in
theorem chart_mem (a b : 𝒢) : (fun χ : Char p 𝒢 => (χ.toC a - 1) ^ n * (χ.toC b - A.eps.toC b)) ∈ iwasawaFunctionRing₂ 𝒢 (CompletedUnramifiedIntegers p K) :=
  mul_mem (pow_mem (sub_mem (iwasawaFunctionRing₂.toC_mem_iwasawa a) (one_mem _)) n) (sub_mem (iwasawaFunctionRing₂.toC_mem_iwasawa b) (iwasawaFunctionRing₂.const_mem (A.eps_mem b)))

theorem glue_monic {S : Subring ℂ_[p]} [IsRingOfIntegersOfClosed S] {ι : Type} {f e : ι → Char p 𝒢 → ℂ_[p]} (hf : ∀ a, f a ∈ iwasawaFunctionRing₂ 𝒢 S)
    (he : ∀ a, e a ∈ iwasawaFunctionRing₂ 𝒢 S) (cross : ∀ a b χ, f a χ * e b χ = f b χ * e a χ) {γ : Fin 2 → 𝒢} (hγ : IsFreeFamily p γ)
    (H : ∀ i, ∃ (a : ι) (Q : Polynomial S), Q.Monic ∧ ∀ χ : Char p 𝒢, Q.aeval (χ.toC (γ i)) = f a χ) :
    ∃ δ ∈ iwasawaFunctionRing₂ 𝒢 S, ∀ a χ, e a χ = f a χ * δ χ := by
  choose j Q mQ hQ using H
  obtain ⟨δ, hδ, eδ⟩ := iwasawaFunctionRing₂.hartogs hγ mQ (fun i => he (j i)) fun χ => by simp only [hQ]; exact cross _ _ χ
  refine ⟨δ, hδ, fun a χ => ?_⟩
  have := IwasawaFamilies.cancel hγ 0 (mQ 0) (sub_mem (he a) (mul_mem (hf a) hδ)) fun χ => by
    simp only [Pi.sub_apply, Pi.mul_apply, hQ] at eδ ⊢
    linear_combination cross (j 0) a χ + f a χ * eδ 0 χ
  rw [sub_eq_zero.1 this, Pi.mul_apply]

theorem exists_monic {F : Type} [Field F] {S : Subring F} {c : F} (h : c ∈ S) (n : ℕ) :
    ∃ Q : Polynomial S, Q.Monic ∧ ∀ x : F, Q.aeval x = (x - 1) ^ n * (x - c) :=
  ⟨_, ((Polynomial.monic_X_sub_C 1).pow n).mul (Polynomial.monic_X_sub_C ⟨c, h⟩), fun x => by
    simp only [map_mul, map_pow, map_sub, Polynomial.aeval_X, Polynomial.aeval_C]; rfl⟩

theorem glue {e : 𝒢 → 𝒢 → Char p 𝒢 → ℂ_[p]} (he : ∀ a b, e a b ∈ iwasawaFunctionRing₂ 𝒢 (CompletedUnramifiedIntegers p K))
    (cross : ∀ a b a' b' (χ : Char p 𝒢), (χ.toC a - 1) ^ n * (χ.toC b - A.eps.toC b) * e a' b' χ =
      (χ.toC a' - 1) ^ n * (χ.toC b' - A.eps.toC b') * e a b χ) :
    ∃ δ ∈ iwasawaFunctionRing₂ 𝒢 (CompletedUnramifiedIntegers p K), ∀ a b χ, e a b χ = (χ.toC a - 1) ^ n * (χ.toC b - A.eps.toC b) * δ χ := by
  obtain ⟨γ, hγ⟩ := A.exists_free
  obtain ⟨δ, hδ, H⟩ := glue_monic (fun a : 𝒢 × 𝒢 => chart_mem A n a.1 a.2) (fun a => he a.1 a.2)
    (fun a b => cross a.1 a.2 b.1 b.2) hγ fun i => by
      obtain ⟨Q, h1, h2⟩ := exists_monic (A.eps_mem (γ i)) n
      exact ⟨(γ i, γ i), Q, h1, fun χ => by rw [h2]⟩
  exact ⟨δ, hδ, fun a b => H (a, b)⟩

variable (z U) in
theorem exists_delta (hs : Function.Bijective (emb K ∘ s)) (hW : C ∈ CompletedUnramifiedField p K) (hC : ‖C‖ * rootDisc p K = 1) :
    ∃ δ ∈ iwasawaFunctionRing₂ 𝒢 (CompletedUnramifiedIntegers p K), ∀ χ k h, χ ≠ A.eps → A.IsExps z χ k s h →
      ∃ c, R.IsWedge χ h c ∧ C * gammaStar z U (χ.on A.art) k * c = δ χ := by
  obtain ⟨C', hW', hC', H⟩ := A.exists_det z U hs
  have C0 : C' ≠ 0 := by rintro rfl; simp at hC'
  choose d h1 h2 using fun g : Fin n → comm K => H (g ·) fun j => (g j).2
  choose e _ he using exists_chart (z := z) (U := U) (s := s) (C := C') R (fun g => ⟨d g, h1 g⟩) h2
  have cross a b a' b' := eq_of_exps (A := A) z s (mul_mem (chart_mem A n a b) (e a' b').2) (mul_mem (chart_mem A n a' b') (e a b).2)
    fun χ k h ne H => by
      obtain ⟨c, hc⟩ := exists_isWedge R H ne
      simp only [Pi.mul_apply, he _ _ χ k h c H hc]; ring
  simp only [Pi.mul_apply] at cross
  obtain ⟨δ, hδ, eδ⟩ := glue (fun a b => (e a b).2) cross
  refine ⟨_, mul_mem (iwasawaFunctionRing₂.const_mem (c := C * C'⁻¹) ⟨mul_mem hW (inv_mem_Wf hW'), by
    have : ‖C‖ = ‖C'‖ := mul_right_cancel₀ (rootDisc_pos (p := p) (K := K)).ne' (hC.trans hC'.symm)
    simp [this, C0]⟩) hδ, fun χ k h ne H => ?_⟩
  obtain ⟨c, hc⟩ := exists_isWedge R H ne
  obtain ⟨a, ha⟩ := exists_ne_one H.wts (hs.2.forall.2 fun i => (H.exp i).1)
  obtain ⟨b, hb⟩ := not_forall.1 (mt toC_ext ne)
  have h3 := eδ a b χ
  rw [he a b χ k h c H hc,
    mul_right_inj' (mul_ne_zero (pow_ne_zero _ (sub_ne_zero.2 ha)) (sub_ne_zero.2 hb))] at h3
  exact ⟨c, hc, by rw [Pi.mul_apply, ← h3]; field_simp⟩

variable (z U) in
theorem Unr.norm_gamma (h : Unr A η) :
    ‖gammaStar z U ((A.eps * η).on A.art) 1‖ = ‖η.on A.art U.π - 1‖ * rootDisc p K ^ 2 / (p : ℝ) ^ U.f := by
  obtain ⟨m, hm, H⟩ := exists_invGamma_unr z U
  have ne : ∀ a : K, a ≠ 0 → algChar (p := p) 1 a ≠ 0 := fun a h => by simp [algChar, Finset.prod_eq_zero_iff, h]
  have h1 : smooth ((A.eps * η).on A.art) 1 U.π = η.on A.art U.π / (p : ℂ_[p]) ^ U.f := by
    have := ne _ U.ne
    rw [smooth, on_mul, A.epsArtin U _ 1 (by simp)]; field_simp
  specialize H (smooth ((A.eps * η).on A.art) 1) fun a ha => by
    rw [smooth, on_mul, A.epsArtin U a 0 (by simpa using ha), h a ha]
    simpa using ne a (by rintro rfl; simp at ha)
  have h2 : ‖η.on A.art U.π‖ = 1 := by rw [on_eq U.ne, Char.norm_toC]
  rw [h1] at H
  generalize η.on A.art U.π = c at H h2
  have h3 : ‖c / (p : ℂ_[p]) ^ U.f‖ = (p : ℝ) ^ U.f := by
    rw [norm_div, norm_pow, h2, ← map_natCast (algebraMap ℚ_[p] ℂ_[p]), norm_algebraMap']; simp
  have h4 : 1 < (p : ℝ) ^ U.f := one_lt_pow₀ (Nat.one_lt_cast.2 (Fact.out : p.Prime).one_lt) U.f_pos.ne'
  rw [gammaStar, Finset.prod_eq_one (by simp), mul_one, H (norm_pos_iff.1 (by linarith)) fun e => h4.ne (by rw [← h3, e, norm_one]),
    mul_div_cancel₀ _ (NeZero.ne _), ← one_div, one_sub_div (norm_pos_iff.1 (by linarith)), norm_div, norm_div, norm_mul, norm_pow,
    norm_sub_rev 1, IwasawaFamilies.norm_eq (a := c / _ - 1) (b := c / (p : ℂ_[p]) ^ U.f) (by rw [h3]; simpa), h3, h2,
    eq_inv_of_mul_eq_one_left hm]
  ring

theorem exists_one_le (hs : Function.Bijective (emb K ∘ s)) (hC : ‖C‖ * rootDisc p K = 1) {δ : Char p 𝒢 → ℂ_[p]}
    (hδ : ∀ χ k h, χ ≠ A.eps → A.IsExps z χ k s h → ∃ c, R.IsWedge χ h c ∧ C * gammaStar z U (χ.on A.art) k * c = δ χ) :
    ∃ χ, 1 ≤ ‖δ χ‖ := by
  choose h h1 h2 using fun i => exists_exps A z (s i)
  obtain ⟨g, hg, big : _ ≤ ‖wd A A.eps (h · A.eps) g‖⟩ := exists_det_exp_eps U hs fun i => h1 i _ A.hasIntegerWeights_eps
  have : ∀ m : ℕ, ∃ η : Char p 𝒢, η.on A.art U.π - 1 = (p : ℂ_[p]) ^ (m + 1) ∧ Unr A η ∧
      ∀ g, ‖(A.eps * η).toC g - A.eps.toC g‖ ≤ ‖(p : ℂ_[p]) ^ (m + 1)‖ := fun m => by
    have e : ‖((p : Qp p) ^ (m + 1) + 1) - 1‖ = ‖(p : ℂ_[p]) ^ (m + 1)‖ := by
      rw [add_sub_cancel_right, ← norm_algebraMap' ℂ_[p], map_pow, map_natCast]
    obtain ⟨η, k1, k2, k3⟩ := A.exists_unr U (e.trans_lt (by
      rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg _) IwasawaFamilies.norm_p m.succ_ne_zero))
    refine ⟨η, ?_, k2, fun g => ?_⟩
    · rw [k1, PadicComplex.coe_eq, map_add, map_one, map_pow, map_natCast, add_sub_cancel_right]
    · rw [toC_mul, ← mul_sub_one, ← e]; exact norm_mul_le_of (Char.norm_toC _ _).le (k3 g)
  choose η ηπ un near using this
  have lim : ∀ g, Tendsto (fun m => (A.eps * η m).toC g) atTop (𝓝 (A.eps.toC g)) := fun g =>
    tendsto_sub_nhds_zero_iff.1 (squeeze_zero_norm (near · g) (tendsto_norm_zero.comp
      ((tendsto_pow_atTop_nhds_zero_of_norm_lt_one IwasawaFamilies.norm_p).comp (tendsto_add_atTop_nat 1))))
  have lcb : ∀ y ∈ K.fixingSubgroup, Tendsto (fun m => cb A (A.eps * η m) y) atTop (𝓝 (cb A A.eps y)) := fun y hy => by
    simp only [cb, toGal_eq hy]; exact (lim _).sub_const 1
  have co χ w i := (h1 i χ w).isCocycle
  have lw : Tendsto (fun m => wd A (A.eps * η m) (h · (A.eps * η m)) g) atTop (𝓝 (wd A A.eps (h · A.eps) g)) := by
    obtain ⟨⟨y, hy⟩, ne⟩ := A.gal_surj.exists.1 (not_forall.1 (mt toC_ext A.eps_ne_one))
    rw [toC_one, ← toGal_eq, ← sub_eq_zero] at ne
    rw [← tendsto_mul_iff_of_ne_zero ((lcb y hy).pow n) (pow_ne_zero _ ne)]
    simp only [mul_comm (wd _ _ _ _), wd_comm (co _ (un _).hasIntegerWeights_eps_mul₂) hy hg, wd_comm (co _ A.hasIntegerWeights_eps) hy hg]
    exact (continuous_id.matrix_det.tendsto _).comp (tendsto_pi_nhds.2 (Fin.cases (tendsto_pi_nhds.2 fun j => lcb _ (hg j))
      fun i => tendsto_pi_nhds.2 fun j => h2 i η un lim _ (Subgroup.commutator_mem_commutator hy (hg j))))
  have D0 := rootDisc_pos (p := p) (K := K)
  have Q0 : 0 < (p : ℝ) ^ U.f := pow_pos (Nat.cast_pos.2 (NeZero.pos p)) _
  obtain ⟨m, hm⟩ := (Metric.tendsto_nhds.1 lw _ ((div_pos Q0 D0).trans_le big)).exists
  rw [dist_eq_norm] at hm
  rw [← IwasawaFamilies.norm_eq hm] at big
  have ne : A.eps * η m ≠ A.eps := fun e => by simpa [mul_eq_left.1 e, on_eq U.ne, NeZero.ne p] using (ηπ m).symm
  obtain ⟨c, hc, e⟩ := hδ _ 1 _ ne ⟨(un m).hasIntegerWeights_eps_mul₂, fun i => h1 i _ (un m).hasIntegerWeights_eps_mul₂⟩
  refine ⟨_, ((one_le_div (div_pos Q0 D0)).2 (big.trans (norm_wd R (co _ (un m).hasIntegerWeights_eps_mul₂) ne hc (near m) hg))).trans_eq
    (Eq.trans ?_ (congrArg _ e))⟩
  rw [norm_mul, norm_mul, (un m).norm_gamma, ηπ, eq_inv_of_mul_eq_one_left hC]
  field_simp

end UnitDeterminants

namespace Ab
variable (A : Ab K 𝒢) (z : P.Roots p) (U : Unif p K) {n : ℕ} {s : Fin n → Γ p} {C : ℂ_[p]}

theorem exists_unit (R : A.Pres n) (hs : Function.Bijective (emb K ∘ s)) (hW : C ∈ CompletedUnramifiedField p K) (hC : ‖C‖ * rootDisc p K = 1) :
    ∃ δ ∈ iwasawaFunctionRing₂ 𝒢 (CompletedUnramifiedIntegers p K), (∀ χ, ‖δ χ‖ = 1) ∧ ∀ χ k h, χ ≠ A.eps → A.IsExps z χ k s h →
      ∃ c, R.IsWedge χ h c ∧ C * gammaStar z U (χ.on A.art) k * c = δ χ := by
  obtain ⟨δ, hδ, H⟩ := UnitDeterminants.exists_delta z U R hs hW hC
  obtain ⟨η, hη⟩ := UnitDeterminants.exists_one_le R hs hC H
  obtain ⟨g, hg, e⟩ := iwasawaFunctionRing₂.exists_inv hδ ((iwasawaFunctionRing₂.norm_le hδ η).antisymm hη)
  refine ⟨δ, hδ, fun χ => (iwasawaFunctionRing₂.norm_le hδ χ).antisymm (le_trans ?_ (norm_mul_le_of (iwasawaFunctionRing₂.norm_le hg χ) le_rfl)), H⟩
  rw [mul_comm, ← Pi.mul_apply, e]; simp

theorem pow_mem_span_det (hs : Function.Bijective (emb K ∘ s)) (hW : C ∈ CompletedUnramifiedField p K) (hC : ‖C‖ * rootDisc p K = 1)
    (d : (Fin n → comm K) → iwasawaFunctionRing₂ 𝒢 (CompletedUnramifiedIntegers p K)) (hd : ∀ g χ k h, A.IsExps z χ k s h →
      (d g).1 χ = C * gammaStar z U (χ.on A.art) k * (Matrix.of fun i j => h i (g j)).det) (a b : 𝒢) (f : iwasawaFunctionRing₂ 𝒢 (CompletedUnramifiedIntegers p K))
    (hf : ∀ χ, f.1 χ = (χ.toC a - 1) * (χ.toC b - A.eps.toC b)) : f ∈ (Ideal.span (Set.range d)).radical := by
  obtain ⟨R⟩ := A.exists_pres (n := n) (by rw [← card_emb, ← Fintype.card_of_bijective hs, Fintype.card_fin])
  obtain ⟨δ, hδ, h1, H⟩ := A.exists_unit z U R hs hW hC
  obtain ⟨g, hg, inv⟩ := iwasawaFunctionRing₂.exists_inv hδ (h1 1)
  obtain ⟨e, h2, he⟩ := UnitDeterminants.exists_chart R d hd a b
  have h3 := UnitDeterminants.eq_of_exps z s e.2 (mul_mem (UnitDeterminants.chart_mem A n a b) hδ) fun χ k h ne E => by
    obtain ⟨c, hc, k'⟩ := H χ k h ne E
    rw [he χ k h c E hc, k']; rfl
  refine ⟨n + 1, Ideal.mem_of_dvd _ ⟨⟨_, mul_mem hg (mul_mem (sub_mem (iwasawaFunctionRing₂.toC_mem_iwasawa a) (one_mem _))
    (pow_mem (sub_mem (iwasawaFunctionRing₂.toC_mem_iwasawa b) (iwasawaFunctionRing₂.const_mem (A.eps_mem b))) n))⟩, Subtype.ext (funext fun χ => ?_)⟩ h2⟩
  have h4 : δ χ * g χ = 1 := congrFun inv χ
  simp only [Subring.coe_mul, Subring.coe_pow, Pi.mul_apply, Pi.pow_apply, Pi.sub_apply, Pi.one_apply, hf, h3, mul_pow]
  linear_combination -((χ.toC a - 1) ^ (n + 1) * (χ.toC b - A.eps.toC b) ^ (n + 1)) * h4

variable {A z} in
theorem IsExps.exists_sum {χ k h} (H : A.IsExps z χ k s h) (hs : Function.Bijective (emb K ∘ s)) (hχ : χ ≠ A.eps)
    {h' : Γ p → ℂ_[p]} (H' : IsCocycle K (A.toGal χ) h') : ∃ c : Fin n → ℂ_[p], ∀ g ∈ comm K, h' g = ∑ i, c i * h i g := by
  obtain ⟨R⟩ := A.exists_pres (n := n) (by rw [← card_emb, ← Fintype.card_of_bijective hs, Fintype.card_fin])
  obtain ⟨U⟩ : Nonempty (Unif p K) := inferInstance
  obtain ⟨C, hW, hC, -⟩ := A.exists_det z U hs
  obtain ⟨δ, -, h1, hδ⟩ := A.exists_unit z U R hs hW hC
  obtain ⟨c, hc, e⟩ := hδ χ k h hχ H
  obtain ⟨h2, h3⟩ := (R.iff _ _).1 H'
  have co i := (H.exp i).isCocycle
  obtain ⟨a, ha⟩ := UnitDeterminants.exists_sum (UnitDeterminants.r_ne R hχ) (UnitDeterminants.r_dot R co) hc (by rintro rfl; simpa [← e] using h1 χ) h2
  refine ⟨(a ·.succ), fun g hg => ?_⟩
  obtain ⟨h4, h5⟩ := UnitDeterminants.comm_ker (A := A) (χ := χ) hg
  simp only [h3 g h4, ha, dotProduct_sum, dotProduct_smul, UnitDeterminants.fox_dotProduct_vecCons R co h4]
  simp [Fin.sum_univ_succ, UnitDeterminants.cb, h5]

theorem exists_famCocycles : ∃ (N : ℕ) (e : Fin N → Char p 𝒢 → Γ p → ℂ_[p]), (∀ i, A.IsFamCocycle (e i)) ∧
    ∀ χ h, χ ≠ A.eps → IsCocycle K (A.toGal χ) h → ∃ c : Fin N → ℂ_[p], ∀ g ∈ K.fixingSubgroup, h g = ∑ i, c i * e i χ g := by
  obtain ⟨n, ⟨R⟩⟩ : ∃ n, Nonempty (A.Pres n) := ⟨_, A.exists_pres rfl⟩
  obtain ⟨N, ⟨q⟩⟩ := Finite.exists_equiv_fin (Fin (n + 2) × Fin (n + 2))
  let e (i : Fin (n + 2) × Fin (n + 2)) (χ g) := R.fox χ g i.1 * R.r χ i.2 - R.fox χ g i.2 * R.r χ i.1
  have he : ∀ i, A.IsFamCocycle (e i) := fun i => by
    refine ⟨fun χ => (R.iff _ _).2 ?_, fun g _ =>
      sub_mem (mul_mem (R.foxDerivative_mem _ _) (R.r_mem _)) (mul_mem (R.foxDerivative_mem _ _) (R.r_mem _))⟩
    rw [show e i χ ∘ R.x = Pi.single i.1 (R.r χ i.2) - Pi.single i.2 (R.r χ i.1) by
      ext j; simp [e, R.foxDerivative_generator, Pi.single_apply, eq_comm]]
    simp [e, mul_comm]
  refine ⟨N, fun i => e (q.symm i), fun i => he _, fun χ h ne H => ?_⟩
  obtain ⟨u, hu⟩ := UnitDeterminants.exists_dot (UnitDeterminants.r_ne R ne)
  obtain ⟨h1, h2⟩ := (R.iff _ _).1 H
  refine ⟨fun i => h (R.x (q.symm i).1) * u (q.symm i).2, fun g hg => ?_⟩
  rw [← q.sum_comp, show h g = (R.fox χ g ⬝ᵥ (h ∘ R.x)) * (R.r χ ⬝ᵥ u) - (R.r χ ⬝ᵥ (h ∘ R.x)) * (R.fox χ g ⬝ᵥ u) by
    simp [hu, h1, h2 g hg]]
  simp only [dotProduct, Finset.sum_mul_sum, ← Finset.sum_sub_distrib, Fintype.sum_prod_type, q.symm_apply_apply, e, Function.comp]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

end Ab
end ArtinSoluble.C.Rec
