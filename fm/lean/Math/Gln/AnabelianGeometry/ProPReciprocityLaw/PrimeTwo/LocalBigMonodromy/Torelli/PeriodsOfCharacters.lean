import Gln.AnabelianGeometry.ProPReciprocityLaw.PrimeTwo.LocalBigMonodromy.LeafMonodromyStatements
import Gln.AnabelianGeometry.ProPReciprocityLaw.PrimeTwo.LocalBigMonodromy.CartanClosedSubgroup.PadicLogarithm

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.ProP.Two.Torelli
open Filter Topology Submodule Descent Cartan AnabelianReciprocityLaw.DeRham
open scoped commutatorElement

variable {p : ℕ} [Fact p.Prime] {A B : Type} {c : LocalGroup p → ℂ_[p]} {m : ℕ}

theorem eventually_subgroup {q : LocalGroup p → Prop} (h : ∀ᶠ g in 𝓝 1, q g) :
    ∀ᶠ U : OpenSubgroup (LocalGroup p) in atBot, ∀ g ∈ U, q g :=
  (eventually_nhds_one_iff.1 h).elim fun U h => (eventually_le_atBot U).mono fun _ le g hg => h g (le hg)

theorem tendsto_conj (σ : LocalGroup p) : Tendsto (σ * · * σ⁻¹) (𝓝 1) (𝓝 1) :=
  (IsTopologicalGroup.continuous_conj σ).tendsto' _ _ (by simp)

theorem tendsto_commutator (σ : LocalGroup p) : Tendsto (fun g : LocalGroup p => ⁅σ, g⁆) (𝓝 1) (𝓝 1) :=
  ((IsTopologicalGroup.continuous_conj σ).mul continuous_inv).tendsto' 1 1 (by simp)

structure IsGerm [Monoid A] [TopologicalSpace A] (ρ : LocalGroup p → A) : Prop where
  tendsto : Tendsto ρ (𝓝 1) (𝓝 1)
  mul : ∀ᶠ U : OpenSubgroup (LocalGroup p) in atBot, ∀ g ∈ U, ∀ h ∈ U, ρ (g * h) = ρ g * ρ h

namespace IsGerm
variable [Monoid A] [TopologicalSpace A] {ρ : LocalGroup p → A} (hρ : IsGerm ρ)
include hρ

theorem map [Monoid B] [TopologicalSpace B] (f : A →* B) (hf : Continuous f) : IsGerm fun g => f (ρ g) :=
  ⟨(hf.tendsto' _ _ f.map_one).comp hρ.1, hρ.2.mono fun U h a ha b hb => by rw [h a ha b hb, f.map_mul]⟩

theorem map_one [T1Space A] : ρ 1 = 1 := eq_of_tendsto_nhds hρ.1

theorem exists_hom [T1Space A] [ContinuousMul A] : ∀ᶠ U : OpenSubgroup (LocalGroup p) in atBot,
    ∃ f : U.toSubgroup →* A, Continuous f ∧ ∀ g, f g = ρ g :=
  hρ.2.mono fun _ h => ⟨⟨⟨(ρ ·), hρ.map_one⟩, fun a b => h a a.2 b b.2⟩,
    continuous_of_tendsto_nhds_one _ (hρ.1.comp (continuous_subtype_val.tendsto 1)), fun _ => rfl⟩

theorem map_conj (σ : LocalGroup p) : ∀ᶠ g in 𝓝 1, ρ ⁅σ, g⁆ * ρ g = ρ (σ * g * σ⁻¹) := by
  obtain ⟨U, h⟩ := hρ.2.exists
  filter_upwards [U.mem_nhds_one, tendsto_commutator σ U.mem_nhds_one] with g a b
  rw [← h ⁅σ, g⁆ b g a, commutatorElement_def, inv_mul_cancel_right]

end IsGerm

theorem IsGerm.map_commutator [NormedField A] {f : LocalGroup p → A} (hf : IsGerm f) :
    ∀ᶠ U : OpenSubgroup (LocalGroup p) in atBot, ∀ a ∈ U, ∀ b ∈ U, f ⁅a, b⁆ = 1 :=
  hf.mul.mono fun U h a ha b hb => by
    rw [commutatorElement_def, h _ (mul_mem (mul_mem ha hb) (inv_mem ha)) _ (inv_mem hb), h _ (mul_mem ha hb) _ (inv_mem ha),
      mul_comm (f (a * b)), ← h _ (inv_mem ha) _ (mul_mem ha hb), inv_mul_cancel_left, ← h _ hb _ (inv_mem hb), mul_inv_cancel,
      hf.map_one]

theorem cyclotomicValue_ne_zero (g : LocalGroup p) : cyclotomicValue g ≠ 0 := (map_ne_zero _).2 (cyclotomic_ne_zero g)

def HasWeight (c : LocalGroup p → ℂ_[p]) (m : ℕ) : Prop :=
  ∃ x ≠ 0, ∀ᶠ g in 𝓝 1, cyclotomicValue g ^ m * act g x = c g * x

theorem hasWeight_of_dual {x : ℂ_[p]} (x0 : x ≠ 0) (h : ∀ᶠ g in 𝓝 1, c g * act g x = cyclotomicValue g ^ m * x) :
    HasWeight c m :=
  ⟨x⁻¹, inv_ne_zero x0, h.mono fun g h => by
    rw [map_inv₀, ← div_eq_mul_inv, ← div_eq_mul_inv, div_eq_div_iff ((map_ne_zero _).2 x0) x0, h]⟩

theorem HasWeight.eq_zero_iff (h : HasWeight c m) (tate : AxSenTate p) : m = 0 ↔ HasPeriod c := by
  refine ⟨fun e => by simpa [HasWeight, HasPeriod, e] using h, fun ⟨y, y0, hy⟩ => by_contra fun ne => ?_⟩
  obtain ⟨x, x0, hx⟩ := h
  obtain ⟨U, hU⟩ := eventually_nhds_one_iff.1 (hx.and hy)
  refine div_ne_zero x0 y0 (tate.twisted U m _ (mod_cast ne) fun g hg => ?_)
  rw [zpow_natCast, Algebra.smul_def, map_pow, ← cyclotomicValue, map_div₀, ← mul_div_assoc,
    div_eq_div_iff ((map_ne_zero _).2 y0) y0, (hU g hg).1, (hU g hg).2]
  ring

def IsHodgeTateCharacter (δ : LocalGroup p → ℚ_[p]) : Prop := IsGerm δ ∧ ∃ m, HasWeight (fun g => algebraMap _ _ (δ g)) m

theorem IsHodgeTateCharacter.hasPeriod {δ : LocalGroup p → ℚ_[p]} (h : IsHodgeTateCharacter δ) (σ : LocalGroup p) :
    HasPeriod fun g => algebraMap _ ℂ_[p] (δ ⁅σ, g⁆) := by
  obtain ⟨germ, m, x, x0, hx⟩ := h
  refine ⟨act σ⁻¹ x / x, by simpa, ?_⟩
  filter_upwards [hx, (tendsto_conj σ).eventually hx, germ.map_conj σ] with g h h' e
  have : cyclotomic (σ * g * σ⁻¹) = cyclotomic g := by
    rw [cyclotomic_mul, mul_comm, ← cyclotomic_mul, inv_mul_cancel_left]
  replace h' := congrArg (act σ⁻¹) h'
  rw [map_mul, map_mul, map_pow, cyclotomicValue, this, act_algebraMap, act_algebraMap, ← e, ← act_mul, mul_assoc σ,
    inv_mul_cancel_left, act_mul, map_mul, ← cyclotomicValue] at h'
  rw [map_div₀, ← mul_div_assoc, div_eq_div_iff ((map_ne_zero _).2 x0) x0]
  refine mul_left_cancel₀ (pow_ne_zero m (cyclotomicValue_ne_zero g)) ?_
  linear_combination x * h' - algebraMap _ ℂ_[p] (δ ⁅σ, g⁆) * act σ⁻¹ x * h

variable (p) in
def characterKernels : Filter (LocalGroup p) := 𝓝 1 ⊓ ⨅ δ : Subtype (IsHodgeTateCharacter (p := p)), 𝓟 {g | δ.1 g = 1}

theorem IsHodgeTateCharacter.eventually_eq_one {δ : LocalGroup p → ℚ_[p]} (h : IsHodgeTateCharacter δ) :
    ∀ᶠ g in characterKernels p, δ g = 1 :=
  mem_inf_of_right (mem_iInf_of_mem ⟨δ, h⟩ (mem_principal_self _))

variable [NormedRing A] [NormedAlgebra ℚ_[p] A] [CompleteSpace A] {a : A}

theorem map_log [NormedRing B] [NormedAlgebra ℚ_[p] B] (f : A →ₐ[ℚ_[p]] B) (hf : Continuous f) (h : ‖a - 1‖ < 1) :
    f (log p a) = log p (f a) :=
  ((hasSum_log p h).map f hf).tsum_eq.symm.trans (tsum_congr fun _ => by simp)

theorem act_log_eq_log_act (g : LocalGroup p) {x : ℂ_[p]} (h : ‖x - 1‖ < 1) : act g (log p x) = log p (act g x) :=
  map_log ⟨act g, act_algebraMap g⟩ (continuous_act g) h

theorem map_log_prod {ι : Type} [Fintype ι] [DecidableEq ι] (l : A × (ι → ℚ_[p]) →ₗ[ℚ_[p]] ℂ_[p]) {x : A × (ι → ℚ_[p])}
    (h : ‖x - 1‖ < 1) : l (log p x) = l (log p x.1, 0) + ∑ i, log p (algebraMap _ ℂ_[p] (x.2 i)) * l (0, Pi.single i 1) := by
  have fst : (log p x).1 = log p x.1 := map_log (.fst ℚ_[p] _ _) continuous_fst h
  have snd (i) : algebraMap _ ℂ_[p] ((log p x).2 i) = log p (algebraMap _ _ (x.2 i)) :=
    map_log (((Algebra.ofId ℚ_[p] ℂ_[p]).comp (Pi.evalAlgHom ℚ_[p] (fun _ => ℚ_[p]) i)).comp (.snd ℚ_[p] A _))
      (by exact (continuous_algebraMap ℚ_[p] ℂ_[p]).comp ((continuous_apply i).comp continuous_snd)) h
  simp only [← fst, ← snd, ← Algebra.smul_def, ← l.map_smul, ← map_sum l, ← l.map_add]
  refine congrArg l ?_
  ext <;> simp [Prod.fst_sum, Prod.snd_sum, Pi.single_apply]

theorem hasLog_map {K ι : Type} [NormedField K] [NormedAlgebra ℚ_[p] K] [Fintype ι] [DecidableEq ι]
    (f : A →ₐ[ℚ_[p]] Matrix ι ι K) (hf : Continuous f) (h : ‖a - 1‖ < 1) : HasLog p (f a) (f (log p a)) :=
  ((hf.tendsto _).comp (hasTangent_log p h)).congr fun j => by
    rw [Function.comp_apply, map_smul, algebra_compatible_smul K]
    simp

theorem hasPeriod_iff (hc : Tendsto c (𝓝 1) (𝓝 1)) : HasPeriod c ↔ ∃ z, ∀ᶠ g in 𝓝 1, act g z = log p (c g) + z := by
  have near : ∀ᶠ x : ℂ_[p] in 𝓝 1, ‖x - 1‖ ≤ 4⁻¹ := (eventually_norm_sub_lt 1 (by norm_num)).mono fun _ => le_of_lt
  have key {x : ℂ_[p]} (hx : ‖x - 1‖ ≤ 4⁻¹) : ∀ᶠ g in 𝓝 1, act g x = c g * x ↔ act g (log p x) = log p (c g) + log p x := by
    filter_upwards [hc.eventually near] with g hg
    have mul := norm_mul_sub_one_le hg hx
    have : log p (c g * x) = log p (c g) + log p x := tendsto_nhds_unique (hasTangent_log p (by linarith)) <| by
      simp only [mul_pow]
      exact (hasTangent_log p (by linarith)).mul (hasTangent_log p (by linarith))
    rw [act_log_eq_log_act g (by linarith), ← this, ← norm_sub_eq_zero_iff, ← norm_log_sub_log p _ mul, norm_sub_eq_zero_iff]
    rwa [← norm_act g, map_sub, map_one] at hx
  have ne {x : ℂ_[p]} (hx : ‖x - 1‖ ≤ 4⁻¹) : x ≠ 0 := by rintro rfl; norm_num at hx
  have dense {q : ℂ_[p] → Prop} {x} (h : ∀ᶠ y in 𝓝 x, q y) : ∃ y, q y ∧ ∀ᶠ g in 𝓝 1, act g y = y :=
    have ⟨y, hy⟩ := UniformSpace.Completion.denseRange_coe.mem_nhds h
    ⟨_, hy, mem_of_superset (Tate.openStabilizer y).mem_nhds_one fun g hg => (act_coe g y).trans (congrArg _ hg)⟩
  refine ⟨fun ⟨x, x0, hx⟩ => ?_, fun ⟨z, hz⟩ => ?_⟩
  · have : Tendsto (x / ·) (𝓝 x) (𝓝 1) := div_self x0 ▸ tendsto_const_nhds.div tendsto_id x0
    obtain ⟨y, hy, fix⟩ := dense (this.eventually near)
    use log p (x / y)
    filter_upwards [hx, fix, key hy] with g hx fix key
    rw [← key, map_div₀, hx, fix, mul_div_assoc]
  · have onto := ApproximatesLinearOn.image_mem_nhds (f := log p) (f' := .id ℂ_[p] ℂ_[p]) (c := 2⁻¹)
      (fun _ ha _ hb => by simpa using norm_log_sub_log_sub_le_half_mul p ha hb) ⟨id, 1, by simp, by simp⟩ near (.inr (by norm_num))
    obtain ⟨y, ⟨x, hx, e⟩, fix⟩ := dense (((continuous_sub_left z).tendsto' z _ (by simp)).eventually_mem onto)
    use x, ne hx
    filter_upwards [hz, fix, key hx] with g hz fix key
    rw [key, e, map_sub, hz, fix, add_sub_assoc]

variable [FiniteDimensional ℚ_[p] A] (cartan : Cartan p) {ρ : LocalGroup p → A}
include cartan

theorem exists_linearMap (hρ : IsGerm ρ) (hc : IsGerm c) (ker : ∀ᶠ g in 𝓝 1, ρ g = 1 → c g = 1) :
    ∃ l : A →ₗ[ℚ_[p]] ℂ_[p], ∀ᶠ g in 𝓝 1, l (log p (ρ g)) = log p (c g) := by
  obtain ⟨U, ⟨r, hr, er⟩, ⟨s, hs, es⟩, hU⟩ := (hρ.exists_hom.and (hc.exists_hom.and (eventually_subgroup (ker.and
    ((hρ.1.eventually (eventually_norm_sub_lt 1 one_pos)).and (hc.1.eventually (eventually_norm_sub_lt 1 one_pos))))))).exists
  have := Levels.compactSpace_openSubgroup U
  let R := span ℚ_[p] (Set.range fun g => (log p (r g), log p (s g)))
  obtain ⟨l, hl⟩ := Forms.Rigidity.MochizukiProPIsomorphism.exists_linear_selection R
  refine ⟨l, mem_of_superset U.mem_nhds_one fun g hg => sub_eq_zero.1 ?_⟩
  have mem : (log p (ρ g), log p (c g)) ∈ R := subset_span ⟨⟨g, hg⟩, by simp only [er, es]⟩
  obtain ⟨x, hx⟩ := Finsupp.mem_span_range_iff_exists_finsupp.1 (sub_mem (hl _ _ mem) mem)
  rw [Finsupp.sum, ← Finset.sum_coe_sort] at hx
  simp only [Prod.smul_mk, ← prod_mk_sum, Prod.mk_sub_mk, sub_self, Prod.mk.injEq] at hx
  let f := Algebra.leftMulMatrix (Module.finBasis ℚ_[p] A)
  let f' := IsScalarTower.toAlgHom ℚ_[p] ℂ_[p] (Matrix Unit Unit ℂ_[p])
  have hf : Continuous f := f.toLinearMap.continuous_of_finiteDimensional
  have hf' : Continuous f' := continuous_algebraMap _ _
  have := cartan U.toSubgroup ℂ_[p] x.support _ _ (f.toMonoidHom.comp r) (f'.toMonoidHom.comp s) (·.1) _ _
    (fun i => algebraMap _ _ (x i)) (hf.comp hr) (hf'.comp hs) (fun i => hasLog_map (a := r i) f hf (er i ▸ (hU _ i.1.2).2.1))
    (fun i => hasLog_map (a := s i) f' hf' (es i ▸ (hU _ i.1.2).2.2)) <| by
      simpa only [map_sum, map_smul, map_zero, algebraMap_smul] using!
        congrArg (fun a => (Algebra.ofId ℚ_[p] ℂ_[p]).mapMatrix (f a)) hx.1
  rw [span_eq_bot.2, Submodule.mem_bot] at this
  · simpa only [← hx.2, ← map_eq_zero f', map_sum, map_smul, algebraMap_smul] using this
  rintro _ ⟨n, hn, rfl⟩
  simp [es, (hU n n.2).1 (er n ▸ (map_eq_one_iff f (Algebra.leftMulMatrix_injective _)).1 hn)]

theorem exists_invariant_linearMap (hρ : IsGerm ρ) (hc : IsGerm c) (ker : ∀ᶠ g in 𝓝 1, ρ g = 1 → c g = 1)
    (period : HasPeriod c) :
    ∃ l : A →ₗ[ℚ_[p]] ℂ_[p], ∀ᶠ g in 𝓝 1, l (log p (ρ g)) = log p (c g) ∧ ∀ a, act g (l a) = l a := by
  obtain ⟨l, hl⟩ := exists_linearMap cartan hρ hc ker
  obtain ⟨x, x0, hx⟩ := period
  obtain ⟨U, mul, hx⟩ := (hc.2.and (eventually_subgroup hx)).exists
  let I : Submodule ℚ_[p] ℂ_[p] := ⟨⟨⟨{z | ∀ g ∈ U, act g z = z}, by simp +contextual⟩, by simp⟩, by simp +contextual⟩
  obtain ⟨π, hπ⟩ := I.subtype.exists_leftInverse_of_injective I.ker_subtype
  use I.subtype ∘ₗ π ∘ₗ l
  filter_upwards [hl, U.mem_nhds_one, hc.1.eventually (eventually_norm_sub_lt 1 one_pos)] with g hl hg near
  refine ⟨(congrArg Subtype.val (LinearMap.congr_fun hπ ⟨l _, fun h hh => ?_⟩)).trans hl, fun a => (π _).2 g hg⟩
  rw [hl, act_log_eq_log_act h near]
  refine congrArg _ (mul_right_cancel₀ ((map_ne_zero (act h)).2 x0) ?_)
  rw [← map_mul, ← hx g hg, ← act_mul, hx _ (mul_mem hh hg), mul h hh g hg, hx h hh]
  ring

theorem exists_expansion (hρ : IsGerm ρ) (hc : IsGerm c) (ker : ∀ᶠ g in characterKernels p, ρ g = 1 → c g = 1)
    (period : HasPeriod c) : ∃ (S : Finset (Subtype (IsHodgeTateCharacter (p := p)))) (l : A →ₗ[ℚ_[p]] ℂ_[p]) (s : S → ℂ_[p]),
      ∀ᶠ g in 𝓝 1, log p (c g) = l (log p (ρ g)) + ∑ δ : S, log p (algebraMap _ ℂ_[p] (δ.1.1 g)) * s δ ∧
        ∀ δ, act g (s δ) = s δ := by
  classical
  obtain ⟨N, hN, _, hS, sub⟩ := mem_inf_iff_superset.1 ker
  obtain ⟨S, hS⟩ := Set.exists_finite_iff_finset.1 ((hasBasis_iInf_principal_finite _).mem_iff.1 hS)
  have germ : IsGerm fun g => (ρ g, fun δ : S => δ.1.1 g) :=
    ⟨hρ.1.prodMk_nhds (tendsto_pi_nhds.2 fun δ => δ.1.2.1.1), (hρ.2.and (eventually_all.2 fun δ : S => δ.1.2.1.2)).mono
      fun U h a ha b hb => Prod.ext (h.1 a ha b hb) (funext fun δ => h.2 δ a ha b hb)⟩
  obtain ⟨l, hl⟩ := exists_invariant_linearMap cartan germ hc (mem_of_superset hN fun g hg e =>
    sub ⟨hg, hS (Set.mem_iInter₂.2 fun δ hδ => congrFun (Prod.mk_eq_one.1 e).2 ⟨δ, hδ⟩)⟩ (Prod.mk_eq_one.1 e).1) period
  refine ⟨S, l ∘ₗ .inl _ _ _, fun δ => l (0, Pi.single δ 1), ?_⟩
  filter_upwards [hl, germ.1.eventually (eventually_norm_sub_lt 1 one_pos)] with g hl near
  exact ⟨hl.1.symm.trans (map_log_prod l near), fun _ => hl.2 _⟩

omit [CompleteSpace A] in
theorem eventually_hasPeriod_conj (hρ : IsGerm ρ) : ∀ᶠ σ : LocalGroup p in 𝓝 1, ∀ c, IsGerm c →
    (∀ᶠ g in characterKernels p, ρ g = 1 → c g = 1) → HasPeriod c → HasPeriod fun g => c (σ * g * σ⁻¹) := by
  have := FiniteDimensional.complete ℚ_[p] A
  let L (U : OpenSubgroup (LocalGroup p)) := span ℚ_[p] (Set.image2 (fun a b : LocalGroup p => log p (ρ ⁅a, b⁆)) U U)
  obtain ⟨V, hV⟩ := exists_minimalFor_of_wellFoundedLT (fun _ => True) L ⟨⊤, trivial⟩
  filter_upwards [V.mem_nhds_one] with σ hσ c hc ker period
  obtain ⟨S, l, s, h⟩ := exists_expansion cartan hρ hc ker period
  have zero : L V ≤ LinearMap.ker l := by
    obtain ⟨U, le, h, hc, hδ⟩ := ((eventually_le_atBot V).and ((eventually_subgroup h).and
      (hc.map_commutator.and (eventually_all.2 fun δ : S => δ.1.2.1.map_commutator)))).exists
    refine (hV.2 (j := U) trivial (span_mono (Set.image2_subset le le))).trans
      (span_le.2 (Set.image2_subset_iff.2 fun a (ha : a ∈ U) b (hb : b ∈ U) => ?_))
    simpa [hc a ha b hb, hδ _ a ha b hb] using
      (h ⁅a, b⁆ (mul_mem (mul_mem (mul_mem ha hb) (inv_mem ha)) (inv_mem hb))).1.symm
  choose z hz using fun δ : S => (hasPeriod_iff (((continuous_algebraMap ℚ_[p] ℂ_[p]).tendsto' _ _ (map_one _)).comp
    (δ.1.2.1.1.comp (tendsto_commutator σ)))).1 (δ.1.2.hasPeriod σ)
  refine .mul ((hasPeriod_iff (hc.1.comp (tendsto_commutator σ))).2 ⟨∑ δ, z δ * s δ, ?_⟩) period (hc.map_conj σ)
  filter_upwards [eventually_all.2 hz, (tendsto_commutator σ).eventually h, h, V.mem_nhds_one] with g hz expand fix hg
  have : l (log p (ρ ⁅σ, g⁆)) = 0 := zero (subset_span ⟨σ, hσ, g, hg, rfl⟩)
  simp only [map_sum, map_mul, hz, fix.2, Function.comp_apply, expand.1, this, zero_add, add_mul, Finset.sum_add_distrib]

end MainClauses.AnabelianReciprocity.ProP.Two.Torelli
