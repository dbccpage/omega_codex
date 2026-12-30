import Gln.AnabelianGeometry.ReciprocityLaw.GoodPlaces.RootOfUnityPart
import Gln.AnabelianGeometry.ReciprocityLaw.GoodPlaces.Zariski

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.GoodPlaces
open Matrix Module Filter Topology MeasureTheory

section matrices
variable {k : Type} [Field k] {N : ℕ} {A B P Q : Matrix (Fin N) (Fin N) k}

open Classical in
def traceOn (W : Submodule k (Fin N → k)) (P : Matrix (Fin N) (Fin N) k) : k :=
  if h : ∀ x ∈ W, toLin' P x ∈ W then LinearMap.trace k _ ((toLin' P).restrict h) else 0

def rootTrace (A : Matrix (Fin N) (Fin N) k) : Matrix (Fin N) (Fin N) k → k := traceOn (rootPart A)

theorem rootTrace_eq (h : ∀ x ∈ rootPart A, toLin' P x ∈ rootPart A) :
    rootTrace A P = LinearMap.trace k _ ((toLin' P).restrict h) := by
  unfold rootTrace traceOn
  split_ifs <;> rfl

theorem rootTrace_congr (h : rootPart A = rootPart B) : rootTrace A = rootTrace B :=
  congrArg traceOn h

theorem rootTrace_eq_of_equiv (e : rootPart A ≃ₗ[k] rootPart B)
    (hP : ∀ x ∈ rootPart A, P *ᵥ x ∈ rootPart A)
    (h : ∀ x : rootPart A, (e ⟨_, hP x x.2⟩).1 = Q *ᵥ e x) : rootTrace A P = rootTrace B Q := by
  have hQ : ∀ x : rootPart B, Q *ᵥ x ∈ rootPart B := e.surjective.forall.2 fun x => h x ▸ (e _).2
  rw [rootTrace_eq hP, rootTrace_eq fun x hx => hQ ⟨x, hx⟩, ← LinearMap.trace_conj' _ e]
  congr 1
  exact LinearMap.ext fun x => Subtype.ext ((h (e.symm x)).trans (by simp; rfl))

theorem exists_fitting_projection (A : Matrix (Fin N) (Fin N) k) :
    ∃ m ≥ N, ∃ P, A ^ m * P = 0 ∧ (A ^ m + P).det ≠ 0 ∧ ∀ Q, Commute A Q → Commute P Q := by
  obtain ⟨m, h, hm⟩ :=
    ((toLin' A).eventually_isCompl_ker_pow_range_pow.and (eventually_ge_atTop N)).exists
  rw [← toLin'_pow] at h
  obtain ⟨P, hP⟩ := toLin'.surjective (Submodule.projection _ _ h)
  have app (x) : P *ᵥ x = Submodule.projection _ _ h x := congr($hP x)
  have mem (x) : A ^ m *ᵥ P *ᵥ x = 0 := app x ▸ Submodule.projection_apply_mem h x
  have left (x) (hx : A ^ m *ᵥ x = 0) : P *ᵥ x = x :=
    (app x).trans (Submodule.projection_apply_of_mem_left h hx)
  have right (x) : P *ᵥ A ^ m *ᵥ x = 0 :=
    (app _).trans ((Submodule.projection_apply_eq_zero_iff h).2 ⟨x, rfl⟩)
  refine ⟨m, hm, P, ext_iff_mulVec.2 (by simpa using mem), fun h0 => ?_, fun Q hQ => ?_⟩
  · obtain ⟨x, hx, h0⟩ := exists_mulVec_eq_zero_iff.2 h0
    have := congr(P *ᵥ $h0)
    rw [add_mulVec, mulVec_add, right, left _ (mem x), zero_add, mulVec_zero] at this
    exact hx ((left x (by simpa [add_mulVec, this] using h0)).symm.trans this)
  · have comm (x) : A ^ m *ᵥ Q *ᵥ x = Q *ᵥ A ^ m *ᵥ x := by simp [(hQ.pow_left m).eq]
    refine ext_iff_mulVec.2 fun x => ?_
    obtain ⟨y, hy : A ^ m *ᵥ y = 0, _, ⟨z, rfl⟩, rfl⟩ :=
      Submodule.mem_sup.1 (h.sup_eq_top.ge (Submodule.mem_top (x := x)))
    simp only [← mulVec_mulVec, mulVec_add, toLin'_apply, ← comm, right, mulVec_zero, left y hy,
      left (Q *ᵥ y) (by rw [comm, hy, mulVec_zero])]

open scoped Matrix.Norms.Operator in
theorem tendsto_inv_pow (A : GL (Fin N) ℂ) (h : ∀ z ∈ A.val.charpoly.roots, 1 < ‖z‖) :
    Tendsto (fun n : ℕ => A⁻¹.val ^ n) atTop (𝓝 0) := by
  nontriviality Matrix (Fin N) (Fin N) ℂ
  have : CompleteSpace (Matrix (Fin N) (Fin N) ℂ) := FiniteDimensional.complete ℂ _
  have lt := spectrum.spectralRadius_lt_of_forall_lt A⁻¹.val (r := 1) fun z hz => by
    rw [← spectrum.map_inv, Set.mem_inv, mem_spectrum_iff_isRoot_charpoly] at hz
    have := h _ ((Polynomial.mem_roots (charpoly_monic _).ne_zero).2 hz)
    rw [norm_inv, one_lt_inv_iff₀] at this
    exact this.2
  obtain ⟨r, hr, hr1⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 lt
  refine squeeze_zero_norm' ?_ (tendsto_pow_atTop_nhds_zero_of_lt_one r.2 (ENNReal.coe_lt_coe.1 hr1))
  filter_upwards [(spectrum.pow_nnnorm_pow_one_div_tendsto_nhds_spectralRadius _).eventually
    (eventually_le_nhds hr), eventually_gt_atTop 0] with n hn h0
  rw [one_div, ENNReal.rpow_inv_le_iff (by positivity), ENNReal.rpow_natCast] at hn
  exact (mod_cast hn : ‖A⁻¹.val ^ n‖₊ ≤ r ^ n)

end matrices

variable {G : Type} [Group G] [TopologicalSpace G] {ℓ N : ℕ} [Fact ℓ.Prime]
  (ρ : G →ₜ* GL (Fin N) ℚ_[ℓ])

def IsGeneric (g : G) : Prop :=
  ∀ g', finrank ℚ_[ℓ] (rootPart (ρ g).val) ≤ finrank ℚ_[ℓ] (rootPart (ρ g').val)

def IsExpanding (ι : ℚ_[ℓ] →+* ℂ) (g : G) : Prop :=
  ∀ z ∈ ((ρ g).val.charpoly.map ι).roots, 1 < ‖z‖

theorem exists_isGeneric : ∃ g, IsGeneric ρ g :=
  ⟨_, fun g => Function.argmin_le (fun g => finrank ℚ_[ℓ] (rootPart (ρ g).val)) g⟩

theorem rootPart_map_pow (g : G) {n : ℕ} (hn : n ≠ 0) :
    rootPart (ρ (g ^ n)).val = rootPart (ρ g).val := by
  rw [map_pow, Units.val_pow_eq_pow_val, rootPart_pow _ hn]

def rootPartConj (a g : G) : rootPart (ρ g).val ≃ₗ[ℚ_[ℓ]] rootPart (ρ (a * g * a⁻¹)).val where
  toFun x := ⟨(ρ a).val *ᵥ x, mulVec_mem_rootPart (by simp) x.2⟩
  invFun x := ⟨(ρ a⁻¹).val *ᵥ x, mulVec_mem_rootPart (by simp [mul_assoc]) x.2⟩
  map_add' x y := Subtype.ext (mulVec_add _ x.1 y.1)
  map_smul' c x := Subtype.ext (mulVec_smul _ c x.1)
  left_inv _ := by simp
  right_inv _ := by simp

theorem isGeneric_pow {g : G} {n : ℕ} (hn : n ≠ 0) : IsGeneric ρ (g ^ n) ↔ IsGeneric ρ g := by
  rw [IsGeneric, rootPart_map_pow ρ g hn, IsGeneric]

theorem isGeneric_conj {a g : G} : IsGeneric ρ (a * g * a⁻¹) ↔ IsGeneric ρ g := by
  rw [IsGeneric, ← (rootPartConj ρ a g).finrank_eq, IsGeneric]

theorem IsGeneric.eq_bot {ρ : G →ₜ* GL (Fin N) ℚ_[ℓ]} {g g' : G} (h : IsGeneric ρ g)
    (h' : rootPart (ρ g').val = ⊥) : rootPart (ρ g).val = ⊥ :=
  Submodule.finrank_eq_zero.1 (Nat.le_zero.1 ((h g').trans (Submodule.finrank_eq_zero.2 h').le))

theorem eventually_eq_one_of_finite {Δ : Subgroup G} (h : (ρ '' Δ).Finite) :
    ∀ᶠ g in 𝓝 1, g ∈ Δ → ρ g = 1 := by
  filter_upwards [(map_continuous ρ).tendsto' 1 1 (map_one ρ)
    ((h.subset (Set.sep_subset _ (· ≠ 1))).isClosed.compl_mem_nhds (by simp))] with g hg hΔ
  exact not_not.1 fun h => hg ⟨⟨g, hΔ, rfl⟩, h⟩

variable [IsTopologicalGroup G] [CompactSpace G] [TotallyDisconnectedSpace G]

theorem exists_openNormalSubgroup {p : G → Prop} (h : ∀ᶠ g in 𝓝 1, p g) :
    ∃ H : OpenNormalSubgroup G, ∀ g ∈ H, p g := by
  obtain ⟨W, hp, hW, h1⟩ := eventually_nhds_iff.1 h
  exact (ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one hW h1).imp
    fun H hH g hg => hp g (hH hg)

theorem exists_forall_pow {p : G → Prop} (h : ∀ᶠ g in 𝓝 1, p g) : ∃ n ≠ 0, ∀ g, p (g ^ n) := by
  obtain ⟨H, hH⟩ := exists_openNormalSubgroup h
  exact ⟨_, H.toSubgroup.index_ne_zero_of_finite, fun g => hH _ (H.toSubgroup.pow_index_mem g)⟩

section normal
variable {ρ} {Δ : Subgroup G} [Δ.Normal] (hΔ : ∀ᶠ g in 𝓝 1, g ∈ Δ → ρ g = 1) {g g' δ : G}
include hΔ

theorem exists_map_pow_eq : ∃ n ≠ 0, ∀ g g' : G, g⁻¹ * g' ∈ Δ → ρ (g ^ n) = ρ (g' ^ n) := by
  obtain ⟨H, hH⟩ := exists_openNormalSubgroup hΔ
  obtain ⟨n, hn, h⟩ := exists_forall_pow (p := (· ∈ H)) H.toOpenSubgroup.mem_nhds_one
  refine ⟨n, hn, fun g g' hg => inv_mul_eq_one.1 ?_⟩
  rw [← map_inv, ← map_mul]
  exact hH _ (mul_mem (inv_mem (h g)) (h g')) (QuotientGroup.eq.1 (by simp [QuotientGroup.eq.2 hg]))

theorem rootPart_eq_of_mem (h : g⁻¹ * g' ∈ Δ) : rootPart (ρ g).val = rootPart (ρ g').val := by
  obtain ⟨n, hn, H⟩ := exists_map_pow_eq hΔ
  rw [← rootPart_map_pow ρ g hn, H g g' h, rootPart_map_pow ρ g' hn]

theorem exists_commute_pow : ∃ n ≠ 0, ∀ g, ∀ δ ∈ Δ, Commute ((ρ g).val ^ n) (ρ δ).val := by
  obtain ⟨n, hn, H⟩ := exists_map_pow_eq hΔ
  refine ⟨n, hn, fun g δ hδ => ?_⟩
  have := H g (δ * g * δ⁻¹) (QuotientGroup.eq.1 (by simp [(QuotientGroup.eq_one_iff δ).2 hδ]))
  rw [conj_pow, map_mul, map_mul, map_inv, eq_mul_inv_iff_mul_eq, map_pow] at this
  exact congr(($this).val)

theorem mulVec_mem_rootPart_of_mem (hδ : δ ∈ Δ) (x) (hx : x ∈ rootPart (ρ g).val) :
    (ρ δ).val *ᵥ x ∈ rootPart (ρ g).val := by
  obtain ⟨n, hn, H⟩ := exists_commute_pow hΔ
  rw [← rootPart_pow _ hn] at hx ⊢
  exact mulVec_mem_rootPart (H g δ hδ).symm hx

theorem IsGeneric.exists_polynomial (hg : IsGeneric ρ g) : ∃ f ∈ polynomials ρ, f g ≠ 0 ∧
    ∀ g', f g' ≠ 0 → IsGeneric ρ g' ∧
      ∀ δ ∈ Δ, rootTrace (ρ g').val (ρ δ).val = rootTrace (ρ g).val (ρ δ).val := by
  obtain ⟨a, ha, comm⟩ := exists_commute_pow hΔ
  obtain ⟨b, hb, ker⟩ := exists_forall_pow (eventually_rootPart_eq_ker ρ)
  obtain ⟨m, hm, P, h0, hdet, hP⟩ := exists_fitting_projection ((ρ g).val ^ (a * b) - 1)
  have mem (g x) : x ∈ rootPart (ρ g).val ↔ ((ρ g).val ^ (a * b) - 1) ^ m *ᵥ x = 0 := by
    rw [← rootPart_map_pow ρ g ha, ← rootPart_map_pow ρ _ hb, ker _ m hm, ← pow_mul, map_pow ρ]
    rfl
  refine ⟨_, det_mem_polynomials ρ (a * b) m P, hdet, fun g' hg' => ?_⟩
  let j : rootPart (ρ g').val →ₗ[ℚ_[ℓ]] rootPart (ρ g).val :=
    (toLin' P).restrict fun x _ => (mem _ _).2 (by simp [h0])
  have inj : Function.Injective j := (injective_iff_map_eq_zero j).2 fun x hx =>
    Subtype.ext <| eq_zero_of_mulVec_eq_zero hg' <| by
      rw [add_mulVec, (mem _ _).1 x.2, zero_add]
      exact congr(($hx).1)
  have le := j.finrank_le_finrank_of_injective inj
  refine ⟨fun _ => le.trans (hg _), fun δ hδ => rootTrace_eq_of_equiv
    (j.linearEquivOfInjective inj (le.antisymm (hg _))) (mulVec_mem_rootPart_of_mem hΔ hδ)
    fun x => ?_⟩
  change P *ᵥ _ *ᵥ x.1 = _ *ᵥ P *ᵥ x.1
  rw [pow_mul] at hP
  simp [(hP _ (((comm g δ hδ).pow_left b).sub_left (.one_left _))).eq]

theorem IsGeneric.rootTrace_eq [T2Space G] (hg : IsGeneric ρ g) (hg' : IsGeneric ρ g')
    (hδ : δ ∈ Δ) : rootTrace (ρ g).val (ρ δ).val = rootTrace (ρ g').val (ρ δ).val := by
  borelize G
  obtain ⟨U, hU, irr⟩ := exists_nhds_irreducible ρ .haar
  obtain ⟨n, hn, pow⟩ := exists_forall_pow (p := (· ∈ U)) hU
  have key {g} (hg : IsGeneric ρ g) : ∀ᵐ x ∂Measure.haar, x ∈ U →
      rootTrace (ρ x).val (ρ δ).val = rootTrace (ρ g).val (ρ δ).val := by
    obtain ⟨f, hf, h0, h⟩ := ((isGeneric_pow ρ hn).2 hg).exists_polynomial hΔ
    filter_upwards [irr f hf ⟨_, pow g, h0⟩] with x hx hxU
    rw [(h x (hx hxU)).2 δ hδ, rootTrace_congr (rootPart_map_pow ρ g hn)]
  obtain ⟨x, hx, h, h'⟩ := ((frequently_ae_mem_iff.2
    (Measure.measure_pos_of_mem_nhds .haar hU).ne').and_eventually ((key hg).and (key hg'))).exists
  exact (h hx).symm.trans (h' hx)

theorem IsGeneric.rootTrace_conj [T2Space G] (hg : IsGeneric ρ g) (hδ : δ ∈ Δ) (a : G) :
    rootTrace (ρ g).val (ρ (a * δ * a⁻¹)).val = rootTrace (ρ g).val (ρ δ).val := by
  rw [hg.rootTrace_eq hΔ ((isGeneric_conj ρ (a := a)).2 hg) (Subgroup.Normal.conj_mem ‹_› δ hδ a)]
  refine (rootTrace_eq_of_equiv (rootPartConj ρ a g) (mulVec_mem_rootPart_of_mem hΔ hδ)
    fun x => ?_).symm
  change (ρ a).val *ᵥ (ρ δ).val *ᵥ x.1 = (ρ (a * δ * a⁻¹)).val *ᵥ (ρ a).val *ᵥ x.1
  simp

end normal

theorem isOpen_isGeneric : IsOpen {g | IsGeneric ρ g} := by
  refine isOpen_iff_eventually.2 fun g (hg : IsGeneric ρ g) => ?_
  obtain ⟨f, hf, h0, h⟩ := hg.exists_polynomial (Δ := ⊥) (by simp +contextual)
  exact ((continuous_of_mem_polynomials hf).continuousAt.eventually_ne h0).mono
    fun x hx => (h x hx).1

variable {ρ} in
theorem IsExpanding.ae_rootPart_eq_bot [T2Space G] [MeasurableSpace G] [BorelSpace G]
    (μ : Measure G) [μ.IsHaarMeasure] {ι : ℚ_[ℓ] →+* ℂ} {x : G} (hx : IsExpanding ρ ι x) :
    ∀ᵐ g ∂μ, rootPart (ρ g).val = ⊥ := by
  obtain ⟨U, hU, irr⟩ := exists_nhds_irreducible ρ μ
  obtain ⟨b, hb, pow⟩ := exists_forall_pow (p := (· ∈ U)) hU
  simp only [rootPart_eq_bot_iff, ae_all_iff]
  intro n hn
  let r := (GeneralLinearGroup.map ι).comp ρ.toMonoidHom
  have lim := tendsto_inv_pow (r x) fun z hz => hx z (charpoly_map (ρ x).val ι ▸ hz)
  have large (a : G) : ∀ᶠ j : ℕ in atTop, ((ρ (a * x ^ j)).val ^ n - 1).det ≠ 0 := by
    have := (continuous_id.matrix_det.tendsto _).comp
      (((lim.mul_const (r a)⁻¹.val).pow n).const_sub 1)
    filter_upwards [this.eventually_ne (b₂ := 0) (by simp [hn])] with j hj h0
    have h1 : ((r (a * x ^ j) ^ n).val - 1).det = 0 := by
      have := congr(ι $h0)
      rwa [ι.map_det, map_sub, map_pow, map_one, map_zero] at this
    have := congr($h1 * (r (a * x ^ j) ^ n)⁻¹.val.det)
    rw [← det_mul, sub_mul, Units.mul_inv, one_mul, zero_mul, ← inv_pow, map_mul, map_pow,
      _root_.mul_inv_rev, ← inv_pow] at this
    exact hj this
  have near (a : G) : ∀ᵐ g ∂μ, a⁻¹ * g ∈ U → ((ρ g).val ^ n - 1).det ≠ 0 := by
    obtain ⟨j, hj⟩ := eventually_atTop.1 (large a)
    have := irr _ (translate_mem_polynomials (det_mem_polynomials ρ n 1 0) a) ⟨_, pow (x ^ j), by
      simpa only [pow_one, add_zero, pow_mul] using hj (j * b) (Nat.le_mul_of_pos_right j (by omega))⟩
    simpa only [pow_one, add_zero, mul_inv_cancel_left] using (eventually_mul_left_iff μ a⁻¹).2 this
  obtain ⟨s, hs⟩ := finite_cover_nhds fun a : G =>
    show {g | a⁻¹ * g ∈ U} ∈ 𝓝 a from (continuous_const_mul a⁻¹).tendsto' a 1 (by simp) hU
  filter_upwards [(eventually_all_finset s).2 fun a _ => near a] with g hg
  obtain ⟨a, ha, h⟩ := Set.mem_iUnion₂.1 (hs.ge (Set.mem_univ g))
  exact hg a ha h

end MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.GoodPlaces
