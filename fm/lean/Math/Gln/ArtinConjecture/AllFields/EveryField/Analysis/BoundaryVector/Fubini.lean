import Gln.ArtinConjecture.AllFields.EveryField.Analysis.BoundaryVector.Monomials
import Gln.ArtinConjecture.AllFields.EveryField.Analysis.Measure.Rules
import Gln.ArtinConjecture.AllFields.EveryField.Analysis.CriticalModule.DominantCoefficients
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.BoundaryVectors.LocalTwistsFactor
noncomputable section
open scoped Classical Polynomial
namespace ArtinAllFields.EF.An.BoundaryVector
open ArtinSoluble ArtinSoluble.L ArtinSoluble.L.Loc Filter Topology
variable {p N h : ℕ} [Fact p.Prime] {𝔈 : Curve p} {K : PField p} [FiniteDimensional ℚ_[p] K] [NeZero N] (F : Model 𝔈 K)
  {s : Bool} {I : Type} {φ : I → GL (Fin N) K → ℂ_[p]} (P : Par N)
open ArtinSoluble.C.Rec (Pole)

theorem clopen {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] {A : Set G} (h : ∀ᶠ u in 𝓝 1, ∀ a ∈ A, a * u ∈ A) : IsClopen A := by
  refine ⟨⟨?_⟩, ?_⟩ <;> refine isOpen_iff_mem_nhds.2 fun a m => ?_ <;> rw [← map_mul_left_nhds_one]
  exacts [((continuous_inv.tendsto' 1 1 inv_one).eventually h).mono fun u k n => m (by simpa using k _ n), h.mono fun u k => k a m]

variable (h) in
structure IsLevelStableSet (A : Set (GL (Fin N) K)) : Prop where
  le : A ⊆ Vec.cpt K N
  mem : ∀ k ∈ A, ∀ z, ∀ u ∈ lev K N h, Vec.cen N F z * k * u ∈ A

variable (h) in
theorem isLv_ori (o) : IsLevelStableSet h F (idOrInverseTranspose (N := N) o ⁻¹' iwahoriSubgroup₈ K N) := ⟨fun x m => Circ.orient_orient₂ o x ▸ Circ.ori_mem_cptG o (Circ.iw_le_cptG m), fun k m z u l => by
  rw [Set.mem_preimage, map_mul, map_mul]
  exact (iwahoriSubgroup₈ K N).mul_mem (mul_mem (Circ.mem_iwahori_of_mem_nearCen F (Circ.ori_mem_nearCen F (h := h) o ⟨z⁻¹, by simp⟩)) m) (lev_le (Circ.ori_mem_lev o l))⟩

theorem isLv_nearCen : IsLevelStableSet h F (nearCen N F h) := ⟨fun _ m => Circ.iw_le_cptG (Circ.mem_iwahori_of_mem_nearCen F m), fun k ⟨y, m⟩ z u l => ⟨y * z⁻¹, by simpa [mul_assoc] using mul_mem m l⟩⟩

theorem isBox : IsBox F h (supp h F P) := ⟨Set.prod_mono (isLv_ori h F _).le (isLv_nearCen F).le, fun _ m _ _ a _ b => ⟨(isLv_ori h F _).mem _ m.1 _ _ a, (isLv_nearCen F).mem _ m.2 _ _ b⟩⟩

variable (s φ) in
def IsUniformlyDominant : Prop := ∃ h c, ∀ i, Under (doms N K s h) c (φ i)

theorem IsUniformlyDominant.twist (d : IsUniformlyDominant s φ) (le : ∀ i, ∀ x ∉ Vec.cpt K N, φ i x = 0) {ψ : I → Chars Kˣ ℂ_[p]} (af : Chars.Affinoid (.range ψ))
    (z : ∀ i, ∀ σ ∈ cmType K s, wt (ψ i) σ = 0) : IsUniformlyDominant s fun i x => ψ i x.det * φ i x := by
  obtain ⟨h, c, u⟩ := d
  obtain ⟨h', l, k⟩ := ((eventually_ge_atTop h).and (under_char (N := N) af (Set.forall_mem_range.2 z))).exists
  exact ⟨h', _, fun i => BoundedFunctionSets.of_eq (BoundedFunctionSets.under_doms_smul (k _ ⟨i, rfl⟩) ((u i).under_doms_mono l)) fun x => by by_cases m : x ∈ Vec.cpt K N <;> simp [m, le]⟩

theorem IsUniformlyDominant.sm {χ} (alg : IsAlg χ) (d : IsUniformlyDominant s fun i x => φ i x / algHom (integerWeights χ) x.det) (le : ∀ i, ∀ x ∉ Vec.cpt K N, φ i x = 0) :
    IsUniformlyDominant s fun i x => (χ x.det : ℂ_[p])⁻¹ • φ i x := by
  have af (ψ : Chars Kˣ ℂ_[p]) : Chars.Affinoid (.range fun _ : I => ψ) := ⟨fun g => ⟨_, Set.forall_mem_range.2 fun _ => le_rfl⟩, fun ε hε =>
    (Metric.tendsto_nhds.1 ((Units.continuous_val.comp (map_continuous ψ)).tendsto 1) ε hε).mono fun g h =>
      Set.forall_mem_range.2 fun _ => by simpa [dist_eq_norm] using h.le⟩
  refine cast (congrArg (IsUniformlyDominant s) (funext₂ fun i x => ?_)) (d.twist (by simp +contextual [le]) (af (algHom (integerWeights χ) / χ))
    fun _ σ _ => by rw [wt_div, alg, (isAlg_algHom _).1, (isAlg_algHom _).2, sub_self])
  change (algHom (integerWeights χ) x.det / χ x.det).val * _ = _ * _
  rw [Units.val_div_eq_div_val, div_mul_div_cancel₀' (Units.ne_zero _), div_eq_inv_mul]

variable (N s) in
def dom (χ : Kˣ →ₜ* ℂ_[p]ˣ) : Submodule ℂ_[p] (GL (Fin N) K → ℂ_[p]) where
  carrier := {φ | ∃ h c, Under (doms N K s h) c fun x => (χ x.det : ℂ_[p])⁻¹ • φ x}
  zero_mem' := ⟨0, 0, BoundedFunctionSets.of_eq (BoundedFunctionSets.zero le_rfl) (by simp)⟩
  add_mem' := fun ⟨h, c, u⟩ ⟨h', c', u'⟩ => ⟨max h h', max c c',
    BoundedFunctionSets.of_eq (((u.under_doms_mono le_sup_left).mono le_sup_left).add ((u'.under_doms_mono le_sup_right).mono le_sup_right)) (by simp [mul_add])⟩
  smul_mem' := fun r _ ⟨h, _, u⟩ => ⟨h, _, BoundedFunctionSets.of_eq (BoundedFunctionSets.const_smul u r) (by simp [mul_left_comm])⟩

theorem dilatedDistribution_eq_dilate (φ : GL (Fin N) K → ℂ_[p]) (x : Vec.Pt K) : tn F s φ x = dilate (x.n / 2 : ℕ) (tt F s fun g => (x.χ g.det : ℂ_[p])⁻¹ • φ g) := rfl

theorem tendsto_tn_of_tendsto {c} {x : Vec.Pt K} {y : ℕ → Vec.Pt K} {φ : GL (Fin N) K → ℂ_[p]} {ψ : ℕ → GL (Fin N) K → ℂ_[p]}
    (u : ∀ n, Under (doms N K s h) c fun g => ((y n).χ g.det : ℂ_[p])⁻¹ • ψ n g)
    (l : ∀ g : GL (Fin N) K, Tendsto (fun n => ((y n).χ g.det : ℂ_[p])⁻¹ • ψ n g) atTop (𝓝 ((x.χ g.det : ℂ_[p])⁻¹ • φ g))) (e : ∀ n, (y n).n = x.n) (α) :
    Tendsto (fun n => tn F s (ψ n) (y n) α) atTop (𝓝 (tn F s φ x α)) := by
  simp only [dilatedDistribution_eq_dilate, dilate, e]
  exact (tt_tendsto F (.of_forall u) l).tendsto_at _

theorem exists_form (s) (x : Vec.Pt K) (α) : ∃ T : _ →ₗ[ℂ_[p]] ℂ_[p], ∀ φ ∈ dom N s x.χ, tn F s φ x α = T φ := by
  obtain ⟨T, e⟩ := LinearMap.exists_extend (p := dom N s x.χ) (V' := ℂ_[p]) ⟨⟨fun φ => tn F s φ.1 x α,
    fun ⟨_, _, _, a⟩ ⟨_, _, _, b⟩ => by
      have := tt_add F a b
      rw [Pi.add_def] at this
      simp only [dilatedDistribution_eq_dilate, dilate, Submodule.coe_add, Pi.add_apply, smul_add, this]⟩,
    fun r ⟨_, _, _, a⟩ => by
      have := tt_smul F a r
      rw [Pi.smul_def] at this
      simp only [dilatedDistribution_eq_dilate, dilate, Submodule.coe_smul, Pi.smul_apply, ← smul_comm r, this, RingHom.id_apply]⟩
  exact ⟨T, fun φ m => (LinearMap.congr_fun e ⟨φ, m⟩).symm⟩

variable {F} in
theorem IsLevelStableSet.dom {A} (l : IsLevelStableSet h F A) {χ} (alg : IsAlg χ) {D : Emb p K → ℤ} (big : ∀ σ, N + D σ ≤ integerWeights χ σ) (m) : A.indicator (monom m D) ∈ dom N s χ := by
  have c : IsClopen A := clopen (mem_of_superset (basis_lev.mem h) fun u k a m => by simpa using l.mem a m 1 u k)
  have z (f : _ → ℂ_[p]) (x) (n : x ∉ Vec.cpt K N) : A.indicator f x = 0 := Set.indicator_of_notMem (fun m => n (l.le m)) _
  obtain ⟨h, c, u⟩ := (tt_pol F (s := s) (Φ := A.indicator 1) (φ := fun x => A.indicator (monom m D) x / algHom (integerWeights χ) x.det)
    ⟨(LocallyConstant.charFn ℂ_[p] c).2, .intro Vec.RationalInterpolation.isCompact_cpt (z 1)⟩ (fun σ => ∏ i, ∏ j, .X (i, j) ^ m σ i j) (k := integerWeights χ - D)
    (fun σ _ => le_sub_iff_add_le.2 (big σ)) fun x => by
      conv_lhs => rw [← add_sub_cancel D (integerWeights χ), algHom_add]
      by_cases k : x ∈ A <;> simp [k, monom, mul_div_mul_left]).1
  obtain ⟨h, c, u⟩ := IsUniformlyDominant.sm (φ := fun _ : Unit => A.indicator (monom m D)) alg ⟨h, c, fun _ => u⟩ fun _ => z _
  exact ⟨h, c, u ()⟩

theorem fubini {A B} (a : IsLevelStableSet h F A) (b : IsLevelStableSet h F B) {χ} (alg : IsAlg χ) {D : Emb p K → ℤ} (big : ∀ σ, N + D σ ≤ integerWeights χ σ) (m g) (T : _ →ₗ[ℂ_[p]] ℂ_[p])
    {Ω} (e : Ω = (A ×ˢ B).indicator fun k => monom m D (k.1 * g * k.2)) : (∀ k, (fun k' => Ω (k, k')) ∈ dom N (!s) χ) ∧ (fun k => T fun k' => Ω (k, k')) ∈ dom N s χ := by
  let Z : Submonoid (GL (Fin N) K → GL (Fin N) K → ℂ_[p]) := ⟨⟨{f | ∃ m m', ∀ k k', f k k' = monom m 0 k * monom m' 0 k'},
    fun ⟨m, m', e⟩ ⟨n, n', e'⟩ => ⟨m + n, m' + n', fun k k' => by
      rw [Pi.mul_apply, Pi.mul_apply, e, e', mul_mul_mul_comm, ← monom_add, ← monom_add, add_zero]⟩⟩, 0, 0, by simp [monom, algHom_apply]⟩
  have mem : ∏ σ, ∏ i, ∏ j, (∑ r, ∑ c, embIn ℂ_[p] σ (g⁻¹ r c) • fun k k' : GL (Fin N) K => embIn ℂ_[p] σ (k⁻¹ c j) * embIn ℂ_[p] σ (k'⁻¹ i r)) ^ m σ i j ∈
      Algebra.adjoin ℂ_[p] (Z : Set _) := prod_mem fun σ _ => prod_mem fun i _ => prod_mem fun j _ => pow_mem (sum_mem fun r _ => sum_mem fun c _ =>
    Subalgebra.smul_mem _ (Algebra.subset_adjoin (by exact ⟨_, _, fun k k' => (congrArg₂ _ (monom_single σ c j k) (monom_single σ i r k')).symm⟩)) _) _
  rw [← Subalgebra.mem_toSubmodule, Algebra.adjoin_eq_span, Submonoid.closure_eq] at mem
  let U := Submodule.pi .univ (fun _ => dom N (!s) χ) ⊓ (dom N s χ).comap (T.compLeft _)
  have le : Submodule.span ℂ_[p] Z ≤ U.comap (LinearMap.mulLeft ℂ_[p] fun k k' => A.indicator (monom 0 D) k * B.indicator (monom 0 D) k') :=
    Submodule.span_le.2 fun f ⟨m, m', e⟩ => by
      have : (fun k => A.indicator (monom m D) k • B.indicator (monom m' D)) ∈ U := ⟨fun k _ => Submodule.smul_mem _ _ (b.dom alg big m'),
        Submodule.mem_comap.2 (Set.mem_of_eq_of_mem (by ext; simp [mul_comm]) (Submodule.smul_mem _ (T (B.indicator (monom m' D))) (a.dom alg big m)))⟩
      refine Submodule.mem_comap.2 (Set.mem_of_eq_of_mem (funext₂ fun k k' => ?_) this)
      rw [LinearMap.mulLeft_apply, Pi.mul_apply, Pi.mul_apply, e, mul_mul_mul_comm]
      simp only [← Set.indicator_mul_left, ← monom_add, zero_add, add_zero]; rfl
  have : (fun k k' => Ω (k, k')) ∈ U := by
    refine Set.mem_of_eq_of_mem (funext₂ fun k k' => ?_) (U.smul_mem (algHom D g.det : ℂ_[p]) (le mem))
    have ent (σ i j) : ∑ r, ∑ c, embIn ℂ_[p] σ (g⁻¹ r c) * (embIn ℂ_[p] σ (k⁻¹ c j) * embIn ℂ_[p] σ (k'⁻¹ i r)) = embIn ℂ_[p] σ ((k * g * k')⁻¹ i j) := by
      simp only [mul_inv_rev, Units.val_mul, Matrix.mul_apply, Finset.mul_sum, map_sum, map_mul, mul_rotate' (embIn ℂ_[p] σ (k'⁻¹ i _))]
    simp only [e, LinearMap.mulLeft_apply, Pi.smul_apply, Pi.mul_apply, Finset.prod_apply, Pi.pow_apply, Finset.sum_apply, smul_eq_mul, ent]
    by_cases a : k ∈ A <;> by_cases b : k' ∈ B <;> simp [a, b, monom, -mul_inv_rev, -Matrix.coe_units_inv]
    ring
  exact ⟨fun k => this.1 k trivial, this.2⟩

theorem coef_zero (f ω) {x} (n : x ∉ Vec.cpt K N) : P.coef f ω x = 0 :=
  mul_eq_zero_of_left (if_neg fun m => n (Circ.orient_orient₂ P.o x ▸ Circ.ori_mem_cptG P.o (Circ.iw_le_cptG m))) _

theorem isUniformlyDominant_twist_coef [HasQuad K] (hp : 2 < p) {χ} (alg : IsAlg χ) (big : ∀ σ ∈ cmType K P.s, P.big ≤ integerWeights χ σ) :
    IsUniformlyDominant P.s fun (i : _ × _) x => (χ x.det : ℂ_[p])⁻¹ • P.coef i.1 i.2 x :=
  .sm alg (let ⟨h, c, u⟩ := P.under_coef hp big; ⟨h, c, fun _ => u _ ⟨_, _, rfl⟩⟩) fun _ _ => coef_zero P _ _

variable (s) in
structure IsSeq (k : ℕ → Emb p K → ℤ) : Prop where
  rig : ∀ n, ∀ σ ∈ cmType K s, k n σ = 0
  leOfNotMemCmType : ∀ n : ℕ, ∀ σ ∉ cmType K s, n ≤ k n σ
  lim : ∀ u : Kˣ, ‖u.1‖ = 1 → Tendsto (fun n => (algHom (k n) u).1) atTop (𝓝 1)

def shift (x : Vec.Pt K) (k : Emb p K → ℤ) : Vec.Pt K := ⟨x.n, x.η, x.χ * algHom k⟩

theorem shift_alg {x : Vec.Pt K} (h : IsAlg x.χ) (k) : IsAlg (shift x k).χ ∧ integerWeights (shift x k).χ = integerWeights x.χ + k := by
  simpa only [(isAlg_algHom k).2, shift] using h.mul (isAlg_algHom k).1

theorem IsSeq.tendsto {k} (h : IsSeq s k) (x : Vec.Pt K) {u : Kˣ} (hu : ‖u.1‖ = 1) : Tendsto (fun n => ((shift x (k n)).χ u).1) atTop (𝓝 (x.χ u)) :=
  mul_one (x.χ u).1 ▸ (h.lim u hu).const_mul (x.χ u).1

variable (𝔈 K s) in
open Vec C.Rec in
theorem exists_seq : ∃ k, IsSeq s k ∧ ∀ {Q : Vec.Pt K → Prop}, (∀ᶠ x in far 𝔈 K, Q x) → ∀ᶠ x in far 𝔈 K, ∀ n, Q (BoundaryVector.shift x (k n)) := by
  have := CoefficientExtension₂.ultra K
  obtain ⟨m, m0, hm⟩ : ∃ m > 0, ∀ u : K, ‖u‖ = 1 → ‖u ^ m - 1‖ < 1 := by
    obtain ⟨U⟩ : Nonempty (Unif p K) := inferInstance
    exact ⟨_, Nat.sub_pos_of_lt (one_lt_pow₀ (Fact.out : p.Prime).one_lt U.f_pos.ne'), fun u h => let ⟨_, a, _⟩ := U.existsUnique_digit h.le; GroupRingFactorisation.digit_pow a.1 h a.2⟩
  let k (n : ℕ) (σ : L.Emb p K) : ℤ := (m * (if σ ∈ cmType K s then 0 else 1) * n.factorial : ℕ)
  have val (u : Kˣ) (hu : ‖u.1‖ = 1) : ∃ v : CoefficientExtension₂.U ℂ_[p], ∀ n, algHom (k n) u = v.1 ^ n.factorial := by
    choose v hv using fun σ : L.Emb p K => CoefficientExtension₂.lift (x := embIn ℂ_[p] σ u ^ m) (by simpa only [← FarTwistSite.norm_embIn σ, map_sub, map_pow, map_one] using hm _ hu)
    refine ⟨∏ σ, v σ ^ (if σ ∈ cmType K s then 0 else 1), fun n => Units.ext ((algHom_apply _ _).trans ?_)⟩
    simp only [k, zpow_natCast, pow_mul, Units.val_pow_eq_pow_val, SubmonoidClass.coe_finset_prod, Units.coe_prod, Subgroup.coe_pow, hv, Finset.prod_pow]
  refine ⟨k, ⟨fun n σ h => by simp [k, h], fun n σ h => Nat.cast_le.2 (n.self_le_factorial.trans (Nat.le_mul_of_pos_left _ (by simpa [h]))), fun u hu => ?_⟩,
    fun h => eventually_far.2 fun j => (eventually_far.1 h j).imp fun n₀ H x le hx n => ?_⟩
  · obtain ⟨v, e⟩ := val u hu
    simpa only [e, Units.val_pow_eq_pow_val] using tendsto_pow_factorial (Pow.norm_of_sub_one v.2)
  have alg := shift_alg hx.isAlg (k n)
  have e : sm (BoundaryVector.shift x (k n)).χ = sm x.χ := by
    rw [sm, alg.2, show algHom (integerWeights x.χ + k n) = algHom (integerWeights x.χ) * algHom (k n) from DFunLike.ext _ _ (algHom_add _ _)]
    exact mul_div_mul_right_eq_div ..
  refine H _ le ⟨hx.even, alg.1, by rw [e]; exact hx.sm_eq, fun u hu => ?_⟩
  obtain ⟨v, e⟩ := val u hu
  exact (CoefficientExtension₂.U ℂ_[p]).mul_mem (y := algHom (k n) u) (hx.pro u hu) (e n ▸ pow_mem v.2 _)

set_option maxHeartbeats 800000 in
theorem IsSeq.tendsto_tn_shift {k} (h : IsSeq s k) (r : Kˣ →ₜ* Kˣ) (one : ∀ u, ‖(r u).1‖ = 1) (e : ∀ n u, ‖u.1‖ = 1 → algHom (k n) (r u) = algHom (k n) u)
    {x : Vec.Pt K} {φ} (m : φ ∈ dom N s x.χ) (le : ∀ g ∉ Vec.cpt K N, φ g = 0) (α) : Tendsto (fun n => tn F s φ (shift x (k n)) α) atTop (𝓝 (tn F s φ x α)) := by
  obtain ⟨_, _, u⟩ := m
  have af : Chars.Affinoid (.range fun n => ((algHom (k n)).comp r)⁻¹) := by
    refine ⟨fun g => ⟨1, Set.forall_mem_range.2 fun n => show ‖(algHom (k n) (r g))⁻¹.val‖ ≤ 1 from ?_⟩, fun ε hε => ?_⟩
    · simp only [Units.val_inv_eq_inv_val, norm_inv, algHom_apply, norm_prod, norm_zpow, CritCl.norm_embedding₂, one]; simp
    obtain ⟨δ, pos, l⟩ := exists_between (lt_min hε one_pos)
    rw [lt_min_iff] at l
    filter_upwards [Metric.tendsto_nhds.1 ((Units.continuous_val.comp (map_continuous r)).tendsto' 1 1 (by simp)) δ pos] with g d
    rw [dist_eq_norm] at d
    exact Set.forall_mem_range.2 fun n => le_trans (inv_mem (Vec.FarTwistSite.algHom_near pos.le l.2 (k n) d.le)) l.1.le
  obtain ⟨_, _, u⟩ := IsUniformlyDominant.twist ⟨_, _, fun _ => u⟩ (by simp +contextual [le]) af fun n σ m => by
    rw [wt_inv, wt_congr (δ := (algHom (k n)).comp r) (δ' := algHom (k n)) ((LocalCharacterWeights.eventually_norm p K).mono (e n)), (isAlg_algHom _).1, (isAlg_algHom _).2, h.rig n σ m]; simp
  refine tendsto_tn_of_tendsto F (fun n => BoundedFunctionSets.of_eq (u n) fun g => ?_) (fun g => ?_) (fun _ => by rfl) α <;>
    by_cases m : g ∈ Vec.cpt K N
  · change (algHom (k n) (r g.det))⁻¹.val * _ = (x.χ g.det * algHom (k n) g.det).val⁻¹ * _
    simp [e n _ m.2, mul_assoc]
  · simp [le g m]
  · exact ((h.tendsto x m.2).inv₀ (Units.ne_zero _)).smul_const _
  · simp [le g m]

end ArtinAllFields.EF.An.BoundaryVector
