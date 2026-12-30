import Gln.ArtinConjecture.AllFields.EveryField.Operators.LocalConstantTermIntegral
import Gln.ArtinConjecture.AllFieldsProofs.Operators.KappaUniqueness.GroupRing
import Gln.ArtinConjecture.AllFieldsProofs.Operators.KappaUniqueness.CosetSums
import Gln.ArtinConjecture.AllFieldsProofs.Operators.KappaUniqueness.CyclotomicFactorContinuity
import Gln.ArtinConjecture.AllFieldsProofs.Operators.KappaUniqueness.CongruenceSubgroups
set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
noncomputable section
open scoped Classical
open Function Matrix Topology Filter IsLocalRing
namespace KappaUniqueness
open ArtinAllFields ArtinAllFields.EF ArtinAllFields.EF.Op ArtinSoluble.L ArtinSoluble.L.Loc ArtinSoluble.L.Vec
open ArtinSoluble (PComplete IsFiniteZpModule)
open ArtinSoluble.C.Rec (Pole)

variable {p : ℕ} [Fact p.Prime] [Fact (7 ≤ p)] {𝔈 : Curve p} {K : PField p} [FiniteDimensional ℚ_[p] K] (F : Model 𝔈 K) (s : Bool) (a b : ℕ)
  [NeZero a] [NeZero b] {G : Type} [CommGroup G] [TopologicalSpace G] [IsFiniteZpModule p G] {E : Edge p G} (S : Site K E) (Λ : Type) [CommRing Λ] [IsLocalRing Λ]
  [IsNoetherianRing Λ] [IsAdicComplete (maximalIdeal Λ) Λ] [PComplete p Λ] [Algebra (Z2 p) Λ]
  [Algebra (Witt p) Λ] [Agree p Λ]

theorem isUnit_cyc {x : K} (hx : x ≠ 0) : IsUnit (ArtinAllFields.EF.Op.cyc x) := by
  rw [PadicInt.isUnit_iff, PadicInt.norm_def, coe_cyc hx]
  exact norm_quot ((Algebra.norm_ne_zero_iff).2 hx)

theorem isUnit_scalarFactor (z : (Z2 p)ˣ) : IsUnit (cz (F := F) (E := E) (Λ := Λ) (a := a) (b := b) z) :=
  (((isUnit_cyc (det_ne_zero _)).pow a).map toUnramifiedQuadraticIntegers).map _

omit [Fact (7 ≤ p)] [FiniteDimensional ℚ_[p] K] in
theorem eps_anti {n m : ℕ} (h : n ≤ m) : eps p m ≤ eps p n := by
  show (p : ℝ) ^ (-(m : ℤ)) ≤ (p : ℝ) ^ (-(n : ℤ))
  exact zpow_le_zpow_right₀ (by exact_mod_cast (Fact.out : p.Prime).one_lt.le : (1 : ℝ) ≤ p) (by omega)

theorem near_one (n : ℕ) (u : (Z2 p)ˣ) (hu : u ∈ PrincipalUnitSubgroup₂ p n) : ‖ofUnramifiedQuadraticIntegers F (u : Z2 p) - 1‖ ≤ eps p n := by
  rw [norm_ofQuadraticIntegers_sub_one]; exact hu

variable {a b} in
def KappaTestFunction (n : ℕ) (w : Z2 p × Z2 p) (β : Pole p (F.Idx a) × Pole p (F.Idx b)) (z : (Z2 p)ˣ × (Z2 p)ˣ) : E.𝔸 Λ :=
  cz (F := F) (E := E) (Λ := Λ) (a := a) (b := b) z.2 *
    (mu F s S Λ (ind₁ (F := F) (E := E) (Λ := Λ) a n (w.1 * z.1)) β.1 * mu F s S Λ (cy₂ (F := F) (E := E) (Λ := Λ) (a := a) b n (w.2 * z.2)) β.2)

theorem Gt_mul (n : ℕ) (w : Z2 p × Z2 p) (β : Pole p (F.Idx a) × Pole p (F.Idx b)) (z u : (Z2 p)ˣ × (Z2 p)ˣ)
    (hu : u ∈ (PrincipalUnitSubgroup₂ p n).prod (PrincipalUnitSubgroup₂ p n)) :
    KappaTestFunction F s S Λ n w β (z * u) = cz (F := F) (E := E) (Λ := Λ) (a := a) (b := b) (z.2 * u.2) *
      (mu F s S Λ (ind₁ (F := F) (E := E) (Λ := Λ) a n (w.1 * z.1)) β.1 * mu F s S Λ (cy₂ (F := F) (E := E) (Λ := Λ) (a := a) b n (w.2 * z.2)) β.2) := by
  simp only [KappaTestFunction, Prod.fst_mul, Prod.snd_mul, Units.val_mul, ← mul_assoc]
  rw [ind₁_mul F Λ a n _ _ (near_one F n u.1 hu.1), cy₂_mul F Λ b n _ _ (near_one F n u.2 hu.2)]

theorem isCont_Gt (n : ℕ) (w : Z2 p × Z2 p) (β : Pole p (F.Idx a) × Pole p (F.Idx b)) :
    IsCont (E.𝕀 Λ) (KappaTestFunction F s S Λ n w β) := by
  refine IsCont.of_near (HasCompactSupport.intro isCompact_univ fun z hz => absurd (Set.mem_univ z) hz) fun e' z => ?_
  obtain ⟨n₁, hn₁⟩ := cz_congr_of_near_one F Λ (a := a) (b := b) (E := E) e'
  let m := max n n₁
  have t : Tendsto (fun y => z⁻¹ * y) (𝓝 z) (𝓝 1) := by
    have := (continuous_mul_left z⁻¹).tendsto z
    rwa [inv_mul_cancel] at this
  filter_upwards [t.eventually (((PrincipalUnitSubgroup₂ p m).prod (PrincipalUnitSubgroup₂ p m)).isOpen.mem_nhds ((PrincipalUnitSubgroup₂ p m).prod (PrincipalUnitSubgroup₂ p m)).one_mem)] with y hy
  have hy' : y = z * (z⁻¹ * y) := by group
  have hum : z⁻¹ * y ∈ (PrincipalUnitSubgroup₂ p n).prod (PrincipalUnitSubgroup₂ p n) :=
    ⟨(eps_anti (le_max_left n n₁)).trans' hy.1, (eps_anti (le_max_left n n₁)).trans' hy.2⟩
  rw [hy', Gt_mul F s a b S Λ n w β z _ hum, KappaTestFunction, ← sub_mul]
  exact Ideal.mul_mem_right _ _ (hn₁ m (le_max_right _ _) _ _ (near_one F m _ hy.2))

theorem out_mem_congruenceSubgroup_iff {n : ℕ} (q : (Z2 p)ˣ ⧸ (PrincipalUnitSubgroup₂ p n).toSubgroup) : (q.out : (Z2 p)ˣ) ∈ PrincipalUnitSubgroup₂ p n ↔ q = 1 := by
  show (q.out : (Z2 p)ˣ) ∈ (PrincipalUnitSubgroup₂ p n).toSubgroup ↔ _
  rw [← QuotientGroup.eq_one_iff, QuotientGroup.out_eq']

omit [Fact (7 ≤ p)] [IsAdicComplete (maximalIdeal Λ) Λ] [Algebra (Witt p) Λ] [Agree p Λ] in
theorem alg_alg (x : Z2 p) : algebraMap Λ (E.𝔸 Λ) (algebraMap (Z2 p) Λ x) = algebraMap (Z2 p) (E.𝔸 Λ) x := rfl

theorem one_mem_slab_out_iff_eq_one {N n : ℕ} [NeZero N] (q : (Z2 p)ˣ ⧸ (PrincipalUnitSubgroup₂ p n).toSubgroup) :
    (1 : GL (Fin N) K) ∈ Slab p F N n ((q.out : (Z2 p)ˣ) : Z2 p) ↔ q = 1 := by
  rw [one_mem_slab_iff_norm_sub_one_le, norm_ofQuadraticIntegers_sub_one, ← mem_congruenceSubgroup_iff_norm, out_mem_congruenceSubgroup_iff]

theorem exists_unit₁ (n : ℕ) [Fintype ((Z2 p)ˣ ⧸ (PrincipalUnitSubgroup₂ p n).toSubgroup)] (c : (Z2 p)ˣ ⧸ (PrincipalUnitSubgroup₂ p n).toSubgroup → (Z2 p)ˣ) :
    ∃ α, IsUnit (∑ q, mu F s S Λ (ind₁ (F := F) (E := E) (Λ := Λ) a n ((q.out : (Z2 p)ˣ) : Z2 p)) α *
      algebraMap (Z2 p) (E.𝔸 Λ) (c q)) := by
  let φ : GL (Fin a) K → Λ := fun l => ∑ q, algebraMap (Z2 p) Λ (c q) * (if l ∈ Slab p F a n ((q.out : (Z2 p)ˣ) : Z2 p) then 1 else 0)
  have hc : IsCont (maximalIdeal Λ) φ :=
    IsCont.sum fun q _ => (isCont_ind _ (isClopen_slab F a n _) (slab_subset_cpt F a n _)).const_mul _
  have hs : support φ ⊆ cpt K a := fun l hl => by
    by_contra h
    exact hl (Finset.sum_eq_zero fun q _ => by rw [if_neg fun k => h (slab_subset_cpt F a n _ k), mul_zero])
  have h1 : φ 1 = algebraMap (Z2 p) Λ (c 1) := by
    simp only [φ]
    rw [Finset.sum_eq_single 1]
    · rw [if_pos ((one_mem_slab_out_iff_eq_one F 1).2 rfl), mul_one]
    · intro q _ hq; rw [if_neg fun hm => hq ((one_mem_slab_out_iff_eq_one F q).1 hm), mul_zero]
    · simp
  obtain ⟨α, hα⟩ := mu_unit F s S Λ hc hs (g := 1) (by rw [h1]; exact (c 1).isUnit.map _)
  refine ⟨α, ?_⟩
  convert hα using 1
  have e : (algebraMap Λ (E.𝔸 Λ) ∘ φ) = fun l => ∑ q, algebraMap (Z2 p) (E.𝔸 Λ) (c q) *
      ind₁ (F := F) (E := E) (Λ := Λ) a n ((q.out : (Z2 p)ˣ) : Z2 p) l := by
    funext l
    simp only [φ, Function.comp_apply, map_sum, map_mul, ind₁, alg_alg]
    refine Finset.sum_congr rfl fun q _ => ?_
    split_ifs <;> simp
  rw [e]
  simp only [mu]
  rw [adic_sum ((isMeas F s a S Λ).dist α) fun q _ => (isCont_ind₁ F Λ a n _).const_mul _]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [adic_const_mul ((isMeas F s a S Λ).dist α) (isCont_ind₁ F Λ a n _), mul_comm]

theorem exists_unit₂ (n : ℕ) [Fintype ((Z2 p)ˣ ⧸ (PrincipalUnitSubgroup₂ p n).toSubgroup)] (c : (Z2 p)ˣ ⧸ (PrincipalUnitSubgroup₂ p n).toSubgroup → (Z2 p)ˣ) :
    ∃ α, IsUnit (∑ q, mu F s S Λ (cy₂ (F := F) (E := E) (Λ := Λ) (a := a) b n ((q.out : (Z2 p)ˣ) : Z2 p)) α *
      algebraMap (Z2 p) (E.𝔸 Λ) (c q)) := by
  let φ : GL (Fin b) K → Λ := fun l => ∑ q, algebraMap (Z2 p) Λ (c q) *
    (algebraMap (Z2 p) Λ (toUnramifiedQuadraticIntegers (ArtinAllFields.EF.Op.cyc l.val.det ^ a)) * (if l ∈ Slab p F b n ((q.out : (Z2 p)ˣ) : Z2 p) then 1 else 0))
  have hc : IsCont (maximalIdeal Λ) φ :=
    IsCont.sum fun q _ => (isCont_cyc_ind _ (PComplete.mem_maximalIdeal p Λ) a (isClopen_slab F b n _) (slab_subset_cpt F b n _)).const_mul _
  have hs : support φ ⊆ cpt K b := fun l hl => by
    by_contra h
    exact hl (Finset.sum_eq_zero fun q _ => by rw [if_neg fun k => h (slab_subset_cpt F b n _ k), mul_zero, mul_zero])
  have h1 : φ 1 = algebraMap (Z2 p) Λ (c 1) := by
    simp only [φ]
    rw [Finset.sum_eq_single 1]
    · rw [if_pos ((one_mem_slab_out_iff_eq_one F 1).2 rfl), mul_one, Units.val_one, Matrix.det_one, cyc_one, one_pow, map_one, map_one, mul_one]
    · intro q _ hq; rw [if_neg fun hm => hq ((one_mem_slab_out_iff_eq_one F q).1 hm), mul_zero, mul_zero]
    · simp
  obtain ⟨α, hα⟩ := mu_unit F s S Λ hc hs (g := 1) (by rw [h1]; exact (c 1).isUnit.map _)
  refine ⟨α, ?_⟩
  convert hα using 1
  have e : (algebraMap Λ (E.𝔸 Λ) ∘ φ) = fun l => ∑ q, algebraMap (Z2 p) (E.𝔸 Λ) (c q) *
      cy₂ (F := F) (E := E) (Λ := Λ) (a := a) b n ((q.out : (Z2 p)ˣ) : Z2 p) l := by
    funext l
    simp only [φ, Function.comp_apply, map_sum, map_mul, cy₂, alg_alg]
    refine Finset.sum_congr rfl fun q _ => ?_
    split_ifs <;> simp
  rw [e]
  simp only [mu]
  rw [adic_sum ((isMeas F s b S Λ).dist α) fun q _ => (isCont_cy₂ F Λ b n _).const_mul _]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [adic_const_mul ((isMeas F s b S Λ).dist α) (isCont_cy₂ F Λ b n _), mul_comm]

omit [Fact (7 ≤ p)] [FiniteDimensional ℚ_[p] K] [IsAdicComplete (maximalIdeal Λ) Λ] [Algebra (Witt p) Λ] [Agree p Λ] in
theorem p_nil (e : ℕ) : IsNilpotent ((p : E.𝔸 Λ ⧸ E.𝕀 Λ ^ e)) :=
  ⟨e, by rw [← map_natCast (Ideal.Quotient.mk (E.𝕀 Λ ^ e)), ← map_pow, Ideal.Quotient.eq_zero_iff_mem]
         exact Ideal.pow_mem_pow (Weak.p_mem Λ E) e⟩

theorem sum_prod_split {n : ℕ} {R : Type} [CommRing R] [Fintype (((Z2 p)ˣ × (Z2 p)ˣ) ⧸ ((PrincipalUnitSubgroup₂ p n).prod (PrincipalUnitSubgroup₂ p n)).toSubgroup)]
    [Fintype ((Z2 p)ˣ ⧸ (PrincipalUnitSubgroup₂ p n).toSubgroup)] (f₁ f₂ : (Z2 p)ˣ → R)
    (h₁ : ∀ u ∈ PrincipalUnitSubgroup₂ p n, ∀ t, f₁ (t * u) = f₁ t) (h₂ : ∀ u ∈ PrincipalUnitSubgroup₂ p n, ∀ t, f₂ (t * u) = f₂ t) :
    ∑ q : ((Z2 p)ˣ × (Z2 p)ˣ) ⧸ ((PrincipalUnitSubgroup₂ p n).prod (PrincipalUnitSubgroup₂ p n)).toSubgroup, f₁ q.out.1 * f₂ q.out.2 =
      (∑ q : (Z2 p)ˣ ⧸ (PrincipalUnitSubgroup₂ p n).toSubgroup, f₁ q.out) * ∑ q : (Z2 p)ˣ ⧸ (PrincipalUnitSubgroup₂ p n).toSubgroup, f₂ q.out := by
  rw [Finset.sum_mul_sum, ← Finset.sum_product']
  refine Fintype.sum_bijective (fun q : ((Z2 p)ˣ × (Z2 p)ˣ) ⧸ ((PrincipalUnitSubgroup₂ p n).prod (PrincipalUnitSubgroup₂ p n)).toSubgroup => ((q.out.1 : (Z2 p)ˣ ⧸ (PrincipalUnitSubgroup₂ p n).toSubgroup), (q.out.2 : (Z2 p)ˣ ⧸ (PrincipalUnitSubgroup₂ p n).toSubgroup)))
    ⟨fun q q' e => ?_, fun r => ⟨((r.1.out, r.2.out) : (Z2 p)ˣ × (Z2 p)ˣ), ?_⟩⟩ _ _ fun q => ?_
  · rw [← QuotientGroup.out_eq' q, ← QuotientGroup.out_eq' q', QuotientGroup.eq]
    simp only [Prod.mk.injEq, QuotientGroup.eq] at e
    exact ⟨e.1, e.2⟩
  · obtain ⟨u, hu⟩ := QuotientGroup.mk_out_eq_mul ((PrincipalUnitSubgroup₂ p n).prod (PrincipalUnitSubgroup₂ p n)).toSubgroup ((r.1.out, r.2.out) : (Z2 p)ˣ × (Z2 p)ˣ)
    dsimp only
    rw [hu]
    ext
    · simp only [Prod.fst_mul]; rw [QuotientGroup.mk_mul, (QuotientGroup.eq_one_iff _).2 u.2.1, mul_one, QuotientGroup.out_eq']
    · simp only [Prod.snd_mul]; rw [QuotientGroup.mk_mul, (QuotientGroup.eq_one_iff _).2 u.2.2, mul_one, QuotientGroup.out_eq']
  · obtain ⟨u₁, hu₁⟩ := QuotientGroup.mk_out_eq_mul (PrincipalUnitSubgroup₂ p n).toSubgroup q.out.1
    obtain ⟨u₂, hu₂⟩ := QuotientGroup.mk_out_eq_mul (PrincipalUnitSubgroup₂ p n).toSubgroup q.out.2
    simp only
    rw [hu₁, hu₂, h₁ _ u₁.2, h₂ _ u₂.2]

variable {k : Type} [Field k] [NumberField k]

theorem kappa_eq_of_testFunctions (Q : ArtinSoluble.L.Op.Quad p k 𝔈) {κ κ'' : Set ((Z2 p)ˣ × (Z2 p)ˣ) → E.𝔸 Λ} (h : IsKappa F s a b S Λ κ)
    (d : ArtinAllFields.Kron.IsDist .univ κ'') (junk : ∀ U, ¬ IsClopen U → κ'' U = 0)
    (eqT : ∀ (n : ℕ) (w : Z2 p × Z2 p) (β : Pole p (F.Idx a) × Pole p (F.Idx b)) D, IsRow F s β D →
      HasAdicSumModPowers (fun α => algebraMap (Witt p) Λ (D α) • mu F s S Λ (tf p F a b (E.𝔸 Λ) n w) α)
        (adic (E.𝕀 Λ) κ'' (KappaTestFunction F s S Λ n w β))) :
    κ'' = κ := by
  obtain ⟨γ, hγ, -⟩ := exists_gamma F s a b Q
  have A (n : ℕ) (w : Z2 p × Z2 p) (β : Pole p (F.Idx a) × Pole p (F.Idx b)) :
      adic (E.𝕀 Λ) κ'' (KappaTestFunction F s S Λ n w β) = adic (E.𝕀 Λ) κ (KappaTestFunction F s S Λ n w β) := by
    have hG : (fun z : (Z2 p)ˣ × (Z2 p)ˣ => mu F s S Λ (fun l₁ => mu F s S Λ (fun l₂ =>
        cterm (tf p F a b (E.𝔸 Λ) n w) (cen a F z.1 * l₁, cen b F z.2 * l₂)) β.2) β.1) = KappaTestFunction F s S Λ n w β :=
      funext fun z => G_eq F s S Λ n w z β
    have h2 := h.eq β (γ β) (hγ β) _ (isCont_testFunction F _ n w) (radInv_testFunction F n w)
    rw [hG] at h2
    exact HasAdicSumModPowers.unique (eqT n w β (γ β) (hγ β)) h2
  funext V
  by_cases hV : IsClopen V
  swap
  · rw [junk V hV, h.junk V hV]
  refine LocalMeasure.eq_of_mk (E.𝕀 Λ) fun e => ?_
  obtain ⟨n₁, hn₁⟩ := cz_congr_of_near_one F Λ (a := a) (b := b) (E := E) e
  obtain ⟨U', hU'⟩ := LocalMeasure.exists_period (f := fun z : (Z2 p)ˣ × (Z2 p)ˣ => if z ∈ V then (1 : ℤ) else 0)
    (isLocallyConstant_ind hV)
  obtain ⟨n₂, hn₂⟩ := exists_congruenceSubgroup_prod_le U'
  set n := max n₁ n₂ with hn
  let U : OpenSubgroup ((Z2 p)ˣ × (Z2 p)ˣ) := (PrincipalUnitSubgroup₂ p n).prod (PrincipalUnitSubgroup₂ p n)
  have hUU' : U ≤ U' := hn₂ n (le_max_right _ _)
  have : DiscreteTopology (((Z2 p)ˣ × (Z2 p)ˣ) ⧸ U.toSubgroup) := QuotientGroup.discreteTopology U.isOpen
  have : Finite (((Z2 p)ˣ × (Z2 p)ˣ) ⧸ U.toSubgroup) := finite_of_compact_of_discrete
  let _ : Fintype (((Z2 p)ˣ × (Z2 p)ˣ) ⧸ U.toSubgroup) := Fintype.ofFinite _
  have : DiscreteTopology ((Z2 p)ˣ ⧸ (PrincipalUnitSubgroup₂ p n).toSubgroup) := QuotientGroup.discreteTopology (PrincipalUnitSubgroup₂ p n).isOpen
  have : Finite ((Z2 p)ˣ ⧸ (PrincipalUnitSubgroup₂ p n).toSubgroup) := finite_of_compact_of_discrete
  let _ : Fintype ((Z2 p)ˣ ⧸ (PrincipalUnitSubgroup₂ p n).toSubgroup) := Fintype.ofFinite _
  let mk := Ideal.Quotient.mk (E.𝕀 Λ ^ e)
  have dκ'' : ArtinAllFields.Kron.IsDist Set.univ fun S => mk (κ'' S) := d.map mk.toAddMonoidHom
  have dκ : ArtinAllFields.Kron.IsDist Set.univ fun S => mk (κ S) := h.dist.map mk.toAddMonoidHom
  have key : ∀ q, mk (κ'' (coset U q)) = mk (κ (coset U q)) := by
    let X : ((Z2 p)ˣ × (Z2 p)ˣ) ⧸ U.toSubgroup → E.𝔸 Λ ⧸ E.𝕀 Λ ^ e := fun q =>
      (mk (κ'' (coset U q)) - mk (κ (coset U q))) * mk (cz (F := F) (E := E) (Λ := Λ) (a := a) (b := b) q.out.2)
    have hX : X = 0 := by
      refine eq_zero_of_tame (p := p) (p_nil Λ e) (mk.comp (algebraMap (Z2 p) (E.𝔸 Λ))) U X fun θ _ _ hθU => ?_
      let θ₁ : (Z2 p)ˣ →* (Z2 p)ˣ := θ.comp (MonoidHom.inl _ _)
      let θ₂ : (Z2 p)ˣ →* (Z2 p)ˣ := θ.comp (MonoidHom.inr _ _)
      obtain ⟨α₁, u₁⟩ := exists_unit₁ F s a S Λ n fun q => (θ₁ q.out)⁻¹
      obtain ⟨α₂, u₂⟩ := exists_unit₂ F s a b S Λ n fun q => (θ₂ q.out)⁻¹
      let β : Pole p (F.Idx a) × Pole p (F.Idx b) := (α₁, α₂)
      let M : (Z2 p)ˣ × (Z2 p)ˣ → E.𝔸 Λ := fun t => mu F s S Λ (ind₁ (F := F) (E := E) (Λ := Λ) a n (t.1 : Z2 p)) α₁ *
        mu F s S Λ (cy₂ (F := F) (E := E) (Λ := Λ) (a := a) b n (t.2 : Z2 p)) α₂
      have Mper : ∀ u ∈ U, ∀ t, M (t * u) = M t := fun u hu t => by
        simp only [M, Prod.fst_mul, Prod.snd_mul, Units.val_mul]
        rw [ind₁_mul F Λ a n _ _ (near_one F n u.1 hu.1), cy₂_mul F Λ b n _ _ (near_one F n u.2 hu.2)]
      refine ⟨fun q => mk (M q.out), fun wq => ?_, ?_⟩
      · set w := wq.out with hw
        have m1 := mk_adic d (isCont_Gt F s a b S Λ n ((w.1 : Z2 p), (w.2 : Z2 p)) β) e
        have m2 := mk_adic h.dist (isCont_Gt F s a b S Λ n ((w.1 : Z2 p), (w.2 : Z2 p)) β) e
        rw [A n ((w.1 : Z2 p), (w.2 : Z2 p)) β, m2] at m1
        have Gper : ∀ u ∈ U, ∀ z, (mk ∘ KappaTestFunction F s S Λ n ((w.1 : Z2 p), (w.2 : Z2 p)) β) (z * u) =
            (mk ∘ KappaTestFunction F s S Λ n ((w.1 : Z2 p), (w.2 : Z2 p)) β) z := fun u hu z => by
          simp only [Function.comp_apply]
          rw [Gt_mul F s a b S Λ n _ β z u hu, KappaTestFunction, Ideal.Quotient.eq, ← sub_mul]
          exact Ideal.mul_mem_right _ _ (hn₁ n (le_max_left _ _) _ _ (near_one F n u.2 hu.2))
        rw [integ_periodic h.dist U _ Gper, integ_periodic d U _ Gper] at m1
        simp only [Algebra.smul_def, Ideal.Quotient.algebraMap_eq, Function.comp_apply] at m1
        have hqw : ∀ q : ((Z2 p)ˣ × (Z2 p)ˣ) ⧸ U.toSubgroup, M ((q * wq).out) = M (q.out * w) := fun q => by
          obtain ⟨u, hu⟩ := QuotientGroup.mk_out_eq_mul U.toSubgroup (q.out * w)
          have : ((q.out * w : (Z2 p)ˣ × (Z2 p)ˣ) : ((Z2 p)ˣ × (Z2 p)ˣ) ⧸ U.toSubgroup) = q * wq := by
            rw [QuotientGroup.mk_mul, QuotientGroup.out_eq', hw, QuotientGroup.out_eq']
          rw [← this, hu, Mper _ u.2]
        have hG : ∀ q : ((Z2 p)ˣ × (Z2 p)ˣ) ⧸ U.toSubgroup, KappaTestFunction F s S Λ n ((w.1 : Z2 p), (w.2 : Z2 p)) β q.out =
            cz (F := F) (E := E) (Λ := Λ) (a := a) (b := b) q.out.2 * M (q.out * w) := fun q => by
          simp only [KappaTestFunction, M, Prod.fst_mul, Prod.snd_mul, Units.val_mul]
          rw [mul_comm ((q.out.1 : (Z2 p)ˣ) : Z2 p), mul_comm ((q.out.2 : (Z2 p)ˣ) : Z2 p)]
        rw [finsum_eq_sum_of_fintype]
        simp only [X, hqw]
        calc _ = ∑ q : ((Z2 p)ˣ × (Z2 p)ˣ) ⧸ U.toSubgroup, (mk (κ'' (coset U q)) - mk (κ (coset U q))) *
              mk (KappaTestFunction F s S Λ n ((w.1 : Z2 p), (w.2 : Z2 p)) β q.out) :=
            Finset.sum_congr rfl fun q _ => by
              rw [hG]; simp only [map_mul]; ring
          _ = 0 := by
            simp only [sub_mul, Finset.sum_sub_distrib]
            rw [m1, sub_self]
      · rw [finsum_eq_sum_of_fintype]
        have th : ∀ t : (Z2 p)ˣ × (Z2 p)ˣ, ((θ t)⁻¹ : (Z2 p)ˣ) = (θ₁ t.1)⁻¹ * (θ₂ t.2)⁻¹ := fun t => by
          rw [← mul_inv]
          congr 1
          simp only [θ₁, θ₂, MonoidHom.comp_apply, MonoidHom.inl_apply, MonoidHom.inr_apply]
          rw [← map_mul, Prod.mk_mul_mk, mul_one, one_mul]
        let F₁ : (Z2 p)ˣ → E.𝔸 Λ := fun t => mu F s S Λ (ind₁ (F := F) (E := E) (Λ := Λ) a n (t : Z2 p)) α₁ *
          algebraMap (Z2 p) (E.𝔸 Λ) ((θ₁ t)⁻¹ : (Z2 p)ˣ)
        let F₂ : (Z2 p)ˣ → E.𝔸 Λ := fun t => mu F s S Λ (cy₂ (F := F) (E := E) (Λ := Λ) (a := a) b n (t : Z2 p)) α₂ *
          algebraMap (Z2 p) (E.𝔸 Λ) ((θ₂ t)⁻¹ : (Z2 p)ˣ)
        have e1 : ∀ q : ((Z2 p)ˣ × (Z2 p)ˣ) ⧸ U.toSubgroup, mk (M q.out) * (mk.comp (algebraMap (Z2 p) (E.𝔸 Λ))) ((θ q.out)⁻¹ : (Z2 p)ˣ) =
            mk (F₁ q.out.1 * F₂ q.out.2) := fun q => by
          rw [RingHom.comp_apply, ← map_mul]
          congr 1
          rw [th, Units.val_mul, map_mul]
          simp only [M, F₁, F₂]
          ring
        simp only [e1, ← map_sum]
        have s1 : ∀ u ∈ PrincipalUnitSubgroup₂ p n, ∀ t, F₁ (t * u) = F₁ t := fun u hu t => by
          simp only [F₁, Units.val_mul, ind₁_mul F Λ a n _ _ (near_one F n u hu), map_mul, mul_inv, Units.val_mul]
          rw [show θ₁ u = 1 from hθU _ ⟨hu, (PrincipalUnitSubgroup₂ p n).one_mem⟩, inv_one, Units.val_one, map_one, mul_one]
        have s2 : ∀ u ∈ PrincipalUnitSubgroup₂ p n, ∀ t, F₂ (t * u) = F₂ t := fun u hu t => by
          simp only [F₂, Units.val_mul, cy₂_mul F Λ b n _ _ (near_one F n u hu), map_mul, mul_inv, Units.val_mul]
          rw [show θ₂ u = 1 from hθU _ ⟨(PrincipalUnitSubgroup₂ p n).one_mem, hu⟩, inv_one, Units.val_one, map_one, mul_one]
        rw [sum_prod_split F₁ F₂ s1 s2]
        exact (u₁.mul u₂).map mk
    intro q
    have hq := congrFun hX q
    simp only [X, Pi.zero_apply] at hq
    have hu : IsUnit (mk (cz (F := F) (E := E) (Λ := Λ) (a := a) (b := b) q.out.2)) := (isUnit_scalarFactor F a b Λ _).map mk
    exact sub_eq_zero.1 ((hu.mul_left_eq_zero).1 hq)
  have per : ∀ u ∈ U, ∀ z, (fun z => if z ∈ V then (1 : E.𝔸 Λ ⧸ E.𝕀 Λ ^ e) else 0) (z * u) =
      (fun z => if z ∈ V then (1 : E.𝔸 Λ ⧸ E.𝕀 Λ ^ e) else 0) z := by
    intro u hu z
    have := hU' u (hUU' hu) z
    have hiff : z * u ∈ V ↔ z ∈ V := by
      rw [mul_comm]
      by_cases h1 : u * z ∈ V <;> by_cases h2 : z ∈ V
      · exact iff_of_true h1 h2
      · rw [if_pos h1, if_neg h2] at this; exact absurd this one_ne_zero
      · rw [if_neg h1, if_pos h2] at this; exact absurd this zero_ne_one
      · exact iff_of_false h1 h2
    simp only [hiff]
  have i1 := integ_periodic dκ'' U (fun z => if z ∈ V then (1 : E.𝔸 Λ ⧸ E.𝕀 Λ ^ e) else 0) per
  have i2 := integ_periodic dκ U (fun z => if z ∈ V then (1 : E.𝔸 Λ ⧸ E.𝕀 Λ ^ e) else 0) per
  rw [ArtinAllFields.Cx.Lc.integ_ite dκ''.empty V 1] at i1
  rw [ArtinAllFields.Cx.Lc.integ_ite dκ.empty V 1] at i2
  rw [smul_eq_mul, mul_one] at i1 i2
  change mk (κ'' V) = mk (κ V)
  rw [i1, i2]
  exact Finset.sum_congr rfl fun q _ => by rw [key q]


theorem kappa_main (Q : ArtinSoluble.L.Op.Quad p k 𝔈) {κ κ'' : Set ((Z2 p)ˣ × (Z2 p)ˣ) → E.𝔸 Λ} (h : IsKappa F s a b S Λ κ)
    (d : ArtinAllFields.Kron.IsDist .univ κ'') (junk : ∀ U, ¬ IsClopen U → κ'' U = 0)
    (eq : ∀ (β : Pole p (F.Idx a) × Pole p (F.Idx b)) D, IsRow F s β D → ∀ f, IsCont (E.𝕀 Λ) f → RadInv f →
      (∀ m ∈ radInt K a b, ∀ g, f (g * rad m) = f g) → support f ⊆ cpt K (a + b) →
      HasAdicSumModPowers (fun α => algebraMap (Witt p) Λ (D α) • mu F s S Λ f α)
        (adic (E.𝕀 Λ) κ'' fun z => mu F s S Λ (fun l₁ => mu F s S Λ (fun l₂ => cterm f (cen a F z.1 * l₁, cen b F z.2 * l₂)) β.2) β.1)) :
    κ'' = κ := by
  refine kappa_eq_of_testFunctions F s a b S Λ Q h d junk fun n w β D hD => ?_
  have hG : (fun z : (Z2 p)ˣ × (Z2 p)ˣ => mu F s S Λ (fun l₁ => mu F s S Λ (fun l₂ =>
      cterm (tf p F a b (E.𝔸 Λ) n w) (cen a F z.1 * l₁, cen b F z.2 * l₂)) β.2) β.1) = KappaTestFunction F s S Λ n w β :=
    funext fun z => G_eq F s S Λ n w z β
  have h1 := eq β D hD _ (isCont_testFunction F _ n w) (radInv_testFunction F n w) (testFunction_mul_rad F n w) (support_testFunction_subset_cpt F n w)
  rw [hG] at h1
  exact h1

end KappaUniqueness
