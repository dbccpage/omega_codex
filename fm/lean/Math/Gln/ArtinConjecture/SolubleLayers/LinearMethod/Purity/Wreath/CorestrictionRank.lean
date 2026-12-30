import Gln.ArtinConjecture.SolubleLayers.LinearMethod.LocalClassFieldTheory
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.BoundaryVectors.PrincipalUnits
import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.Zeta.ClassNumber.Local
noncomputable section
namespace ArtinSoluble.L.Purity₂.WreathDefect
open Filter Topology PadicInt
set_option linter.unusedSectionVars false
variable {p : ℕ} [hp : Fact p.Prime] {K M : PField p} [FiniteDimensional ℚ_[p] K] [FiniteDimensional ℚ_[p] M]

theorem red_eq_zero {x : ℤ_[p]} : toZMod x = 0 ↔ (p : ℤ_[p]) ∣ x := by rw [← RingHom.mem_ker, ker_toZMod, maximalIdeal_eq_span_p, Ideal.mem_span_singleton]

theorem exists_gal (f : Kˣ → ℤ_[p]) (h : ∀ u v, f (u * v) = f u + f v) : ∃ φ : K.fixingSubgroup →ₜ* Multiplicative ℤ_[p], ∀ u, onUnits φ u = .ofAdd (f u) := by
  let F : Kˣ →* Multiplicative ℤ_[p] := .mk' (fun u => .ofAdd (f u)) h
  refine (onUnits_surjective ⟨F, continuous_of_continuousAt_one F ?_⟩).imp fun _ e => DFunLike.congr_fun e
  rw [ContinuousAt, map_one]
  refine (Metric.tendsto_nhds (u := f) (a := 0)).2 fun ε e => ?_
  obtain ⟨n, hn⟩ := exists_pow_neg_lt p e
  filter_upwards [(Units.continuous_val.tendsto (1 : Kˣ)).eventually (Vec.CoefficientExtension₂.eventually_root p K (NeZero.ne (p ^ n)))] with u ⟨y, l, hy⟩
  lift y to Kˣ using Ne.isUnit (ne_zero_pow (NeZero.ne _) (hy.trans_ne u.ne_zero))
  rw [← Units.ext (u := y ^ p ^ n) hy, show f (y ^ p ^ n) = p ^ n • f y from map_pow F _ _, dist_zero_right, nsmul_eq_mul, norm_mul, Nat.cast_pow, norm_p_pow]
  exact (mul_le_of_le_one_right (by positivity) (norm_le_one _)).trans_lt hn

variable (K) in
theorem exists_coords : ∃ ℓ : Kˣ →* Multiplicative (Fin (Module.finrank ℚ_[p] K) → ℤ_[p]),
    (∀ z, ∃ u : Kˣ, ‖u.1‖ = 1 ∧ ℓ u = .ofAdd z) ∧ ∀ u : Kˣ, ‖u.1‖ = 1 → ℓ u = 1 → IsOfFinOrder u := by
  obtain ⟨b, hb⟩ : ∃ b : Module.Basis (Fin (Module.finrank ℚ_[p] K)) ℚ_[p] K, ∀ a, ‖a‖ ≤ 1 ↔ ∀ i, ‖b.repr a i‖ ≤ 1 :=
    let ⟨b, h, _⟩ := C.Rec.exists_intBasis p K
    let e := b.indexEquiv (Module.finBasis ℚ_[p] K)
    ⟨b.reindex e, fun a => by simpa only [b.repr_reindex_apply] using (h a).trans e.symm.surjective.forall⟩
  have fix (x) : x ∈ K ↔ ∀ s ∈ K.fixingSubgroup, s x = x := by rw [← IntermediateField.mem_fixedField_iff, InfiniteGalois.fixedField_fixingSubgroup]
  obtain ⟨μ, _, E, e, -, n⟩ := C.Zeta.TateFactorsClassNumber.Lat.exists_split (i := K.val) (H := K.fixingSubgroup) (fun x => by rw [← fix]; simp) b hb
  have : Finite μ := Nat.finite_of_card_ne_zero fun z => (b.isUnit_det e).ne_zero (by simpa [z] using n)
  have mem (x) : x ∈ C.Zeta.TateFactorsClassNumber.units K.fixingSubgroup ↔ ‖x.1‖ = 1 ∧ x.1 ∈ K := by rw [fix]; first | exact .rfl | exact and_comm
  have one (u : Vec.CoefficientExtension₂.U K) : ‖u.1.1‖ = 1 := by
    have : ‖u.1.1 - 1‖ < ‖(1 : K)‖ := lt_of_lt_of_eq u.2 norm_one.symm
    rw [← sub_add_cancel u.1.1 1, IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm this.ne, max_eq_right this.le, norm_one]
  let i : Kˣ →* (PadicAlgCl p)ˣ := Units.map K.val.toMonoidHom
  let j := (i.comp (Vec.CoefficientExtension₂.U K).subtype).codRestrict _ fun u => (mem _).2 ⟨one u, u.1.1.2⟩
  let l := (MonoidHom.snd _ _).comp E.symm.toMonoidHom
  obtain ⟨π, hπ⟩ := Vec.CoefficientExtension₂.exists_retract p K
  have key (u : Kˣ) (x : C.Zeta.TateFactorsClassNumber.units K.fixingSubgroup) (e : i u = x) : l (j (π u)) = l x := by
    obtain ⟨m, c, v, h⟩ := Vec.CoefficientExtension₂.teich p (u := u) ((mem (i u)).1 (e ▸ x.2)).1
    rw [div_pow, div_eq_one] at h
    refine pow_left_injective (n := m) (by rintro rfl; exact hp.out.ne_one (by simpa using c)) ?_
    simp only [← map_pow]
    rw [h, ← Subgroup.coe_pow, hπ]
    exact congrArg l (Subtype.ext (by rw [Subgroup.coe_pow, ← e, ← map_pow, h]; rfl))
  refine ⟨l.comp (j.comp π.toMonoidHom), fun z => ?_, fun u h z => ?_⟩
  · obtain ⟨a, b⟩ := (mem _).1 (E (1, .ofAdd z)).2
    exact ⟨.mk0 ⟨_, b⟩ (fun e => Units.ne_zero _ (congrArg Subtype.val e)), a, (key _ (E (1, .ofAdd z)) (Units.ext rfl)).trans (by simp [l])⟩
  obtain ⟨⟨a, b⟩, e⟩ := E.surjective ⟨i u, (mem _).2 ⟨h, u.1.2⟩⟩
  obtain rfl : b = 1 := by simpa [l] using (key u (E (a, b)) (by rw [e])).symm.trans z
  have : IsOfFinOrder (E (a, 1)).1 := (Subgroup.subtype _).isOfFinOrder (E.toMonoidHom.isOfFinOrder ((isOfFinOrder_of_finite a).prod_mk .one))
  rw [e] at this
  exact (Units.map_injective K.val.injective).isOfFinOrder_iff.1 this

theorem cyclic_rel {F : Type} [Field F] {N : ℕ} [NeZero N] {a b : Fˣ} (ha : a ^ N = 1) (hb : b ^ N = 1) : ∃ m n : ℕ, m.Coprime n ∧ a ^ m = b ^ n := by
  obtain ⟨g, h⟩ := IsCyclic.exists_monoid_generator (α := rootsOfUnity N F)
  obtain ⟨i, hi⟩ := h ⟨a, ha⟩
  obtain ⟨j, hj⟩ := h ⟨b, hb⟩
  obtain rfl : g.1 ^ i = a := congrArg Subtype.val hi
  obtain rfl : g.1 ^ j = b := congrArg Subtype.val hj
  obtain ⟨m, n, c, e⟩ := Nat.exists_coprime j i
  generalize j.gcd i = d at e
  exact ⟨m, n, c, by rw [e.1, e.2, ← pow_mul, ← pow_mul]; congr 1; ring⟩

theorem kummer (le : K ≤ M) (γ : PadicAbsoluteGaloisGroup₂ p) (hγ : γ ∈ K.fixingSubgroup) (gen : ∀ x ∈ M, γ x = x → x ∈ K) {u : Bool → Kˣ} {w : Bool → Mˣ}
    (h : ∀ b, IsOfFinOrder (inclUnits le (u b) / w b ^ p)) : ∃ (m n N : ℕ) (W : Kˣ), m.Coprime n ∧ N ≠ 0 ∧ (u true ^ m / u false ^ n) ^ N = (W ^ p) ^ N := by
  obtain ⟨N, N0, e⟩ := (IsOfFinOrder.pi h).exists_pow_eq_one
  have := NeZero.of_pos N0
  replace e (b) : w b ^ (p * N) = inclUnits le (u b ^ N) := by rw [map_pow, pow_mul, eq_comm, ← div_eq_one, ← div_pow]; exact congrFun e b
  let d : Mˣ →* (PadicAlgCl p)ˣ := Units.map (γ.toAlgHom.comp M.val).toMonoidHom / Units.map M.val.toMonoidHom
  have d1 (x) : d x = 1 ↔ γ x.1 = x.1 := div_eq_one.trans Units.ext_iff
  have r (b) : d (w b) ^ (p * N) = 1 := by rw [← map_pow, e, d1]; exact hγ (u b ^ N).1
  obtain ⟨m, n, c, k⟩ := cyclic_rel (r true) (r false)
  rw [← div_eq_one, ← map_pow, ← map_pow, ← map_div, d1] at k
  obtain ⟨W, hW⟩ : ∃ W, inclUnits le W = w true ^ m / w false ^ n := by
    generalize w true ^ m / w false ^ n = x at k
    exact ⟨.mk0 ⟨_, gen _ x.1.2 k⟩ (by simp [Subtype.ext_iff]), Units.ext rfl⟩
  refine ⟨m, n, N, W, c, N0.ne', (show Function.Injective (inclUnits le) from Units.map_injective (IntermediateField.inclusion_injective le)) ?_⟩
  rw [div_pow, pow_right_comm, pow_right_comm _ n, map_div, map_pow, ← e, map_pow, ← e]
  simp only [map_pow, hW, div_pow, ← pow_mul]; ring_nf

theorem exists_six (le : K ≤ M) (dim : 12 ≤ Module.finrank ℚ_[p] K) (γ : PadicAbsoluteGaloisGroup₂ p) (hγ : γ ∈ K.fixingSubgroup) (gen : ∀ x ∈ M, γ x = x → x ∈ K) :
    ∃ u : Fin 6 → Kˣ, ∀ t : Fin 6 → ZMod p, ∃ f : Mˣ → ℤ_[p], (∀ u v, f (u * v) = f u + f v) ∧ ∀ i, toZMod (f (inclUnits le (u i))) = t i := by
  obtain ⟨ℓ, su, -⟩ := exists_coords K
  obtain ⟨ℓ', su', tor⟩ := exists_coords M
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le (α := Bool × Fin 6) (β := Fin (Module.finrank ℚ_[p] K)) (by simpa)
  choose u u1 hu using fun b i => su (Pi.single (e (b, i)) 1)
  obtain ⟨b, li⟩ : ∃ b, LinearIndependent (ZMod p) fun i j => toZMod ((ℓ' (inclUnits le (u b i))).toAdd j) := by
    by_contra! n
    choose c z i ne using fun b => Fintype.not_linearIndependent_iff.1 (n b)
    have this (b) : ∃ w : Mˣ, IsOfFinOrder (inclUnits le (∏ i, u b i ^ (c b i).val) / w ^ p) := by
      have n1 : ‖(∏ i, u b i ^ (c b i).val).1‖ = 1 := by simp only [Units.coe_prod, Units.val_pow_eq_pow_val, norm_prod, norm_pow, u1]; simp
      choose y hy using fun j => (red_eq_zero (x := (ℓ' (inclUnits le (∏ i, u b i ^ (c b i).val))).toAdd j)).1 
        (by simpa [-ZMod.natCast_val, ZMod.natCast_zmod_val] using congrFun (z b) j)
      generalize ∏ i, u b i ^ (c b i).val = x at n1 hy
      obtain ⟨w, w1, hw⟩ := su' y
      exact ⟨w, tor _ (by rw [Units.val_div_eq_div_val, Units.val_pow_eq_pow_val, norm_div, norm_pow, w1, one_pow, div_one]; exact n1) (by ext j; simp [hw, hy])⟩
    choose w hw using this
    obtain ⟨m, n, N, W, co, N0, k⟩ := kummer le γ hγ gen hw
    have k := pow_left_injective N0 ((map_pow ℓ _ _).symm.trans ((congrArg ℓ k).trans (map_pow ℓ _ _)))
    have k (b) := congr(toZMod (($k).toAdd (e (b, i b))))
    refine hp.out.ne_one (Nat.eq_one_of_dvd_coprimes co ?_ ?_) <;> rw [← ZMod.natCast_eq_zero_iff]
    · simpa [hu, Pi.single_apply, ne, -ZMod.natCast_val, ZMod.natCast_zmod_val] using k true
    · simpa [hu, Pi.single_apply, ne, -ZMod.natCast_val, ZMod.natCast_zmod_val] using k false
  refine ⟨u b, fun t => ?_⟩
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun _).1 ((span_flip_eq_top_iff_linearIndependent.2 li).ge (Submodule.mem_top (x := t)))
  exact ⟨fun x => ∑ j, ((c j).val : ℤ_[p]) * (ℓ' x).toAdd j, by simp [mul_add, Finset.sum_add_distrib], fun i => by
    simp only [map_sum, map_mul, map_natCast]; simpa [flip] using congrFun hc i⟩

variable {ι : Type} [Fintype ι] {r : ι → PadicAbsoluteGaloisGroup₂ p}

theorem norm_eq_prod (le : K ≤ M) (hr : ∀ i, r i ∈ K.fixingSubgroup) (bij : ∀ g ∈ K.fixingSubgroup, ∃! i, (r i)⁻¹ * g ∈ M.fixingSubgroup) (u : Mˣ) :
    (normUnits le u).1.1 = ∏ i, r i u.1 := by
  let := (IntermediateField.inclusion le).toAlgebra
  have : IsScalarTower K M (PadicAlgCl p) := .of_algebraMap_eq fun _ => rfl
  have : IsScalarTower ℚ_[p] K M := .of_algebraMap_eq fun _ => rfl
  have := FiniteDimensional.right ℚ_[p] K M
  let f (i) : M →ₐ[K] PadicAlgCl p := ⟨((r i).toAlgHom.comp M.val).toRingHom, fun x => hr i x⟩
  refine (Algebra.norm_eq_prod_embeddings K (PadicAlgCl p) u.1).trans (Fintype.prod_bijective f ((Function.bijective_iff_existsUnique _).2 fun σ => ?_) _ _ fun _ => rfl).symm
  let g := AlgEquiv.ofBijective (σ.liftNormal (PadicAlgCl p)) (AlgHom.normal_bijective _ _ _ _)
  refine (existsUnique_congr fun i => ?_).1 (bij (g.restrictScalars ℚ_[p]) fun x => g.commutes x)
  rw [eq_comm, AlgHom.ext_iff]
  exact forall_congr' fun x => (r i).symm_apply_eq.trans (Eq.congr_left (σ.liftNormal_commutes (PadicAlgCl p) x))

theorem cores (le : K ≤ M) (hr : ∀ i, r i ∈ K.fixingSubgroup) (bij : ∀ g ∈ K.fixingSubgroup, ∃! i, (r i)⁻¹ * g ∈ M.fixingSubgroup)
    (nor : ∀ g ∈ K.fixingSubgroup, ∀ x ∈ M.fixingSubgroup, g * x * g⁻¹ ∈ M.fixingSubgroup) {φ : K.fixingSubgroup →ₜ* Multiplicative ℤ_[p]}
    {ψ : M.fixingSubgroup →ₜ* Multiplicative ℤ_[p]} (e : ∀ u, onUnits φ u = onUnits ψ (inclUnits le u)) (x : M.fixingSubgroup) :
    ∏ i, ψ ⟨_, nor _ (hr i) x x.2⟩ = φ ⟨x, IntermediateField.fixingSubgroup_le le x.2⟩ := by
  let c (i) : M.fixingSubgroup →ₜ* M.fixingSubgroup :=
    ⟨.mk' (fun x => ⟨_, nor _ (hr i) x x.2⟩) fun _ _ => Subtype.ext conj_mul.symm, ((continuous_const.mul continuous_subtype_val).mul continuous_const).subtype_mk _⟩
  let j : M.fixingSubgroup →ₜ* K.fixingSubgroup := ⟨Subgroup.inclusion (IntermediateField.fixingSubgroup_le le), continuous_subtype_val.subtype_mk _⟩
  let P : M.fixingSubgroup →ₜ* Multiplicative ℤ_[p] := ⟨.mk' (fun x => ∏ i, ψ.comp (c i) x) (by simp only [map_mul, Finset.prod_mul_distrib, implies_true]),
    continuous_finsetProd _ fun i _ => (ψ.comp (c i)).continuous⟩
  refine DFunLike.congr_fun (onUnits_injective (a₁ := P) (a₂ := φ.comp j) (DFunLike.ext _ _ fun u => ?_)) x
  have mem {g} (hg : g ∈ K.fixingSubgroup) (x : M) : g x ∈ M := (InfiniteGalois.fixedField_fixingSubgroup M).le fun s =>
    g.symm_apply_eq.1 (nor _ (inv_mem hg) s s.2 x)
  let v (i) : Mˣ := .mk0 ⟨_, mem (hr i) u⟩ (by simp [Subtype.ext_iff])
  rw [onUnits_res le φ (φ.comp j) fun _ _ h => congrArg φ (Subtype.ext h.symm), e,
    show inclUnits le (normUnits le u) = ∏ i, v i from Units.ext (Subtype.ext ((norm_eq_prod le hr bij u).trans (by simp [v]))), map_prod]
  exact Finset.prod_congr rfl fun i _ => (onUnits_conj (r i) (le_antisymm (by rintro _ ⟨x, h, rfl⟩; exact mem (hr i) ⟨x, h⟩)
    fun x h => ⟨_, mem (inv_mem (hr i)) ⟨x, h⟩, (r i).apply_symm_apply x⟩) (ψ.comp (c i)) ψ (fun _ _ h => congrArg ψ (Subtype.ext h)) u (v i) rfl).symm

end ArtinSoluble.L.Purity₂.WreathDefect
