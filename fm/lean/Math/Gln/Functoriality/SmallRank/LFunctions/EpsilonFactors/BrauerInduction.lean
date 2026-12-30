import Gln.Functoriality.SmallRank.LFunctions.EpsilonFactors.UnramifiedTwist
import Gln.Functoriality.SmallRank.AutomorphicForms.SymmetricPowerDeduction.ParameterAlgebra
section
open scoped Classical Matrix
open Finset CharactersWithLocalConditions AutomorphyLiftingStatement MeasureTheory
set_option linter.unusedSectionVars false
noncomputable section
namespace WeilDeligneTheory.E
variable {x y : Pt}
theorem exists_sub (x : Pt) {N : Fld} (hN : FiniteDimensional ℚ N) (hn : (Gal N).Normal) (hk : Gal N ≤ Gal x.k)
    (H : Subgroup G) (h1 : H ≤ x.D) (h2 : x.D ⊓ Gal N ≤ H) : ∃ y : Pt, x.IsLocalExtension y ∧ y.D = H := by
  have ho : IsOpen ((H ⊔ Gal N : Subgroup G) : Set G) := Subgroup.isOpen_mono le_sup_right (isOpen_Gal N)
  let k' : Fld := IntermediateField.fixedField (H ⊔ Gal N)
  have e : Gal k' = H ⊔ Gal N :=
    InfiniteGalois.fixingSubgroup_fixedField ⟨H ⊔ Gal N, Subgroup.isClosed_of_isOpen _ ho⟩
  have l1 : k' ≤ N := fun z hz => mem_of_fixed fun g hg => mem_Gal.1 (e.ge (Subgroup.mem_sup_right hg)) z hz
  have fd : FiniteDimensional ℚ k' := FiniteDimensional.of_injective (IntermediateField.inclusion l1).toLinearMap
    (IntermediateField.inclusion_injective l1)
  refine ⟨ptP k' fd x.P x.max, ⟨fun z hz => mem_of_fixed fun g hg => ?_, rfl⟩, le_antisymm ?_ ?_⟩
  · exact mem_Gal.1 ((sup_le (h1.trans inf_le_right) hk) (e.le hg)) z hz
  · rintro g ⟨a, b⟩
    obtain ⟨u, hu, v, hv, rfl⟩ := Subgroup.mem_sup_of_normal_right.1 (e.le b)
    exact H.mul_mem hu (h2 ⟨⟨(Subgroup.mul_mem_cancel_left _ (h1 hu).1).1 a, hk hv⟩, hv⟩)
  · exact fun g hg => ⟨(h1 hg).1, e.ge (Subgroup.mem_sup_left hg)⟩
theorem memW (h : x.IsLocalExtension y) {g} : g ∈ y.W ↔ g ∈ x.W ∧ g ∈ y.D := by
  rw [(weil.sub x y h).1]
  exact ⟨fun a => ⟨a.1, h.2 ▸ ((weil.le x).2 a.1).1, a.2⟩, fun a => ⟨a.1, a.2.2⟩⟩
theorem brauer_loc (x : Pt) {n} (ρ : x.D →* Mat n ℂ) {N₀ : Fld} (h0 : FiniteDimensional ℚ N₀)
    (h : ∀ g : x.D, (g : G) ∈ Gal N₀ → ρ g = 1) : ∃ (I : Type) (_ : Fintype I) (m : I → ℤ) (y : I → Pt)
    (θ : I → G → ℂ), (∀ i, x.IsLocalExtension (y i) ∧ IsCh (y i).k (y i).P 1 (θ i)) ∧
      restrictConjCharacter x.W 1 (ch ρ) = ∑ i, (m i : ℂ) • induceCharacter x.W (y i).W (θ i) := by
  obtain ⟨N, hN, hn, l1, l2⟩ := exists_normal_gal_le_gal h0 x.fd
  have := gal_fi hN
  let U := (Gal N).subgroupOf x.D
  let ρ' : x.D ⧸ U →* Mat n ℂ := QuotientGroup.lift U ρ fun g hg => h g (l1 hg)
  obtain ⟨I, _, m, H, χ, e⟩ := brauer (x.D ⧸ U) n ρ'
  choose y y1 y2 using fun i => exists_sub x hN hn l2 (((H i).comap (QuotientGroup.mk' U)).map x.D.subtype)
    (Subgroup.map_subtype_le _) fun g hg => ⟨⟨g, hg.1⟩, by
      have : (QuotientGroup.mk' U) ⟨g, hg.1⟩ = 1 := (QuotientGroup.eq_one_iff _).2 hg.2
      exact Subgroup.mem_comap.2 (this ▸ one_mem _), rfl⟩
  let j : x.W →* x.D ⧸ U := (QuotientGroup.mk' U).comp (Subgroup.inclusion (weil.le x).2)
  have hj : ∀ i (g : x.W), (g : G) ∈ (y i).W ↔ j g ∈ H i := fun i g => by
    rw [memW (y1 i), y2]
    exact ⟨fun ⟨_, a, b, c⟩ => by
      have : a = Subgroup.inclusion (weil.le x).2 g := Subtype.ext c
      subst this; exact b, fun a => ⟨g.2, _, a, rfl⟩⟩
  have lw : ∀ i, (y i).W ≤ x.W := fun i g hg => ((memW (y1 i)).1 hg).1
  let c : ∀ i, (y i).W →* ℂˣ := fun i => (χ i).comp
    ((j.comp (Subgroup.inclusion (lw i))).codRestrict _ fun g => (hj i _).1 g.2)
  have hc : ∀ i, IsCh (y i).k (y i).P 1 (subgroupExtendByZero₃ fun g => (c i g : ℂ)) := fun i =>
    ⟨(Matrix.scalar (Fin 1)).toMonoidHom.comp ((Units.coeHom ℂ).comp (c i)), ⟨N, hN, fun g _ b => by
      have : c i g = χ i 1 := congrArg (χ i) (Subtype.ext ((QuotientGroup.eq_one_iff _).2 b))
      simp [this]⟩, by simp [ch]⟩
  refine ⟨I, inferInstance, m, y, _, fun i => ⟨y1 i, hc i⟩, funext fun g => ?_⟩
  by_cases hg : g ∈ x.W
  swap; · simp [restrictConjCharacter_of_not_mem hg, induceCharacter, subgroupExtendByZero_of_not_mem _ hg]
  have js : Function.Surjective j := fun t => by
    obtain ⟨d, rfl⟩ := QuotientGroup.mk_surjective t
    obtain ⟨w, hw, e⟩ := weil.dense x N hN d d.2
    exact ⟨⟨w, hw⟩, QuotientGroup.eq.2 e⟩
  rw [restrictConjCharacter_of_mem hg, inv_one, one_mul, mul_one, ch, subgroupExtendByZero_of_mem₂ _ ((weil.le x).2 hg), Finset.sum_apply]
  refine (e (j ⟨g, hg⟩)).symm.trans (sum_congr rfl fun i _ => ?_)
  rw [Pi.smul_apply, smul_eq_mul]
  congr 1
  choose r hr using fun t : (x.D ⧸ U) ⧸ H i => js t.out
  have : Fintype ((x.D ⧸ U) ⧸ H i) := Fintype.ofFinite _
  have R : Reps x.W (y i).W fun t => (r t : G) := ⟨fun t => (r t).2, fun s hs => ⟨j ⟨s, hs⟩,
    (hj i ((r _)⁻¹ * ⟨s, hs⟩)).2 (by
      rw [map_mul, map_inv, hr]; exact QuotientGroup.eq.1 (Quotient.out_eq _))⟩, fun t t' e => by
    have := (hj i ((r t)⁻¹ * r t')).1 e
    rw [map_mul, map_inv, hr, hr, ← QuotientGroup.eq] at this
    simpa using this⟩
  rw [induceCharacter_eq_sum R _ (fun u _ hu g => (isWeilCharacter_iff.1 (hc i)).cls weil ((weil.le _).2 hu) g) hg, SymmetricPowerDeduction.indChar,
    finsum_eq_sum_of_fintype]
  refine sum_congr rfl fun t _ => ?_
  have e2 : t.out⁻¹ * j ⟨g, hg⟩ * t.out = j ((r t)⁻¹ * ⟨g, hg⟩ * r t) := by rw [map_mul, map_mul, map_inv, hr]
  have e3 : (r t : G)⁻¹ * g * r t = (((r t)⁻¹ * ⟨g, hg⟩ * r t : x.W) : G) := by simp
  rw [e3]
  generalize (r t)⁻¹ * ⟨g, hg⟩ * r t = u at e2
  generalize t.out⁻¹ * j ⟨g, hg⟩ * t.out = u' at e2
  subst e2
  split_ifs with h3
  · rw [subgroupExtendByZero_of_mem₂ _ ((hj i u).2 h3)]; rfl
  · rw [subgroupExtendByZero_of_not_mem _ (mt (hj i u).1 h3)]

variable (hD : DeligneEpsilonExistsUnique₂) (hR : T.Rec) (hP : T.Psi) (hT : T.TrGood) {ψ : AddChar x.K Circle} {dx : Measure x.K}
include hD hR hP hT
theorem sh_all (g1 : GoodPsi x ψ) (g2 : dx.IsAddHaarMeasure) {θ} (h : Ch x θ) : Sh x ψ dx θ := by
  have irr : ∀ a : BoundedIrreducibleWeilCharacter x.k x.P, Sh x ψ dx a.1 := fun a => by
    obtain ⟨n, ρ, N, t, h1, h2, e⟩ := a.art weil
    obtain ⟨I, _, m, y, θ, k1, k2⟩ := brauer_loc x ρ h1 h2
    rw [e]
    refine Sh.tw hD g1 g2 _ (Sh.cancel hD g1 g2 (η := ∑ i, (-m i).toNat • induceCharacter x.W (y i).W (θ i)) ?_ ?_ ?_)
    · have := (ch_of_irreducible a).tw (-(t * Complex.I))
      rwa [e, mul_assoc, ← nrm_add weil, add_neg_cancel, nrm_zero, mul_one] at this
    · exact Sh.sum hD g1 g2 _ fun i _ => (sh_ind hD hR hP hT g1 g2 (k1 i).1 (k1 i).2).nsmul hD g1 g2 _
    · rw [k2, ← sum_add_distrib, sum_congr rfl (g := fun i => (m i).toNat • induceCharacter x.W (y i).W (θ i)) fun i _ => by
        rw [← Nat.cast_smul_eq_nsmul ℂ, ← Nat.cast_smul_eq_nsmul ℂ, ← add_smul]
        congr 1
        exact_mod_cast (show m i + (-m i).toNat = (m i).toNat by omega)]
      exact Sh.sum hD g1 g2 _ fun i _ => (sh_ind hD hR hP hT g1 g2 (k1 i).1 (k1 i).2).nsmul hD g1 g2 _
  obtain ⟨n, h⟩ := h
  rw [← (isWeilCharacter_iff.1 h).dec weil]
  exact Multiset.sum_induction _ _ (fun _ _ => Sh.add hD g1 g2) (Sh.zero hD g1 g2) fun _ h => by
    obtain ⟨a, -, rfl⟩ := Multiset.mem_map.1 h
    exact (irr a.1).tw hD g1 g2 _
omit hT in
theorem e_unr (g1 : GoodPsi x ψ) (h0 : nPsi x ψ = 0) {a : BoundedIrreducibleWeilCharacter x.k x.P} (ha : IsUnramifiedIrreducible a) (s) :
    deligneEpsilon x ψ (sd x ψ) (a.1 * nrm x.k x.P s) = 1 := by
  obtain ⟨χ, h1, h2⟩ := (hR.ch1 x _).1 ((isWeilCharacter_iff.1 ha.isB.isWeilCharacter₂).tw weil (z := s) False.elim).isWeilCharacter₂
  have : cond x χ = 0 := Nat.sInf_eq_zero.2 (Or.inl fun u hu _ => by
    obtain ⟨w, rfl⟩ := hR.surj x u
    rw [hR.val, WithZero.exp_eq_one, ← mem_localInertiaGroup_iff_deg_eq_zero weil w.2] at hu
    have := congrFun h2 w
    simp only [Pi.mul_apply, ha _ hu, nrm_I weil x _ hu, chQ, subgroupExtendByZero_coe, mul_one] at this
    exact Units.ext this.symm)
  rw [h2, (isEps hD).one x ψ _ _ g1 (hP.sd x ψ g1).1 h1, tate, if_pos this, (hP.sd x ψ g1).2, h0]; simp
theorem eps' : T.Eps where
  shape _ _ _ _ _ g1 g2 h := (sh_all hD hR hP hT g1 g2 ⟨_, h⟩).2
  unr x ψ φ s g1 h0 h := Multiset.prod_eq_one fun z hz => by
    obtain ⟨⟨⟨a, j⟩, r⟩, ha, rfl⟩ := Multiset.mem_map.1 hz
    obtain ⟨rfl, h1⟩ : j = 0 ∧ IsUnramifiedIrreducible a := h _ ha
    simp [indecomposableEpsilon, seg, e_unr hD hR hP g1 h0 h1]
  uniq := hD.2
end WeilDeligneTheory.E
end
end
section
open scoped Classical Matrix
open Finset hiding sup
open CharactersWithLocalConditions AutomorphyLiftingStatement MeasureTheory SymmetricPowerDeduction.Loc
set_option linter.unusedSectionVars false
noncomputable section
namespace WeilDeligneTheory.E
variable {x y : Pt} {s : G}
def xf (a : BoundedIrreducibleWeilCharacter x.k x.P) (z : ℂ) : ℂ := if IsUnramifiedIrreducible a then -(a.1 (Phi x.k x.P) * (x.q : ℂ) ^ (-z)) else 1
theorem indecomposableEpsilon_eq (ψ) (a : IrrF x) (z) : indecomposableEpsilon x ψ a z = deligneEpsilon x ψ (sd x ψ) (a.1.1 * seg x a.2 z) *
    ∏ i ∈ range a.2, xf a.1 (z + (a.2 : ℂ) / 2 - (i + 1 : ℕ)) := by
  unfold indecomposableEpsilon xf; split_ifs <;> simp
theorem xf_ne_zero (a : BoundedIrreducibleWeilCharacter x.k x.P) (z) : xf a z ≠ 0 := by
  unfold xf; split_ifs with h
  · exact neg_ne_zero.2 (mul_ne_zero (norm_ne_zero_iff.1 (by rw [h.norm weil]; simp))
      fun e => q_ne weil x ((Complex.cpow_eq_zero_iff _ _).1 e).1)
  · simp
theorem seg_tw (j z) : seg x j z = seg x j 0 * nrm x.k x.P z := by
  simp only [seg, sum_mul, ← nrm_add weil]
  exact sum_congr rfl fun i _ => by congr 1; ring
theorem isLocalWeilCharacter_mul_segment {θ} (h : Ch x θ) (j z) : Ch x (θ * seg x j z) := by
  rw [seg, mul_sum]; exact Ch.sum _ fun i _ => h.tw _
theorem prod_neg_mul_eq_of_power_sums {f : ℕ} (hf : 0 < f) (α : ℂ) (m : Multiset ℂ)
    (h : ∀ k : ℕ, (m.map (· ^ k)).sum = if f ∣ k then f * α ^ (k / f) else 0) (z : ℂ) :
    (m.map fun β => -(β * z)).prod = -(α * z ^ f) := by
  obtain ⟨β, rfl⟩ := IsAlgClosed.exists_pow_nat_eq α hf
  have hω := Complex.isPrimitiveRoot_exp f hf.ne'
  generalize Complex.exp _ = ω at hω
  have li := (linearIndependent_monoidHom (Multiplicative ℕ) ℂ).comp _ (powersHom ℂ).injective
  have : m = (Finset.range f).val.map fun i => ω ^ i * β := multiset_map_sum_injective li (funext fun k => by
    refine (multiset_map_sum_apply₃ ..).trans (((h k.toAdd).trans ?_).trans (multiset_map_sum_apply₃ ..).symm)
    generalize hk : k.toAdd = j
    rw [Multiset.map_map]
    show _ = ∑ i ∈ Finset.range f, (ω ^ i * β) ^ k.toAdd
    simp only [hk, mul_pow, ← Finset.sum_mul, pow_right_comm ω _ j]
    split_ifs with e
    · rw [(hω.pow_eq_one_iff_dvd j).2 e, ← pow_mul, Nat.mul_div_cancel' e]; simp
    · have := mul_geom_sum (ω ^ j) f
      rw [pow_right_comm, hω.pow_eq_one, one_pow, sub_self, mul_eq_zero, sub_eq_zero] at this
      rw [this.resolve_left (mt (hω.pow_eq_one_iff_dvd j).1 e), zero_mul])
  have e := congrArg (Polynomial.eval 0) (X_pow_sub_C_eq_prod hω hf (rfl : β ^ f = _))
  simp only [Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C,
    Polynomial.eval_prod] at e
  rw [this, Multiset.map_map]
  show ∏ i ∈ Finset.range f, -(ω ^ i * β * z) = _
  rw [Finset.prod_congr rfl fun i _ => show -(ω ^ i * β * z) = z * (0 - ω ^ i * β) by ring,
    Finset.prod_mul_distrib, ← e]
  simp [hf.ne', mul_comm]
theorem prod_xf_induced (h : Ov x y s) (a : BoundedIrreducibleWeilCharacter y.k y.P) (z) :
    ((boundedConstituents x.k x.P (restrictConjCharacter x.W s⁻¹ (induceCharacter (WW x.k y.P) y.W a.1))).map fun c => xf c z).prod = xf a z := by
  obtain ⟨f, f0, h1, h2, h3⟩ := h.exf weil
  have key := unr_pow weil h f0 h2 h3 a
  generalize boundedConstituents x.k x.P _ = M at key
  have e : (M.map fun c => xf c z).prod = (((M.filter IsUnramifiedIrreducible).map fun c => c.1 (Phi x.k x.P)).map
        fun β => -(β * (x.q : ℂ) ^ (-z))).prod := by
    clear key
    induction M using Multiset.induction_on with
    | empty => simp
    | cons c M ih =>
      rw [Multiset.map_cons, Multiset.prod_cons, ih]
      by_cases e : IsUnramifiedIrreducible c <;> simp [e, xf]
  refine e.trans ?_
  by_cases ha : IsUnramifiedIrreducible a
  · rw [prod_neg_mul_eq_of_power_sums f0 _ _ (fun k => by simpa [ha] using key k)]
    refine Eq.trans ?_ (if_pos ha).symm
    rw [h1, Nat.cast_pow, ← Complex.natCast_cpow_natCast_mul, Complex.cpow_nat_mul]
  · have := key 0
    simp only [ha, false_and, if_false, pow_zero, Multiset.map_const', Multiset.sum_replicate, nsmul_eq_mul,
      mul_one, Nat.cast_eq_zero, Multiset.card_eq_zero] at this
    rw [this]; exact (if_neg ha).symm
theorem unr_dual (a : IrrF x) : (IsUnramifiedIrreducible ((locOf x).dual a).1 ↔ IsUnramifiedIrreducible a.1) ∧
    (IsUnramifiedIrreducible a.1 → ((locOf x).dual a).1.1 (Phi x.k x.P) = (a.1.1 (Phi x.k x.P))⁻¹) := by
  refine ⟨⟨fun h g hg => ?_, fun h g hg => ?_⟩, fun h => ?_⟩
  · simpa [dual_val] using h g⁻¹ (inv_mem hg)
  · simpa [dual_val] using h g⁻¹ (inv_mem hg)
  · rw [dual_val]
    simp only
    rw [h.val weil x (inv_mem (weil.phi x).1), weil_deg_inv₂ weil x (weil.phi x).1, (weil.phi x).2.1]; simp

variable (hD : DeligneEpsilonExistsUnique₂) (hR : T.Rec) (hP : T.Psi) (hT : T.TrGood)
include hD hP
theorem e_seg {ψ} (g1 : GoodPsi x ψ) {θ} (h : Ch x θ) (j z) : deligneEpsilon x ψ (sd x ψ) (θ * seg x j z) =
    ∏ i ∈ range (j + 1), deligneEpsilon x ψ (sd x ψ) (θ * nrm x.k x.P (z + j / 2 - i)) := by
  rw [seg, mul_sum, e_sum hD g1 (hP.sd x ψ g1).1 _ fun i _ => h.tw _]
theorem gam (φ : (locOf x).Par) (s : ℂ) : parameterEpsilon φ s * ParameterLFactorInv φ s * ParameterLFactorInv (dualP (sup φ)) (1 - s)
    = parameterEpsilon (sup φ) s * ParameterLFactorInv (sup φ) s * ParameterLFactorInv (dualP φ) (1 - s) := by
  induction φ using Multiset.induction_on with
  | empty => simp [sup, dualP]
  | cons a φ ih =>
    rw [← Multiset.singleton_add]
    simp only [SymmetricPowerDeduction.Loc.sup_add, SymmetricPowerDeduction.Loc.dualParameter_add₂, SymmetricPowerDeduction.Loc.parameterEpsilon_add, SymmetricPowerDeduction.Loc.parameterLFactorInv_add]
    suffices h : parameterEpsilon {a} s * ParameterLFactorInv {a} s * ParameterLFactorInv (dualP (sup {a})) (1 - s)
        = parameterEpsilon (sup {a}) s * ParameterLFactorInv (sup {a}) s * ParameterLFactorInv (dualP {a}) (1 - s) by
      linear_combination (parameterEpsilon φ s * ParameterLFactorInv φ s * ParameterLFactorInv (dualP (sup φ)) (1 - s)) * h +
        (parameterEpsilon (sup {a}) s * ParameterLFactorInv (sup {a}) s * ParameterLFactorInv (dualP {a}) (1 - s)) * ih
    obtain ⟨⟨χ, j⟩, r⟩ := a
    obtain ⟨d1, d2⟩ := unr_dual (x := x) (χ, 0)
    simp only [sup, dualP, parameterEpsilon, ParameterLFactorInv, Multiset.singleton_bind, Multiset.map_map, Multiset.map_singleton,
      Multiset.prod_singleton]
    change indecomposableEpsilon x (psi x) (χ, j) (s + r) * (locOf x).Linv (χ, j) (s + r) *
        ∏ i ∈ range (j + 1), (locOf x).Linv ((locOf x).dual (χ, 0)) (1 - s + (-(r + ((((j + 1 : ℕ) : ℝ) - 1) / 2 - i)) : ℝ)) =
      (∏ i ∈ range (j + 1), indecomposableEpsilon x (psi x) (χ, 0) (s + (r + ((((j + 1 : ℕ) : ℝ) - 1) / 2 - i) : ℝ))) *
        (∏ i ∈ range (j + 1), (locOf x).Linv (χ, 0) (s + (r + ((((j + 1 : ℕ) : ℝ) - 1) / 2 - i) : ℝ))) *
        (locOf x).Linv (((locOf x).dual (χ, 0)).1, j) (1 - s + (-r : ℝ))
    have e1 : ∏ i ∈ range (j + 1), indecomposableEpsilon x (psi x) (χ, 0) (s + (r + ((((j + 1 : ℕ) : ℝ) - 1) / 2 - i) : ℝ)) =
        deligneEpsilon x (psi x) (sd x (psi x)) (χ.1 * seg x j (s + r)) := by
      rw [e_seg hD hP (hP.std x).2 (ch_of_irreducible χ)]
      refine prod_congr rfl fun i _ => ?_
      simp only [indecomposableEpsilon_eq, seg, range_zero, prod_empty, mul_one, zero_add, range_one, sum_singleton]
      congr 3; push_cast; ring
    rw [e1, indecomposableEpsilon_eq, mul_assoc, mul_assoc, mul_assoc]
    congr 1
    by_cases h : IsUnramifiedIrreducible χ
    swap; · simp only [locOf, xf, if_neg h] at d1 ⊢; simp [mt d1.1 h]
    let Y : ℕ → ℂ := fun i => χ.1 (Phi x.k x.P) * (x.q : ℂ) ^ (-(s + r + j / 2 - i))
    have Y0 : ∀ i, Y i ≠ 0 := fun i => neg_ne_zero.1 ((if_pos h).symm.trans_ne (xf_ne_zero χ (s + r + j / 2 - i)))
    have k : ∀ (i : ℕ) (z : ℂ), z = -(s + r + j / 2 - (i + 1 : ℕ)) →
        1 - ((locOf x).dual (χ, 0)).1.1 (Phi x.k x.P) * (x.q : ℂ) ^ (-z) = 1 - (Y (i + 1))⁻¹ := fun i z hz => by
      rw [d2 h, hz, Complex.cpow_neg, ← mul_inv]
    have e2 : ∀ i ∈ range (j + 1), (locOf x).Linv ((locOf x).dual (χ, 0))
        (1 - s + (-(r + ((((j + 1 : ℕ) : ℝ) - 1) / 2 - i)) : ℝ)) = 1 - (Y (i + 1))⁻¹ := fun i _ =>
      (if_pos (d1.2 h)).trans (k i _ (by simp [locOf]; ring))
    have e3 : ∀ i ∈ range (j + 1), (locOf x).Linv (χ, 0) (s + (r + ((((j + 1 : ℕ) : ℝ) - 1) / 2 - i) : ℝ)) =
        1 - Y i := fun i _ => (if_pos h).trans (by simp only [Y]; congr 3; push_cast; ring)
    have e4 : (locOf x).Linv (((locOf x).dual (χ, 0)).1, j) (1 - s + (-r : ℝ)) = 1 - (Y (j + 1))⁻¹ :=
      (if_pos (d1.2 h)).trans (k j _ (by push_cast; ring))
    have e5 : (locOf x).Linv (χ, j) (s + r) = 1 - Y 0 := (if_pos h).trans (by simp [Y])
    have e6 : ∀ i ∈ range j, xf χ (s + r + j / 2 - (i + 1 : ℕ)) = -Y (i + 1) := fun i _ => if_pos h
    rw [prod_congr rfl e2, prod_congr rfl e3, e4, e5, prod_congr rfl e6, prod_range_succ, prod_range_succ',
      ← prod_congr rfl (s₁ := range j) fun i _ => show -Y (i + 1) * (1 - (Y (i + 1))⁻¹) = 1 - Y (i + 1) by
        have := Y0 (i + 1); field_simp; ring, prod_mul_distrib]
    ring
include hR hT in
theorem shape (x : Pt) (a : IrrF x) :
    ∃ (c : ℂ) (A : ℝ), c ≠ 0 ∧ 0 < A ∧ ∀ s : ℂ, (locOf x).eps a s = c * (A : ℂ) ^ s := by
  have g1 := (hP.std x).2
  have g2 := (hP.sd x _ g1).1
  obtain ⟨h, A, a1, a2⟩ := sh_all hD hR hP hT g1 g2 (isLocalWeilCharacter_mul_segment (ch_of_irreducible a.1) a.2 0)
  have hq : (0 : ℝ) < x.q := by have := (weil.phi x).2.2.1; positivity
  obtain ⟨B, b1, b2⟩ : ∃ B : ℝ, 0 < B ∧ ∀ z s, xf a.1 (s + z) = xf a.1 z * (B : ℂ) ^ s := by
    by_cases h : IsUnramifiedIrreducible a.1
    · refine ⟨(x.q : ℝ)⁻¹, inv_pos.2 hq, fun z s => ?_⟩
      rw [xf, xf, if_pos h, if_pos h, neg_add, Complex.cpow_add _ _ (q_ne weil x), Complex.ofReal_inv,
        Complex.inv_cpow _ _ (by rw [Complex.arg_ofReal_of_nonneg hq.le]; exact Real.pi_ne_zero.symm),
        Complex.cpow_neg]
      simp; ring
    · exact ⟨1, one_pos, by simp [xf, h]⟩
  refine ⟨_ * ∏ i ∈ range a.2, xf a.1 ((a.2 : ℂ) / 2 - (i + 1 : ℕ)), A * B ^ a.2,
    mul_ne_zero (e_ne hD g1 g2 h) (prod_ne_zero_iff.2 fun i _ => xf_ne_zero _ _), by positivity, fun s => ?_⟩
  change indecomposableEpsilon x _ a s = _
  rw [indecomposableEpsilon_eq, seg_tw, ← mul_assoc, a2, Complex.ofReal_mul,
    Complex.mul_cpow_ofReal_nonneg a1.le (pow_pos b1 _).le, Complex.ofReal_pow, ← Complex.ofReal_pow,
    ← Real.rpow_natCast, ← Complex.cpow_mul_ofReal_nonneg b1.le, Complex.ofReal_natCast, Complex.cpow_nat_mul]
  simp only [add_sub_assoc, b2, prod_mul_distrib, prod_const, card_range]
  ring
theorem e_ind (h : Ov x y s) {n θ} (hθ : IsCh y.k y.P n θ) :
    standardEpsilon x (restrictConjCharacter x.W s⁻¹ (induceCharacter (WW x.k y.P) y.W θ)) =
      (standardEpsilon x (restrictConjCharacter x.W s⁻¹ (induceCharacter (WW x.k y.P) y.W (triv y.W))) / standardEpsilon y (triv y.W)) ^ n * standardEpsilon y θ := by
  have g1 := (hP.std x).2
  have g2 := (hP.sd x _ g1).1
  have k1 := (hP.std y).2
  have k2 := (hP.sd y _ k1).1
  have iso : ∀ {m η}, IsCh y.k y.P m η → standardEpsilon x (restrictConjCharacter x.W s⁻¹ (induceCharacter (WW x.k y.P) y.W η)) =
      deligneEpsilon h.mid (psi x) (sd x (psi x)) (induceCharacter (WW x.k y.P) y.W η) := fun hη =>
    (isEps hD).iso h.mid x.P x.max x.ov _ _ _ _ s⁻¹ (inv_mem h.mem) (by simp [Ov.mid, h.eq]) g1 g2
      ((isWeilCharacter_iff.1 hη).ind weil h.mid_le).isWeilCharacter₂
  have t1 := isCh_one_triv y
  have tn : IsCh y.k y.P n (∑ _i ∈ range n, triv y.W) := by
    obtain ⟨m, hm⟩ := Ch.sum (range n) fun _ _ => (⟨1, t1⟩ : Ch y _)
    have := (isWeilCharacter_iff.1 hm).one
    simp only [sum_const, card_range, Pi.smul_apply, (isWeilCharacter_iff.1 t1).one, nsmul_eq_mul, Nat.cast_one, mul_one,
      Nat.cast_inj] at this
    exact this ▸ hm
  have e := (isEps hD).ind h.mid y (psi x) (psi y) _ _ n _ _ h.mid_le g1 (hP.tr h.mid y h.mid_le) g2 k2 hθ tn
  have : induceCharacter h.mid.W y.W (∑ _i ∈ range n, triv y.W) = ∑ _i ∈ range n, induceCharacter h.mid.W y.W (triv y.W) := by
    funext g
    have := (weil.sub _ y h.mid_le).2.choose_spec.2.2.2.1
    have : Fintype (h.mid.W ⧸ y.W.subgroupOf h.mid.W) := Fintype.ofFinite _
    by_cases hg : g ∈ h.mid.W
    · simp [induceCharacter, subgroupExtendByZero_of_mem₂ _ hg, finsum_eq_sum_of_fintype, mul_sum]
    · simp [induceCharacter, subgroupExtendByZero_of_not_mem _ hg]
  rw [this, e_sum hD k1 k2 _ fun _ _ => ⟨1, t1⟩, e_sum hD (x := h.mid) g1 g2 _ fun _ _ =>
    ⟨_, ((isWeilCharacter_iff.1 t1).ind weil h.mid_le).isWeilCharacter₂⟩, prod_const, prod_const, card_range] at e
  rw [iso hθ, iso t1, div_pow, div_mul_eq_mul_div]
  exact (eq_div_iff (pow_ne_zero _ (e_ne hD k1 k2 ⟨1, t1⟩))).2 e
theorem epsilon_induceParameter (h : Ov x y s) (φ : Par y) (z : ℂ) : parameterEpsilon (induceParameter₂ x y s φ) z =
    (standardEpsilon x (restrictConjCharacter x.W s⁻¹ (induceCharacter (WW x.k y.P) y.W (triv y.W))) / standardEpsilon y (triv y.W)) ^ parameterDim φ * parameterEpsilon φ z := by
  have g1 := (hP.std x).2
  have g2 := (hP.sd x _ g1).1
  induction φ using Multiset.induction_on with
  | empty => simp [induceParameter₂]
  | cons a φ ih =>
    have e0 : induceParameter₂ x y s (a ::ₘ φ) = (show Par x from (induceIndecomposable x y s a.1).map fun c => (c, a.2)) + induceParameter₂ x y s φ :=
      Multiset.cons_bind ..
    rw [e0, ← Multiset.singleton_add, SymmetricPowerDeduction.Loc.parameterEpsilon_add, SymmetricPowerDeduction.Loc.parameterEpsilon_add, ih, SymmetricPowerDeduction.Loc.parameterDim_add, pow_add,
      mul_mul_mul_comm]
    congr 1
    obtain ⟨⟨χ, j⟩, r⟩ := a
    obtain ⟨n, -, hn⟩ := χ.isB (b := True)
    have hd : parameterDim (l := locOf y) {((χ, j), r)} = n * (j + 1) := by
      change ({⌊(χ.1 1).re⌋₊ * (j + 1)} : Multiset ℕ).sum = _
      simp [hn.one]
    refine Eq.trans ?_ (congrArg (fun n => _ ^ n * _) hd.symm)
    change (((induceIndecomposable x y s (χ, j)).map fun c => (c, r)).map fun a : IrrF x × ℝ =>
      indecomposableEpsilon x (psi x) a.1 (z + a.2)).prod = _ * ({indecomposableEpsilon y (psi y) (χ, j) (z + r)} : Multiset ℂ).prod
    simp only [induceIndecomposable, Multiset.map_map, Function.comp_def, indecomposableEpsilon_eq, Multiset.prod_map_mul, Multiset.prod_singleton,
      Multiset.prod_map_prod, prod_xf_induced h, e_seg hD hP g1 (ch_of_irreducible _), e_seg hD hP (hP.std y).2 (ch_of_irreducible _)]
    rw [← mul_assoc, pow_mul, ← card_range (j + 1), ← prod_const, card_range, ← prod_mul_distrib]
    congr 1
    refine prod_congr rfl fun i _ => ?_
    rw [← (eps0_multiset_sum hD g1 g2 _ fun c => (ch_of_irreducible c).tw _).2, Multiset.sum_map_mul_right, (h.ind weil hn).sum_boundedConstituents]
    refine Eq.trans ?_ (e_ind hD hP h ((isWeilCharacter_iff.1 hn.isWeilCharacter₂).tw weil False.elim).isWeilCharacter₂)
    rw [show induceCharacter (WW x.k y.P) y.W _ = _ from induceCharacter_mul_norm (x := h.mid) h.mid_le hn.isWeilCharacter₂ _]
    unfold standardEpsilon
    congr 1
    funext g
    by_cases hg : g ∈ x.W
    · simp only [restrictConjCharacter_of_mem hg, Pi.mul_apply, nrm, Ov.mid, h.deg weil]
      simp [mul_assoc, ← h.q]
    · simp [restrictConjCharacter_of_not_mem hg]
end WeilDeligneTheory.E
end
end
