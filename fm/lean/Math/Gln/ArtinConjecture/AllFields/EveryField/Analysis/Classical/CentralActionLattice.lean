import Gln.ArtinConjecture.AllFields.EveryField.Analysis.Measure.Rules
import Gln.ArtinConjecture.AllFields.EveryField.Analysis.ThreeCircles.Main
import Gln.ArtinConjecture.AllFields.EveryField.Operators.LocalMeasure.AdicIntegral
noncomputable section
set_option linter.unusedSectionVars false
namespace ArtinAllFields.EF.An.ClassicalWeights
open ArtinSoluble ArtinSoluble.L ArtinSoluble.L.Loc ArtinSoluble.L.Vec Filter Topology Function IsLocalRing
open ArtinSoluble.C.Rec (Pole)
open _root_.ArtinAllFields.EF.Op (mu IsCont)
variable {p N : ℕ} [Fact p.Prime] {𝔈 : Curve p} {K : PField p} [FiniteDimensional ℚ_[p] K] [NeZero N] (F : Model 𝔈 K) (𝒱 : Weight N)
  {Λ : Type} [CommRing Λ] [Algebra (Z2 p) Λ]

def NormToPadicComplex : K →*₀ ℂ_[p] where
  toFun z := ∏ σ, embIn ℂ_[p] σ z
  map_one' := by simp
  map_mul' := by simp [Finset.prod_mul_distrib, -Subtype.forall]
  map_zero' := Finset.prod_eq_zero (Finset.mem_univ K.val) (map_zero _)

theorem Nm_eq_prod_embIn (z : K) : NormToPadicComplex z = ∏ σ, embIn ℂ_[p] σ z := rfl
theorem algHom_const_eq_norm_zpow (k : ℤ) (u : Kˣ) : algHom (fun _ => k) u = NormToPadicComplex (u.1 ^ k) := by rw [algHom_apply, Nm_eq_prod_embIn]; simp only [map_zpow₀]
theorem inc_inj : Injective (inc (p := p)) := (algebraMap (PadicAlgCl p) ℂ_[p]).injective.comp Subtype.val_injective

theorem inc_cycPow {z : K} (h : ‖z‖ = 1) (k) : inc (cycPow k z) = NormToPadicComplex (z ^ k) := by
  replace h : ‖z ^ k‖ = 1 := by rw [norm_zpow, h, one_zpow]
  rw [cycPow]; generalize z ^ k = z at h
  have e : NormToPadicComplex z = algebraMap ℚ_[p] ℂ_[p] (Algebra.norm ℚ_[p] z) := by
    rw [IsScalarTower.algebraMap_apply ℚ_[p] (PadicAlgCl p) ℂ_[p], Algebra.norm_eq_prod_embeddings, map_prod]; rfl
  rw [EF.Op.cyc]; generalize Algebra.norm ℚ_[p] z = n at e
  have one : ‖n‖ = 1 := by rw [← norm_algebraMap' ℂ_[p], ← e, Nm_eq_prod_embIn, norm_prod]; simp only [FarTwistSite.norm_embIn, h, Finset.prod_const_one]
  have v : n.valuation = 0 := neg_eq_zero.1 <| (zpow_eq_one_iff_right₀ (Nat.cast_nonneg p) (Nat.cast_ne_one.2 (Fact.out : p.Prime).ne_one)).1
    ((Padic.norm_eq_zpow_neg_valuation (norm_ne_zero_iff.1 (one.trans_ne one_ne_zero))).symm.trans one)
  rw [v, zpow_zero, div_one, e]
  exact congrArg (algebraMap ℚ_[p] ℂ_[p]) (invFun_eq (f := fun z : ℤ_[p] => (z : ℚ_[p])) ⟨⟨n, one.le⟩, rfl⟩)

def cch : (Z2 p)ˣ →* Z2 p where
  toFun z := cycPow (∑ i, (𝒱.wt i + i)) (ofUnramifiedQuadraticIntegers F z)
  map_one' := inc_inj (by rw [inc_cycPow (FarTwistSite.norm_ofUnramifiedQuadraticIntegers F _)]; simp)
  map_mul' a b := inc_inj (by simp only [map_mul inc, inc_cycPow (FarTwistSite.norm_ofUnramifiedQuadraticIntegers F _)]; simp [mul_zpow])

theorem V_apply (x : GL (Fin N) K) (u v) : TwoAux.V 𝒱 x u v = NormToPadicComplex (x.det.1 ^ 𝒱.shift) * ∏ σ, 𝒱.ρ (x.1.map (embIn ℂ_[p] σ)) (u σ) (v σ) := by
  rw [Nm_eq_prod_embIn, ← Finset.prod_mul_distrib]
  refine (one_mul _).trans (Finset.prod_congr rfl fun σ _ => congrArg (· * 𝒱.ρ (x.1.map (embIn ℂ_[p] σ)) (u σ) (v σ)) ?_)
  rw [Matrix.GeneralLinearGroup.map_det, Units.val_zpow_eq_zpow_val, map_zpow₀]; rfl

theorem V_cen (z) (x : GL (Fin N) K) : TwoAux.V 𝒱 (cen N F z * x) = inc (cch F 𝒱 z) • TwoAux.V 𝒱 x := by
  have e : (cen N F z * x).1 = ofUnramifiedQuadraticIntegers F z • x.1 := by rw [Units.val_mul, GroupRingFactorisation.coe_cen, smul_one_mul]
  have ne : ofUnramifiedQuadraticIntegers F z ≠ 0 := (z.isUnit.map _).ne_zero
  rw [show inc (cch F 𝒱 z) = _ from inc_cycPow (FarTwistSite.norm_ofUnramifiedQuadraticIntegers F z) _, show ∑ i, (𝒱.wt i + i) = (∑ i, 𝒱.hw i : ℕ) + N * 𝒱.shift by
    simp only [← 𝒱.highestWeightEq]; simp [Finset.sum_add_distrib, Weight.shift, -Finset.sum_sub_distrib]]
  generalize ofUnramifiedQuadraticIntegers F z = c, cen N F z * x = y at *
  ext u v
  simp only [Matrix.smul_apply, V_apply, Matrix.GeneralLinearGroup.val_det_apply, e, Matrix.det_smul, Fintype.card_fin, mul_zpow, zpow_add₀ ne, zpow_mul,
    zpow_natCast, map_mul, Matrix.map_smul' _ _ _ (map_mul (embIn ℂ_[p] _)), Weight.ρ_smul, smul_eq_mul, Finset.prod_mul_distrib, Finset.prod_pow, ← Nm_eq_prod_embIn, map_pow]
  ring

theorem coef_cen (Φ z) (x : GL (Fin N) K) : inc (cch F 𝒱 z) * coef 𝒱 Φ (cen N F z * x) = coef 𝒱 (fun k => Φ (cen N F z * k)) x := by
  rw [coef, ← smul_eq_mul, ← Matrix.trace_smul, ← Matrix.mul_smul, ← V_cen, Circ.cen_comm F z (_)⁻¹, mul_inv_rev, inv_mul_cancel_right]; rfl

theorem level {X R : Type} [Group X] [TopologicalSpace X] [IsTopologicalGroup X] [AddGroup R] {Φ : X → R} (h : IsCc Φ) : ∀ᶠ z in 𝓝 1, ∀ k, Φ (k * z) = Φ k := by
  have ev : ∀ᶠ z in 𝓝 1, ∀ k ∈ tsupport Φ, Φ (k * z) = Φ k := h.2.eventually_forall_of_forall_eventually fun k _ => by
    simpa [sub_eq_zero] using ((h.1.comp_continuous (continuous_snd.mul continuous_fst)).sub (h.1.comp_continuous continuous_snd)).eventually_eq (1, k)
  filter_upwards [ev, (continuous_inv.tendsto' 1 1 inv_one).eventually ev] with z a b k
  by_contra n
  exact n ((image_eq_zero_of_notMem_tsupport fun m => n (by simpa using (b _ m).symm)).trans (image_eq_zero_of_notMem_tsupport (mt (a k) n)).symm)

variable (Λ) in
def act₀ : Representation Λ (Z2 p)ˣ (GL (Fin N) K → Λ) where
  toFun z := algebraMap _ Λ (cch F 𝒱 z) • LinearMap.funLeft Λ Λ (cen N F z * ·)
  map_one' := by ext; simp
  map_mul' a b := by rw [mul_comm]; ext; simp [mul_assoc, Algebra.smul_def]; ring

theorem act₀_apply (z f x) : act₀ F 𝒱 Λ z f x = algebraMap _ Λ (cch F 𝒱 z) * f (cen N F z * x) := rfl
theorem act₀_map (z f) : act₀ F 𝒱 Λ z (algebraMap _ Λ ∘ f) = algebraMap _ Λ ∘ act₀ F 𝒱 (Z2 p) z f := by ext; simp [act₀_apply]

theorem act₀_coef {ι : Λ →+* ℂ_[p]} (hι : ∀ z, ι (algebraMap _ Λ z) = inc z) {f : _ → Λ} {Φ} (e : (fun k => ι (f k)) = coef 𝒱 Φ) (z x) :
    ι (act₀ F 𝒱 Λ z f x) = coef 𝒱 (fun k => Φ (cen N F z * k)) x := by rw [← coef_cen, ← e, act₀_apply, map_mul, hι]

variable (Λ) in
def act : Representation Λ (Z2 p)ˣ (lat K Λ 𝒱) := (act₀ F 𝒱 Λ).subrepresentation _ fun z => Submodule.span_le.2 <| by
  rintro _ ⟨f, ⟨le, Φ, cc, e⟩, rfl⟩
  refine Submodule.subset_span ⟨_, ⟨fun k n => ?_, fun k => Φ (cen N F z * k), ⟨cc.1.comp_continuous (continuous_const_mul _),
    cc.2.comp_homeomorph (.mulLeft _)⟩, funext (act₀_coef F 𝒱 (fun _ => rfl) e z)⟩, (act₀_map ..).symm⟩
  exact ((OverconvergentVectorExistence.compactSubgroupGL K N).mul_mem_cancel_left (GroupRingFactorisation.cen_mem F z)).1 (le (right_ne_zero_of_mul ((map_mul inc (cch F 𝒱 z) _).symm.trans_ne n)))

theorem act_apply (z f x) : (act F 𝒱 Λ z f).1 x = algebraMap _ Λ (cch F 𝒱 z) * f.1 (cen N F z * x) := rfl

def HasNebentypus₂ (ϰ : (Z2 p)ˣ →* Λˣ) (f : lat K Λ 𝒱) : Prop := ∀ z, (ϰ z : Λ) • act F 𝒱 Λ z f = f

structure IsNebentypusEquivariant (ϰ : (Z2 p)ˣ →* ℂ_[p]ˣ) (Φ : GL (Fin N) K → 𝒱.End K ℂ_[p]) : Prop where
  cc : IsCc Φ
  le : support Φ ⊆ cpt K N
  eq : ∀ z k, (ϰ z : ℂ_[p]) • Φ (cen N F z * k) = Φ k

variable {𝒱} {f : GL (Fin N) K → Λ} {ϰ : (Z2 p)ˣ →* Λˣ}

theorem smooth (h : f ∈ lat K Λ 𝒱) : ∀ᶠ z in 𝓝 1, act₀ F 𝒱 Λ z f = f := by
  induction h using Submodule.span_induction with
  | mem _ h =>
    obtain ⟨f, ⟨-, Φ, cc, e⟩, rfl⟩ := h
    filter_upwards [((CoefficientExtension₂.continuous_cen F).tendsto' 1 1 (map_one _)).eventually (level cc)] with z h
    refine (act₀_map ..).trans (congrArg _ (funext fun x => inc_inj ?_))
    simp only [act₀_coef F 𝒱 (fun _ => rfl) e, Circ.cen_comm F z, h, ← e]; rfl
  | zero => simp
  | add _ _ _ _ a b => filter_upwards [a, b] with z a b; rw [map_add, a, b]
  | smul _ _ _ a => filter_upwards [a] with z a; rw [map_smul, a]

theorem supp_lat (h : f ∈ lat K Λ 𝒱) : support f ⊆ cpt K N := support_subset_iff'.2 fun k n => by
  refine Submodule.span_le (p := LinearMap.ker (LinearMap.proj (R := Λ) (φ := fun _ => Λ) k)).2 ?_ h
  rintro _ ⟨f, h, rfl⟩
  simp [(map_eq_zero_iff _ inc_inj).1 (support_subset_iff'.1 h.1 k n)]

theorem cont_of {X R : Type} [TopologicalSpace X] [CommRing R] [IsLocalRing R] [PComplete p R] (ι : R →+* ℂ_[p]) (dvd : ∀ a b, ‖ι b‖ ≤ ‖ι a‖ → a ∣ b)
    {f : X → R} (c : Continuous (ι ∘ f)) (s : HasCompactSupport (ι ∘ f)) : IsCont (maximalIdeal R) f :=
  .of_near (s.mono fun x n (z : ι _ = 0) => n (zero_dvd_iff.1 (dvd _ _ (by simp [z])))) fun e x => by
    filter_upwards [Metric.tendsto_nhds.1 (c.tendsto x) ‖ι (p ^ e)‖ (norm_pos_iff.2 (by simp [NeZero.ne]))] with y h
    exact Ideal.mem_of_dvd _ (dvd (p ^ e) _ (by rw [map_sub, ← dist_eq_norm]; exact h.le)) (Ideal.pow_mem_pow (PComplete.mem_maximalIdeal p R) e)

open scoped ArtinSoluble.L.Vec.CoefficientExtension₂ in
theorem cont_lat [IsLocalRing Λ] [IsNoetherianRing Λ] [PComplete p Λ] (h : f ∈ lat K Λ 𝒱) : IsCont (maximalIdeal Λ) f := by
  induction h using Submodule.span_induction with
  | mem _ h =>
    obtain ⟨f, ⟨le, Φ, cc, e⟩, rfl⟩ := h
    exact (cont_of (f := f) inc (fun a b h => CoefficientExtension₂.dvd_iff.2 (by simpa only [CoefficientExtension₂.norm_inc] using h))
      ((RationalInterpolation.continuous_coef 𝒱 cc.1.continuous).congr (congrFun e.symm)) (.of_support_subset_isCompact RationalInterpolation.isCompact_cpt le)).map _ (map_nonunit _)
  | zero => exact .zero
  | add _ _ _ _ a b => exact a.add b
  | smul c _ _ a => exact a.const_mul c

theorem mul_lat (h : f ∈ lat K Λ 𝒱) {w} (l : IsLocallyConstant w) : w * f ∈ lat K Λ 𝒱 := by
  classical
  have (r : Λ) : {k | w k = r}.indicator 1 * f ∈ lat K Λ 𝒱 := by
    refine Submodule.span_le (p := (lat K Λ 𝒱).comap (LinearMap.mulLeft Λ _)).2 ?_ h
    rintro _ ⟨f, ⟨le, Φ, cc, e⟩, rfl⟩
    refine Submodule.subset_span ⟨{k | w k = r}.indicator f, ?_, by ext; simp [Set.indicator_apply, apply_ite (algebraMap _ Λ)]⟩
    have := RationalInterpolation.isCoef_indicator 𝒱 ((l.isClopen_fiber r).inter RationalInterpolation.isClopen_cpt) Set.inter_subset_right cc.1
    rw [← Set.indicator_indicator, ← e, Set.indicator_eq_self.2 le] at this
    exact (congrArg (IsCoef 𝒱) (funext (map_indicator inc _ f))).mpr this
  obtain ⟨T, cov⟩ := RationalInterpolation.isCompact_cpt.elim_finite_subcover (fun r => {k | w k = r}) l.isOpen_fiber fun k _ => Set.mem_iUnion.2 ⟨_, rfl⟩
  convert Submodule.sum_mem (t := T) _ fun r _ => Submodule.smul_mem _ r (this r) using 1
  ext k
  by_cases z : f k = 0
  · simp [z]
  · have : w k ∈ T := by simpa using cov (supp_lat h z)
    simp [Set.indicator_apply, this]

variable {F} {f : lat K Λ 𝒱}

theorem hasNebentypus_iff : HasNebentypus₂ F 𝒱 ϰ f ↔ ∀ z x, ϰ z * algebraMap _ Λ (cch F 𝒱 z) * f.1 (cen N F z * x) = f.1 x := by
  simp only [HasNebentypus₂, Subtype.ext_iff, funext_iff, mul_assoc]; rfl

theorem HasNebentypus₂.coef (n : HasNebentypus₂ F 𝒱 ϰ f) {ι : Λ →+* ℂ_[p]} (hι : ∀ z, ι (algebraMap _ Λ z) = inc z) :
    ∃ Φ, IsNebentypusEquivariant F 𝒱 ((Units.map ι.toMonoidHom).comp ϰ) Φ ∧ ι ∘ f.1 = coef 𝒱 Φ := by
  obtain ⟨le, Φ, cc, e⟩ : ι ∘ f.1 ∈ RationalInterpolation.coefs K 𝒱 := by
    refine Submodule.span_le (p := (RationalInterpolation.coefs K 𝒱).comap (σ₁₂ := ι)
      ⟨⟨(ι ∘ ·), fun _ _ => funext fun _ => map_add ι _ _⟩, fun _ _ => funext fun _ => map_mul ι _ _⟩).2 ?_ f.2
    rintro _ ⟨f, h, rfl⟩
    exact (congrArg (IsCoef 𝒱) (funext fun k => hι (f k))).mpr h
  refine ⟨Φ, ⟨cc, support_subset_iff'.2 fun k n => ?_, fun z => congrFun (coef_injective 𝒱
    ((cc.1.comp_continuous (continuous_const_mul (cen N F z))).comp (ι (ϰ z) • ·)) cc.1 (funext fun k => ?_))⟩, e⟩
  · refine RationalInterpolation.ext 𝒱 ((cc.1.isOpen_fiber (Φ k)).sdiff RationalInterpolation.isClopen_cpt.1) ⟨k, rfl, n⟩ fun x ⟨(a : _ = _), b⟩ => ?_
    rw [map_zero, ← a]; exact (congrFun e x).symm.trans (support_subset_iff'.1 le x b)
  · have : ι (ϰ z * act₀ F 𝒱 Λ z f k) = _ := congrArg (ι <| ·.1 k) (n z)
    rw [map_mul, act₀_coef F 𝒱 hι e] at this
    exact (congrFun (CoefficientExtension₂.coef_smul (ι (ϰ z)) fun k => Φ (cen N F z * k)) k).trans (this.trans (congrFun e k))

end ArtinAllFields.EF.An.ClassicalWeights
