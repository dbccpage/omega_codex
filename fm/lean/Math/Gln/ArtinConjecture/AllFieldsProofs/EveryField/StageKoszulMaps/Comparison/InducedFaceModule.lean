import Gln.ArtinConjecture.AllFields.EveryField.Compressions.Rigidity.FaceComparison
import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.OpenFace.TwistedFunctionSpaces
import Gln.ArtinConjecture.AllFieldsProofs.EveryField.StageFrame.FrobeniusReciprocity
import Gln.ArtinConjecture.AllFieldsProofs.EveryField.StageKoszulMaps.Comparison.WeightCharacter
import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.OpenFace.Twist
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open scoped Classical
namespace ArtinAllFieldsProofs.StageKoszulMapReduction
open _root_.ArtinAllFields.Cx ArtinAllFields.Cx.Lc ArtinAllFields.EF.Sh ArtinAllFields.EF.BlockStep₂ ArtinAllFields.EF.Op.DualOperator ArtinAllFields.EF.Op.Bd.One

variable {p n N : ℕ} [Fact p.Prime] {K R W W' : Type} [Field K] [NumberField K] [CommRing R] [Algebra ℤ_[p] R]
  [AddCommGroup W] [Module R W] [AddCommGroup W'] [Module R W'] {X : Side p K} {S : Set (Pl K)}

theorem mem_flagged_rank_one_iff₂ {χ₁ : (Af K)ˣ →* Rˣ} {g : GA K 1 → W} :
    g ∈ X.principalSeriesAt W S (fun _ : Fin 1 => χ₁) ↔ ∀ t a, g (a * part S t) = ((χ₁ (part S (X.cls t)))⁻¹ : Rˣ) • g a := by
  have wt1 (t : Fin 1 → (Af K)ˣ) : X.wt S (fun _ : Fin 1 => χ₁) t = (χ₁ (part S (t 0)))⁻¹ := by
    simp [Side.wt]
  refine ⟨fun h t a => ?_, fun h b t ht a => ?_⟩
  · have := h t (fun _ => X.cls t) ((BorelIwasawa.isTri_one X).2 rfl) a
    rw [this, wt1, Units.smul_def]
  · have et : t = fun _ => t 0 := funext fun i => by rw [Subsingleton.elim i 0]
    rw [et] at ht
    rw [wt1, ← (BorelIwasawa.isTri_one X).1 ht, h b a, Units.smul_def]

theorem ind_eq {π : Submodule R (GA K n → W)} {χ₁ : (Af K)ˣ →* Rˣ} (lev : IsLev p S) :
    Face.ind (n' := 1) X S (Face.pair π (X.principalSeriesAt W S fun _ => χ₁)) = X.ind S π χ₁ := by
  have ep (x : (Af K)ˣ) : eps p X.P R (part S x) = eps p X.P R x := by
    simp only [eps, MonoidHom.comp_apply, part_part, Set.inter_eq_left.2 (X.nonempty.2.1.trans lev.wild)]
  have wt (x : GA K n) (y : GA K 1) (w : W) : Face.cellWt R X S false (x, y) • w = (eps p X.P R (X.cls x)⁻¹ : R) • eps p X.P R (X.cls y) ^ n • w := by
    rw [ArtinAllFields.EF.Op.Bd.One.wt_eq]; simp [Side.cellWt, div_eq_inv_mul, mul_smul, Units.smul_def]
  have tw (y : GA K 1) (w : W) : ((χ₁ * eps p X.P R ^ n)⁻¹ (part S (X.cls y)) : R) • w =
      (χ₁ (part S (X.cls y)))⁻¹ • (eps p X.P R (X.cls y) ^ n)⁻¹ • w := by
    rw [← Units.smul_def, ← mul_smul]; congr 1; simp [ep, mul_comm]
  symm
  refine Submodule.ext fun f => ⟨fun m a => ⟨fun w => by rw [rad_eq, (m a).1], ?_⟩, fun m a =>
    ⟨fun w => by have := (m a).1 (w ∘ Prod.fst); rwa [rad_eq] at this, fun y => ?_, by simpa [wt, ArtinAllFields.EF.Op.Bd.One.levi_eq] using (m a).2.1 1⟩⟩
  · have key (x y) : Face.cellWt R X S false (x, y) • f (a * part S (ArtinAllFields.EF.Op.levi (x, y))) =
        (χ₁ (part S (X.cls y)))⁻¹ • (eps p X.P R (X.cls x)⁻¹ : R) • f (a * part S (_root_.ArtinAllFields.Cx.levi (x, 1))) := by
      have := (m (a * part S (_root_.ArtinAllFields.Cx.levi (x, 1)))).2.1 y
      rw [mul_assoc, ← _root_.map_mul, ← _root_.map_mul, Prod.mk_mul_mk, mul_one, one_mul y, tw] at this
      rw [wt, ArtinAllFields.EF.Op.Bd.One.levi_eq, this, smul_comm (eps p X.P R (X.cls y) ^ n), smul_inv_smul, smul_comm]
    refine ⟨fun y => ?_, fun x => mem_flagged_rank_one_iff₂.2 fun t a' => ?_⟩
    · simp only [key]; exact (π.smul_mem_iff' (χ₁ (part S (X.cls y)))⁻¹).2 (m a).2.2
    · simp only [key, _root_.map_mul, cls_part, part_part, Set.inter_self, mul_inv, mul_smul]
      exact smul_comm _ _ _
  rw [tw, smul_comm, eq_inv_smul_iff]
  simpa [wt, cls_part, ep, ArtinAllFields.EF.Op.Bd.One.levi_eq, ArtinAllFields.Cx.Lc.part_levi, part_part, Prod.mk_one_one] using mem_flagged_rank_one_iff₂.1 ((m a).2.2 1) y 1

theorem isStep_ind {π : Submodule R (GA K n → W)} {χ₁ : (Af K)ˣ →* Rˣ} (lev : IsLev p S) (nil : IsNilpotent (p : R)) (pos : n ≠ 0) :
    Face.IsStep X S (X.ind S π χ₁) (Face.pair π (X.principalSeriesAt W S fun _ => χ₁)) :=
  ⟨lev, nil, pos, one_ne_zero, by rw [ind_eq lev]⟩

theorem tw_ind {π : Submodule R (GA K n → W)} {χ χ₀ χ₁ : (Af K)ˣ →* Rˣ} (e : ∀ x, χ₁ (part S x) * χ (part S x) = χ₀ (part S x)) :
    tsub X S χ (X.ind S π χ₀) = X.ind S (tsub X S χ π) χ₁ := by
  have hχ (a b : GA K (n + 1)) : χ (X.cls (part S (a * part S b))) = χ (X.cls (part S a)) * χ (part S (X.cls b)) := by
    simp only [_root_.map_mul, part_part, Set.inter_self, cls_part]
  have hr (w : Fin n → Af K) : χ (part S (X.cls (_root_.ArtinAllFields.Cx.rad true w))) = 1 := by simp
  have hc (h : GA K 1) : X.cls (_root_.ArtinAllFields.Cx.levi ((1 : GA K n), h)) = X.cls h := by simp [cls_levi]
  have hc' (x : GA K n) : X.cls (_root_.ArtinAllFields.Cx.levi (x, (1 : GA K 1))) = X.cls x := by simp [cls_levi]
  have key (h : GA K 1) : ((χ₀ * eps p X.P R ^ n)⁻¹ (part S (X.cls h))) = (χ₁ * eps p X.P R ^ n)⁻¹ (part S (X.cls h)) * (χ (part S (X.cls h)))⁻¹ := by
    simp only [MonoidHom.inv_apply, MonoidHom.mul_apply, MonoidHom.pow_apply]; rw [← e]
    refine Additive.ofMul.injective ?_; simp only [ofMul_mul, ofMul_inv]; abel
  ext f
  rw [mem_tsub]
  refine ⟨fun m a => ⟨fun w => ?_, fun h => ?_, ?_⟩, fun m a => ⟨fun w => ?_, fun h => ?_, ?_⟩⟩
  · have := (m a).1 w; beta_reduce at this
    rwa [hχ, hr, mul_one, smul_left_cancel_iff] at this
  · have := (m a).2.1 h; beta_reduce at this
    rw [hχ, hc, ← Units.smul_def, key, smul_eq_iff_eq_inv_smul, smul_smul, smul_smul] at this
    rw [← Units.smul_def, this]; congr 1
    refine Additive.ofMul.injective ?_; simp only [ofMul_mul, ofMul_inv]; abel
  · have := (m a).2.2; beta_reduce at this
    rw [mem_tsub, ← π.smul_mem_iff' (χ (X.cls (part S a)))⁻¹]
    convert this using 1; funext x
    simp only [Pi.smul_apply]; rw [hχ, hc']
    simp only [cls_part, mul_inv, Units.val_mul, Units.smul_def, smul_smul]; congr 1; ring
  · show (χ (X.cls (part S (a * part S _))))⁻¹ • f _ = (χ (X.cls (part S a)))⁻¹ • f a
    rw [hχ, hr, mul_one, (m a).1 w]
  · show (χ (X.cls (part S (a * part S _))))⁻¹ • f _ = _ • (χ (X.cls (part S a)))⁻¹ • f a
    rw [(m a).2.1 h, hχ, hc, ← Units.smul_def, ← Units.smul_def, key, smul_smul, smul_smul]; congr 1
    refine Additive.ofMul.injective ?_; simp only [ofMul_mul, ofMul_inv]; abel
  · have := (m a).2.2
    rw [mem_tsub, ← π.smul_mem_iff' (χ (X.cls (part S a)))⁻¹] at this
    convert this using 1; funext x
    beta_reduce
    simp only [Pi.smul_apply]; rw [hχ, hc']
    simp only [cls_part, mul_inv, Units.val_mul, Units.smul_def, smul_smul]; congr 1; ring

theorem tsub_twSub {π : Submodule R (GA K N → W)} {χ : (Af K)ˣ →* Rˣ} :
    tsub X S χ (Face.twSub X S 1 π) = tsub X S (χ / eps p .univ R) π := by
  ext f
  simp only [mem_tsub, Face.mem_twSub]
  refine Iff.of_eq (congrArg (· ∈ π) (funext fun a => ?_))
  simp only [pow_one, div_eq_mul_inv, Units.smul_def, smul_smul, cls_part]
  simp [Units.val_mul, mul_comm, ArtinAllFields.EF.Sh.Face.InductionInStages₄.eps_part]

theorem same_tw {θ : (Af K)ˣ →* Rˣ} {π₁ π₂ : Submodule R (GA K N → W)} {π₁' π₂' : Submodule R (GA K N → W')} {A : Set (Pos K)}
    (t : IsCoeffTwist X S θ π₁ π₂) (t' : IsCoeffTwist X S θ π₁' π₂') (w : W →ₗ[R] W') (h : ExactFreeChains.Same X S S A π₂ π₂' w) : ExactFreeChains.Same X S S A π₁ π₁' w := by
  have wc (χ : (Af K)ˣ →* Rˣ) (f : GA K N → W) : w ∘ tf X χ f = tf X χ (w ∘ f) := funext fun a => by simp [twistFun_apply, Units.smul_def]
  refine ⟨fun f m => ?_, fun s f m z a am => ?_, fun g m => ?_⟩
  · have := h.sub _ ((t.mem f).2 m)
    rw [wc] at this; exact (t'.mem _).1 this
  · have := h.inj s _ ((t.mem f).2 m) (fun b bm => by simp [twistFun_apply, z b bm]) a am
    exact (smul_eq_zero_iff_eq (θ (X.cls a))).1 (by simpa [twistFun_apply] using this)
  · obtain ⟨f₂, m₂, e₂⟩ := h.surj _ ((t'.mem g).2 m)
    refine ⟨tf X θ⁻¹ f₂, (t.mem _).1 (by rwa [tf_tf_inv_cancel]), ?_⟩
    rw [wc, e₂, twistFun_inv_twistFun]

theorem isClassFn_eps_pow_one (X : Side p K) (lev : IsLev p S) (nil : IsNilpotent (p : R)) : IsClassFn S (eps p .univ R ^ 1 : (Af K)ˣ →* Rˣ) := by
  exact (isStep_ind (X := X) (n := 1) (W := R) (π := ⊥) (χ₁ := 1) lev nil one_ne_zero).isClassFn_tw

theorem tw_twSub (lev : IsLev p S) (nil : IsNilpotent (p : R)) (π : Submodule R (GA K N → W)) :
    IsCoeffTwist X S (eps p .univ R ^ 1) (Face.twSub X S 1 π) π :=
  ⟨isClassFn_eps_pow_one X lev nil, fun _ => (Face.mem_coef_twSub lev nil).symm⟩

theorem same₁ {M : ℕ} {B : Blk n M K} (𝔫 : NeatLevel p B) {δ : Fin n → (Af K)ˣ →* Rˣ} {F : Type} [AddCommGroup F] [Module R F]
    {V : Rep.{0} R (GroupTimesTorus n M K)} (e : V ≅ 𝔫.basic R S F) (hδ : IsChar p S δ) (pos : n ≠ 0) :
    ExactFreeChains.Same X S S ∅ (Face.twSub X S 1 (indSub (torRel X S δ B id) V)) (Face.twSub X S 1 (ArtinAllFieldsProofs.FineGroupModule.piZero X 𝔫 S R F (ArtinAllFieldsProofs.StepFrameModP.blockDiagonalScalar X 𝔫 S δ)))
      (ArtinAllFieldsProofs.StepFrameModP.evalOneCompIso 𝔫 e) := by
  have h := ArtinAllFieldsProofs.StepFrameModP.same X 𝔫 δ e hδ hδ.lev subset_rfl pos
  rw [ArtinAllFieldsProofs.FineGroupModule.pi_piZero_self X 𝔫 (exists_nhds_weight_eq_one X 𝔫 δ hδ.nil hδ.smooth)] at h
  exact same_tw (tw_twSub hδ.lev hδ.nil _) (tw_twSub hδ.lev hδ.nil _) _ h

end ArtinAllFieldsProofs.StageKoszulMapReduction
