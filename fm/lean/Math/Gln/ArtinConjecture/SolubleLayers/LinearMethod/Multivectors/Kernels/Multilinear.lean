import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Multivectors.Kernels.Lemmas
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.ZetaOperator.Eigenvalues
noncomputable section
open Matrix Filter Topology NumberField
namespace ArtinSoluble.L.Multivectors
open Loc
open Op hiding Level
open Z.K (cob)
open ArtinGalois.Z (FiniteAdeles₈ FiniteAdelicGeneralLinear₂ iK finitePlaceInclusion₂)
variable {p : ℕ} [Fact p.Prime] {B : Base p} {𝔰 : Fam.Source B} {K : IntermediateField ℚ Qb} [NumberField K] [Algebra B.F₀ K]
  {P : Type} [Fintype P] [DecidableEq P] {𝒦 : P → PField p} [∀ v, FiniteDimensional ℚ_[p] (𝒦 v)] {F : ∀ v, Model 𝔰.𝔈 (𝒦 v)} {N : ℕ}
  {X : Frame 𝔰.Q K 𝒦} {𝒱 : Weight N} {U : Subgroup (FiniteAdelicGeneralLinear₂ K N)} {hU : IsNeat U} {ϰ : U →* ℂ_[p]ˣ} {S : Set (RamanujanSelberg.Pl K)}
  (Z : Zeta F N 𝔰.𝔭 X) {A : Op.Aux p K} (std : (X.level 𝒱 hU ϰ).IsStd p A.S ϰ) {f : (FiniteAdeles₈ K)ˣ → ℂ_[p]}
include std

theorem exists_multilinear_kerOf : ∃ M : MultilinearMap ℂ_[p] (fun v => EndValuedBanachSpace (F v) 𝒱) (((FiniteAdeles₈ K)ˣ → ℂ_[p]) →ₗ[ℂ_[p]] Kern K 𝒦 𝒱),
    ∀ t f, IsRay A.S f → M t f = kerOf ϰ Z A f t := by
  have h : IsReg A.cut A.S (A.fn ϰ) := std.isReg
  refine KernelTranslationLemmas.multi_on ⟨⟨⟨{f | IsRay A.S f}, fun a b => (Eventually.and a b).mono fun _ e y => congrArg₂ (· + ·) (e.1 y) (e.2 y)⟩, Eventually.of_forall fun _ _ => rfl⟩,
    fun c _ a => Eventually.mono a fun _ e y => congrArg (c * ·) (e y)⟩ (kerOf ϰ Z A) (fun f => ?_) fun f g t => KernelTranslationLemmas.ker_add Z h f.2 g.2 (KernelTranslationLemmas.null_tensorVector t)
  choose M e using fun τ a a' i j => KernelTranslationLemmas.multi_of_sum (V := fun v => EndValuedBanachSpace (F v) 𝒱) (m := (kerOf ϰ Z A f · τ a a' i j)) (Z.coef A.cut A.S f.1 (A.fn ϰ) τ a a')
    (fun α v => ⟨⟨fun t => t (fun σ => i ⟨v, σ⟩) (fun σ => j ⟨v, σ⟩) (ZetaOperatorExistence.poles α v), fun _ _ => rfl⟩, fun _ _ => rfl⟩)
    fun t => Pi.hasSum.1 (Pi.hasSum.1 (Z.hasSum_ker h f.2 (KernelTranslationLemmas.null_tensorVector t) τ a a') i) j
  exact ⟨.pi fun τ => .pi fun a => .pi fun a' => (ofLinearEquiv _).toLinearMap.compMultilinearMap (.pi fun i => .pi (M τ a a' i)), fun t => by ext; apply e⟩

theorem norm_kerOf (hf : IsRay A.S f) {r : ℝ} (hr : ∀ y, ‖f y‖ ≤ r) (t : ∀ v, EndValuedBanachSpace (F v) 𝒱) (τ a a' i j) :
    ‖kerOf ϰ Z A f t τ a a' i j‖ ≤ (∏ v, ‖t v‖) * r := by
  have h : IsReg A.cut A.S (A.fn ϰ) := std.isReg
  refine (congrArg norm (Pi.hasSum.1 (Pi.hasSum.1 (Z.hasSum_ker h hf (KernelTranslationLemmas.null_tensorVector t) τ a a') i) j).tsum_eq).ge.trans
    (IsUltrametricDist.norm_tsum_le_of_forall_le_of_nonneg (mul_nonneg (by first | exact Finset.prod_nonneg fun v _ => le_trans (norm_nonneg _) (norm_le_pi_norm (t v) fun σ => i ⟨v, σ⟩) | exact Finset.prod_nonneg fun v _ => norm_nonneg (t v)) ((norm_nonneg _).trans (hr 1))) fun α => ?_)
  rw [mul_comm]
  exact norm_mul_le_of_le (KernelTranslationLemmas.norm_coef Z h hf hr (KernelTranslationLemmas.norm_fn A hU std.smooth) ..) ((norm_prod _ _).trans_le (Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _)
    fun v _ => (C.Rec.Symb.apply_le _ _).trans ((norm_le_pi_norm (t v _) _).trans (norm_le_pi_norm (t v) _))))

theorem isZeta_kerOf (hf : IsFun p A.S f) (t : ∀ v, EndValuedBanachSpace (F v) 𝒱) : IsZeta X ϰ A.S (kerOf ϰ Z A f t) := by
  have h : IsReg A.cut A.S (A.fn ϰ) := std.isReg
  have n := KernelTranslationLemmas.null_tensorVector t
  rw [KernelTranslationLemmas.kerOf_eq]
  generalize KernelTranslationLemmas.tv t = t at n
  have zero (τ : List _) (e : Z.κ A.cut (τ.map Z.vx) = 0) : Z.ker A.cut A.S f (A.fn ϰ) t τ = 0 := funext₂ fun a a' => by
    simp [Zeta.ker, ZetaOperatorConstruction.coef_def, ZetaOperatorConstruction.ex_zero (Z.isKernel _).toIsCochain (ZetaOperatorConstruction.unit Z a⁻¹ a') (ZetaOperatorConstruction.good_fn Z h hf.ray τ a a') e]
  refine ⟨fun τ n => zero τ ((Z.isKernel _).deg _ (by rwa [X.card_idx, List.length_map])), fun τ n => zero τ ((Z.isKernel _).rel _ (ZetaOperatorConstruction.not_spans Z n)),
    fun γ τ a a' => by simp only [Zeta.ker, KernelTranslationLemmas.coef_left Z h hf], Z.cob_ker h hf.ray n, fun s => inv_surjective.forall.2 fun u e => ?_, fun w hw y τ a a' => ?_⟩
  · rw [Subgroup.coe_inv, MonoidHom.map_inv, _root_.inv_inj] at e
    have k : ϰ (StandardTests.pt std A.S u) = ϰ u := by
      obtain ⟨v, a, b⟩ := std.full u (std.le _ u.2)
      rw [← Set.union_diff_cancel A.sub, AdelicRules.part_union Set.disjoint_sdiff_right, ← a] at e
      exact (mul_eq_left.2 b).symm.trans ((ϰ.map_mul _ v).symm.trans (congrArg ϰ (Subtype.ext e)))
    have l (x) : A.fn ϰ (u.1.val * x) = (ϰ u)⁻¹.val * A.fn ϰ x ∧ A.fn ϰ (x * u.1.val) = (ϰ u)⁻¹.val * A.fn ϰ x := by
      rw [← k]; exact ⟨StandardTests.fn_left std u x, StandardTests.fn_right std u x⟩
    funext τ a a'
    cases s <;> simp only [kernelTranslate, Subgroup.coe_inv, inv_inv, KernelTranslationLemmas.rep_tame e, one_mul, mul_one, KernelTranslationLemmas.ker_tame Z h hf.ray n e, KernelTranslationLemmas.unr hf (std.le _ u.2) e, l,
      KernelTranslationLemmas.ker_mul Z h hf.ray, Pi.smul_apply, ϰ.map_inv]
  have k {g} (m : g ∈ RamanujanSelberg.KO w N) := KernelTranslationLemmas.unr hf (let ⟨u, e, _⟩ := StandardTests.exists_level_eq_localEmbedding std hw m; e ▸ std.le _ u.2 : ∀ v, ArtinGalois.Z.cpt v (finitePlaceInclusion₂ w g) ∈ RamanujanSelberg.KO v N) (StandardTests.part_localEmbedding_eq_self hw.1 g)
  have k {g} : StandardTests.MemDoubleCoset₃ (RamanujanSelberg.KO w N) g y⁻¹ → ∀ z, f (z * part A.Sᶜ (finitePlaceInclusion₂ w g).det) = f (z * part A.Sᶜ (finitePlaceInclusion₂ w y⁻¹).det) := by
    rintro ⟨_, u, _, v, rfl⟩ z
    simp only [AdelicRules.localEmbedding_mul₅, MonoidHom.map_mul, ← mul_assoc, k v]; rw [mul_right_comm, k u]
  have G (x) : ∑ g ∈ StandardTests.orb y, A.fn ϰ ((finitePlaceInclusion₂ w g.out⁻¹).val * x) = ∑ g ∈ StandardTests.orb y⁻¹, A.fn ϰ (x * (finitePlaceInclusion₂ w g.out).val) := StandardTests.gelfand std hw y x
  generalize part A.Sᶜ (finitePlaceInclusion₂ w y⁻¹).det = c at k
  have u := KernelTranslationLemmas.ker_sum Z (StandardTests.orb y) (fun g => h.translate (finitePlaceInclusion₂ w g.out⁻¹) 1) (KernelTranslationLemmas.ray_mul hf.ray c) n τ a a'
  have v := KernelTranslationLemmas.ker_sum Z (StandardTests.orb y⁻¹) (fun g => h.translate 1 (finitePlaceInclusion₂ w g.out)) (KernelTranslationLemmas.ray_mul hf.ray c) n τ a a'
  simp only [Units.val_one, one_mul, mul_one, G] at u v
  simp only [finsum_mem_eq_finite_toFinset_sum _ (StandardTests.finite_orb _)]
  have T := fun g => KernelTranslationLemmas.ker_tame Z h hf.ray n (StandardTests.part_localEmbedding_eq_self hw.1 g) τ a a'
  refine ((Finset.sum_congr rfl fun g m => ?_).trans u).trans ((Finset.sum_congr rfl fun g m => ?_).trans v).symm
  · rw [← funext (k (StandardTests.memDoubleCoset_out_of_mem_orbit m).inv), ← (T _).1, StandardTests.localEmbedding_inv, inv_inv]
  · rw [← funext (k (StandardTests.memDoubleCoset_out_of_mem_orbit m)), (T _).2]

theorem kerOf_move (hf : IsRay A.S f) (t : ∀ v, EndValuedBanachSpace (F v) 𝒱) {v : P} (δ : (𝒦 v)ˣ →ₜ* ℂ_[p]ˣ) (s : Bool) (g : GL (Fin N) (𝒦 v)) :
    kerOf ϰ Z A f (Function.update t v (move δ s g (t v))) =
      kernelTranslate X s (atP X v g) (kerOf ϰ Z A (fun y => (δ g.det : ℂ_[p])⁻¹ * f (y * X.inc v g.det)) t) := by
  have h : IsReg A.cut A.S (A.fn ϰ) := std.isReg
  obtain ⟨M, e⟩ := exists_multilinear_kerOf Z std
  have r : IsRay A.S ((δ g.det).val⁻¹ • f) := hf.mono fun _ e y => by simp only [Pi.smul_apply, e]
  rw [KernelTranslationLemmas.move_eq, ← e _ _ hf, M.map_update_smul, LinearMap.smul_apply, ← LinearMap.map_smul, e _ _ r]
  funext τ a a'
  have u := KernelTranslationLemmas.kerOf_tr Z h r t 1 g τ a a'
  have w := KernelTranslationLemmas.kerOf_tr Z h r t g 1 τ a a'
  simp only [MonoidHom.map_one, inv_one, one_mul, mul_one, Pi.smul_apply, smul_eq_mul] at u w
  cases s; exacts [u, w]

theorem kerOf_value {Λ : ∀ v, Line (𝒦 v) N} (fit : Fits X 𝒱 hU ϰ S Λ) {χ s π π' η} (hχ : Op.IsTwist p A.S (toChar χ))
    (crit : X.IsCrit s 𝒱 χ π π') (hη : ClassOf X hU ϰ π η) : Exact (X.level 𝒱 hU ϰ).IsCo
      (cap (Z.fund U) (kerOf ϰ Z A (toChar χ) fun v => (Λ v).t (F v) 𝒱 s (χ.comp (X.inc v))) η -
        ((Z.sign s : ℤ) * 𝔰.𝔭.value s A π') • η) := by
  obtain ⟨c, e⟩ := Frame.cor_unit (Φ := fun v => nebentypusIndicator (Λ v).J (Λ v).ϰ) std (KernelTranslationLemmas.prod_nebentypusIndicator₂ fit)
  have := Z.values s 𝒱 A U hU ϰ std χ hχ π π' crit _ (fun v => FarAux.isCc_nebentypusIndicator (Λ := Λ v)) c η hη
  rwa [e η hη.mem] at this

end ArtinSoluble.L.Multivectors
