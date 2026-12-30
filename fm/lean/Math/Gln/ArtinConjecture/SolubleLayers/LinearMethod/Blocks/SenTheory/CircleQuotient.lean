import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Blocks.SenTheory.TateMethod
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Blocks.AnnulusSheaf
open PadicHodge Filter Topology
noncomputable section
namespace ArtinSoluble.L.Blk.Sen
open Tilt
variable {p : ℕ} [hp : Fact p.Prime] {R G Q : Type} [NormedCommRing R] [NormedAlgebra (Qp p) R] [NormOneClass R] [IsUltrametricDist R] [CompleteSpace R]
  [Group G] [TopologicalSpace G] [NormedCommRing Q] [Algebra R Q] [IsBoundedSMul R Q] [IsUltrametricDist Q] [CompleteSpace Q]

def fontaineHom : Per p R →ₐ[R] R := .ofLinearMap fontaineMap.toLinearMap fontaineMap_one fontaineMap_mul

def ϑ : BoundedDigitWittVectors p →+* ℂ_[p] := fontaineHom.toRingHom.comp (Per.of.comp (Pre.inr _))

theorem ϑ_inf (a : Ainf p) : ϑ (BoundedDigitWittVectors.inf a) = θ p a := by
  have := fontaineMap_inf_eq_theta (R := ℂ_[p]) a
  rw [Per.inf] at this
  exact this.trans (UniformSpace.Completion.ext' (isHom_scalarMap p ℂ_[p]).cont continuous_id cp_coe_eq_algebraMap _)

theorem norm_ϑ (z : BoundedDigitWittVectors p) : ‖ϑ z‖ ≤ ‖Ann.wb ℂ_[p] (.pure 0) z‖ := (norm_fontaineMap_le _).trans_eq (congrArg _ (Per.res_of _ _))

theorem exists_untilt {c : ℂ_[p]} (h : ‖c‖ ≤ 1) : ∃ y : Fl p, (y.untilt : ℂ_[p]) = c :=
  (untilt_surj (⟨c, (mem_padicComplexInt_iff_norm_le_one₃ _).2 h⟩ : PadicComplexIntegers₃ p)).imp fun _ => congrArg Subtype.val
theorem exists_theta {c : ℂ_[p]} (h : ‖c‖ ≤ 1) : ∃ y : Fl p, (θ p (tm y) : ℂ_[p]) = c :=
  (exists_untilt h).imp fun y e => (congrArg Subtype.val (WittVector.fontaineTheta_teichmuller y)).trans e

theorem ϑ_surj : Function.Surjective (ϑ (p := p)) := fun c => by
  obtain h | h := le_or_gt ‖c‖ 1
  · obtain ⟨y, rfl⟩ := exists_theta h; exact ⟨_, ϑ_inf _⟩
  obtain ⟨y, e⟩ := exists_theta (c := c⁻¹) (by rw [norm_inv]; exact inv_le_one_of_one_le₀ h.le)
  have t : BoundedDigitWittVectors.inf (tm y) = BoundedDigitWittVectors.tch (algebraMap _ _ y) := Subtype.ext (WittVector.map_teichmuller ..)
  obtain ⟨u, hu⟩ : IsUnit (BoundedDigitWittVectors.inf (tm y)) := t ▸ (Ne.isUnit fun z => by
    obtain rfl : y = 0 := by simpa using z
    obtain rfl : 0 = c := by simpa [tm] using e
    norm_num at h).map _
  exact ⟨↑u⁻¹, by rw [map_units_inv, hu, ϑ_inf, e, inv_inv]⟩

theorem ball_ext {C B : Type} [NormedField C] [Semiring B] (f g : C →+* B) (h : ∀ c, ‖c‖ ≤ 1 → f c = g c) (c) : f c = g c :=
  (le_total ‖c‖ 1).elim (h c) fun l => by simpa using eq_on_inv₀ f g (h c⁻¹ (by rw [norm_inv]; exact inv_le_one_of_one_le₀ l))

theorem exists_tensor (T : Qp p →+ Q) {C : ℝ} (C0 : 0 ≤ C) (n : ∀ a, ‖T a‖ ≤ C * ‖a‖) (S : Set (Qp p)) (hS : ∀ u : Unr p, u.1 ∈ S)
    (l : ∀ b ∈ S, ∀ a, T (b * a) = algebraMap _ R b • T a) : ∃ Y : Ann p R (.pure 0) →ₗ[R] Q, (∀ x, ‖Y x‖ ≤ C * ‖x‖) ∧
      ∀ z (b : Qp p), ϑ z = b → Y (Ann.wb R _ z) = T b ∧ (b ∈ S → ∀ x, Y (Ann.wb R _ z * x) = algebraMap _ R b • Y x) := by
  obtain ⟨U, cU, eU⟩ : ∃ U : ℂ_[p] →+ Q, Continuous U ∧ ∀ a : Qp p, U a = T a :=
    ⟨_, T.continuous_extension (AddMonoidHomClass.continuous_of_bound T C n), T.extension_coe _⟩
  have nU : ∀ c, ‖U c‖ ≤ C * ‖c‖ := fun c => c.induction_on (isClosed_le (by fun_prop) (by fun_prop)) fun a => by
    rw [eU, UniformSpace.Completion.norm_coe]; exact n a
  have lU : ∀ b ∈ S, ∀ c, U (b * c) = algebraMap _ R b • U c := fun b m c => c.induction_on (isClosed_eq (by fun_prop) (by fun_prop)) fun a => by
    rw [← UniformSpace.Completion.coe_mul, eU, eU, l b m]
  obtain ⟨P, eP⟩ : ∃ P : Pre p R →+ Q, ∀ (r : R) z, P (Pre.inl p r * Pre.inr R z) = r • U (ϑ z) :=
    ⟨TensorProduct.liftAddHom (R := ℤ) ((smulAddHom R Q).compl₂ (U.comp ϑ.toAddMonoidHom)) fun k r z => by
      rw [map_zsmul, map_zsmul]; rfl, fun r z => by
        have : Pre.inl p r * Pre.inr R z = TensorProduct.tmul ℤ (r * 1) (1 * z) := Algebra.TensorProduct.tmul_mul_tmul (R := ℤ) r 1 1 z
        rw [mul_one, one_mul] at this; exact (congrArg _ this).trans (TensorProduct.liftAddHom_tmul ..)⟩
  have P1 : ∀ (r : R) (u : Pre p R), P (Pre.inl p r * u) = r • P u := fun r u => by
    induction u using Pre.ind with
    | mon x y a => rw [Pre.mon, ← mul_assoc, ← map_mul, eP, eP, mul_smul]
    | add u v a b => simp [mul_add, a, b]
  have P2 : ∀ z, ∀ b ∈ S, ϑ z = b → ∀ u, P (Pre.inr R z * u) = algebraMap _ R b • P u := fun z b m e u => by
    induction u using Pre.ind with
    | mon x y a => rw [Pre.mon, mul_left_comm, ← map_mul, eP, eP, map_mul, e, lU b m, smul_comm]
    | add u v a b => simp [mul_add, a, b]
  have B : ∀ M > 0, ∀ u, Pre.IsSumOfBoundedTerms (.pure 0) M u → ‖P u‖ ≤ C * M := fun M M0 u h => by
    induction h with
    | @rel z h =>
      have : ∀ u, P (z * u) = 0 := by
        induction h using Submodule.span_induction with
        | mem z h => obtain ⟨v, a, h, rfl⟩ := h; intro u; rw [sub_mul, map_sub, P1, P2 _ _ (hS v) ((ϑ_inf a).trans h.theta)]; exact sub_self _
        | zero => simp
        | add _ _ _ _ a b => simp [add_mul, a, b]
        | smul r _ _ a => intro u; rw [smul_eq_mul, mul_comm r, mul_assoc, a]
      rw [← mul_one z, this, norm_zero]; positivity
    | mon x y a h =>
      rw [Pre.mon, eP]; grw [norm_smul_le, nU, norm_ϑ, map_mul, norm_mul_le, Ann.norm_inf_le, Ann.wb_teichmuller, Ann.norm_teichmuller_le_gw, ← (mul_gaussWeight_le_iff (norm_nonneg _)).2 h]
      exact le_of_eq (by ring)
    | add _ _ a b => rw [map_add]; exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le a b)
  replace B : ∀ u, ‖P u‖ ≤ C * Pre.size (.pure 0) u := fun u => ge_of_tendsto (x := 𝓝[>] Pre.size (.pure 0) u)
    ((tendsto_id.mono_left nhdsWithin_le_nhds).const_mul C)
    (eventually_nhdsWithin_of_forall fun M h => B M ((Pre.size_nonneg ..).trans_lt h) u (Pre.le_of_size_lt h))
  obtain ⟨Y, e, c⟩ := Ann.exists_addLift P B
  have D := Ann.dense p R (.pure 0)
  have L : ∀ v (r : R), (∀ u, P (v * u) = r • P u) → ∀ x, Y (Ann.of _ v * x) = r • Y x := fun v r h x =>
    D.induction_on x (isClosed_eq (by fun_prop) (by fun_prop)) fun u => by rw [← map_mul, e, e, h]
  exact ⟨⟨Y.toAddHom, fun r => L _ r (P1 r)⟩, fun x => show ‖Y x‖ ≤ C * ‖x‖ from
    D.induction_on x (isClosed_le (by fun_prop) (by fun_prop)) fun u => by rw [e, Ann.norm_of]; exact B u,
    fun z b h => ⟨(e _).trans (by simpa only [map_one, one_mul, one_smul, h, eU] using eP 1 z), fun m => L _ _ (P2 z b m h)⟩⟩

theorem exists_fib (κ : G →ₜ* Weil p) (emb : IsOpenEmbedding κ) (d0 : ∀ g, deg (κ g) = 0) (μ : Ann p R (.pure 0) →ₐ[R] Q) (le : ∀ x, ‖μ x‖ ≤ ‖x‖)
    (ge : ∀ q, ∀ M > ‖q‖, ∃ x, μ x = q ∧ ‖x‖ ≤ M) {ϖ : Qp p} {A : Ainf p} (hA : (θ p A : ℂ_[p]) = ϖ) (fix : ∀ g, gal (κ g) ϖ = ϖ)
    (ker : ∀ x, μ x = 0 → algebraMap R _ (algebraMap _ R ϖ) - Ann.wb R _ (BoundedDigitWittVectors.inf A) ∣ x ∧ ∀ g, μ (Ann.ia (κ g) x) = 0)
    (S : Set (Qp p)) (S0 : 0 ∈ S) (key : ∀ a ∈ S, ‖a‖ ≤ 1 ∧ ∀ A, (θ p A : ℂ_[p]) = a → μ (Ann.wb R _ (BoundedDigitWittVectors.inf A)) = algebraMap R _ (algebraMap _ R a))
    (gen : ∀ s, Inert s → (∀ a ∈ S, s a = a) → ∃ g, gal (κ g) = s) :
    ∃ F : Fib p R G Q, F.κ = κ ∧ (∀ g x, F.ρ g (μ x) = μ (Ann.ia (κ g) x)) ∧ ∀ x, F.ev (μ (Per.res _ x)) = fontaineMap x := by
  have sur : Function.Surjective μ := fun q => (ge q _ (lt_add_one _)).imp fun _ => And.left
  have cμ := AddMonoidHomClass.continuous_of_bound μ 1 (by simpa using le)
  have bd : ∀ (f : Q → ℝ), ∀ C ≥ 0, (∀ x, f (μ x) ≤ C * ‖x‖) → ∀ q, f q ≤ C * ‖q‖ := fun f C C0 h q => ge_of_tendsto (x := 𝓝[>] ‖q‖)
    ((tendsto_id.mono_left nhdsWithin_le_nhds).const_mul C) (eventually_nhdsWithin_of_forall fun M l => by
      obtain ⟨x, rfl, k⟩ := ge q M l; exact (h x).trans (mul_le_mul_of_nonneg_left k C0))
  have lift : ∀ {B : Type} [NormedCommRing B] [Algebra R B] (f : Ann p R (.pure 0) →ₐ[R] B), (∀ x, ‖f x‖ ≤ ‖x‖) → (∀ x, μ x = 0 → f x = 0) →
      ∃ g : Q →A[R] B, (∀ x, g (μ x) = f x) ∧ ∀ q, ‖g q‖ ≤ ‖q‖ := fun {B} _ _ f n k => by
    obtain ⟨g, e⟩ : ∃ g : Q →ₐ[R] B, ∀ x, g (μ x) = f x := ⟨_, μ.liftOfSurjective_apply sur f k⟩
    have := bd (‖g ·‖) 1 zero_le_one (by simpa [e] using n)
    exact ⟨⟨g, AddMonoidHomClass.continuous_of_bound g 1 this⟩, e, by simpa using this⟩
  choose ρ eρ nρ using fun g => lift (μ.comp (Ann.ia (κ g))) (fun x => (le _).trans (Ann.norm_annulusAction_le ..)) fun x h => (ker x h).2 g
  simp only [AlgHom.comp_apply] at eρ
  obtain ⟨ev, ee⟩ : ∃ ev : Q →A[R] R, ∀ x, ev (μ (Per.res _ x)) = fontaineMap x := by
    obtain ⟨f, e, c, n⟩ := Ann.exists_lift (J := .pure 0) (fontaineHom.toRingHom.comp (Per.of (p := p) (R := R))) 1 fun u =>
      (norm_fontaineMap_le (Per.of u)).trans (by simp [Ann.norm_of])
    have E : ∀ x, f (Per.res _ x) = fontaineMap x := fun x => Per.dense.induction_on x (isClosed_eq (by fun_prop) (by fun_prop)) fun u => by rw [Per.res_of, e]; rfl
    have a : ∀ r, f (algebraMap R _ r) = r := fun r => by rw [← (Per.res _).commutes, E]; exact fontaineHom.commutes r
    refine (lift ⟨f, a⟩ (by simpa using n) fun x h => ?_).imp fun g h x => (h.1 _).trans (E x)
    have := map_dvd f (ker x h).1
    rwa [map_sub, a, ← Per.res_inf, E, fontaineMap_inf_eq_theta, hA, cp_coe_eq_algebraMap, sub_self, zero_dvd_iff] at this
  obtain ⟨J, eJ⟩ : ∃ J : ℂ_[p] →+* Q, ∀ z, J (ϑ z) = μ (Ann.wb R _ z) := ⟨_, ϑ.liftOfSurjective_comp_apply ϑ_surj ⟨μ.toRingHom.comp (Ann.wb R _), fun z h => by
    obtain ⟨y, a, rfl⟩ := BoundedDigitWittVectors.exists_eq z
    obtain rfl | y0 := eq_or_ne y 0
    · simp
    rw [RingHom.mem_ker, map_mul, ((y0.isUnit.map BoundedDigitWittVectors.tch).map ϑ).mul_right_eq_zero, ϑ_inf] at h
    simp [-NonemptyInterval.pure_zero, (key 0 S0).2 a h]⟩⟩
  let j := J.comp (algebraMap (Qp p) _)
  let c := (algebraMap R Q).comp (algebraMap (Qp p) R)
  have ej : ∀ {A} {a : Qp p}, (θ p A : ℂ_[p]) = a → j a = μ (Ann.wb R _ (BoundedDigitWittVectors.inf A)) := fun h => by rw [← eJ, ϑ_inf, h]; rfl
  have th := fun (a : Qp p) (h : ‖a‖ ≤ 1) => exists_theta (p := p) (c := a) (by rwa [UniformSpace.Completion.norm_coe])
  have ju : ∀ u : Unr p, j u = c u := fun u => by rw [ej (lifts u).theta, Ann.wb_inf_lift, μ.commutes]; rfl
  have const : ∀ a, (∀ g, gal (κ g) a = a) → j a = c a := fun a h => by
    have : a ∈ IntermediateField.adjoin ℚ_[p] (S ∪ digits p) := (InfiniteGalois.fixedField_fixingSubgroup _).le fun s => by
      obtain ⟨g, e⟩ := gen s (fun t m => s.2 ⟨t, IntermediateField.subset_adjoin _ _ (.inr m)⟩) fun t m => s.2 ⟨t, IntermediateField.subset_adjoin _ _ (.inl m)⟩
      exact congr($e a).symm.trans (h g)
    refine (Subfield.closure_le (t := j.eqLocusField c)).2 ?_ this
    rintro b (⟨q, rfl⟩ | m | m)
    · exact ball_ext (j.comp (algebraMap ℚ_[p] _)) (c.comp (algebraMap _ _)) (fun q l => ju ⟨_, Subalgebra.algebraMap_mem (R := ℤ_[p]) _ ⟨q, l⟩⟩) q
    · obtain ⟨y, e⟩ := th b (key b m).1; exact (ej e).trans ((key b m).2 _ e)
    · exact ju ⟨b, Algebra.subset_adjoin m⟩
  have nJ : ∀ x, ‖J x‖ ≤ p * ‖x‖ := fun x => by
    obtain rfl | x0 := eq_or_ne x 0
    · simp
    obtain ⟨n, y, y1, l, rfl⟩ := exists_scale (p := p) x0
    obtain ⟨y, rfl⟩ := exists_theta y1
    refine le_trans ?_ l
    rw [map_mul, show J ((p : ℂ_[p]) ^ n) = j ((p : Qp p) ^ n) from congrArg J (by rw [map_zpow₀, map_natCast]), const _ (by simp), ← ϑ_inf, eJ,
      RingHom.comp_apply, ← Algebra.smul_def]
    grw [norm_smul_le, le, Ann.norm_inf_le, norm_algebraMap', norm_zpow, npQ, mul_one]
  have nj : ∀ a, ‖j a‖ ≤ p * ‖a‖ := fun a => UniformSpace.Completion.norm_coe a ▸ nJ a
  refine ⟨⟨κ, emb, d0, ρ, sur.forall.2 (by simp [eρ]), fun g h => sur.forall.2 fun x => by simp only [eρ, map_mul, Ann.annulusAction_mul (d0 g) (d0 h)],
    sur.forall.2 fun x => (cμ.comp (Ann.continuous_ia₂ d0 κ.continuous continuous_const)).congr fun g => (eρ g x).symm, nρ, j, nj,
    fun g => ball_ext ((ρ g).toRingHom.comp j) (j.comp (gal (κ g) : Qp p →+* Qp p)) fun a l => ?_, const, fun M cl h => sur.forall.2 fun x => ?_, ev,
    ball_ext (ev.toRingHom.comp j) _ fun a l => ?_, fun T C C0 n l => ?_⟩, rfl, eρ, ee⟩
  · obtain ⟨y, e⟩ := th a l
    change ρ g (j a) = j (gal (κ g) a)
    rw [ej e, eρ, Ann.annulusAction_eq_of_deg_zero (d0 g), Ann.act, Ann.mor_ofWitt, BoundedDigitWittVectors.act_inf]
    have : actInf (κ g) (tm y) = tm (σF (gal (κ g)) ((frobeniusEquiv (Fl p) p ^ deg (κ g) : RingAut _) y)) := WittVector.map_teichmuller ..
    have T : ∀ y : Fl p, θ p (tm y) = y.untilt := WittVector.fontaineTheta_teichmuller
    rw [T] at e
    exact (ej (by rw [this, d0, T, untilt_σF, ← σC_coe, ← e]; rfl)).symm
  · refine closure_minimal ((Submodule.span_le (p := M.comap μ.toLinearMap)).2 (Set.range_subset_iff.2 fun y => ?_)) (cl.preimage cμ) (Ann.dense_span x)
    change μ (Ann.wb R _ (BoundedDigitWittVectors.tch y.1)) ∈ M
    rw [← eJ]; exact UniformSpace.Completion.induction_on (p := (J · ∈ M)) _ (cl.preimage (AddMonoidHomClass.continuous_of_bound J _ nJ)) h
  · obtain ⟨y, e⟩ := th a l
    change ev (j a) = _
    rw [ej e, ← Per.res_inf, ee, fontaineMap_inf_eq_theta, e, cp_coe_eq_algebraMap]
  obtain ⟨Y, nY, eY⟩ := exists_tensor (R := R) (j.toAddMonoidHom.comp T) (C := p * C) (by positivity) (fun a => (nj _).trans (by grw [n, mul_assoc]))
    {b | ∀ g, gal (κ g) b = b} (fun u g => AlgHom.adjoin_le_equalizer ((gal (κ g)).toAlgHom.restrictScalars ℤ_[p]) (.id _ _) (inert_gal (d0 g)) u.2)
    fun b h a => show j _ = _ by rw [l b h, map_mul, const b h, Algebra.smul_def]; rfl
  obtain ⟨Z, e⟩ : ∃ Z : Q →ₗ[R] Q, ∀ x, Z (μ x) = Y x := ⟨(LinearMap.ker μ.toLinearMap).liftQ Y (fun x h => by
    obtain ⟨x, rfl⟩ := (ker x h).1
    rw [LinearMap.mem_ker, sub_mul, map_sub, (eY _ _ ((ϑ_inf A).trans hA)).2 fix, ← Algebra.smul_def, map_smul, sub_self]) ∘ₗ
      (μ.toLinearMap.quotKerEquivOfSurjective sur).symm.toLinearMap, fun x => by
        rw [LinearMap.comp_apply, LinearEquiv.coe_coe, ← μ.toLinearMap_apply, μ.toLinearMap.quotKerEquivOfSurjective_symm_apply sur x]; rfl⟩
  have b := bd (‖Z ·‖) (p * C) (by positivity) (by simpa only [e] using nY)
  refine ⟨Z.mkContinuous _ b, b, fun a => ?_⟩
  obtain ⟨z, h⟩ := ϑ_surj (a : ℂ_[p])
  change Z (J a) = _
  rw [← h, eJ, e]; exact (eY z a h).1

end ArtinSoluble.L.Blk.Sen
