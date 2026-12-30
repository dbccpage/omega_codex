import Gln.Functoriality.SmallRank.RepresentationTheory.UnitaryRepresentations.HilbertStatement
open Set Filter Topology MeasureTheory NormedSpace
open scoped Pointwise InnerProductSpace
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace LocalHarmonicAnalysis.IntertwinerWhittakerLemmas
open SymplecticTransfer
variable {G A : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G]
  [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] [NormedRing A] [NormedAlgebra ℝ A]
  [FiniteDimensional ℝ A]
  {L : LG G A} {B : Type} [NormedAddCommGroup B] [NormedSpace ℂ B] [CompleteSpace B]
  {μ : Measure G} [μ.IsHaarMeasure] [μ.IsMulRightInvariant] {ρ : G →* B →L[ℂ] B}
abbrev LieBasisIndex (L : LG G A) := Fin (Module.finrank ℝ L.g)
def bs (L : LG G A) : Module.Basis (LieBasisIndex L) ℝ L.g := Module.finBasis ℝ L.g
theorem wd_iff (h : Iso ρ) {Y x z} : IsWeakLieDerivative L μ ρ Y x z ↔ ∀ a (ha : L.Test a), opL μ h ha z = opL μ h (ha.dv 0 (-Y)) x :=
  Iff.rfl
variable (L μ) in
def SmoothVectorJets (h : Iso ρ) : Submodule ℂ (List (LieBasisIndex L) → B) where
  carrier := {f | ∀ i w, IsWeakLieDerivative L μ ρ (bs L i) (f w) (f (i :: w))}
  zero_mem' i w := (wd_iff h).2 fun a ha => by simp
  add_mem' p q i w := (wd_iff h).2 fun a ha => by
    simp only [Pi.add_apply, map_add, (wd_iff h).1 (p i w) a ha, (wd_iff h).1 (q i w) a ha]
  smul_mem' c f p i w := (wd_iff h).2 fun a ha => by simp only [Pi.smul_apply, map_smul, (wd_iff h).1 (p i w) a ha]
variable {h : Iso ρ}
instance : CompleteSpace (SmoothVectorJets L μ h) := IsClosed.completeSpace_coe (hs := by
  show IsClosed {f : List (LieBasisIndex L) → B | ∀ i w, IsWeakLieDerivative L μ ρ (bs L i) (f w) (f (i :: w))}
  simp only [wd_iff h, Set.ofPred_forall]
  exact isClosed_iInter fun i => isClosed_iInter fun w => isClosed_iInter fun a => isClosed_iInter fun ha =>
    isClosed_eq (by fun_prop) (by fun_prop))
def co (w : List (LieBasisIndex L)) : SmoothVectorJets L μ h →L[ℂ] B := (ContinuousLinearMap.proj w).comp (SmoothVectorJets L μ h).subtypeL
theorem co_apply (w) (f : SmoothVectorJets L μ h) : co w f = f.1 w := rfl
theorem V_ext {f f' : SmoothVectorJets L μ h} (e : co [] f = co [] f') : f = f' := Subtype.ext (funext fun w => by
  induction w with
  | nil => exact e
  | cons i w ih => exact IsWeakLieDerivative.uniq h (f.2 i w) (ih ▸ f'.2 i w))
theorem cont_V {X : Type} [TopologicalSpace X] {f : X → SmoothVectorJets L μ h} (e : ∀ w, Continuous fun x => co w (f x)) :
    Continuous f := continuous_induced_rng.2 (continuous_pi e)
def BasisDerivative (i : LieBasisIndex L) : SmoothVectorJets L μ h →L[ℂ] SmoothVectorJets L μ h where
  toFun f := ⟨fun w => f.1 (w ++ [i]), fun j w => f.2 j _⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  cont := cont_V fun w => (co (w ++ [i])).continuous
def LieDerivativeOperator (Y : L.g) : SmoothVectorJets L μ h →L[ℂ] SmoothVectorJets L μ h := ∑ i, ((bs L).repr Y i : ℂ) • BasisDerivative i
theorem isWeakLieDerivative_lieDerivativeOperator (Y) (f : SmoothVectorJets L μ h) : IsWeakLieDerivative L μ ρ Y (co [] f) (co [] (LieDerivativeOperator Y f)) := by
  have := IsWeakLieDerivative.sum h ((bs L).repr Y) fun i => f.2 i []
  rw [(bs L).sum_repr] at this
  simp only [LieDerivativeOperator, ContinuousLinearMap.sum_apply, map_sum, ContinuousLinearMap.smul_apply, map_smul]
  exact this
theorem coind {U : Set B} (hU : ∀ x ∈ U, ∀ Y, ∃ z ∈ U, IsWeakLieDerivative L μ ρ Y x z) {x} (hx : x ∈ U) :
    ∃ f : SmoothVectorJets L μ h, co [] f = x := by
  choose z z1 z2 using hU
  let F : List (LieBasisIndex L) → U := fun w => List.rec ⟨x, hx⟩ (fun i _ y => ⟨z y.1 y.2 (bs L i), z1 _ _ _⟩) w
  exact ⟨⟨fun w => (F w).1, fun i w => z2 _ (F w).2 _⟩, rfl⟩
theorem ex_pi (g) (f : SmoothVectorJets L μ h) : ∃ f' : SmoothVectorJets L μ h, co [] f' = ρ g (co [] f) :=
  coind (U := range fun f : SmoothVectorJets L μ h => ρ g (co [] f))
    (by rintro _ ⟨f, rfl⟩ Y; exact ⟨_, ⟨_, rfl⟩, (isWeakLieDerivative_lieDerivativeOperator _ f).act⟩) ⟨f, rfl⟩
variable (L μ h) in
def piV : Representation ℂ G (SmoothVectorJets L μ h) where
  toFun g :=
    { toFun := fun f => (ex_pi g f).choose
      map_add' := fun a b => V_ext ((ex_pi g _).choose_spec.trans (by simp only [map_add, (ex_pi g _).choose_spec]))
      map_smul' := fun c a => V_ext ((ex_pi g _).choose_spec.trans (by simp only [map_smul, (ex_pi g _).choose_spec, RingHom.id_apply])) }
  map_one' := LinearMap.ext fun f => V_ext ((ex_pi 1 f).choose_spec.trans (by simp))
  map_mul' a b := LinearMap.ext fun f => V_ext ((ex_pi _ f).choose_spec.trans (by
    rw [rmul, ← (ex_pi b f).choose_spec]; exact (ex_pi a _).choose_spec.symm))
theorem co_pi (g) (f : SmoothVectorJets L μ h) : co [] (piV L μ h g f) = ρ g (co [] f) := (ex_pi g f).choose_spec
theorem co_step (g) (f : SmoothVectorJets L μ h) (w i) : co (w ++ [i]) (piV L μ h g f) =
    ∑ j, ((bs L).repr (L.Ad g (bs L i)) j : ℂ) • co w (piV L μ h g (BasisDerivative j f)) := by
  have : BasisDerivative i (piV L μ h g f) = piV L μ h g (LieDerivativeOperator (L.Ad g (bs L i)) f) := V_ext (IsWeakLieDerivative.uniq h ((piV L μ h g f).2 i []) (by
    rw [co_pi, ← co_apply, co_pi]; exact (isWeakLieDerivative_lieDerivativeOperator _ f).act))
  refine (congrArg (co w) this).trans ?_
  simp [LieDerivativeOperator]
theorem pi_cont : Continuous fun p : G × SmoothVectorJets L μ h => piV L μ h p.1 p.2 := cont_V fun w => by
  induction w using List.reverseRecOn with
  | nil => simp only [co_pi]; exact h.jc.comp (continuous_fst.prodMk ((co []).continuous.comp continuous_snd))
  | append_singleton w i ih =>
    simp only [co_step]
    refine continuous_finsetSum _ fun j _ => Continuous.smul (Complex.continuous_ofReal.comp ?_)
      (ih.comp (continuous_fst.prodMk ((BasisDerivative j).continuous.comp continuous_snd)))
    exact ((bs L).coord j).continuous_of_finiteDimensional.comp ((((L.emb.continuous.comp continuous_fst.inv).mul
      continuous_const).mul (L.emb.continuous.comp continuous_fst)).subtype_mk _)
theorem continuous_finset_sum_fun {X I : Type} [TopologicalSpace X] (s : Finset I) {f : I → X → ℝ} (hf : ∀ i, Continuous (f i)) :
    Continuous (∑ i ∈ s, f i) := by
  have := continuous_finsetSum s fun i _ => hf i
  rwa [← Finset.sum_fn] at this
theorem coe_sum' {V I : Type} [AddCommGroup V] [Module ℂ V] (s : Finset I) (p : I → Seminorm ℂ V) :
    ⇑(∑ i ∈ s, p i) = ∑ i ∈ s, ⇑(p i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rfl
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, ← ih]; rfl
def pw (w : List (LieBasisIndex L)) : Seminorm ℂ (SmoothVectorJets L μ h) := (normSeminorm ℂ B).comp (co w).toLinearMap
theorem with_of {I : Type} {e : I → List (LieBasisIndex L)} (he : Function.Surjective e) :
    WithSeminorms fun i => (pw (e i) : Seminorm ℂ (SmoothVectorJets L μ h)) := by
  refine (SeminormFamily.withSeminorms_iff_nhds_eq_iInf _).2 ?_
  rw [he.iInf_comp fun w => comap (pw w : Seminorm ℂ (SmoothVectorJets L μ h)) (𝓝 0), nhds_subtype_eq_comap, nhds_pi, Filter.pi, comap_iInf]
  refine iInf_congr fun w => ?_
  rw [comap_comap, show (0 : SmoothVectorJets L μ h).1 w = 0 from rfl, ← comap_norm_nhds_zero, comap_comap]; rfl
theorem frechet : ∃ p : ℕ → Seminorm ℂ (SmoothVectorJets L μ h), WithSeminorms p :=
  let ⟨e, he⟩ := exists_surjective_nat (List (LieBasisIndex L)); ⟨_, with_of he⟩
theorem moderate {H : G → ℝ} (h1 : ∀ g, 1 ≤ H g) {C : ℝ} (h2 : ∀ g, ‖L.r g‖ ≤ C * H g ∧ ‖L.r g⁻¹‖ ≤ C * H g)
    (p : Seminorm ℂ (SmoothVectorJets L μ h)) (hp : Continuous p) : ∃ (q : Seminorm ℂ (SmoothVectorJets L μ h)) (N : ℕ), Continuous q ∧
    ∀ g x, p (piV L μ h g x) ≤ H g ^ N * q x := by
  obtain ⟨K, hK⟩ : ∃ K : NNReal, ∀ g i j, |(bs L).repr (L.Ad g (bs L i)) j| ≤ K * H g ^ 2 := by
    obtain ⟨K, hK⟩ := Finite.exists_le fun p : LieBasisIndex L × LieBasisIndex L =>
      ‖LinearMap.toContinuousLinearMap ((bs L).coord p.2)‖₊ * ‖(bs L p.1).1‖₊
    refine ⟨K * ‖C‖₊ ^ 2, fun g i j => ((LinearMap.toContinuousLinearMap ((bs L).coord j)).le_opNorm _).trans ?_⟩
    have a : ‖L.Ad g (bs L i)‖ ≤ (|C| * H g) * ‖(bs L i).1‖ * (|C| * H g) := by
      have p := (h1 g).trans' zero_le_one
      show ‖L.r g⁻¹ * (bs L i).1 * L.r g‖ ≤ _
      refine (norm_mul_le _ _).trans (mul_le_mul ((norm_mul_le _ _).trans ?_) ?_ (norm_nonneg _) (by positivity))
      · exact mul_le_mul_of_nonneg_right ((h2 g).2.trans (by gcongr; exact le_abs_self C)) (norm_nonneg _)
      · exact (h2 g).1.trans (by gcongr; exact le_abs_self C)
    have b : ‖LinearMap.toContinuousLinearMap ((bs L).coord j)‖ * ‖(bs L i).1‖ ≤ K := hK (i, j)
    refine (mul_le_mul_of_nonneg_left a (norm_nonneg _)).trans ?_
    push_cast
    rw [Real.norm_eq_abs]
    nlinarith [mul_le_mul_of_nonneg_right b (sq_nonneg (|C| * H g))]
  have key : ∀ w, ∃ (q : Seminorm ℂ (SmoothVectorJets L μ h)) (N : ℕ), Continuous q ∧ ∀ g x, pw w (piV L μ h g x) ≤ H g ^ N * q x :=
    fun w => by
    induction w using List.reverseRecOn with
    | nil => exact ⟨pw [], 0, (co []).continuous.norm, fun g x => by simp [pw, co_pi, h.1]⟩
    | append_singleton w i ih =>
      obtain ⟨q, N, q1, q2⟩ := ih
      refine ⟨K • ∑ j, q.comp (BasisDerivative j).toLinearMap, N + 2, ?_, fun g x => ?_⟩
      · simp only [Seminorm.coe_smul, coe_sum']
        exact (continuous_finset_sum_fun _ fun j => q1.comp (BasisDerivative j).continuous).const_smul K
      · show ‖co _ _‖ ≤ _
        rw [co_step, Seminorm.smul_apply, coe_sum', Finset.sum_apply, NNReal.smul_def, smul_eq_mul,
          Finset.mul_sum, Finset.mul_sum]
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
        rw [norm_smul, Complex.norm_real]
        refine (mul_le_mul (hK g i j) (q2 g _) (norm_nonneg _) (by positivity)).trans_eq ?_
        simp only [Seminorm.comp_apply]; ring_nf; rfl
  choose q N q1 q2 using key
  obtain ⟨s, c, -, hc⟩ := Seminorm.bound_of_continuous (with_of Function.surjective_id) p hp
  refine ⟨c • ∑ w ∈ s, q w, ∑ w ∈ s, N w, ?_, fun g x => (hc _).trans ?_⟩
  · simp only [Seminorm.coe_smul, coe_sum']
    exact (continuous_finset_sum_fun _ fun j => q1 j).const_smul c
  · rw [Seminorm.smul_apply, Seminorm.smul_apply, NNReal.smul_def, NNReal.smul_def, smul_eq_mul, smul_eq_mul, mul_left_comm]
    have p := (h1 g).trans' zero_le_one
    refine mul_le_mul_of_nonneg_left (Seminorm.finset_sup_apply_le (by positivity) fun w hw => (q2 w g x).trans ?_) c.2
    rw [coe_sum', Finset.sum_apply]
    exact mul_le_mul (pow_le_pow_right₀ (h1 g) (Finset.single_le_sum (fun _ _ => Nat.zero_le _) hw))
      (Finset.single_le_sum (f := fun w => q w x) (fun _ _ => apply_nonneg _ _) hw) (apply_nonneg _ _) (by positivity)
theorem mkV {X : Type} (F : X → SmoothVectorJets L μ h) (J : (X → B) → B)
    (hJ : ∀ (T : B →L[ℂ] B) w, T (J fun x => co w (F x)) = J fun x => T (co w (F x))) :
    ∃ I : SmoothVectorJets L μ h, ∀ w, co w I = J fun x => co w (F x) :=
  ⟨⟨fun w => J fun x => co w (F x), fun i w => (wd_iff h).2 fun a ha => by
    rw [hJ, hJ]; exact congrArg J (funext fun x => (wd_iff h).1 ((F x).2 i w) a ha)⟩, fun _ => rfl⟩
theorem isDer (Y) (f : SmoothVectorJets L μ h) :
    Tendsto (fun t : ℝ => ((t : ℂ)⁻¹) • (piV L μ h (L.ex Y t) f - f)) (𝓝[≠] 0) (𝓝 (LieDerivativeOperator Y f)) := by
  have c : ∀ w, Continuous fun s => co w (piV L μ h (L.ex Y s) (LieDerivativeOperator Y f)) := fun w =>
    (co w).continuous.comp (pi_cont.comp ((L.ex_cont Y).prodMk continuous_const))
  have k : ∀ t w, co w (piV L μ h (L.ex Y t) f - f) = ∫ s in (0 : ℝ)..t, co w (piV L μ h (L.ex Y s) (LieDerivativeOperator Y f)) := fun t => by
    obtain ⟨I, hI⟩ := mkV (fun s => piV L μ h (L.ex Y s) (LieDerivativeOperator Y f)) (fun φ => ∫ s in (0 : ℝ)..t, φ s) fun T w =>
      (T.intervalIntegral_comp_comm ((c w).intervalIntegrable _ _)).symm
    rw [show piV L μ h (L.ex Y t) f - f = I from V_ext (by
      rw [hI, map_sub, co_pi, ← (isWeakLieDerivative_lieDerivativeOperator Y f).integral_weakLieDerivative_eq_sub h t]; simp only [co_pi])]
    exact hI
  refine tendsto_subtype_rng.2 (tendsto_pi_nhds.2 fun w => ?_)
  have := hasDerivAt_iff_tendsto_slope_zero.1 (intervalIntegral.integral_hasDerivAt_right ((c w).intervalIntegrable 0 0)
    ((c w).stronglyMeasurableAtFilter _ _) (c w).continuousAt)
  rw [L.ex_zero, map_one] at this
  refine this.congr fun t => ?_
  rw [← co_apply, map_smul, k, zero_add, intervalIntegral.integral_same, sub_zero, ← Complex.ofReal_inv, Complex.coe_smul]
theorem comm_ex (z : SmoothVectorJets L μ h →L[ℂ] SmoothVectorJets L μ h) (Y) (hz : z * LieDerivativeOperator Y = LieDerivativeOperator Y * z) (t x) :
    z (piV L μ h (L.ex Y t) x) = piV L μ h (L.ex Y t) (z x) := by
  let f : ℝ → B := fun s => ρ (L.ex Y s)⁻¹ (co [] (z (piV L μ h (L.ex Y s) x)))
  have : ∀ s, HasDerivAt f 0 s := fun s => hasDerivAt_iff_tendsto_slope_zero.2 (by
    set y := piV L μ h (L.ex Y s) x
    have t1 := (((co []).continuous.comp z.continuous).tendsto _).comp (isDer Y y)
    have t2 := ((co []).continuous.tendsto _).comp (isDer Y (z y))
    have t3 : Tendsto (fun ε => (L.ex Y (s + ε))⁻¹) (𝓝[≠] 0) (𝓝 (L.ex Y (s + 0))⁻¹) :=
      (((L.ex_cont Y).comp (continuous_const.add continuous_id)).inv.tendsto 0).mono_left nhdsWithin_le_nhds
    have := (h.jc.tendsto _).comp (t3.prodMk_nhds (t1.sub t2))
    simp only [Function.comp, show z (LieDerivativeOperator Y y) = LieDerivativeOperator Y (z y) from DFunLike.congr_fun hz y, sub_self, map_zero] at this
    refine this.congr fun ε => ?_
    have e : piV L μ h (L.ex Y (s + ε)) x = piV L μ h (L.ex Y ε) y := by rw [add_comm, L.ex_add, map_mul]; rfl
    have e2 : ρ (L.ex Y (s + ε))⁻¹ (ρ (L.ex Y ε) (co [] (z y))) = ρ (L.ex Y s)⁻¹ (co [] (z y)) := by
      rw [← rmul, add_comm, L.ex_add]; simp
    simp only [Function.comp, f, map_smul, map_sub, co_pi, e, e2, ← smul_sub, sub_sub_sub_cancel_right,
      ← Complex.ofReal_inv, Complex.coe_smul]
    rw [ContinuousLinearMap.map_smul_of_tower, map_sub, e2])
  have e := is_const_of_deriv_eq_zero (fun s => (this s).differentiableAt) (fun s => (this s).deriv) t 0
  simp only [f, L.ex_zero, inv_one, map_one, Module.End.one_apply, ContinuousLinearMap.one_apply] at e
  refine V_ext ?_
  rw [co_pi, ← e, ← rmul]; simp
end LocalHarmonicAnalysis.IntertwinerWhittakerLemmas
