import Gln.ArtinConjecture.SolubleLayers.AutomorphicForms.AutomorphicFamilies.SphericalSpectralMeasures.SeparatingWords
import Gln.ArtinConjecture.GaloisFields.HeckeAlgebras.HeckeWords.CommutingOperators
noncomputable section
namespace ArtinSoluble.X.Fr.SphericalSpectralMeasure
open NumberField MeasureTheory Filter ArtinGalois.Pair ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.AdelicMeasuresSpectralDensities
open scoped Classical
variable {k : Type} [Field k] [NumberField k] {r : ℕ} {Z : Fix k r} {Sg : Finset (RamanujanSelberg.Pl k)}
  {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
namespace Model
variable (M : Model Z Sg H) {v v' : RamanujanSelberg.Pl k}

theorem op_ext {A B : H →L[ℂ] H} (h : ∀ w, A (M.ι w) = B (M.ι w)) : A = B :=
  DFunLike.coe_injective (M.dense.equalizer A.continuous B.continuous (funext h))

def hk (hv : v ∉ Sg) (y : GL (Fin r) (v.adicCompletion k)) (w : V Z Sg) : V Z Sg := (M.T_ι v hv y w).choose
theorem sphericalHecke_val (hv : v ∉ Sg) (y) (w : V Z Sg) : (M.hk hv y w).1 = RamanujanSelberg.hecke v y w.1 := (M.T_ι v hv y w).choose_spec.1
theorem heckeOperator_embedding (hv : v ∉ Sg) (y) (w : V Z Sg) : M.T v y (M.ι w) = M.ι (M.hk hv y w) := (M.T_ι v hv y w).choose_spec.2

theorem T_comm (hv : v ∉ Sg) (hv' : v' ∉ Sg) (y y') : Commute (M.T v y) (M.T v' y') := M.op_ext fun w => by
  show M.T v y (M.T v' y' _) = M.T v' y' (M.T v y _)
  simp only [M.heckeOperator_embedding hv, M.heckeOperator_embedding hv']
  refine congrArg _ (Subtype.ext ?_)
  simp only [sphericalHecke_val]
  exact ArtinGaloisProofs.HeckeCommutativity.comm _ _ _ _ _ (w.2.2.2.1 v hv)

def N (v : RamanujanSelberg.Pl k) (y : GL (Fin r) (v.adicCompletion k)) : H →L[ℂ] H := (deg v y : ℂ)⁻¹ • M.T v y

theorem normalizedHecke_embedding (hv : v ∉ Sg) (y) (w : V Z Sg) : M.N v y (M.ι w) = M.ι ((deg v y : ℂ)⁻¹ • M.hk hv y w) := by
  rw [M.ι.map_smul, ← heckeOperator_embedding]; rfl
theorem smul_N (y) : (deg v y : ℂ) • M.N v y = M.T v y := smul_inv_smul₀ (Nat.cast_ne_zero.2 (deg_ne v y)) _

theorem N_congr (hv : v ∉ Sg) {y y' : GL (Fin r) (v.adicCompletion k)} (h : (y : _ ⧸ RamanujanSelberg.KO v r) = y') :
    M.N v y = M.N v y' := M.op_ext fun w => by
  have e : M.hk hv y w = M.hk hv y' w := Subtype.ext (by rw [sphericalHecke_val, sphericalHecke_val]; unfold RamanujanSelberg.hecke; rw [h])
  rw [M.normalizedHecke_embedding hv, M.normalizedHecke_embedding hv, e, deg, deg, h]

theorem N_one (hv : v ∉ Sg) : M.N v 1 = 1 := M.op_ext fun w => by
  obtain ⟨J, hJ⟩ := exists_reps (n := r) v 1
  have e : M.hk hv 1 w = (deg (r := r) v 1 : ℂ) • w := Subtype.ext <| funext fun a => by
    rw [sphericalHecke_val, ArtinGaloisProofs.a12_satake.hecke_J (w.2.2.2.1 v hv) (one_mem _) (one_mem _) (by simp) hJ,
      Finset.sum_congr rfl (g := fun _ => w.1 a), Finset.sum_const, card_reps v hJ, nsmul_eq_mul]
    · rfl
    · intro x hx
      obtain ⟨b, hb, c, hc, rfl⟩ := hJ.1 x hx
      exact w.2.2.2.1 v hv _ (mul_mem (mul_mem hb (one_mem _)) hc) a
  rw [M.normalizedHecke_embedding hv, e, inv_smul_smul₀ (Nat.cast_ne_zero.2 (deg_ne v _))]; rfl

theorem N_rel (hv : v ∉ Sg) (g) {h J} (hJ : DefiniteUnitaryGroup.IsReps (RamanujanSelberg.KO v r) h J) :
    ∑ x ∈ J, M.N v (g * x) = (deg v h : ℂ) • (M.N v g * M.N v h) := by
  rw [← mul_smul_comm, smul_N]
  refine M.op_ext fun w => ?_
  simp only [ContinuousLinearMap.sum_apply, ContinuousLinearMap.mul_apply, M.heckeOperator_embedding hv, M.normalizedHecke_embedding hv]
  rw [← map_sum]
  refine congrArg _ (Subtype.ext ?_)
  simp only [Submodule.coe_sum, Submodule.coe_smul, sphericalHecke_val]
  exact hecke_rel v (w.2.2.2.1 v hv) (by rw [← M.sphericalHecke_val hv]; exact (M.hk hv h w).2.2.2.1 v hv) hJ g

def WordOperator₃ (l : LocalElementWord k r) : H →L[ℂ] H := (l.map fun p => M.T p.1 p.2).prod

theorem wordOperator_embedding {l : LocalElementWord k r} (h : ∀ p ∈ l, p.1 ∉ Sg) (w : V Z Sg) :
    ∃ u : V Z Sg, u.1 = hkW l w.1 ∧ M.WordOperator₃ l (M.ι w) = M.ι u := by
  induction l with
  | nil => exact ⟨w, rfl, rfl⟩
  | cons p l ih =>
    rw [List.forall_mem_cons] at h
    obtain ⟨u, a, b⟩ := ih h.2
    exact ⟨M.hk h.1 p.2 u, by rw [sphericalHecke_val, a]; rfl, by rw [← heckeOperator_embedding, ← b]; rfl⟩

theorem inner_wordOperator {l l' : LocalElementWord k r} (h : ∀ p ∈ l ++ l', p.1 ∉ Sg) (w w' : V Z Sg) :
    ∫ g in Z.D, hkW l w.1 g * star (hkW l' w'.1 g) ∂Z.μ = inner ℂ (M.WordOperator₃ l' (M.ι w')) (M.WordOperator₃ l (M.ι w)) := by
  obtain ⟨u, a, b⟩ := M.wordOperator_embedding (List.forall_mem_append.1 h).1 w
  obtain ⟨u', a', b'⟩ := M.wordOperator_embedding (List.forall_mem_append.1 h).2 w'
  rw [b, b', M.inner_eq, a, a']

theorem enorm_ι (w : V Z Sg) : ‖M.ι w‖ₑ = eLpNorm w.1 2 (Z.μ.restrict Z.D) := by
  have e := M.inner_eq w w
  simp only [inner_self_eq_norm_sq_to_K, RCLike.star_def, RCLike.mul_conj, ← RCLike.ofReal_pow, integral_ofReal,
    RCLike.ofReal_inj] at e
  rw [w.2.2.2.2.eLpNorm_eq_integral_rpow_norm two_ne_zero ENNReal.ofNat_ne_top]
  simp only [ENNReal.toReal_ofNat, Real.rpow_two]
  rw [← e, ← Real.rpow_two, Real.rpow_rpow_inv (norm_nonneg _) two_ne_zero, ofReal_norm]

theorem Φ_word {C : Calc (Dat k) H} (hC : ∀ v ∉ Sg, ∀ y, C.Φ ((Box Sg r).indicator fun x => evX x v y⁻¹) = M.T v y)
    (hB : ∀ w, ∀ᵐ x ∂C.μ w, x ∈ Box Sg r) {l : LocalElementWord k r} (h : ∀ p ∈ l, p.1 ∉ Sg) :
    C.Φ ((Box Sg r).indicator (evW l)) = M.WordOperator₃ l := by
  induction l with
  | nil =>
    exact (C.congr (boundedMeasurable_box_indicator (continuousOn_eigenvalueWord h)) (bm_const_fun 1) fun w => (hB w).mono fun x hx =>
      Set.indicator_of_mem hx _).trans C.Φ_one
  | cons p l ih =>
    rw [List.forall_mem_cons] at h
    show _ = M.T p.1 p.2 * M.WordOperator₃ l
    rw [← ih h.2, ← hC _ h.1, ← C.Φ_mul (boundedMeasurable_box_indicator (continuousOn_eigenvalueAt h.1 _)) (boundedMeasurable_box_indicator (continuousOn_eigenvalueWord h.2))]
    exact congrArg _ (Set.indicator_mul _ (fun x => evX x p.1 p.2⁻¹) (evW l))

theorem moment {C : Calc (Dat k) H} (hC : ∀ v ∉ Sg, ∀ y, C.Φ ((Box Sg r).indicator fun x => evX x v y⁻¹) = M.T v y)
    (hB : ∀ w, ∀ᵐ x ∂C.μ w, x ∈ Box Sg r) {w w' : V Z Sg} {ν : Measure (Dat k)} {d : Dat k → ℂ}
    (hν : ∀ᵐ x ∂ν, x ∈ Box Sg r) (e : ∀ m, IsBoundedMeasurable₃ m → ∫ x, m x * d x ∂ν = inner ℂ (M.ι w') (C.Φ m (M.ι w)))
    (l l' : LocalElementWord k r) (h : ∀ p ∈ l ++ l', p.1 ∉ Sg) :
    ∫ x, evW l x * star (evW l' x) * d x ∂ν = ∫ g in Z.D, hkW l w.1 g * star (hkW l' w'.1 g) ∂Z.μ := by
  obtain ⟨a, a'⟩ := List.forall_mem_append.1 h
  have b := boundedMeasurable_box_indicator (continuousOn_eigenvalueWord a)
  have b' := boundedMeasurable_box_indicator (continuousOn_eigenvalueWord a')
  have := e _ (boundedMeasurable_mul (boundedMeasurable_star b') b)
  rw [C.Φ_mul (boundedMeasurable_star b') b, C.Φ_star b', M.Φ_word hC hB a, M.Φ_word hC hB a'] at this
  rw [M.inner_wordOperator h, ← ContinuousLinearMap.adjoint_inner_right]
  refine (integral_congr_ae (hν.mono fun x hx => ?_)).trans this
  simp only [Pi.mul_apply, Pi.star_apply, Set.indicator_of_mem hx]; ring

theorem exists_mixedSpectralMeasure {C : Calc (Dat k) H} (hC : ∀ v ∉ Sg, ∀ y, C.Φ ((Box Sg r).indicator fun x => evX x v y⁻¹) = M.T v y)
    (hB : ∀ w, ∀ᵐ x ∂C.μ w, x ∈ Box Sg r) (w w' : V Z Sg) : ∃ ν d, Z.IsMixedSpectralMeasure Sg w.1 w'.1 ν d ∧
    ν Set.univ ≤ ‖M.ι w‖ₑ * ‖M.ι w'‖ₑ ∧ ∀ m, IsBoundedMeasurable₃ m → ∫ x, m x * d x ∂ν = inner ℂ (M.ι w') (C.Φ m (M.ι w)) := by
  obtain ⟨ν, d, ac, le, md, bd, e⟩ := C.exists_density (M.ι w) (M.ι w')
  have hν : ∀ᵐ x ∂ν, x ∈ Box Sg r := ac.ae_le (hB _)
  exact ⟨ν, d, ⟨⟨le.trans_lt (ENNReal.mul_lt_top enorm_lt_top enorm_lt_top)⟩, md, bd, hν, M.moment hC hB hν e⟩, le, e⟩

variable [NeZero r]

include M in
theorem ae_mem_box_of_isSp (w : V Z Sg) {ν : Measure (Dat k)} (h : Z.IsSphericalSpectralMeasure Sg w.1 ν) : ∀ᵐ x ∂ν, x ∈ Box Sg r := by
  have := h.1
  have := countable_quot (k := k) (r := r)
  have key : ∀ v ∉ Sg, ∀ g : GL (Fin r) (v.adicCompletion k), ∀ᵐ x ∂ν, ‖evX x v g‖ ^ 2 ≤ (deg v g : ℝ) ^ 2 := by
    intro v hv g
    refine ae_le_of_moments (B := ‖M.ι w‖ ^ 2) (fun _ => sq_nonneg _) (sq_nonneg _) fun n => ?_
    obtain ⟨l, hl, e, b⟩ : ∃ l : LocalElementWord k r, (∀ p ∈ l, p.1 ∉ Sg) ∧ (∀ x, evW l x = evX x v g ^ n) ∧
        ‖M.WordOperator₃ l (M.ι w)‖ ≤ (deg v g : ℝ) ^ n * ‖M.ι w‖ := by
      induction n with
      | zero => exact ⟨[], by simp, by simp [evW], by simp [WordOperator₃]⟩
      | succ n ih =>
        obtain ⟨l, hl, e, b⟩ := ih
        refine ⟨⟨v, g⁻¹⟩ :: l, List.forall_mem_cons.2 ⟨hv, hl⟩, fun x => by rw [pow_succ', ← e]; simp [evW], ?_⟩
        rw [pow_succ', mul_assoc]
        exact (M.T v g⁻¹).le_of_opNorm_le_of_le (by rw [← deg_inv]; exact M.norm_le v hv _) b
    have hl' := List.forall_mem_append.2 ⟨hl, hl⟩
    obtain ⟨i, j⟩ := h.2.2 l l hl'
    rw [M.inner_wordOperator hl'] at j
    simp only [inner_self_eq_norm_sq_to_K, RCLike.star_def, RCLike.mul_conj, ← RCLike.ofReal_pow, integral_ofReal,
      RCLike.ofReal_inj] at i j
    have e' : ∀ x, (‖evX x v g‖ ^ 2) ^ n = ‖evW l x‖ ^ 2 := fun x => by rw [e, norm_pow]; ring
    simp only [e', j]
    exact ⟨by simpa only [RCLike.ofReal_re] using i.re, (pow_le_pow_left₀ (norm_nonneg _) b 2).trans_eq (by ring)⟩
  have all : ∀ᵐ x ∂ν, ∀ v ∉ Sg, ∀ q : _ ⧸ RamanujanSelberg.KO v r, ‖evX x v q.out‖ ^ 2 ≤ (deg v q.out : ℝ) ^ 2 :=
    ae_all_iff.2 fun v => ae_all_iff.2 fun hv => ae_all_iff.2 fun q => key v hv _
  filter_upwards [all, h.2.1] with x a b
  refine ⟨b.1, fun v hv => ?_⟩
  obtain ⟨t, t0, e⟩ := b.2 v hv
  refine ⟨t, satake_bound_of_heckeEigenvalue_le v t0 fun g => ?_, e⟩
  have := a v hv g
  rw [eigenvalueAt_out, deg_out, eigenvalueAt_eq_heckeEigenvalue v t0 e] at this
  exact le_of_sq_le_sq this (Nat.cast_nonneg _)

theorem exists_spec (hS : SpecThm) : ∃ (Y : Type) (_ : MeasurableSpace Y) (C : Calc Y H)
    (c : ∀ v ∉ Sg, GL (Fin r) (v.adicCompletion k) → bm Y), (∀ v hv g, C.hom (c v hv g) = M.T v g) ∧
    (∀ A : H →L[ℂ] H, (∀ v ∉ Sg, ∀ y, Commute A (M.T v y)) → ∀ G, IsBoundedMeasurable₃ G → Commute A (C.Φ G)) ∧
    ∀ w, ∀ᵐ y ∂C.μ w, ∃ x : Box Sg r, ∀ v hv g, evX x.1 v g⁻¹ = (c v hv g).1 y := by
  have := countable_quot (k := k) (r := r)
  let S : Set (H →L[ℂ] H) := {A | ∃ v ∉ Sg, ∃ y, M.N v y = A}
  have cS : S.Countable := (Set.countable_range fun p : Σ v : RamanujanSelberg.Pl k, _ ⧸ RamanujanSelberg.KO v r => M.N p.1 p.2.out).mono <| by
    rintro _ ⟨v, hv, y, rfl⟩
    exact ⟨⟨v, y⟩, M.N_congr hv (QuotientGroup.out_eq' _)⟩
  obtain ⟨Y, _, C, c, hc, le, com⟩ := exists_calc hS cS (by
    rintro _ ⟨v, hv, y, rfl⟩
    exact ⟨v, hv, y⁻¹, by rw [N, N, star_smul, M.star_T v hv, deg_inv, star_inv₀, star_natCast]⟩) (by
    rintro _ ⟨v, hv, y, rfl⟩ _ ⟨v', hv', y', rfl⟩
    exact ((M.T_comm hv hv' y y').smul_left _).smul_right _)
  obtain ⟨s, hs⟩ : ∃ s : ∀ v ∉ Sg, GL (Fin r) (v.adicCompletion k) → S, ∀ v hv g, (s v hv g).1 = M.N v g :=
    ⟨fun v hv g => ⟨_, v, hv, g, rfl⟩, fun _ _ _ => rfl⟩
  refine ⟨Y, _, C, fun v hv g => (deg v g : ℂ) • c (s v hv g), fun v hv g => by rw [map_smul, hc, hs, smul_N],
    fun A hA => com A ?_, fun w => ?_⟩
  · rintro _ ⟨v, hv, y, rfl⟩
    exact (hA v hv y).smul_right _
  have one : ∀ᵐ y ∂C.μ w, ∀ v hv, (c (s v hv 1)).1 y = 1 := ae_all_iff.2 fun v => ae_all_iff.2 fun hv => by
    have : C.hom (c (s v hv 1)) = C.Φ 1 := by rw [hc, hs, M.N_one hv, C.Φ_one]
    exact (C.eq_iff (c (s v hv 1)).2 (bm_const_fun 1) w).1 (DFunLike.congr_fun this w)
  filter_upwards [one, C.ae_rel cS c hc w] with y one rel
  have key : ∀ v hv, ∃ t : Fin r → Ann v r, ∀ g, sphericalHeckeEigenvalue₂ v (fun i => (t i).1) g⁻¹ = deg v g * (c (s v hv g)).1 y := by
    intro v hv
    obtain ⟨t, t0, e⟩ := exists_param v (ω := fun g => (c (s v hv g)).1 y) (one v hv) (fun g x hx => by
      have : s v hv (g * x) = s v hv g := Subtype.ext (by
        rw [hs, hs]; exact M.N_congr hv (QuotientGroup.mk_mul_of_mem _ hx))
      simp only [this]) fun g h J hJ => rel _ J (fun x => s v hv (g * x)) (s v hv g) (s v hv h) (deg v h) (by
        simp only [hs]; exact M.N_rel hv g hJ)
    have e' := fun g => (ArtinGaloisProofs.SphericalEigenvalueInverseRoots.sphericalEigenvalue_inv_inv v t0 g).trans (e g)
    refine ⟨fun i => ⟨(t i)⁻¹, satake_bound_of_heckeEigenvalue_le v (t := fun i => (t i)⁻¹) (fun i => inv_ne_zero (t0 i)) (fun g => ?_) i⟩, e'⟩
    obtain ⟨g, rfl⟩ := inv_surjective g
    rw [e', deg_inv]
    refine (norm_mul_le_of_le le_rfl (le _ y)).trans ?_
    rw [hs, ← norm_smul, smul_N]; exact M.norm_le v hv g
  choose t ht using key
  exact ⟨toBox r Sg fun v => t v.1 v.2, fun v hv g => (eigenvalueAt_toBox _ hv _).trans (ht v hv g)⟩

theorem calculus' (hS : SpecThm) : ∃ C : Calc (Dat k) H, (∀ w, ∀ᵐ x ∂C.μ w, x ∈ Box Sg r) ∧
    (∀ v ∉ Sg, ∀ y, C.Φ ((Box Sg r).indicator fun x => evX x v y⁻¹) = M.T v y) ∧
    ∀ A : H →L[ℂ] H, (∀ v ∉ Sg, ∀ y, Commute A (M.T v y)) → ∀ G, IsBoundedMeasurable₃ G → Commute A (C.Φ G) := by
  have := countable_quot (k := k) (r := r)
  obtain ⟨Y, _, C, c, hc, com, h⟩ := M.exists_spec hS
  let I := Σ v : {v // v ∉ Sg}, _ ⧸ RamanujanSelberg.KO v.1 r
  let e (x : Box Sg r) (i : I) : ℂ := evX x.1 i.1.1 i.2.out
  have ce : Continuous e := continuous_pi fun i => (continuousOn_eigenvalueAt i.1.2 i.2.out).restrict
  have me : MeasurableEmbedding e := (ce.isClosedEmbedding fun x y h => Subtype.ext <| box_ext x.2 y.2 fun v hv g => by
    rw [← eigenvalueAt_out, ← eigenvalueAt_out y.1]; exact congrFun h ⟨⟨v, hv⟩, g⟩).measurableEmbedding
  obtain ⟨ρ, mρ, hρ⟩ := me.exists_measurable_extend measurable_subtype_coe fun _ => ⟨0⟩
  obtain ⟨π, mπ, hπ⟩ : ∃ π : Y → Dat k, Measurable π ∧
      ∀ w, ∀ᵐ y ∂C.μ w, π y ∈ Box Sg r ∧ ∀ v hv g, evX (π y) v g⁻¹ = (c v hv g).1 y := by
    refine ⟨fun y => ρ fun i => (c i.1.1 i.1.2 i.2.out⁻¹).1 y,
      mρ.comp (measurable_pi_iff.2 fun i => (c i.1.1 i.1.2 i.2.out⁻¹).2.1), fun w => (h w).mono fun y ⟨x, hx⟩ => ?_⟩
    have : (ρ fun i => (c i.1.1 i.1.2 i.2.out⁻¹).1 y) = x.1 := by
      simp only [← hx, inv_inv]; exact congrFun hρ x
    simp only [this]; exact ⟨x.2, hx⟩
  refine ⟨C.map mπ, fun w => (ae_map_iff mπ.aemeasurable box_compact.isClosed.measurableSet).2 ((hπ w).mono fun _ h => h.1),
    fun v hv g => Eq.trans ?_ (hc v hv g), fun A hA G hG => com A hA _ (boundedMeasurable_comp mπ hG)⟩
  exact C.congr (boundedMeasurable_comp mπ (boundedMeasurable_box_indicator (continuousOn_eigenvalueAt hv _))) (c v hv g).2 fun w => (hπ w).mono fun y hy =>
    (Set.indicator_of_mem hy.1 _).trans (hy.2 v hv g)

end Model
end ArtinSoluble.X.Fr.SphericalSpectralMeasure
