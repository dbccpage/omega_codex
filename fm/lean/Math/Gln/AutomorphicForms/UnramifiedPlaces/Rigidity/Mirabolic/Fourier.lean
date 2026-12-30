import Gln.AutomorphicForms.UnramifiedPlaces.Rigidity.Assembly.Statements
import Gln.AutomorphicForms.UnramifiedPlaces.Rigidity.Mirabolic.FourierPart01
import Gln.AutomorphicForms.GeneralLinear.NumberFields.LFunctions.CircleMethodZetaIntegrals.BoundAtInfinity
import Gln.AutomorphicForms.GeneralLinear.NumberFields.LFunctions.CircleMethodZetaIntegrals.EulerProduct

open NumberField IsDedekindDomain Filter Topology Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal FourierTransform

noncomputable section
namespace UnramifiedPlaces.PotentialAutomorphy.CuspFormRigidity
open GeneralLinearForms GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions
open GeneralLinearForms.Arcs (Bump zInf archMatrixCharacterTwist htInf InClass)
open GeneralLinearForms.Arcs.BoundAtInfinity (tw form)
open Grand.Jacquet (RealMat realMat)
open Grand.Edge (power)
open Grand.Cusp (unitsOff IsForm)
open RamanujanBound.Cusp (compArch)
open RamanujanBound.Cusp.Spectrum (archGL)

namespace Four
open PeterssonSpectrum (ent)
variable {n : ℕ}

theorem ht_le (ξ : Matrix (Fin n) (Fin n) (Ad ℚ)) : htInf ξ ≤ n.factorial * (1 + ‖realMat ξ‖) ^ n := by
  have := Arcs.AdelicMatrixHeights.inf_le (E := ℚ) (b := n.factorial * (1 + ‖realMat ξ‖) ^ n) (F := fun w => Arcs.htAt (ξ.map (Arcs.AdelicMatrixHeights.evI w))) (G := 1)
    (fun _ => Arcs.AdelicMatrixHeights.htAt_nonneg _) fun w => Arcs.AdelicMatrixHeights.htAt_le fun A hA => by
      simpa using Arcs.AdelicMatrixHeights.det_le (A := ξ.map (Arcs.AdelicMatrixHeights.evI w) + A) (u := fun _ => 1 + ‖realMat ξ‖) (w := 1) fun i j => by
        rw [Pi.one_apply, mul_one, add_comm (1 : ℝ)]
        exact (norm_add_le _ _).trans (add_le_add ((Arcs.AdelicMatrixHeights.norm_evalInfinitePlace_le w _).trans (norm_le_pi_norm (realMat ξ) (i, j))) (hA i j))
  simpa [Arcs.AdelicMatrixHeights.htInf_eq] using this

theorem nrm_le [IsFiniteMeasure (slabMeasure n)] {f : Fn n} {E : ℝ} (h : ∀ g, ‖f g‖ ≤ E) : nrm f ≤ √((slabMeasure n).real Set.univ) * E := by
  have E0 : 0 ≤ E := (norm_nonneg _).trans (h 1)
  rw [← Real.sqrt_sq E0, ← Real.sqrt_mul measureReal_nonneg, mul_comm]
  refine Real.sqrt_le_sqrt ((Real.le_norm_self _).trans (norm_integral_le_of_norm_le_const (.of_forall fun g => ?_)))
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  exact pow_le_pow_left₀ (norm_nonneg _) (h g) 2

theorem moments (H : HilbertSpaceProperties n) {V : Fn n → Prop} {T T' : Fn n → Fn n} {K : ℝ} (hV : ∀ f, V f → Fa f ∧ V (T f) ∧ V (T' f))
    (adj : ∀ f f', Fa f → Fa f' → ip (T f) f' = ip f (T' f')) (hK : 0 ≤ K)
    (le : ∀ f E, V f → (∀ g, ‖f g‖ ≤ E) → ∀ g, ‖T' (T f) g‖ ≤ K * E) {φ : Fn n} (hφ : V φ) : nrm (T φ) ^ 2 ≤ K * nrm φ ^ 2 := by
  obtain ⟨e, he⟩ := H.emb
  have := H.fin
  have i1 {f f'} (a : V f) (b : V f') : ip f f' = inner ℂ (e f') (e f) := (he 0 f f' (hV f a).1 (hV f' b).1).2.2.1
  have i2 {f} (a : V f) : nrm f = ‖e f‖ := (he 0 f f (hV f a).1 (hV f a).1).2.2.2
  have cs {f f'} (a : V f) (b : V f') : ‖ip f f'‖ ≤ nrm f' * nrm f := by rw [i1 a b, i2 a, i2 b]; exact norm_inner_le_norm _ _
  have sy {f f'} (a : V f) (b : V f') : ‖ip f f'‖ = ‖ip f' f‖ := by rw [i1 a b, i1 b a, norm_inner_symm]
  have se {f} (a : V f) : nrm f ^ 2 = ‖ip f f‖ := by rw [i1 a a, i2 a, inner_self_eq_norm_sq_to_K]; simp
  have vT {f} (a : V f) : V (T f) := (hV f a).2.1
  have vP {f} (a : V f) : V (T' (T f)) := (hV _ (vT a)).2.2
  have ad {f f'} (a : V f) (b : V f') : ip (T f) (T f') = ip f (T' (T f')) := adj _ _ (hV f a).1 (hV _ (vT b)).1
  obtain ⟨E, hE⟩ := (hV φ hφ).1.bdd
  let u : ℕ → Fn n := fun k => Nat.rec φ (fun _ f => T' (T f)) k
  have hu (k) : V (u k) ∧ ∀ g, ‖u k g‖ ≤ E * K ^ k := by
    induction k with
    | zero => exact ⟨hφ, fun g => (hE g).trans_eq (by rw [pow_zero, mul_one])⟩
    | succ k ih => exact ⟨vP ih.1, fun g => (le _ _ ih.1 ih.2 g).trans_eq (by ring)⟩
  have n0 (f : Fn n) : 0 ≤ nrm f := Real.sqrt_nonneg _
  have c : nrm (T' (T φ)) ≤ K * nrm φ := convex (a := fun k => nrm (u k)) (C := √((slabMeasure n).real Set.univ) * E) (fun _ => n0 _) (fun k => by
    have a := (hu k).1
    show nrm (T' (T (u k))) ^ 2 ≤ nrm (T' (T (T' (T (u k))))) * nrm (u k)
    rw [se (vP a), ← ad (vP a) a, sy (vT (vP a)) (vT a), ad a (vP a)]
    exact cs a (vP (vP a))) hK fun k => (nrm_le (hu k).2).trans_eq (mul_assoc _ _ _).symm
  rw [se (vT hφ), ad hφ hφ, sq, ← mul_assoc]
  exact (cs hφ (vP hφ)).trans (mul_le_mul_of_nonneg_right c (n0 _))

theorem norm_wave (B : BumpFunctionData n) (ξ : Matrix (Fin n) (Fin n) (Ad ℚ)) {t t' : ℂ} (h : t.re = t'.re) (y) : ‖archMatrixCharacterTwist (tw B t) ξ y‖ = ‖tw B t' y‖ := by
  simp only [archMatrixCharacterTwist, Arcs.BoundAtInfinity.tw, norm_mul, Circle.norm_coe, mul_one, Complex.norm_exp, Complex.re_mul_ofReal, h]

variable (n) in
abbrev mu : Measure (G ℚ n) := Measure.haar.restrict ((unitsOff n ∅ : Subgroup (G ℚ n)) : Set (G ℚ n))
def jI : G ℚ n →* G ℚ n := archGL.comp compArch
def PI : G ℚ n →* Matrix (Fin n) (Fin n) (mixedEmbedding.mixedSpace ℚ) := (Units.coeHom _).comp compArch
def qI (w : ℂ) : G ℚ n →* ℂ := ⟨⟨fun x => power w (jI x), by rw [map_one, Grand.Jacquet.power_one]⟩,
  fun x y => (congrArg (power w) (jI.map_mul x y)).trans (Grand.Jacquet.power_mul w _ _)⟩

theorem dia_val {R : Type} [CommRing R] (z : Rˣ) : (blockScalarDiagonal n z : GL (Fin n) R).val = z.val • (1 : Matrix (Fin n) (Fin n) R) := by
  ext a b; simp [blockScalarDiagonal, diagonal_apply, one_apply]
theorem dia_comm {R : Type} [CommRing R] (z : Rˣ) (g : GL (Fin n) R) : Commute (blockScalarDiagonal n z) g := Units.ext (by simp [dia_val])
theorem mirabolic_lemma2 (x : ℝ) : RamanujanBound.Change.detPos (blockScalarDiagonal n (zr ℚ x) : G ℚ n) = -(n * x) := by
  have hl := GeneralLinearForms.Main.Top.adelic_analysis_logarithm_statement ℚ
  have d (g : G ℚ n) : RamanujanBound.Change.detPos g = -lnd g := by rw [RamanujanBound.Change.detPos, GaussianFoundations.Ideles.pos_mk, GaussianFoundations.Ideles.inorm_eq]; rfl
  have e : GeneralLinearGroup.det (blockScalarDiagonal n (zr ℚ x) : G ℚ n) = zr ℚ x ^ n := Units.ext (by
    rw [GeneralLinearGroup.val_det_apply, dia_val]; simp)
  have p (a : (Ad ℚ)ˣ) (j : ℕ) : ln (a ^ j) = j * ln a := by
    induction j with
    | zero => have := hl.mul 1 1; simp only [mul_one] at this; simp only [pow_zero, Nat.cast_zero, zero_mul]; linarith
    | succ j ih => rw [pow_succ, hl.mul, ih]; push_cast; ring
  rw [d, lnd, e, p, (hl.zr x).1]

theorem jI_mem (x : G ℚ n) : jI x ∈ unitsOff n ∅ := Grand.Cusp.mem_unitsOff.2 fun v _ => by
  rw [show RamanujanBound.Cusp.comp v (jI x) = 1 from RamanujanBound.Cusp.Spectrum.comp_archGL _]; exact one_mem _
theorem mirabolic_lemma1 (x : G ℚ n) : compArch (jI x) = compArch x := RamanujanBound.Cusp.Spectrum.compArch_archGL _

theorem dat : Dat (mu n) jI PI fun t => blockScalarDiagonal n (zr ℚ t) where
  cj := RamanujanBound.Cusp.Spectrum.continuous_archGL.comp RamanujanBound.Cusp.continuous_compArch
  cP := Units.continuous_val.comp RamanujanBound.Cusp.continuous_compArch
  jj x := congrArg archGL (mirabolic_lemma1 x)
  Pj x := congrArg Units.val (mirabolic_lemma1 x)
  jz t := RamanujanBound.Cusp.GA.ext (mirabolic_lemma1 _) fun v => (RamanujanBound.Cusp.Spectrum.comp_archGL _).trans (Units.ext (Matrix.ext fun i j => by
    have : GaussianFoundations.Ideles.ev v (zr ℚ t).val = 1 := ((GeneralLinearForms.Main.Top.adelic_analysis_logarithm_statement ℚ).zr t).2.2 v
    show _ = GaussianFoundations.Ideles.ev v ((blockScalarDiagonal n (zr ℚ t) : G ℚ n).val i j)
    rw [dia_val]
    by_cases e : i = j <;> simp [one_apply, e, this]))
  Pz t := Matrix.ext fun i j => by
    have : GaussianFoundations.Ideles.arch (zr ℚ t).val = _ := ((GeneralLinearForms.Main.Top.adelic_analysis_logarithm_statement ℚ).zr t).2.1
    show GaussianFoundations.Ideles.arch ((blockScalarDiagonal n (zr ℚ t) : G ℚ n).val i j) = _
    rw [dia_val]
    by_cases e : i = j <;> simp [one_apply, e, this, Algebra.algebraMap_eq_smul_one]
  inv a y := by
    have m := (Grand.Cusp.isOpen_unitsOff (n := n) (E := ℚ) (S := ∅)).measurableSet
    rw [← integral_indicator m, ← integral_indicator m, ← integral_mul_right_eq_self (Set.indicator _ a) (jI y)]
    congr 1; funext x
    simp only [Set.indicator_apply, SetLike.mem_coe, mul_mem_cancel_right (jI_mem y)]

theorem mirabolic_lemma4 (w : ℂ) {x : G ℚ n} (hx : x ∈ unitsOff n ∅) : qI w x = power w x := by
  have a := Arcs.BoundAtInfinity.tw_real (fun _ => 1) w hx
  have b := Arcs.BoundAtInfinity.tw_real (fun _ => 1) w (jI_mem x)
  rw [show realMat (jI x).1 = realMat x.1 from congrArg ent (dat.Pj x), a, one_mul, one_mul] at b
  exact b.symm

theorem wave_eq (β : BumpFunctionData n) (ξ : Matrix (Fin n) (Fin n) (Ad ℚ)) (s : ℂ) (f : Fn n) : zInf (archMatrixCharacterTwist β ξ) s f = fun g =>
    ∫ x, β (ent (PI x)) * (𝐞 (form n ℚ (ent (PI x)) (realMat ξ)) : ℂ) * qI (s + (n - 1) / 2) x * f (g * jI x) ∂mu n := by
  funext g
  refine setIntegral_congr_fun Grand.Cusp.isOpen_unitsOff.measurableSet fun x hx => ?_
  simp only [archMatrixCharacterTwist, Arcs.BoundAtInfinity.form_eq, mirabolic_lemma4 _ hx]
  rfl

theorem exists_mass (H : HilbertSpaceProperties n) : ∃ b : BumpFunctionData n, Bump b ∧ ∫ x, b (ent (PI x)) ∂mu n ≠ 0 := by
  obtain ⟨β, a, -, -, b⟩ := H.existsApproximateIdentity
  obtain ⟨i, hi⟩ := ((b 1 continuous_const 1).eventually_ne (one_ne_zero (α := ℂ))).exists
  refine ⟨β i, a i, ?_⟩
  have : ((1 : ℂ) - n) / 2 + (n - 1) / 2 = 0 := by ring
  simp only [sm, zInf, this, Grand.Jacquet.power_zero, Pi.one_apply, mul_one] at hi
  exact hi

end Four
open Four

theorem s_infty (Lc : St_local) (H : HilbertPeterssonConvolutionStatement) (Cl : St_class) : St_infty := by
  intro r hr B hB
  have H := H r hr
  obtain ⟨b, hb⟩ := Arcs.s_inf (E := ℚ) Arcs.s_euler r hr
  filter_upwards [hb B 1 hB] with A ⟨C, hC⟩
  obtain ⟨β₀, b₀, e₀, -⟩ := H.adjInf _ (Arcs.BoundAtInfinity.bump_tw hB (((1 / 2 - A : ℝ) : ℂ) - (1 - r) / 2))
  obtain ⟨L₀, hL⟩ := H.opInf β₀ b₀ |(((1 : ℂ) - r) / 2).re|
  refine ⟨|L₀| * (|C| * r.factorial ^ ⌈b - (1 / 2 - A)⌉₊), r * ⌈b - (1 / 2 - A)⌉₊, fun τ β g L T φ ξ s s' loc std hφ ne sph hs hs' him => ?_⟩
  have api := (Cl r hr).1 τ
  obtain ⟨c, hc⟩ : ∃ c, c = L s' * ∏ v ∈ T, g v (Arcs.placeNormNegPow v s') := ⟨_, rfl⟩
  rw [← hc]
  rcases (norm_nonneg c).eq_or_lt with z | z
  · rw [← z, zero_mul]; positivity
  have bw := Arcs.BoundAtInfinity.bump_archMatrixCharacter_of_bump (Arcs.BoundAtInfinity.bump_tw hB (s - (1 - r) / 2)) ξ
  obtain ⟨β', b', e', adj⟩ := H.adjInf _ bw
  have op := H.op _ _ _ (hL β' ((1 - r) / 2) b' (fun y => by
    by_cases y0 : β' y = 0
    · rw [y0, norm_zero]; exact norm_nonneg _
    obtain ⟨u, hu⟩ := b'.2.2 y (subset_tsupport _ y0)
    have : y = rm (archGL u : G ℚ r) := by
      show y = PeterssonSpectrum.ent (compArch (archGL u : G ℚ r)).val
      rw [RamanujanBound.Cusp.Spectrum.compArch_archGL, hu]; rfl
    rw [this, e', e₀, norm_conj, norm_conj]
    exact (norm_wave B ξ (by simp only [sub_re, hs, ofReal_re]) _).le) le_rfl)
  have ht : htInf ξ ^ (b - s'.re) ≤ r.factorial ^ ⌈b - (1 / 2 - A)⌉₊ * (1 + ‖realMat ξ‖) ^ (r * ⌈b - (1 / 2 - A)⌉₊) := by
    have h1 := Arcs.AdelicMatrixHeights.one_le_htInf ξ
    rw [hs', hs, pow_mul, ← mul_pow]
    refine (Real.rpow_le_rpow_of_exponent_le h1 (Nat.le_ceil _)).trans ?_
    rw [Real.rpow_natCast]
    exact pow_le_pow_left₀ (zero_le_one.trans h1) (ht_le ξ) _
  have := moments H (V := fun f => InClass τ.al f ∧ IsForm T τ.al f) (T := zInf (archMatrixCharacterTwist B ξ) s) (T' := sm β')
    (K := |L₀| * (|C| * r.factorial ^ ⌈b - (1 / 2 - A)⌉₊) * (1 + ‖realMat ξ‖) ^ (r * ⌈b - (1 / 2 - A)⌉₊) / ‖c‖)
    (fun f h => ⟨((api.arcs f).1.2 h.1).toFa,
      (Arcs.s_class.inf r τ.al _ s f (Arcs.BoundAtInfinity.bump_archMatrixCharacter_of_bump hB ξ) h.1).imp_right fun k => k T h.2,
      (Arcs.s_class.inf r τ.al _ _ f b' h.1).imp_right fun k => k T h.2⟩)
    (fun f f' a a' => by rw [Arcs.BoundAtInfinity.zInf_tw B ξ s ((1 - r) / 2)]; exact adj f f' a a') (by positivity)
    (fun f E h hE x => by
      have E0 : 0 ≤ E := (norm_nonneg _).trans (hE 1)
      have k := hC τ.al β g L T f E ξ s s' loc std h.1 h.2 hE ne (fun v _ => Lc.self v) hs ⟨by rw [hs', hs]; linarith, hs'.le, him⟩
      have k' (y) : ‖zInf (archMatrixCharacterTwist B ξ) s f y‖ ≤ |C| * (r.factorial ^ ⌈b - (1 / 2 - A)⌉₊ * (1 + ‖realMat ξ‖) ^ (r * ⌈b - (1 / 2 - A)⌉₊)) * E / ‖c‖ := by
        rw [le_div_iff₀ z, mul_comm, ← norm_mul, hc]
        refine (k y).trans (mul_le_mul_of_nonneg_right ?_ E0)
        exact mul_le_mul (le_abs_self C) ht (Real.rpow_nonneg (zero_le_one.trans (Arcs.AdelicMatrixHeights.one_le_htInf ξ)) _) (abs_nonneg C)
      refine (op.le _ x _ (by positivity) fun y _ => k' _).trans ((mul_le_mul_of_nonneg_right (le_abs_self L₀) (by positivity)).trans_eq ?_)
      ring)
    ⟨(api.arcs φ).1.1 hφ, (api.arcs φ).2 T hφ sph⟩
  rwa [div_mul_eq_mul_div, le_div_iff₀ z, mul_comm] at this

theorem s_fourier (H : HilbertPeterssonConvolutionStatement) : St_fourier := by
  intro r hr B m hB
  obtain ⟨b, hb, b0⟩ := exists_mass (H r hr)
  obtain ⟨β, hβ, h⟩ := separate (dat (n := r)) (realMat : Matrix (Fin r) (Fin r) (Ad ℚ) → _) (form r ℚ) (fun ℓ => by
    obtain ⟨w, hw⟩ := dual (form r ℚ) Arcs.BoundAtInfinity.form_pos ℓ
    refine ⟨of fun i j => GaussianFoundations.Ideles.withArch (w (i, j)) 0, ?_⟩
    rwa [show realMat (of fun i j => GaussianFoundations.Ideles.withArch (w (i, j)) 0 : Matrix (Fin r) (Fin r) (Ad ℚ)) = w from
      funext fun p => GaussianFoundations.Ideles.arch_withArch _ _]) hB hb b0 m
  refine ⟨β, hβ, fun R x N => ?_⟩
  obtain ⟨C, hC⟩ := h R N
  refine ⟨(1 + ‖((r : ℂ) - 1) / 2‖) ^ 2 * C, fun ξ s F g M hξ _ ⟨cF, E, hE⟩ fl hl => ?_⟩
  simp only [wave_eq] at hl ⊢
  have := hC (realMat ξ) (qI (s + (r - 1) / 2)) ((s + (r - 1) / 2) * r) F g M E hξ (fun x => congrArg (power _) (dat.jj x))
    (fun t => by
      show power _ (jI _) = _
      rw [dat.jz, power, mirabolic_lemma2]; congr 1; push_cast; ring)
    ((Arcs.CuspClassStability.integrable_inf hβ _).congr_fun (fun x hx => by rw [mirabolic_lemma4 _ hx]; rfl) Grand.Cusp.isOpen_unitsOff.measurableSet)
    cF hE (fun x t => by rw [← (dia_comm _ _).eq, fl]) hl
  rw [le_div_iff₀ (by positivity), mul_assoc, mul_comm]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left this (by positivity))
  rw [← mul_assoc, ← mul_pow]
  refine mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) ?_ 2) (norm_nonneg _)
  have a : ‖s‖ ≤ ‖s + (r - 1) / 2‖ + ‖((r : ℂ) - 1) / 2‖ := by simpa only [add_sub_cancel_right] using norm_sub_le (s + (r - 1) / 2) ((r - 1) / 2)
  have c : ‖s + (r - 1) / 2‖ ≤ ‖(s + (r - 1) / 2) * r‖ := by
    rw [norm_mul, Complex.norm_natCast]
    exact le_mul_of_one_le_right (norm_nonneg _) (by exact_mod_cast hr)
  nlinarith [mul_nonneg (norm_nonneg (((r : ℂ) - 1) / 2)) (norm_nonneg ((s + (r - 1) / 2) * r))]

end UnramifiedPlaces.PotentialAutomorphy.CuspFormRigidity
