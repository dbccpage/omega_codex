import Gln.Functoriality.SmallRank.AutomorphicForms.HilbertModularForms.FourierCoefficients
import Gln.Functoriality.SmallRank.Adeles.ThetaSums.PureTensors
section
open NumberField IsDedekindDomain Matrix Complex Filter Topology
open scoped Classical
set_option linter.unusedVariables false
noncomputable section
namespace SolubleTowers.UpperHalfPlaneAction
open SolubleTowers.H
open AutomorphicRepresentationsGL hiding IsCusp SCusp blk
open RamanujanSelberg (GK Cb Unif q)

theorem det_ne (g : GL (Fin 2) ℝ) : g.val.det ≠ 0 := ((Matrix.isUnit_iff_isUnit_det _).1 g.isUnit).ne_zero
theorem den_ne (g : GL (Fin 2) ℝ) {s : ℂ} (h : s.im ≠ 0) : ((g.val 1 0 : ℝ) : ℂ) * s + ((g.val 1 1 : ℝ) : ℂ) ≠ 0 := by
  intro e
  have i := congrArg Complex.im e
  have r := congrArg Complex.re e
  simp at i r
  rcases i with i | i
  · rw [i] at r
    simp at r
    exact det_ne g (by rw [det_fin_two, i, r]; ring)
  · exact h i
theorem mobius_mul_of_im_ne_zero (g h : GL (Fin 2) ℝ) {s : ℂ} (hs : s.im ≠ 0) : moebiusAction₃ (g * h) s = moebiusAction₃ g (moebiusAction₃ h s) := by
  have hD := den_ne h hs
  simp only [moebiusAction₃, Units.val_mul, Matrix.mul_apply, Fin.sum_univ_two]
  push_cast
  set D : ℂ := ((h.val 1 0 : ℝ) : ℂ) * s + ((h.val 1 1 : ℝ) : ℂ)
  set A : ℂ := ((h.val 0 0 : ℝ) : ℂ) * s + ((h.val 0 1 : ℝ) : ℂ)
  rw [show ((g.val 0 0 : ℝ) : ℂ) * (A / D) + ((g.val 0 1 : ℝ) : ℂ) = (((g.val 0 0 : ℝ) : ℂ) * A + ((g.val 0 1 : ℝ) : ℂ) * D) / D by field_simp,
    show ((g.val 1 0 : ℝ) : ℂ) * (A / D) + ((g.val 1 1 : ℝ) : ℂ) = (((g.val 1 0 : ℝ) : ℂ) * A + ((g.val 1 1 : ℝ) : ℂ) * D) / D by field_simp,
    div_div_div_cancel_right₀ hD]
  simp only [A, D]
  congr 1 <;> ring
theorem automorphyFactor_mul_of_im_ne_zero (g h : GL (Fin 2) ℝ) (hg : 0 < g.val.det) (hh : 0 < h.val.det) {s : ℂ} (hs : s.im ≠ 0) :
    jj (g * h) s = jj g (moebiusAction₃ h s) * jj h s := by
  have hD := den_ne h hs
  have a0 : ((√g.val.det : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.2 hg).ne'
  have b0 : ((√h.val.det : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.2 hh).ne'
  simp only [jj, moebiusAction₃, Units.val_mul, Matrix.mul_apply, Fin.sum_univ_two, det_mul, Real.sqrt_mul hg.le]
  push_cast
  field_simp
  ring
theorem mobius_im_pos_of_det_pos (g : GL (Fin 2) ℝ) (hg : 0 < g.val.det) {s : ℂ} (hs : 0 < s.im) : 0 < (moebiusAction₃ g s).im := by
  have hD := den_ne g hs.ne'
  have n := Complex.normSq_pos.2 hD
  have : (moebiusAction₃ g s).im = g.val.det * s.im / Complex.normSq (((g.val 1 0 : ℝ) : ℂ) * s + ((g.val 1 1 : ℝ) : ℂ)) := by
    rw [moebiusAction₃, Complex.div_im, det_fin_two]
    simp
    field_simp
    ring
  rw [this]
  positivity
theorem pointMatrix_val {s : ℂ} (h : 0 < s.im) : (mz s).val = !![s.im, s.re; 0, 1] := by
  rw [mz, dif_pos h.ne']
  simp [nn, dd, Matrix.mul_fin_two]
theorem det_mz_pos {s : ℂ} (h : 0 < s.im) : 0 < (mz s).val.det := by
  rw [pointMatrix_val h, det_fin_two_of]; simpa using h
theorem moebius_mz {s : ℂ} (h : 0 < s.im) : moebiusAction₃ (mz s) I = s := by
  simp [moebiusAction₃, pointMatrix_val h, Complex.ext_iff]
theorem automorphyFactor_pointMatrix_I_eq_inv {s : ℂ} (h : 0 < s.im) : jj (mz s) I = (((√s.im : ℝ) : ℂ))⁻¹ := by
  simp [jj, pointMatrix_val h, det_fin_two_of]
theorem mz_add_ofReal_eq_nn_mul {s : ℂ} (h : 0 < s.im) (t : ℝ) : mz (s + t) = nn t * mz s := by
  apply Units.ext
  have h' : 0 < (s + t).im := by simpa using h
  rw [Units.val_mul, pointMatrix_val h, pointMatrix_val h']
  simp [nn, Matrix.mul_fin_two, add_comm]
theorem continuousOn_mz_upperHalfPlane : ContinuousOn mz {s : ℂ | 0 < s.im} := by
  rw [AutomorphicRepresentationsGL.gl_emb.isInducing.continuousOn_iff]
  refine ContinuousOn.congr (f := fun s : ℂ => !![s.im, s.re; 0, 1]) (Continuous.continuousOn ?_) fun s hs => pointMatrix_val hs
  refine continuous_matrix fun i j => ?_
  fin_cases i <;> fin_cases j <;> simp <;> fun_prop
theorem nn_cont {A : Type} [CommRing A] [TopologicalSpace A] [IsTopologicalRing A] : Continuous (nn : A → GL (Fin 2) A) := by
  refine Units.continuous_iff.2 ⟨?_, ?_⟩ <;>
  · refine continuous_matrix fun i j => ?_
    fin_cases i <;> fin_cases j <;> simp [nn] <;> fun_prop
theorem nn_add {A : Type} [CommRing A] (x y : A) : nn (x + y) = nn x * nn y := by
  apply Units.ext
  simp [nn, Matrix.mul_fin_two, add_comm]
theorem nn_zero {A : Type} [CommRing A] : nn (0 : A) = 1 := by
  apply Units.ext
  simp [nn, one_fin_two]
theorem nn_map {A B : Type} [CommRing A] [CommRing B] (f : A →+* B) (x : A) : GeneralLinearGroup.map f (nn x) = nn (f x) := by
  apply Units.ext
  ext i j
  fin_cases i <;> fin_cases j <;> simp [nn]
theorem map_diagonal_units {A B : Type} [CommRing A] [CommRing B] (f : A →+* B) (a d : Aˣ) : GeneralLinearGroup.map f (dd a d) = dd (Units.map f.toMonoidHom a) (Units.map f.toMonoidHom d) := by
  apply Units.ext
  ext i j
  fin_cases i <;> fin_cases j <;> simp [dd]
theorem diagonal_mul_unipotent {A : Type} [CommRing A] (y : Aˣ) (x : A) : dd y 1 * nn x = nn (y * x) * dd y 1 := by
  apply Units.ext
  simp [nn, dd, Matrix.mul_fin_two]
theorem diagonal_units_mul {A : Type} [CommRing A] (a b c d : Aˣ) : dd a b * dd c d = dd (a * c) (b * d) := by
  apply Units.ext
  simp [dd, Matrix.mul_fin_two]
end SolubleTowers.UpperHalfPlaneAction
end
end
section
open NumberField IsDedekindDomain Matrix Complex Filter Topology
open scoped Classical
set_option linter.unusedVariables false
noncomputable section
namespace SolubleTowers.UpperHalfPlaneAction
open SolubleTowers.H
open AutomorphicRepresentationsGL hiding IsCusp SCusp blk
open RamanujanSelberg (GK Cb Unif q)

section
variable {F : Type} [Field F] [NumberField F]
theorem exN {K : Subgroup (FiniteAdelicGL2₂ F)} (hK : IsOpen (K : Set (FiniteAdelicGL2₂ F))) (g : FiniteAdelicGL2₂ F) :
    ∃ N : ℕ, 0 < N ∧ ∀ x : 𝓞 F, g⁻¹ * ι (nn ((N : F) * x)) * g ∈ K := by
  have c : Continuous fun s : FiniteAdeles₄ F => g⁻¹ * nn s * g := (continuous_const.mul nn_cont).mul continuous_const
  have U : {s : FiniteAdeles₄ F | g⁻¹ * nn s * g ∈ K} ∈ 𝓝 0 := (hK.preimage c).mem_nhds (by simp [nn_zero, one_mem])
  obtain ⟨M, M0, hM⟩ := RankinSelbergTheory.D.small U
  refine ⟨M, M0, fun x => ?_⟩
  have := hM (algebraMap F _ (x : F)) (fun v => SymplecticTransfer.norm_toCompletion_integer_le_one x)
  simpa [ι, nn_map] using this
variable [IsTotallyReal F]
instance cpE : IsEmpty (CP F) := ⟨fun w => (InfinitePlace.not_isReal_iff_isComplex.2 w.2) (IsTotallyReal.isReal w.1)⟩
theorem rat_mul (γ : GL (Fin 2) F) (x : RP F → GL (Fin 2) ℝ) (g : FiniteAdelicGL2₂ F) :
    (rationalToAdelicGL₄ F (Fin 2) γ * ((x, 1), g) : GK F 2) = ((fun w => re2 γ w * x w, 1), ι γ * g) :=
  Prod.ext (Prod.ext rfl (Subsingleton.elim _ _)) rfl
def pt (g : FiniteAdelicGL2₂ F) (z : Pt F) : GK F 2 := ((fun w => mz (z w), 1), g)
theorem prod_sqrt_im_pos {z : Pt F} (hz : Up z) : 0 < ∏ w, √(z w).im := Finset.prod_pos fun w _ => Real.sqrt_pos.2 (hz w)
theorem prod_sqrt_im_ofReal (z : Pt F) : (∏ w, ((√(z w).im : ℝ) : ℂ)) = ((∏ w, √(z w).im : ℝ) : ℂ) := (Complex.ofReal_prod _ _).symm
variable {k : ℕ} {φ : GK F 2 → ℂ}
theorem cl_eq (g : FiniteAdelicGL2₂ F) (z : Pt F) : cl k φ g z = φ (pt g z) / (((∏ w, √(z w).im : ℝ) : ℂ)) ^ k := by rw [cl, prod_sqrt_im_ofReal]; rfl
theorem cl_norm (g : FiniteAdelicGL2₂ F) {z : Pt F} (hz : Up z) : ‖cl k φ g z‖ * (∏ w, √(z w).im) ^ k = ‖φ (pt g z)‖ := by
  have := prod_sqrt_im_pos hz
  rw [cl_eq, norm_div, norm_pow, Complex.norm_real, Real.norm_of_nonneg this.le]
  field_simp
theorem cl_cont (hφ : Continuous φ) (g : FiniteAdelicGL2₂ F) : ContinuousOn (cl k φ g) {z | Up z} := by
  have e : cl k φ g = fun z => φ (pt g z) / (((∏ w, √(z w).im : ℝ) : ℂ)) ^ k := funext fun z => cl_eq g z
  rw [e]
  refine ContinuousOn.div (hφ.comp_continuousOn ?_) (Continuous.continuousOn (by fun_prop)) fun z hz => ?_
  · exact ((continuousOn_pi.2 fun w => continuousOn_mz_upperHalfPlane.comp (continuous_apply w).continuousOn fun z (hz : Up z) => hz w).prodMk continuousOn_const).prodMk continuousOn_const
  · exact pow_ne_zero _ (by exact_mod_cast (prod_sqrt_im_pos hz).ne')
theorem per {K : Subgroup (FiniteAdelicGL2₂ F)} (hC : Cb φ) (hi : ∀ u ∈ K, ∀ g, φ (g * finitePartInclusionGL2 u) = φ g) (g : FiniteAdelicGL2₂ F) (b : F)
    (hb : g⁻¹ * ι (nn b) * g ∈ K) {z : Pt F} (hz : Up z) : φ (pt g fun w => z w + (reE w b : ℝ)) = φ (pt g z) := by
  have e : pt g (fun w => z w + (reE w b : ℝ)) = rationalToAdelicGL₄ F (Fin 2) (nn b) * pt g z * finitePartInclusionGL2 (g⁻¹ * ι (nn b) * g)⁻¹ := by
    rw [pt, pt, rat_mul]
    refine Prod.ext (Prod.ext ?_ (Subsingleton.elim _ _)) ?_
    · funext w
      show mz _ = re2 (nn b) w * mz (z w) * 1
      rw [mul_one, mz_add_ofReal_eq_nn_mul (hz w), re2, nn_map]
    · show g = ι (nn b) * g * (g⁻¹ * ι (nn b) * g)⁻¹
      group
  rw [e, hi _ (K.inv_mem hb), hC.inv]
theorem det_realEmbedding_matrix (γ : GL (Fin 2) F) (w : RP F) : (re2 γ w).val.det = reE w γ.val.det := (RingHom.map_det (reE w) γ.val).symm
theorem automorphyFactor_ne_zero_of_im_ne_zero (g : GL (Fin 2) ℝ) (hg : 0 < g.val.det) {s : ℂ} (hs : s.im ≠ 0) : jj g s ≠ 0 :=
  div_ne_zero (den_ne g hs) (by exact_mod_cast (Real.sqrt_pos.2 hg).ne')
theorem cl_tr (hC : Cb φ) (hH : IsHolomorphicOfParallelWeight k φ) (γ : GL (Fin 2) F) (hγ : Pos γ.val.det) (g : FiniteAdelicGL2₂ F) {z : Pt F} (hz : Up z) :
    cl k φ (ι γ * g) (act (re2 γ) z) = jk k (re2 γ) z * cl k φ g z := by
  have d : ∀ w, 0 < (re2 γ w).val.det := fun w => by rw [det_realEmbedding_matrix]; exact hγ w
  let h : GK F 2 := ((fun w => re2 γ w * mz (z w), 1), ι γ * g)
  have e : h = rationalToAdelicGL₄ F (Fin 2) γ * pt g z := (rat_mul γ _ g).symm
  have h1 := hH.1 h fun w => by
    show 0 < (re2 γ w * mz (z w)).val.det
    rw [Units.val_mul, det_mul]
    exact mul_pos (d w) (det_mz_pos (hz w))
  have e2 : φ h = φ (pt g z) := by rw [e, hC.inv]
  have e3 : act h.1.1 (fun _ => I) = act (re2 γ) z := funext fun w =>
    (mobius_mul_of_im_ne_zero _ _ (by simp)).trans (by rw [moebius_mz (hz w)]; rfl)
  have e4 : jk k h.1.1 (fun _ => I) = jk k (re2 γ) z * ((((∏ w, √(z w).im : ℝ) : ℂ)) ^ k)⁻¹ := by
    simp only [jk]
    rw [← inv_pow, ← mul_pow, ← prod_sqrt_im_ofReal, ← Finset.prod_inv_distrib, ← Finset.prod_mul_distrib]
    refine congrArg (· ^ k) (Finset.prod_congr rfl fun w _ => ?_)
    show jj (re2 γ w * mz (z w)) I = _
    rw [automorphyFactor_mul_of_im_ne_zero _ _ (d w) (det_mz_pos (hz w)) (by simp), moebius_mz (hz w), automorphyFactor_pointMatrix_I_eq_inv (hz w)]
  rw [e2, e3, e4] at h1
  have h2 : cl k φ (ι γ * g) (act (re2 γ) z) = _ := h1.symm
  rw [h2, cl_eq g z, div_eq_mul_inv]
  ring
end
theorem in3 (hQ : CuspidalFourierExpansion) (hS : FourierSeriesBasicProperties) : CoefficientsOfHolomorphicFunction := by
  intro F _ _ _ k φ K k0 hC hH hK hi
  have ex : ∀ g, ∃ c : F → ℂ, HasPolynomialGrowthCoeffs c ∧ c 0 = 0 ∧ ∀ z, Up z → ser c z = cl k φ g z := fun g => by
    obtain ⟨N, N0, hN⟩ := exN hK g
    obtain ⟨B, hB⟩ := hC.bdd
    refine hQ F (cl k φ g) k N B N0 (cl_cont hC.cont g) (fun z w hz => hH.2 g z w hz) (fun x z hz => ?_) (fun z hz => ?_) k0
    · rw [cl_eq, cl_eq, per hC hi g _ (hN x) hz]
      simp
    · rw [cl_norm g hz]
      exact hB _
  choose a ha1 ha2 ha3 using ex
  refine ⟨a, ?_, ⟨ha1, fun γ hγ g z hz => ?_⟩, ha2, ha3⟩
  · intro e
    apply hC.ne
    funext h
    obtain ⟨t, ht⟩ := (dense_inf (K := F)).exists_mem_open (s := {x | ∀ w, 0 < (h.1.1 w).val.det * x.1 w}) (by
      simp only [Set.ofPred_forall]
      exact isOpen_iInter_of_finite fun v => isOpen_lt continuous_const (by fun_prop))
      ⟨(fun w => (h.1.1 w).val.det, 0), fun w => mul_self_pos.2 (det_ne _)⟩
    have w0 : RP F := ⟨Classical.arbitrary _, IsTotallyReal.isReal _⟩
    have t0 : t ≠ 0 := fun c => by
      have := ht w0
      simp [c] at this
    let γ : GL (Fin 2) F := dd (Units.mk0 t t0) 1
    have dγ : γ.val.det = t := by simp [γ, dd, det_fin_two_of]
    have pos : ∀ w, 0 < ((rationalToAdelicGL₄ F (Fin 2) γ * h).1.1 w).val.det := fun w => by
      show 0 < (re2 γ w * h.1.1 w).val.det
      rw [Units.val_mul, det_mul, det_realEmbedding_matrix, dγ, mul_comm]
      exact ht w
    have h1 := hH.1 _ pos
    have up : Up (act (rationalToAdelicGL₄ F (Fin 2) γ * h).1.1 fun _ => I) := fun w => mobius_im_pos_of_det_pos _ (pos w) (by simp)
    rw [← ha3 _ _ up, e, hC.inv] at h1
    have : jk k (rationalToAdelicGL₄ F (Fin 2) γ * h).1.1 (fun _ => I) ≠ 0 :=
      pow_ne_zero _ (Finset.prod_ne_zero_iff.2 fun w _ => automorphyFactor_ne_zero_of_im_ne_zero _ (pos w) (by simp))
    have z0 : ∀ (g : FiniteAdelicGL2₂ F) (z : Pt F), ser ((0 : FourierCoefficientFamily F) g) z = 0 := fun g z => by simp [ser]
    rw [z0] at h1
    exact (mul_eq_zero.1 h1).resolve_right this
  · have up : Up (act (re2 γ) z) := fun w => mobius_im_pos_of_det_pos _ (by rw [det_realEmbedding_matrix]; exact hγ w) (hz w)
    rw [ha3 _ _ up, ha3 _ _ hz]
    exact cl_tr hC hH γ hγ g hz
end SolubleTowers.UpperHalfPlaneAction
end
end
section
open NumberField IsDedekindDomain Matrix Complex Filter Topology
open scoped Classical
set_option linter.unusedVariables false
noncomputable section
namespace SolubleTowers.UpperHalfPlaneAction
open SolubleTowers.H
open AutomorphicRepresentationsGL hiding IsCusp SCusp blk
open RamanujanSelberg (GK Cb Unif q)
open LocalHarmonicAnalysis.StrongMultiplicityOne₂ (finiteAdeleAddChar)
open LocalHarmonicAnalysis.WeilRepresentationPresentation (eT)

section
variable {F : Type} [Field F] [NumberField F]
theorem exists_nat_mul_mem_integral_of_annihilates : ∃ N : ℕ, 0 < N ∧ ∀ y : FiniteAdeles₄ F, (∀ c : 𝓞 F, finiteAdeleAddChar (algebraMap F (FiniteAdeles₄ F) (c : F) * y) = 1) → (N : FiniteAdeles₄ F) * y ∈ IntegralFiniteAdeles₃ F := by
  obtain ⟨d, d0, hd⟩ := LocalHarmonicAnalysis.WeilRepresentationPresentation.exists_den (F := F)
  obtain ⟨m, m1, a, ha⟩ := CellEstimates.exists_den (d : F)⁻¹
  refine ⟨m, m1, fun y h => ?_⟩
  obtain ⟨q, hq⟩ := LocalHarmonicAnalysis.StrongMultiplicityOne₂.ex_f y
  obtain ⟨b, hb⟩ := hd q fun c => by
    have nc : ∀ v, ‖AdelicSymplecticBasics.toV v (-c : F)‖ ≤ 1 := fun v => by rw [map_neg, norm_neg]; exact SymplecticTransfer.norm_toCompletion_integer_le_one c
    have := h (-c)
    have e : (((-c : 𝓞 F) : F)) = -(c : F) := by simp
    rw [e] at this
    have k : ∀ v, ‖AdelicSymplecticBasics.toV v (-c * q : F) - ev v (algebraMap F (FiniteAdeles₄ F) (-c : F) * y)‖ ≤ 1 := fun v => by
      rw [map_mul (ev v), ev_alg, map_mul, ← mul_sub, norm_mul]
      exact mul_le_one₀ (nc v) (norm_nonneg _) (hq v)
    rwa [LocalHarmonicAnalysis.StrongMultiplicityOne₂.finiteAdeleCharacter_eq_of_norm_sub_le k, neg_mul, neg_neg, mul_comm] at this
  obtain ⟨c, hc⟩ : ∃ c : 𝓞 F, (c : F) = m * q := ⟨a * b, by
    have : (d : F) ≠ 0 := by simpa using d0
    rw [show ((a * b : 𝓞 F) : F) = a * b from map_mul (algebraMap (𝓞 F) F) a b, ha, hb, mul_assoc, inv_mul_cancel_left₀ this]⟩
  have : (m : FiniteAdeles₄ F) * y = algebraMap F _ c - m * (algebraMap F _ q - y) := by rw [hc]; simp; ring
  rw [this]
  exact sub_mem (fun v => SymplecticTransfer.norm_toCompletion_integer_le_one c) (mul_mem (natCast_mem _ _) fun v => by simpa [ev_alg] using hq v)
theorem exists_nat_unipotent_mem_of_isOpen {K : Subgroup (FiniteAdelicGL2₂ F)} (hK : IsOpen (K : Set (FiniteAdelicGL2₂ F))) : ∃ N : ℕ, 0 < N ∧ ∀ o ∈ IntegralFiniteAdeles₃ F, nn ((N : FiniteAdeles₄ F) * o) ∈ K := by
  have U : {s : FiniteAdeles₄ F | nn s ∈ K} ∈ 𝓝 0 := (hK.preimage nn_cont).mem_nhds (by simp [nn_zero, one_mem])
  exact RankinSelbergTheory.D.small U
theorem continuous_diagonal_one : Continuous fun u : (FiniteAdeles₄ F)ˣ => (dd u 1 : FiniteAdelicGL2₂ F) := by
  refine Units.continuous_iff.2 ⟨?_, ?_⟩
  · refine continuous_matrix fun i j => ?_
    fin_cases i <;> fin_cases j <;> simp [dd] <;> first | exact Units.continuous_val | fun_prop
  · refine continuous_matrix fun i j => ?_
    fin_cases i <;> fin_cases j <;> simp [dd] <;> first | exact Units.continuous_val.comp continuous_inv | fun_prop
theorem exists_nat_diagonal_mem_of_isOpen {K : Subgroup (FiniteAdelicGL2₂ F)} (hK : IsOpen (K : Set (FiniteAdelicGL2₂ F))) : ∃ N : ℕ, 0 < N ∧ ∀ u : (FiniteAdeles₄ F)ˣ,
    (∃ o ∈ IntegralFiniteAdeles₃ F, u.val - 1 = N * o) → (∃ o ∈ IntegralFiniteAdeles₃ F, (u⁻¹).val - 1 = N * o) → dd u 1 ∈ K := by
  have hW : IsOpen {u : (FiniteAdeles₄ F)ˣ | dd u 1 ∈ K} := hK.preimage continuous_diagonal_one
  obtain ⟨O, hO, e⟩ := (Units.isEmbedding_embedProduct (M := FiniteAdeles₄ F)).isInducing.isOpen_iff.1 hW
  have one : dd (1 : (FiniteAdeles₄ F)ˣ) 1 = 1 := by
    apply Units.ext
    simp [dd, one_fin_two]
  have m1 : (1 : (FiniteAdeles₄ F)ˣ) ∈ Units.embedProduct (FiniteAdeles₄ F) ⁻¹' O := by
    rw [e]
    show dd (1 : (FiniteAdeles₄ F)ˣ) 1 ∈ K
    rw [one]
    exact one_mem _
  obtain ⟨U₁, h1, U₂, h2, hs⟩ := mem_nhds_prod_iff.1 (hO.mem_nhds m1)
  have s1 : (fun t : FiniteAdeles₄ F => 1 + t) ⁻¹' U₁ ∈ 𝓝 0 :=
    (Continuous.tendsto (f := fun t : FiniteAdeles₄ F => 1 + t) (by fun_prop) 0) (by simpa using h1)
  have s2 : (fun t : FiniteAdeles₄ F => MulOpposite.op (1 + t)) ⁻¹' U₂ ∈ 𝓝 0 :=
    (Continuous.tendsto (f := fun t : FiniteAdeles₄ F => MulOpposite.op (1 + t)) (MulOpposite.continuous_op.comp (by fun_prop)) 0) (by simpa using h2)
  obtain ⟨M, M0, hM⟩ := RankinSelbergTheory.D.small (inter_mem s1 s2)
  refine ⟨M, M0, fun u ⟨o, ho, e1⟩ ⟨o', ho', e2⟩ => ?_⟩
  have a1 : u.val ∈ U₁ := by
    have := (hM o ho).1
    rwa [Set.mem_preimage, ← e1, add_sub_cancel] at this
  have a2 : MulOpposite.op (u⁻¹).val ∈ U₂ := by
    have := (hM o' ho').2
    rwa [Set.mem_preimage, ← e2, add_sub_cancel] at this
  have : u ∈ Units.embedProduct (FiniteAdeles₄ F) ⁻¹' O := hs (Set.mk_mem_prod a1 a2)
  rw [e] at this
  exact this
theorem component_localIdele_self (v : RamanujanSelberg.Pl F) (x : (AdelicSymplecticBasics.Fv F v)ˣ) : ev v (at1 v x).val = x.val := ev_update_self _ _ _
theorem component_localIdele_of_ne {v w : RamanujanSelberg.Pl F} (h : w ≠ v) (x : (AdelicSymplecticBasics.Fv F v)ˣ) : ev w (at1 v x).val = 1 :=
  (ev_update_ne h _ _).trans (map_one _)
def AdelicIdempotent (T : Finset (RamanujanSelberg.Pl F)) : FiniteAdeles₄ F := FiniteAdeles₄.mk' (fun v => if v ∈ T then 1 else 0) (.of_forall fun v => by split_ifs <;> simp)
theorem component_adelicIdempotent (T : Finset (RamanujanSelberg.Pl F)) (v) : ev v (AdelicIdempotent T) = if v ∈ T then 1 else 0 := rfl
theorem EE_mem_Ohat (T : Finset (RamanujanSelberg.Pl F)) : AdelicIdempotent T ∈ IntegralFiniteAdeles₃ F := fun v => by
  show ‖ev v (AdelicIdempotent T)‖ ≤ 1
  rw [component_adelicIdempotent]; split_ifs <;> simp
variable [IsTotallyReal F]
theorem tr_re (q : F) : ∑ w : RP F, reE w q = ((Algebra.trace ℚ F q : ℚ) : ℝ) := by
  have := LocalHarmonicAnalysis.StrongMultiplicityOne₂.archimedeanTrace_rational q
  rw [LocalHarmonicAnalysis.StrongMultiplicityOne₂.trI, Finset.univ_eq_empty (α := CP F), Finset.sum_empty, add_zero] at this
  exact this
theorem eC (q : F) : exp (2 * Real.pi * I * ∑ w, (reE w q : ℂ)) = (eT q : ℂ) := by
  change _ = ((Circle.exp _ : Circle) : ℂ)
  rw [Circle.coe_exp, ← tr_re]
  congr 1
  push_cast
  ring
theorem ee_translate_eq_mul_eT (ξ b : F) (z : Pt F) : ee ξ (fun w => z w + (reE w b : ℝ)) = ee ξ z * (eT (ξ * b) : ℂ) := by
  rw [ee, ee, ← eC, ← Complex.exp_add, ← mul_add, ← Finset.sum_add_distrib]
  congr 2
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [map_mul]
  push_cast
  ring
theorem coef_nn (hS : FourierSeriesBasicProperties) {k : ℕ} {a : FourierCoefficientFamily F} (hM : IsParallelWeightModularForm k a) (g : FiniteAdelicGL2₂ F) (b : F) :
    a (ι (nn b) * g) 1 = (eT (-b) : ℂ) * a g 1 := by
  obtain ⟨s1, s2, -⟩ := hS F
  set c := a (ι (nn b) * g) with hc
  let c' : F → ℂ := fun ξ => c ξ * (eT (ξ * b) : ℂ)
  have Gc : HasPolynomialGrowthCoeffs c' := by
    obtain ⟨N, A, C, N0, h⟩ := hM.1 (ι (nn b) * g)
    refine ⟨N, A, C, N0, fun ξ => ⟨fun e => (h ξ).1 (left_ne_zero_of_mul e), ?_⟩⟩
    show ‖c ξ * _‖ ≤ _
    rw [norm_mul, Circle.norm_coe, mul_one]
    exact (h ξ).2
  have e : ∀ z, Up z → ser c' z = ser (a g) z := fun z hz => by
    have t := hM.2 (nn b) (fun w => by
      have : (nn b : GL (Fin 2) F).val.det = 1 := by simp [nn, det_fin_two_of]
      rw [this, map_one]
      exact one_pos) g z hz
    have e1 : act (re2 (nn b)) z = fun w => z w + (reE w b : ℝ) := funext fun w => by
      simp [act, re2, nn_map, moebiusAction₃, nn]
    have e2 : jk k (re2 (nn b)) z = 1 := by
      have r2 : ∀ w, re2 (nn b) w = nn (reE w b) := fun w => nn_map _ _
      simp only [jk, r2]
      simp [jj, nn, det_fin_two_of]
    rw [e1, e2, one_mul] at t
    rw [← t]
    simp only [ser, ee_translate_eq_mul_eT, c', mul_assoc, hc]
    refine tsum_congr fun ξ => ?_
    ring
  have := congrFun (s2 c' (a g) Gc (hM.1 g) e) 1
  have m : (eT (-b) : ℂ) * (eT (1 * b) : ℂ) = 1 := by
    rw [one_mul, ← Circle.coe_mul, ← AddChar.map_add_eq_mul]
    simp
  rw [← this]
  simp only [c']
  linear_combination (-c 1) * m
theorem coef_t (hS : FourierSeriesBasicProperties) {k : ℕ} {a : FourierCoefficientFamily F} {K : Subgroup (FiniteAdelicGL2₂ F)} (hM : IsParallelWeightModularForm k a) (hK : IsOpen (K : Set (FiniteAdelicGL2₂ F)))
    (hi : ∀ u ∈ K, ∀ g, a (g * u) = a g) (t : FiniteAdeles₄ F) (g : FiniteAdelicGL2₂ F) : a (nn t * g) 1 = (finiteAdeleAddChar t : ℂ) * a g 1 := by
  have c : Continuous fun s : FiniteAdeles₄ F => g⁻¹ * nn s * g := (continuous_const.mul nn_cont).mul continuous_const
  have U : IsOpen ({s : FiniteAdeles₄ F | g⁻¹ * nn s * g ∈ K} ∩ (IntegralFiniteAdeles₃ F : Set (FiniteAdeles₄ F))) := (hK.preimage c).inter isOpen_integralFiniteAdeles₄
  obtain ⟨b, hb⟩ := (strongApproximation_finiteAdeles (K := F)).exists_mem_open (U.preimage (continuous_const.sub continuous_id : Continuous fun x : FiniteAdeles₄ F => t - x))
    ⟨t, by simp [nn_zero, one_mem]⟩
  set r := t - algebraMap F (FiniteAdeles₄ F) b with hr
  have h1 : g⁻¹ * nn r * g ∈ K := hb.1
  have h2 : r ∈ IntegralFiniteAdeles₃ F := hb.2
  have e : nn t * g = ι (nn b) * g * (g⁻¹ * nn r * g) := by
    have : nn t = ι (nn b) * nn r := by
      rw [ι, nn_map, ← nn_add, hr]
      simp
    rw [this]
    group
  have p : finiteAdeleAddChar t = eT (-b) := by
    refine LocalHarmonicAnalysis.StrongMultiplicityOne₂.finiteAdeleCharacter_eq_of_norm_sub_le fun v => ?_
    have : AdelicSymplecticBasics.toV v b - ev v t = -ev v r := by
      rw [hr, map_sub, ev_alg]
      ring
    rw [this, norm_neg]
    exact h2 v
  rw [e, hi _ h1]
  exact (coef_nn hS hM g b).trans (congrArg (fun c : Circle => (c : ℂ) * a g 1) p.symm)
end
end SolubleTowers.UpperHalfPlaneAction
end
end
section
open NumberField IsDedekindDomain Matrix Complex Filter Topology
open scoped Classical
set_option linter.unusedVariables false
noncomputable section
namespace SolubleTowers.UpperHalfPlaneAction
open SolubleTowers.H
open AutomorphicRepresentationsGL hiding IsCusp SCusp blk
open RamanujanSelberg (GK Cb Unif q)
open LocalHarmonicAnalysis.StrongMultiplicityOne₂ (finiteAdeleAddChar)
open LocalHarmonicAnalysis.WeilRepresentationPresentation (eT)

section
variable {F : Type} [Field F] [NumberField F]
variable {J : Type} [Fintype J]
def tr (x : J → FiniteAdeles₄ F) (c : J → ℂ) (a : FourierCoefficientFamily F) : FourierCoefficientFamily F := fun g => ∑ i, c i • a (g * nn (x i))
theorem component_localMatrix_self (v : RamanujanSelberg.Pl F) (M : Matrix (Fin 2) (Fin 2) (AdelicSymplecticBasics.Fv F v)) (a b) : ev v (jM v M a b) = M a b := ev_update_self _ _ _
theorem component_localMatrix_of_ne {v w : RamanujanSelberg.Pl F} (h : w ≠ v) (M : Matrix (Fin 2) (Fin 2) (AdelicSymplecticBasics.Fv F v)) (a b) :
    ev w (jM v M a b) = ev w ((1 : Matrix (Fin 2) (Fin 2) (FiniteAdeles₄ F)) a b) := ev_update_ne h _ _
theorem localEmbedding_mul_unipotent_comm {v : RamanujanSelberg.Pl F} {x : FiniteAdeles₄ F} (hx : ev v x = 0) (u : AutomorphicComparison.GLv (Fin 2) v) : localToFiniteAdelicGL2₂ v u * nn x = nn x * localToFiniteAdelicGL2₂ v u := by
  apply Units.ext
  show jM v u.val * (nn x).val = (nn x).val * jM v u.val
  refine Matrix.ext fun a b => ext_ev fun w => ?_
  by_cases h : w = v
  · subst h
    fin_cases a <;> fin_cases b <;> simp [Matrix.mul_apply, Fin.sum_univ_two, nn, component_localMatrix_self, hx]
  · fin_cases a <;> fin_cases b <;> simp [Matrix.mul_apply, Fin.sum_univ_two, nn, component_localMatrix_of_ne h, one_apply]
def TranslatesFixingSubgroup (x : J → FiniteAdeles₄ F) (K : Subgroup (FiniteAdelicGL2₂ F)) : Subgroup (FiniteAdelicGL2₂ F) := K ⊓ ⨅ i, K.comap (MulAut.conj (nn (x i))⁻¹).toMonoidHom
theorem isOpen_translatesFixingSubgroup {K : Subgroup (FiniteAdelicGL2₂ F)} (hK : IsOpen (K : Set (FiniteAdelicGL2₂ F))) (x : J → FiniteAdeles₄ F) : IsOpen (TranslatesFixingSubgroup x K : Set (FiniteAdelicGL2₂ F)) := by
  rw [TranslatesFixingSubgroup, Subgroup.coe_inf, Subgroup.coe_iInf]
  refine hK.inter (isOpen_iInter_of_finite fun i => hK.preimage ?_)
  show Continuous fun g : FiniteAdelicGL2₂ F => (nn (x i))⁻¹ * g * ((nn (x i))⁻¹)⁻¹
  fun_prop
theorem KK_le_self (x : J → FiniteAdeles₄ F) (K : Subgroup (FiniteAdelicGL2₂ F)) : TranslatesFixingSubgroup x K ≤ K := inf_le_left
theorem conj_nn_mem_of_mem_KK {x : J → FiniteAdeles₄ F} {K : Subgroup (FiniteAdelicGL2₂ F)} {u : FiniteAdelicGL2₂ F} (h : u ∈ TranslatesFixingSubgroup x K) (i : J) : (nn (x i))⁻¹ * u * nn (x i) ∈ K := by
  have := Subgroup.mem_iInf.1 h.2 i
  simpa using this
theorem lev_KK_of_subset {S T : Finset (RamanujanSelberg.Pl F)} {K : Subgroup (FiniteAdelicGL2₂ F)} (hL : Lev S K) (hT : S ⊆ T) {x : J → FiniteAdeles₄ F}
    (hx : ∀ i, ∀ v ∉ T, ev v (x i) = 0) : Lev T (TranslatesFixingSubgroup x K) := by
  refine ⟨isOpen_translatesFixingSubgroup hL.1 x, fun v hv => ⟨fun u hu => ⟨(hL.2 v fun c => hv (hT c)).1 u hu, Subgroup.mem_iInf.2 fun i => ?_⟩, fun u hu => (hL.2 v fun c => hv (hT c)).2 u (KK_le_self x K hu)⟩⟩
  have : (nn (x i))⁻¹ * localToFiniteAdelicGL2₂ v u * ((nn (x i))⁻¹)⁻¹ = localToFiniteAdelicGL2₂ v u := by
    rw [inv_inv, mul_assoc, localEmbedding_mul_unipotent_comm (hx i v hv), inv_mul_cancel_left]
  show (nn (x i))⁻¹ * localToFiniteAdelicGL2₂ v u * ((nn (x i))⁻¹)⁻¹ ∈ K
  rw [this]
  exact (hL.2 v fun c => hv (hT c)).1 u hu
theorem ideleCoefficient_smul (k : ℕ) (t : ℂ) (a : FourierCoefficientFamily F) (y) : AA k (t • a) y = t * AA k a y := by
  simp only [AA, Pi.smul_apply, smul_eq_mul, mul_div_assoc]
theorem Tk_tr_eq_sum_smul (k : ℕ) {v : RamanujanSelberg.Pl F} (ϖ) {x : J → FiniteAdeles₄ F} (hx : ∀ i, ev v (x i) = 0) (c : J → ℂ) (a : FourierCoefficientFamily F) (g : FiniteAdelicGL2₂ F) :
    NormalisedHeckeOperator₃ k v ϖ (tr x c a) g = ∑ i, c i • NormalisedHeckeOperator₃ k v ϖ a (g * nn (x i)) := by
  haveI : Fintype (𝓞 F ⧸ v.asIdeal) := @Fintype.ofFinite _ (Ideal.finiteQuotientOfFreeOfNeBot _ v.ne_bot)
  have e : ∀ h : AutomorphicComparison.GLv (Fin 2) v, tr x c a (g * localToFiniteAdelicGL2₂ v h) = ∑ i, c i • a (g * nn (x i) * localToFiniteAdelicGL2₂ v h) := fun h =>
    Finset.sum_congr rfl fun i _ => by rw [mul_assoc, localEmbedding_mul_unipotent_comm (hx i), mul_assoc]
  simp only [SolubleTowers.H.NormalisedHeckeOperator₃, SolubleTowers.H.TT, e, finsum_eq_sum_of_fintype]
  simp only [smul_add, Finset.smul_sum, Finset.sum_add_distrib]
  rw [Finset.sum_comm]
  congr 1
  · refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun b _ => smul_comm _ _ _
  · refine Finset.sum_congr rfl fun i _ => smul_comm _ _ _
theorem Eg_tr_of_subset {k : ℕ} {S T : Finset (RamanujanSelberg.Pl F)} (hT : S ⊆ T) {a : FourierCoefficientFamily F} {lam} (hE : IsHeckeEigenform₂ F k S a lam) {x : J → FiniteAdeles₄ F}
    (hx : ∀ i, ∀ v ∉ T, ev v (x i) = 0) (c : J → ℂ) : IsHeckeEigenform₂ F k T (tr x c a) lam := fun v hv ϖ hϖ => by
  funext g
  rw [Tk_tr_eq_sum_smul k ϖ (fun i => hx i v hv), hE v (fun h => hv (hT h)) ϖ hϖ]
  simp only [tr, Pi.smul_apply, Finset.smul_sum]
  exact Finset.sum_congr rfl fun i _ => smul_comm _ _ _
variable [IsTotallyReal F]
theorem ser_add (hS : FourierSeriesBasicProperties) {c c' : F → ℂ} (t : ℂ) (hc : HasPolynomialGrowthCoeffs c) (hc' : HasPolynomialGrowthCoeffs c') {z : Pt F} (hz : Up z) :
    ser (c + t • c') z = ser c z + t * ser c' z := by
  obtain ⟨s1, -⟩ := hS F
  have a1 := (s1 c z hc hz).of_norm
  have a2 := (s1 c' z hc' hz).of_norm
  simp only [ser, Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_mul, mul_assoc]
  rw [a1.tsum_add (a2.mul_left t), tsum_mul_left]
theorem gr0 : HasPolynomialGrowthCoeffs (0 : F → ℂ) := ⟨1, 0, 0, one_pos, by simp⟩
theorem gr_sum (hS : FourierSeriesBasicProperties) (c : J → ℂ) (f : J → F → ℂ) (h : ∀ i, HasPolynomialGrowthCoeffs (f i)) (s : Finset J) :
    HasPolynomialGrowthCoeffs (∑ i ∈ s, c i • f i) ∧ ∀ z, Up z → ser (∑ i ∈ s, c i • f i) z = ∑ i ∈ s, c i * ser (f i) z := by
  obtain ⟨-, -, -, -, s5, -⟩ := hS F
  induction s using Finset.induction_on with
  | empty => exact ⟨by simpa using gr0, fun z _ => by simp [ser]⟩
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    rw [add_comm]
    refine ⟨s5 _ _ _ ih.1 (h i), fun z hz => ?_⟩
    rw [ser_add hS _ ih.1 (h i) hz, ih.2 z hz, add_comm]
theorem Cu_KK_tr (hS : FourierSeriesBasicProperties) {k : ℕ} {K : Subgroup (FiniteAdelicGL2₂ F)} {ω} {a : FourierCoefficientFamily F} (hC : IsHilbertCuspForm k K ω a) (x : J → FiniteAdeles₄ F) (c : J → ℂ) :
    IsHilbertCuspForm k (TranslatesFixingSubgroup x K) ω (tr x c a) := by
  obtain ⟨hM, h0, hi, hω⟩ := hC
  have G : ∀ g, HasPolynomialGrowthCoeffs (tr x c a g) ∧ ∀ z, Up z → ser (tr x c a g) z = ∑ i, c i * ser (a (g * nn (x i))) z := fun g =>
    gr_sum hS c _ (fun i => hM.1 _) Finset.univ
  refine ⟨⟨fun g => (G g).1, fun γ hγ g z hz => ?_⟩, fun g => ?_, fun u hu g => ?_, fun z g => ?_⟩
  · have up : Up (act (re2 γ) z) := fun w => mobius_im_pos_of_det_pos _ (by rw [det_realEmbedding_matrix]; exact hγ w) (hz w)
    rw [(G _).2 _ up, (G _).2 _ hz, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [mul_assoc (ι γ), hM.2 γ hγ _ z hz, mul_left_comm]
  · simp [tr, h0]
  · refine Finset.sum_congr rfl fun i _ => ?_
    have e : g * u * nn (x i) = g * nn (x i) * ((nn (x i))⁻¹ * u * nn (x i)) := by group
    rw [e, hi _ (conj_nn_mem_of_mem_KK hu i)]
  · simp only [tr, Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [mul_assoc, hω, smul_comm]
theorem AA_tr_eq_sum_psf_mul (hS : FourierSeriesBasicProperties) {k : ℕ} {K : Subgroup (FiniteAdelicGL2₂ F)} {ω} {a : FourierCoefficientFamily F} (hC : IsHilbertCuspForm k K ω a) (hK : IsOpen (K : Set (FiniteAdelicGL2₂ F)))
    (x : J → FiniteAdeles₄ F) (c : J → ℂ) (y : (FiniteAdeles₄ F)ˣ) : AA k (tr x c a) y = (∑ i, c i * (finiteAdeleAddChar (y.val * x i) : ℂ)) * AA k a y := by
  have e : tr x c a (dd y 1) 1 = (∑ i, c i * (finiteAdeleAddChar (y.val * x i) : ℂ)) * a (dd y 1) 1 := by
    simp only [tr, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [diagonal_mul_unipotent, coef_t hS hC.1 hK hC.2.2.1, mul_assoc]
  rw [AA, e, AA, mul_div_assoc]
end
end SolubleTowers.UpperHalfPlaneAction
end
end
section
open NumberField IsDedekindDomain Matrix Complex Filter Topology
open scoped Classical
set_option linter.unusedVariables false
noncomputable section
namespace SolubleTowers.UpperHalfPlaneAction
open SolubleTowers.H
open AutomorphicRepresentationsGL hiding IsCusp SCusp blk
open RamanujanSelberg (GK Cb Unif q)
open LocalHarmonicAnalysis.StrongMultiplicityOne₂ (finiteAdeleAddChar)
open LocalHarmonicAnalysis.WeilRepresentationPresentation (eT)

section
variable {F : Type} [Field F] [NumberField F]
theorem ex_unif (v : RamanujanSelberg.Pl F) : ∃ ϖ, Unif v ϖ := by
  obtain ⟨π, h⟩ := v.valuation_exists_uniformizer F
  have e : Valued.v (algebraMap F (AdelicSymplecticBasics.Fv F v) π) = WithZero.exp (-1 : ℤ) :=
    (HeightOneSpectrum.valuedAdicCompletion_eq_valuation' v π).trans h
  have n : algebraMap F (AdelicSymplecticBasics.Fv F v) π ≠ 0 := fun c => by
    rw [c, map_zero] at e
    exact WithZero.exp_ne_zero e.symm
  exact ⟨Units.mk0 _ n, e⟩
theorem unif_lt {v : RamanujanSelberg.Pl F} {ϖ} (h : Unif v ϖ) : ‖ϖ.val‖ < 1 := by
  rw [Valued.toNormedField.norm_lt_one_iff, show Valued.v ϖ.val = _ from h, ← WithZero.exp_zero, WithZero.exp_lt_exp]
  omega
theorem unif_le {v : RamanujanSelberg.Pl F} {ϖ} (h : Unif v ϖ) {x : AdelicSymplecticBasics.Fv F v} (hx : ‖x‖ < 1) (h0 : x ≠ 0) : ‖x‖ ≤ ‖ϖ.val‖ := by
  rw [Valued.toNormedField.norm_le_iff, show Valued.v ϖ.val = _ from h]
  have n : Valued.v x ≠ 0 := (Valuation.ne_zero_iff _).2 h0
  have l := Valued.toNormedField.norm_lt_one_iff.1 hx
  rw [← WithZero.exp_log n, ← WithZero.exp_zero, WithZero.exp_lt_exp] at l
  rw [← WithZero.exp_log n, WithZero.exp_le_exp]
  omega
theorem component_localIdele_inv_self (v : RamanujanSelberg.Pl F) (x : (AdelicSymplecticBasics.Fv F v)ˣ) : ev v ((at1 v x)⁻¹).val = (x⁻¹).val := ev_update_self _ _ _
theorem component_localIdele_inv_of_ne {v w : RamanujanSelberg.Pl F} (h : w ≠ v) (x : (AdelicSymplecticBasics.Fv F v)ˣ) : ev w ((at1 v x)⁻¹).val = 1 :=
  (ev_update_ne h _ _).trans (map_one _)
theorem rec_all {R : Subring ℂ} {A : (FiniteAdeles₄ F)ˣ → ℂ} {A₀ : ℂ} (Dp : (FiniteAdeles₄ F)ˣ → Prop) {S' : Finset (RamanujanSelberg.Pl F)}
    (hz : ∀ v ∉ S', ∀ y : (FiniteAdeles₄ F)ˣ, 1 < ‖ev v y.val‖ → A y = 0)
    (hr : ∀ v ∉ S', ∀ ϖ, Unif v ϖ → ∃ l t : ℂ, l ∈ R ∧ t ∈ R ∧ ∀ y : (FiniteAdeles₄ F)ˣ, ‖ev v y.val‖ ≤ 1 →
      l * A y = A (y * at1 v ϖ) + t * A (y * (at1 v ϖ)⁻¹))
    (hD : ∀ v ∉ S', ∀ ϖ y, Dp y → Dp (y * (at1 v ϖ)⁻¹))
    (h0 : ∀ y, Dp y → (∀ v ∉ S', ‖ev v y.val‖ = 1) → ∃ r ∈ R, A y = r * A₀) (y : (FiniteAdeles₄ F)ˣ) (hy : Dp y) : ∃ r ∈ R, A y = r * A₀ := by
  have key : ∀ T : Finset (RamanujanSelberg.Pl F), ∀ y, Dp y → (∀ v ∉ S', v ∉ T → ‖ev v y.val‖ = 1) → ∃ r ∈ R, A y = r * A₀ := fun T => by
    induction T using Finset.induction_on with
    | empty => exact fun y d h => h0 y d fun v hv => h v hv (by simp)
    | insert v T hvT ih =>
      by_cases hv : v ∈ S'
      · refine fun y d h => ih y d fun u hu hT => h u hu ?_
        simp only [Finset.mem_insert, not_or]
        exact ⟨fun e => hu (e ▸ hv), hT⟩
      obtain ⟨ϖ, hϖ⟩ := ex_unif v
      obtain ⟨l, t, hl, ht, hrec⟩ := hr v hv ϖ hϖ
      have big : ∀ y, Dp y → (∀ u ∉ S', u ∉ insert v T → ‖ev u y.val‖ = 1) → 1 ≤ ‖ev v y.val‖ → ∃ r ∈ R, A y = r * A₀ := fun y d h b => by
        rcases b.lt_or_eq with b | b
        · exact ⟨0, zero_mem _, by rw [hz v hv y b, zero_mul]⟩
        · refine ih y d fun u hu hT => ?_
          by_cases e : u = v
          · subst e; exact b.symm
          · exact h u hu (by simp [e, hT])
      have p0 : 0 < ‖ϖ.val‖ := norm_pos_iff.2 ϖ.ne_zero
      have p1 := unif_lt hϖ
      have off : ∀ y : (FiniteAdeles₄ F)ˣ, (∀ u ∉ S', u ∉ insert v T → ‖ev u y.val‖ = 1) → ∀ u ∉ S', u ∉ insert v T →
          ‖ev u (y * (at1 v ϖ)⁻¹).val‖ = 1 := fun y h u hu hT => by
        have e : u ≠ v := fun c => hT (by simp [c])
        rw [Units.val_mul, map_mul, component_localIdele_inv_of_ne e, mul_one]
        exact h u hu hT
      have nv : ∀ y : (FiniteAdeles₄ F)ˣ, ‖ev v (y * (at1 v ϖ)⁻¹).val‖ = ‖ev v y.val‖ / ‖ϖ.val‖ := fun y => by
        rw [Units.val_mul, map_mul, component_localIdele_inv_self, norm_mul, Units.val_inv_eq_inv_val, norm_inv, div_eq_mul_inv]
      have Q : ∀ n : ℕ, ∀ y, Dp y → (∀ u ∉ S', u ∉ insert v T → ‖ev u y.val‖ = 1) → ‖ϖ.val‖ ^ n ≤ ‖ev v y.val‖ → ∃ r ∈ R, A y = r * A₀ := fun n => by
        induction n with
        | zero => exact fun y d h b => big y d h (by simpa using b)
        | succ n IH =>
          intro y d h b
          by_cases c : 1 ≤ ‖ev v y.val‖
          · exact big y d h c
          have y0 : ev v y.val ≠ 0 := (Units.map (ev v).toMonoidHom y).ne_zero
          have le := unif_le hϖ (not_le.1 c) y0
          set y' := y * (at1 v ϖ)⁻¹ with hy'
          have l1 : ‖ev v y'.val‖ ≤ 1 := by rw [hy', nv]; exact (div_le_one p0).2 le
          have l2 : ‖ϖ.val‖ ^ n ≤ ‖ev v y'.val‖ := by
            rw [hy', nv, le_div_iff₀ p0, ← pow_succ]; exact b
          obtain ⟨r1, m1, e1⟩ := IH y' (hD v hv ϖ y d) (off y h) l2
          obtain ⟨r2, m2, e2⟩ := IH (y' * (at1 v ϖ)⁻¹) (hD v hv ϖ _ (hD v hv ϖ y d)) (off _ (off y h)) (by
            rw [nv, le_div_iff₀ p0]
            exact (mul_le_of_le_one_right (by positivity) p1.le).trans l2)
          have := hrec y' l1
          rw [hy', inv_mul_cancel_right, ← hy', e1, e2] at this
          exact ⟨l * r1 - t * r2, sub_mem (mul_mem hl m1) (mul_mem ht m2), by linear_combination -this⟩
      intro y d h
      obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (norm_pos_iff.2 (Units.map (ev v).toMonoidHom y).ne_zero) p1
      exact Q n y d h hn.le
  refine key (finite_mulSupport_norm_ev y).toFinset y hy fun v _ hT => ?_
  simpa using hT
theorem orth {O G : Type} [AddCommGroup O] [AddCommGroup G] [Fintype G] (m : O →+ G) (r : G → O) (hr : ∀ i, m (r i) = i) (χ : O → ℂ)
    (hadd : ∀ c c', χ (c + c') = χ c * χ c') (hper : ∀ c, m c = 0 → χ c = 1) (c₁ : O) : (∑ i, χ (r i)) * (χ c₁ - 1) = 0 := by
  have e : ∀ i, χ (r i) * χ c₁ = χ (r (i + m c₁)) := fun i => by
    rw [← hadd]
    have d : m (r i + c₁ - r (i + m c₁)) = 0 := by simp [hr]
    have : r i + c₁ = r (i + m c₁) + (r i + c₁ - r (i + m c₁)) := by abel
    rw [this, hadd, hper _ d, mul_one]
  rw [mul_sub, mul_one, Finset.sum_mul, Finset.sum_congr rfl fun i _ => e i, sub_eq_zero]
  exact Equiv.sum_comp (Equiv.addRight (m c₁)) fun i => χ (r i)
theorem diagonal_one_mem_maximalCompact {v : RamanujanSelberg.Pl F} (x : (AdelicSymplecticBasics.Fv F v)ˣ) (h : ‖x.val‖ = 1) : dd x 1 ∈ RamanujanSelberg.KO v 2 := by
  have h' : ‖(x⁻¹).val‖ = 1 := by rw [Units.val_inv_eq_inv_val, norm_inv, h, inv_one]
  let x' : (v.adicCompletionIntegers F)ˣ := ⟨⟨x.val, (SymplecticTransfer.mem_int_iff _).2 h.le⟩, ⟨(x⁻¹).val, (SymplecticTransfer.mem_int_iff _).2 h'.le⟩,
    Subtype.ext x.mul_inv, Subtype.ext x.inv_mul⟩
  refine ⟨dd x' 1, ?_⟩
  rw [show GeneralLinearGroup.map (v.adicCompletionIntegers F).subtype (dd x' 1) = _ from map_diagonal_units _ _ _]
  congr 1
theorem dd_at1_eq_jf_dd (v : RamanujanSelberg.Pl F) (x : (AdelicSymplecticBasics.Fv F v)ˣ) : dd (at1 v x) 1 = localToFiniteAdelicGL2₂ v (dd x 1) := by
  apply Units.ext
  show (dd (at1 v x) 1).val = jM v (dd x 1).val
  refine Matrix.ext fun a b => ext_ev fun w => ?_
  by_cases h : w = v
  · subst h
    rw [component_localMatrix_self]
    fin_cases a <;> fin_cases b <;> simp [dd, component_localIdele_self]
  · rw [component_localMatrix_of_ne h]
    fin_cases a <;> fin_cases b <;> simp [dd, component_localIdele_of_ne h]
theorem unit_K {S : Finset (RamanujanSelberg.Pl F)} {K : Subgroup (FiniteAdelicGL2₂ F)} (hL : Lev S K) {N : ℕ} (N0 : 0 < N)
    (hU : ∀ u : (FiniteAdeles₄ F)ˣ, (∃ o ∈ IntegralFiniteAdeles₃ F, u.val - 1 = N * o) → (∃ o ∈ IntegralFiniteAdeles₃ F, (u⁻¹).val - 1 = N * o) → dd u 1 ∈ K) (T : Finset (RamanujanSelberg.Pl F)) :
    (∀ v ∈ T, v ∉ S) → ∀ u : (FiniteAdeles₄ F)ˣ, (∀ v, ‖ev v u.val‖ = 1) → (∀ v ∉ T, ‖ev v (u.val - 1)‖ ≤ ‖ev v (N : FiniteAdeles₄ F)‖) → dd u 1 ∈ K := by
  induction T using Finset.induction_on with
  | empty =>
    intro _ u h1 h2
    have nN : ∀ v, ev v (N : FiniteAdeles₄ F) ≠ 0 := fun v => by
      rw [map_natCast]
      exact Nat.cast_ne_zero.2 N0.ne'
    have Nu : IsUnit (N : FiniteAdeles₄ F) := by
      have : ((N : F) : F) ≠ 0 := Nat.cast_ne_zero.2 N0.ne'
      have := (isUnit_iff_ne_zero.2 this).map (algebraMap F (FiniteAdeles₄ F))
      simpa using this
    obtain ⟨n, hn⟩ := Nu
    have mo : (n⁻¹).val * (u.val - 1) ∈ IntegralFiniteAdeles₃ F := fun v => by
      show ‖ev v _‖ ≤ 1
      have e : ev v n.val * ev v (n⁻¹).val = 1 := by rw [← map_mul, n.mul_inv, map_one]
      rw [map_mul]
      have := h2 v (by simp)
      rw [← hn] at this
      have p : 0 < ‖ev v n.val‖ := norm_pos_iff.2 (left_ne_zero_of_mul_eq_one e)
      have e' : ‖ev v n.val‖ * ‖ev v (n⁻¹).val‖ = 1 := by rw [← norm_mul, e, norm_one]
      calc _ ≤ ‖ev v (n⁻¹).val‖ * ‖ev v n.val‖ := by rw [norm_mul]; exact mul_le_mul_of_nonneg_left this (norm_nonneg _)
        _ = 1 := by rw [mul_comm, e']
    have uo : (u⁻¹).val ∈ IntegralFiniteAdeles₃ F := fun v => by
      show ‖ev v _‖ ≤ 1
      have := nrm_mul_inv u v
      rw [h1 v, one_mul] at this
      exact this.le
    refine hU u ⟨_, mo, ?_⟩ ⟨-((u⁻¹).val * ((n⁻¹).val * (u.val - 1))), neg_mem (mul_mem uo mo), ?_⟩
    · rw [← hn, Units.mul_inv_cancel_left]
    · rw [← hn]
      have e1 : n.val * (n⁻¹).val = 1 := n.mul_inv
      have e2 : (u⁻¹).val * u.val = 1 := u.inv_mul
      linear_combination ((u⁻¹).val * (u.val - 1)) * e1 + e2
  | insert v T hvT ih =>
    intro hT u h1 h2
    let x : (AdelicSymplecticBasics.Fv F v)ˣ := Units.map (ev v).toMonoidHom u
    have ex : x.val = ev v u.val := rfl
    have e : u = at1 v x * (u * (at1 v x)⁻¹) := by rw [mul_comm u, mul_inv_cancel_left]
    have k1 : dd (at1 v x) 1 ∈ K := by
      rw [dd_at1_eq_jf_dd]
      exact ((hL.2 v (hT v (by simp))).1 _ (diagonal_one_mem_maximalCompact x (h1 v)))
    have k2 : dd (u * (at1 v x)⁻¹) 1 ∈ K := by
      refine ih (fun w hw => hT w (by simp [hw])) _ (fun w => ?_) fun w hw => ?_
      · by_cases c : w = v
        · subst c
          rw [Units.val_mul, map_mul, component_localIdele_inv_self, Units.val_inv_eq_inv_val, ex, mul_inv_cancel₀, norm_one]
          exact (Units.map (ev w).toMonoidHom u).ne_zero
        · rw [Units.val_mul, map_mul, component_localIdele_inv_of_ne c, mul_one, h1]
      · by_cases c : w = v
        · subst c
          rw [map_sub, Units.val_mul, map_mul, component_localIdele_inv_self, Units.val_inv_eq_inv_val, ex, mul_inv_cancel₀, map_one, sub_self, norm_zero]
          · exact norm_nonneg _
          · exact (Units.map (ev w).toMonoidHom u).ne_zero
        · rw [map_sub, Units.val_mul, map_mul, component_localIdele_inv_of_ne c, mul_one, ← map_sub]
          exact h2 w (by simp [c, hw])
    have := K.mul_mem k1 k2
    rwa [show dd (at1 v x) 1 * dd (u * (at1 v x)⁻¹) 1 = dd u 1 by rw [diagonal_units_mul, ← e, one_mul]] at this
end
end SolubleTowers.UpperHalfPlaneAction
end
end
section
open NumberField IsDedekindDomain Matrix Complex Filter Topology
open scoped Classical
set_option linter.unusedVariables false
noncomputable section
namespace SolubleTowers.UpperHalfPlaneAction
open SolubleTowers.H
open AutomorphicRepresentationsGL hiding IsCusp SCusp blk
open RamanujanSelberg (GK Cb Unif q)
open LocalHarmonicAnalysis.StrongMultiplicityOne₂ (finiteAdeleAddChar)
open LocalHarmonicAnalysis.WeilRepresentationPresentation (eT)

section
variable {F : Type} [Field F] [NumberField F]
theorem nat_lt {v : RamanujanSelberg.Pl F} {P : ℕ} (h : (P : 𝓞 F) ∈ v.asIdeal) : ‖(P : AdelicSymplecticBasics.Fv F v)‖ < 1 := by
  rw [Valued.toNormedField.norm_lt_one_iff]
  have e : Valued.v (P : AdelicSymplecticBasics.Fv F v) = v.valuation F (P : F) := by
    rw [← map_natCast (algebraMap F (AdelicSymplecticBasics.Fv F v))]
    exact HeightOneSpectrum.valuedAdicCompletion_eq_valuation' v _
  rw [e, ← map_natCast (algebraMap (𝓞 F) F), v.valuation_lt_one_iff_mem]
  exact h
theorem one_add_n {v : RamanujanSelberg.Pl F} {t : AdelicSymplecticBasics.Fv F v} (h : ‖t‖ < 1) : ‖1 + t‖ = 1 := by
  have := Valuation.map_one_add_of_lt (Valued.v : Valuation (AdelicSymplecticBasics.Fv F v) _) (Valued.toNormedField.norm_lt_one_iff.1 h)
  exact le_antisymm (Valued.toNormedField.norm_le_one_iff.2 this.le) (Valued.toNormedField.one_le_norm_iff.2 this.ge)
theorem mul_inv_at1_mul_EE_of_notMem {S' : Finset (RamanujanSelberg.Pl F)} {v : RamanujanSelberg.Pl F} (hv : v ∉ S') (ϖ) (y : (FiniteAdeles₄ F)ˣ) :
    (y * (at1 v ϖ)⁻¹).val * AdelicIdempotent S' = y.val * AdelicIdempotent S' := by
  refine ext_ev fun w => ?_
  by_cases h : w ∈ S'
  · have e : w ≠ v := fun c => hv (c ▸ h)
    rw [map_mul, map_mul, Units.val_mul, map_mul, component_localIdele_inv_of_ne e, mul_one]
  · rw [map_mul, map_mul, component_adelicIdempotent, if_neg h, mul_zero, mul_zero]
theorem base {k : ℕ} {S S' : Finset (RamanujanSelberg.Pl F)} {K : Subgroup (FiniteAdelicGL2₂ F)} {ω} {a : FourierCoefficientFamily F} (hL : Lev S K) (hC : IsHilbertCuspForm k K ω a) (hSS : S ⊆ S')
    {N : ℕ} (N0 : 0 < N) (hU : ∀ u : (FiniteAdeles₄ F)ˣ, (∃ o ∈ IntegralFiniteAdeles₃ F, u.val - 1 = N * o) → (∃ o ∈ IntegralFiniteAdeles₃ F, (u⁻¹).val - 1 = N * o) → dd u 1 ∈ K)
    (hlt : ∀ v ∈ S', ‖ev v (N : FiniteAdeles₄ F)‖ < 1) {y₀ y : (FiniteAdeles₄ F)ˣ} (h0 : ∀ v ∉ S', ‖ev v y₀.val‖ = 1) (h1 : ∀ v ∉ S', ‖ev v y.val‖ = 1)
    (hD : ∃ o ∈ IntegralFiniteAdeles₃ F, (y.val - y₀.val) * AdelicIdempotent S' * (y₀⁻¹).val = N * o) : AA k a y = AA k a y₀ := by
  obtain ⟨o, ho, e⟩ := hD
  set u := y * y₀⁻¹ with hu
  have m : ∀ v ∈ S', ev v (u.val - 1) = ev v (N : FiniteAdeles₄ F) * ev v o := fun v hv => by
    have := congrArg (ev v) e
    rw [map_mul, map_mul, map_mul, component_adelicIdempotent, if_pos hv, mul_one, map_sub] at this
    rw [← this, hu, map_sub, Units.val_mul, map_mul, map_one, sub_mul, ← map_mul (ev v) y₀.val, y₀.mul_inv, map_one]
  have le : ∀ v ∈ S', ‖ev v (u.val - 1)‖ ≤ ‖ev v (N : FiniteAdeles₄ F)‖ := fun v hv => by
    rw [m v hv, norm_mul]
    exact mul_le_of_le_one_right (norm_nonneg _) (ho v)
  have n1 : ∀ v, ‖ev v u.val‖ = 1 := fun v => by
    by_cases hv : v ∈ S'
    · have := one_add_n ((le v hv).trans_lt (hlt v hv))
      rwa [map_sub, map_one, add_sub_cancel] at this
    · have i := nrm_mul_inv y₀ v
      rw [h0 v hv, one_mul] at i
      rw [hu, Units.val_mul, map_mul, norm_mul, h1 v hv, i, one_mul]
  have Nu : IsUnit (N : FiniteAdeles₄ F) := by
    have : ((N : F) : F) ≠ 0 := Nat.cast_ne_zero.2 N0.ne'
    have := (isUnit_iff_ne_zero.2 this).map (algebraMap F (FiniteAdeles₄ F))
    simpa using this
  obtain ⟨n, hn⟩ := Nu
  have k1 : dd u 1 ∈ K := by
    refine unit_K hL N0 hU ((finite_mulSupport_norm_ev n).toFinset \ S') (fun v hv c => (Finset.mem_sdiff.1 hv).2 (hSS c)) u n1 fun v hv => ?_
    by_cases c : v ∈ S'
    · exact le v c
    · have : v ∉ (finite_mulSupport_norm_ev n).toFinset := fun d => hv (Finset.mem_sdiff.2 ⟨d, c⟩)
      have e1 : ‖ev v n.val‖ = 1 := by simpa using this
      rw [← hn, e1]
      have : u.val - 1 ∈ IntegralFiniteAdeles₃ F := sub_mem (fun w => (n1 w).le) (one_mem _)
      exact this v
  have e1 : y = y₀ * u := by rw [hu, mul_comm y, mul_inv_cancel_left]
  have e2 : dd y 1 = dd y₀ 1 * dd u 1 := by rw [diagonal_units_mul, ← e1, one_mul]
  have e3 : ab y = ab y₀ := by
    simp only [ab]
    refine finprod_congr fun v => ?_
    rw [e1, Units.val_mul, map_mul, norm_mul, n1 v, mul_one]
  rw [AA, AA, e2, hC.2.2.1 _ k1, e3]
variable [IsTotallyReal F]
theorem kill (hS : FourierSeriesBasicProperties) {k : ℕ} {K : Subgroup (FiniteAdelicGL2₂ F)} {ω} {a : FourierCoefficientFamily F} (hC : IsHilbertCuspForm k K ω a) (hK : IsOpen (K : Set (FiniteAdelicGL2₂ F))) {N : ℕ}
    (hN : ∀ o ∈ IntegralFiniteAdeles₃ F, nn ((N : FiniteAdeles₄ F) * o) ∈ K) (Y : (FiniteAdeles₄ F)ˣ) (hY : AA k a Y ≠ 0) {o : FiniteAdeles₄ F} (ho : o ∈ IntegralFiniteAdeles₃ F) :
    (finiteAdeleAddChar (Y.val * ((N : FiniteAdeles₄ F) * o)) : ℂ) = 1 := by
  have n : a (dd Y 1) 1 ≠ 0 := fun e => hY (by rw [AA, e, zero_div])
  have := coef_t hS hC.1 hK hC.2.2.1 (Y.val * ((N : FiniteAdeles₄ F) * o)) (dd Y 1)
  rw [← diagonal_mul_unipotent, hC.2.2.1 _ (hN o ho)] at this
  exact mul_right_cancel₀ n (by rw [one_mul]; exact this.symm)
theorem finiteAddChar_add (s t : FiniteAdeles₄ F) : (finiteAdeleAddChar (s + t) : ℂ) = (finiteAdeleAddChar s : ℂ) * (finiteAdeleAddChar t : ℂ) := by
  rw [AddChar.map_add_eq_mul, Circle.coe_mul]
theorem finiteAddChar_neg_eq_one {s : FiniteAdeles₄ F} (h : (finiteAdeleAddChar s : ℂ) = 1) : (finiteAdeleAddChar (-s) : ℂ) = 1 := by
  have := finiteAddChar_add (-s) s
  rw [neg_add_cancel, AddChar.map_zero_eq_one, h, mul_one] at this
  simpa using this.symm
end
theorem in4 (hS : FourierSeriesBasicProperties) (hA : StrongApproximationReduction) (hH : HkC) (hX : ExistsLevelSubgroup) (hHE : HkE) : EigenformNormalization := by
  intro F _ _ _ k S K ω a lam R k0 hL hC a0 hG hR
  obtain ⟨S₀, h0⟩ := hH F
  obtain ⟨c1, c2, c3⟩ := h0 k S K ω a hL hC
  obtain ⟨y₀, hy₀⟩ : ∃ y, AA k a y ≠ 0 := by
    by_contra c
    push_neg at c
    exact a0 (c2 c)
  obtain ⟨S', hS'⟩ : ∃ S' : Finset (RamanujanSelberg.Pl F), S' = S ∪ S₀ ∪ (finite_mulSupport_norm_ev y₀).toFinset := ⟨_, rfl⟩
  have sS : S ⊆ S' := fun v hv => by simp [hS', hv]
  have s2 : ∀ v ∉ S', v ∉ S ∪ S₀ := fun v hv c => hv (by simp only [hS', Finset.mem_union] at c ⊢; tauto)
  have s1 : ∀ v ∉ S', v ∉ S := fun v hv c => hv (sS c)
  have hu₀ : ∀ v ∉ S', ‖ev v y₀.val‖ = 1 := fun v hv => by
    have : v ∉ (finite_mulSupport_norm_ev y₀).toFinset := fun c => hv (by simp only [hS', Finset.mem_union]; exact Or.inr c)
    simpa using this
  obtain ⟨N₁, N₁0, hU⟩ := exists_nat_diagonal_mem_of_isOpen hL.1
  obtain ⟨N₃, N₃0, hN⟩ := exists_nat_unipotent_mem_of_isOpen hL.1
  obtain ⟨C, C0, hP⟩ := exists_nat_mul_mem_integral_of_annihilates (F := F)
  obtain ⟨Dn, D0, hD⟩ := RankinSelbergTheory.den_one (y₀⁻¹).val
  obtain ⟨P, hPd⟩ : ∃ P : ℕ, P = ∏ v ∈ S', Ideal.absNorm v.asIdeal := ⟨_, rfl⟩
  have P0 : 0 < P := hPd ▸ Finset.prod_pos fun v _ => Nat.pos_of_ne_zero (mt Ideal.absNorm_eq_zero_iff.1 v.ne_bot)
  obtain ⟨N₂, hN₂⟩ : ∃ N₂ : ℕ, N₂ = N₁ * P := ⟨_, rfl⟩
  have N₂0 : 0 < N₂ := hN₂ ▸ Nat.mul_pos N₁0 P0
  have hU₂ : ∀ u : (FiniteAdeles₄ F)ˣ, (∃ o ∈ IntegralFiniteAdeles₃ F, u.val - 1 = N₂ * o) → (∃ o ∈ IntegralFiniteAdeles₃ F, (u⁻¹).val - 1 = N₂ * o) → dd u 1 ∈ K :=
    fun u ⟨o, ho, e⟩ ⟨o', ho', e'⟩ => hU u ⟨P * o, mul_mem (natCast_mem _ _) ho, by rw [e, hN₂]; push_cast; ring⟩
      ⟨P * o', mul_mem (natCast_mem _ _) ho', by rw [e', hN₂]; push_cast; ring⟩
  have hlt : ∀ v ∈ S', ‖ev v (N₂ : FiniteAdeles₄ F)‖ < 1 := fun v hv => by
    have a1 : ‖ev v (N₁ : FiniteAdeles₄ F)‖ ≤ 1 := natCast_mem (IntegralFiniteAdeles₃ F) N₁ v
    have a2 : ‖ev v (P : FiniteAdeles₄ F)‖ < 1 := by
      rw [map_natCast]
      refine nat_lt ?_
      obtain ⟨c, hc⟩ := Finset.dvd_prod_of_mem (fun v : RamanujanSelberg.Pl F => Ideal.absNorm v.asIdeal) hv
      rw [hPd, hc]
      push_cast
      exact Ideal.mul_mem_right _ _ (Ideal.absNorm_mem _)
    rw [hN₂, Nat.cast_mul, map_mul, norm_mul]
    exact mul_lt_one_of_nonneg_of_lt_one_right a1 (norm_nonneg _) a2
  obtain ⟨N, hNd⟩ : ∃ N : ℕ, N = C * Dn * N₂ := ⟨_, rfl⟩
  have N0 : (N : F) ≠ 0 := Nat.cast_ne_zero.2 (hNd ▸ (Nat.mul_pos (Nat.mul_pos C0 D0) N₂0).ne')
  obtain ⟨M, hMd⟩ : ∃ M : ℕ, M = N * N₃ := ⟨_, rfl⟩
  have M0 : (M : 𝓞 F) ≠ 0 := Nat.cast_ne_zero.2 (hMd ▸ (Nat.mul_pos (Nat.pos_of_ne_zero (by rintro rfl; simp at N0)) N₃0).ne')
  obtain ⟨I, hI⟩ : ∃ I : Ideal (𝓞 F), I = Ideal.span {(M : 𝓞 F)} := ⟨_, rfl⟩
  haveI : Finite (𝓞 F ⧸ I) := Ideal.finiteQuotientOfFreeOfNeBot _ (by rw [hI]; simpa using M0)
  haveI : Fintype (𝓞 F ⧸ I) := Fintype.ofFinite _
  let mA : 𝓞 F →+ (𝓞 F ⧸ I) := (Ideal.Quotient.mk I).toAddMonoidHom
  let r : (𝓞 F ⧸ I) → 𝓞 F := Function.surjInv Ideal.Quotient.mk_surjective
  have hr : ∀ i, mA (r i) = i := Function.surjInv_eq _
  let x₀ : 𝓞 F → FiniteAdeles₄ F := fun c => AdelicIdempotent S' * algebraMap F (FiniteAdeles₄ F) ((c : F) / N)
  have x₀a : ∀ c c', x₀ (c + c') = x₀ c + x₀ c' := fun c c' => by
    simp only [x₀, map_add, add_div, mul_add]
  let x : (𝓞 F ⧸ I) → FiniteAdeles₄ F := fun i => x₀ (r i)
  have hx : ∀ i, ∀ v ∉ S', ev v (x i) = 0 := fun i v hv => by
    simp only [x, x₀]
    rw [map_mul, component_adelicIdempotent, if_neg hv, zero_mul]
  let χ : (FiniteAdeles₄ F)ˣ → 𝓞 F → ℂ := fun y c => (finiteAdeleAddChar ((y.val - y₀.val) * x₀ c) : ℂ)
  have hadd : ∀ y c c', χ y (c + c') = χ y c * χ y c' := fun y c c' => by
    simp only [χ]
    rw [x₀a, mul_add, finiteAddChar_add]
  have hper : ∀ y, AA k a y ≠ 0 → ∀ c, mA c = 0 → χ y c = 1 := fun y hy c hc => by
    have : c ∈ I := Ideal.Quotient.eq_zero_iff_mem.1 hc
    rw [hI] at this
    obtain ⟨c', rfl⟩ := Ideal.mem_span_singleton'.1 this
    have e : x₀ (c' * M) = (N₃ : FiniteAdeles₄ F) * (AdelicIdempotent S' * algebraMap F (FiniteAdeles₄ F) (c' : F)) := by
      simp only [x₀]
      have : (((c' * (M : 𝓞 F) : 𝓞 F) : F)) / N = N₃ * c' := by
        rw [hMd]
        push_cast
        field_simp
      rw [this, map_mul, map_natCast]
      ring
    have ho : AdelicIdempotent S' * algebraMap F (FiniteAdeles₄ F) (c' : F) ∈ IntegralFiniteAdeles₃ F := mul_mem (EE_mem_Ohat _) fun v => SymplecticTransfer.norm_toCompletion_integer_le_one c'
    simp only [χ]
    rw [e, sub_mul, sub_eq_add_neg, finiteAddChar_add, kill hS hC hL.1 hN y hy ho, finiteAddChar_neg_eq_one (kill hS hC hL.1 hN y₀ hy₀ ho), one_mul]
  let Dp : (FiniteAdeles₄ F)ˣ → Prop := fun y => ∃ o ∈ IntegralFiniteAdeles₃ F, (y.val - y₀.val) * AdelicIdempotent S' * (y₀⁻¹).val = N₂ * o
  have dp : ∀ y, (∀ c, χ y c = 1) → Dp y := fun y h => by
    set D' := (y.val - y₀.val) * AdelicIdempotent S' with hD'
    have m := hP (D' * algebraMap F (FiniteAdeles₄ F) (1 / (N : F))) fun c => by
      have e : algebraMap F (FiniteAdeles₄ F) (c : F) * (D' * algebraMap F (FiniteAdeles₄ F) (1 / (N : F))) = (y.val - y₀.val) * x₀ c := by
        simp only [x₀, hD']
        rw [div_eq_mul_one_div (c : F), map_mul]
        ring
      rw [e]
      exact Circle.ext (by simpa using h c)
    refine ⟨_, mul_mem m hD, ?_⟩
    have f : (C : FiniteAdeles₄ F) * Dn * N₂ * algebraMap F (FiniteAdeles₄ F) (1 / (N : F)) = 1 := by
      rw [← map_natCast (algebraMap F (FiniteAdeles₄ F)), ← map_natCast (algebraMap F (FiniteAdeles₄ F)), ← map_natCast (algebraMap F (FiniteAdeles₄ F)), ← map_mul, ← map_mul, ← map_mul]
      rw [show (C : F) * Dn * N₂ = N by rw [hNd]; push_cast; ring, mul_one_div_cancel N0, map_one]
    linear_combination (-D' * (y₀⁻¹).val) * f
  have hrec : ∀ y, Dp y → ∃ ρ ∈ R, AA k a y = ρ * AA k a y₀ := rec_all (R := R) Dp
    (fun v hv y h => by
      obtain ⟨ϖ, hϖ⟩ := ex_unif v
      exact (c3 v (s2 v hv) ϖ hϖ).2.1 y h)
    (fun v hv ϖ hϖ => by
      obtain ⟨-, -, f, -⟩ := c3 v (s2 v hv) ϖ hϖ
      have e : ((q v : ℝ) : ℂ) ^ k / ((q v : ℝ) : ℂ) = ((Ideal.absNorm v.asIdeal ^ (k - 1) : ℕ) : ℂ) := by
        have n : ((Ideal.absNorm v.asIdeal : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (mt Ideal.absNorm_eq_zero_iff.1 v.ne_bot)
        obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero k0.ne'
        simp only [q, Complex.ofReal_natCast, Nat.succ_eq_add_one, Nat.add_sub_cancel, Nat.cast_pow, pow_succ]
        field_simp
      refine ⟨lam v, ((q v : ℝ) : ℂ) ^ k / ((q v : ℝ) : ℂ) * ω (at1 v ϖ), (hR v (s1 v hv)).1,
        mul_mem (e ▸ natCast_mem R _) ((hR v (s1 v hv)).2 ϖ hϖ), fun y hy => ?_⟩
      have := f y
      rwa [hG v (s1 v hv) ϖ hϖ, ideleCoefficient_smul, if_pos hy] at this)
    (fun v hv ϖ y ⟨o, ho, e⟩ => ⟨o, ho, by rw [sub_mul, mul_inv_at1_mul_EE_of_notMem hv, ← sub_mul]; exact e⟩)
    (fun y hy h => ⟨1, one_mem _, by rw [one_mul]; exact base hL hC sS N₂0 hU₂ hlt hu₀ h hy⟩)
  let cd : ℂ := Fintype.card (𝓞 F ⧸ I)
  have cd0 : cd ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  let κ : ℂ := (cd * AA k a y₀)⁻¹
  let cc : (𝓞 F ⧸ I) → ℂ := fun i => κ * (finiteAdeleAddChar (-(y₀.val * x i)) : ℂ)
  have AAe : ∀ y, AA k (tr x cc a) y = κ * (∑ i, χ y (r i)) * AA k a y := fun y => by
    rw [AA_tr_eq_sum_psf_mul hS hC hL.1, Finset.mul_sum]
    refine congrArg (· * AA k a y) (Finset.sum_congr rfl fun i _ => ?_)
    simp only [cc, χ, mul_assoc]
    rw [← finiteAddChar_add]
    exact congrArg (fun t => κ * ((finiteAdeleAddChar t : Circle) : ℂ)) (by simp only [x]; ring)
  have sum1 : ∀ y, (∀ c, χ y c = 1) → (∑ i, χ y (r i)) = cd := fun y h => by
    simp [h, cd]
  refine ⟨S', TranslatesFixingSubgroup x K, tr x cc a, sS, lev_KK_of_subset hL sS hx, Cu_KK_tr hS hC x cc, Eg_tr_of_subset sS hG hx cc, fun y => ?_, y₀, ?_⟩
  · rw [AAe]
    by_cases hy : AA k a y = 0
    · simp [hy, zero_mem]
    by_cases hs : (∑ i, χ y (r i)) = 0
    · simp [hs, zero_mem]
    have h1 : ∀ c, χ y c = 1 := fun c => sub_eq_zero.1 ((mul_eq_zero.1 (orth mA r hr (χ y) (hadd y) (hper y hy) c)).resolve_left hs)
    obtain ⟨ρ, m, e⟩ := hrec y (dp y h1)
    rw [sum1 y h1, e]
    convert m using 1
    simp only [κ]
    field_simp
  · have h1 : ∀ c, χ y₀ c = 1 := fun c => by simp [χ]
    rw [AAe, sum1 y₀ h1]
    simp only [κ]
    field_simp
end SolubleTowers.UpperHalfPlaneAction
end
end
section
noncomputable section
namespace SolubleTowers.H
theorem in3 (hQ : CuspidalFourierExpansion) (hS : FourierSeriesBasicProperties) : CoefficientsOfHolomorphicFunction := SolubleTowers.UpperHalfPlaneAction.in3 hQ hS
theorem in4 (hS : FourierSeriesBasicProperties) (hA : StrongApproximationReduction) (hH : HkC) (hX : ExistsLevelSubgroup) (hE : HkE) : EigenformNormalization := SolubleTowers.UpperHalfPlaneAction.in4 hS hA hH hX hE
end SolubleTowers.H
end
end
