import Gln.Functoriality.SmallRank.HeckeAlgebras.DegreeShiftingUnramified.Defs
import Gln.Functoriality.SmallRank.Adeles.UnitaryU22.SkewLatticeBounds
open NumberField Matrix
open scoped Classical
open UnitaryLift (cP)
open AdelicSymplecticBasics (Pl)
open TameTaylorWilesSystems (Fv)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace MiddleDegreeVanishing
namespace VH
open _root_.ArithmeticGroupCohomology hiding DegOne FintzenShinPair FintzenShinPairExists₂ ResMap SiegelStratumEmbedding₂ ParabolicLocalCoordinates BlocksU PsiEx2
open _root_.ArithmeticGroupCohomology.SiegelIntegralityBlocks
open UnramifiedIntegralLevel
open UniformisedCompactification.AdelicMatrixBounds
namespace SkewHermitianLatticeUnramified
variable {F : Type} [Field F] [NumberField F]
theorem toIntW_add {w : Pl F} {x y : Fv w} (hx : Valued.v x ≤ 1) (hy : Valued.v y ≤ 1) :
    toIntW (x + y) = toIntW x + toIntW y := by
  refine Subtype.ext ?_
  rw [toIntW_coe (Valuation.map_add_le _ hx hy)]
  exact (congrArg₂ (· + ·) (toIntW_coe hx) (toIntW_coe hy)).symm
theorem toIntW_self {w : Pl F} (x : LocalIntegers w) : toIntW (x : Fv w) = x :=
  Subtype.ext (toIntW_coe x.2)
variable [IsCMField F]
section
variable {k l m : ℕ} {wl : Fin (k + 1) → Pl F} {M : GLa F 2} {U₀ : AddSubgroup (Matrix (Fin 2) (Fin 2) (Fv (wl 0)))}
  {κ₀ : Matrix (Fin 2) (Fin 2) (Fv (wl 0)) → Fin (commonResidueDegree F l) → Matrix (Fin 2) (Fin 2) (ZMod (l ^ m))}
  {κ : ∀ i, LocalIntegers (wl i) →+ (Fin (commonResidueDegree F l) → ZMod (l ^ m))}
theorem skewLatticeCoords_add (hL : IsBasePlaceLevelData (wl 0) l m (commonResidueDegree F l) U₀ κ₀) {c c' : Matrix (Fin 2) (Fin 2) F} (h : c ∈ skewLatticeGroup wl M U₀)
    (h' : c' ∈ skewLatticeGroup wl M U₀) : skewLatticeCoords wl κ κ₀ M (c + c') = skewLatticeCoords wl κ κ₀ M c + skewLatticeCoords wl κ κ₀ M c' := by
  funext ⟨i, s⟩
  by_cases hi : i = 0
  · subst hi
    simp only [skewLatticeCoords, if_true, Pi.add_apply]
    rw [localTMatrix_add, hL.add _ h.2.2 _ h'.2.2, Pi.add_apply]
  · simp only [skewLatticeCoords, if_neg hi, Pi.add_apply]
    refine Matrix.ext fun a b => ?_
    simp only [Matrix.of_apply, Matrix.add_apply]
    rw [localTMatrix_add, Matrix.add_apply, toIntW_add (h.2.1 _ a b) (h'.2.1 _ a b), map_add, Pi.add_apply]
theorem skewLatticeCoords_zero (hL : IsBasePlaceLevelData (wl 0) l m (commonResidueDegree F l) U₀ κ₀) : skewLatticeCoords wl κ κ₀ M 0 = 0 := by
  have h := skewLatticeCoords_add (κ := κ) hL (skewLatticeGroup wl M U₀).zero_mem (skewLatticeGroup wl M U₀).zero_mem
  rw [add_zero] at h
  exact left_eq_add.1 h
theorem skewLatticeCoords_nsmul (hL : IsBasePlaceLevelData (wl 0) l m (commonResidueDegree F l) U₀ κ₀) {c : Matrix (Fin 2) (Fin 2) F} (h : c ∈ skewLatticeGroup wl M U₀)
    (n : ℕ) : skewLatticeCoords wl κ κ₀ M (n • c) = n • skewLatticeCoords wl κ κ₀ M c := by
  induction n with
  | zero => simpa using skewLatticeCoords_zero hL
  | succ n ih => rw [succ_nsmul, succ_nsmul, skewLatticeCoords_add hL ((skewLatticeGroup wl M U₀).nsmul_mem h n) h, ih]
theorem skewLatticeCoords_pow_smul_eq_zero (hL : IsBasePlaceLevelData (wl 0) l m (commonResidueDegree F l) U₀ κ₀) {h : Matrix (Fin 2) (Fin 2) F} (hh : h ∈ skewLatticeGroup wl M U₀) :
    skewLatticeCoords wl κ κ₀ M ((l ^ m : ℕ) • h) = 0 := by
  rw [skewLatticeCoords_nsmul hL hh]
  funext p
  refine Matrix.ext fun a b => ?_
  simp [nsmul_eq_mul]
theorem base_coords_eq_zero_of_skewLatticeCoords_eq_zero {c : Matrix (Fin 2) (Fin 2) F} (h0 : skewLatticeCoords wl κ κ₀ M c = 0) : κ₀ (localTMatrix (wl 0) M c) = 0 :=
  funext fun s => by simpa [skewLatticeCoords] using congrFun h0 (0, s)
theorem valuation_le_of_skewLatticeCoords_eq_zero (hL : IsBasePlaceLevelData (wl 0) l m (commonResidueDegree F l) U₀ κ₀) (hlv : Valued.v (l : Fv (wl 0)) = WithZero.exp (-1 : ℤ))
    (hκ : ∀ i, IsCoordinateModPower l (wl i) m (κ i)) {c : Matrix (Fin 2) (Fin 2) F} (hc : c ∈ skewLatticeGroup wl M U₀)
    (h0 : skewLatticeCoords wl κ κ₀ M c = 0) (i : Fin (k + 1)) (a b : Fin 2) :
    Valued.v (localTMatrix (wl i) M c a b) ≤ WithZero.exp (-(m : ℤ)) := by
  by_cases hi : i = 0
  · subst hi
    have h2 := hL.int _ ((hL.ker _ hc.2.2).1 (base_coords_eq_zero_of_skewLatticeCoords_eq_zero h0)) a b
    have e : Valued.v ((l : Fv (wl 0)) ^ m) = WithZero.exp (-(m : ℤ)) := by
      rw [map_pow, hlv, ← WithZero.exp_nsmul]; simp
    have hne : Valued.v ((l : Fv (wl 0)) ^ m) ≠ 0 := by rw [e]; exact WithZero.exp_ne_zero
    rw [Matrix.smul_apply, smul_eq_mul, map_mul, map_inv₀] at h2
    rw [← e]
    exact (inv_mul_le_one₀ (zero_lt_iff.2 hne)).1 h2
  · have h1 : κ i (toIntW (localTMatrix (wl i) M c a b)) = 0 := funext fun s => by
      simpa [skewLatticeCoords, hi] using congrFun (congrFun (congrFun h0 (i, s)) a) b
    have h2 := ((hκ i).2 _).1 h1
    rwa [toIntW_coe (hc.2.1 _ a b)] at h2
theorem exists_eq_pow_smul_of_skewLatticeCoords_eq_zero (hl : l.Prime) (hdeg : ∀ w : Pl F, (l : 𝓞 F) ∈ w.asIdeal → DegOne l w ∧ cP w ≠ w)
    (hall : ∀ w : Pl F, (l : 𝓞 F) ∈ w.asIdeal → ∃ i, w = wl i ∨ w = cP (wl i))
    (hwl0 : (l : 𝓞 F) ∈ (wl 0).asIdeal) (hκ : ∀ i, IsCoordinateModPower l (wl i) m (κ i))
    (hL : IsBasePlaceLevelData (wl 0) l m (commonResidueDegree F l) U₀ κ₀) {c : Matrix (Fin 2) (Fin 2) F} (hc : c ∈ skewLatticeGroup wl M U₀)
    (h0 : skewLatticeCoords wl κ κ₀ M c = 0) : ∃ h ∈ skewLatticeGroup wl M U₀, c = (l ^ m : ℕ) • h := by
  have hNF : ((l ^ m : ℕ) : F) ≠ 0 := by exact_mod_cast (pow_pos hl.pos m).ne'
  obtain ⟨h, hh⟩ : ∃ h, h = ((l ^ m : ℕ) : F)⁻¹ • c := ⟨_, rfl⟩
  have hc_eq : c = (l ^ m : ℕ) • h := by
    refine Matrix.ext fun a b => ?_
    simp only [hh, Matrix.smul_apply, smul_eq_mul, nsmul_eq_mul]
    rw [mul_inv_cancel_left₀ hNF]
  have hent : ∀ w a b, localTMatrix w M c a b = ((l ^ m : ℕ) : Fv w) * localTMatrix w M h a b := fun w a b => by
    have := congrFun (congrFun (tmw_map_nsmul w M h (l ^ m)) a) b
    rw [← hc_eq] at this
    rw [this, Matrix.smul_apply, nsmul_eq_mul]
  have hsk : hᴴ = -h := by
    rw [hh, conjTranspose_smul, hc.1, smul_neg]
    simp
  have hlw : ∀ w : Pl F, (l : 𝓞 F) ∈ w.asIdeal → Valued.v ((l ^ m : ℕ) : Fv w) = WithZero.exp (-(m : ℤ)) :=
    fun w hw => by
      rw [Nat.cast_pow, map_pow, (hdeg w hw).1.2.2, ← WithZero.exp_nsmul]; simp
  have hsm := valuation_le_of_skewLatticeCoords_eq_zero hL (hdeg _ hwl0).1.2.2 hκ hc h0
  have hint : ∀ w a b, Valued.v (localTMatrix w M h a b) ≤ 1 := fun w a b => by
    by_cases hw : (l : 𝓞 F) ∈ w.asIdeal
    · have hs : Valued.v (localTMatrix w M c a b) ≤ WithZero.exp (-(m : ℤ)) := by
        obtain ⟨i, e | e⟩ := hall w hw
        · subst e; exact hsm i a b
        · subst e; rw [valued_tmw_cP_swap_of_skew M hc.1]; exact hsm i b a
      rw [hent, map_mul, hlw w hw] at hs
      exact le_of_mul_le_mul_left (a := WithZero.exp (-(m : ℤ))) (by rw [mul_one]; exact hs) (zero_lt_iff.2 WithZero.exp_ne_zero)
    · have := hc.2.1 w a b
      rw [hent, map_mul, Nat.cast_pow, map_pow, v_l_off hw, one_pow, one_mul] at this
      exact this
  refine ⟨h, ⟨hsk, hint, ?_⟩, hc_eq⟩
  have h2 := (hL.ker _ hc.2.2).1 (base_coords_eq_zero_of_skewLatticeCoords_eq_zero h0)
  have hne : (l : Fv (wl 0)) ^ m ≠ 0 := fun e => by
    have := hlw _ hwl0
    rw [Nat.cast_pow, e, map_zero] at this
    exact WithZero.exp_ne_zero this.symm
  have h3 : ((l : Fv (wl 0)) ^ m)⁻¹ • localTMatrix (wl 0) M c = localTMatrix (wl 0) M h := by
    refine Matrix.ext fun a b => ?_
    rw [Matrix.smul_apply, hent, smul_eq_mul, Nat.cast_pow, inv_mul_cancel_left₀ hne]
  rwa [h3] at h2
theorem skewLatticeCoords_surjOn (hinj : Function.Injective wl) (hconj : ∀ i j, wl i ≠ cP (wl j))
    (hκ : ∀ i, IsCoordinateModPower l (wl i) m (κ i)) (hL : IsBasePlaceLevelData (wl 0) l m (commonResidueDegree F l) U₀ κ₀)
    (t : Fin (k + 1) × Fin (commonResidueDegree F l) → Matrix (Fin 2) (Fin 2) (ZMod (l ^ m))) :
    ∃ c ∈ skewLatticeGroup wl M U₀, skewLatticeCoords wl κ κ₀ M c = t := by
  obtain ⟨B₀, hB, hκ₀⟩ := hL.surj fun s => t (0, s)
  choose x hx using fun (i : Fin (k + 1)) (a b : Fin 2) => (hκ i).1 fun s => t (i, s) a b
  obtain ⟨W, hW0, hWi⟩ : ∃ W : ∀ i, Matrix (Fin 2) (Fin 2) (Fv (wl i)), W 0 = B₀ ∧
      ∀ i, i ≠ 0 → ∀ a b, W i a b = (x i a b : Fv (wl i)) := by
    refine ⟨fun i => if h : i = 0 then h.symm ▸ B₀ else Matrix.of fun a b => (x i a b : Fv (wl i)),
      by simp, fun i hi a b => ?_⟩
    simp [hi]
  have hWint : ∀ i a b, Valued.v (W i a b) ≤ 1 := fun i a b => by
    by_cases hi : i = 0
    · subst hi; rw [hW0]; exact hL.int _ hB a b
    · rw [hWi i hi]; exact (x i a b).2
  obtain ⟨X, E, h⟩ := bd_ex M (Finset.univ.image wl)
  have hsk : (Wad wl W - (Wad wl W)ᴴ)ᴴ = -(Wad wl W - (Wad wl W)ᴴ) := by
    rw [conjTranspose_sub, conjTranspose_conjTranspose, neg_sub]
  have hT : ∀ w, EntriesValuationLe₃ w (Wad wl W - (Wad wl W)ᴴ) 1 := fun w =>
    (Wad_int hinj W hWint w).sub (Wad_int hinj W hWint _).conj
  obtain ⟨c, hcsk, hcint, Sm, hSm, hsmall⟩ := approxT h hsk hT (2 * m + 1)
  have hloc : ∀ i, ∃ S : Matrix (Fin 2) (Fin 2) (Fv (wl i)),
      (∀ a b, Valued.v (S a b) ≤ WithZero.exp (-(2 * m + 1 : ℤ))) ∧ localTMatrix (wl i) M c = W i + S := fun i => by
    refine ⟨Sm.map (AutomorphicRepresentationsGL.ev (wl i)), fun a b => ?_, Matrix.ext fun a b => ?_⟩
    · have := hsmall (wl i) (h.sub (Finset.mem_image_of_mem _ (Finset.mem_univ _))) a b
      have e : -(2 * m + 1 : ℤ) = -((2 * m + 1 : ℕ) : ℤ) := by push_cast; ring
      rw [e]; exact this
    · show AutomorphicRepresentationsGL.ev (wl i) (inverseCongruenceMatrix M c a b) = W i a b + AutomorphicRepresentationsGL.ev (wl i) (Sm a b)
      rw [hSm, Matrix.add_apply, map_add, skew_self hinj hconj]
  have hU : localTMatrix (wl 0) M c ∈ U₀ ∧ κ₀ (localTMatrix (wl 0) M c) = fun s => t (0, s) := by
    obtain ⟨S, hS, e⟩ := hloc 0
    obtain ⟨s1, s2⟩ := hL.small S hS
    rw [e, hW0]
    exact ⟨U₀.add_mem hB s1, by rw [hL.add _ hB _ s1, hκ₀, s2, add_zero]⟩
  refine ⟨c, ⟨hcsk, hcint, hU.1⟩, ?_⟩
  funext ⟨i, s⟩
  by_cases hi : i = 0
  · subst hi
    simpa [skewLatticeCoords] using congrFun hU.2 s
  · simp only [skewLatticeCoords, if_neg hi]
    obtain ⟨S, hS, e⟩ := hloc i
    have hle : WithZero.exp (-(2 * m + 1 : ℤ)) ≤ WithZero.exp (-(m : ℤ)) := WithZero.exp_le_exp.2 (by omega)
    have hle1 : WithZero.exp (-(m : ℤ)) ≤ 1 := by
      rw [← WithZero.exp_zero, WithZero.exp_le_exp]; omega
    refine Matrix.ext fun a b => ?_
    have hS1 : Valued.v (S a b) ≤ 1 := ((hS a b).trans hle).trans hle1
    have hS0 : κ i (toIntW (S a b)) = 0 := ((hκ i).2 _).2 (by rw [toIntW_coe hS1]; exact (hS a b).trans hle)
    rw [Matrix.of_apply, e, Matrix.add_apply, toIntW_add (hWint i a b) hS1, map_add, hS0, add_zero, hWi i hi,
      toIntW_self, hx]
end
end SkewHermitianLatticeUnramified
open SkewHermitianLatticeUnramified
theorem lattSkewU (hR : ResMap) (hS : _root_.ArithmeticGroupCohomology.AdditiveStrongApproximation₂) (hF : _root_.ArithmeticGroupCohomology.FracFG) : SkewLatticeUnramified := by
  intro F _ _ _ l m k wl M U₀ κ₀ κ hl _ _ hdeg hover hall hinj hconj hκ hL
  exact ⟨skewLatticeGroup_fg wl M U₀, fun t => skewLatticeCoords_surjOn hinj hconj hκ hL t, fun c hc c' hc' => skewLatticeCoords_add hL hc hc',
    fun c hc => ⟨fun h0 => exists_eq_pow_smul_of_skewLatticeCoords_eq_zero hl hdeg hall (hover 0) hκ hL hc h0, by
      rintro ⟨h, hh, rfl⟩
      exact skewLatticeCoords_pow_smul_eq_zero hL hh⟩⟩
end VH
end MiddleDegreeVanishing
