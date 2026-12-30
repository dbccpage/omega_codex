import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.SectionTwo.LemmasPart14.Part03
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.SectionTwo.LemmasPart14.Part08
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.SurfaceGroupCase.Cohomology.PowerSeriesEvaluation
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.FrattiniDescent.PowerSeriesTranslation

noncomputable section
namespace ProPGrothendieck.MotivicMarkedExtensions.G
open ProPGrothendieck.CuspidalExtension Multiplicative Function PadicInt ProPGrothendieck.IR TrivSqZeroExt
open ProPGrothendieck.MeasureValuedCocycles (Pf cy)
open scoped MvPowerSeries.WithPiTopology Classical
variable {p : ℕ} [hp : Fact p.Prime]
variable (p) in
def nmI : ℤ_[p] →+* ℂ_[p] := (algebraMap ℚ_[p] ℂ_[p]).comp Coe.ringHom
theorem continuous_nmI : Continuous (nmI p) := (continuous_algebraMap ℚ_[p] ℂ_[p]).comp continuous_subtype_val
theorem injective_nmI : Injective (nmI p) := (algebraMap ℚ_[p] ℂ_[p]).injective.comp Subtype.val_injective
theorem vv_continuous_hom_ext {h : ℕ} {M : Type} [CommMonoid M] [TopologicalSpace M] [T2Space M] {s t : PadicCoordinateGroup p h →* M} (a : Continuous s) (b : Continuous t)
    (e : ∀ i, s (ofAdd (Pi.single i 1)) = t (ofAdd (Pi.single i 1))) : s = t := by
  have d : DenseRange (Pi.map fun (_ : Fin h) (n : ℕ) => (n : ℤ_[p])) := DenseRange.piMap fun _ => PadicInt.denseRange_natCast
  have := d.equalizer (g := fun v => s (ofAdd v)) (h := fun v => t (ofAdd v)) (a.comp continuous_ofAdd) (b.comp continuous_ofAdd) (funext fun n => by
    have w : (ofAdd (Pi.map (fun (_ : Fin h) (n : ℕ) => (n : ℤ_[p])) n) : PadicCoordinateGroup p h) = ∏ i, (ofAdd (Pi.single i (1 : ℤ_[p]) : Fin h → ℤ_[p]) : PadicCoordinateGroup p h) ^ n i :=
      toAdd.injective (by ext j; simp [toAdd_prod, Pi.single_apply])
    simp only [comp, w, map_prod, map_pow, e])
  exact MonoidHom.ext fun y => congrFun this y.toAdd
variable {χ : PadicCoordinateGroup p 2 →* MvPowerSeries (Fin 2) ℤ_[p]}
theorem exists_dual_number_evaluation (un : IsUniversalCharacter₃ χ) {η : ℂ_[p]} (e : η ^ p ^ 1 = 1) : ∃ ev : MvPowerSeries (Fin 2) ℤ_[p] →+* DualNumber ℂ_[p], Continuous ev ∧ ev (MvPowerSeries.X 1) = DualNumber.eps ∧
    (∀ y : PadicCoordinateGroup p 2, (ev (χ y)).fst ^ p ^ 1 = 1 ∧ (ev (χ y)).snd = (ev (χ y)).fst * nmI p (y.toAdd 1)) ∧ (ev (χ (ofAdd (Pi.single 0 1)))).fst = η ∧ (ev (χ (ofAdd (Pi.single 1 1)))).fst = 1 := by
  obtain ⟨ev, c, hX⟩ := exists_continuous_eval_dualNumber (I := Fin 2) ![inl (η - 1), DualNumber.eps] (Fin.forall_fin_two.2 ⟨by simpa using norm_sub_one_lt_one_of_pow_prime_pow_eq_one₆ e, by simp⟩)
  have e0 : ev (χ (ofAdd (Pi.single 0 1))) = inl η := by
    rw [un.2, map_add, map_one, hX]
    ext <;> simp
  have e1 : ev (χ (ofAdd (Pi.single 1 1))) = 1 + DualNumber.eps := by
    rw [un.2, map_add, map_one, hX]; rfl
  let ω : PadicCoordinateGroup p 2 →* DualNumber ℂ_[p] := ev.toMonoidHom.comp χ
  have cω : Continuous ω := c.comp un.1
  let τ : PadicCoordinateGroup p 2 →* ℂ_[p] := (fstHom ℂ_[p] ℂ_[p] ℂ_[p]).toRingHom.toMonoidHom.comp ω
  have cτ : Continuous τ := TrivSqZeroExt.continuous_fst.comp cω
  have t1 : (powMonoidHom (p ^ 1)).comp τ = 1 := vv_continuous_hom_ext ((continuous_pow _).comp cτ) continuous_const (Fin.forall_fin_two.2 ⟨by
    change (ev (χ (ofAdd (Pi.single 0 1)))).fst ^ p ^ 1 = 1
    rw [e0, fst_inl, e], by
    change (ev (χ (ofAdd (Pi.single 1 1)))).fst ^ p ^ 1 = 1
    rw [e1]; simp⟩)
  let s2 : PadicCoordinateGroup p 2 →* DualNumber ℂ_[p] :=
    { toFun := fun y => inl (τ y) * (1 + inr (nmI p (y.toAdd 1)))
      map_one' := by simp
      map_mul' := fun x y => by
        ext
        · simp
        · simp; ring }
  have c2 : Continuous s2 := (TrivSqZeroExt.continuous_inl.comp cτ).mul (continuous_const.add (TrivSqZeroExt.continuous_inr.comp (continuous_nmI.comp ((continuous_apply 1).comp continuous_toAdd))))
  have w : ω = s2 := vv_continuous_hom_ext cω c2 (Fin.forall_fin_two.2 ⟨by
    change ev (χ (ofAdd (Pi.single 0 1))) = inl (ev (χ (ofAdd (Pi.single 0 1)))).fst * (1 + inr (nmI p ((Pi.single 0 1 : Fin 2 → ℤ_[p]) 1)))
    rw [e0]; simp, by
    change ev (χ (ofAdd (Pi.single 1 1))) = inl (ev (χ (ofAdd (Pi.single 1 1)))).fst * (1 + inr (nmI p ((Pi.single 1 1 : Fin 2 → ℤ_[p]) 1)))
    rw [e1]
    ext <;> simp⟩)
  refine ⟨ev, c, hX 1, fun y => ⟨DFunLike.congr_fun t1 y, ?_⟩, by rw [e0, fst_inl], by rw [e1]; simp⟩
  have := congrArg snd (DFunLike.congr_fun w y)
  change (ev (χ y)).snd = (inl (ev (χ y)).fst * (1 + inr (nmI p (y.toAdd 1))) : DualNumber ℂ_[p]).snd at this
  rw [this]; simp
section
variable {V : Type} [Group V] [TopologicalSpace V] [Pf V] (T : CuspidalExtension.ProPSurfaceGroup p 0 3 V) {l : V →* PadicCoordinateGroup p 2} {f : V → MvPowerSeries (Fin 2) ℤ_[p]}
theorem crossedHom_ext_c_zero_c_one {R : Type} [CommRing R] [TopologicalSpace R] [IsTopologicalRing R] [T2Space R] {ψ : V →* R} {f f' : V → R} (a : f ∈ ContinuousTwistedCocycles ψ) (b : f' ∈ ContinuousTwistedCocycles ψ)
    (e0 : f (T.c 0 (ofAdd 1)) = f' (T.c 0 (ofAdd 1))) (e1 : f (T.c 1 (ofAdd 1)) = f' (T.c 1 (ofAdd 1))) : f = f' :=
  funext (mem_closed_subgroup_of_tripod_marks_mem T ⟨⟨⟨{y | f y = f' y}, fun {x y} (u : f x = f' x) (v : f y = f' y) => show f (x * y) = f' (x * y) by rw [(continuous_and_cocycle_of_mem_Zc₂ a).2, (continuous_and_cocycle_of_mem_Zc₂ b).2, u, v]⟩,
    (twistedCocycle_one (continuous_and_cocycle_of_mem_Zc₂ a).2).trans (twistedCocycle_one (continuous_and_cocycle_of_mem_Zc₂ b).2).symm⟩, fun {x} (u : f x = f' x) => show f x⁻¹ = f' x⁻¹ by rw [twistedCocycle_inv (continuous_and_cocycle_of_mem_Zc₂ a).2, twistedCocycle_inv (continuous_and_cocycle_of_mem_Zc₂ b).2, u]⟩
    (isClosed_eq (continuous_and_cocycle_of_mem_Zc₂ a).1 (continuous_and_cocycle_of_mem_Zc₂ b).1) (Fin.forall_fin_two.2 ⟨e0, e1⟩))
def nmE (η : ℂ_[p]) (e : η ^ p ^ 1 = 1) : V →* ℂ_[p] where
  toFun y := η ^ (toZModPow 1 (nmL T y)).val
  map_one' := by rw [nmL_one, map_zero, ZMod.val_zero, pow_zero]
  map_mul' x y := by
    have : NeZero (p ^ 1) := ⟨pow_ne_zero _ hp.out.ne_zero⟩
    rw [nm_add, map_add, ZMod.val_add, ← pow_eq_pow_mod _ e, pow_add]
theorem continuous_nmE (η : ℂ_[p]) (e : η ^ p ^ 1 = 1) : Continuous (nmE T η e) := ((AbsoluteGenusZero.isLocallyConstant_toZModPow₅ 1).comp fun i : ZMod (p ^ 1) => η ^ i.val).continuous.comp (continuous_tripod_character T)
variable (un : IsUniversalCharacter₃ χ) (cl : Continuous l) (hl : ∀ k : Fin 2, l (T.c k.castSucc (ofAdd 1)) = ofAdd (Pi.single k 1)) (hf : f ∈ ContinuousTwistedCocycles (χ.comp l))
  (f0 : f (T.c 0 (ofAdd 1)) = 0) (f1 : f (T.c 1 (ofAdd 1)) = 1)
omit [Pf V] in
include un hl hf f1 in
theorem crossedHom_conj_c_one_eq_sub (q : V) : f (q * T.c 1 (ofAdd 1) * q⁻¹) = χ (l q) - MvPowerSeries.X 1 * f q := by
  have z : ∀ u v, f (u * v) = f u + χ (l u) * f v := (continuous_and_cocycle_of_mem_Zc₂ hf).2
  have iv : f q⁻¹ = -(χ (l q⁻¹) * f q) := twistedCocycle_inv (ψ := χ.comp l) z q
  have x1 : χ (l (T.c 1 (ofAdd 1))) = 1 + MvPowerSeries.X 1 := (congrArg χ (hl 1)).trans (un.2 1)
  have i1 : χ (l q) * χ (l q⁻¹) = 1 := by rw [← map_mul, ← map_mul, mul_inv_cancel, map_one, map_one]
  rw [z, z, iv, f1, map_mul, map_mul, x1]
  linear_combination (-(1 + MvPowerSeries.X 1) * f q) * i1
include cl hf f0 f1
theorem crossedHom_aut_eq_mul (κ : MulAut V) (cκ : Continuous κ) (k0 : κ (T.c 0 (ofAdd 1)) = T.c 0 (ofAdd 1)) (k1 : IsConj (T.c 1 (ofAdd 1)) (κ (T.c 1 (ofAdd 1)))) (z : V) :
    f (κ z) = f (κ (T.c 1 (ofAdd 1))) * f z := by
  have lk : l.comp κ.toMonoidHom = l := continuous_hom_ext_kc T (cl.comp cκ) cl (Fin.forall_fin_two.2 ⟨congrArg l k0, by
    obtain ⟨g, hg⟩ := isConj_iff.1 k1
    change l (κ (T.c 1 (ofAdd 1))) = l (T.c 1 (ofAdd 1))
    rw [← hg, map_mul, map_mul, map_inv, mul_comm, inv_mul_cancel_left]⟩)
  have m1 : f ∘ κ ∈ ContinuousTwistedCocycles (χ.comp l) := Submodule.subset_span ⟨(continuous_and_cocycle_of_mem_Zc₂ hf).1.comp cκ, fun u v => by
    change f (κ (u * v)) = f (κ u) + χ (l u) * f (κ v)
    rw [map_mul, (continuous_and_cocycle_of_mem_Zc₂ hf).2]
    exact congrArg (fun w => f (κ u) + χ w * f (κ v)) (DFunLike.congr_fun lk u)⟩
  exact congrFun (crossedHom_ext_c_zero_c_one T m1 (Submodule.smul_mem _ (f (κ (T.c 1 (ofAdd 1)))) hf) (by simp [k0, f0]) (by simp [f1])) z
theorem crossedHom_aut_pow_c_one_eq_pow (κ : MulAut V) (cκ : Continuous κ) (k0 : κ (T.c 0 (ofAdd 1)) = T.c 0 (ofAdd 1)) (k1 : IsConj (T.c 1 (ofAdd 1)) (κ (T.c 1 (ofAdd 1)))) (n : ℕ) :
    f ((κ ^ n) (T.c 1 (ofAdd 1))) = f (κ (T.c 1 (ofAdd 1))) ^ n := by
  induction n with
  | zero => rw [pow_zero, pow_zero, MulAut.one_apply, f1]
  | succ n ih => rw [pow_succ', MulAut.mul_apply, crossedHom_aut_eq_mul T cl hf f0 f1 κ cκ k0 k1, ih, pow_succ']
end
end ProPGrothendieck.MotivicMarkedExtensions.G
