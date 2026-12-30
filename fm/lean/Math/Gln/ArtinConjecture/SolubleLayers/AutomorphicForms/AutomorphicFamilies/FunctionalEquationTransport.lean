import Gln.ArtinConjecture.GaloisFields.Statements.EpsilonFactors.ContinuityPieces
set_option autoImplicit false
noncomputable section
namespace ArtinSoluble.X.Fr.FunctionalEquationTransport
open LocalCorrespondence Matrix MeasureTheory NumberField

local instance borelK (x : LF) : BorelSpace x.K := ⟨rfl⟩
local instance borelSpaceIntegralPoints (x : LF) (n) : BorelSpace (RamanujanSelberg.KO x.v n) := ⟨rfl⟩

structure Isom (x y : LF) where
  e : x.K ≃+* y.K
  norm : ∀ a, ‖e a‖ = ‖a‖
  val : ∀ a, Valued.v (e a) = Valued.v a
  q : x.q = y.q

namespace Isom
variable {x y : LF} (I : Isom x y) {n m : ℕ}

def symm : Isom y x := ⟨I.e.symm, fun a => by rw [← I.norm, I.e.apply_symm_apply], fun a => by rw [← I.val, I.e.apply_symm_apply], I.q.symm⟩
theorem cont : Continuous I.e := (AddMonoidHomClass.isometry_of_norm I.e I.norm).continuous
def add : x.K ≃ₜ+ y.K := ⟨I.e.toAddEquiv, I.cont, I.symm.cont⟩
def vec {ι : Type} : (ι → x.K) ≃ₜ (ι → y.K) := .piCongrRight fun _ => I.add.toHomeomorph
def g : x.G n →* y.G n := GeneralLinearGroup.map I.e.toRingHom
theorem g_val (a : x.G n) : (I.g a).val = a.val.map I.e := rfl
theorem g_inv (a : y.G n) : I.g (I.symm.g a) = a := Units.ext (Matrix.ext fun _ _ => I.e.apply_symm_apply _)
theorem g_cont : Continuous (I.g (n := n)) := Continuous.units_map _ (continuous_id.matrix_map I.cont)
theorem det_map (M : Matrix (Fin n) (Fin n) x.K) : (M.map I.e).det = I.e M.det := (I.e.map_det M).symm

theorem g_mem {a : x.G n} (h : a ∈ RamanujanSelberg.KO x.v n) : I.g a ∈ RamanujanSelberg.KO y.v n := by
  obtain ⟨a, rfl⟩ := h
  exact ⟨GeneralLinearGroup.map (I.e.toRingHom.restrict (x.v.adicCompletionIntegers x.F) (y.v.adicCompletionIntegers y.F) fun a h => (I.val a).trans_le h) a, Units.ext rfl⟩

def k (n) : RamanujanSelberg.KO x.v n ≃ₜ* RamanujanSelberg.KO y.v n :=
  ⟨⟨⟨fun a => ⟨_, I.g_mem a.2⟩, fun a => ⟨_, I.symm.g_mem a.2⟩, fun a => Subtype.ext (I.symm.g_inv a.1), fun a => Subtype.ext (I.g_inv a.1)⟩,
    fun a b => Subtype.ext (I.g.map_mul a.1 b.1)⟩, (I.g_cont.comp continuous_subtype_val).subtype_mk _, (I.symm.g_cont.comp continuous_subtype_val).subtype_mk _⟩

variable (D : Ms y)

def ms : Ms x where
  ψ := D.ψ.compAddMonoidHom I.e.toAddMonoidHom
  cont := D.cont.comp I.cont
  ne h := D.ne (DFunLike.ext _ _ (I.e.surjective.forall.2 fun a => DFunLike.congr_fun h a))
  dx := D.dx.map I.symm.add
  haar := have := D.haar; I.symm.add.isAddHaarMeasure_map _
  self := by
    have e (s) : D.dx.map I.symm.add s = D.dx (I.e.symm ⁻¹' s) := I.symm.add.toHomeomorph.measurableEmbedding.map_apply _ _
    rw [e, e, ← D.self]
    refine congrArg₂ (D.dx · * D.dx ·) (Set.ext fun a => iff_of_eq (congrArg (· ≤ (1 : ℝ)) (I.symm.norm a))) (Set.ext fun b => I.e.toEquiv.forall_congr fun a => ?_)
    change (‖a‖ ≤ 1 → D.ψ (I.e (a * I.e.symm b)) = 1) ↔ (‖I.e a‖ ≤ 1 → D.ψ (I.e a * b) = 1)
    rw [I.norm, I.e.map_mul, I.e.apply_symm_apply]
  ϖ := D.ϖ.map I.e.symm.toMonoidHom
  unif := (I.symm.val _).trans D.unif
  dk m := (D.dk m).map (I.symm.k m)
  haarK m := have := D.haarK m; (I.symm.k m).isHaarMeasure_map _

theorem ev_eq (W : y.G n → ℂ) (M) : LocalCorrespondence.ev (W ∘ I.g) M = LocalCorrespondence.ev W (M.map I.e) := by
  by_cases h : M.det = 0
  · rw [LocalCorrespondence.ev, LocalCorrespondence.ev, dif_neg (not_not.2 h), dif_neg (by simp [I.det_map, h])]
  · rw [LocalCorrespondence.ev, LocalCorrespondence.ev, dif_pos h, dif_pos (by simpa [I.det_map])]; exact congrArg W (Units.ext rfl)

theorem tilde_eq (W : y.G n → ℂ) : tilde (W ∘ I.g) = tilde W ∘ I.g := funext fun _ => I.ev_eq W _

theorem weylTranslate_transport (W : y.G n → ℂ) : partialLongWeylTranslate m (W ∘ I.g) = partialLongWeylTranslate m W ∘ I.g := funext fun a => (I.ev_eq W _).trans <| congrArg (LocalCorrespondence.ev W) <|
  (Matrix.map_mul (f := I.e.toRingHom)).trans (congrArg ((I.g a).val * ·) (Matrix.ext fun i j => by simp [apply_ite I.e]))

theorem unipotentQuotientIntegral_transport {f : y.G n → ℂ} {f'} (h : ∀ a, f' a = f (I.g a)) : iwasawaIntegral₂ (I.ms D) f' = iwasawaIntegral₂ D f := tsum_congr fun a => by
  obtain rfl : f' = f ∘ I.g := funext h
  refine congrArg₂ (· * ·) (by rw [I.q]) (((I.symm.k n).toHomeomorph.measurableEmbedding.integral_map _).trans
    (integral_congr_ae (.of_forall fun k => (I.ev_eq f _).trans (congrArg (LocalCorrespondence.ev f) (Matrix.ext fun i j => ?_)))))
  rw [map_apply, diagonal_mul, diagonal_mul, I.e.map_mul, Units.val_zpow_eq_zpow_val, Units.val_zpow_eq_zpow_val, map_zpow₀]
  exact congrArg₂ (· ^ a i * ·) (I.e.apply_symm_apply _) (I.e.apply_symm_apply _)

theorem int_eq {ι : Type} [Fintype ι] {f : (ι → y.K) → ℂ} {f' : (ι → x.K) → ℂ} (h : ∀ a, f' a = f (I.e ∘ a)) :
    (∫ a, f' a ∂.pi fun _ => (I.ms D).dx) = ∫ a, f a ∂.pi fun _ => D.dx := by
  have := D.haar
  have := (I.ms D).haar
  rw [← (measurePreserving_pi (fun _ : ι => D.dx) (fun _ => (I.ms D).dx) fun _ => ⟨I.symm.cont.measurable, rfl⟩).integral_comp I.symm.vec.measurableEmbedding]
  exact integral_congr_ae (.of_forall fun a => (h _).trans (congrArg f (funext fun _ => I.e.apply_symm_apply _)))

theorem zetaIntegral_transport (j) (W : y.G n → ℂ) (W' : y.G m → ℂ) : RankinSelbergIntegralLowerRank (I.ms D) j (W ∘ I.g) (W' ∘ I.g) = RankinSelbergIntegralLowerRank D j W W' := funext fun s => I.unipotentQuotientIntegral_transport D fun a => by
  rw [g_val, det_map, I.norm]
  refine congrArg (· * _ * _) (I.int_eq D fun u => (I.ev_eq W _).trans (congrArg _ (Matrix.ext fun i j => ?_)))
  simp only [blk, map_apply, of_apply, g_val]; split_ifs <;> simp

theorem zetaIntegral_equalRank_transport (W W' : y.G (n + 1) → ℂ) (φ) : RankinSelbergIntegralEqualRank (I.ms D) (W ∘ I.g) (W' ∘ I.g) (φ ∘ I.vec) = RankinSelbergIntegralEqualRank D W W' φ := funext fun s => I.unipotentQuotientIntegral_transport D fun a => by
  rw [g_val, det_map, I.norm]; rfl

theorem hat_eq (φ : (Fin n → y.K) → ℂ) : hat (I.ms D) (φ ∘ I.vec) = hat D φ ∘ I.vec := funext fun b => I.int_eq D fun a =>
  congrArg (fun t => φ (I.e ∘ a) * (D.ψ t : ℂ)) (I.e.toRingHom.map_dotProduct a b)

theorem exists_schwartzBruhat_transport_iff (P : ((Fin n → x.K) → ℂ) → Prop) : (∃ φ, IsLocallyConstant φ ∧ HasCompactSupport φ ∧ P φ) ↔
    ∃ φ : (Fin n → y.K) → ℂ, IsLocallyConstant φ ∧ HasCompactSupport φ ∧ P (φ ∘ I.vec) :=
  ⟨fun ⟨_, a, b, c⟩ => ⟨_, a.comp_continuous I.vec.symm.continuous, b.comp_homeomorph _, by simpa [Function.comp_def]⟩,
    fun ⟨_, a, b, c⟩ => ⟨_, a.comp_continuous I.vec.continuous, b.comp_homeomorph _, c⟩⟩

def Rel (σ : Irr x n) (τ : Irr y n) : Prop := ∃ T : σ.V ≃ₗ[ℂ] τ.V, ∀ a v, T (σ.π a v) = τ.π (I.g a) (T v)

theorem exists_rel (τ : Irr y n) : ∃ σ, I.Rel σ τ :=
  have e : Subrepresentation (τ.π.comp I.g) ≃o Subrepresentation τ.π :=
    ⟨⟨fun S => ⟨S.1, fun a => by rw [← I.g_inv a]; exact S.2 _⟩, fun S => ⟨S.1, fun a => S.2 (I.g a)⟩, fun _ => rfl, fun _ => rfl⟩, .rfl⟩
  ⟨⟨τ.V, τ.π.comp I.g, fun a => (τ.smooth a).preimage I.g_cont, e.isSimpleOrder_iff.2 τ.irr⟩, .refl _ _, fun _ _ => rfl⟩

variable {I} {σ : Irr x n} {τ : Irr y n} {σ' : Irr x m} {τ' : Irr y m}

theorem Rel.symm : I.Rel σ τ → I.symm.Rel τ σ := fun ⟨T, h⟩ => ⟨T.symm, fun a v => T.injective (by rw [h, g_inv, T.apply_symm_apply, T.apply_symm_apply])⟩

theorem Rel.comp_mem_whittakerModel (r : I.Rel σ τ) {ψ : AddChar y.K Circle} {ψ' : AddChar x.K Circle} (e : ∀ a, ψ' a = ψ (I.e a)) {W} (h : W ∈ τ.Wh ψ) : W ∘ I.g ∈ σ.Wh ψ' := by
  obtain ⟨T, r⟩ := r
  obtain ⟨Λ, v, h, rfl⟩ := h
  refine ⟨Λ ∘ₗ T.toLinearMap, T.symm v, fun u t d b => ?_, funext fun a => by simp [r]⟩
  refine ((congrArg Λ (r u b)).trans (h _ (t.map I.e) (fun i => (congrArg I.e (d i)).trans I.e.map_one) _)).trans ?_
  simp only [e, map_sum, apply_ite I.e, I.e.map_zero]; rfl

theorem Rel.wh (r : I.Rel σ τ) (ψ : AddChar y.K Circle) (ψ' : AddChar x.K Circle) (e : ∀ a, ψ' a = ψ (I.e a)) : σ.Wh ψ' = (· ∘ I.g) '' τ.Wh ψ :=
  Set.Subset.antisymm (fun W h => ⟨_, r.symm.comp_mem_whittakerModel (fun a => ((e _).trans (congrArg ψ (I.e.apply_symm_apply a))).symm) h, funext fun a => congrArg W (I.symm.g_inv a)⟩)
    (Set.image_subset_iff.2 fun _ => r.comp_mem_whittakerModel e)

theorem Rel.cc (r : I.Rel σ τ) {ω} (h : τ.IsCentralCharacter ω) : ∃ ω', σ.IsCentralCharacter ω' ∧ ω' (-1) = ω (-1) := by
  obtain ⟨T, r⟩ := r
  refine ⟨ω.comp (Units.map I.e.toMonoidHom), fun z v => T.injective ?_, congrArg ω (Units.ext I.e.map_neg_one)⟩
  rw [r, T.map_smul, MonoidHom.comp_apply, ← h]
  exact congrArg (τ.π · _) (Units.ext (Matrix.ext fun i j => by simp only [g_val, RamanujanSelberg.blockScalarDiagonal, map_apply, diagonal_apply]; split_ifs <;> simp))

theorem le_iff (r : I.Rel σ τ) (r' : I.Rel σ' τ') (P Pd ε) : LocalCorrespondence.HasLocalLAndEpsilonFactors (I.ms D) σ σ' P Pd ε ↔ LocalCorrespondence.HasLocalLAndEpsilonFactors D τ τ' P Pd ε := by
  have key {A B : _ → Prop} (h : ∀ (ω : x.Kˣ →* ℂˣ) (ω' : y.Kˣ →* ℂˣ), ω (-1) = ω' (-1) → (A ω ↔ B ω')) : (∀ ω, σ'.IsCentralCharacter ω → A ω) ↔ ∀ ω, τ'.IsCentralCharacter ω → B ω :=
    ⟨fun k _ c => let ⟨_, c, e⟩ := r'.cc c; (h _ _ e).1 (k _ c), fun k _ c => let ⟨_, c, e⟩ := r'.symm.cc c; (h _ _ e.symm).2 (k _ c)⟩
  have fe : HasLocalFactors x = HasLocalFactors y := by unfold HasLocalFactors LocalCorrespondence.Quot; rw [I.q]
  have a := r.wh D.ψ (I.ms D).ψ fun _ => rfl
  have b := r'.wh D.ψ⁻¹ (I.ms D).ψ⁻¹ fun a => congrArg D.ψ (I.e.map_neg a)
  refine key fun ω ω' e => and_congr ?_ (forall₃_congr ?_)
  · simp only [fe, e, a, b, Set.exists_mem_image, tilde_eq, weylTranslate_transport, zetaIntegral_transport]
  · rintro k rfl rfl
    simp only [fe, e, a, b, Set.exists_mem_image, tilde_eq, I.exists_schwartzBruhat_transport_iff, hat_eq, zetaIntegral_equalRank_transport]

theorem eps_eq (r : I.Rel σ τ) (r' : I.Rel σ' τ') (s) : ArtinGalois.AutomorphicHeckeAnalysis.FamilyMeanLocalValue.rankinSelbergEpsilon (I.ms D) σ σ' s = ArtinGalois.AutomorphicHeckeAnalysis.FamilyMeanLocalValue.rankinSelbergEpsilon D τ τ' s := by
  have a : LocalCorrespondence.HasLocalLAndEpsilonFactors (I.ms D) σ σ' = LocalCorrespondence.HasLocalLAndEpsilonFactors D τ τ' := funext₃ fun _ _ _ => propext (le_iff D r r' _ _ _)
  have b : ArtinGalois.EllipticWhittakerLocal.IsNormalizedLocalFactors x = ArtinGalois.EllipticWhittakerLocal.IsNormalizedLocalFactors y := by unfold ArtinGalois.EllipticWhittakerLocal.IsNormalizedLocalFactors; rw [I.q]
  classical exact congrArg₂ (fun A B : _ → _ → _ → Prop => if h : ∃ P Pd ε : ℂ → ℂ, A P Pd ε ∧ B P Pd ε then h.choose_spec.choose_spec.choose s else 0) a b

end Isom

theorem exists_isom {k : Type} [Field k] [NumberField k] (c : k ≃+* k) {v w : RamanujanSelberg.Pl k} (h : AutomorphicRepresentationsGL.Over c v w) :
    ∃ I : Isom (lf v) (lf w), ∀ a : k, I.e (algebraMap k _ a) = algebraMap k _ (c a) := by
  obtain ⟨e, i, r⟩ := h.equiv
  have n := i.norm_map_of_map_zero e.map_zero
  have key {v : RamanujanSelberg.Pl k} {a b : v.adicCompletion k} : ‖a‖ = ‖b‖ ↔ Valued.v a = Valued.v b := by
    rw [le_antisymm_iff, le_antisymm_iff, Valued.toNormedField.norm_le_iff, Valued.toNormedField.norm_le_iff]
  have val (v : RamanujanSelberg.Pl k) (b : k) : Valued.v (AdelicSymplecticBasics.toV v b) = v.valuation k b := v.valuedAdicCompletion_eq_valuation' b
  refine ⟨⟨e, n, fun a => ?_, Nat.cast_injective (R := ℝ) h.residue_card_eq_of_over.symm⟩, r⟩
  obtain ⟨b, hb⟩ := v.valuation_surjective k (Valued.v a)
  rw [← hb, ← h.val, ← val, ← r]
  exact key.1 ((n _).trans ((n _).trans (key.2 ((val v b).trans hb))).symm)

theorem conjPl_iff {k : Type} [Field k] [NumberField k] [IsCMField k] {v w : RamanujanSelberg.Pl k} : UnitaryTraceFormula.IsConjugatePlace w v ↔ AutomorphicRepresentationsGL.Over (IsCMField.complexConj k).toRingEquiv v w :=
  ⟨fun h a => (h _ a (IsCMField.complexConj_apply_apply k a).symm).symm, fun h a b e => ((h b).trans (iff_of_eq (congrArg (· ∈ w.asIdeal)
    (RingOfIntegers.ext ((congrArg (IsCMField.complexConj k) e).trans (IsCMField.complexConj_apply_apply k a)))))).symm⟩

theorem _root_.ArtinSoluble.X.Fr.functionalEquation_transport : ArtinGalois.AutomorphicHeckeAnalysis.EpsilonContinuityPieces.EpsilonFactorConjugateTransport := fun k _ _ w D N τ => by
  have ex : ∃ v, UnitaryTraceFormula.IsConjugatePlace w v := ⟨_, conjPl_iff.2 (AutomorphicRepresentationsGL.over_placeTransport _ w)⟩
  obtain ⟨I, h⟩ := exists_isom _ (conjPl_iff.1 (show UnitaryTraceFormula.IsConjugatePlace w (ArtinGalois.PW.conjOf w) by rw [ArtinGalois.PW.conjOf, dif_pos ex]; exact ex.choose_spec))
  obtain ⟨σ, r⟩ := I.exists_rel τ
  refine ⟨I.ms D, σ, fun _ _ _ ⟨e, T, c, a, t⟩ s => ?_⟩
  obtain rfl : e = I.e := DFunLike.coe_injective (((ArtinGalois.PW.conjOf w).denseRange_algebraMap k).equalizer c I.cont (funext fun x => (a x).trans (h x).symm))
  exact (Isom.eps_eq D r ⟨T, t⟩ s).symm

end ArtinSoluble.X.Fr.FunctionalEquationTransport
