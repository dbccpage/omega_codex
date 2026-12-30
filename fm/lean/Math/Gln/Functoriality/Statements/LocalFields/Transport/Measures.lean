import Gln.Functoriality.Statements.LocalFields.Transport.Defs
import Gln.Functoriality.SmallRank.Adeles.AdelicGroups.LocalField
open Matrix MeasureTheory
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.style.haveILetI false
noncomputable section
namespace LocalFieldTransport
namespace MeasureDataTransport
variable {k : LocalLanglandsLocalField.LF} {x : LocalCorrespondence.LF}

theorem mem_map {R L : Type} [CommRing R] [Field L] (f : R →+* L) (hf : Function.Injective f) (m : ℕ)
    (g : GL (Fin m) L) : g ∈ (GeneralLinearGroup.map (n := Fin m) f).range ↔
      (∀ i j, g.val i j ∈ Set.range f) ∧ ∀ i j, (g⁻¹).val i j ∈ Set.range f := by
  constructor
  · rintro ⟨h, rfl⟩
    refine ⟨fun i j => ⟨h.val i j, rfl⟩, fun i j => ?_⟩
    rw [← map_inv]
    exact ⟨(h⁻¹).val i j, rfl⟩
  · rintro ⟨a, b⟩
    choose A hA using a
    choose B hB using b
    have eA : (Matrix.of A).map f = g.val := Matrix.ext fun i j => hA i j
    have eB : (Matrix.of B).map f = (g⁻¹).val := Matrix.ext fun i j => hB i j
    have inj : Function.Injective fun M : Matrix (Fin m) (Fin m) R => M.map f := Matrix.map_injective hf
    refine ⟨⟨Matrix.of A, Matrix.of B, inj ?_, inj ?_⟩, Units.ext eA⟩
    · show (Matrix.of A * Matrix.of B).map f = (1 : Matrix _ _ _).map f
      rw [Matrix.map_mul, eA, eB, Units.mul_inv, Matrix.map_one _ (map_zero _) (map_one _)]
    · show (Matrix.of B * Matrix.of A).map f = (1 : Matrix _ _ _).map f
      rw [Matrix.map_mul, eA, eB, Units.inv_mul, Matrix.map_one _ (map_zero _) (map_one _)]

theorem mem_maximalCompact_iff_entries_integral (m : ℕ) (g : k.G m) : g ∈ k.IntegralGeneralLinear m ↔ (∀ i j, g.val i j ∈ k.O) ∧ ∀ i j, (g⁻¹).val i j ∈ k.O := by
  have := mem_map k.O.subtype Subtype.val_injective m g
  simpa [LocalLanglandsLocalField.LF.IntegralGeneralLinear] using this

theorem mem_maximalCompact_iff_norm_le_one (m : ℕ) (g : x.G m) : g ∈ RamanujanSelberg.KO x.v m ↔ (∀ i j, ‖g.val i j‖ ≤ 1) ∧ ∀ i j, ‖(g⁻¹).val i j‖ ≤ 1 := by
  have := mem_map (x.v.adicCompletionIntegers x.F).subtype Subtype.val_injective m g
  have h : ∀ a : x.K, a ∈ Set.range (x.v.adicCompletionIntegers x.F).subtype ↔ ‖a‖ ≤ 1 := fun a => by
    rw [← SymplecticTransfer.mem_int_iff]
    exact ⟨fun ⟨b, e⟩ => e ▸ b.2, fun b => ⟨⟨a, b⟩, rfl⟩⟩
  simp only [h] at this
  exact this

variable (T : Tr k x)

theorem gm_mem (m : ℕ) (g : k.G m) : T.gm m g ∈ RamanujanSelberg.KO x.v m ↔ g ∈ k.IntegralGeneralLinear m := by
  have e : ∀ (h : k.G m) i j, (T.gm m h).val i j = T.c (h.val i j) := fun _ _ _ => rfl
  rw [mem_maximalCompact_iff_norm_le_one, mem_maximalCompact_iff_entries_integral, ← map_inv]
  simp only [e, T.int]

def kE (m : ℕ) : k.IntegralGeneralLinear m ≃ₜ* RamanujanSelberg.KO x.v m :=
  { toFun := fun g => ⟨T.gm m g.1, (gm_mem T m _).2 g.2⟩
    invFun := fun h => ⟨T.mg m h.1, (gm_mem T m _).1 (by rw [T.glMap_glInverse]; exact h.2)⟩
    left_inv := fun g => Subtype.ext (T.mg_gm_eq_self _)
    right_inv := fun h => Subtype.ext (T.glMap_glInverse _)
    map_mul' := fun a b => Subtype.ext (map_mul (T.gm m) _ _)
    continuous_toFun := (T.gm_cont.comp continuous_subtype_val).subtype_mk _
    continuous_invFun := (T.continuous_mg.comp continuous_subtype_val).subtype_mk _ }

def cE : k.K ≃ₜ+ x.K :=
  { T.c.toAddEquiv with continuous_toFun := T.c1, continuous_invFun := T.c2 }

theorem bK (k : LocalLanglandsLocalField.LF) : BorelSpace k.K := ⟨rfl⟩
theorem bX (x : LocalCorrespondence.LF) : BorelSpace x.K := ⟨rfl⟩
theorem bKO (k : LocalLanglandsLocalField.LF) (m : ℕ) : BorelSpace (k.IntegralGeneralLinear m) := ⟨rfl⟩
theorem bXO (x : LocalCorrespondence.LF) (m : ℕ) : BorelSpace (RamanujanSelberg.KO x.v m) := ⟨rfl⟩

def cM : k.K ≃ᵐ x.K :=
  haveI := bK k
  haveI := bX x
  (cE T).toHomeomorph.toMeasurableEquiv

def integralGLMeasurableEquiv (m : ℕ) : k.IntegralGeneralLinear m ≃ᵐ RamanujanSelberg.KO x.v m :=
  haveI := bKO k m
  haveI := bXO x m
  (kE T m).toHomeomorph.toMeasurableEquiv

theorem unif_iff (a : x.Kˣ) : RamanujanSelberg.Unif x.v a ↔ ‖a.val‖ = (x.q : ℝ)⁻¹ := by
  have q1 : (1 : ℝ) < x.q := SymplecticTransfer.one_lt_residueCard₇ x.v
  constructor
  · intro h
    have := SymplecticTransfer.norm_of_val x.v h
    rw [_root_.zpow_neg_one] at this
    exact this
  · intro h
    have e := (WithZero.exp_log ((Valuation.ne_zero_iff (Valued.v (R := x.K))).2 a.ne_zero)).symm
    have n := SymplecticTransfer.norm_of_val x.v e
    rw [h] at n
    have l : WithZero.log (Valued.v a.val) = -1 := by
      refine zpow_right_injective₀ (a := (x.q : ℝ)) (by linarith) q1.ne' ?_
      show (x.q : ℝ) ^ _ = (x.q : ℝ) ^ (-1 : ℤ)
      rw [_root_.zpow_neg_one]
      exact n.symm
    exact e.trans (congrArg _ l)

theorem map1 (μ : Measure k.K) : (μ.map T.c) {a | ‖a‖ ≤ 1} = μ k.O := by
  have := (cM T).map_apply (μ := μ) {a : x.K | ‖a‖ ≤ 1}
  refine Eq.trans this (congrArg μ (Set.ext fun a => (T.int a).symm))

theorem map2 (μ : Measure k.K) (ψ : AddChar x.K Circle) :
    (μ.map T.c) {b | ∀ a, ‖a‖ ≤ 1 → ψ (a * b) = 1} = μ {b | ∀ a ∈ k.O, T.ps ψ (a * b) = 1} := by
  have := (cM T).map_apply (μ := μ) {b : x.K | ∀ a, ‖a‖ ≤ 1 → ψ (a * b) = 1}
  refine Eq.trans this (congrArg μ (Set.ext fun b => ?_))
  have e : ∀ a, T.ps ψ (a * b) = ψ (T.c a * T.c b) := fun a => by
    rw [← map_mul]; rfl
  constructor
  · intro h a ha
    rw [e]
    exact h _ ((T.int a).1 ha)
  · intro h a ha
    have := h (T.c.symm a) ((T.int _).2 (by rwa [T.c.apply_symm_apply]))
    rwa [e, T.c.apply_symm_apply] at this

def psi (ψ : AddChar k.K Circle) : AddChar x.K Circle := ψ.compAddMonoidHom T.c.symm.toAddEquiv.toAddMonoidHom

theorem ps_psi (ψ : AddChar k.K Circle) : T.ps (psi T ψ) = ψ :=
  DFunLike.ext _ _ fun a => congrArg ψ (T.c.symm_apply_apply a)

def toX (D : LocalLanglandsLocalField.MeasureData k) : LocalCorrespondence.Ms x where
  ψ := psi T D.ψ
  cont := D.cont.comp T.c2
  ne := fun h => D.ne (by rw [← ps_psi T D.ψ, h]; exact DFunLike.ext _ _ fun a => rfl)
  dx := D.dx.map T.c
  haar := by
    haveI := bK k
    haveI := bX x
    haveI := D.haar
    exact (cE T).isAddHaarMeasure_map D.dx
  self := by
    rw [map1, map2, ps_psi]
    exact D.self
  ϖ := T.un D.ϖ
  unif := (unif_iff _).2 (by
    show ‖T.c D.ϖ.val‖ = _
    rw [T.ab, D.unif, T.q])
  dk m := (D.dk m).map (kE T m)
  haarK m := by
    haveI := bKO k m
    haveI := bXO x m
    haveI := D.haarK m
    exact (kE T m).isHaarMeasure_map _

def toK (D : LocalCorrespondence.Ms x) : LocalLanglandsLocalField.MeasureData k where
  ψ := T.ps D.ψ
  cont := D.cont.comp T.c1
  ne := fun h => D.ne (DFunLike.ext _ _ fun a => by
    have := DFunLike.congr_fun h (T.c.symm a)
    have e : T.ps D.ψ (T.c.symm a) = D.ψ a := congrArg D.ψ (T.c.apply_symm_apply a)
    rw [e] at this
    exact this)
  dx := D.dx.map T.c.symm
  haar := by
    haveI := bK k
    haveI := bX x
    haveI := D.haar
    exact (cE T).symm.isAddHaarMeasure_map D.dx
  self := by
    have e : (D.dx.map T.c.symm).map T.c = D.dx := by
      have := (cM T).map_map_symm (ν := D.dx)
      exact this
    rw [← map1, ← map2, e]
    exact D.self
  ϖ := Units.map T.c.symm.toMonoidHom D.ϖ
  unif := by
    have h := (unif_iff _).1 D.unif
    show k.ab (T.c.symm D.ϖ.val) = _
    rw [← T.ab, T.c.apply_symm_apply, h, T.q]
  dk m := (D.dk m).map (kE T m).symm
  haarK m := by
    haveI := bKO k m
    haveI := bXO x m
    haveI := D.haarK m
    exact (kE T m).symm.isHaarMeasure_map _

theorem ev_map {m : ℕ} (f : x.G m → ℂ) (M : Matrix (Fin m) (Fin m) k.K) :
    LocalLanglandsLocalField.ev (f ∘ T.gm m) M = LocalCorrespondence.ev f (M.map T.c) := by
  have d : (M.map T.c).det = T.c M.det := (RingHom.map_det T.c.toRingHom M).symm
  unfold LocalLanglandsLocalField.ev LocalCorrespondence.ev
  by_cases h : M.det = 0
  · rw [dif_neg (not_not.2 h), dif_neg (not_not.2 (by rw [d, h, map_zero]))]
  · have h' : (M.map T.c).det ≠ 0 := by
      rw [d]
      exact (map_ne_zero T.c).2 h
    rw [dif_pos h, dif_pos h']
    exact congrArg f (Units.ext rfl)

theorem quotientIntegral_comp_glMap (D : LocalLanglandsLocalField.MeasureData k) (m : ℕ) (f : x.G m → ℂ) :
    LocalLanglandsLocalField.unipotentQuotientIntegral D (f ∘ T.gm m) = LocalCorrespondence.iwasawaIntegral₂ (toX T D) f := by
  unfold LocalLanglandsLocalField.unipotentQuotientIntegral LocalCorrespondence.iwasawaIntegral₂
  rw [T.q]
  refine tsum_congr fun a => ?_
  congr 1
  have e := integral_map_equiv (μ := D.dk m) (integralGLMeasurableEquiv T m)
    (fun g : RamanujanSelberg.KO x.v m => LocalCorrespondence.ev f (diagonal (fun i => ((T.un D.ϖ) ^ a i).val) * g.1.val))
  refine Eq.trans ?_ e.symm
  refine integral_congr_ae (.of_forall fun g => ?_)
  show LocalLanglandsLocalField.ev (f ∘ T.gm m) _ = LocalCorrespondence.ev f (diagonal (fun i => ((T.un D.ϖ) ^ a i).val) * (T.gm m g.1).val)
  rw [ev_map, Matrix.map_mul, Matrix.diagonal_map (map_zero T.c)]
  congr 2
  refine congrArg diagonal (funext fun i => ?_)
  show T.c _ = _
  rw [← map_zpow T.un]
  rfl

theorem int_pi (D : LocalLanglandsLocalField.MeasureData k) (ι : Type) [Fintype ι] (f : (ι → x.K) → ℂ) :
    (∫ u : ι → k.K, f (fun i => T.c (u i)) ∂Measure.pi fun _ => D.dx) =
      ∫ u, f u ∂Measure.pi fun _ => (toX T D).dx := by
  haveI := bK k
  haveI := bX x
  haveI := D.haar
  haveI : SecondCountableTopology x.K := inferInstance
  haveI : SecondCountableTopology k.K := (cE T).toHomeomorph.secondCountableTopology
  haveI := (toX T D).haar
  haveI : SigmaFinite (toX T D).dx := inferInstance
  haveI : SigmaFinite D.dx := inferInstance
  have mp : MeasurePreserving (cM T) D.dx (toX T D).dx := (cM T).measurable.measurePreserving _
  have h := measurePreserving_pi (fun _ : ι => D.dx) (fun _ => (toX T D).dx) (fun _ => mp)
  have emb := (MeasurableEquiv.piCongrRight fun _ : ι => cM T).measurableEmbedding
  exact h.integral_comp emb f

end MeasureDataTransport

theorem tm : TM := fun k x T =>
  ⟨fun D => ⟨MeasureDataTransport.toK T D, rfl⟩, fun D' => ⟨MeasureDataTransport.toX T D', (MeasureDataTransport.ps_psi T _).symm, MeasureDataTransport.quotientIntegral_comp_glMap T D',
    fun ι _ f => MeasureDataTransport.int_pi T D' ι f⟩⟩

end LocalFieldTransport
end
