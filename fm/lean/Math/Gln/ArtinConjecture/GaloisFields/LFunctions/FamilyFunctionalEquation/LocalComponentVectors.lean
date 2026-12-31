import Gln.ArtinConjecture.GaloisFields.LFunctions.FamilyFunctionalEquation.LocalConductor
set_option autoImplicit false
set_option linter.unusedVariables false
open NumberField IsDedekindDomain
noncomputable section
open scoped Classical
namespace ArtinGaloisProofs.TensorFunctionalEquation

section loc
variable {F : Type} [Field F] [NumberField F] {n : ℕ}

def scal (w : RamanujanSelberg.Pl F) (φ' : RamanujanSelberg.G F n → ℂ) : Subgroup (GL (Fin n) (w.adicCompletion F)) where
  carrier := {g | ∃ c : ℂ, c ≠ 0 ∧ ∀ h, φ' (h * RamanujanSelberg.finitePlaceEmbedding w g) = c * φ' h}
  one_mem' := ⟨1, one_ne_zero, fun h => by simp⟩
  mul_mem' := by
    rintro g1 g2 ⟨c1, h1, e1⟩ ⟨c2, h2, e2⟩
    refine ⟨c2 * c1, mul_ne_zero h2 h1, fun h => ?_⟩
    rw [map_mul, ← mul_assoc, e2, e1, mul_assoc]
  inv_mem' := by
    rintro g ⟨c, hc, e⟩
    refine ⟨c⁻¹, inv_ne_zero hc, fun h => ?_⟩
    have := e (h * RamanujanSelberg.finitePlaceEmbedding w g⁻¹)
    rw [mul_assoc, ← map_mul, inv_mul_cancel, map_one, mul_one] at this
    rw [this, ← mul_assoc, inv_mul_cancel₀ hc, one_mul]

def scalOf (w : RamanujanSelberg.Pl F) (φ' : RamanujanSelberg.G F n → ℂ) (g : GL (Fin n) (w.adicCompletion F)) : ℂ :=
  if h : ∃ c : ℂ, c ≠ 0 ∧ ∀ h, φ' (h * RamanujanSelberg.finitePlaceEmbedding w g) = c * φ' h then h.choose else 1

theorem scalOf_spec (w : RamanujanSelberg.Pl F) (φ' : RamanujanSelberg.G F n → ℂ) {g : GL (Fin n) (w.adicCompletion F)} (hg : g ∈ scal w φ') :
    ∀ h, φ' (h * RamanujanSelberg.finitePlaceEmbedding w g) = scalOf w φ' g * φ' h := by
  have hg' : ∃ c : ℂ, c ≠ 0 ∧ ∀ h, φ' (h * RamanujanSelberg.finitePlaceEmbedding w g) = c * φ' h := hg
  unfold scalOf; rw [dif_pos hg']; exact hg'.choose_spec.2

theorem scalOf_eq (w : RamanujanSelberg.Pl F) (φ' : RamanujanSelberg.G F n → ℂ) (h0 : φ' ≠ 0) {g : GL (Fin n) (w.adicCompletion F)} {c : ℂ}
    (hc : ∀ h, φ' (h * RamanujanSelberg.finitePlaceEmbedding w g) = c * φ' h) (hg : g ∈ scal w φ') : scalOf w φ' g = c := by
  obtain ⟨h1, hh⟩ : ∃ h, φ' h ≠ 0 := by
    by_contra hz; push Not at hz; exact h0 (funext hz)
  have := (scalOf_spec w φ' hg h1).symm.trans (hc h1)
  exact mul_right_cancel₀ hh this

def stab (w : RamanujanSelberg.Pl F) (φ' : RamanujanSelberg.G F n → ℂ) : Subgroup (GL (Fin n) (w.adicCompletion F)) where
  carrier := {g | ∀ h, φ' (h * RamanujanSelberg.finitePlaceEmbedding w g) = φ' h}
  one_mem' := fun h => by simp
  mul_mem' := by
    intro g1 g2 e1 e2 h
    show φ' (h * RamanujanSelberg.finitePlaceEmbedding w (g1 * g2)) = φ' h
    rw [map_mul, ← mul_assoc, e2 (h * RamanujanSelberg.finitePlaceEmbedding w g1), e1 h]
  inv_mem' := by
    intro g e h
    show φ' (h * RamanujanSelberg.finitePlaceEmbedding w g⁻¹) = φ' h
    have := e (h * RamanujanSelberg.finitePlaceEmbedding w g⁻¹)
    rw [mul_assoc, ← map_mul, inv_mul_cancel, map_one, mul_one] at this
    exact this.symm

theorem norm_le_iff_v (w : RamanujanSelberg.Pl F) (x y : w.adicCompletion F) : ‖x‖ ≤ ‖y‖ ↔ Valued.v x ≤ Valued.v y := by
  rw [FinitePlace.norm_def, FinitePlace.norm_def]
  exact_mod_cast (WithZeroMulInt.toNNReal_strictMono (HeightOneSpectrum.one_lt_absNorm_nnreal w)).le_iff_le

theorem int_of_norm (w : RamanujanSelberg.Pl F) (y : w.adicCompletion F) (h : ‖y‖ ≤ 1) : y ∈ w.adicCompletionIntegers F := by
  have : ‖y‖ ≤ ‖(1 : w.adicCompletion F)‖ := by rw [norm_one]; exact h
  rw [norm_le_iff_v, map_one] at this
  exact this

theorem nhds_small (w : RamanujanSelberg.Pl F) {r : ℝ} (hr : 0 < r) :
    {g : GL (Fin n) (w.adicCompletion F) | ∀ i j, ‖(g : Matrix (Fin n) (Fin n) (w.adicCompletion F)) i j -
      (1 : Matrix (Fin n) (Fin n) (w.adicCompletion F)) i j‖ < r} ∈ nhds (1 : GL (Fin n) (w.adicCompletion F)) := by
  have hc : ∀ i j, Continuous fun g : GL (Fin n) (w.adicCompletion F) =>
      (g : Matrix (Fin n) (Fin n) (w.adicCompletion F)) i j :=
    fun i j => (Units.continuous_val (M := Matrix (Fin n) (Fin n) (w.adicCompletion F))).matrix_elem i j
  simp only [Set.setOf_forall]
  refine Filter.iInter_mem.2 fun i => Filter.iInter_mem.2 fun j => ?_
  have := (hc i j).continuousAt (x := 1)
  have hb : Metric.ball (((1 : GL (Fin n) (w.adicCompletion F)) : Matrix (Fin n) (Fin n) (w.adicCompletion F)) i j) r ∈
      nhds (((1 : GL (Fin n) (w.adicCompletion F)) : Matrix (Fin n) (Fin n) (w.adicCompletion F)) i j) :=
    Metric.ball_mem_nhds _ hr
  filter_upwards [this hb] with g hg
  rw [Set.mem_preimage, Metric.mem_ball, dist_eq_norm, Matrix.GeneralLinearGroup.coe_one] at hg
  exact hg

end loc
section ell
variable {k : DworkFamily.St.Fld} [NumberField k]

theorem unif_int (w : RamanujanSelberg.Pl k) (ϖ : (w.adicCompletion k)ˣ) (hϖ : RamanujanSelberg.Unif w ϖ) :
    (ϖ : w.adicCompletion k) ∈ w.adicCompletionIntegers k := by
  show Valued.v (ϖ : w.adicCompletion k) ≤ 1
  rw [hϖ]; exact le_of_lt (by decide)

theorem unif_residue (w : RamanujanSelberg.Pl k) (ϖ : (w.adicCompletion k)ˣ) (hϖ : RamanujanSelberg.Unif w ϖ) :
    IsLocalRing.residue (w.adicCompletionIntegers k) ⟨ϖ, unif_int w ϖ hϖ⟩ = 0 := by
  rw [IsLocalRing.residue_eq_zero_iff, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
  rintro ⟨u, hu⟩
  have h1 : ((u⁻¹ : (w.adicCompletionIntegers k)ˣ) : w.adicCompletionIntegers k) * ⟨ϖ, unif_int w ϖ hϖ⟩ = 1 := by
    rw [← hu, Units.inv_mul]
  have h2 := congrArg (fun z : w.adicCompletionIntegers k => Valued.v (z : w.adicCompletion k)) h1
  rw [MulMemClass.coe_mul, map_mul] at h2
  change _ * Valued.v (ϖ : w.adicCompletion k) = Valued.v ((1 : w.adicCompletionIntegers k) : w.adicCompletion k) at h2
  rw [OneMemClass.coe_one, map_one] at h2
  have h3 : Valued.v (((u⁻¹ : (w.adicCompletionIntegers k)ˣ) : w.adicCompletionIntegers k) : w.adicCompletion k) ≤ 1 :=
    ((u⁻¹ : (w.adicCompletionIntegers k)ˣ) : w.adicCompletionIntegers k).2
  rw [hϖ] at h2
  have : Valued.v (((u⁻¹ : (w.adicCompletionIntegers k)ˣ) : w.adicCompletionIntegers k) : w.adicCompletion k) =
      WithZero.exp 1 := by
    calc _ = Valued.v (((u⁻¹ : (w.adicCompletionIntegers k)ˣ) : w.adicCompletionIntegers k) : w.adicCompletion k) *
          (WithZero.exp (-1) * WithZero.exp 1) := by rw [← WithZero.exp_add]; simp
      _ = _ := by rw [← mul_assoc, h2, one_mul]
  rw [this] at h3
  exact absurd h3 (by decide)

theorem ell_of_elliptic (hSL : ArtinGalois.BaseChangeLemmaOfInputs.SpanLoc) (hST : ArtinGalois.BaseChangeLemmaOfInputs.SphericalCuspFormTranslate) (e : ℕ) (w : RamanujanSelberg.Pl k) (f : RamanujanSelberg.Form k)
    (hf : ArtinGalois.Aut.Sph f.φ) (hE : ArtinGalois.FieldTowers.Elliptic e w f) (σ : LocalCorrespondence.Irr (LocalCorrespondence.lf w) f.n) (hσ : ArtinGalois.Aut.Loc w f.φ σ) :
    ArtinGalois.EllipticPrimeRank.Ell e σ := by
  obtain ⟨he, ϖ, ψ₀, β, φ', hϖ, hψ₀, hβ, hspan, hφ'0, heq⟩ := hE
  have hSp : φ' ∈ ArtinGalois.Aut.SatakeSpan f.φ := by
    obtain ⟨s, c, rfl⟩ := hspan
    have : (fun g => ∑ h ∈ s, c h * f.φ (g * h)) = ∑ h ∈ s, c h • (fun g => f.φ (g * h)) := by
      funext g; simp [Finset.sum_apply]
    rw [this]
    exact Submodule.sum_mem _ fun h _ => Submodule.smul_mem _ _ (hST k f.n f.φ h hf f.cusp)
  have hψne : ∀ y, ψ₀ y ≠ 0 := fun y h => by
    have := AddChar.map_add_eq_mul ψ₀ y (-y)
    rw [add_neg_cancel, AddChar.map_zero_eq_one, h, zero_mul] at this
    exact one_ne_zero this
  have hopen : IsOpen {g : GL (Fin f.n) (w.adicCompletion k) | ∀ h, φ' (h * RamanujanSelberg.finitePlaceEmbedding w g) = φ' h} := by
    show IsOpen ((stab w φ' : Subgroup _) : Set (GL (Fin f.n) (w.adicCompletion k)))
    apply Subgroup.isOpen_of_mem_nhds (g := 1)
    have hϖ0 : (ϖ : w.adicCompletion k) ≠ 0 := ϖ.ne_zero
    have hr : 0 < ‖(ϖ : w.adicCompletion k) ^ e‖ := norm_pos_iff.2 (pow_ne_zero _ hϖ0)
    filter_upwards [nhds_small (n := f.n) w hr] with g hg
    let y : Matrix (Fin f.n) (Fin f.n) (w.adicCompletion k) := fun i j =>
      ((ϖ : w.adicCompletion k) ^ e)⁻¹ * ((g : Matrix (Fin f.n) (Fin f.n) (w.adicCompletion k)) i j -
        (1 : Matrix (Fin f.n) (Fin f.n) (w.adicCompletion k)) i j)
    have hy : ∀ i j, y i j ∈ w.adicCompletionIntegers k := fun i j => by
      apply int_of_norm
      show ‖((ϖ : w.adicCompletion k) ^ e)⁻¹ * _‖ ≤ 1
      rw [norm_mul, norm_inv]
      rw [inv_mul_le_iff₀ hr, mul_one]
      exact (hg i j).le
    let x : Matrix (Fin f.n) (Fin f.n) (w.adicCompletionIntegers k) := fun i j =>
      (⟨ϖ, unif_int w ϖ hϖ⟩ : w.adicCompletionIntegers k) * ⟨y i j, hy i j⟩
    have he1 : (ϖ : w.adicCompletion k) ^ (e - 1) * ϖ = ϖ ^ e := by
      rw [← pow_succ]; congr 1; omega
    have hgx : (g : Matrix (Fin f.n) (Fin f.n) (w.adicCompletion k)) =
        1 + (ϖ : w.adicCompletion k) ^ (e - 1) • x.map (fun z => (z : w.adicCompletion k)) := by
      refine Matrix.ext fun i j => ?_
      rw [Matrix.add_apply, Matrix.smul_apply, Matrix.map_apply, smul_eq_mul]
      rw [show ((x i j : w.adicCompletionIntegers k) : w.adicCompletion k) = (ϖ : w.adicCompletion k) * y i j from rfl]
      simp only [y]
      rw [← mul_assoc, he1, ← mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ hϖ0), one_mul]
      ring
    intro h
    rw [heq x g hgx h]
    have hx0 : x.map (IsLocalRing.residue (w.adicCompletionIntegers k)) = 0 := by
      refine Matrix.ext fun i j => ?_
      rw [Matrix.map_apply, Matrix.zero_apply]
      simp only [x]
      rw [map_mul, unif_residue w ϖ hϖ, zero_mul]
    rw [hx0, mul_zero, Matrix.trace_zero, AddChar.map_zero_eq_one, one_mul]
  obtain ⟨a, ha0, ha⟩ := hSL k f w σ (scal w φ') (scalOf w φ') φ' hσ hSp hφ'0 hopen
    (fun g hg => scalOf_spec w φ' hg)
  refine ⟨he, ϖ, ψ₀, β, a, hϖ, hψ₀, hβ, ha0, fun X g hg => ?_⟩
  have hc := heq X g hg
  have hgs : g ∈ scal w φ' := ⟨_, hψne _, hc⟩
  rw [ha g hgs, scalOf_eq w φ' hφ'0 hc hgs]
end ell

section deep
open LocalCorrespondence
variable {x : LocalCorrespondence.LF} {n : ℕ}

theorem irr_iso {V W : WD x n} (hi : V.Iso W) (hV : V.Irr) : W.Irr := by
  obtain ⟨X, -, hρ⟩ := hi
  refine ⟨hV.1, fun S hS => ?_⟩
  let S' : Submodule ℂ (Fin n → ℂ) := S.comap (Matrix.mulVecLin X.val)
  have hS' : ∀ (w : x.W), ∀ a ∈ S', Matrix.mulVec (V.ρ w) a ∈ S' := by
    intro w a ha
    show Matrix.mulVec X.val (Matrix.mulVec (V.ρ w) a) ∈ S
    rw [Matrix.mulVec_mulVec, ← hρ w, ← Matrix.mulVec_mulVec]
    exact hS w _ ha
  have hXX : ∀ b, Matrix.mulVec X.val (Matrix.mulVec (X⁻¹).val b) = b := fun b => by
    rw [Matrix.mulVec_mulVec, ← Units.val_mul, mul_inv_cancel, Units.val_one, Matrix.one_mulVec]
  rcases hV.2 S' hS' with h | h
  · left
    refine (Submodule.eq_bot_iff S).2 fun b hb => ?_
    have : Matrix.mulVec (X⁻¹).val b ∈ S' := by show Matrix.mulVec X.val _ ∈ S; rw [hXX]; exact hb
    rw [h, Submodule.mem_bot] at this
    rw [← hXX b, this, Matrix.mulVec_zero]
  · right
    refine Submodule.eq_top_iff'.2 fun b => ?_
    have : Matrix.mulVec (X⁻¹).val b ∈ S' := by rw [h]; trivial
    have := (show Matrix.mulVec X.val (Matrix.mulVec (X⁻¹).val b) ∈ S from this)
    rwa [hXX] at this

theorem isDeepConductorDatum_transfer {ε : LocalCorrespondence.EpsilonFactorFunction} {e n' : ℕ} (h : n = n') (V : WD x n) (W : WD x n') (hi : (h ▸ V).Iso W)
    (hd : ArtinGaloisProofs.TensorFunctionalEquation.IsDeepConductorDatum ε V e) : ArtinGaloisProofs.TensorFunctionalEquation.IsDeepConductorDatum ε W e := by
  subst h
  obtain ⟨h1, h2, h3, h4⟩ := hd
  refine ⟨irr_iso hi h1, ?_, by rw [← conductorExponent_iso hi]; exact h3, fun χ T hχ hT => ?_⟩
  · obtain ⟨z, hz, hz'⟩ := h2
    refine ⟨z, hz, ?_⟩
    have htr : V.tr = W.tr := funext (ArtinGaloisProofs.LocalParameterResInd.iso_tr hi)
    rw [← htr]; exact hz'
  · exact h4 χ T hχ (ArtinGaloisProofs.LocalParameterResInd.isTensor_congr (iso_symm' hi) (iso_refl' T) hT)
end deep

theorem deepLoc : ArtinGaloisProofs.TensorFunctionalEquation.DeepLoc := by
  intro hP k _ _ Tw e t f hm v hv a ε r φ hL hφ
  have hf : ArtinGalois.Aut.Sph f.φ := hm.1.2.2.1
  have hcF := hP.1.compF a ε r hL k f hf
  obtain ⟨σ, hσ, -⟩ := (hcF.1 v).1
  have hSL : ArtinGalois.BaseChangeLemmaOfInputs.SpanLoc := hP.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hST : ArtinGalois.BaseChangeLemmaOfInputs.SphericalCuspFormTranslate := hP.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hExistsEllipticBlockPureOverP : ArtinGalois.BaseChangeLemmaOfInputs.EllPar := hP.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hEll := ell_of_elliptic hSL hST e v f hf (hm.2.2.2.1 v hv) σ hσ
  have hN : f.n = Tw.N := hm.1.1
  have hEP := hExistsEllipticBlockPureOverP a ε r hL (LocalCorrespondence.lf v) f.n e σ (by rw [hN]; exact Tw.prime) (by rw [hN]; exact Tw.odd) hEll.1 hEll
  have hd : ArtinGaloisProofs.TensorFunctionalEquation.IsDeepConductorDatum ε (r (LocalCorrespondence.lf v) f.n σ) e := ⟨hEP.1, hEP.2.2.1, hEP.2.2.2.1, hEP.2.2.2.2⟩
  obtain ⟨h, hpar⟩ := hcF.2.2 φ hφ
  exact isDeepConductorDatum_transfer h _ (φ.fin v) ((hpar v _).1 ⟨σ, hσ, iso_refl' _⟩) hd

section fix
variable {k : DworkFamily.St.Fld} [NumberField k]

theorem mem_formSpace_of_inSpan (hST : ArtinGalois.BaseChangeLemmaOfInputs.SphericalCuspFormTranslate) (f : RamanujanSelberg.Form k) (hf : ArtinGalois.Aut.Sph f.φ) {φ' : RamanujanSelberg.G k f.n → ℂ}
    (hspan : ArtinGalois.FieldTowers.InSpan f.φ φ') : φ' ∈ ArtinGalois.Aut.SatakeSpan f.φ := by
  obtain ⟨s, c, rfl⟩ := hspan
  have : (fun g => ∑ h ∈ s, c h * f.φ (g * h)) = ∑ h ∈ s, c h • (fun g => f.φ (g * h)) := by
    funext g; simp [Finset.sum_apply]
  rw [this]
  exact Submodule.sum_mem _ fun h _ => Submodule.smul_mem _ _ (hST k f.n f.φ h hf f.cusp)

theorem nhds_small_inv (w : RamanujanSelberg.Pl k) {n : ℕ} {r : ℝ} (hr : 0 < r) :
    {g : GL (Fin n) (w.adicCompletion k) | ∀ i j, ‖((g⁻¹ : GL (Fin n) (w.adicCompletion k)) :
      Matrix (Fin n) (Fin n) (w.adicCompletion k)) i j -
      (1 : Matrix (Fin n) (Fin n) (w.adicCompletion k)) i j‖ < r} ∈ nhds (1 : GL (Fin n) (w.adicCompletion k)) := by
  have hc : ∀ i j, Continuous fun g : GL (Fin n) (w.adicCompletion k) =>
      ((g⁻¹ : GL (Fin n) (w.adicCompletion k)) : Matrix (Fin n) (Fin n) (w.adicCompletion k)) i j :=
    fun i j => (Units.continuous_coe_inv (M := Matrix (Fin n) (Fin n) (w.adicCompletion k))).matrix_elem i j
  simp only [Set.setOf_forall]
  refine Filter.iInter_mem.2 fun i => Filter.iInter_mem.2 fun j => ?_
  have := (hc i j).continuousAt (x := 1)
  have hb : Metric.ball ((((1 : GL (Fin n) (w.adicCompletion k))⁻¹ : GL (Fin n) (w.adicCompletion k)) :
      Matrix (Fin n) (Fin n) (w.adicCompletion k)) i j) r ∈
      nhds ((((1 : GL (Fin n) (w.adicCompletion k))⁻¹ : GL (Fin n) (w.adicCompletion k)) :
        Matrix (Fin n) (Fin n) (w.adicCompletion k)) i j) := Metric.ball_mem_nhds _ hr
  filter_upwards [this hb] with g hg
  rw [Set.mem_preimage, Metric.mem_ball, dist_eq_norm, inv_one, Matrix.GeneralLinearGroup.coe_one] at hg
  exact hg

theorem mem_integralGL_of_integral_inv (w : RamanujanSelberg.Pl k) {n : ℕ} (g : GL (Fin n) (w.adicCompletion k))
    (h1 : ∀ i j, (g : Matrix (Fin n) (Fin n) (w.adicCompletion k)) i j ∈ w.adicCompletionIntegers k)
    (h2 : ∀ i j, ((g⁻¹ : GL (Fin n) (w.adicCompletion k)) : Matrix (Fin n) (Fin n) (w.adicCompletion k)) i j ∈
      w.adicCompletionIntegers k) : g ∈ RamanujanSelberg.KO w n := by
  let A : Matrix (Fin n) (Fin n) (w.adicCompletionIntegers k) := fun i j => ⟨_, h1 i j⟩
  let B : Matrix (Fin n) (Fin n) (w.adicCompletionIntegers k) := fun i j => ⟨_, h2 i j⟩
  have hinj : Function.Injective (fun M : Matrix (Fin n) (Fin n) (w.adicCompletionIntegers k) =>
      M.map (w.adicCompletionIntegers k).subtype) := Matrix.map_injective Subtype.val_injective
  have hA : A.map (w.adicCompletionIntegers k).subtype = (g : Matrix (Fin n) (Fin n) (w.adicCompletion k)) := rfl
  have hB : B.map (w.adicCompletionIntegers k).subtype =
      ((g⁻¹ : GL (Fin n) (w.adicCompletion k)) : Matrix (Fin n) (Fin n) (w.adicCompletion k)) := rfl
  have hAB : A * B = 1 := hinj (by
    show (A * B).map (w.adicCompletionIntegers k).subtype = (1 : Matrix (Fin n) (Fin n) _).map _
    rw [Matrix.map_mul, hA, hB, Matrix.map_one _ (map_zero _) (map_one _), ← Units.val_mul, mul_inv_cancel,
      Units.val_one])
  have hBA : B * A = 1 := hinj (by
    show (B * A).map (w.adicCompletionIntegers k).subtype = (1 : Matrix (Fin n) (Fin n) _).map _
    rw [Matrix.map_mul, hA, hB, Matrix.map_one _ (map_zero _) (map_one _), ← Units.val_mul, inv_mul_cancel,
      Units.val_one])
  exact ⟨⟨A, B, hAB, hBA⟩, Units.ext hA⟩
end fix

end ArtinGaloisProofs.TensorFunctionalEquation
