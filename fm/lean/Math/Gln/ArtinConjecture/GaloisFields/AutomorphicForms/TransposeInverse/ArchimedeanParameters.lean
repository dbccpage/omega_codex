import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.TransposeInverse.SatakeParameters
set_option autoImplicit false
open NumberField Matrix
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.IntegralityThetaTwist
open ArtinGalois.Fam (inverseTransposeHom₄)
variable {n : ℕ}

def sg (g : GL (Fin n) ℂ) : GL (Fin n) ℂ := w0 n ℂ * inverseTransposeHom₄ g

theorem involution_involution₃ (g : GL (Fin n) ℂ) : sg (sg g) = g := by
  rw [sg, sg, map_mul, th_w0, th_th, ← mul_assoc, w0_sq, one_mul]

theorem transposeInverseTwist_mul (g k : GL (Fin n) ℂ) : sg (g * k) = sg g * inverseTransposeHom₄ k := by rw [sg, sg, map_mul, mul_assoc]

def PrecomposeInvolution : (GL (Fin n) ℂ → ℂ) →ₗ[ℂ] (GL (Fin n) ℂ → ℂ) := LinearMap.funLeft ℂ ℂ sg

theorem precomposeInvolution_rightTranslation (f : GL (Fin n) ℂ → ℂ) (k : GL (Fin n) ℂ) : PrecomposeInvolution (SymplecticTransfer.rt k f) = SymplecticTransfer.rt (inverseTransposeHom₄ k) (PrecomposeInvolution f) := by
  funext x
  show f (sg x * k) = f (sg (x * inverseTransposeHom₄ k))
  rw [transposeInverseTwist_mul, th_th]

theorem transposeInverse_mem_unitary {k : GL (Fin n) ℂ} (hk : k ∈ AutomorphicRepresentationsGL.UnitaryMaximalCompact ℂ (Fin n)) : inverseTransposeHom₄ k ∈ AutomorphicRepresentationsGL.UnitaryMaximalCompact ℂ (Fin n) := by
  have : AutomorphicRepresentationsGL.UnitaryMaximalCompact ℂ (Fin n) ≤ (AutomorphicRepresentationsGL.UnitaryMaximalCompact ℂ (Fin n)).comap inverseTransposeHom₄ := by
    unfold AutomorphicRepresentationsGL.UnitaryMaximalCompact
    refine (Subgroup.closure_le _).2 fun k hk => Subgroup.subset_closure ?_
    have h1 : k⁻¹.val = k.valᴴ := by
      have e := congrArg (· * k⁻¹.val) (show k.valᴴ * k.val = 1 from hk)
      simpa [mul_assoc] using e.symm
    show ((k⁻¹.val)ᵀ)ᴴ * (k⁻¹.val)ᵀ = 1
    rw [h1]
    have h2 : k.val * k.valᴴ = 1 := by rw [← h1]; exact k.mul_inv
    have h3 : (k.valᴴᵀ)ᴴ = k.valᵀ := by ext i j; simp
    rw [h3, ← Matrix.transpose_mul, show k.valᴴ * k.val = 1 from hk, Matrix.transpose_one]
  exact this hk

theorem th_exp (X : Matrix (Fin n) (Fin n) ℂ) (t : ℝ) : inverseTransposeHom₄ (AutomorphicRepresentationsGL.matrixExpGL X t) = AutomorphicRepresentationsGL.matrixExpGL (-Xᵀ) t := by
  apply Units.ext
  rw [th_val, Matrix.coe_units_inv]
  show ((NormedSpace.exp ((t : ℂ) • X))⁻¹)ᵀ = NormedSpace.exp ((t : ℂ) • -Xᵀ)
  rw [← Matrix.exp_neg, ← Matrix.exp_transpose, Matrix.transpose_neg, Matrix.transpose_smul, smul_neg]

theorem Ps_lie (f : GL (Fin n) ℂ → ℂ) (X : Matrix (Fin n) (Fin n) ℂ) :
    PrecomposeInvolution (AutomorphicRepresentationsGL.lieDerivativeAlong (MonoidHom.id _) X f) = AutomorphicRepresentationsGL.lieDerivativeAlong (MonoidHom.id _) (-Xᵀ) (PrecomposeInvolution f) := by
  funext x
  refine congrArg (fun F => deriv F 0) (funext fun t : ℝ => ?_)
  show f (sg x * AutomorphicRepresentationsGL.matrixExpGL X t) = f (sg (x * AutomorphicRepresentationsGL.matrixExpGL (-Xᵀ) t))
  rw [transposeInverseTwist_mul, th_exp]
  simp

theorem contDiff_det₂ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) fun m : Fin n → Fin n → ℂ => (Matrix.of m).det := by
  simp only [Matrix.det_apply, Matrix.of_apply]
  exact ContDiff.sum fun s _ => (contDiff_prod fun i _ => contDiff_apply_apply ℝ ℂ (s i) i).const_smul _

theorem contDiff_adjugate (a b : Fin n) :
    ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) fun m : Fin n → Fin n → ℂ => (Matrix.of m).adjugate a b := by
  simp only [Matrix.adjugate_apply, Matrix.det_apply]
  refine ContDiff.sum fun s _ => (contDiff_prod fun i _ => ?_).const_smul _
  by_cases h : s i = b
  · simp only [Matrix.updateRow_apply, if_pos h]
    exact contDiff_const
  · simp only [Matrix.updateRow_apply, if_neg h, Matrix.of_apply]
    exact contDiff_apply_apply ℝ ℂ (s i) i

theorem smooth_Ps {f : GL (Fin n) ℂ → ℂ} (h : AutomorphicRepresentationsGL.SmoothG f) : AutomorphicRepresentationsGL.SmoothG (PrecomposeInvolution f) := by
  obtain ⟨F, hF, hf⟩ := h
  let φ : (Fin n → Fin n → ℂ) → (Fin n → Fin n → ℂ) :=
    fun m a b => ((Matrix.of m).det)⁻¹ * (Matrix.of m).adjugate b a.rev
  have key : ∀ g : GL (Fin n) ℂ, φ (fun a b => g.val a b) = fun a b => (sg g).val a b := fun g => by
    funext a b
    rw [sg, Units.val_mul, w0_mul, th_val, Matrix.transpose_apply, Matrix.coe_units_inv, Matrix.inv_def,
      Matrix.smul_apply, Ring.inverse_eq_inv', smul_eq_mul]
    rfl
  refine ⟨F ∘ φ, hF.comp ?_ ?_, fun g => ?_⟩
  · refine contDiffOn_pi.2 fun a => contDiffOn_pi.2 fun b => ?_
    exact (contDiff_det₂.contDiffOn.inv fun m hm => hm).mul (contDiff_adjugate b a.rev).contDiffOn
  · intro m hm
    have hu : IsUnit (Matrix.of m) := (Matrix.isUnit_iff_isUnit_det _).2 (isUnit_iff_ne_zero.2 hm)
    have e : φ m = fun a b => (sg hu.unit).val a b := key hu.unit
    show (Matrix.of (φ m)).det ≠ 0
    rw [e]
    exact Matrix.GeneralLinearGroup.det_ne_zero (sg hu.unit)
  · show f (sg g) = F (φ fun a b => g.val a b)
    rw [key, hf]

theorem unitaryFinite_precomposeInvolution {f : GL (Fin n) ℂ → ℂ} (h : AutomorphicRepresentationsGL.IsRightTranslationFinite (AutomorphicRepresentationsGL.UnitaryMaximalCompact ℂ (Fin n)) f) : AutomorphicRepresentationsGL.IsRightTranslationFinite (AutomorphicRepresentationsGL.UnitaryMaximalCompact ℂ (Fin n)) (PrecomposeInvolution f) := by
  unfold AutomorphicRepresentationsGL.IsRightTranslationFinite at h ⊢
  refine Submodule.finiteDimensional_of_le
    (S₂ := (Submodule.span ℂ ((fun k => SymplecticTransfer.rt k f) '' (AutomorphicRepresentationsGL.UnitaryMaximalCompact ℂ (Fin n) : Set _))).map PrecomposeInvolution) ?_
  refine Submodule.span_le.2 ?_
  rintro _ ⟨k, hk, rfl⟩
  refine ⟨SymplecticTransfer.rt (inverseTransposeHom₄ k) f, Submodule.subset_span ⟨_, transposeInverse_mem_unitary hk, rfl⟩, ?_⟩
  rw [precomposeInvolution_rightTranslation, th_th]

theorem complexCharacter_neg_inv (k : ℤ) (u z : ℂ) : AutomorphicRepresentationsGL.chC (-k) (-u) z⁻¹ = AutomorphicRepresentationsGL.chC k u z := by
  have h : ((‖z‖ : ℂ)).arg ≠ Real.pi := by
    rw [Complex.arg_ofReal_of_nonneg (norm_nonneg z)]; exact Real.pi_pos.ne
  rw [AutomorphicRepresentationsGL.chC, AutomorphicRepresentationsGL.chC, norm_inv, Complex.ofReal_inv, inv_div_inv, _root_.zpow_neg, ← _root_.inv_zpow, inv_div,
    Complex.inv_cpow _ _ h, ← Complex.cpow_neg]
  congr 2
  ring

theorem Ps_mem_principalSeries_of_rev_neg (a : Fin n → ℤ × ℂ) {f : GL (Fin n) ℂ → ℂ}
    (hf : f ∈ AutomorphicRepresentationsGL.principalSeriesKFinite fun i => AutomorphicRepresentationsGL.chC (-(a i.rev).1) (-(a i.rev).2)) :
    PrecomposeInvolution f ∈ AutomorphicRepresentationsGL.principalSeriesKFinite fun i => AutomorphicRepresentationsGL.chC (a i).1 (a i).2 := by
  obtain ⟨hs, hK, hb⟩ := hf
  refine ⟨smooth_Ps hs, unitaryFinite_precomposeInvolution hK, fun b g htri => ?_⟩
  let b' : GL (Fin n) ℂ := w0 n ℂ * inverseTransposeHom₄ b * w0 n ℂ
  have hv : ∀ p q, b'.val p q = b⁻¹.val q.rev p.rev := fun p q => by
    show ((w0 n ℂ).val * (inverseTransposeHom₄ b).val * (w0 n ℂ).val) p q = _
    rw [mul_w0, w0_mul]; rfl
  have : Invertible b.val := b.invertible
  have hti : (b⁻¹.val).BlockTriangular id := by
    rw [Matrix.coe_units_inv]; exact Matrix.blockTriangular_inv_of_blockTriangular htri
  have hd : ∀ p, b⁻¹.val p p = (b.val p p)⁻¹ := fun p => by
    have e := congrFun (congrFun b.mul_inv p) p
    rw [Matrix.mul_apply, Matrix.one_apply_eq, Finset.sum_eq_single p] at e
    · exact eq_inv_of_mul_eq_one_right e
    · intro q _ hq
      rcases lt_or_gt_of_ne hq with h | h
      · rw [htri h, zero_mul]
      · rw [hti h, mul_zero]
    · simp
  have ht' : b'.val.BlockTriangular id := fun p q hpq => by
    rw [hv]; exact hti (show p.rev < q.rev from Fin.rev_lt_rev.2 hpq)
  have hs' : sg (b * g) = b' * sg g := by
    show w0 n ℂ * inverseTransposeHom₄ (b * g) = w0 n ℂ * inverseTransposeHom₄ b * w0 n ℂ * (w0 n ℂ * inverseTransposeHom₄ g)
    rw [map_mul, mul_assoc (w0 n ℂ * inverseTransposeHom₄ b), ← mul_assoc (w0 n ℂ) (w0 n ℂ), w0_sq, one_mul, mul_assoc]
  show f (sg (b * g)) = _ * f (sg g)
  rw [hs', hb b' (sg g) ht']
  congr 1
  refine Fintype.prod_equiv Fin.revPerm _ _ fun i => ?_
  simp only [Fin.revPerm_apply, hv, hd, complexCharacter_neg_inv, norm_inv, Complex.ofReal_inv]
  congr 1
  rw [Complex.inv_cpow _ _ (by rw [Complex.arg_ofReal_of_nonneg (norm_nonneg _)]; exact Real.pi_pos.ne),
    ← Complex.cpow_neg]
  congr 1
  have : ((i.rev.val : ℕ) : ℂ) = (n : ℂ) - 1 - i.val := by
    rw [eq_sub_iff_add_eq, eq_sub_iff_add_eq]
    exact_mod_cast (show i.rev.val + i.val + 1 = n by rw [Fin.val_rev]; omega)
  simp only [AutomorphicRepresentationsGL.rhoB, this]
  ring

theorem archimedeanParameter_transposeInverse {F : Type} [Field F] [NumberField F] {φ : RamanujanSelberg.G F n → ℂ} (h : RamanujanSelberg.IsCuspForm φ)
    (w : InfinitePlace F) (hw : w.IsComplex) {P : Multiset (ℤ × ℂ)} (hP : ArtinGalois.Aut.HasComplexLocalParameter w hw φ P) :
    ArtinGalois.Aut.HasComplexLocalParameter w hw (ft φ) (P.map fun x => (-x.1, -x.2)) := by
  obtain ⟨a, ha, rfl, T, hT, f, hf, hne⟩ := hP
  let a' : Fin n → ℤ × ℂ := fun i => (-(a i.rev).1, -(a i.rev).2)
  let Θ : (RamanujanSelberg.G F n → ℂ) →ₗ[ℂ] (RamanujanSelberg.G F n → ℂ) := LinearMap.funLeft ℂ ℂ (fun g : RamanujanSelberg.G F n => inverseTransposeHom₄ g)
  let j := RamanujanSelberg.infinitePlaceEmbedding (n := n) w (NumberField.InfinitePlace.Completion.ringEquivComplexOfIsComplex hw)
  have hj : ∀ x, inverseTransposeHom₄ (j x) = j (inverseTransposeHom₄ x) := fun x => th_emb _ x
  have hsp : ∀ g ∈ Submodule.span ℂ (AutomorphicRepresentationsGL.principalSeriesKFinite fun i => AutomorphicRepresentationsGL.chC (a' i).1 (a' i).2),
      PrecomposeInvolution g ∈ Submodule.span ℂ (AutomorphicRepresentationsGL.principalSeriesKFinite fun i => AutomorphicRepresentationsGL.chC (a i).1 (a i).2) := by
    intro g hg
    exact (Submodule.span_le (p := (Submodule.span ℂ (AutomorphicRepresentationsGL.principalSeriesKFinite fun i => AutomorphicRepresentationsGL.chC (a i).1 (a i).2)).comap PrecomposeInvolution)).2
      (fun y hy => Submodule.subset_span (Ps_mem_principalSeries_of_rev_neg a hy)) hg
  have hsp' : ∀ g ∈ Submodule.span ℂ (AutomorphicRepresentationsGL.principalSeriesKFinite fun i => AutomorphicRepresentationsGL.chC (a i).1 (a i).2),
      PrecomposeInvolution g ∈ Submodule.span ℂ (AutomorphicRepresentationsGL.principalSeriesKFinite fun i => AutomorphicRepresentationsGL.chC (a' i).1 (a' i).2) := by
    intro g hg
    refine (Submodule.span_le (p := (Submodule.span ℂ (AutomorphicRepresentationsGL.principalSeriesKFinite fun i => AutomorphicRepresentationsGL.chC (a' i).1 (a' i).2)).comap PrecomposeInvolution)).2
      (fun y hy => Submodule.subset_span (Ps_mem_principalSeries_of_rev_neg a' ?_)) hg
    simpa [a'] using hy
  have PP : ∀ g : GL (Fin n) ℂ → ℂ, PrecomposeInvolution (PrecomposeInvolution g) = g := fun g => funext fun x => congrArg g (involution_involution₃ x)
  refine ⟨a', ?_, ?_, Θ.comp (T.comp PrecomposeInvolution), fun g hg => ?_, PrecomposeInvolution f, hsp' f hf, ?_⟩
  · intro p q hpq
    simpa [a'] using ha (Fin.rev_le_rev.2 hpq)
  · rw [Multiset.map_map]
    conv_rhs => rw [show a' = (fun x => (-(a x).1, -(a x).2)) ∘ Fin.revPerm from rfl]
    rw [← Multiset.map_map _ Fin.revPerm, Multiset.map_univ_val_equiv]
    rfl
  · obtain ⟨h1, h2, h3⟩ := hT (PrecomposeInvolution g) (hsp g hg)
    refine ⟨transposeInverse_mem_Sp h h1, fun k hk => ?_, fun X x => ?_⟩
    · funext x
      show T (PrecomposeInvolution (SymplecticTransfer.rt k g)) (inverseTransposeHom₄ x) = T (PrecomposeInvolution g) (inverseTransposeHom₄ (x * j k))
      rw [precomposeInvolution_rightTranslation, h2 _ (transposeInverse_mem_unitary hk), map_mul, hj]
      rfl
    · show HasDerivAt (fun t : ℝ => T (PrecomposeInvolution g) (inverseTransposeHom₄ (x * j (AutomorphicRepresentationsGL.matrixExpGL X t))))
        (T (PrecomposeInvolution (AutomorphicRepresentationsGL.lieDerivativeAlong (MonoidHom.id _) X g)) (inverseTransposeHom₄ x)) 0
      simp only [map_mul inverseTransposeHom₄, hj, th_exp, Ps_lie]
      exact h3 (-Xᵀ) (inverseTransposeHom₄ x)
  · intro h0
    apply hne
    funext x
    have := congrFun h0 (inverseTransposeHom₄ x)
    change T (PrecomposeInvolution (PrecomposeInvolution f)) (inverseTransposeHom₄ (inverseTransposeHom₄ x)) = _ at this
    rw [PP, th_th] at this
    exact this

end ArtinGaloisProofs.IntegralityThetaTwist
