import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.SobolevWhittaker.Statement
import Gln.Functoriality.SmallRank.AutomorphicForms.LocalComponents.IsotypicModules
import Gln.Functoriality.SmallRank.AutomorphicForms.AdelicDefinitionsGL2.FundamentalDomain
set_option autoImplicit false
open NumberField Matrix MeasureTheory
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.WhittakerSobolevBound
open ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.AutomorphicHeckeAnalysis
variable {k : Type} [Field k] [NumberField k] {r : ℕ}

theorem emb_cont {A B : Type} [CommRing A] [TopologicalSpace A] [IsTopologicalRing A] [CommRing B]
    [TopologicalSpace B] [IsTopologicalRing B] (f : A →ₙ+* B) (hf : Continuous f) :
    Continuous (RamanujanSelberg.emb (n := r) f) := by
  have hv : ∀ (i j : Fin r), Continuous fun g : GL (Fin r) A => (RamanujanSelberg.emb (n := r) f g).val i j := by
    intro i j
    show Continuous fun g : GL (Fin r) A => ((1 : Matrix (Fin r) (Fin r) B) + (g.val - 1).map f) i j
    simp only [Matrix.add_apply, Matrix.map_apply, Matrix.sub_apply]
    exact continuous_const.add (hf.comp ((SymplecticTransfer.gl_entry_cont i j).sub continuous_const))
  refine SymplecticTransfer.cont_gl hv fun i j => ?_
  have : (fun g : GL (Fin r) A => ((RamanujanSelberg.emb (n := r) f g)⁻¹).val i j) =
      fun g => (RamanujanSelberg.emb (n := r) f g⁻¹).val i j := funext fun g => by rw [map_inv]
  rw [this]
  exact (hv i j).comp (continuous_inv)

variable [IsTotallyComplex k]

theorem continuous_complexPlaceEmbedding₃ (p : InfinitePlace k) : Continuous (complexPlaceInclusion₂ (k := k) (r := r) p) := by
  unfold complexPlaceInclusion₂ RamanujanSelberg.infinitePlaceEmbedding
  refine emb_cont _ ?_
  have hc := NumberField.IsTotallyComplex.isComplex p
  have h1 : Continuous fun x : ℂ => (NumberField.InfinitePlace.Completion.ringEquivComplexOfIsComplex hc).symm x :=
    (NumberField.InfinitePlace.Completion.isometryEquivComplexOfIsComplex hc).symm.continuous
  show Continuous fun x : ℂ => ((Pi.single p ((NumberField.InfinitePlace.Completion.ringEquivComplexOfIsComplex hc).symm x),
    (0 : IsDedekindDomain.FiniteAdeleRing (𝓞 k) k)) : RamanujanSelberg.Ad k)
  refine Continuous.prodMk ?_ continuous_const
  exact continuous_pi fun q => by
    by_cases hq : q = p
    · subst hq; simpa using h1
    · simpa [Pi.single_apply, hq] using continuous_const

theorem e_cont (δ : ℝ) (a : LieAlgebraBasisIndex k r) : Continuous (e δ a) :=
  (continuous_complexPlaceEmbedding₃ a.1).comp ((AutomorphicRepresentationsGL.Loc.continuous_expG a.X).comp (continuous_const.mul continuous_id))

theorem e_add (δ : ℝ) (a : LieAlgebraBasisIndex k r) (s σ : ℝ) :
    e δ a (s + σ) = e δ a s * complexPlaceInclusion₂ a.1 (Matrix.isUnit_exp (((δ * σ : ℝ) : ℂ) • a.X)).unit := by
  unfold e
  rw [← map_mul]
  congr 1
  ext1
  simp only [IsUnit.unit_spec, Units.val_mul]
  rw [← Matrix.exp_add_of_commute]
  · congr 1
    push_cast
    rw [mul_add, add_smul]
  · exact ((Commute.refl a.X).smul_left _).smul_right _

end ArtinGaloisProofs.WhittakerSobolevBound

namespace ArtinGaloisProofs.WhittakerSobolevBound
open ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.AutomorphicHeckeAnalysis
variable {k : Type} [Field k] [NumberField k] {r : ℕ}

theorem l1_real (φ φ' : ℝ → ℂ) (hφ : ∀ s, HasDerivAt φ (φ' s) s) (hc : Continuous φ') :
    ‖φ 0‖ ≤ (∫ s in (0 : ℝ)..1, ‖φ s‖) + ∫ s in (0 : ℝ)..1, ‖φ' s‖ := by
  have hφc : Continuous φ := continuous_iff_continuousAt.2 fun s => (hφ s).continuousAt
  set c := ∫ s in (0 : ℝ)..1, ‖φ' s‖
  have key : ∀ τ ∈ Set.Icc (0 : ℝ) 1, ‖φ 0‖ ≤ ‖φ τ‖ + c := by
    intro τ hτ
    have ftc : ∫ s in (0 : ℝ)..τ, φ' s = φ τ - φ 0 :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => hφ s) (hc.intervalIntegrable _ _)
    have h1 : ‖∫ s in (0 : ℝ)..τ, φ' s‖ ≤ ∫ s in (0 : ℝ)..τ, ‖φ' s‖ :=
      intervalIntegral.norm_integral_le_integral_norm hτ.1
    have h2 : ∫ s in (0 : ℝ)..τ, ‖φ' s‖ ≤ c :=
      intervalIntegral.integral_mono_interval le_rfl hτ.1 hτ.2
        (Filter.Eventually.of_forall fun _ => norm_nonneg _) (hc.norm.intervalIntegrable _ _)
    calc ‖φ 0‖ = ‖φ τ - ∫ s in (0 : ℝ)..τ, φ' s‖ := by rw [ftc, sub_sub_cancel]
      _ ≤ ‖φ τ‖ + ‖∫ s in (0 : ℝ)..τ, φ' s‖ := norm_sub_le _ _
      _ ≤ ‖φ τ‖ + c := by linarith
  calc ‖φ 0‖ = ∫ _ in (0 : ℝ)..1, ‖φ 0‖ := by simp
    _ ≤ ∫ τ in (0 : ℝ)..1, (‖φ τ‖ + c) :=
        intervalIntegral.integral_mono_on zero_le_one intervalIntegrable_const
          ((hφc.norm.add continuous_const).intervalIntegrable _ _) key
    _ = (∫ s in (0 : ℝ)..1, ‖φ s‖) + c := by
        rw [intervalIntegral.integral_add (hφc.norm.intervalIntegrable _ _) intervalIntegrable_const]
        simp

variable [IsTotallyComplex k]

theorem hasDeriv_e (δ : ℝ) (b : LieAlgebraBasisIndex k r) (F : RamanujanSelberg.G k r → ℂ)
    (hd : ∀ x, DifferentiableAt ℝ (fun t : ℝ => F (x * complexPlaceInclusion₂ b.1 (Matrix.isUnit_exp ((t : ℂ) • b.X)).unit)) 0)
    (x : RamanujanSelberg.G k r) (s0 : ℝ) :
    HasDerivAt (fun s => F (x * e δ b s)) (δ • RamanujanSelberg.lie (complexPlaceInclusion₂ b.1) b.X F (x * e δ b s0)) s0 := by
  set ψ := fun t : ℝ => F ((x * e δ b s0) * complexPlaceInclusion₂ b.1 (Matrix.isUnit_exp ((t : ℂ) • b.X)).unit)
  have hψ : HasDerivAt ψ (RamanujanSelberg.lie (complexPlaceInclusion₂ b.1) b.X F (x * e δ b s0)) (δ * (s0 - s0)) := by
    rw [sub_self, mul_zero]
    exact (hd (x * e δ b s0)).hasDerivAt
  have hh : HasDerivAt (fun s : ℝ => δ * (s - s0)) δ s0 := by
    simpa using ((hasDerivAt_id s0).sub_const s0).const_mul δ
  have := hψ.scomp s0 hh
  refine this.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s => ?_)
  show F (x * e δ b s) = F ((x * e δ b s0) * complexPlaceInclusion₂ b.1 (Matrix.isUnit_exp (((δ * (s - s0) : ℝ) : ℂ) • b.X)).unit)
  rw [mul_assoc, ← e_add, add_sub_cancel]

theorem pt1 (δ : ℝ) (hδ : 0 ≤ δ) (b : LieAlgebraBasisIndex k r) (F : RamanujanSelberg.G k r → ℂ)
    (hd : ∀ x, DifferentiableAt ℝ (fun t : ℝ => F (x * complexPlaceInclusion₂ b.1 (Matrix.isUnit_exp ((t : ℂ) • b.X)).unit)) 0)
    (hc : Continuous (RamanujanSelberg.lie (complexPlaceInclusion₂ b.1) b.X F)) (x : RamanujanSelberg.G k r) :
    ‖F x‖ ≤ ArtinGalois.AutomorphicHeckeAnalysis.J δ [b] (fun y => ‖F y‖) x + δ * ArtinGalois.AutomorphicHeckeAnalysis.J δ [b] (fun y => ‖RamanujanSelberg.lie (complexPlaceInclusion₂ b.1) b.X F y‖) x := by
  have h := l1_real (fun s => F (x * e δ b s)) (fun s => δ • RamanujanSelberg.lie (complexPlaceInclusion₂ b.1) b.X F (x * e δ b s))
    (fun s => hasDeriv_e δ b F hd x s) ((hc.comp (continuous_const.mul (e_cont δ b))).const_smul δ)
  have e0 : e δ b 0 = 1 := by
    show complexPlaceInclusion₂ b.1 (AutomorphicRepresentationsGL.matrixExpGL b.X (δ * 0)) = 1
    rw [mul_zero, AutomorphicRepresentationsGL.Loc.expG_zero, map_one]
  simp only [e0, mul_one] at h
  refine h.trans (le_of_eq ?_)
  simp only [ArtinGalois.AutomorphicHeckeAnalysis.J, norm_smul, Real.norm_eq_abs, abs_of_nonneg hδ]
  rw [intervalIntegral.integral_const_mul]

end ArtinGaloisProofs.WhittakerSobolevBound

namespace ArtinGaloisProofs.WhittakerSobolevBound
open ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.AutomorphicHeckeAnalysis
variable {k : Type} [Field k] [NumberField k] {r : ℕ} [IsTotallyComplex k]

theorem J_cont (δ : ℝ) : ∀ (ls : List (LieAlgebraBasisIndex k r)) (φ : RamanujanSelberg.G k r → ℝ), Continuous φ → Continuous (ArtinGalois.AutomorphicHeckeAnalysis.J δ ls φ)
  | [], φ, hφ => hφ
  | a :: ls, φ, hφ => by
      have h := J_cont δ ls φ hφ
      show Continuous fun g => ∫ s in (0 : ℝ)..1, ArtinGalois.AutomorphicHeckeAnalysis.J δ ls φ (g * e δ a s)
      have hu : Continuous (Function.uncurry fun (g : RamanujanSelberg.G k r) (s : ℝ) => ArtinGalois.AutomorphicHeckeAnalysis.J δ ls φ (g * e δ a s)) :=
        h.comp (continuous_fst.mul ((e_cont δ a).comp continuous_snd))
      exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hu 0 1

theorem J_lin (δ c : ℝ) : ∀ (ls : List (LieAlgebraBasisIndex k r)) (φ ψ : RamanujanSelberg.G k r → ℝ), Continuous φ → Continuous ψ → ∀ g,
    ArtinGalois.AutomorphicHeckeAnalysis.J δ ls (fun x => φ x + c * ψ x) g = ArtinGalois.AutomorphicHeckeAnalysis.J δ ls φ g + c * ArtinGalois.AutomorphicHeckeAnalysis.J δ ls ψ g
  | [], φ, ψ, _, _, g => rfl
  | a :: ls, φ, ψ, hφ, hψ, g => by
      show ∫ s in (0 : ℝ)..1, ArtinGalois.AutomorphicHeckeAnalysis.J δ ls (fun x => φ x + c * ψ x) (g * e δ a s) =
        (∫ s in (0 : ℝ)..1, ArtinGalois.AutomorphicHeckeAnalysis.J δ ls φ (g * e δ a s)) + c * ∫ s in (0 : ℝ)..1, ArtinGalois.AutomorphicHeckeAnalysis.J δ ls ψ (g * e δ a s)
      have hc : ∀ f : RamanujanSelberg.G k r → ℝ, Continuous f → Continuous fun s : ℝ => ArtinGalois.AutomorphicHeckeAnalysis.J δ ls f (g * e δ a s) :=
        fun f hf => (J_cont δ ls f hf).comp (continuous_const.mul (e_cont δ a))
      simp only [J_lin δ c ls φ ψ hφ hψ]
      rw [intervalIntegral.integral_add ((hc φ hφ).intervalIntegrable 0 1)
        (show IntervalIntegrable (fun s : ℝ => c * ArtinGalois.AutomorphicHeckeAnalysis.J δ ls ψ (g * e δ a s)) MeasureTheory.volume 0 1 from
          (continuous_const.mul (hc ψ hψ)).intervalIntegrable _ _), intervalIntegral.integral_const_mul]

theorem J_mono (δ : ℝ) : ∀ (ls : List (LieAlgebraBasisIndex k r)) (φ ψ : RamanujanSelberg.G k r → ℝ), Continuous φ → Continuous ψ →
    (∀ x, φ x ≤ ψ x) → ∀ g, ArtinGalois.AutomorphicHeckeAnalysis.J δ ls φ g ≤ ArtinGalois.AutomorphicHeckeAnalysis.J δ ls ψ g
  | [], φ, ψ, _, _, h, g => h g
  | a :: ls, φ, ψ, hφ, hψ, h, g => by
      show ∫ s in (0 : ℝ)..1, ArtinGalois.AutomorphicHeckeAnalysis.J δ ls φ (g * e δ a s) ≤ ∫ s in (0 : ℝ)..1, ArtinGalois.AutomorphicHeckeAnalysis.J δ ls ψ (g * e δ a s)
      have hc : ∀ f : RamanujanSelberg.G k r → ℝ, Continuous f → Continuous fun s : ℝ => ArtinGalois.AutomorphicHeckeAnalysis.J δ ls f (g * e δ a s) :=
        fun f hf => (J_cont δ ls f hf).comp (continuous_const.mul (e_cont δ a))
      exact intervalIntegral.integral_mono_on zero_le_one ((hc φ hφ).intervalIntegrable _ _)
        ((hc ψ hψ).intervalIntegrable _ _) fun s _ => J_mono δ ls φ ψ hφ hψ h _

theorem J_snoc (δ : ℝ) (b : LieAlgebraBasisIndex k r) : ∀ (ls : List (LieAlgebraBasisIndex k r)) (φ : RamanujanSelberg.G k r → ℝ) g,
    ArtinGalois.AutomorphicHeckeAnalysis.J δ (ls ++ [b]) φ g = ArtinGalois.AutomorphicHeckeAnalysis.J δ ls (ArtinGalois.AutomorphicHeckeAnalysis.J δ [b] φ) g
  | [], φ, g => rfl
  | a :: ls, φ, g => by
      show ∫ s in (0 : ℝ)..1, ArtinGalois.AutomorphicHeckeAnalysis.J δ (ls ++ [b]) φ (g * e δ a s) =
        ∫ s in (0 : ℝ)..1, ArtinGalois.AutomorphicHeckeAnalysis.J δ ls (ArtinGalois.AutomorphicHeckeAnalysis.J δ [b] φ) (g * e δ a s)
      simp only [J_snoc δ b ls φ]

theorem norm_le_of_sobolev_iteratedIntegral_le (δ : ℝ) (hδ : 0 ≤ δ) (j : ℕ) (F : RamanujanSelberg.G k r → ℂ) (hF : HasSobolevSmoothness j F) (g : RamanujanSelberg.G k r) :
    ∀ ls : List (LieAlgebraBasisIndex k r), ls.length ≤ j → ∀ B : ℝ, (∀ l : List (LieAlgebraBasisIndex k r), l.length ≤ ls.length →
      ArtinGalois.AutomorphicHeckeAnalysis.J δ ls (fun x => ‖der l F x‖) g ≤ B) → ‖F g‖ ≤ (1 + δ) ^ ls.length * B := by
  intro ls
  induction ls using List.reverseRecOn with
  | nil =>
      intro _ B h
      have := h [] le_rfl
      simp only [List.length_nil, pow_zero, one_mul]
      exact this
  | append_singleton ls b ih =>
      intro hlen B h
      rw [List.length_append, List.length_singleton] at hlen h ⊢
      have hl : ls.length ≤ j := by omega
      have key : ∀ l : List (LieAlgebraBasisIndex k r), l.length ≤ ls.length →
          ArtinGalois.AutomorphicHeckeAnalysis.J δ ls (fun x => ‖der l F x‖) g ≤ (1 + δ) * B := by
        intro l hl'
        have c0 : Continuous (der l F) := (hF l (by omega)).1
        have c1 : Continuous (der (b :: l) F) := (hF (b :: l) (by simp; omega)).1
        have hd := (hF l (by omega)).2 (by omega) b
        have m := J_mono δ ls (fun x => ‖der l F x‖)
          (fun x => ArtinGalois.AutomorphicHeckeAnalysis.J δ [b] (fun y => ‖der l F y‖) x + δ * ArtinGalois.AutomorphicHeckeAnalysis.J δ [b] (fun y => ‖der (b :: l) F y‖) x)
          c0.norm (((J_cont δ [b] _ c0.norm)).add (continuous_const.mul (J_cont δ [b] _ c1.norm)))
          (fun x => pt1 δ hδ b (der l F) hd c1 x) g
        rw [J_lin δ δ ls _ _ (J_cont δ [b] _ c0.norm) (J_cont δ [b] _ c1.norm), ← J_snoc, ← J_snoc] at m
        have h1 := h l (by omega)
        have h2 := h (b :: l) (by simp; omega)
        calc _ ≤ _ := m
          _ ≤ B + δ * B := by gcongr
          _ = (1 + δ) * B := by ring
      have := ih hl ((1 + δ) * B) key
      calc ‖F g‖ ≤ (1 + δ) ^ ls.length * ((1 + δ) * B) := this
        _ = (1 + δ) ^ (ls.length + 1) * B := by ring

theorem pb1 : ArtinGalois.AutomorphicHeckeAnalysis.LocalSobolevBound := by
  intro k _ _ _ r _ _ δ hδ
  exact ⟨(lets (k := k) (r := r)).length, (1 + δ) ^ (lets (k := k) (r := r)).length,
    fun f hf g B hB => norm_le_of_sobolev_iteratedIntegral_le δ hδ.le _ f hf g lets le_rfl B hB⟩

end ArtinGaloisProofs.WhittakerSobolevBound
