import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SurfaceQuotient.IntegralClasses.SemidirectProduct

namespace AbsoluteGrothendieck.SurfaceGroupFreeCover
open AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.DualityKoszulLatticeNorm
noncomputable section
variable (p : ℕ) [Fact p.Prime]

section
variable {Φ A : Type} [Group Φ] [TopologicalSpace Φ] [IsTopologicalGroup Φ]
  [AddCommGroup A] [Finite A] [DistribMulAction Φ A] {d : ℕ} {x : Fin d → (⊤ : Subgroup Φ)}

theorem semidirectProduct_finite_isPGroup (hP : ProP p Φ) (hA : ∃ k : ℕ, ∀ a : A, p ^ k • a = 0)
    (hO : IsOpen {y : Φ | ∀ a : A, y • a = a}) :
    IsOpen ((actionKernel Φ A : Subgroup Φ) : Set Φ) ∧ Finite (lm_S Φ A) ∧ IsPGroup p (lm_S Φ A) ∧
      IsPGroup p (Φ ⧸ actionKernel Φ A) := by
  have hU : IsOpen ((actionKernel Φ A : Subgroup Φ) : Set Φ) := hO
  obtain ⟨hfin, hpg⟩ := finite_and_isPGroup_quotient_of_proP₃ p hP (actionKernel Φ A) hU
  obtain ⟨h1, h2⟩ := lm_S_fin p Φ A hA hfin hpg
  exact ⟨hU, h1, h2, hpg⟩

theorem exists_crossedHom_of_free (hP : ProP p Φ) (hx : FreeSys p ⊤ d x) (hA : ∃ k : ℕ, ∀ a : A, p ^ k • a = 0)
    (hO : IsOpen {y : Φ | ∀ a : A, y • a = a}) (m : Fin d → A) :
    ∃ c : Φ → A, IsLocallyConstant c ∧ (∀ y z : Φ, c (y * z) = c y + y • c z) ∧ ∀ i, c (x i) = m i := by
  obtain ⟨hU, hSf, hS, hpg⟩ := semidirectProduct_finite_isPGroup p hP hA hO
  have := hSf
  obtain ⟨f, hfm, hfl, hfv⟩ := exists_locallyConstant_hom_of_freeSystem p hx hS
    (fun i => (⟨Multiplicative.ofAdd (m i), ((x i : Φ) : Φ ⧸ actionKernel Φ A)⟩ : lm_S Φ A))
  have : Finite (Φ ⧸ actionKernel Φ A) := (finite_and_isPGroup_quotient_of_proP₃ p hP (actionKernel Φ A) hU).1
  have hr : (fun g => (f g).right) = (fun g : Φ => (g : Φ ⧸ actionKernel Φ A)) :=
    locallyConstant_hom_unique_of_freeSystem p hx hpg _ _ (fun a b => by simp only [hfm, SemidirectProduct.mul_right])
      (fun a b => QuotientGroup.mk_mul _ a b) (hfl.comp (fun s : lm_S Φ A => s.right))
      (isLocallyConstant_quotient_mk_of_isOpen₃ _ hU) (fun i => by show (f (x i)).right = _; rw [hfv])
  refine ⟨fun g => Multiplicative.toAdd (f g).left,
    hfl.comp (fun s : lm_S Φ A => Multiplicative.toAdd s.left), fun a b => ?_,
    fun i => by show Multiplicative.toAdd (f (x i)).left = _; rw [hfv]; rfl⟩
  have h2 : (f a).right = (a : Φ ⧸ actionKernel Φ A) := congrFun hr a
  show Multiplicative.toAdd (f (a * b)).left = _
  rw [hfm a b, SemidirectProduct.mul_left, h2, toAdd_mul]
  rfl

theorem crossedHom_unique_of_free (hP : ProP p Φ) (hx : FreeSys p ⊤ d x) (hA : ∃ k : ℕ, ∀ a : A, p ^ k • a = 0)
    (hO : IsOpen {y : Φ | ∀ a : A, y • a = a}) (c c' : Φ → A) (hc : IsLocallyConstant c)
    (hcx : ∀ y z : Φ, c (y * z) = c y + y • c z) (hc' : IsLocallyConstant c')
    (hcx' : ∀ y z : Φ, c' (y * z) = c' y + y • c' z) (hv : ∀ i, c (x i) = c' (x i)) : c = c' := by
  obtain ⟨hU, hSf, hS, -⟩ := semidirectProduct_finite_isPGroup p hP hA hO
  have := hSf
  have key : ∀ e : Φ → A, (∀ y z : Φ, e (y * z) = e y + y • e z) → ∀ a b : Φ,
      (⟨Multiplicative.ofAdd (e (a * b)), ((a * b : Φ) : Φ ⧸ actionKernel Φ A)⟩ : lm_S Φ A) =
        ⟨Multiplicative.ofAdd (e a), (a : Φ ⧸ actionKernel Φ A)⟩ * ⟨Multiplicative.ofAdd (e b), (b : Φ ⧸ actionKernel Φ A)⟩ := by
    intro e he a b
    ext
    · rw [SemidirectProduct.mul_left, he]
      rfl
    · rfl
  have hlc : ∀ e : Φ → A, IsLocallyConstant e →
      IsLocallyConstant (fun g => (⟨Multiplicative.ofAdd (e g), (g : Φ ⧸ actionKernel Φ A)⟩ : lm_S Φ A)) :=
    fun e he => lc_of2 he (isLocallyConstant_quotient_mk_of_isOpen₃ _ hU)
      (fun a b h1 h2 => congrArg₂ (fun u v => (⟨Multiplicative.ofAdd u, v⟩ : lm_S Φ A)) h1 h2)
  have := locallyConstant_hom_unique_of_freeSystem p hx hS
    (fun g => (⟨Multiplicative.ofAdd (c g), (g : Φ ⧸ actionKernel Φ A)⟩ : lm_S Φ A))
    (fun g => (⟨Multiplicative.ofAdd (c' g), (g : Φ ⧸ actionKernel Φ A)⟩ : lm_S Φ A))
    (key c hcx) (key c' hcx') (hlc c hc) (hlc c' hc') (fun i => by simp only [hv i])
  funext g
  have h := congrArg (fun s : lm_S Φ A => Multiplicative.toAdd s.left) (congrFun this g)
  simpa using h

end
end
end AbsoluteGrothendieck.SurfaceGroupFreeCover
