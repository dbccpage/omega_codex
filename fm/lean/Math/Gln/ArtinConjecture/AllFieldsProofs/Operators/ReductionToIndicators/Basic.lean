import Gln.ArtinConjecture.AllFields.EveryField.Operators.Measure
set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
noncomputable section
open scoped Classical
open Matrix Filter Topology Function IsLocalRing
namespace ArtinAllFieldsProofs.TwistIndicatorReduction
open ArtinAllFields.EF.Op
open ArtinSoluble (PComplete IsFiniteZpModule)
open ArtinSoluble.L ArtinSoluble.L.Loc ArtinSoluble.L.Vec
open ArtinSoluble.C.Rec (Pole)
open ArtinAllFields.Kron (IsTest IsDist)
variable {p : ℕ} [Fact p.Prime] {𝔈 : Curve p} {K : PField p} [FiniteDimensional ℚ_[p] K] (F : Model 𝔈 K) {N : ℕ}
  {G : Type} [CommGroup G] [TopologicalSpace G] [IsFiniteZpModule p G] {E : Edge p G} (S : Site K E)
  {Λ : Type} [CommRing Λ] [IsLocalRing Λ] [IsNoetherianRing Λ] [IsAdicComplete (maximalIdeal Λ) Λ] [PComplete p Λ]

theorem continuous_det : Continuous (fun y : GL (Fin N) K => y.det) := by
  refine Units.continuous_iff.2 ⟨?_, ?_⟩
  · simp only [comp_def, Matrix.GeneralLinearGroup.val_det_apply]; exact Units.continuous_val.matrix_det
  · simp only [← map_inv, Matrix.GeneralLinearGroup.val_det_apply]; exact Units.continuous_coe_inv.matrix_det

theorem twist_le (η : G →* Λˣ) (hη : ∀ g, (η g : Λ) - 1 ∈ maximalIdeal Λ) :
    E.𝕀 Λ ≤ (E.𝕀 Λ).comap (E.twist η hη) := fun y m => by
  simpa using add_mem (E.twist_sub_mem η hη y) m

theorem twist_pow_mem (η : G →* Λˣ) (hη : ∀ g, (η g : Λ) - 1 ∈ maximalIdeal Λ) (e : ℕ) {x : E.𝔸 Λ}
    (hx : x ∈ E.𝕀 Λ ^ e) : E.twist η hη x ∈ E.𝕀 Λ ^ e :=
  (E.𝕀 Λ).le_comap_pow _ e (Ideal.pow_right_mono (twist_le η hη) e hx)

theorem char_smooth (η : G →* Λˣ) (hη : ∀ g, (η g : Λ) - 1 ∈ maximalIdeal Λ) (e : ℕ) :
    IsLocallyConstant (Ideal.Quotient.mk (E.𝕀 Λ ^ e) ∘
      fun g : GL (Fin N) K => algebraMap Λ (E.𝔸 Λ) (η (S.π g.det))⁻¹.val) := by
  refine LocalMeasure.smooth_iff.2 fun x => ?_
  obtain ⟨U, hU⟩ := ArtinSoluble.Iwasawa.AdicCont.of_sub_one_mem (PComplete.mem_maximalIdeal p Λ) hη e
  have cont : Continuous fun y : GL (Fin N) K => S.π y.det * (S.π x.det)⁻¹ :=
    (S.π.continuous.comp continuous_det).mul continuous_const
  have tend : Tendsto (fun y : GL (Fin N) K => S.π y.det * (S.π x.det)⁻¹) (𝓝 x) (𝓝 1) := by
    simpa using cont.tendsto x
  filter_upwards [tend U.mem_nhds_one] with y hy
  have eq : S.π y.det = (S.π y.det * (S.π x.det)⁻¹) * S.π x.det := by rw [inv_mul_cancel_right]
  have hq : (η (S.π y.det * (S.π x.det)⁻¹) : Λ) - 1 ∈ maximalIdeal Λ ^ e := hU _ hy
  show algebraMap Λ (E.𝔸 Λ) (η (S.π y.det))⁻¹.val - algebraMap Λ (E.𝔸 Λ) (η (S.π x.det))⁻¹.val ∈ E.𝕀 Λ ^ e
  generalize S.π y.det * (S.π x.det)⁻¹ = q at hq eq
  rw [eq, map_mul, mul_inv, Units.val_mul, ← map_sub]
  refine (E.𝕀 Λ).le_comap_pow _ e (Ideal.pow_right_mono (Weak.max_le Λ E) e ?_)
  have key : ((η q)⁻¹ : Λˣ).val * ((η (S.π x.det))⁻¹ : Λˣ).val - ((η (S.π x.det))⁻¹ : Λˣ).val =
      -((((η q)⁻¹ : Λˣ).val * ((η q : Λ) - 1)) * ((η (S.π x.det))⁻¹ : Λˣ).val) := by
    rw [mul_sub, Units.inv_mul]; ring
  rw [key]
  exact neg_mem (Ideal.mul_mem_right _ _ (Ideal.mul_mem_left _ _ hq))

theorem isCont_tw (η : G →* Λˣ) (hη : ∀ g, (η g : Λ) - 1 ∈ maximalIdeal Λ) {f : GL (Fin N) K → E.𝔸 Λ}
    (hf : IsCont (E.𝕀 Λ) f) :
    IsCont (E.𝕀 Λ) fun g : GL (Fin N) K => (η (S.π g.det))⁻¹.val • E.twist η hη (f g) := by
  simp only [Algebra.smul_def]
  exact (hf.map (E.twist η hη) (twist_le η hη)).mul_left (char_smooth S η hη)

theorem isCont_shear {ψ : GL (Fin N) K → E.𝔸 Λ} (h : IsCont (E.𝕀 Λ) ψ) :
    IsCont (E.𝕀 Λ) fun q : (Z2 p)ˣ × GL (Fin N) K => ψ (cen N F q.1 * q.2) := by
  have h2 : IsCont (E.𝕀 Λ) fun q : (Z2 p)ˣ × GL (Fin N) K => ψ q.2 :=
    ⟨.intro (isCompact_univ.prod h.1) fun q n => image_eq_zero_of_notMem_tsupport fun k => n ⟨trivial, k⟩,
      fun e => (h.2 e).comp_continuous continuous_snd⟩
  have c := CoefficientExtension₂.continuous_cen (N := N) F
  let e : (Z2 p)ˣ × GL (Fin N) K ≃ₜ (Z2 p)ˣ × GL (Fin N) K :=
    { toFun := fun q => (q.1, cen N F q.1 * q.2)
      invFun := fun q => (q.1, (cen N F q.1)⁻¹ * q.2)
      left_inv := fun q => by simp
      right_inv := fun q => by simp
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  exact h2.precomp e.isClosedEmbedding

section Main
variable [Fact (7 ≤ p)] (s : Bool) [NeZero N] (Λ) [Algebra (Z2 p) Λ]

variable (N) in
theorem of_ite' (η : G →* Λˣ) (hη : ∀ g, (η g : Λ) - 1 ∈ maximalIdeal Λ) (v : Set (Z2 p)ˣ → E.𝔸 Λ) (hv : IsUnitDist v)
    (h : ∀ U : Set (GL (Fin N) K), IsTest .univ U → ∀ α,
      E.twist η hη (mu F s S Λ (fun y => if y ∈ U then (1 : E.𝔸 Λ) else 0) α) =
        adic (E.𝕀 Λ) v fun z => mu F s S Λ (fun g => (η (S.π (cen N F z * g).det))⁻¹.val •
          E.twist η hη (if cen N F z * g ∈ U then (1 : E.𝔸 Λ) else 0)) α) :
    ∀ f : GL (Fin N) K → E.𝔸 Λ, IsCont (E.𝕀 Λ) f → ∀ α, E.twist η hη (mu F s S Λ f α) =
      adic (E.𝕀 Λ) v fun z => mu F s S Λ (fun g => (η (S.π (cen N F z * g).det))⁻¹.val • E.twist η hη (f (cen N F z * g))) α := by
  intro f hf α
  have m := isMeas F s N S Λ
  have hin : ∀ f : GL (Fin N) K → E.𝔸 Λ, IsCont (E.𝕀 Λ) f → IsCont (E.𝕀 Λ) fun q : (Z2 p)ˣ × GL (Fin N) K =>
      (η (S.π (cen N F q.1 * q.2).det))⁻¹.val • E.twist η hη (f (cen N F q.1 * q.2)) :=
    fun f hf => isCont_shear F (ψ := fun g => (η (S.π g.det))⁻¹.val • E.twist η hη (f g)) (isCont_tw S η hη hf)
  have hz : ∀ f : GL (Fin N) K → E.𝔸 Λ, IsCont (E.𝕀 Λ) f → ∀ z : (Z2 p)ˣ, IsCont (E.𝕀 Λ) fun g =>
      (η (S.π (cen N F z * g).det))⁻¹.val • E.twist η hη (f (cen N F z * g)) :=
    fun f hf z => (hin f hf).right z
  have hout : ∀ f : GL (Fin N) K → E.𝔸 Λ, IsCont (E.𝕀 Λ) f → ∀ α, IsCont (E.𝕀 Λ) fun z : (Z2 p)ˣ =>
      mu F s S Λ (fun g => (η (S.π (cen N F z * g).det))⁻¹.val • E.twist η hη (f (cen N F z * g))) α :=
    fun f hf α => by
      have := isCont_adic (I := E.𝕀 Λ) (m := meas F s S Λ α) (m.dist α) (hin f hf)
      exact this
  refine LocalMeasure.eq_of_sub (E.𝕀 Λ) fun e => ?_
  revert α
  refine hf.induction e (P := fun f => ∀ α, E.twist η hη (mu F s S Λ f α) - adic (E.𝕀 Λ) v (fun z => mu F s S Λ
    (fun g => (η (S.π (cen N F z * g).det))⁻¹.val • E.twist η hη (f (cen N F z * g))) α) ∈ E.𝕀 Λ ^ e) ?_ ?_ ?_
  · intro g hg k α
    refine sub_mem (twist_pow_mem η hη e (adic_mem_pow (m.dist α) hg k))
      (adic_mem_pow hv.dist (hout g hg α) fun z => adic_mem_pow (m.dist α) (hz g hg z) fun x => ?_)
    rw [Algebra.smul_def]
    exact Ideal.mul_mem_left _ _ (twist_pow_mem η hη e (k _))
  · intro f g hf hg Pf Pg α
    beta_reduce
    have e1 : mu F s S Λ (fun x => f x + g x) α = mu F s S Λ f α + mu F s S Λ g α := adic_add (m.dist α) hf hg
    have e2 : ∀ z : (Z2 p)ˣ, mu F s S Λ (fun x => (η (S.π (cen N F z * x).det))⁻¹.val •
        E.twist η hη (f (cen N F z * x) + g (cen N F z * x))) α =
        mu F s S Λ (fun x => (η (S.π (cen N F z * x).det))⁻¹.val • E.twist η hη (f (cen N F z * x))) α +
        mu F s S Λ (fun x => (η (S.π (cen N F z * x).det))⁻¹.val • E.twist η hη (g (cen N F z * x))) α := fun z => by
      refine Eq.trans ?_ (adic_add (m.dist α) (hz f hf z) (hz g hg z))
      show adic _ _ _ = adic _ _ _
      congr 1; funext x; simp only [map_add, smul_add]
    have e3 := adic_add hv.dist (hout f hf α) (hout g hg α)
    simp only [e2]
    rw [e1, map_add (E.twist η hη), e3]
    convert add_mem (Pf α) (Pg α) using 1
    abel
  · intro U b t α
    beta_reduce
    have t' : IsTest Set.univ U := ⟨t.compact, t.isOpen, Set.subset_univ _⟩
    have c1 : IsCont (E.𝕀 Λ) fun y : GL (Fin N) K => if y ∈ U then (1 : E.𝔸 Λ) else 0 := .of_isSchwartz (.ite t' 1)
    have e1 : mu F s S Λ (fun y => if y ∈ U then b else 0) α =
        mu F s S Λ (fun y => if y ∈ U then (1 : E.𝔸 Λ) else 0) α * b := by
      show adic _ _ _ = adic _ _ _ * b
      rw [adic_ite (m.dist α) t', adic_ite (m.dist α) t', mul_one]
    have e2 : ∀ z : (Z2 p)ˣ, mu F s S Λ (fun g => (η (S.π (cen N F z * g).det))⁻¹.val •
        E.twist η hη (if cen N F z * g ∈ U then b else 0)) α =
        mu F s S Λ (fun g => (η (S.π (cen N F z * g).det))⁻¹.val •
          E.twist η hη (if cen N F z * g ∈ U then (1 : E.𝔸 Λ) else 0)) α * E.twist η hη b := fun z => by
      refine Eq.trans ?_ (adic_mul_const (m.dist α) (hz _ c1 z) (E.twist η hη b))
      show adic _ _ _ = adic _ _ _
      congr 1; funext x
      split_ifs <;> simp
    have e3 := adic_mul_const hv.dist (hout _ c1 α) (E.twist η hη b)
    simp only [e2]
    rw [e1, map_mul (E.twist η hη), e3, h U t' α, sub_self]
    exact zero_mem _
end Main
