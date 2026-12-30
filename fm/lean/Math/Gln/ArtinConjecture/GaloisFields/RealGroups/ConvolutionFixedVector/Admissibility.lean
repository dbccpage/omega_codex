import Gln.ArtinConjecture.GaloisFields.RealGroups.ConvolutionFixedVector.UnitaryConjugation
set_option autoImplicit false
set_option linter.unusedSectionVars false
open Matrix MeasureTheory Filter
open scoped ComplexConjugate Topology
noncomputable section
namespace ArtinGaloisProofs.UnitaryFrobeniusReciprocity
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {N : ℕ}

def Z (f : Matrix (Fin N) (Fin N) ℂ → ℂ) : Matrix (Fin N) (Fin N) ℂ → ℂ := (InvertibleMatrices N).indicator f

theorem Z_on (f : Matrix (Fin N) (Fin N) ℂ → ℂ) {g : Matrix (Fin N) (Fin N) ℂ} (hg : IsUnit g.det) : Z f g = f g :=
  Set.indicator_of_mem (show g ∈ InvertibleMatrices N from hg) f

theorem Z_off (f : Matrix (Fin N) (Fin N) ℂ → ℂ) {g : Matrix (Fin N) (Fin N) ℂ} (hg : ¬IsUnit g.det) : Z f g = 0 :=
  Set.indicator_of_notMem (show g ∉ InvertibleMatrices N from hg) f

theorem Z_add (f f' : Matrix (Fin N) (Fin N) ℂ → ℂ) : Z (f + f') = Z f + Z f' := Set.indicator_add' _ f f'

theorem Z_smul (c : ℂ) (f : Matrix (Fin N) (Fin N) ℂ → ℂ) : Z (c • f) = c • Z f := Set.indicator_const_smul _ c f

theorem principalSeries_Z {l : Fin N → ℤ} {f : Matrix (Fin N) (Fin N) ℂ → ℂ} (hp : ArtinGalois.EllipticWhittakerLocal.IsInPrincipalSeries l f) : ArtinGalois.EllipticWhittakerLocal.IsInPrincipalSeries l (Z f) :=
  fun b g hb hbu hgu => by rw [Z_on _ (mul_mem hbu hgu), Z_on _ hgu]; exact hp b g hb hbu hgu

theorem Z_cont {f : Matrix (Fin N) (Fin N) ℂ → ℂ} (hf : ContinuousOn f (InvertibleMatrices N)) : ContinuousOn (Z f) (InvertibleMatrices N) :=
  hf.congr fun _ hg => Z_on f hg

def P (l : Fin N → ℤ) : Submodule ℂ (Matrix (Fin N) (Fin N) ℂ → ℂ) where
  carrier := {f | ArtinGalois.EllipticWhittakerLocal.IsInPrincipalSeries l f ∧ ContinuousOn f (InvertibleMatrices N)}
  zero_mem' := ⟨fun b g _ _ _ => by simp, continuousOn_const⟩
  add_mem' {f f'} hf hf' := ⟨fun b g hb hbu hgu => by
    simp only [Pi.add_apply, hf.1 b g hb hbu hgu, hf'.1 b g hb hbu hgu, mul_add], hf.2.add hf'.2⟩
  smul_mem' c f hf := ⟨fun b g hb hbu hgu => by
    simp only [Pi.smul_apply, smul_eq_mul, hf.1 b g hb hbu hgu]; ring, hf.2.const_smul c⟩

def PrincipalSeriesUnitaryHom (l : Fin N → ℤ) (V : Submodule ℂ (Matrix (Fin N) (Fin N) ℂ → ℂ)) :
    Submodule ℂ (V →ₗ[ℂ] (Matrix (Fin N) (Fin N) ℂ → ℂ)) where
  carrier := {T | ∀ f : V, (∀ g, ¬IsUnit g.det → T f g = 0) ∧ T f ∈ P l ∧
    ∀ k ∈ Matrix.unitaryGroup (Fin N) ℂ, ∀ f' : V, (∀ y, f'.1 y = f.1 (y * k)) →
      ∀ g, IsUnit g.det → T f (g * k) = T f' g}
  zero_mem' f := ⟨fun _ _ => rfl, (P l).zero_mem, fun _ _ _ _ _ _ => rfl⟩
  add_mem' {T T'} hT hT' f := ⟨fun g hg => by simp [(hT f).1 g hg, (hT' f).1 g hg],
    (P l).add_mem (hT f).2.1 (hT' f).2.1, fun k hk f' e g hg => by
      simp [(hT f).2.2 k hk f' e g hg, (hT' f).2.2 k hk f' e g hg]⟩
  smul_mem' c T hT f := ⟨fun g hg => by simp [(hT f).1 g hg], (P l).smul_mem c (hT f).2.1,
    fun k hk f' e g hg => by simp [(hT f).2.2 k hk f' e g hg]⟩

theorem finiteDimensional_principalSeriesUnitaryHom {l : Fin N → ℤ} {V : Submodule ℂ (Matrix (Fin N) (Fin N) ℂ → ℂ)} [FiniteDimensional ℂ V]
    (hV : ∀ f ∈ V, ∀ k ∈ Matrix.unitaryGroup (Fin N) ℂ, (fun y => f (y * k)) ∈ V) :
    FiniteDimensional ℂ (PrincipalSeriesUnitaryHom l V) := by
  let ev : PrincipalSeriesUnitaryHom l V →ₗ[ℂ] (V →ₗ[ℂ] ℂ) :=
    { toFun := fun T => (LinearMap.proj (1 : Matrix (Fin N) (Fin N) ℂ)).comp T.1
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  refine FiniteDimensional.of_injective ev (fun T T' hT => ?_)
  have h0 : ∀ f : V, T.1 f 1 = T'.1 f 1 := fun f => LinearMap.congr_fun hT f
  refine Subtype.ext (LinearMap.ext fun f => funext fun g => ?_)
  by_cases hg : IsUnit g.det
  · obtain ⟨b, k, hb, hbu, hk, rfl⟩ := iwasawa g hg
    rw [(T.2 f).2.1.1 b k hb hbu (unitary_unit hk), (T'.2 f).2.1.1 b k hb hbu (unitary_unit hk)]
    have h1 := (T.2 f).2.2 k hk ⟨_, hV f.1 f.2 k hk⟩ (fun _ => rfl) 1 one_unit
    have h2 := (T'.2 f).2.2 k hk ⟨_, hV f.1 f.2 k hk⟩ (fun _ => rfl) 1 one_unit
    rw [Matrix.one_mul] at h1 h2
    rw [h1, h2, h0]
  · rw [(T.2 f).1 g hg, (T'.2 f).1 g hg]

theorem principalSeriesAdmissibleClaim_main (N : ℕ) (l : Fin N → ℤ) (v : Matrix (Fin N) (Fin N) ℂ → ℂ) (hp : ArtinGalois.EllipticWhittakerLocal.IsInPrincipalSeries l v)
    (hu : ArtinGalois.EllipticWhittakerLocal.IsUnitaryGroupFinite v) (hc : ContinuousOn v (InvertibleMatrices N)) :
    ∃ E : Submodule ℂ (Matrix (Fin N) (Fin N) ℂ → ℂ), FiniteDimensional ℂ E ∧ v ∈ E ∧
    (∀ w ∈ E, ContinuousOn w (InvertibleMatrices N)) ∧
    ∀ h, ArtinGalois.EllipticWhittakerLocal.TestGL h → ArtinGalois.EllipticWhittakerLocal.IsUnitaryConjInvariant h → ∀ w ∈ E, ∃ w' ∈ E, ∀ g : Matrix (Fin N) (Fin N) ℂ,
      IsUnit g.det → ArtinGalois.EllipticWhittakerLocal.RightConvolutionAction h w g = w' g := by
  let V : Submodule ℂ (Matrix (Fin N) (Fin N) ℂ → ℂ) := Submodule.span ℂ {f : Matrix (Fin N) (Fin N) ℂ → ℂ |
    ∃ k ∈ Matrix.unitaryGroup (Fin N) ℂ, f = fun g => v (g * k)}
  have : FiniteDimensional ℂ V := hu
  have hvV : v ∈ V := Submodule.subset_span ⟨1, Submonoid.one_mem _, by simp⟩
  have hVP : V ≤ P l := Submodule.span_le.2 (by
    rintro _ ⟨k, hk, rfl⟩
    refine ⟨fun b g hb hbu hgu => ?_, hc.comp
      (Continuous.matrix_mul continuous_id continuous_const).continuousOn fun g hg => mul_mem hg (unitary_unit hk)⟩
    simp only [Matrix.mul_assoc]
    exact hp b (g * k) hb hbu (mul_mem hgu (unitary_unit hk)))
  have hV : ∀ f ∈ V, ∀ k ∈ Matrix.unitaryGroup (Fin N) ℂ, (fun y => f (y * k)) ∈ V := by
    intro f hf k hk
    induction hf using Submodule.span_induction with
    | mem f hf =>
      obtain ⟨k', hk', rfl⟩ := hf
      exact Submodule.subset_span ⟨k * k', Submonoid.mul_mem _ hk hk', by simp only [Matrix.mul_assoc]⟩
    | zero => exact V.zero_mem
    | add a b _ _ ha hb => exact V.add_mem ha hb
    | smul c a _ ha => exact V.smul_mem c ha
  have := finiteDimensional_principalSeriesUnitaryHom (l := l) hV
  let bas := Module.finBasis ℂ V
  let E : Submodule ℂ (Matrix (Fin N) (Fin N) ℂ → ℂ) :=
    (⨆ i, Submodule.map (LinearMap.applyₗ (bas i)) (PrincipalSeriesUnitaryHom l V)) ⊔ Submodule.span ℂ {v}
  have hTE : ∀ T ∈ PrincipalSeriesUnitaryHom l V, ∀ f : V, T f ∈ E := by
    intro T hT f
    rw [← bas.sum_repr f, map_sum]
    refine E.sum_mem fun i _ => ?_
    rw [map_smul]
    exact E.smul_mem _ (Submodule.mem_sup_left (Submodule.mem_iSup_of_mem i ⟨T, hT, rfl⟩))
  have hEC : ∀ w ∈ E, ContinuousOn w (InvertibleMatrices N) := by
    let C : Submodule ℂ (Matrix (Fin N) (Fin N) ℂ → ℂ) :=
      { carrier := {w | ContinuousOn w (InvertibleMatrices N)}
        zero_mem' := continuousOn_const
        add_mem' := fun ha hb => ha.add hb
        smul_mem' := fun c _ ha => ha.const_smul c }
    have : E ≤ C := sup_le (iSup_le fun i => by rintro _ ⟨T, hT, rfl⟩; exact (hT (bas i)).2.1.2)
      ((Submodule.span_singleton_le_iff_mem _ _).2 hc)
    exact fun w hw => this hw
  refine ⟨E, inferInstance, Submodule.mem_sup_right (Submodule.mem_span_singleton_self v), hEC,
    fun h hh hK w hw => ⟨Z (ArtinGalois.EllipticWhittakerLocal.RightConvolutionAction h w), ?_, fun g hg => (Z_on _ hg).symm⟩⟩
  let M : Submodule ℂ (Matrix (Fin N) (Fin N) ℂ → ℂ) :=
    { carrier := {w | ContinuousOn w (InvertibleMatrices N) ∧ Z (ArtinGalois.EllipticWhittakerLocal.RightConvolutionAction h w) ∈ E}
      zero_mem' := ⟨continuousOn_const, by
        convert E.zero_mem using 1
        funext g
        by_cases hg : IsUnit g.det
        · simp [Z_on _ hg, ArtinGalois.EllipticWhittakerLocal.RightConvolutionAction]
        · simp [Z_off _ hg]⟩
      add_mem' := fun {a b} ha hb => ⟨ha.1.add hb.1, by
        convert E.add_mem ha.2 hb.2 using 1
        funext g
        by_cases hg : IsUnit g.det
        · simp [Z_on _ hg, rightConvolution_add hh ha.1 hb.1 hg]
        · simp [Z_off _ hg]⟩
      smul_mem' := fun c a ha => ⟨ha.1.const_smul c, by
        convert E.smul_mem c ha.2 using 1
        rw [← Z_smul]; congr 1; funext g; exact rightConvolution_smul c g⟩ }
  have key : ∀ T ∈ PrincipalSeriesUnitaryHom l V, ∀ f : V, Z (ArtinGalois.EllipticWhittakerLocal.RightConvolutionAction h (T f)) ∈ E := by
    intro T hT f
    let T' : V →ₗ[ℂ] (Matrix (Fin N) (Fin N) ℂ → ℂ) :=
      { toFun := fun f => Z (ArtinGalois.EllipticWhittakerLocal.RightConvolutionAction h (T f))
        map_add' := fun a b => by
          funext g
          by_cases hg : IsUnit g.det
          · simp [Z_on _ hg, map_add, rightConvolution_add hh (hT a).2.1.2 (hT b).2.1.2 hg]
          · simp [Z_off _ hg]
        map_smul' := fun c a => by
          rw [map_smul, RingHom.id_apply, ← Z_smul]; congr 1; funext g; exact rightConvolution_smul c g }
    refine hTE T' (fun a => ⟨fun g hg => Z_off _ hg,
      ⟨principalSeries_Z (principalSeries_rightConvolution hh (hT a).2.1.1), Z_cont (continuousOn_rightConvolution hh (hT a).2.1.2)⟩, fun k hk a' e g hg => ?_⟩) f
    show Z (ArtinGalois.EllipticWhittakerLocal.RightConvolutionAction h (T a)) (g * k) = Z (ArtinGalois.EllipticWhittakerLocal.RightConvolutionAction h (T a')) g
    rw [Z_on _ (mul_mem hg (unitary_unit hk)), Z_on _ hg, rightConvolution_comm_unitary_translate hK hk]
    exact rightConvolution_congr hh (fun y hy => (hT a).2.2 k hk a' e y hy) hg
  have hEM : E ≤ M := by
    refine sup_le (iSup_le fun i => ?_) ((Submodule.span_singleton_le_iff_mem _ _).2 ⟨hc, ?_⟩)
    · rintro _ ⟨T, hT, rfl⟩
      exact ⟨(hT (bas i)).2.1.2, key T hT (bas i)⟩
    · let T0 : V →ₗ[ℂ] (Matrix (Fin N) (Fin N) ℂ → ℂ) :=
        { toFun := fun f => Z f.1
          map_add' := fun a b => Z_add a.1 b.1
          map_smul' := fun c a => Z_smul c a.1 }
      have h0 : T0 ∈ PrincipalSeriesUnitaryHom l V := fun a => ⟨fun g hg => Z_off _ hg,
        ⟨principalSeries_Z (hVP a.2).1, Z_cont (hVP a.2).2⟩, fun k hk a' e g hg => by
          show Z a.1 (g * k) = Z a'.1 g
          rw [Z_on _ (mul_mem hg (unitary_unit hk)), Z_on _ hg, e]⟩
      convert key T0 h0 ⟨v, hvV⟩ using 1
      funext g
      by_cases hg : IsUnit g.det
      · rw [Z_on _ hg, Z_on _ hg]
        exact rightConvolution_congr hh (fun y hy => (Z_on v hy).symm) hg
      · rw [Z_off _ hg, Z_off _ hg]
  exact (hEM hw).2

end ArtinGaloisProofs.UnitaryFrobeniusReciprocity

attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace in
theorem ArtinGalois.EllipticWhittakerLocal.principalSeriesAdmissibleClaim_holds : ArtinGalois.EllipticWhittakerLocal.PrincipalSeriesAdmissibleClaim := by
  unfold ArtinGalois.EllipticWhittakerLocal.PrincipalSeriesAdmissibleClaim ArtinGalois.EllipticWhittakerLocal.PrincipalSeriesAdmissible
  intro N l v _ hp hu hs
  exact ArtinGaloisProofs.UnitaryFrobeniusReciprocity.principalSeriesAdmissibleClaim_main N l v hp hu hs.continuousOn
