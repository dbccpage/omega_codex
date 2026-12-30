import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.ConjugateComponents.RestrictionAlongPlaces
set_option autoImplicit false
open NumberField IsDedekindDomain
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.e_conj
open LocalCorrespondence (lf WD)

@[instance_reducible]
def algS {F K : Type} [Field F] [Field K] [Algebra F K] (s : K ≃ₐ[F] K) : Algebra K K :=
  s.toRingEquiv.toRingHom.toAlgebra

def extSelf (x : LocalCorrespondence.LF) : LocalCorrespondence.Ext x x := ⟨RingHom.id _, continuous_id, RingEquiv.refl _, fun _ => rfl⟩

section loc
variable {F K : Type} [Field F] [NumberField F] [Field K] [NumberField K] [Algebra F K]

theorem fd {v : RamanujanSelberg.Pl F} {w : RamanujanSelberg.Pl K} (e : LocalCorrespondence.Ext (lf v) (lf w)) (he : e.Over) :
    @Module.Finite (lf v).K (lf w).K _ _ (Module.compHom (lf w).K e.f) := by
  let _ : Module (lf v).K (lf w).K := Module.compHom (lf w).K e.f
  have _ : ContinuousSMul (lf v).K (lf w).K := ⟨(e.cont.comp continuous_fst).mul continuous_snd⟩
  let b := Module.finBasis F K
  let S := Submodule.span (lf v).K (Set.range fun i => algebraMap K (lf w).K (b i))
  have _ : FiniteDimensional (lf v).K S := FiniteDimensional.span_of_finite _ (Set.finite_range _)
  have hS : IsClosed (S : Set (lf w).K) := S.closed_of_finiteDimensional
  have hsub : Set.range (algebraMap K (lf w).K) ⊆ S := by
    rintro _ ⟨y, rfl⟩
    rw [← b.sum_repr y, map_sum]
    refine Submodule.sum_mem _ fun i _ => ?_
    have : algebraMap K (lf w).K (b.repr y i • b i) =
        (algebraMap F (lf v).K (b.repr y i)) • algebraMap K (lf w).K (b i) := by
      show _ = e.f _ * _
      rw [he, Algebra.smul_def, map_mul]
    rw [this]
    exact S.smul_mem _ (Submodule.subset_span ⟨i, rfl⟩)
  have htop : S = ⊤ := eq_top_iff.2 fun z _ =>
    closure_minimal hsub hS (HeightOneSpectrum.denseRange_algebraMap K w z)
  exact Module.finite_def.2 (htop ▸ Submodule.fg_span (Set.finite_range _))

theorem conj_ext (hL : LocalCorrespondence.LLC) (hG : IsGalois F K) {v : RamanujanSelberg.Pl F} {w w' : RamanujanSelberg.Pl K} (e : LocalCorrespondence.Ext (lf v) (lf w))
    (e' : LocalCorrespondence.Ext (lf v) (lf w')) (he : e.Over) (he' : e'.Over) :
    ∃ (s : K ≃ₐ[F] K) (c : LocalCorrespondence.Ext (lf w) (lf w')), @LocalCorrespondence.Ext.Over K K _ _ _ _ (algS s) w w' c ∧
      (∀ h : (lf w).W, ∃ g₀, c.Im g₀ h) ∧
      ∀ {m : ℕ} (Z : WD (lf v) m) (Y : WD (lf w) m) (Y' : WD (lf w') m), WD.IsRes e Z Y → WD.IsRes e' Z Y' →
        WD.IsRes c Y Y' := by
  have := hG
  obtain ⟨s, hs⟩ : ∃ s : K ≃ₐ[F] K, ∀ y, sig e y = sig e' (s y) := by
    let _ : Algebra K (lf v).Kb := (sig e').toAlgebra
    have : IsScalarTower F K (lf v).Kb := IsScalarTower.of_algebraMap_eq fun a => by
      show _ = sig e' (algebraMap F K a)
      rw [IsScalarTower.algebraMap_apply F (lf v).K (lf v).Kb]
      exact (RingHom.congr_fun (sig_comp e' he') a).symm
    have hc : ∀ a : F, sig e (algebraMap F K a) = algebraMap F (lf v).Kb a := fun a => by
      rw [IsScalarTower.algebraMap_apply F (lf v).K (lf v).Kb]
      exact RingHom.congr_fun (sig_comp e he) a
    let φ : K →ₐ[F] (lf v).Kb := AlgHom.mk (sig e) hc
    let t : K →ₐ[F] K := φ.restrictNormal K
    refine ⟨AlgEquiv.ofBijective t t.bijective, fun y => ?_⟩
    exact (φ.restrictNormal_commutes K y).symm
  let γ : (lf w).Kb ≃+* (lf w').Kb := e.b.symm.trans e'.b
  have hK := exists_algebraMap_eq_of_over hG e' e he' he
  choose f hf using hK
  have inj := (algebraMap (lf w').K (lf w').Kb).injective
  have hf' : ∀ z, algebraMap (lf w').K (lf w').Kb (f z) = γ (algebraMap (lf w).K (lf w).Kb z) := fun z => (hf z).symm
  let fr : (lf w).K →+* (lf w').K :=
    { toFun := f
      map_one' := inj (by rw [hf', map_one, map_one, map_one])
      map_mul' := fun a b => inj (by rw [map_mul, hf', hf', hf', map_mul, map_mul])
      map_zero' := inj (by rw [hf', map_zero, map_zero, map_zero])
      map_add' := fun a b => inj (by rw [map_add, hf', hf', hf', map_add, map_add]) }
  have hfe : ∀ a, fr (e.f a) = e'.f a := fun a => inj (by
    show algebraMap _ _ (f (e.f a)) = _
    rw [hf', ← e.comm, ← e'.comm]
    show e'.b (e.b.symm (e.b _)) = _
    rw [RingEquiv.symm_apply_apply])
  have hcont : Continuous fr := by
    let _ : Module (lf v).K (lf w).K := Module.compHom (lf w).K e.f
    let _ : Module (lf v).K (lf w').K := Module.compHom (lf w').K e'.f
    have _ : ContinuousSMul (lf v).K (lf w).K := ⟨(e.cont.comp continuous_fst).mul continuous_snd⟩
    have _ : ContinuousSMul (lf v).K (lf w').K := ⟨(e'.cont.comp continuous_fst).mul continuous_snd⟩
    have _ : Module.Finite (lf v).K (lf w).K := fd e he
    let lm : (lf w).K →ₗ[(lf v).K] (lf w').K :=
      { toFun := fr
        map_add' := fr.map_add
        map_smul' := fun a z => by
          show fr (e.f a * z) = e'.f a * fr z
          rw [map_mul, hfe] }
    exact LinearMap.continuous_of_finiteDimensional lm
  let c : LocalCorrespondence.Ext (lf w) (lf w') := ⟨fr, hcont, γ, fun a => (hf' a).symm⟩
  refine ⟨s, c, fun a => inj ?_, fun h => ?_, fun {m} Z Y Y' hY hY' => ?_⟩
  · show algebraMap _ _ (f (algebraMap K (lf w).K a)) = algebraMap _ _ (algebraMap K (lf w').K (s a))
    rw [hf']
    show e'.b (sig e a) = _
    rw [hs a]
    show e'.b (e'.b.symm _) = _
    rw [RingEquiv.apply_symm_apply]
    rfl
  · have hsub := hs_sub (extSelf (lf w)) c (q_eq hL hG e e' he he') (fun z => by
      obtain ⟨t, ht⟩ := exists_algebraMap_eq_of_over hG e e' he he' z
      exact ⟨t, ht⟩)
    exact hsub ⟨h, fun _ => rfl⟩
  · obtain ⟨X, hXN, hX⟩ := hY
    obtain ⟨X', hXN', hX'⟩ := hY'
    refine ⟨X' * X⁻¹, ?_, fun g₀ h hi => ?_⟩
    · show Y'.N * (X'.val * X.inv) = (X'.val * X.inv) * Y.N
      rw [← Matrix.mul_assoc, hXN', Matrix.mul_assoc, Matrix.mul_assoc]
      congr 1
      rw [← gl_cancel' X (Z.N * X.inv), ← Matrix.mul_assoc X.val Z.N, ← hXN, Matrix.mul_assoc, X.val_inv,
        Matrix.mul_one]
    · obtain ⟨g, hg⟩ := (hL.2.1.2.1 _ _ e h).exists
      have hg' : e'.Im g₀ g := fun z => by
        show e'.b (g.1.1 z) = g₀.1.1 (e'.b z)
        have h1 := hi (e.b z)
        have h2 := hg z
        show e'.b (g.1.1 z) = g₀.1.1 (e'.b z)
        have : e'.b (g.1.1 z) = γ (e.b (g.1.1 z)) := by
          show _ = e'.b (e.b.symm (e.b _)); rw [RingEquiv.symm_apply_apply]
        rw [this, h2]
        have h3 : γ (e.b z) = e'.b z := by
          show e'.b (e.b.symm (e.b z)) = _; rw [RingEquiv.symm_apply_apply]
        rw [← h3]
        exact h1
      show Y'.ρ g₀ * (X'.val * X.inv) = (X'.val * X.inv) * Y.ρ h
      rw [← Matrix.mul_assoc, hX' g₀ g hg', Matrix.mul_assoc, Matrix.mul_assoc]
      congr 1
      rw [← gl_cancel' X (Z.ρ g * X.inv), ← Matrix.mul_assoc X.val (Z.ρ g), ← hX h g hg, Matrix.mul_assoc,
        X.val_inv, Matrix.mul_one]

end loc
end ArtinGaloisProofs.e_conj
