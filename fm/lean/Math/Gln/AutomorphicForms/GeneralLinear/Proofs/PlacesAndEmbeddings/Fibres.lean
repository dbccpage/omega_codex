import Gln.AutomorphicForms.GeneralLinear.PlacesAndEmbeddings.Statement

open NumberField IsDedekindDomain Filter RamanujanSelberg
open scoped Classical
noncomputable section
namespace GeneralLinearForms.Proofs₂.EmbeddingFibres
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.FieldsBelow GeneralLinearForms.RecurrencesAndSeparation GeneralLinearForms.WhittakerExponentBound GeneralLinearForms.PlacesAndEmbeddings

variable {k E L : Type} [Field k] [NumberField k] [Field E] [NumberField E] [Field L] [NumberField L] [Algebra k E] [Algebra k L] [IsGalois k L]

theorem transE (hg : Hk.St_gal) (g : E →ₐ[k] L) (P P' : Pl L) (h : gU g P = gU g P') :
    ∃ η : Gal(L/k), (∀ x, η (g x) = g x) ∧ Hk.gal η P = P' := by
  letI := g.toRingHom.toAlgebra
  haveI : IsScalarTower k E L := IsScalarTower.of_algebraMap_eq fun x => (g.commutes x).symm
  haveI : IsGalois E L := IsGalois.tower_top_of_isGalois k E L
  obtain ⟨s, hs⟩ := (hg E L).trans P P' h
  refine ⟨s.restrictScalars k, fun x => s.commutes x, ?_⟩
  rw [← hs]
  apply HeightOneSpectrum.ext
  rfl

theorem lift (g₀ g : E →ₐ[k] L) : ∃ τ : Gal(L/k), ∀ x, τ (g₀ x) = g x := by
  letI := g₀.toRingHom.toAlgebra
  haveI : IsScalarTower k E L := IsScalarTower.of_algebraMap_eq fun x => (g₀.commutes x).symm
  refine ⟨AlgEquiv.ofBijective (g.liftNormal L) (Algebra.IsAlgebraic.algHom_bijective _), fun x => ?_⟩
  exact g.liftNormal_commutes L x

theorem main : Hk.St_gal → FrobeniusUnramifiedDecompositionGroupCyclic → PlacesAlongEmbeddingTower → PlacesFromEmbeddingsSurjective → St_fix → St_fib := by
  intro hg hfrb htwr hont hfix k E L _ _ _ _ _ _ _ _ _ o N T hT P hP w hw
  obtain ⟨σ, hσ⟩ := hfrb k L N T hT P hP
  obtain ⟨g₀, hg₀⟩ := (hont k E L P).2 o w hw
  have hfx := hfix k E L N T hT P hP σ hσ g₀
  rw [hg₀] at hfx
  set f := w.asIdeal.inertiaDeg (𝓞 k) with hf
  have hf0 : 0 < f := by
    have h1 := ((htwr k E L g₀).1 P).2.1
    rw [hg₀, ← hσ.2] at h1
    have h2 : 0 < orderOf σ := orderOf_pos σ
    rw [h1] at h2
    exact Nat.pos_of_mul_pos_right h2 |> fun h => by first | exact h | exact Nat.pos_of_ne_zero (by rintro h0; simp [← hf, h0] at h2)
  have hfibre : ∀ i : ℕ, gU (((σ ^ i : Gal(L/k)) : L →ₐ[k] L).comp g₀) P = w := by
    intro i
    have h1 := (hont k E L P).1 g₀ (σ ^ i)
    rwa [(hσ.1 (σ ^ i)).2 (Subgroup.npow_mem_zpowers σ i), hg₀] at h1
  have hinj : ∀ i d : ℕ, (∀ x, (σ ^ i) (g₀ x) = (σ ^ (i + d)) (g₀ x)) → f ∣ d := by
    intro i d h
    refine (hfx d).1 fun x => ?_
    have := h x
    rw [pow_add, AlgEquiv.mul_apply] at this
    exact ((σ ^ i).injective this).symm
  let φ : Fin f → {g : E →ₐ[k] L // gU g P = w} := fun i => ⟨_, hfibre i⟩
  have hφ : Function.Bijective φ := by
    constructor
    · intro i j hij
      have hx : ∀ x, (σ ^ (i : ℕ)) (g₀ x) = (σ ^ (j : ℕ)) (g₀ x) := fun x => DFunLike.congr_fun (congrArg Subtype.val hij) x
      apply Fin.ext
      rcases le_total (i : ℕ) j with h | h
      · obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le h
        have := hinj i d (fun x => by rw [← hd]; exact hx x)
        have := Nat.eq_zero_of_dvd_of_lt this (by omega)
        omega
      · obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le h
        have := hinj j d (fun x => by rw [← hd]; exact (hx x).symm)
        have := Nat.eq_zero_of_dvd_of_lt this (by omega)
        omega
    · rintro ⟨g, hgw⟩
      obtain ⟨τ, hτ⟩ := lift g₀ g
      have hgτ : g = ((τ : Gal(L/k)) : L →ₐ[k] L).comp g₀ := AlgHom.ext fun x => (hτ x).symm
      have hA := hg k L
      have h1 := (hont k E L (Hk.gal τ⁻¹ P)).1 g₀ τ
      rw [← hA.mul, mul_inv_cancel, hA.one, ← hgτ, hgw, ← hg₀] at h1
      obtain ⟨η, hη, hηP⟩ := transE hg g₀ P _ h1
      have h2 : Hk.gal (τ * η) P = P := by rw [hA.mul, hηP, ← hA.mul, mul_inv_cancel, hA.one]
      have h3 := (hσ.1 _).1 h2
      rw [← mem_powers_iff_mem_zpowers] at h3
      obtain ⟨n, hn⟩ := h3
      refine ⟨⟨n % f, Nat.mod_lt _ hf0⟩, Subtype.ext (AlgHom.ext fun x => ?_)⟩
      show (σ ^ (n % f)) (g₀ x) = g x
      have h4 := (hfx (f * (n / f))).2 (dvd_mul_right _ _) x
      have h5 : g x = (σ ^ n) (g₀ x) := by
        have hn' : σ ^ n = τ * η := hn
        rw [hn', AlgEquiv.mul_apply, hη x, hτ]
      rw [h5]
      conv_rhs => rw [← Nat.mod_add_div n f, pow_add, AlgEquiv.mul_apply, h4]
  rw [← Nat.card_congr (Equiv.ofBijective φ hφ), Nat.card_fin]

end GeneralLinearForms.Proofs₂.EmbeddingFibres
