import Gln.ArtinConjecture.GaloisFields.Statements.AutomorphicHypotheses.Basic
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.Twists.Main

set_option autoImplicit false
open NumberField IsDedekindDomain Filter Matrix
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.F8B_tw
open LocalCorrespondence (lf)

variable {F : Type} [Field F] [NumberField F] {n : ℕ}

def mv (Θ : RamanujanSelberg.G F n →* RamanujanSelberg.G F n) (c : RamanujanSelberg.G F n →* ℂ) : (RamanujanSelberg.G F n → ℂ) →ₗ[ℂ] (RamanujanSelberg.G F n → ℂ) where
  toFun ψ g := ψ (Θ g) * c g
  map_add' a b := funext fun g => by simp [add_mul]
  map_smul' a b := funext fun g => by simp [mul_assoc]

theorem mv_apply (Θ : RamanujanSelberg.G F n →* RamanujanSelberg.G F n) (c : RamanujanSelberg.G F n →* ℂ) (ψ : RamanujanSelberg.G F n → ℂ) (g : RamanujanSelberg.G F n) :
    mv Θ c ψ g = ψ (Θ g) * c g := rfl

def Rel (σ : RamanujanSelberg.Pl F ≃ RamanujanSelberg.Pl F) (f : RamanujanSelberg.Pl F → Multiset ℂ → Multiset ℂ) (φ φ' : RamanujanSelberg.G F n → ℂ) : Prop :=
  ∀ᶠ w in cofinite, ∀ a, RamanujanSelberg.Sat w φ a → RamanujanSelberg.Sat (σ w) φ' (f w a)

structure Good (Θ : RamanujanSelberg.G F n →* RamanujanSelberg.G F n) (c : RamanujanSelberg.G F n →* ℂ) (σ : RamanujanSelberg.Pl F ≃ RamanujanSelberg.Pl F)
    (f : RamanujanSelberg.Pl F → Multiset ℂ → Multiset ℂ) : Prop where
  cusp : ∀ ψ : RamanujanSelberg.G F n → ℂ, RamanujanSelberg.IsCuspForm ψ → RamanujanSelberg.IsCuspForm (mv Θ c ψ)
  sat : ∀ ψ : RamanujanSelberg.G F n → ℂ, Rel σ f ψ (mv Θ c ψ)
  surj : Function.Surjective Θ
  ne : ∀ g, c g ≠ 0

variable {Θ : RamanujanSelberg.G F n →* RamanujanSelberg.G F n} {c : RamanujanSelberg.G F n →* ℂ} {σ : RamanujanSelberg.Pl F ≃ RamanujanSelberg.Pl F}
  {f : RamanujanSelberg.Pl F → Multiset ℂ → Multiset ℂ} {φ φ' : RamanujanSelberg.G F n → ℂ}

theorem Good.inj (G : Good Θ c σ f) {ψ : RamanujanSelberg.G F n → ℂ} (h : mv Θ c ψ = 0) : ψ = 0 := funext fun g => by
  obtain ⟨x, rfl⟩ := G.surj g
  simpa [mv_apply, G.ne] using congrFun h x

omit [NumberField F] in
theorem ev_equiv (σ : RamanujanSelberg.Pl F ≃ RamanujanSelberg.Pl F) {p : RamanujanSelberg.Pl F → Prop} (h : ∀ᶠ w in cofinite, p (σ w)) :
    ∀ᶠ w in cofinite, p w := by
  have := (σ.symm.injective.tendsto_cofinite).eventually h
  simpa using this

theorem rel_sph (R : Rel σ f φ φ') (h : ArtinGalois.Aut.Sph φ) : ArtinGalois.Aut.Sph φ' :=
  ev_equiv σ ((R.and h).mono fun _ ⟨h1, a, ha⟩ => ⟨_, h1 a ha⟩)

theorem Good.cu (G : Good Θ c σ f) (h : RamanujanSelberg.IsCuspForm φ ∧ ArtinGalois.Aut.Sph φ) :
    RamanujanSelberg.IsCuspForm (mv Θ c φ) ∧ ArtinGalois.Aut.Sph (mv Θ c φ) := ⟨G.cusp φ h.1, rel_sph (G.sat φ) h.2⟩

theorem Good.same (G : Good Θ c σ f) (hs : ArtinGalois.Aut.Sph φ) (R : Rel σ f φ φ') (h0 : φ' ≠ 0) {ψ : RamanujanSelberg.G F n → ℂ}
    (h : ∀ᶠ u in cofinite, ∀ a, RamanujanSelberg.Sat u φ a → RamanujanSelberg.Sat u ψ a) :
    ∀ᶠ u in cofinite, ∀ a, RamanujanSelberg.Sat u φ' a → RamanujanSelberg.Sat u (mv Θ c ψ) a := by
  refine ev_equiv σ ?_
  filter_upwards [hs, R, h, G.sat ψ] with _ hw h1 h2 h3 a ha
  obtain ⟨a0, ha0⟩ := hw
  rw [ArtinGaloisProofs.e_tw.sat_unique h0 ha (h1 a0 ha0)]
  exact h3 _ (h2 _ ha0)

theorem Good.sp (G : Good Θ c σ f) (hs : ArtinGalois.Aut.Sph φ) (R : Rel σ f φ φ') (h0 : φ' ≠ 0) :
    ArtinGalois.Aut.SatakeSpan φ ≤ (ArtinGalois.Aut.SatakeSpan φ').comap (mv Θ c) := by
  refine Submodule.span_le.2 ?_
  rintro ψ ⟨h1, h2, h3⟩
  exact Submodule.subset_span ⟨rel_sph R h1, G.cusp ψ h2, G.same hs R h0 h3⟩

theorem Good.loc (G : Good Θ c σ f) (hs : ArtinGalois.Aut.Sph φ) (R : Rel σ f φ φ') (h0 : φ' ≠ 0) {v v' : RamanujanSelberg.Pl F}
    (ι : GL (Fin n) (v'.adicCompletion F) →* GL (Fin n) (v.adicCompletion F))
    (hj : ∀ g, Θ (RamanujanSelberg.finitePlaceEmbedding v' g) = RamanujanSelberg.finitePlaceEmbedding v (ι g)) {π : LocalCorrespondence.Irr (lf v) n} {π' : LocalCorrespondence.Irr (lf v') n}
    (e : π'.V ≃ₗ[ℂ] π.V) (he : ∀ g y, e (π'.π g y) = c (RamanujanSelberg.finitePlaceEmbedding v' g) • π.π (ι g) (e y))
    (h : ArtinGalois.Aut.Loc v φ π) : ArtinGalois.Aut.Loc v' φ' π' := by
  obtain ⟨-, T, T0, T1, T2⟩ := h
  refine ⟨rel_sph R hs, (mv Θ c).comp (T.comp e.toLinearMap), fun h => T0 ?_, fun g y x => ?_, fun y hy => ?_⟩
  · refine LinearMap.ext fun y => G.inj ?_
    simpa using LinearMap.congr_fun h (e.symm y)
  · simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, he, map_smul, mv_apply, Pi.smul_apply, smul_eq_mul,
      T1, map_mul, hj]
    ring
  · have hy' : T (e y) ≠ 0 := fun h => hy (by simp [h])
    exact ⟨G.cusp _ (T2 _ hy').1, G.same hs R h0 (T2 _ hy').2⟩

structure InfMv {n : ℕ} (θ : GL (Fin n) ℂ →* GL (Fin n) ℂ) (d : Matrix (Fin n) (Fin n) ℂ → Matrix (Fin n) (Fin n) ℂ)
    (χ χ' : Fin n → ℂ → ℂ) : Prop where
  ku : ∀ k ∈ AutomorphicRepresentationsGL.UnitaryMaximalCompact ℂ (Fin n), θ k ∈ AutomorphicRepresentationsGL.UnitaryMaximalCompact ℂ (Fin n)
  exp : ∀ X t, θ (AutomorphicRepresentationsGL.matrixExpGL X t) = AutomorphicRepresentationsGL.matrixExpGL (d X) t
  inv : ∀ g, θ (θ g) = g
  principalSeriesCompMemSpan : ∀ f ∈ AutomorphicRepresentationsGL.principalSeriesKFinite χ', f ∘ θ ∈ Submodule.span ℂ (AutomorphicRepresentationsGL.principalSeriesKFinite χ)

theorem Good.complexParameter_transfer (G : Good Θ c σ f) (hs : ArtinGalois.Aut.Sph φ) (R : Rel σ f φ φ') (h0 : φ' ≠ 0)
    {j j' : GL (Fin n) ℂ →* RamanujanSelberg.G F n} {θ : GL (Fin n) ℂ →* GL (Fin n) ℂ}
    {d : Matrix (Fin n) (Fin n) ℂ → Matrix (Fin n) (Fin n) ℂ} (hj : ∀ x, Θ (j' x) = j (θ x)) (hc : ∀ x, c (j' x) = 1)
    {a a' : Fin n → ℤ × ℂ} (I : InfMv θ d (fun i => AutomorphicRepresentationsGL.chC (a i).1 (a i).2) (fun i => AutomorphicRepresentationsGL.chC (a' i).1 (a' i).2))
    (hP : ∀ g ∈ Submodule.span ℂ (AutomorphicRepresentationsGL.principalSeriesKFinite fun i => AutomorphicRepresentationsGL.chC (a i).1 (a i).2),
      g ∘ θ ∈ Submodule.span ℂ (AutomorphicRepresentationsGL.principalSeriesKFinite fun i => AutomorphicRepresentationsGL.chC (a' i).1 (a' i).2))
    (ha' : Antitone fun i => (a' i).2.re)
    (h : AutomorphicRepresentationsGL.Maps j (Submodule.span ℂ (AutomorphicRepresentationsGL.principalSeriesKFinite fun i => AutomorphicRepresentationsGL.chC (a i).1 (a i).2)) (ArtinGalois.Aut.SatakeSpan φ)) :
    AutomorphicRepresentationsGL.HasComplexParameter j' (ArtinGalois.Aut.SatakeSpan φ') (Finset.univ.val.map a') := by
  obtain ⟨T, hT, f0, hf0, hT0⟩ := h
  have hin : Submodule.span ℂ (AutomorphicRepresentationsGL.principalSeriesKFinite fun i => AutomorphicRepresentationsGL.chC (a' i).1 (a' i).2) ≤
      (Submodule.span ℂ (AutomorphicRepresentationsGL.principalSeriesKFinite fun i => AutomorphicRepresentationsGL.chC (a i).1 (a i).2)).comap (LinearMap.funLeft ℂ ℂ θ) :=
    Submodule.span_le.2 fun f hf => I.principalSeriesCompMemSpan f hf
  refine ⟨a', ha', rfl, (mv Θ c).comp (T.comp (LinearMap.funLeft ℂ ℂ θ)), fun f hf => ?_, f0 ∘ θ, hP _ hf0, ?_⟩
  · obtain ⟨h1, h2, h3⟩ := hT _ (hin hf)
    refine ⟨G.sp hs R h0 h1, fun k hk => ?_, fun X g => ?_⟩
    · have e1 : LinearMap.funLeft ℂ ℂ θ (SymplecticTransfer.rt k f) = SymplecticTransfer.rt (θ k) (LinearMap.funLeft ℂ ℂ θ f) :=
        funext fun x => by simp [LinearMap.funLeft_apply, SymplecticTransfer.rt, I.inv]
      funext x
      simp only [LinearMap.comp_apply, e1, h2 _ (I.ku k hk), mv_apply, SymplecticTransfer.rt, map_mul, hj, hc, mul_one]
    · have e1 : LinearMap.funLeft ℂ ℂ θ (AutomorphicRepresentationsGL.lieDerivativeAlong (MonoidHom.id _) X f) =
          AutomorphicRepresentationsGL.lieDerivativeAlong (MonoidHom.id _) (d X) (LinearMap.funLeft ℂ ℂ θ f) := funext fun x => by
        simp [LinearMap.funLeft_apply, AutomorphicRepresentationsGL.lieDerivativeAlong, map_mul, ← I.exp, I.inv]
      simp only [LinearMap.comp_apply, e1, mv_apply, map_mul, hj, hc, mul_one, I.exp]
      exact (h3 (d X) (Θ g)).mul_const (c g)
  · intro h
    apply hT0
    have e : LinearMap.funLeft ℂ ℂ θ (f0 ∘ θ) = f0 := funext fun x => by simp [LinearMap.funLeft_apply, I.inv]
    exact G.inj (by simpa [e] using h)

end ArtinGaloisProofs.F8B_tw
