import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.FrobeniusRoots.ReverseCharpoly
set_option autoImplicit false
open ArtinSoluble ArtinSoluble.R IsLocalRing Polynomial
noncomputable section
namespace ArtinGaloisProofs.CharpolyRevPullback
open ArtinGalois.ReciprocityTheoremAssembly

theorem ext_trans {p : ℕ} [Fact p.Prime] {A B C : Setting p} (h : Ext A B) (h' : Ext B C) : Ext A C where
  E := h'.E.trans h.E
  F := h'.F.trans h.F
  K := by rw [h'.K, h.K, inf_assoc, inf_eq_right.2 h'.F]
  ω := h'.ω.trans h.ω
  rot g hg := (h'.rot g hg).trans (h.rot g (h'.F hg))
  c := by
    have h1 : B.c⁻¹ * C.c ∈ A.K := by
      have h2 := h'.c
      rw [h.K] at h2
      exact h2.1
    simpa [mul_assoc] using mul_mem h.c h1
  R := h'.R.trans h.R

theorem K_le {p : ℕ} [Fact p.Prime] {B C : Setting p} (h : Ext B C) : C.K.toSubgroup ≤ B.K := by
  rw [h.K]; exact fun _ hx => hx.1

theorem r_inertia {p : ℕ} [Fact p.Prime] {D₀ D : Setting p} {k : PadicCoefficientRing₂ p} {m : ℕ} {X : Fam D k m}
    {ρ : Det D.GK (ZMod p) X.T} (a : AxOn D₀ X ρ) {w : Place p} (hw : w ∉ pPlaces p) (u : D₀.GK)
    (hu : (u : 𝔾 p) ∈ w.I) : a.r u = 1 := by
  have h1 : (u : 𝔾 p) ∈ D₀.K1 := D₀.K1_unram w ⟨hu, D₀.K_le_F u.2⟩
  ext i j
  rw [a.hr, D₀.act_K1 h1, a.ψ_unr j w hw u hu h1, D₀.ξ_unram j w hw u hu u.2, map_one]
  simp [Matrix.one_apply]

theorem pull {p : ℕ} [Fact p.Prime] (𝓦 : FamilySystem p) (hL : 𝓦.Laws) {i' i : 𝓦.I} (h : 𝓦.le i' i) (k : 𝓦.Kf)
    (D₀ : Setting p) (a : AxOn D₀ (𝓦.Y i k) (𝓦.ρ i k)) :
    ∃ a' : AxOn D₀ (𝓦.Y i' k) (𝓦.ρ i' k), a.IsPull a' (𝓦.bc h k).b := by
  have hE := hL.ext h
  have hK' := K_le hE
  let β := 𝓦.bc h k
  have hloc : IsLocalHom (a.ax.comp β.b) := by
    obtain ⟨-, -, _, _, -⟩ := (𝓦.Y i' k).cover
    obtain ⟨-, -, _, _, -⟩ := (𝓦.Y i k).cover
    have := isLocalHom_mvPowerSeries_algHom (𝓦.sm h k)
    have := local_of_comm (𝓦.sm h k).toRingHom β.b β.hb
    have := a.loc
    exact RingHom.isLocalHom_comp _ _
  refine ⟨{ ext := ext_trans a.ext hE, hK := hK'.trans a.hK, θ := a.θ, univ := a.univ, ψ := a.ψ
            ψ_one := a.ψ_one, ψ_cont := a.ψ_cont, ψ_unr := a.ψ_unr, r := a.r, hr := a.hr
            ax := a.ax.comp β.b, loc := hloc, axO := ?_, rho := ?_, F2 := ?_, wt := ?_
            psi_eq := a.psi_eq, dist := a.dist }, rfl, rfl⟩
  · intro o
    show a.ax (β.b (algebraMap _ _ (MvPowerSeries.C o))) = _
    rw [β.hb]
    have : 𝓦.sm h k (MvPowerSeries.C o) = MvPowerSeries.C o := by
      simpa [MvPowerSeries.algebraMap_apply] using (𝓦.sm h k).commutes o
    rw [this]
    exact a.axO o
  · intro g
    rw [← Polynomial.map_map, hL.rho h k g ⟨g, hK' g.2⟩ rfl]
    exact a.rho ⟨g, hK' g.2⟩
  · intro w hw g hg
    obtain ⟨φ, hφ⟩ := Place.exists_isFrob (𝓦.D i).K w
    obtain ⟨e, he⟩ := Place.resDeg_dvd w (L := (𝓦.D i').K) (K := (𝓦.D i).K) hK'
    have hu : (φ ^ e)⁻¹ * (g : 𝔾 p) ∈ w.I ⊓ (𝓦.D i).K.toSubgroup := Place.Aux.of_le hφ hg hK' he
    let φ₀ : D₀.GK := ⟨φ, a.hK hφ.1⟩
    let u : D₀.GK := ⟨(φ ^ e)⁻¹ * g, a.hK hu.2⟩
    have hr : a.r ⟨g, hK'.trans a.hK g.2⟩ = a.r φ₀ ^ e := by
      have : (⟨g, hK'.trans a.hK g.2⟩ : D₀.GK) = φ₀ ^ e * u := Subtype.ext (by simp [φ₀, u])
      rw [this, map_mul, map_pow, r_inertia a hw.2 u hu.1, mul_one]
    rw [hr]
    let L := AlgebraicClosure (FractionRing (WeightAlgebra (𝓦.cf k) D₀.d))
    let ι : WeightAlgebra (𝓦.cf k) D₀.d →+* L := algebraMap _ L
    have hι : Function.Injective ι := by
      show Function.Injective (algebraMap (WeightAlgebra (𝓦.cf k) D₀.d) L)
      rw [IsScalarTower.algebraMap_eq _ (FractionRing (WeightAlgebra (𝓦.cf k) D₀.d)) L]
      exact (algebraMap (FractionRing (WeightAlgebra (𝓦.cf k) D₀.d)) L).injective.comp (IsFractionRing.injective _ _)
    obtain ⟨α, h1, h2⟩ := β.pow w hw (by simp [hL.lev]) (by simp [hL.lev]) e (by rw [he, mul_comm]) L (ι.comp a.ax)
    apply Polynomial.map_injective ι hι
    rw [← Polynomial.map_map, a.F2 w hw ⟨φ, hφ.1⟩ hφ, map_charpolyRev] at h1
    rw [Polynomial.map_map] at h2 ⊢
    rw [← RingHom.comp_assoc, h2, map_charpolyRev, Matrix.map_pow]
    exact (charpolyRev_pow (ZMod.card p) _ α h1 e).symm
  · intro θS' hθS'
    obtain ⟨θS, hθS⟩ := exists_univ (p := p) (𝓦.cf k).O (𝓦.m i)
    obtain ⟨n₁, h₁⟩ := a.wt θS hθS
    obtain ⟨n₂, h₂⟩ := hL.smo h k θS' θS hθS' hθS
    refine ⟨n₁ + n₂, fun x => ?_⟩
    obtain ⟨y, hy⟩ := h₁ x
    obtain ⟨y', hy'⟩ := h₂ y
    refine ⟨y', ?_⟩
    show a.ax (β.b (algebraMap _ _ (θS' y' : WeightAlgebra (𝓦.cf k) (𝓦.m i')))) = _
    rw [β.hb, hy', map_pow θS, Units.val_pow_eq_pow_val, map_pow, map_pow, hy, ← Units.val_pow_eq_pow_val,
      ← map_pow, ← pow_mul, ← pow_add]

end ArtinGaloisProofs.CharpolyRevPullback

theorem ArtinGalois.ReciprocityTheoremAssembly.r11_pull_holds : ArtinGalois.ReciprocityTheoremAssembly.AxisBaseChange := by
  unfold ArtinGalois.ReciprocityTheoremAssembly.AxisBaseChange
  intro _ p _ 𝓦 hL i' i h k D₀ a
  exact ArtinGaloisProofs.CharpolyRevPullback.pull 𝓦 hL h k D₀ a
