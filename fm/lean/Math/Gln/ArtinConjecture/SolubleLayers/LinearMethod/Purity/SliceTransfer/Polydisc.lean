import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Purity.SliceTransfer.Defs
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Slice.FullFamily
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.BoundaryRing.TorusIdentityTheorem
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Multivectors.Construction.ResidualNonvanishing
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Multivectors.ArtinFormalism.PlacesOfLimitFields
noncomputable section
namespace ArtinSoluble.L.Purity₂.Tr
open SliceTheory Filter Function
variable {p : ℕ} [Fact p.Prime] {C : Type} [NontriviallyNormedField C] [NormedAlgebra (PadicAlgCl p) C] [NormedAlgebra ℂ_[p] C]
  [IsUltrametricDist C] [CompleteSpace C] {D : Setting p} {V : Fam.Values D.B D.basic} {𝔏 : Multivectors.Locals p} {O : Fam.Coef p} {ι : O.WW →+* C}
  [IsAlgClosed C] [IsScalarTower (PadicAlgCl p) ℂ_[p] C] [Fam.IsIso D.B] (P : Mod.Point V 𝔏 ι) {Q : Finset D.Probe} {T : SliceModulus D}
  (s : (G.Can.BundledLayer.K D.toR).Splits Q)

theorem exists_torus (X : R.Slice D.toR) (T : SliceModulus D) (Q : Finset D.Probe) : ∃ (n : ℕ) (E : Edge p (Multiplicative (Fin n → ℤ_[p]))) (γ : _)
    (h : (Fam.edge D.B D.K T.S).IsHom E γ), IsMax Q γ ∧ Pt.IsFull (X := X) ⟨T, Edge.map h (.id X.Λ)⟩ Q := by
  obtain ⟨Y⟩ := Diag.nonempty_tor Q T.lv
  obtain ⟨n, φ, σ, a, b⟩ : ∃ (n : ℕ) (φ : Y.G →ₜ* Multiplicative (Fin n → ℤ_[p])) (σ : Multiplicative (Fin n → ℤ_[p]) →ₜ* Y.G),
      Surjective φ ∧ ∀ g, σ (φ g) = g := by
    obtain ⟨n, e, -⟩ := IsFiniteZpModule.exists_equiv (p := p) Y.G
    exact ⟨n, .comp (.snd _ _) ⟨e.toMonoidHom, e.continuous⟩, .comp ⟨e.symm.toMonoidHom, e.symm.continuous⟩ (.inr _ _),
      Prod.snd_surjective.comp e.surjective, fun g => e.symm_apply_eq.2 (Prod.ext (Subtype.ext (IsOfFinOrder.eq_one' (e g).1.2).symm) rfl)⟩
  let γ := φ.comp Y.γ
  have hl (g) : Y.E.ℓ.comp σ (γ g) = (Fam.edge D.B D.K T.S).ℓ g := (congrArg Y.E.ℓ (b _)).trans (Y.ell g)
  let Z : Diag.Tor Q T.lv := ⟨_, .of (Y.E.ℓ.comp σ) ((Fam.edge D.B D.K T.S).D.map γ.toMonoidHom)
    (.subgroup _ ((Fam.edge D.B D.K T.S).isClosed_D.isCompact.image γ.2).isClosed) ⟨_, ⟨_, Edge.γ_mem _, rfl⟩, (hl _).trans_ne (Edge.ℓ_γ _)⟩,
    γ, a.comp Y.surj, hl, rfl, fun q m => (congrArg φ (Y.kills q m)).trans (map_one φ),
    fun H _ _ _ _ f k => (Y.lift H f k).elim fun δ h => ⟨δ.comp σ, fun g => (congrArg δ (b _)).trans (h g)⟩⟩
  refine ⟨n, Z.E, Z.γ, Z.hom, ⟨Z.kills, fun y k => (Z.lift _ y k).imp fun _ h => ContinuousMonoidHom.ext h⟩, fun _ => Z.thru,
    fun G _ _ _ _ E γ h k a z => ?_⟩
  obtain ⟨j, -, e⟩ := Z.factor (X := X) h k
  exact (e a).symm.trans ((congrArg j z).trans j.map_zero)

variable {n : ℕ} {γ : Cl D.K.toSubgroup T.S →ₜ* Multiplicative (Fin n → ℤ_[p])}

theorem IsMax.exists_dense (m : IsMax Q γ) (E : Edge p (Multiplicative (Fin n → ℤ_[p]))) (hι : IsPoint ι) (inj : Injective ι)
    {x : E.𝔸 O.WW} (o : x.IsOver) (ne : x ≠ 0) (χ₁ : Chars (Cl D.K.toSubgroup T.S) C) {U} (hU : U ∈ E.near C) :
    ∃ θ₀ : Disc p C (Fin n), Chars.GermDense {θ | θ₀ * θ ∈ {θ ∈ U | E.val ι x θ ≠ 0 ∧ IsNonzeroOverAllFields (χ₁ * θ.comp γ)}} := by
  let _ : NormedAlgebra ℚ_[p] C := .restrictScalars ℚ_[p] (PadicAlgCl p) C
  let E₀ := Fam.edge D.B D.K T.S
  obtain ⟨l, hl⟩ : ∃ l : Multiplicative (Fin n → ℤ_[p]) →ₜ* Multiplicative ℚ_[p], ∀ g, l (γ g) = E₀.ℓ g := by
    obtain ⟨Y⟩ := Diag.nonempty_tor Q T.lv
    have co := continuous_toAdd.comp (map_continuous E₀.ℓ)
    obtain ⟨M, hM⟩ := isCompact_univ.exists_bound_of_continuousOn co.continuousOn
    obtain ⟨c, hc⟩ := NormedField.exists_lt_norm ℚ_[p] M
    have c0 := ((norm_nonneg _).trans (hM 1 trivial)).trans_lt hc
    let y (g) : ℤ_[p] := ⟨(E₀.ℓ g).toAdd / c, by rw [norm_div, div_le_one c0]; exact (hM g trivial).trans hc.le⟩
    have hy (g) : (y g : ℚ_[p]) = (E₀.ℓ g).toAdd / c := rfl
    obtain ⟨l, hl⟩ := m.max ⟨.mk' (fun g => .ofAdd (y g)) fun a b => PadicInt.ext (x := y (a * b)) (y := y a + y b) (by simp [hy, add_div]),
      continuous_ofAdd.comp (show Continuous y from (co.div_const c).subtype_mk _)⟩
      fun q k => PadicInt.ext (x := y _) (y := 0) (by rw [hy, ← Y.ell, Y.kills q k]; simp)
    refine ⟨⟨.mk' (fun x => .ofAdd (((l x).toAdd : ℤ_[p]) * c)) (by simp [add_mul]),
      continuous_ofAdd.comp ((continuous_subtype_val.comp (continuous_toAdd.comp (map_continuous l))).mul continuous_const)⟩, fun g => ?_⟩
    exact (congrArg (fun x : Multiplicative ℤ_[p] => (x.toAdd : ℤ_[p]) * c) congr($hl g)).trans (div_mul_cancel₀ (E₀.ℓ g).toAdd (norm_pos_iff.1 c0))
  let F (θ : Disc p C (Fin n)) := ∏ v, D.basic.P p ((χ₁ * θ.comp γ).comp (Multivectors.localToClassGroup D.B D.K T.S v))
  have hF : Chars.Hol F := .prod _ fun v _ => (D.basic.hol_P (p := p) (K := v.K) (C := C)).affine (χ₁.comp (Multivectors.localToClassGroup D.B D.K T.S v)) (γ.comp (Multivectors.localToClassGroup D.B D.K T.S v))
  obtain ⟨δ, hδ⟩ := (Multivectors.ResidualNonvanishing.frequently_P (D := E₀) (π := γ) (E := .of l ⊤ (.subgroup _ isClosed_univ) ⟨_, trivial, (hl _).trans_ne E₀.ℓ_γ⟩)
    ⟨fun _ _ => trivial, fun g _ => (hl g).congr_left⟩ (loc := Multivectors.localToClassGroup D.B D.K T.S) Multivectors.isLocal_edge_locs hl D.basic χ₁).exists
  have nz {θ} (h : F θ ≠ 0) : IsNonzeroOverAllFields (χ₁ * θ.comp γ) := fun L le U sub w => by
    simp only [F, Basic.P, Finset.prod_ne_zero_iff] at h ⊢
    generalize χ₁ * θ.comp γ = χ at h
    obtain ⟨s, k⟩ := Multivectors.exists_link D.K 1 w
    generalize D.B.pr D.K _ = v at k
    have hL : ∀ g ∈ L.toSubgroup, 1 * g * 1⁻¹ ∈ D.K.toSubgroup := fun g m => by simpa using le m
    obtain ⟨j, hj⟩ := Multivectors.PlacesOfLimitFields.exists_emb hL k
    intro σ _
    rw [wt_norm (δ := χ.comp (Multivectors.localToClassGroup D.B D.K T.S v)) j]
    · exact h v (Finset.mem_univ _) _ (Finset.mem_univ _)
    exact fun u => congrArg χ (Multivectors.PlacesOfLimitFields.comp_eq hL k hj (toCl _ T.S) ((Cl.map le sub).comp (toCl _ U))
      (fun g => by simp only [one_mul, inv_one, mul_one]; rw [ContinuousMonoidHom.comp_toFun, ← cl_coe, ← cl_coe, Cl.map_cl le sub g.2]) u)
  obtain ⟨ζ⟩ : Nonempty (Roots p C) := inferInstance
  have hx := (E.overFun_val (C := C) hι o).1
  have fr : ∃ᶠ θ in E.near C, E.val ι x θ ≠ 0 ∧ F θ ≠ 0 := fun no => hδ 1 (fun _ _ => rfl) (hF.eq_of_near (.const 0)
    ((hF.holNear E).eq_zero_of_mul hx (not_eventually.1 fun h => ne (E.eq_zero hι ζ inj o 1 fun _ _ => ((E.tendsto_θ_mul ζ _).eventually h).frequently))
      (no.mono fun _ => not_and_not_right.1)) (δ * 1))
  have aff := Chars.affinoid_ball (p := p) (G := Multiplicative (Fin n → ℤ_[p])) (C := C) one_half_lt_one
  obtain ⟨θ₀, ⟨a, b⟩, c, d⟩ := (fr.and_eventually ((hx.approx aff).and (E.eventually_mul_ball (P := (· ∈ U)) hU one_half_lt_one))).exists
  refine ⟨θ₀, .of_mem ?_⟩
  filter_upwards [Chars.tiny_basis.mem_of_mem one_half_pos, (c.tendsto_tiny one_half_pos).eventually_ne (b₂ := 0) (by rwa [mul_one]),
    ((hF.translate θ₀ _ aff).tendsto_tiny one_half_pos).eventually_ne (b₂ := 0) (by rwa [mul_one])] with θ m a b
  exact ⟨d θ fun g _ => m g trivial, a, nz b⟩

end ArtinSoluble.L.Purity₂.Tr
