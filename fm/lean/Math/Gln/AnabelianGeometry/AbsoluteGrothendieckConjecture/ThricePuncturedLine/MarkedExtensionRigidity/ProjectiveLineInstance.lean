import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ThricePuncturedLine.MarkedExtensionRigidity.Main
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ThricePuncturedLine.LocalRestriction.HodgeTateCondition
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ThricePuncturedLine.MarkedExtensionRigidity.GeneratorAtInfinity
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ThricePuncturedLine.ConverseStatement
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.HodgeTateWeights.LineHodgeTate

namespace AbsoluteGrothendieck.ThricePuncturedLine
open AbsoluteGrothendieck.GenusZeroProLGluing AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal
open AbsoluteGrothendieck.SecondMomentDistributions (ProP)
open AbsoluteGrothendieck.LocalLinesDensityOne (Kb AbsGaloisGroup₂ Eps Geo Gam)
open AbsoluteGrothendieck.L0 (Qb)
variable {l : ℕ} [Fact l.Prime]

theorem markedExtension_of_conj {G E : Type} [Group G] [TopologicalSpace G] [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
    {χ : G →* ℤ_[l]ˣ} {pr : E →* G} {n : ℕ} {z z' f : Fin n → pr.ker} (h : IsMarkedExtension₂ l χ pr z)
    (hf : ∀ c : Fin n, z' c = f c * z c * (f c)⁻¹) : IsMarkedExtension₂ l χ pr z' := by
  refine ⟨h.1, h.2.1, fun a c => ?_⟩
  obtain ⟨g, hg⟩ := h.2.2 a c
  have h1 := pw_map_continuous hg (MulAut.conj (f c)).toMonoidHom
    (show Continuous fun y : pr.ker => f c * y * (f c)⁻¹ by fun_prop)
  refine ⟨f c * g * (MulAut.conjNormal a (f c))⁻¹, ?_⟩
  rw [hf]
  have e : f c * g * (MulAut.conjNormal a (f c))⁻¹ * MulAut.conjNormal a (f c * z c * (f c)⁻¹) *
      (f c * g * (MulAut.conjNormal a (f c))⁻¹)⁻¹ = f c * (g * MulAut.conjNormal a (z c) * g⁻¹) * (f c)⁻¹ := by
    rw [map_mul, map_mul, map_inv]
    group
  rw [e]
  exact h1

set_option maxHeartbeats 800000 in
theorem exists_marked_equivariant_threePointLine {k : Type} [Field k] [NumberField k] [Algebra k ℚ_[l]] {ι : Kb k →+* Qb l} (hι : IsEmbeddingOverBase ℚ_[l] ι)
    {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] [T2Space F]
    [TotallyDisconnectedSpace F] {x : Fin 3 → F} {ε : ℕ+ → Kb k} {h : ℤ_[l]ˣ}
    {ρ : (⊤ : Subgroup (padicAbsGaloisGroup l)) →* MulAut F} (hε : Eps ε) (hF : Fre l fun c : Fin 2 => x c.castSucc)
    (hL : IsLocalThreePointLineQuotient l ρ x (fun M => ι (ε M)) h) :
    ∃ (E : Type) (_ : Group E) (_ : TopologicalSpace E) (_ : IsTopologicalGroup E) (_ : CompactSpace E)
      (_ : T2Space E) (_ : TotallyDisconnectedSpace E) (pr : E →* AbsGaloisGroup₂ k) (θ : pr.ker ≃* F), Continuous θ ∧
      ProP l pr.ker ∧ IsMarkedExtension₂ l (chi l k) pr (fun c : Fin 3 => θ.symm (x c)) ∧
      ∀ σ : (⊤ : Subgroup (padicAbsGaloisGroup l)), ∃ e : E, (e, (σ : padicAbsGaloisGroup l)) ∈ Gam pr l ι ∧
        ∀ f : pr.ker, θ (MulAut.conjNormal e f) = ρ σ (θ f) := by
  have hy : Function.Injective (![0, 1] : Fin 2 → k) := fun a b e => by
    fin_cases a <;> fin_cases b <;> simp_all
  obtain ⟨ι₀, ho⟩ := co_emb k k
  obtain ⟨E, _, _, _, _, _, _, pr, z, π, hMX, hFre, hMp, hs, -⟩ := line_group_exists_holds l k _ ι₀ ε 0 ![0, 1] hε ho hy
  have := co_cpt hMX.1
  obtain ⟨θ, t1, t2, ⟨ν, f', fI, yI, i1, i2, i3, i4⟩, t3⟩ := exists_ker_mulEquiv_localGroup l constantExtensionAtInfinity_holds k hι hε hF hL ho hMX.1 hFre hMp
  refine ⟨E, _, _, inferInstance, inferInstance, inferInstance, inferInstance, pr, θ, t1, hFre.1, ?_, t3⟩
  have key : ∀ c : Fin 3, ∃ w : pr.ker, (∀ a : E, ∃ g : pr.ker,
      IsPadicPower₂ l w (chi l k (pr a) : ℤ_[l]) (g * MulAut.conjNormal a w * g⁻¹)) ∧
      ∃ f y : F, IsPadicPower₂ l (x c) (h : ℤ_[l]) y ∧ θ w = f * y * f⁻¹ := fun c => by
    refine Fin.lastCases ?_ (fun i => ⟨z i, fun a => hMX.2.2 a i, t2 i⟩) c
    exact ⟨f', conj_generatorAtInfinity_eq_cyclotomic_pow l hε ho hMX.1 hFre.1 hMp.1 hMp.2.1 hs i1 i2, fI, yI, i3, i4⟩
  choose w w1 f y w2 w3 using key
  choose e he he1 using fun c : Fin 3 => AbsoluteGrothendieck.PuncturedLineInertia.proPPadicPowers_holds₂ l pr.ker (w c) hFre.1
  refine markedExtension_of_conj (f := fun c => θ.symm (f c)⁻¹) (markedExtension_ofAdd_padicInt he ⟨hMX.1, hMX.2.1, fun a c => by
    simp only [he1]; exact w1 c a⟩ ((h⁻¹ : ℤ_[l]ˣ) : ℤ_[l])) fun c => θ.injective ?_
  have h1 : θ (e c (Multiplicative.ofAdd ((h⁻¹ : ℤ_[l]ˣ) : ℤ_[l]))) = f c * x c * (f c)⁻¹ :=
    map_padicPow_inv_eq_conj θ.toMonoidHom t1 (e c) (he c) (w2 c) (by rw [he1]; exact w3 c)
  rw [map_mul θ, map_mul θ, map_inv θ, h1, MulEquiv.apply_symm_apply, MulEquiv.apply_symm_apply]
  group

theorem threePointLineInstance_of_normalization (hB : MobiusThreePointNormalization l) : ThreePointLineInstance l := by
  intro hl ι
  obtain ⟨G1, H0, F, _, _, _, _, _, _, ρ1, ρ, α, β, x, rfl, hM, hE, -, -, -, hL⟩ := AbsoluteGrothendieck.CurveHodgeTateWeights.existsCompleteCurveInstance_holds₁₁ l hl
  obtain ⟨ε, hε⟩ := exists_compatible_rootsOfUnity ℚ
  have hF := pro_l_freeness l F 2 α β x hM.1.2.2.1 hM.2.1
  obtain ⟨h, h3⟩ := hB F ρ1 x (fun M => ι (ε M)) hL (fun M => (hε.1 M).map_of_injective ι.injective)
    fun M N => by rw [← map_pow, hε.2]
  obtain ⟨E, _, _, _, _, _, _, pr, θ, t1, t2, t3, t4⟩ := exists_marked_equivariant_threePointLine (ovr_padic_of_embedding ι) hε hF h3
  have := co_cpt t3.1
  have t5 : Continuous θ.symm := Continuous.continuous_symm_of_equiv_compact_to_t2 (f := θ.toEquiv) t1
  exact ⟨E, _, _, inferInstance, inferInstance, inferInstance, inferInstance, pr, _, _, _, t2,
    AbsoluteGrothendieck.CrossedProductTowers.SplitExtensions.tw_mark θ.symm t5 t1 hM.2.1, t3,
    hodgeTate_extension_of_action l pr t3.1 ι (free_centralisers_centre_dual_basis F 0 _ hF).2.1 θ t1 ρ1 H0 ρ (AbsoluteGrothendieck.PuncturedLineInertia.LineKummerCharacters.act1_of_ext l hE) hM.1.2.2.2.2.2 t4⟩

set_option maxHeartbeats 800000 in
theorem exists_equivariant_threePointLine_converse {k : Type} [Field k] [NumberField k] [Algebra k ℚ_[l]] {ι : Kb k →+* Qb l} (hι : IsEmbeddingOverBase ℚ_[l] ι)
    {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] [T2Space F]
    [TotallyDisconnectedSpace F] {x₀ : Fin 3 → F} {ε : ℕ+ → Kb k} {h₀ h : ℤ_[l]ˣ}
    {ρ : (⊤ : Subgroup (padicAbsGaloisGroup l)) →* MulAut F} (hε : Eps ε) (hF : Fre l fun c : Fin 2 => x₀ c.castSucc)
    (hL : IsLocalThreePointLineQuotient l ρ x₀ (fun M => ι (ε M)) h₀) {E : Type} [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
    [T2Space E] {pr : E →* AbsGaloisGroup₂ k} {x : Fin 3 → pr.ker} (hT : IsProLTripodExtension l pr x ε h) :
    ∃ θ : pr.ker ≃* F, Continuous θ ∧ ∀ σ : (⊤ : Subgroup (padicAbsGaloisGroup l)), ∃ e : E,
      (e, (σ : padicAbsGaloisGroup l)) ∈ Gam pr l ι ∧ ∀ f : pr.ker, θ (MulAut.conjNormal e f) = ρ σ (θ f) := by
  have hy : Function.Injective (![0, 1] : Fin 2 → k) := fun a b e => by
    fin_cases a <;> fin_cases b <;> simp_all
  obtain ⟨ι₀, ho⟩ := co_emb k k
  obtain ⟨E', _, _, _, _, _, _, pr', z, π', hMX, hFre, hMp, hs, hk⟩ := line_group_exists_holds l k _ ι₀ ε 0 ![0, 1] hε ho hy
  obtain ⟨π, p1, p2, p3, p4, -⟩ := hT _ ι₀ ho
  obtain ⟨θ, t1, -, -, t3⟩ := exists_ker_mulEquiv_localGroup l constantExtensionAtInfinity_holds k hι hε hF hL ho hMX.1 hFre hMp
  have := AbsoluteGrothendieck.LocalLinesDensityOne.LineInertia.isGalois_ratFunc_closure (K := k) (Ω := AlgebraicClosure (RatFunc k))
  obtain ⟨Φ, c1, c2⟩ := co_iso hMp.1 p1 hs p2 fun γ => (p4 γ).trans (hk γ).symm
  have c3 : ∀ e : E, pr' (Φ e) = pr e := fun e => by
    obtain ⟨γ, rfl⟩ := p2 e
    rw [c2]
    exact proj_eq_of_embedding_eq hMp.2.1 (p3 γ)
  let θ₀ : pr.ker ≃* pr'.ker :=
    { toFun := fun f => ⟨Φ f, by rw [MonoidHom.mem_ker, c3]; exact f.2⟩
      invFun := fun f => ⟨Φ.symm f, by rw [MonoidHom.mem_ker, ← c3, MulEquiv.apply_symm_apply]; exact f.2⟩
      left_inv := fun f => Subtype.ext (Φ.symm_apply_apply _)
      right_inv := fun f => Subtype.ext (Φ.apply_symm_apply _)
      map_mul' := fun f g => Subtype.ext (map_mul Φ (f : E) (g : E)) }
  have hθ : ∀ f : pr.ker, (θ₀ f : E') = Φ f := fun _ => rfl
  refine ⟨θ₀.trans θ, t1.comp (continuous_induced_rng.2 (c1.comp continuous_subtype_val)), fun σ => ?_⟩
  obtain ⟨e', h1, h2⟩ := t3 σ
  obtain ⟨e, rfl⟩ := Φ.surjective e'
  refine ⟨e, fun s => (congrArg (fun g : AbsGaloisGroup₂ k => ι (g s)) (c3 e).symm).trans (h1 s), fun f => ?_⟩
  rw [MulEquiv.trans_apply, MulEquiv.trans_apply, ← h2]
  congr 1
  apply Subtype.ext
  rw [hθ, MulAut.conjNormal_apply, MulAut.conjNormal_apply, hθ, map_mul Φ, map_mul Φ, map_inv Φ]

theorem threePointLineConverse_of_normalization (hB : MobiusThreePointNormalization l) : ThreePointLineConverse l := by
  intro hl E _ _ _ _ _ _ pr x ι ε h hc hε hT
  obtain ⟨G1, H0, F, _, _, _, _, _, _, ρ1, ρ, α, β, x₀, rfl, hM, hE, -, -, -, hL⟩ := AbsoluteGrothendieck.CurveHodgeTateWeights.existsCompleteCurveInstance_holds₁₁ l hl
  have hF := pro_l_freeness l F 2 α β x₀ hM.1.2.2.1 hM.2.1
  obtain ⟨h₀, h3⟩ := hB F ρ1 x₀ (fun M => ι (ε M)) hL (fun M => (hε.1 M).map_of_injective ι.injective)
    fun M N => by rw [← map_pow, hε.2]
  obtain ⟨θ, t1, t4⟩ := exists_equivariant_threePointLine_converse (ovr_padic_of_embedding ι) hε hF h3 hT
  exact hodgeTate_extension_of_action l pr hc ι (free_centralisers_centre_dual_basis F 0 _ hF).2.1 θ t1 ρ1 H0 ρ (AbsoluteGrothendieck.PuncturedLineInertia.LineKummerCharacters.act1_of_ext l hE) hM.1.2.2.2.2.2 t4

end AbsoluteGrothendieck.ThricePuncturedLine
