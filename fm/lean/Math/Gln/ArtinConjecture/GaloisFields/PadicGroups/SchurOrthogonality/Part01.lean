import Gln.ArtinConjecture.GaloisFields.PadicGroups.SupercuspidalTestFunctions.PairingSplits
import Gln.ArtinConjecture.GaloisFields.PadicGroups.WhittakerModels.SupercuspidalSupport
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix Filter Topology MeasureTheory
open scoped ComplexConjugate
noncomputable section
namespace ArtinGaloisProofs.SplitSchurOrthogonality
open SymplecticTransfer AdelicSymplecticBasics SymplecticTransfer.G1 WhittakerFunctionals LocalCorrespondence LocalCorrespondence.LF ArtinGaloisProofs.SupercuspidalFixedPlace
set_option linter.unusedSectionVars false
variable {x : LocalCorrespondence.LF} {m : ℕ} {ψ : AddChar x.K Circle}

theorem delta' {σ : LocalCorrespondence.Irr x (m + 1)} (hg : ∃ W ∈ σ.Wh ψ, W ≠ 0) (hc : Continuous ψ) (hψ : ψ ≠ 1)
    {J : Subgroup (x.G (m + 1))} (ho : IsOpen (J : Set (x.G (m + 1)))) (hK : J ≤ IntegralGLSubgroup x.v (Fin (m + 1)))
    (hJ : ∀ u ∈ J, ψ (supA u.val) = 1) : ∃ W ∈ σ.Wh ψ, Dl ψ J W ∧ W 1 = 1 := by
  obtain ⟨W₀, ⟨Λ, a, h, rfl⟩, h0⟩ := hg
  let T : σ.V →ₗ[ℂ] (x.G (m + 1) → ℂ) :=
    { toFun := fun a g => Λ (σ.π g a)
      map_add' := fun a b => funext fun g => by simp
      map_smul' := fun c a => funext fun g => by simp }
  let P : Submodule ℂ (FnL (m + 1) x.v) := LinearMap.range T
  have hmem : ∀ W ∈ P, W ∈ σ.Wh ψ := by
    rintro _ ⟨b, rfl⟩
    exact ⟨Λ, b, h, rfl⟩
  obtain ⟨W, hW, hd⟩ := WhittakerFunctionals.inKirS (ψ := ψ) (m + 1) hc hψ P
    (fun e => h0 (by
      have hm : T a ∈ P := LinearMap.mem_range_self T a
      rw [e, Submodule.mem_bot] at hm
      exact hm))
    (fun g W hW => by
      obtain ⟨b, rfl⟩ := hW
      exact ⟨σ.π g b, funext fun y => by show Λ (σ.π y (σ.π g b)) = Λ (σ.π (y * g) b); simp [map_mul]⟩)
    (fun W hW => by
      obtain ⟨V, hV, hh⟩ := whittaker_right_invariant_nhds_one (hmem W hW)
      refine isOpen_iff_mem_nhds.2 fun g (hg : SymplecticTransfer.rt g W = W) => ?_
      have t : Tendsto (fun y : x.G (m + 1) => g⁻¹ * y) (𝓝 g) (𝓝 1) := by
        simpa using (continuous_const_mul g⁻¹).tendsto g
      filter_upwards [t hV] with y hy
      funext z
      have e := hh (z * g) _ hy
      rw [mul_assoc, mul_inv_cancel_left] at e
      exact e.trans (congrFun hg z))
    (fun W hW u hu g => whittaker_unitriangular_mul₂ (hmem W hW) hu g) J ho hK (fun u hu _ => hJ u hu)
  exact ⟨W, hmem W hW, hd, (hd 1 (by simp)).1 (one_mem J)⟩

theorem ue (u : x.G (m + 1)) (hu : UniT u) : eA (m + 1) _ ᵥ* u.val = eA (m + 1) _ := by
  funext j
  induction j using Fin.lastCases with
  | last => simp [eA, vecMul, dotProduct, Fin.sum_univ_castSucc, (Fin.is_lt _).ne, hu _ _ le_rfl]
  | cast i => simp [eA, vecMul, dotProduct, Fin.sum_univ_castSucc, (Fin.is_lt _).ne,
      hu (Fin.last m) i.castSucc (Fin.le_last _), (Fin.castSucc_lt_last i).ne']

theorem pt_delta {σ : LocalCorrespondence.Irr x (m + 1)} {J : Subgroup (x.G (m + 1))} {X δ : x.G (m + 1) → ℂ}
    (hX : X ∈ σ.Wh ψ) (hδ : δ ∈ σ.Wh ψ) (d : Dl ψ J δ) (hXJ : ∀ j ∈ J, X j = X 1) (h : x.G m) :
    X (dG h) * conj (δ (dG h)) = X 1 * (δ (dG h) * conj (δ (dG h))) := by
  by_cases a : δ (dG h) = 0
  · simp [a]
  obtain ⟨u, hu, hj⟩ := (d _ (eA_vecMul_dG_eq_self h)).2 a
  have he : eA (m + 1) _ ᵥ* (u⁻¹ * dG h).val = eA (m + 1) _ := by
    rw [Units.val_mul, ← vecMul_vecMul, ue _ hu.inv, eA_vecMul_dG_eq_self]
  rw [← mul_inv_cancel_left u (dG h), whittaker_unitriangular_mul₂ hX hu, whittaker_unitriangular_mul₂ hδ hu, (d _ he).1 hj, hXJ _ hj]
  simp only [map_mul, map_one]
  ring

theorem kirillovProduct_delta (D : LocalCorrespondence.Ms x) {σ : LocalCorrespondence.Irr x (m + 1)} {J : Subgroup (x.G (m + 1))} {X δ : x.G (m + 1) → ℂ}
    (hX : X ∈ σ.Wh ψ) (hδ : δ ∈ σ.Wh ψ) (d : Dl ψ J δ) (hXJ : ∀ j ∈ J, X j = X 1) :
    ArtinGalois.EllipticWhittakerLocal.kirD D X δ = X 1 * ArtinGalois.EllipticWhittakerLocal.kirD D δ δ := by
  obtain ⟨κ, -, hκ⟩ := kirillovForm_eq_mul_unipotentQuotientIntegral D m
  rw [hκ, hκ, mul_left_comm (X 1), ← intN_mul (X 1)]
  exact congrArg (κ * ·) (congrArg AutomorphicRepresentationsGL.intN (funext fun h => pt_delta hX hδ d hXJ h))

theorem uniq {F k : Type} [Field F] [NumberField F] [Field k] [NumberField k] [Algebra F k] {G : ArtinGalois.EllipticWhittakerLocal.Glob F k}
    (Q : ArtinGalois.EllipticWhittakerLocal.QS G) {m : ℕ} {Φ : Matrix (Fin (m + 1)) (Fin (m + 1)) Q.x.K → ℂ} {σ₁ σ₂ : LocalCorrespondence.Irr Q.x (m + 1)}
    {b b' : ℂ} (hsc : σ₁.SC) (h1 : ∃ W ∈ σ₁.Wh Q.D.ψ, W ≠ 0) (h2 : ∃ W ∈ σ₂.Wh Q.D.ψ⁻¹, W ≠ 0)
    (hb : Q.Bv Φ σ₁ σ₂ b) (hb' : Q.Bv Φ σ₁ σ₂ b') : b' = b := by
  classical
  obtain ⟨Wb₁, hb1, Wb₂, hb2, hB, eb⟩ := hb
  obtain ⟨Wc₁, hc1, Wc₂, hc2, hC, ec⟩ := hb'
  have hc' : Continuous (Q.D.ψ⁻¹ : AddChar Q.x.K Circle) := by
    show Continuous fun a : Q.x.K => Q.D.ψ (-a)
    exact Q.D.cont.comp continuous_neg
  obtain ⟨J₀, ho₀, -, hJ₀⟩ := exists_J (x := Q.x) Q.D.cont Q.D.ne (m + 1)
  obtain ⟨V₁, hV₁, e₁⟩ := whittaker_right_invariant_nhds_one hb1
  obtain ⟨V₂, hV₂, e₂⟩ := whittaker_right_invariant_nhds_one hb2
  obtain ⟨V₃, hV₃, e₃⟩ := whittaker_right_invariant_nhds_one hc1
  obtain ⟨V₄, hV₄, e₄⟩ := whittaker_right_invariant_nhds_one hc2
  have hN : (J₀ : Set (Q.x.G (m + 1))) ∩ V₁ ∩ V₂ ∩ V₃ ∩ V₄ ∈ 𝓝 (1 : Q.x.G (m + 1)) :=
    inter_mem (inter_mem (inter_mem (inter_mem (ho₀.mem_nhds (one_mem J₀)) hV₁) hV₂) hV₃) hV₄
  obtain ⟨M, hM⟩ := exists_principalCongruenceSubgroupGL hN
  have hJ : ∀ u ∈ PrincipalCongruenceSubgroupGL Q.x.v (Fin (m + 1)) M, Q.D.ψ (supA u.val) = 1 := fun u hu => hJ₀ u (hM u hu).1.1.1.1
  have hJ' : ∀ u ∈ PrincipalCongruenceSubgroupGL Q.x.v (Fin (m + 1)) M, (Q.D.ψ⁻¹ : AddChar Q.x.K Circle) (supA u.val) = 1 := fun u hu => by
    rw [AddChar.inv_apply, AddChar.map_neg_eq_inv, hJ u hu, inv_one]
  obtain ⟨δ₁, hd1, d1, f1⟩ := delta' h1 Q.D.cont Q.D.ne (principalCongruenceSubgroupGL_open M) (principalCongruenceSubgroupGL_le₄ M) hJ
  obtain ⟨δ₂, hd2, d2, f2⟩ := delta' h2 hc' (inv_ne_one.2 Q.D.ne) (principalCongruenceSubgroupGL_open M) (principalCongruenceSubgroupGL_le₄ M) hJ'
  have i1 : ∀ j ∈ PrincipalCongruenceSubgroupGL Q.x.v (Fin (m + 1)) M, Wb₁ j = Wb₁ 1 := fun j hj => by
    simpa using e₁ 1 j (hM j hj).1.1.1.2
  have i2 : ∀ j ∈ PrincipalCongruenceSubgroupGL Q.x.v (Fin (m + 1)) M, Wb₂ j = Wb₂ 1 := fun j hj => by
    simpa using e₂ 1 j (hM j hj).1.1.2
  have i3 : ∀ j ∈ PrincipalCongruenceSubgroupGL Q.x.v (Fin (m + 1)) M, Wc₁ j = Wc₁ 1 := fun j hj => by
    simpa using e₃ 1 j (hM j hj).1.2
  have i4 : ∀ j ∈ PrincipalCongruenceSubgroupGL Q.x.v (Fin (m + 1)) M, Wc₂ j = Wc₂ 1 := fun j hj => by
    simpa using e₄ 1 j (hM j hj).2
  have key := (hB δ₁ hd1 δ₂ hd2).trans (hC δ₁ hd1 δ₂ hd2).symm
  rw [kirillovProduct_delta Q.D hb1 hd1 d1 i1, kirillovProduct_delta Q.D hb2 hd2 d2 i2, kirillovProduct_delta Q.D hc1 hd1 d1 i3,
    kirillovProduct_delta Q.D hc2 hd2 d2 i4] at key
  obtain ⟨κ, κ0, hκ⟩ := kirillovForm_eq_mul_unipotentQuotientIntegral Q.D m
  have P0 : AutomorphicRepresentationsGL.intN (v := Q.x.v) (fun h : Q.x.G m => δ₁ (dG h) * conj (δ₁ (dG h))) ≠ 0 :=
    LocalHarmonicAnalysis.Ja.integralModUnipotent_mul_conj_ne_zero (sc_cs ArtinGalois.EllipticWhittakerLocal.supercuspidalWhittakerMirabolicSupport_holds Q.D.cont Q.D.ne hsc hd1) (by simp [f1])
  have hcj := dl_conj hd1 hd2 d1 d2
  have c1 : ArtinGalois.EllipticWhittakerLocal.kirD Q.D δ₁ δ₁ ≠ 0 := by rw [hκ]; exact mul_ne_zero κ0 P0
  have c2 : ArtinGalois.EllipticWhittakerLocal.kirD Q.D δ₂ δ₂ ≠ 0 := by
    rw [hκ]
    refine mul_ne_zero κ0 ?_
    have e : (fun h : Q.x.G m => δ₂ (dG h) * conj (δ₂ (dG h))) = fun h => δ₁ (dG h) * conj (δ₁ (dG h)) :=
      funext fun h => by simp [hcj, mul_comm]
    rw [e]
    exact P0
  rw [← eb, ← ec]
  refine mul_right_cancel₀ (mul_ne_zero c1 c2) ?_
  linear_combination -key

end ArtinGaloisProofs.SplitSchurOrthogonality
