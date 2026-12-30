import Gln.ArtinConjecture.AllFieldsProofs.Operators.GammaKernel.SeparationStatement
import Gln.ArtinConjecture.AllFieldsProofs.Operators.GammaKernel.ExtensionStatement
import Gln.ArtinConjecture.AllFieldsProofs.Operators.GammaKernel.RetractionStatement
import Gln.ArtinConjecture.AllFieldsProofs.Operators.GammaKernel.RowIdentityTransfer
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open scoped Classical
open Filter Topology

namespace ArtinAllFieldsProofs.GammaKernelAssembly
open ArtinAllFields.EF.Op ArtinAllFields.Cx ArtinAllFields.Ch
open ArtinSoluble.L.Loc (Curve Model)
open ArtinSoluble.L.Op (Quad Good Witt Idx)
open ArtinSoluble.C.Rec (Pole)

theorem gamma_of_nodes (h2 : NodeSep) (h3 : NodeExt) (h4 : NodeRetract)
    {p : ℕ} [Fact p.Prime] {𝔈 : Curve p} {K : ArtinSoluble.L.PField p} [FiniteDimensional ℚ_[p] K] (F : Model 𝔈 K) (s : Bool)
    (a b : ℕ) [NeZero a] [NeZero b] {k : Type} [Field k] [NumberField k] (Q : Quad p k 𝔈) :
    ∃ γ : Pole p (F.Idx a) × Pole p (F.Idx b) → Pole p (F.Idx (a + b)) → Witt p,
      (∀ β, IsRow F s β (γ β)) ∧ ∀ α, Tendsto (γ · α) cofinite (𝓝 0) := by
  obtain ⟨L, nf, alg, 𝔰, -, hs, sep, -, -⟩ := exists_one_stage F s Q
  subst hs
  obtain ⟨c, hc⟩ := 𝔰.const_prod
  obtain ⟨u, hu⟩ := hc a b
  have := big_neBot (p := p)
  let Λ := {l : (Fin (dimX L a) → k → ℤ) × (Fin (dimX L b) → k → ℤ) //
    (∀ i, Good 𝔰.cut (∅ : Set (Submodule k k)) (l.1 i)) ∧ ∀ i, Good 𝔰.cut (∅ : Set (Submodule k k)) (l.2 i)}
  have key : ∀ l : Λ, ∃ (D : Dual (fun _ : Unit => F) (a + b)) (v : Witt p), IsUnit v ∧
      Const 𝔰.s D (fun β => v * (form 𝔰 a l.1.1 β.1 * form 𝔰 b l.1.2 β.2)) := by
    rintro ⟨⟨ψ₁, ψ₂⟩, g₁, g₂⟩
    obtain ⟨φ, gφ, hφ⟩ := h3 𝔰 a b ψ₁ ψ₂ g₁ g₂
    obtain ⟨n, hn, N, hN, hr⟩ := ((hu (eb 𝔰 a) (eb 𝔰 b) φ gφ).and hφ).exists
    have hu' : IsUnit (((u : ℤ) : Witt p)) := by simpa using u.isUnit.map (Int.castRingHom (Witt p))
    refine ⟨cycle (𝔰.opened φ) n ((eb 𝔰 a).prod (eb 𝔰 b)), ((u : ℤ) : Witt p) * c.val ^ (a * b) * (N : Witt p),
      (hu'.mul (c.isUnit.pow _)).mul (ArtinSoluble.L.Op.isUnit_witt hN), ?_⟩
    have := hn (Fin N) (fun _ => prodFun p (eb 𝔰 a) ψ₁) (fun _ => prodFun p (eb 𝔰 b) ψ₂)
      (fun _ T hT => nodeGoodProd 𝔰.cut (eb 𝔰 a) ψ₁ g₁ T hT) (fun _ T hT => nodeGoodProd 𝔰.cut (eb 𝔰 b) ψ₂ g₂ T hT)
      (fun l => by rw [hr l, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul])
    convert this using 2 with β
    simp only [form, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring
  choose D v hv hD using key
  obtain ⟨γ, hγ0, hγ⟩ := h4 (Λ := Λ) (fun l α => D l (toOne F (a + b) α))
    (fun l (β : Pole p (F.Idx a) × Pole p (F.Idx b)) => v l * (form 𝔰 a l.1.1 (toOne F a β.1) * form 𝔰 b l.1.2 (toOne F b β.2))) (by
      intro t ⟨β, hβ⟩
      let e2 := (toOne F a).prodCongr (toOne F b)
      obtain ⟨ψ₁, ψ₂, g₁, g₂, hn⟩ := h2 𝔰 a b sep (Finsupp.equivMapDomain e2 t) ⟨e2 β, by simpa [Finsupp.equivMapDomain_apply] using hβ⟩
      refine ⟨⟨(ψ₁, ψ₂), g₁, g₂⟩, ?_⟩
      rw [Finsupp.sum_equivMapDomain] at hn
      have e : (t.sum fun β c => (c : ℂ_[p]) * ((v ⟨(ψ₁, ψ₂), g₁, g₂⟩ * (form 𝔰 a ψ₁ (toOne F a β.1) * form 𝔰 b ψ₂ (toOne F b β.2)) : Witt p) : ℂ_[p])) =
          (v ⟨(ψ₁, ψ₂), g₁, g₂⟩ : ℂ_[p]) * t.sum fun β c => (c : ℂ_[p]) * ((form 𝔰 a ψ₁ (e2 β).1 : ℂ_[p]) * form 𝔰 b ψ₂ (e2 β).2) := by
        rw [Finsupp.mul_sum]
        refine Finsupp.sum_congr fun β _ => ?_
        simp only [Subring.coe_mul, e2, Equiv.prodCongr_apply, Prod.map_fst, Prod.map_snd]
        ring
      simp only [e, norm_mul, norm_unit (hv _), one_mul]
      exact hn)
  refine ⟨γ, fun β t t' ht => hγ t t' (null_of_isTerm ht).1 (null_of_isTerm ht).2 (fun l => row_of_const (hD l) ht) β, hγ0⟩

end ArtinAllFieldsProofs.GammaKernelAssembly
