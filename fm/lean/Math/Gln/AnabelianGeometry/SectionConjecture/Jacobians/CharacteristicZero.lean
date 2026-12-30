import Gln.AnabelianGeometry.SectionConjecture.Jacobians.SemilinearAction
import Gln.AnabelianGeometry.SectionConjecture.Jacobians.GaloisDescent

set_option autoImplicit false

noncomputable section
namespace SectionsAndComplements.Jac
open CategoryTheory AlgebraicGeometry MonObj MainClauses.AbelianCuspForms ProPGrothendieck.FW Multiplicative SemilinearAction₂

theorem jacobian (hv : StValue) (hc : StClosed) (ha : Albanese) (hd : StDescend) : Jacobian := by
  classical
  intro κ F _ _ _ _ _ hF K _ _ _ _ alg J gen hl
  have : CharZero K := (algebraMap K κ).charZero
  have : IsAlgClosure K κ := ⟨inferInstance, alg⟩
  obtain ⟨B, x₀, s₀, j₀⟩ := hc κ F hF
  obtain ⟨L₁, A₁, p₁, f₁, -, -, h₁⟩ := hd.spread K κ B ∅
  obtain ⟨x₁, s₁, j₁, -⟩ := down h₁ (fun _ => rfl) j₀
  obtain ⟨T, hT⟩ := hv.near κ F hF L₁ A₁ x₁ s₁ J j₁.sum gen
  obtain ⟨S, hS⟩ : L₁.toSubalgebra.toSubmodule.FG := Module.Finite.iff_fg.1 f₁
  obtain ⟨L, -, -, f, g, hL, -⟩ := hd.spread K κ B (T ∪ S)
  rw [Finset.coe_union, Set.union_subset_iff] at hL
  have le : L₁ ≤ L := fun c hc => (hS.ge.trans (Submodule.span_le.2 hL.2 : _ ≤ L.toSubalgebra.toSubmodule)) hc
  obtain ⟨A, p, h, -⟩ := base_change.1 L₁ L (IntermediateField.inclusion le : L₁ →+* L) A₁.X
  obtain ⟨x, s, j, e⟩ := up hv hF h (fun _ => rfl) j₁
  have cs : ∀ θ, Commutes J s θ := fun θ t r l m D hD => h.hom_ext <| by
    have := congrArg (·.left) (hT (AlgEquiv.ofRingEquiv (f := θ.toRingEquiv) fun c => θ.commutes ⟨c.1, le c.2⟩)
      (fun c hc => θ.commutes ⟨c, hL.1 hc⟩) t r l m D hD)
    exact (e _).symm.trans (this.trans ((congrArg (spec (θ : κ →+* κ) ≫ ·) (e _)).trans (Category.assoc _ _ _).symm))
  have ab : ∀ τ : Gal(L/K), Above (τ.liftNormal κ) τ := fun τ => τ.liftNormal_commutes κ
  choose ρ act comm orig using fun τ : Gal(L/K) => exists_acts hv ha hF hl j cs (ab τ)
  have uniq : ∀ τ ρ', Acts J s τ ρ' → ρ τ = ρ' := fun τ ρ' h' => (hl _).elim fun t l => acts_unique hd j (ab τ) l (act τ) h'
  obtain ⟨A₀, q, hq, inv⟩ := galois_descent A ρ (uniq _ _ (acts_one cs)) (fun τ τ' => uniq _ _ <| by
    obtain ⟨t, l⟩ := hl (τ.liftNormal κ)
    obtain ⟨r, m⟩ := exists_moves l
    exact acts_mul (ab τ) l m (act τ _ _ _ (ab τ) l m) (act τ')) comm orig
  obtain ⟨y, u, ju, eu⟩ := down hq (fun _ => rfl) j
  refine ⟨A₀, y, u, ju, fun σ t r l m D hD => Over.OverMorphism.ext ?_⟩
  have := act (σ.restrictNormal L) σ t r (fun c => (σ.restrictNormal_commutes L c).symm) l m D hD
  exact (eu _).trans ((congrArg (_ ≫ ·) (inv _).symm).trans ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ q) this).trans
    ((Category.assoc _ _ _).trans (congrArg (spec (σ : κ →+* κ) ≫ ·) (eu _).symm)))))

end SectionsAndComplements.Jac
