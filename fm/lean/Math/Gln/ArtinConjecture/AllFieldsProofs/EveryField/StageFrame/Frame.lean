import Gln.ArtinConjecture.AllFields.Complexes.ZetaOperator.FrameConstruction.Main
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open scoped Classical
namespace ArtinAllFieldsProofs.StepFrameModP
open ArtinAllFields ArtinAllFields.Zeta ArtinAllFields.Zeta.FrameConstruction Ch ArtinAllFields.Cx
open scoped CategoryTheory ArtinAllFields.CyclicPatchedModules
open CyclicPatchedModules (mat Cap capDeg)
variable {p n q r : ℕ} [Fact p.Prime] {K A : Type} [Field K] [NumberField K] [CommRing A] [Algebra ℤ_[p] A]
  {X : Side p K} {S : Set (Pl K)}

structure Setup1 (κ : X.KroneckerData A) (H : Hyp n A X S) (δ : (Af K)ˣ →* Aˣ) (τ : Fin (r + 1) → Chr q K) (ψ : Fin (r + 1) → Chr p K) (b : Bool) where
  (R₂ : Type)
  [ring₂ : CommRing R₂] [alg₂ : Algebra ℤ_[p] R₂]
  (φ₂ : A →+* R₂) (H₂ : Hyp n R₂ X S) (w₂ : H.W →ₛₗ[φ₂] H₂.W) (κ₂ : X.KroneckerData R₂) (u : Fin (r + 1) → Kˣ) (σ : Fin (r + 1))
  ker₂ : RingHom.ker φ₂ = Ideal.span {(p : A)}
  surj : Function.Surjective φ₂
  k₂ : IsKroneckerKernelImage φ₂ κ κ₂
  q₂ : Quo H H₂ δ 1 w₂
  modp : Modp H₂ u σ τ ψ
  control : ∃ B, ExactAbove (H₂.high 1 {b}).Ch B

attribute [local instance] Setup1.ring₂ Setup1.alg₂
variable [NeZero q] {κ : X.KroneckerData A} {H : Hyp n A X S} {δ : (Af K)ˣ →* Aˣ} {τ : Fin (r + 1) → Chr q K} {ψ : Fin (r + 1) → Chr p K}

structure FrameMapLifts (G : Given K A) (P : Setup1 κ H δ τ ψ G.b) where
  {k : Skel G} {m₀ : Model k ⊥ (.id A) κ H δ} {m₂ : Model k (.span {(p : A)}) P.φ₂ P.κ₂ P.H₂ 1} {c : Bool → P.R₂ˣ}
  {m : P.H₂.low.Ch →ₗ[P.R₂] (P.H₂.high 1 .univ).Ch} {cB : ∀ s, Cap r → Module.End P.R₂ (P.H₂.edge 1 (s == G.b)).Ch}
  {cW : Cap r → Module.End P.R₂ (P.H₂.high 1 .univ).Ch} {cY : Cap r → Module.End P.R₂ (P.H₂.high 1 {G.b}).Ch}
  {aug : ∀ s, CyclicPatchedModules.Mat (k.B s) G.E} {Θ : CyclicPatchedModules.Mat k.W G.E} {i₀ : CyclicPatchedModules.Mat G.E G.Y} {mm : CyclicPatchedModules.Mat G.E k.W}
  {capB : ∀ s, Cap r → CyclicPatchedModules.Mat (k.B s) (k.B s)} {capW : Cap r → CyclicPatchedModules.Mat k.W k.W} {capY : Cap r → CyclicPatchedModules.Mat G.Y G.Y}
  o₂ : m₀.Above m₂ P.w₂
  hB : ∀ s, EdgeCaps P.σ τ (cB s)
  hW : Caps P.σ τ cW
  hY : Caps P.σ τ cY
  hm : IsHom (deg K * n + r : ℕ) m
  base : ∃ ω J, P.modp.IsBase ω (inc _ (P.H₂.high 1 {G.b}) ∘ₗ m) J
  mirror : ∀ η, CyclicPatchedModules.deg η = r → Sim P.R₂ (fun x => P.H₂.theta (kernel P.κ₂ _ _) ((η.map cW).prod (m x)))
    fun x => ∑ a, CyclicPatchedModules.alt (some a :: η) • X.zeta S (kernel P.κ₂ n n) (fun x => ((ψ a x).toAdd.val : P.R₂)) P.H₂.low x
  rep_augmentation : ∀ s, Rep (m₂.B s) m₂.E (deg K * n : ℕ) (aug s) ⇑((c s).val • P.H₂.aug _)
  rΘ : Rep m₂.W m₂.E (deg K * n : ℕ) Θ (P.H₂.theta (kernel P.κ₂ _ _))
  ri : Rep m₂.E m₂.Y (-(deg K * n : ℕ) - r) i₀ (inc _ _ ∘ₗ m)
  rm : Rep m₂.E m₂.W (-(deg K * n : ℕ) - r) mm m
  rB : ∀ s i, Rep (m₂.B s) (m₂.B s) (capDeg i) (capB s i) (cB s i)
  rW : ∀ i, Rep m₂.W m₂.W (capDeg i) (capW i) (cW i)
  rY : ∀ i, Rep m₂.Y m₂.Y (capDeg i) (capY i) (cY i)
  edge : ∀ s, Sim P.R₂ (fun x => P.H₂.theta (kernel P.κ₂ _ _) (endIn P.H₂ 1 (s == G.b) x))
    fun x => X.zeta S (kernel P.κ₂ n n) (fun x => if s == G.b then 1 else (eps p .univ P.R₂ x⁻¹ : P.R₂)) P.H₂.low ((c s).val • P.H₂.aug _ x)

variable {G : Given K A}

theorem exists_frameMapLifts (P : Setup1 κ H δ τ ψ G.b) {E : Red H.low.Ch ⊥ (.id A) G.E} {Y : Red (H.high δ {G.b}).Ch ⊥ (.id A) G.Y}
    (tE : Twisted S κ (G.χ / eps p .univ A) G.oE E) (tY : Twisted S κ G.χ G.oY Y) : ∃ D : FrameMapLifts G P, D.m₀.E = E ∧ D.m₀.Y = Y := by
  obtain ⟨k, m₀, e⟩ := exists_model P.q₂ tE tY
  obtain ⟨m₂, o₂⟩ := m₀.push P.q₂ P.k₂ P.ker₂ (Submodule.fg_span_singleton _)
  choose cB hB using fun s => P.modp.exists_edgeCaps (s == G.b)
  obtain ⟨cW, hW⟩ := P.modp.exists_caps .univ
  obtain ⟨cY, hY⟩ := P.modp.exists_caps {G.b}
  obtain ⟨m, hm, ⟨ω, J, I⟩, mi⟩ := P.modp.exists_base P.κ₂ P.control hW
  choose c hc using fun s => theta_edge P.κ₂ m₂.ok (s == G.b)
  choose aug rep_augmentation using fun s => (m₂.B s).exists_rep m₂.E (f := (c s).val • P.H₂.aug _) ((hom_aug m₂.ok _).smul m₂.E.dg _).deg (deg K * n : ℕ)
  obtain ⟨Θ, rΘ⟩ := m₂.W.exists_rep m₂.E (isHom_theta m₂.ok (isKernel P.κ₂ _ _)).2.deg (deg K * n : ℕ)
  obtain ⟨i₀, ri⟩ := m₂.E.exists_rep m₂.Y I.hom.deg (-(deg K * n : ℕ) - r)
  obtain ⟨mm, rm⟩ := m₂.E.exists_rep m₂.W hm.deg (-(deg K * n : ℕ) - r)
  choose capB rB using fun s i => (m₂.B s).exists_rep (m₂.B s) (P.modp.hom_edgeCap (hB s) i).deg (capDeg i)
  choose capW rW using fun i => m₂.W.exists_rep m₂.W (P.modp.hom_cap hW i).deg (capDeg i)
  choose capY rY using fun i => m₂.Y.exists_rep m₂.Y (P.modp.hom_cap hY i).deg (capDeg i)
  exact ⟨⟨o₂, hB, hW, hY, hm, ⟨ω, J, I⟩, mi, rep_augmentation, rΘ, ri, rm, rB, rW, rY, fun s => (Sim.of (hc s)).congr (fun _ => rfl) fun _ => map_smul _ _ _⟩, e⟩

end ArtinAllFieldsProofs.StepFrameModP
