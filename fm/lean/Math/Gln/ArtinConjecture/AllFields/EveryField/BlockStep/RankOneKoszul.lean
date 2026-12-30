import Gln.ArtinConjecture.AllFields.Complexes.ZetaOperator.FrameConstruction.CapCommutation
import Gln.ArtinConjecture.AllFieldsProofs.RankOne.RankOneCapProduct.SignCommutation
import Gln.ArtinConjecture.AllFieldsProofs.RankOne.RankOneKoszul.Main
noncomputable section
namespace ArtinAllFields.EF.BlockStep₂
open Ch _root_.ArtinAllFields.Cx ArtinAllFields.Zeta
variable {p n M Q q r : ℕ} [Fact p.Prime] {K R R' : Type} [Field K] [NumberField K] [CommRing R] [Algebra ℤ_[p] R] [CommRing R'] [Algebra ℤ_[p] R']
  [NeZero q] {X : Side p K} {S : Set (Pl K)} {u : Fin (r + 1) → Kˣ} {τ : Fin (r + 1) → Chr q K} {ψ : Fin (r + 1) → Chr p K}

theorem exists_kos [IsLocalRing R] (ba : IsBasis S u 0 τ ψ) {χ : (Af K)ˣ →* Rˣ} (ok : IsChar p S fun _ : Fin 1 => χ) (ord : ∃ e, χ ^ p ^ e = 1) (root : χ (part S (princ (u 0))) = 1)
    (φ : R →+* R') (su : Function.Surjective φ) (ch : (p : R') = 0) (one : ∀ a, φ (χ (part S a)) = 1) :
    ∃ k : Finset (Fin r) → (X.one S χ).Ch →ₗ[R] R, (∀ J (i : ℤ), i ≠ J.card → ∀ x ∈ DifferentialGrading.X i, k J x = 0) ∧
      (∀ J x, k J (d x) = ∑ a ∈ Jᶜ, (-1) ^ {b ∈ J | b < a}.card * ((χ (part S (princ (u a.succ))) : R) - 1) * k (insert a J) x) ∧
      ∀ cap : Fin r → Module.End R' (X.one S (1 : (Af K)ˣ →* R'ˣ)).Ch, (∀ a, RankOneChains.IsCap X S 1 (τ a.succ) 1 (cap a)) →
        ∀ J, ∃ (c : ℤˣ) (h : (X.one S (1 : (Af K)ˣ →* R'ˣ)).Ch →ₗ[R'] R'), ∀ x,
          φ (k J x) = c • mass R' X S ((J.sort.map cap).prod (RankOneChains.chg X S χ φ 1 x)) + h (d (RankOneChains.chg X S χ φ 1 x)) :=
  ArtinAllFieldsProofs.RankOneKoszulBockstein.kos_main ba ok ord root φ su ch one

theorem cap_comm {H : Hyp n R X S} {σ b} (h : FrameConstruction.Modp H u σ τ ψ) {cap : CyclicPatchedModules.Cap r → Module.End R (H.edge 1 b).Ch} (hc : FrameConstruction.EdgeCaps σ τ cap) (c c') :
    FrameConstruction.Sim R (fun x => cap c (cap c' x)) fun x => (CyclicPatchedModules.capDeg c * CyclicPatchedModules.capDeg c').negOnePow • cap c' (cap c x) := by
  have hm := h.ok
  have re (a) := RankOneChains.isRed X (χ := (1 : (Af K)ˣ →* Rˣ)) (h.quo a).src.1 fun x => ((h.quo a).chr x).symm
  choose c₁ b₁ using fun i : CyclicPatchedModules.Cap r => (re (i.getD σ)).exists_isIteratedBockstein h.cyc (if i = none then 2 else 1)
  have hE := (FrameConstruction.ord_low hm).dg
  have hC := (FrameConstruction.ord_one hm).dg
  have h₁ (i) : IsHom (-CyclicPatchedModules.capDeg i) (c₁ i) := ((re _).isHom_of_isIteratedBockstein h.cyc (b₁ i)).cast (by cases i <;> rfl)
  have h₂ (i) := FrameConstruction.hom_lTensor hE hC (h₁ i)
  have wd := FrameConstruction.Sim.prod (f := H.endMap 1 b) (h.hom_edgeCap hc) (b := fun i => (c₁ i).lTensor H.low.Ch) h₂
    fun i => (h.quo _).cap_end h.cyc (hc i) (b₁ i)
  obtain ⟨G, hG, lft, -⟩ := FrameConstruction.exists_inv hm b
  have tr (c c') : FrameConstruction.Sim R (fun x => cap c (cap c' x)) fun x => G ((c₁ c ∘ₗ c₁ c').lTensor H.low.Ch (H.endMap 1 b x)) := by
    have k := FrameConstruction.hom_comp (e := -CyclicPatchedModules.capDeg c' + -CyclicPatchedModules.capDeg c) (h.hom_edgeCap hc c) (h.hom_edgeCap hc c')
    refine ((lft.right k).symm.trans ((wd [c, c']).left hG)).congr (fun x => rfl) fun x => ?_
    simp [LinearMap.lTensor_comp]
  have sg : ((-((if c = none then 2 else 1 : ℕ) : ℤ)).negOnePow : ℤ) ^ (if c' = none then 2 else 1 : ℕ) =
      ((CyclicPatchedModules.capDeg c * CyclicPatchedModules.capDeg c').negOnePow : ℤ) := by
    cases c <;> cases c' <;> rfl
  have sc : FrameConstruction.Sim R (c₁ c ∘ₗ c₁ c') (((((CyclicPatchedModules.capDeg c * CyclicPatchedModules.capDeg c').negOnePow : ℤ) : R) • (c₁ c' ∘ₗ c₁ c)) : Module.End R _) :=
    (ArtinAllFieldsProofs.RankOneCapCommutation.cap_comm_one h.ch h.basis.pow h.cyc (h.quo _).src.1 (h.quo _).src.1 (h.basis.smooth _) (b₁ c') (b₁ c)).congr (fun x => rfl) fun x => by
      rw [sg, LinearMap.smul_apply, Int.cast_smul_eq_zsmul]; rfl
  refine ((tr c c').trans ((((FrameConstruction.sim_map hE hC IsHom.id sc).right (FrameConstruction.hom_end hm b)).left hG).trans
    (((tr c' c).symm.smul (FrameConstruction.ord_edge hm b).dg (((CyclicPatchedModules.capDeg c * CyclicPatchedModules.capDeg c').negOnePow : ℤ) : R)).congr (fun x => ?_) fun x => rfl))).congr (fun x => rfl) fun x => ?_
  · rw [TensorProduct.map_smul_right, LinearMap.smul_apply, map_smul, LinearMap.lTensor_def]
  · simp only [Int.cast_smul_eq_zsmul, Units.smul_def]

end ArtinAllFields.EF.BlockStep₂
