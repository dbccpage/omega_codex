import Gln.GaussianModel.AllRanks.Twisted.CrossRatios
import Gln.GaussianModel.AllRanks.Theta.Divisor
import Gln.GaussianModel.AllRanks.Theta.GeneralPoints
import Gln.GaussianModel.MaassForms.RichFields.AmbientField

noncomputable section

namespace Grand.Twisted
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Filter Topology

variable {Ω L : Lin} [Tensor Ω] [Complete Ω] [World L] {G : HaarGroup} [Waves G] [Points G G] {P P' : Type} [MulAction G P] [Points G P]
  [MulAction G P'] [Points G P'] {B : Curve Ω G P'} (v : B.Var)

structure IsLang (T : Frame Ω G G) (c : PhaseProfile G → ℝ) (S : Set (PhaseProfile G)) (δ : ℝ) (K : PhaseProfile G → Ω.Sub Unit) : Prop where
  field : ∀ χ ∈ S, v.field (K χ)
  like : ∀ᶠ ξ in cocompact G, ∃ a : Auto Ω, v.const a.1.graph ∧ ∀ χ ∈ S, dist (a • T.K (χ.profileAtFrequency ξ)) (v.val (ξ • v.base) (K χ)) ≤ δ
  flat {ψ} : .flat ψ ∈ S → ∃ X, v.const X ∧ dist X (K (.flat ψ)) ≤ δ
  degree {χ : PhaseProfile G} {t : ℝ} : t ∈ Set.Ioc 0 1 → t • χ ∈ S → ∃ X, v.Subbundle₃ X ∧ v.ht X ≤ c χ * t ^ 2 + δ ∧ dist X (K (t • χ)) ≤ δ

def Lang (T : Frame Ω G G) (c : PhaseProfile G → ℝ) (q : Quad G) (l : ℕ) (σ : G → ℝ) (ε : ℝ) : Prop :=
  ∀ (I : Type) [Fintype I] (θ : I → Circle) (S : Set (PhaseProfile G)), S.Finite → .flat q.ψ ∈ S → .flat q.β ∈ S →
    (∀ i, q.zeros.turn (θ i) ∈ S ∧ q.cell.turn (θ i) ∈ S) → ∀ δ > 0, ∃ K, IsLang v T c S δ K ∧
      ∀ Q : Partition Ω I, Q.In v.const.toClass → (∀ χ ∈ S, Q.Off (K χ)) → ∃ a : Auto Ω, v.field a.1.graph ∧
        Presents v.const δ (Q.mix fun i => q.cross K (θ i)) a ∧ HasDiv v v.base σ (matrixClass a ^ l).graph ε ε

structure HasFrames {k : Lin} [Tensor k] (A : Curve k G G) (j : SitedFieldEmbedding k Ω) (e : SitedFieldEmbedding k L) : Prop where
  thick (S : Finset (PhaseProfile G)) : ∀ w > 0, ∀ δ > 0, ∃ K : PhaseProfile G → Ω.Sub Unit, (∀ χ ∈ S, v.field (K χ)) ∧ ∀ᶠ ξ in cocompact G,
    ∃ U ∈ A.frames, U.width = w ∧ U.K 0 = ⊤ ∧ ∀ χ ∈ S, dist (j (U.K (χ.profileAtFrequency ξ))) (v.val (ξ • v.base) (K χ)) ≤ δ
  thin (S : Finset (PhaseProfile G)) : ∀ δ > 0, ∃ᶠ ε : ℝ in 𝓝[>] 0, ∃ K : PhaseProfile G → Ω.Sub Unit, (∀ χ ∈ S, v.Subbundle₃ (K χ) ∧ v.ht (K χ) ≤ δ) ∧ ∀ᶠ ξ in cocompact G,
    ∃ U ∈ A.frames, U.width = ε ∧ U.K 0 = ⊤ ∧
      ∀ χ ∈ S, dist (j (U.K (ε • χ.profileAtFrequency ξ))) (v.val (ξ • v.base) (K χ)) ≤ δ ∧ HasSize (e (U.K (ε • χ.profileAtFrequency ξ))) δ δ

structure IsModel (C : Curve L G P) (x : P) (T : Frame L G P) (ψ : Profile G) (s : ℝ) : Prop where
  mem : T ∈ C.frames
  whole : T.K 0 = ⊤
  neutral : Neutral (T.K (ψ.about x))
  offsets : ∃ y : ℕ → P, (Pairwise fun i j => y i ∉ MulAction.orbit G (y j)) ∧ (∀ i, y i ∉ MulAction.orbit G x) ∧
    (∀ᶠ γ : Profile G in thin G, ∀ i, HasSize (T.K (ψ.about x + γ.about (y i))) (s * T.unit * γ.mass) 0) ∧
    ∀ B : Profile G, ∀ δ > 0, ∀ᶠ ε : ℝ in 𝓝[>] 0, ∃ U ∈ C.frames, U.width = ε ∧ U.K 0 = ⊤ ∧
      ∀ χ ≤ ε • B, ∀ z ∈ insert x (Set.range y), HasSize (U.K (χ.about z)) δ 0

variable {v} in
def HasValues (H : General v L) (x : P) (T : Frame L G P) (q : Quad G) (R : Set Site) (f : Filter G) (A s δ : ℝ) (Θ : Auto Ω) : Prop :=
  ∃ (I : Type) (_ : Fintype I) (θ : I → Circle) (Q : Partition L I), Q.In Neutral ∧ Q.In (On Rᶜ) ∧
    ∑ i, rk (Q i) * (θ i : ℂ) = 0 ∧ ∑ i, rk (Q i) * (θ i : ℂ) ^ 2 = 0 ∧
    ∀ᶠ ξ in f, ‖hat q.κ ξ‖ ≤ δ * q.β.mass → ‖hat q.ν ξ‖ ≤ δ * q.β.mass →
      ∀ a, Presents (Integers.constants L) δ (Q.mix fun i => q.cross (fun χ => T.K ((χ.profileAtFrequency ξ).about x)) (θ i)) a →
        ∃ c : Auto L, HasSize c.1.graph (A * (s + δ)) (A * (s + δ)) ∧ dist (c • a.1.graph) (H.emb (v.val (ξ • v.base) Θ.1.graph)) ≤ A * δ

end Grand.Twisted
