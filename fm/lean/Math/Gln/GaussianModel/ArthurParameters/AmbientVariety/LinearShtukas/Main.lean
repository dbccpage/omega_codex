import Gln.GaussianModel.ArthurParameters.AmbientVariety.LinearShtukas.LatticeChoice
import Gln.GaussianModel.ArthurParameters.AmbientVariety.LinearShtukas.HodgeEmbedding
import Gln.GaussianModel.ArthurParameters.AmbientVariety.Main
import Gln.GaussianModel.ArthurParameters.ShtukaModuli.Chart.TangentInjective
import Gln.GaussianModel.ArthurParameters.ShtukaModuli.HasseInvariants.FormalSections

set_option backward.isDefEq.respectTransparency false

namespace ArthurParameters.Carrier

open Cartan Chevalley Filter

variable {ι n : Type} [Fintype ι] [DecidableEq ι] [Fintype n] [DecidableEq n] {C : Cartan ι} (G : Chevalley C n) {w : List C.Node}

noncomputable def nodeDeg (s : C.Node) : ℕ := (∑ b, G.lineDeg b s).toNat

theorem nodeDeg_pos (s) : 0 < nodeDeg G s := Int.pos_iff_toNat_pos.1 (G.sum_lineDeg_pos s)

theorem exists_systems (ne : w ≠ []) {small radius : ℕ} (roomy : 100 * (small + w.length + 1) ≤ radius) :
    ∀ᶠ r in atTop, ∀ (𝔊 : Ground) [RamanujanBound.Formal.IsLocallyFinite 𝔊.k 𝔊.p], 𝔊.r = r → 4 ≤ 𝔊.F₀.f →
      (∀ g ∈ G.scheme (𝔊.L 𝔊.k), (𝔊.disc 𝔊.k).Within (G.stride * w.length) (g⁻¹ * 𝔊.σ g) →
        ∃ γ ∈ G.points 𝔊.F.K, G.Joined (𝔊.disc 𝔊.k) small (𝔊.const _ γ) g) →
      ∃ 𝔖 : Setup G 𝔊 w, 𝔖.small = small ∧ 𝔖.radius = radius ∧ ∃ (c N : ℕ) (S : Fin (w.length + 1) → System 𝔖),
        0 < c ∧ c ≤ breadth G w * Fintype.card n * N ∧ Embeds S ∧ (∀ j, (S j).IsHodge j c N) ∧ (∀ j, (S j).weight = c • hodgeWeight 𝔊 w (nodeDeg G) j) ∧
          ∀ l : Fin w.length, Matches 𝔖 l (S l.castSucc).weight (S l.succ).weight := by
  have : Nonempty n := (Finset.nonempty_of_sum_ne_zero (G.sum_lineDeg_pos (w.head ne)).ne').to_type
  filter_upwards [exists_inside G w roomy] with r h 𝔊 _ e four joined
  obtain ⟨𝔖, a, b, ⟨A⟩⟩ := h 𝔊 e four joined
  refine ⟨𝔖, a, b, _, _, A.system, A.H.pos, A.H.le, ⟨fun y z h => A.separates y z h, fun z v => A.immersion z v (exists_tangent v).choose_spec⟩, A.isHodge,
    fun j => funext fun l => ?_, fun l => ⟨n → A.H.ι, inferInstance, _, _, (A.system _).isSection, (A.system _).isSection,
      fun z => ⟨(A.system _).free z, (A.system _).free z⟩, fun _ _ _ _ _ x i i' z => A.proportional x l z i i'⟩⟩
  simp [(A.isHodge j).weight, hodgeWeight, nodeDeg, (G.sum_lineDeg_pos _).le, mul_assoc]

end ArthurParameters.Carrier
