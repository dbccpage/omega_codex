import Gln.GaussianModel.AllRanks.HodgeSign.ExactClass
import Gln.GaussianModel.AllRanks.HodgeSign.ClassesOfZero
import Gln.GaussianModel.AllRanks.HodgeSign.FibreProportionality

namespace Grand.HodgeSignConclusion

open Limit Tube Grand.HodgeSignConclusion.Frame

variable {n M : ℕ} [HasField n] [NeZero M] {P : Type} [Setting n P]

theorem not_isPair {three : 3 ≤ (Window.sym M).size} {ξ ξ' : Class P} (h : Zero.IsPair three ξ ξ') : False := by
  obtain ⟨η, eη, hη⟩ := hodge_of_far h.first
  obtain ⟨η', eη', hη'⟩ := hodge_of_far h.second
  let B : Base P := ⟨M, three, ξ, η, h.first.z'_mul, hη⟩
  have dim : frank n - 1 + 1 = frank n := by have := Setting.two_le P; omega
  have poly {X : Class P} (h : Explicit (frank n - 1) X) := B.poly_of_explicit (R := nat) h
  obtain ⟨Y, pY, eY⟩ := B.trade eη.neg nat
  rw [dim] at poly pY
  obtain ⟨a, ra, ta, ea⟩ := B.exists_first nat 1
  obtain ⟨b, v, rb, nv, tb, eb⟩ := B.exists_second nat 1
  obtain ⟨s₁, s₂, s₃, s₄⟩ := serves (B.ample nat 1) ra rb nv ta tb (ea hη rfl) (((eb hη rfl).add eY).congr fun i => by change _ = _ * ξ - _; ring) (ea hη' rfl) (eb hη' rfl)
    (poly eη).1 pY (poly eη').2 (B.lives_of_explicit h.second.explicit) (B.lives_of_explicit eη')
  exact h.pairing (B.frame.orthogonal z_mul_z B.exact h.first.z_mul (by simpa using congrArg reflect h.second.z'_mul) (poly h.first.explicit).1 (poly h.second.explicit).2
    (B.local_of_labelled h.first.labelled) s₁ s₂ (rest_first fun _ => hη.vertical) (B.local_of_labelled h.mirror) s₃ s₄
    (rest_second (B.lives_of_explicit h.second.explicit).reflect (poly h.second.explicit).2) h.isotropic)

variable (P) in
theorem isEmpty_zero [Zero.HasPairs P] : IsEmpty (Zeta.Zero n) := ⟨fun ρ => let ⟨_, _, _, _, _, _, h⟩ := Zero.HasPairs.out (P := P) ρ 1 one_ne_zero; not_isPair h⟩

end Grand.HodgeSignConclusion
