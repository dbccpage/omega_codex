import Gln.AnabelianGeometry.Foundations.Curves.KummerPicardTorsion.KummerStatements

noncomputable section

namespace PadicSections
namespace G

open HE

theorem aut_mem_constants {K : Type} [Field K] (p : ℕ) (s : GK K) {x : Cl K}
    (hx : x ∈ ClosureConstantField (K := K) p) : s x ∈ ClosureConstantField (K := K) p := by
  have h : ClosureConstantField (K := K) p ≤ (ClosureConstantField (K := K) p).comap (s : Cl K →+* Cl K) := by
    unfold ClosureConstantField
    rw [Subfield.closure_le]
    intro c hc
    obtain ⟨m, hm, hc'⟩ := hc
    exact Subfield.subset_closure ⟨m, hm, by rw [← map_pow, hc']⟩
  exact h hx

def RestrictToStableSubfield {K : Type} [Field K] (L : Subfield (Cl K)) (s : GK K)
    (hs : ∀ x : Cl K, s x ∈ L ↔ x ∈ L) : L ≃+* L where
  toFun x := ⟨s x, (hs x).2 x.2⟩
  invFun x := ⟨s.symm x, (hs _).1 (by simp)⟩
  left_inv x := by ext; simp
  right_inv x := by ext; simp
  map_mul' x y := by ext; simp
  map_add' x y := by ext; simp

theorem isDivOf_push₃ {k F : Type} [Field k] [Field F] [Algebra k F] (s : B.ConstantPreservingAut₃ k F)
    {f : F} {D : B.HDiv k F} (h : B.IsDivOf k F f D) :
    B.IsDivOf k F (s.σ f) (B.HDiv.push s D) := by
  intro W t ht
  obtain ⟨V, rfl⟩ : ∃ V, B.HPlace.push s V = W := ⟨_, B.HPlace.push_inv s W⟩
  rw [B.HDiv.push_apply, ← map_zpow₀, B.HPlace.push_eq_iff, map_zpow₀, map_zpow₀,
    RingEquiv.symm_apply_apply]
  exact h V _ (B.IsUnif.of_push s V ht)

end G
end PadicSections

end
