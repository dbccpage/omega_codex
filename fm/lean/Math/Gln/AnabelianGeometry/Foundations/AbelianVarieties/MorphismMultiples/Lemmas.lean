import Mathlib
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.MorphismMultiples.IntegerMultiples
import Gln.AnabelianGeometry.Foundations.Statements.CurvesAndJacobians.Part05

noncomputable section
open Classical
namespace PadicSections.G.Mv
open PadicSections.G.ThetaVarieties
namespace Lemmas₃

theorem cl0_holds : ImageOfBaseFieldClosed := by
  intro p k Ω _ _ _ hU
  have hk : IsAlgClosed k := hU.2.1.isAlgClosed
  refine ⟨IsAlgClosed.of_ringEquiv k _ (AlgEquiv.ofInjectiveField (IsScalarTower.toAlgHom k k Ω)).toRingEquiv, ?_⟩
  have : Algebra.IsAlgebraic k (k0 k k Ω) := ⟨fun x => by
    obtain ⟨c, hc⟩ := (AlgHom.mem_fieldRange).1 x.2
    have e : x = algebraMap k (k0 k k Ω) c := Subtype.ext hc.symm
    rw [e]; exact isAlgebraic_algebraMap c⟩
  rw [trdeg_eq_zero]; exact Cardinal.aleph0_pos

theorem kcN_of_kt (hKta : Kta) (hKtb : Ktb) (hKtd : Ktd) (hKtf : Ktf) (hKtj : Ktj) : KcN := by
  intro p K k Ω _ _ _ _ _ _ _ hp hU C hC h T hT π hπ Φ d η i hJd hAJ n a
  have hMor : ∀ m : ℤ, Mor k C T (fun V => m • π V) := fun m => morphismIntegerMultiples_holds p K k Ω hp hU C h T hT π hπ m
  have step : ∀ m : ℕ, ∃ e c, Kvc C T (fun V => (m : ℤ) • π V) a (-(m • (i a : C.Dv))) e c := by
    intro m
    induction m with
    | zero =>
      obtain ⟨e, c, hc⟩ := hKtf p K k Ω hp hU C hC h T hT _ (hMor 0) a (Or.inr ⟨0, fun V => by simp⟩)
      exact ⟨e, c, by simpa using hc⟩
    | succ m ih =>
      obtain ⟨e, c, hc⟩ := ih
      obtain ⟨e', c', hc'⟩ := hKtj p K k Ω hp hU C hC h T hT π hπ Φ d η i hJd hAJ a
      obtain ⟨e'', c'', h'', -⟩ := hKtd p K k Ω hp hU C hC h T hT _ (hMor m) π hπ a _ _ e e' c c' hc hc'
      have hf : ((fun V => (m : ℤ) • π V) + π) = fun V => ((m + 1 : ℕ) : ℤ) • π V := by
        funext V; simp [add_smul]
      have hD : -(m • (i a : C.Dv)) + -(i a : C.Dv) = -((m + 1) • (i a : C.Dv)) := by
        rw [succ_nsmul]; abel
      rw [hf, hD] at h''
      exact ⟨e'', c'', h''⟩
  obtain ⟨e₁, c₁, h₁⟩ := step n
  obtain ⟨D', -, e', hKv', -⟩ := hKta p K k Ω hp hU C hC h T hT _ (hMor (-(n : ℤ))) a
  obtain ⟨c', hc'⟩ := hKv'
  obtain ⟨e'', c'', h'', -⟩ := hKtd p K k Ω hp hU C hC h T hT _ (hMor n) _ (hMor (-(n : ℤ))) a _ _
    e₁ e' c₁ c' h₁ hc'
  have hf : ((fun V => ((n : ℕ) : ℤ) • π V) + fun V => (-(n : ℤ)) • π V) = fun V => (0 : ℤ) • π V := by
    funext V; simp
  rw [hf] at h''
  have hK0 : HasThetaPullbackDatum C T (fun V => (0 : ℤ) • π V) a (-(n • (i a : C.Dv)) + D') := ⟨e'', c'', h''⟩
  have hb0 := (hKtb p K k Ω hp hU C hC h T hT _ (hMor 0) a _ hK0).2 0
  have hf0 : HasThetaPullbackDatum C T (fun V => (0 : ℤ) • π V) a 0 :=
    hKtf p K k Ω hp hU C hC h T hT _ (hMor 0) a (Or.inr ⟨0, fun V => by simp⟩)
  have hP : -(n • (i a : C.Dv)) + D' - 0 ∈ B.Prin Ω C.F := hb0.1 hf0
  have hN := (hKtb p K k Ω hp hU C hC h T hT _ (hMor (-(n : ℤ))) a D' ⟨e', c', hc'⟩).2 (n • (i a : C.Dv))
  refine hN.2 ?_
  have e3 : D' - n • (i a : C.Dv) = -(n • (i a : C.Dv)) + D' - 0 := by abel
  rw [e3]; exact hP

end Lemmas₃
end PadicSections.G.Mv
