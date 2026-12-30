import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CuspidalExtensions.Statements.Shuffles
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CuspidalExtensions.CuspAutomorphisms.ScaledTestFunction

noncomputable section
namespace ProPGrothendieck.CuspidalExtension
open Multiplicative ProPGrothendieck.MeasureValuedCocycles Classical

theorem obstructionMeasure_key (hCI : NoInvariantFunctional) {p : ℕ} [Fact p.Prime] {g n : ℕ} {F : Type} [Group F] [TopologicalSpace F] [Pf F] (S : ProPSurfaceGroup p g n F) (h : 2 < 2 * g + n)
    {i j k : ℕ} {m : TestFunctionFunctional p (Fin j → F)} (hm : M0 m) (L : ((Fin i → F) → ZMod (p ^ k)) →+ ((Fin j → F) → ZMod (p ^ k)))
    (l1 : ∀ φ, IsLocallyConstant φ → IsLocallyConstant (L φ)) (l2 : ∀ φ (x : F) t, L (fun s => φ (MulAut.conj x ∘ s)) t = L φ (MulAut.conj x ∘ t))
    (l3 : ∀ r, ∃ r', L (fun _ => r) = fun _ => r')
    (ho : ∀ x : F, ∃ o : TestFunctionFunctional p (Fin j → F), (∀ (φ : LocallyConstant _ _) ψ, (∀ t, ψ t = L φ t) → o k ψ = 0) ∧ Bd 1 (MulAut.conj x ∘ ·) o m)
    (φ : LocallyConstant _ _) (ψ : LocallyConstant _ _) (hψ : ∀ t, ψ t = L φ t) : m k ψ = 0 := by
  let a : LocallyConstant (Fin i → F) (ZMod (p ^ k)) →+ ZMod (p ^ k) := AddMonoidHom.mk' (fun φ => m k ⟨L φ, l1 _ φ.2⟩) fun φ ψ => by
    rw [← hm.1.1]; congr 1; ext t; exact congrFun (L.map_add φ ψ) t
  have := hCI p g n F S i k a h (fun x φ ψ e => by
    obtain ⟨o, h1, h2⟩ := ho x
    have := h2 k ⟨L φ, l1 _ φ.2⟩ ⟨L ψ, l1 _ ψ.2⟩ fun t => by
      rw [map_one, one_mul]; exact (congrFun (congrArg L (funext e)) t).trans (l2 _ _ _)
    rw [h1 φ _ fun _ => rfl] at this
    exact (sub_eq_zero.1 this.symm).symm) (φ - .const _ (φ 1)) (sub_self (φ 1))
  obtain ⟨r, hr⟩ := l3 (φ 1)
  rw [map_sub, show a (.const _ (φ 1)) = 0 from (congrArg (m k) (LocallyConstant.ext (congrFun hr))).trans (hm.2 k r), sub_zero] at this
  exact (congrArg (m k) (LocallyConstant.ext hψ)).trans this

theorem surfaceGroupFunctionalLemma_of : NoInvariantFunctional → SurfaceGroupFunctionalLemma := by
  intro hCI p _ g n F _ _ _ S j m h hm ho
  refine ⟨hm, fun a a1 a2 k φ ψ e => ?_, fun k φ ψ e1 e2 => ?_⟩
  · refine obstructionMeasure_key hCI S h hm (AddMonoidHom.mk' (fun φ t => ∑ π ∈ BlockShuffles j a, φ (t ∘ π)) fun φ ψ => funext fun t => Finset.sum_add_distrib)
      (fun φ hφ => ?_) (fun _ _ _ => rfl) (fun r => ⟨_, rfl⟩) (fun x => ?_) φ ψ e
    · exact (IsLocallyConstant.iff_continuous _).2 (continuous_finsetSum _ fun π _ => hφ.continuous.comp (by fun_prop))
    · obtain ⟨o, h1, h2⟩ := ho x
      exact ⟨o, h1.2.1 a a1 a2 k, h2⟩
  · let N : (Fin (j + 1) → F) → Fin (j + 1) → F := fun s => (s 0)⁻¹ • s
    have Nc : Continuous N := by fun_prop
    have N1 : ∀ (x : F) s, N (MulAut.conj x ∘ s) = MulAut.conj x ∘ N s := fun x s => funext fun i => by simp [N, mul_assoc]
    refine obstructionMeasure_key hCI S h hm (AddMonoidHom.mk' (fun φ t => φ (N (Fin.snoc t 1)) - φ (N (Fin.cons 1 t))) fun φ ψ => funext fun t => by
      simp only [Pi.add_apply]; abel) (fun φ hφ => ?_) (fun φ x t => ?_) (fun r => ⟨_, rfl⟩) (fun x => ?_) φ ψ fun t => ?_
    · exact (hφ.comp_continuous (Nc.comp (by fun_prop))).sub (hφ.comp_continuous (Nc.comp (by fun_prop)))
    · change φ (_ ∘ _) - φ (_ ∘ _) = φ _ - φ _
      rw [← N1, ← N1, Fin.comp_snoc, Fin.comp_cons, map_one]
    · obtain ⟨o, h1, h2⟩ := ho x
      exact ⟨o, fun φ ψ e => h1.2.2 k (φ.comap ⟨N, Nc⟩) ψ (fun y t => congrArg φ (funext fun i => by simp [N, mul_assoc])) e, h2⟩
    · rw [e2]; change _ = φ (_ • _) - φ (_ • _); rw [e1, e1]
end ProPGrothendieck.CuspidalExtension
