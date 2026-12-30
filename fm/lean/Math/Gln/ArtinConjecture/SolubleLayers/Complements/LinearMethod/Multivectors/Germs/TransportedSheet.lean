import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Multivectors.Germ.ChartToSheet
import Gln.ArtinConjecture.SolubleLayers.Complements.LinearMethod.Multivectors.Germs.CentralCharacter
import Gln.ArtinConjecture.SolubleLayers.Complements.LinearMethod.Multivectors.Germs.SheetOnJet
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 200000
namespace ArtinSoluble.L.Multivectors.Germ
open Filter IsLocalRing
open Fam hiding Generic decompositionEmbedding₂
section
variable {p : ℕ} [Fact p.Prime] {B : Base p} [IsIso B] {W : Basic} {L : LimitField p} [B.Over L.toSubgroup] {T T' Λ Λ' R A : Type}
  [CommRing Λ] [IsLocalRing Λ] [IsDomain Λ] [CommRing T] [IsLocalRing T] [IsNoetherianRing T] [PComplete p T] [IsAdicComplete (maximalIdeal T) T]
  [CommRing Λ'] [IsLocalRing Λ'] [IsNoetherianRing Λ'] [PComplete p Λ']
  [NormedCommRing A] [NormedAlgebra (PadicAlgCl p) A] [NormOneClass A] [IsUltrametricDist A] [CompleteSpace A] [NormedAlgebra (Ultra ℂ_[p]) A]
  [FiniteDimensional (Ultra ℂ_[p]) A] [IsLocalRing A] [NormedAlgebra ℂ_[p] A] [IsScalarTower ℂ_[p] (Ultra ℂ_[p]) A]
  [NormedAlgebra (PadicAlgCl p) (Ultra ℂ_[p])] [IsScalarTower (PadicAlgCl p) ℂ_[p] (Ultra ℂ_[p])] [IsScalarTower (PadicAlgCl p) (Ultra ℂ_[p]) A]
  [NormedCommRing R] [NormedAlgebra (PadicAlgCl p) R] [NormedAlgebra ℂ_[p] R] [IsScalarTower (PadicAlgCl p) ℂ_[p] R]
  [NormOneClass R] [IsUltrametricDist R] [CompleteSpace R] [FiniteDimensional ℂ_[p] R] [IsLocalRing R] [Algebra R A] [IsScalarTower ℂ_[p] R A]
  [Module.Free R A]

theorem IsSheet.moved [CommRing T'] [IsLocalRing T'] {X : Z.Family B.toZ L Λ} {P} {ι : Λ →+* A} {α : B.PrimesAboveP L → Fin W.N → Rˣ} (h : IsSheet W X P ι α)
    (𝔰 : Source B) (hW : 0 < W.κ) {Y : Z.Family B.toZ L T} {Y' : Z.Family B.toZ L T'} {e c} (mv : Tr.Moved Y Y' e) (pol : Y'.Polarised c)
    (lims : ∀ x ∈ Y'.pts, ∃ y : Pt p T', y.x = x ∧ IsLim B W L (Y'.π x) Y'.S₀ y.C)
    (hY : HasLims B W Y) (hΘ : ∀ S [Fact (IsLevel L.toSubgroup S)], Y.S₀ ⊆ S → (𝔰.values W).HasΘ hY.forms 1 S) {q : T' →+* Λ} (fin : q.Finite)
    (ov : ∀ x ∈ P, x.comp q ∈ Y'.pts ∧ ∀ᶠ m in NatHyperfilter, (X.π x m).IsConj 1 (Y'.π (x.comp q) m))
    (f : T →+* Λ') [IsLocalHom f] {κ : Λ' →+* A} (point : IsPoint κ) (inj : Function.Injective κ) (comp : ∀ t, ι.comp q (e t) = κ (f t))
    (generic : ∀ v : B.PrimesAboveP L, Generic fun i => Par.unr v.K (α v i)) :
    ∃ 𝔏 η, Nonempty (OnJet (Ultra ℂ_[p]) (𝔰.values W) 𝔏 hY.forms f κ η) ∧ ∀ v i u, (η v i u).1 = algebraMap R A (Par.unr _ (α v i) u).1 := by
  obtain ⟨c', hc⟩ := L.exists_ofSeq c
  refine h.exists_onJet 𝔰 hW hY hΘ (fun g m => ?_) (fun x ⟨m, _, _, l⟩ => al_cen_sq_eq_one pol.conj_mem l hc (mv.π x ▸ pol.forms c' hc _ ((mv.pts x).1 m)))
    (fin.comp e.finite) (fun x m => ?_) f point inj (RingHom.ext comp) generic
  · refine ((RingHom.sub_mem_ker_iff (PadicInt.toZModPow 1)).1 ?_).trans (map_one _)
    rw [PadicInt.ker_toZModPow, Ideal.mem_span_singleton, pow_one]; exact pol.mu g m
  obtain ⟨m, cj⟩ := ov x m
  obtain ⟨y, ey, l⟩ := lims _ m
  have : IsLocalHom e.toRingHom := ⟨fun a => IsUnit.of_map e a⟩
  have c : (x.comp (q.comp e.toRingHom)).comp e.symm.toRingHom = x.comp q := RingHom.ext (by simp)
  exact ⟨⟨by rwa [mv.pts, c], ⟨y.C, y.f.comp e.toRingHom⟩, congrArg (·.comp e.toRingHom) ey, by rwa [mv.π, c, mv.level]⟩, by rwa [mv.π, c]⟩
end

end ArtinSoluble.L.Multivectors.Germ
