import Gln.ArtinConjecture.SolubleLayers.LinearMethod.LeadingForms.GoodPrimes
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.GaloisRepresentations.Systems.KuriharaFormsDefs
noncomputable section
namespace ArtinSoluble.L.Rep
open Lines Polynomial
open Fix (Lev 𝔸 univ chi)
open Lead (tori)
variable {p : ℕ} [Fact p.Prime] {D : Setting p} {Λ R ι : Type} [CommRing Λ] [CA.IsCNL Λ] [PComplete p Λ] [CommRing R]
  [Fintype ι] [DecidableEq ι] {S : Lev D.K} (θ : Sys D Λ) {x : 𝔸 D.B Λ S →+* R} {Q : ι → Marked p} {d : Finset ι → R} {w : Place p}

theorem univ_inK_eq_u (g) : (univ D.B Λ S (inK D.K g)).1 = (tori D.K).u D.B Λ S g := by
  have : cl D.K S.S g = toCl _ S.S (inK D.K.toSubgroup g) := by by_cases h : g ∈ D.K.toSubgroup <;> simp only [cl, inK, h] <;> simp
  rw [Lead.Groups.u, Lead.Groups.cls, this]; rfl

namespace Sys

def toLead : Lead.Sys (tori D.K) D.B Λ :=
  ⟨θ.Θ, fun w => (θ.H w).comp (C (D.branch Λ θ.b (inK D.K.toSubgroup (Classical.epsilon (w.IsFrob D.K))) : Λ) * X),
    {w | w ∉ pPlaces p → D.Good w ∧ w.IsDeep D.K}⟩

theorem toLead_H {φ} (h : w.IsFrob D.K φ) : θ.toLead.H w = (θ.H w).comp (C (D.branch Λ θ.b ⟨φ, h.1⟩ : Λ) * X) := by
  have k := Classical.epsilon_spec (w.exists_isFrob D.K)
  rw [← Lead.branch_frob Λ θ.b (φ := ⟨φ, h.1⟩) (ψ := ⟨_, k.1⟩) (one_mem _) h (by rwa [one_smul]), ← inK_of_mem]; rfl

theorem toLead_Ω (h : D.IsGoodModulus S.S) {T : Lev D.K} (k : S.S ⊆ T.S) : T.S ⊆ θ.toLead.Ω ↔ D.IsGoodModulus T.S :=
  ⟨fun o => ⟨⟨T.level, h.R_subset.trans k⟩, fun _ m n => (o m n).1, fun _ m n => (o m n).2⟩, fun g w m n => ⟨g.good w m n, g.deep w m n⟩⟩

theorem toLead_eul {Z} (h : IsPrimeSet D.K.toSubgroup Z) : (tori D.K).eul D.B θ.toLead.H S Z = θ.eul S Z :=
  (MonoidHom.map_finprod_mem _ ((tori D.K).ι D.B Λ S).toMonoidHom (System.finite_out h)).trans <| finprod_mem_congr rfl fun v _ =>
    (Lead.Groups.ι_euler _ _).trans (by rw [← univ_inK_eq_u]; rfl)

theorem toLead_norm (h : D.IsGoodModulus S.S) : θ.toLead.Norm S := by
  refine ⟨fun w n g hg => ?_, fun T U l k o w n e φ hφ => ?_⟩
  · obtain ⟨φ, f⟩ := w.exists_isFrob D.K
    rw [θ.toLead_H f, θ.toLead_H (f.smul hg), θ.H_smul w (n <| Set.union_subset S.level.pPlaces_subset h.R_subset ·) g hg,
      Lead.branch_frob Λ θ.b (φ := ⟨φ, f.1⟩) (ψ := ⟨_, (f.smul hg).1⟩) hg f (f.smul hg)]
  · rw [θ.toLead_H hφ, ← univ_inK_eq_u, inK_of_mem hφ.1]
    exact θ.normRel.lower_eq T U l ((θ.toLead_Ω h k).1 (l.trans o)) ((θ.toLead_Ω h (k.trans l)).1 o) w n e ⟨φ, hφ.1⟩ hφ

theorem toLead_isEul (h : D.IsGoodModulus S.S) : Lead.IsEul S D.B θ.toLead.H :=
  ⟨D.p_ne_two, D.K_complex, (θ.toLead_norm h).smul, fun w m => by
    obtain ⟨a, b⟩ := Lead.good_of_gen m.1 (m.2 <| S.level.pPlaces_subset ·)
    simpa only [toLead, comp_C_mul_X_coeff, pow_zero, mul_one] using θ.normRel.coeff_zero w (m.2 <| h.R_subset ·) a b⟩

theorem isKur_iff_lead (h : D.IsGoodModulus S.S) : θ.IsKurihara₂ x Q d ↔ ∀ (T : Lev D.K) (k : (Lead.plus S Q).S ⊆ T.S), T.S ⊆ θ.toLead.Ω →
    Expansion.HasExpansion (RingHom.comp x ((tori D.K).lower D.B Λ (Lead.le_plus.trans k))) (θ.toLead.Θ T) (fun i => (tori D.K).u D.B Λ T (Q i).τ - 1)
      (fun i => 1 - (tori D.K).u D.B Λ T (Q i).φ) fun J => x ((tori D.K).eul D.B θ.toLead.H S (T.S \ (Lead.plus S Q).S)) * d J := by
  simp only [← univ_inK_eq_u, θ.toLead_eul (Lead.ps _ (Lead.plus S Q))]
  exact ⟨fun a T k o => a T _ ((θ.toLead_Ω h (Lead.le_plus.trans k)).1 o) fun i => k (Lead.mem_plus i),
    fun a T k g m => a T (Lead.plus_le k m) ((θ.toLead_Ω h k).2 g)⟩

end Sys
end ArtinSoluble.L.Rep
