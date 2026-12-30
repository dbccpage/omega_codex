import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.AsaiLifts.TensorInduction
import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.AsaiLifts.AsaiLift
import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.ArchimedeanParameters.Steps

open NumberField Filter RamanujanSelberg Matrix
open QuaternionForms (WeilGroup)
open SemidirectProduct (inl inr)
open Function (minimalPeriod)
open scoped Classical

noncomputable section
namespace GeneralLinearForms.Twisted
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.LanglandsGroupStatements GeneralLinearForms.Local
open GeneralLinearForms.ExactTransfers (HasIsobaricInfinitesimalCharacter₂)
open ComplexEmbedding InfinitePlace

namespace Signs
variable {K E : Type} [Field K] [NumberField K] [Field E] [NumberField E] [Algebra K E]

theorem period (v : InfinitePlace E) : minimalPeriod conjugate v.embedding = v.mult := by
  unfold mult
  split_ifs with h
  · exact Function.minimalPeriod_eq_one_iff_isFixedPt.2 (ComplexEmbedding.isReal_iff.1 (InfinitePlace.isReal_iff.1 h))
  · exact Function.minimalPeriod_eq_prime (star_star _) fun e => h (InfinitePlace.isReal_iff.2 (ComplexEmbedding.isReal_iff.2 e))

theorem reps {τ : K →+* ℂ} (hτ : IsReal τ) : Reps conjugate {t : E →+* ℂ | t.comp (algebraMap K E) = τ}
    ((Finset.univ.filter fun u : InfinitePlace E => u.embedding.comp (algebraMap K E) = τ).image embedding) := by
  refine ⟨fun t ht => ?_, fun t ht => ⟨(mk t).embedding, ⟨Finset.mem_image_of_mem _ (Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩), ?_⟩, fun y ⟨hy, k, e⟩ => ?_⟩⟩
  · obtain ⟨u, hu, rfl⟩ := Finset.mem_image.1 ht
    exact (Finset.mem_filter.1 hu).2
  · obtain e | e := embedding_mk_eq t
    · rwa [e]
    · rw [e, conjugate_comp, show t.comp (algebraMap K E) = τ from ht, ComplexEmbedding.isReal_iff.1 hτ]
  · obtain e | e := embedding_mk_eq t
    · exact ⟨0, e⟩
    · exact ⟨1, by rw [e]; exact star_star _⟩
  · obtain ⟨u, -, rfl⟩ := Finset.mem_image.1 hy
    have : ∀ k, mk (conjugate^[k] u.embedding) = u := fun k => by
      induction k with
      | zero => exact mk_embedding u
      | succ k ih => rw [Function.iterate_succ_apply', mk_conjugate_eq, ih]
    rw [← e, this]

theorem ac_outer {w : RealWeilGroup} (h : Outer w) : ac w = starRingEnd ℂ := ite_eq_left h
end Signs
open Signs
open scoped AsaiTensorInduction

theorem s_signs_of (wr : WreathRulesAndCycleRepresentatives) (tn : Ten) (cyc : St_cyc) : St_signs := fun un R A fu fi => by
  refine ⟨fun K E _ _ _ _ _ f δ h => ?_, fun K E _ _ _ _ _ c d hc f δ s h hs => ?_⟩
  · obtain ⟨N, _, _, _, _, m, r, Y, γ, ex, co, hr, sl, it⟩ := AsaiTensorInduction.pack wr tn cyc R fu K E h
    refine ⟨Y, γ, it, fun τ w hτ hw => ?_⟩
    obtain ⟨u, rfl, hu⟩ := ex _ τ
    obtain ⟨g, e⟩ := fi K N (AsaiTensorInduction.dat K N h) m r Y γ co it.1 sl u w
    obtain ⟨G, v⟩ := g fun _ => hτ
    refine (e G v).trans ((hr.carry G conjugate _ (AsaiTensorInduction.comp_inj u) _ hu (fun x => RingHom.ext fun y => (v.1 (x y)).trans (by rw [ac_outer hw]; rfl)) _ (reps hτ)
      (fun t k => A t δ (w ^ k)) (v.2 ())).trans ?_)
    rw [Finset.prod_image fun a _ b _ e => by rw [← mk_embedding a, e, mk_embedding]]
    simp only [period]
  · obtain ⟨_, -, all⟩ := AsaiLift.two d hc
    obtain ⟨m, r, Y, γ, co, t, sl, ia⟩ := AsaiLift.pack tn un R fu K E c d hc h hs
    refine ⟨Y, γ, ia, fun τ w hτ hw => ?_⟩
    obtain ⟨g, e⟩ := fi K E (AsaiLift.dat K h) m r Y γ co ia.1 sl τ w
    obtain ⟨G, v⟩ := g fun _ => hτ
    refine (e G v).trans ((AsaiLift.val hc all t G (P := IsReal τ) ?_ (fun x k => A (τ.comp (x : E →+* E)) δ (w ^ k)) (v.2 ())).trans (by simp only [pow_one]; rfl))
    rw [ComplexEmbedding.isReal_iff, RingHom.ext_iff, AlgEquiv.ext_iff]
    exact forall_congr' fun y => (Eq.congr_left ((v.1 y).trans (by rw [ac_outer hw]; rfl)).symm).trans τ.injective.eq_iff

end GeneralLinearForms.Twisted
