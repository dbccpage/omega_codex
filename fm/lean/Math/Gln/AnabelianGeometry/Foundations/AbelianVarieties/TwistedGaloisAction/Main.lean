import Mathlib
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.TwistedGaloisAction.Orbit
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.TwistedGaloisAction.DoublingIndex

namespace PadicSections.G.TwistedGaloisActionMain

open PadicSections.G.ThetaVarieties PadicSections.G.ZarhinThetaJacobians PadicSections.G.Multiplier₂ PadicSections.G.QuotientAction₃ PadicSections.G.EigenvectorActionTransitive PadicSections.G.ActionOrbit PadicSections.G.Lemmas₅

theorem c3_of (hC0 : C0) (hS1 : S1) (hS2 : S2) (hS4 : S4) (hCn : ThetaFunctionFifthStatement) (hDv : Dv)
    (hC1 : PadicSections.G.Statements₈.C1) (hC2 : PadicSections.G.Statements₈.C2) : PadicSections.G.Statements₈.C3 := by
  intro p K k Ω _ _ _ _ _ _ _ hp hU h T hT l m W β f hl hlp hm hSy hMi
  have hν := two_le_pow hl hm
  have hpν : ¬ p ∣ l ^ (2 * m) := not_dvd_pow hp hl hlp _
  have hWT : W ≤ T.TorsionPreimageSubgroup (l ^ (2 * m)) := fun A hA => ((hMi.1 A).1 hA).1
  have hΛW : T.Λ ≤ W := by
    intro y hy
    rw [hMi.1 y]
    refine ⟨T.Λ.nsmul_mem hy _, fun B hB => ?_⟩
    exact ((hS2 p K k Ω hp hU h T hT _ hpν).2.1 B y (hWT hB) hy).2
  have fin : ∀ σ : Ω ≃ₐ[K] Ω, Sim (act hT (l ^ (2 * m)) σ f) f → ∀ Q : T.M → Ωˣ,
      (∀ X, T.ϑ (σ • X) = (Q X : Ω) * σ (T.ϑ X)) → IsQuadraticUnitsFunction Q →
      Sim (T := T) (fun X => (Q X : Ω) ^ (l ^ (2 * m)) * σ (f X)) fun X => f (σ • X) := by
    intro σ hs Q hϑ hQ
    have e := eq_thetaGaloisMultiplier hp hT σ hQ hϑ
    subst e
    have h2 := sim_comp hs (DistribSMul.toAddMonoidHom T.M σ)
    simp only [DistribSMul.toAddMonoidHom_apply, act_at] at h2
    exact h2
  by_cases hl2 : l = 2
  · subst hl2
    have hp2 : ¬ p ∣ 2 := fun hd => hlp ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).1 hd).symm
    let _ : MulAction (Ω ≃ₐ[K] Ω) (Quotient (sset T)) := twistedClassMulAction hp hT (2 ^ (2 * m))
    set x : Quotient (sset T) := Quotient.mk (sset T) f with hx
    set S := W.comap (PadicSections.G.DoublingCount.dbl T.M) with hS
    have hr : T.Λ.relIndex W ≠ 0 := by
      have t := AddSubgroup.relIndex_mul_relIndex T.Λ W _ hΛW hWT
      have hfin : Finite (T.TorsionQuotient (2 ^ (2 * m))) := (hDv p K k Ω hp hU h T hT _ hpν).2.1
      have hc : T.Λ.relIndex (T.TorsionPreimageSubgroup (2 ^ (2 * m))) ≠ 0 := Nat.card_pos.ne'
      rw [← t] at hc
      exact left_ne_zero_of_mul hc
    have e2 : T.Λ.comap (PadicSections.G.DoublingCount.dbl T.M) = T.TorsionPreimageSubgroup 2 := by ext A; rfl
    have hJ2 : T.Λ.relIndex (T.Λ.comap (PadicSections.G.DoublingCount.dbl T.M)) = 4 ^ h := by
      rw [e2]
      have := hCn p K k Ω hp hU h T hT 2 hp2
      rw [show (4 : ℕ) ^ h = 2 ^ (2 * h) by rw [pow_mul]; norm_num]
      exact this
    obtain ⟨hle, hne⟩ := PadicSections.G.DoublingCount.cnt T.Λ W hΛW hr
    rw [hJ2] at hle hne
    have hSW : W.relIndex S ≠ 0 := hne (by positivity)
    have hSfin : Finite (S ⧸ W.addSubgroupOf S) := AddSubgroup.index_ne_zero_iff_finite.1 hSW
    let gS : S → Quotient (sset T) := fun s => Quotient.mk (sset T) (fun X => f (X + s))
    have hsub : ∀ y ∈ MulAction.orbit (Ω ≃ₐ[K] Ω) x, ∃ s : S, gS s = y := by
      rintro y ⟨σ, rfl⟩
      obtain ⟨t, h2t, -, hst⟩ := orb hC0 hS1 hS4 hC2 hp hU hT hl hlp hm hSy hMi σ
      refine ⟨⟨t, by rw [hS, AddSubgroup.mem_comap, PadicSections.G.DoublingCount.dbl_apply]; exact h2t⟩, ?_⟩
      exact (Quotient.sound hst).symm
    let φ : MulAction.orbit (Ω ≃ₐ[K] Ω) x → S ⧸ W.addSubgroupOf S :=
      fun y => (QuotientAddGroup.mk (Classical.choose (hsub y.1 y.2)) : S ⧸ W.addSubgroupOf S)
    have hφ : Function.Injective φ := by
      intro y z hyz
      have hy := Classical.choose_spec (hsub y.1 y.2)
      have hz := Classical.choose_spec (hsub z.1 z.2)
      set sy := Classical.choose (hsub y.1 y.2)
      set sz := Classical.choose (hsub z.1 z.2)
      have hm' : -sy + sz ∈ W.addSubgroupOf S := QuotientAddGroup.eq.1 hyz
      rw [AddSubgroup.mem_addSubgroupOf] at hm'
      have s1 := (hC1 p K k Ω hp hU h T hT 2 m W β f hl hlp hm hSy hMi _).2 hm'
      have s2 := sim_add s1 (sy : T.M)
      have e3 : (fun X => f (X + sy + ((-sy + sz : S) : T.M))) = fun X => f (X + sz) := by
        funext X; congr 1; push_cast; abel
      rw [e3] at s2
      apply Subtype.ext
      rw [← hy, ← hz]
      exact Quotient.sound s2
    have : Finite (MulAction.orbit (Ω ≃ₐ[K] Ω) x) := Finite.of_injective φ hφ
    have hcard : (MulAction.orbit (Ω ≃ₐ[K] Ω) x).ncard ≤ W.relIndex S := by
      rw [← Nat.card_coe_set_eq]
      exact Nat.card_le_card_of_injective φ hφ
    refine ⟨MulAction.stabilizer (Ω ≃ₐ[K] Ω) x, ?_, ?_, ?_⟩
    · rw [MulAction.index_stabilizer]
      exact (Set.ncard_pos (Set.toFinite _)).2 ⟨x, MulAction.mem_orbit_self x⟩ |>.ne'
    · rw [MulAction.index_stabilizer]; exact hcard.trans hle
    · intro σ hσ
      refine fin σ ?_
      have e4 : σ • x = x := hσ
      exact Quotient.exact e4
  · have hodd : Odd l := hl.eq_two_or_odd'.resolve_left hl2
    obtain ⟨j, hj⟩ : Odd (l * l ^ (2 * m)) := hodd.mul (hodd.pow)
    refine ⟨⊤, by simp, by simp [Nat.one_le_pow], fun σ _ => fin σ ?_⟩
    obtain ⟨t, h2t, htn, hst⟩ := orb hC0 hS1 hS4 hC2 hp hU hT hl hlp hm hSy hMi σ
    have e5 : (l * l ^ (2 * m)) • t = j • (2 • t) + t := by
      rw [smul_smul, hj, add_smul, one_smul, mul_comm]
    have htW : t ∈ W := by
      have : t = (l * l ^ (2 * m)) • t - j • (2 • t) := by rw [e5]; abel
      rw [this]
      exact W.sub_mem (hΛW htn) (W.nsmul_mem h2t j)
    exact sim_trans hst (sim_symm ((hC1 p K k Ω hp hU h T hT l m W β f hl hlp hm hSy hMi t).2 htW))

end PadicSections.G.TwistedGaloisActionMain
