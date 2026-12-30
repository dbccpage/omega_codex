import Gln.AutomorphicForms.GeneralLinear.Proofs.EulerProductPoles.PushforwardSeriesTerms

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Set Metric
open scoped ComplexConjugate Classical NNReal ENNReal Pointwise

noncomputable section
namespace GeneralLinearForms.Proofs₂.PolePushforward
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.DirichletAnalysis GeneralLinearForms.EulerProductPoles

theorem main : NumberFieldPlaces.St_q1 → NumberFieldPlaces.St_up → PowerSumPolePushforward := by
  intro _ hup k k' _ _ _ _ _ κ S S' γ I a hQ hO hP
  obtain ⟨-, -, hw⟩ := hup k k'
  have hf : ∀ w : Pl k', 0 < w.asIdeal.inertiaDeg (𝓞 k) := fun w => (hw w).1
  obtain ⟨g, hg, hev⟩ := hP
  refine ⟨g, hg, hev.mono fun x hx => ?_⟩
  refine hasSum_push (phi k k' hf) hx ?_
  rintro ⟨v, m⟩
  by_cases hv : v ∈ S
  · refine ⟨∅, by simp, fun b hb _ => ?_, ?_⟩
    · exact src_zero S S' hO γ x b (by rw [((phi_eq hf b v m).1 hb).1]; exact hv)
    · beta_reduce
      rw [tgt_zero S _ x (v, m) hv, Finset.sum_empty]
  · rcases hQ v hv with ⟨hk, w, w', hne, hiff, hf1, hf2⟩ | ⟨hk, w, hiff, hf2⟩
    · have hwv : w.under (𝓞 k) = v := (hiff w).2 (Or.inl rfl)
      have hwv' : w'.under (𝓞 k) = v := (hiff w').2 (Or.inr rfl)
      have hne2 : ((w, m) : PlaceExponentPair k') ≠ (w', m) := fun h => hne (congrArg Prod.fst h)
      refine ⟨{(w, m), (w', m)}, ?_, ?_, ?_⟩
      · intro b hb
        rcases Finset.mem_insert.1 hb with rfl | hb
        · rw [phi_eq]; exact ⟨hwv, by simp [hf1]⟩
        · rw [Finset.mem_singleton.1 hb, phi_eq]; exact ⟨hwv', by simp [hf2]⟩
      · rintro ⟨u, j⟩ hb hnot
        obtain ⟨h1, h2⟩ := (phi_eq hf (u, j) v m).1 hb
        dsimp only at h1 h2
        exfalso; apply hnot
        rcases (hiff u).1 h1 with rfl | rfl
        · have : (j : ℕ) = m := by simpa [hf1] using h2
          rw [PNat.eq this]; simp
        · have : (j : ℕ) = m := by simpa [hf2] using h2
          rw [PNat.eq this]; simp
      · beta_reduce
        rw [Finset.sum_pair hne2, tgt_ne S γ κ x v m hv,
          src_ne S S' hO γ x w m (hw w).2 (by rw [hwv]; exact hv),
          src_ne S S' hO γ x w' m (hw w').2 (by rw [hwv']; exact hv), hwv, hwv', hf1, hf2, hk]
        simp only [one_mul, Nat.cast_one, one_pow]
        ring
    · have hwv : w.under (𝓞 k) = v := (hiff w).2 rfl
      rcases Nat.even_or_odd (m : ℕ) with ⟨j, hj⟩ | ⟨j, hj⟩
      · have hj0 : 0 < j := by have := m.pos; omega
        obtain ⟨jp, hjp⟩ : ∃ jp : ℕ+, (jp : ℕ) = j := ⟨⟨j, hj0⟩, rfl⟩
        refine ⟨{(w, jp)}, ?_, ?_, ?_⟩
        · intro b hb
          rw [Finset.mem_singleton.1 hb, phi_eq]
          refine ⟨hwv, ?_⟩
          simp only [hf2]
          omega
        · rintro ⟨u, i⟩ hb hnot
          obtain ⟨h1, h2⟩ := (phi_eq hf (u, i) v m).1 hb
          dsimp only at h1 h2
          exfalso; apply hnot
          obtain rfl := (hiff u).1 h1
          rw [hf2] at h2
          have : (i : ℕ) = jp := by omega
          rw [Finset.mem_singleton]
          congr 1
          exact PNat.eq this
        · beta_reduce
          have hp : (-1 : ℂ) ^ (m : ℕ) = 1 := by rw [hj]; exact Even.neg_one_pow ⟨j, rfl⟩
          have hE : 2 * (jp : ℕ) = (m : ℕ) := by omega
          rw [Finset.sum_singleton, tgt_ne S γ κ x v m hv,
            src_ne S S' hO γ x w _ (hw w).2 (by rw [hwv]; exact hv), hwv, hf2, hk, hE, hp]
          push_cast
          ring
      · refine ⟨∅, by simp, ?_, ?_⟩
        · rintro ⟨u, i⟩ hb _
          obtain ⟨h1, h2⟩ := (phi_eq hf (u, i) v m).1 hb
          dsimp only at h1 h2
          obtain rfl := (hiff u).1 h1
          rw [hf2] at h2
          omega
        · beta_reduce
          rw [Finset.sum_empty, tgt_ne S γ κ x v m hv, hk, hj, Odd.neg_one_pow ⟨j, rfl⟩]
          ring

end GeneralLinearForms.Proofs₂.PolePushforward
