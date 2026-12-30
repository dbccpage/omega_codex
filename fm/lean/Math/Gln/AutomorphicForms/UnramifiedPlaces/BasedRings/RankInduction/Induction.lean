import Gln.AutomorphicForms.UnramifiedPlaces.BasedRings.RankInduction.Variables
set_option autoImplicit false
open Filter Multiset
open scoped Classical
noncomputable section
namespace UnramifiedPlaces.BasedRingRigidity.A
theorem count_firstSlice {n : ℕ} (k : ℤ) (l : Z n) (f : Multiset (Z (n + 1))) : count l (co k f) = count (Fin.cons k l) f :=
  ext1 (F := (countAddMonoidHom l).comp (co k)) (G := countAddMonoidHom (Fin.cons k l)) f fun μ _ => by
    obtain ⟨⟨a, b⟩, rfl⟩ := (Fin.consEquiv fun _ => ℤ).surjective μ
    by_cases h : a = k
    · simp [co_s, Fin.consEquiv, h, count_singleton]
    · simp [co_s, Fin.consEquiv, h, Ne.symm h]
theorem top_cons {n : ℕ} {k : ℤ} {l : Z n} {f : Multiset (Z (n + 1))} (h : Top (co k f) l) (hf : ∀ μ ∈ f, μ 0 ≤ k) : Top f (Fin.cons k l) := by
  refine ⟨count_firstSlice k l f ▸ h.1, fun μ hμ => ?_⟩
  rcases (hf μ hμ).lt_or_eq with p | p
  · exact le_of_lt ⟨0, by simp, p⟩
  · rcases (h.2 (Fin.tail μ) ((mem_addMonoidHom_multiset_iff _ _ _).2 ⟨μ, hμ, by simp [co_s, p]⟩)).lt_or_eq with ⟨i, q, q'⟩ | q
    · exact le_of_lt ⟨i.succ, fun j => Fin.cases (fun _ => p) (fun j hj => q j (Fin.succ_lt_succ_iff.1 hj)) j, q'⟩
    · rw [← toLex.injective q, ← p, Fin.cons_self_tail]
theorem deep_s {n : ℕ} {p : Z (n + 1) → Prop} : (∀ᶠ l in deep (n + 1), p l) ↔ ∀ᶠ l in deep n, ∀ᶠ k in atTop, p (Fin.cons k l) := Iff.rfl
theorem tha : ∀ (n : ℕ) (L : Lat n), ∃ io, L.IsLatticeIndexing io := by
  intro n
  induction n with
  | zero =>
    intro L
    have z (v) (h : L.Φ v = 0) : v = 0 := card_eq_zero.1 (by simpa [h] using card_le_h L.Φ L.ne v)
    have hx := z _ (L.Φx.trans (by simp [pw]))
    have hy := z _ (L.Φy.trans (by simp [pw]))
    refine ⟨fun _ => L.o, .of_forall fun l => ⟨fun e => by simp [hx, hy], ?_, by simp [hx]⟩⟩
    rw [L.Φo, Subsingleton.elim l 0]
    exact ⟨by simp, by simp⟩
  | succ n ih =>
    intro L
    obtain ⟨S⟩ := step L
    obtain ⟨x, h1, hx, h2⟩ := S.x1
    have hy : S.R.Φ S.w = pw n (-1) := by rw [Step.w, S.Φπ _ _ (L.lx S.lev).2, L.Φy, (firstSlice_pw _ (by simp)).1]
    have h3 := full S.R hy h1 (S.t1 hx)
    have h4 := S.s1 hx (h2.mono fun k h => by rwa [h3, add_left_inj] at h)
    obtain ⟨io, hio⟩ := ih ⟨S.R, x, S.w, h3, hy, S.t1 hx, fun s => by
      by_contra hc
      rw [not_or, not_exists] at hc
      exact hc.1 (h4 s fun f hf => not_lt.1 fun h => hc.2 f ⟨hf, h⟩).1⟩
    have hio : ∀ᶠ l in deep n, S.R.MultisetPairCondition x S.w (io l) ∧ Top (S.R.Φ {io l}) l ∧ S.R.m x {io l} = ∑ i, {io (l + Pi.single i 1)} := hio
    refine ⟨fun l => S.σ (l 0) (io (Fin.tail l)), deep_s.2 (hio.mono fun l hl => ?_)⟩
    obtain ⟨p, q, r'⟩ := hl
    filter_upwards [(h4 _ fun f _ => (p f).ge).2, S.Φσ (io l)] with k h5 h6
    refine ⟨h5.1, top_cons (h6.1 ▸ q) h6.2, h5.2.trans ?_⟩
    have e0 : Fin.tail (Fin.cons k l + Pi.single 0 1 : Z (n + 1)) = l := by ext j; simp [Fin.tail]
    have e (i : Fin n) : Fin.tail (Fin.cons k l + Pi.single i.succ 1 : Z (n + 1)) = l + Pi.single i 1 := by ext j; simp [Fin.tail, Pi.single_apply]
    rw [r', Fin.sum_univ_succ, e0, ← coe_mapAddMonoidHom, _root_.map_sum]
    simp [e]
end UnramifiedPlaces.BasedRingRigidity.A
