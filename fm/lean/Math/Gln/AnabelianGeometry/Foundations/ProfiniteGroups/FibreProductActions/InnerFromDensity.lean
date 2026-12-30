import Mathlib
import Gln.AnabelianGeometry.Foundations.ProfiniteGroups.FibreProductActions.InnerAction
import Gln.AnabelianGeometry.Foundations.ProfiniteGroups.FibreProductActions.DensityStatement

noncomputable section

open Pointwise

namespace PadicSections
namespace G
namespace Nf0SL2F

open Nf0SL2A Nf0SL2B Nf0SL2 Nf0SL2C Nf0SL2E

theorem in_of_dens (hDn : Nf0SL2D.PowerProductsDenseInFibreProduct) : Nf0SL2.MatchesDifferByInnerAutomorphism := by
  intro hW hT hT2 hCu l n hl hn G _ _ _ _ _ _ E _ _ _ _ _ _ E' _ _ _ _ _ _ π π' h1 h2 h3 h4 c c' hk
    hk' hty DD hDD G0 hG0 hG0n hDen hGen t0 ht0 t ht
  haveI : Fact l.Prime := ⟨hl⟩
  have hcl : IsClosed (π'.ker : Set E') := by
    rw [MonoidHom.coe_ker]; exact isClosed_singleton.preimage h3
  obtain ⟨ch, hdok⟩ := hT l n hn E' π'.ker hcl c' hty
  have hu := hT2 l n hn E' π'.ker hcl c' hty ch hdok
  haveI : CompactSpace π'.ker := isCompact_iff_compactSpace.mp hcl.isCompact
  have hKo : IsOpen ((G0 ⊔ krSubgroup π π' : Subgroup G) : Set G) := Subgroup.isOpen_mono le_sup_left hG0
  have hKc : IsClosed ((G0 ⊔ krSubgroup π π' : Subgroup G) : Set G) := Subgroup.isClosed_of_isOpen _ hKo
  haveI : CompactSpace (fib π π' (G0 ⊔ krSubgroup π π')) :=
    isCompact_iff_compactSpace.mp (fib_closed h1 h3 hKc).isCompact
  let Q : G × (π.ker ≃ₜ* π'.ker) × ℕ → E → E' → Prop := fun s e e' =>
    IntertwinesConjugation₂ π π' s.2.1 e e' ∧ ∃ f : π'.ker, e' * (c' ⟨0, by omega⟩ : E') * e'⁻¹ =
      (f : E') * ((c' ⟨0, by omega⟩ : E') ^ s.2.2) * (f : E')⁻¹
  have hQ : ∀ s ∈ DD, ∃ (e : E) (e' : E'), π e = s.1 ∧ π' e' = s.1 ∧ Q s e e' := by
    intro s hs
    obtain ⟨-, e, e', he, he', hcp, -, hc⟩ := hDD s hs
    exact ⟨e, e', he, he', hcp, (hc ⟨0, by omega⟩ rfl).2⟩
  have hbe : ∀ s ∈ DD, ∀ i, CarriesOntoConjugate s.2.1.toMulEquiv (GenusZeroNumberField.KernelMarkedClosure π.ker c i) (GenusZeroNumberField.KernelMarkedClosure π'.ker c' i) := by
    intro s hs i
    obtain ⟨-, e, e', -, -, -, hz, -⟩ := hDD s hs
    exact hz i
  have hb0 : ∀ s ∈ DD, ∃ f : π'.ker, s.2.1 (c ⟨0, by omega⟩) = f * c' ⟨0, by omega⟩ * f⁻¹ := by
    intro s hs
    obtain ⟨-, e, e', -, -, -, -, hc⟩ := hDD s hs
    exact (hc ⟨0, by omega⟩ rfl).1
  let be0 := t0.2.1
  let K : Subgroup G := G0 ⊔ krSubgroup π π'
  let LD : Set (fib π π' K × (π'.ker ≃ₜ* π'.ker) × ℕ) := {p | ∃ s ∈ DD, ∃ k : ℕ, 1 ≤ k ∧
    ∃ (e : E) (e' : E'), π e = s.1 ∧ π' e' = s.1 ∧ Q s e e' ∧
      (p.1 : E × E') = (e ^ k, e' ^ k) ∧ p.2.1 = be0.symm.trans s.2.1 ∧ p.2.2 = s.2.2 ^ k}
  let J : Subgroup (fib π π' K) :=
    (krSubgroup π π').comap ((π.comp (MonoidHom.fst E E')).comp (fib π π' K).subtype)
  obtain ⟨m, hm, hmG⟩ := exists_pow_mem G0 hG0 hG0n
  have hmem : ∀ (e : E) (e' : E') (g : G), π e = g → π' e' = g → ∀ k, g ^ k ∈ K →
      (e ^ k, e' ^ k) ∈ fib π π' K := by
    intro e e' g he he' k hgk
    exact ⟨by simp [he, he'], by simpa [he] using hgk⟩
  have hne : ∃ i : Fin (n - 1), i ≠ ⟨0, by omega⟩ := ⟨⟨1, by omega⟩, by simp [Fin.ext_iff]⟩
  obtain ⟨e0, e0', he0, he0', hq0⟩ := hQ t0 ht0
  have hLD : ∀ p ∈ LD, 2 ≤ p.2.2 ∧
      NrLE.ExistsConjugatorAtDepth (fun i : Fin (n - 1) => c' (Fin.castLE (Nat.sub_le n 1) i)) ⟨0, by omega⟩ 1 p.2.1 ∧
      (∀ y, rr' π' K p.1 (p.2.1 y) = p.2.1 (rr be0 K p.1 y)) ∧
      ∀ i : Fin (n - 1), ∃ g : π'.ker, rr' π' K p.1 (c' (Fin.castLE (Nat.sub_le n 1) i)) =
        g * c' (Fin.castLE (Nat.sub_le n 1) i) ^ p.2.2 * g⁻¹ := by
    rintro ⟨p1, pb, pq⟩ ⟨s, hs, k, hk1, e, e', he, he', ⟨hcp, hqs⟩, hp1, hpb, hpq⟩
    try dsimp only at hp1 hpb hpq
    subst hpb hpq
    refine ⟨?_, ?_, ?_, ?_⟩
    · exact le_trans (hDD s hs).1 (Nat.le_self_pow (by omega) _)
    · exact ld_oj_of_exists_conj hCu hn hdok hu be0 s.2.1 (hbe t0 ht0) (hbe s hs) (hb0 t0 ht0) (hb0 s hs)
    · intro y
      show kernelConjEquiv π' (p1 : E × E').2 (s.2.1 (be0.symm y)) =
        s.2.1 (be0.symm (be0 (kernelConjEquiv π (p1 : E × E').1 (be0.symm y))))
      rw [hp1, ContinuousMulEquiv.symm_apply_apply]
      exact (apply_cjk_eq_of_Cp (intertwinesConj_pow hcp k) _).symm
    · intro i
      show ∃ g : π'.ker, kernelConjEquiv π' (p1 : E × E').2 _ = _
      rw [hp1]
      exact exists_cjk_pow_eq_conj_pow hCu hn hdok hu hk' e' s.2.2 hqs k i
  let h0 : fib π π' K := ⟨(e0 ^ m, e0' ^ m),
    hmem e0 e0' t0.1 he0 he0' m ((le_sup_left : G0 ≤ K) (hmG t0.1))⟩
  have hh0 : (h0, ContinuousMulEquiv.refl π'.ker, t0.2.2 ^ m) ∈ LD :=
    ⟨t0, ht0, m, hm, e0, e0', he0, he0', hq0, rfl,
      ContinuousMulEquiv.ext fun y => (t0.2.1.apply_symm_apply y).symm, rfl⟩
  have hJ : ∀ j ∈ J, GenusZeroNumberField.IsInnerContinuousAut (rr be0 K j) ∧ GenusZeroNumberField.IsInnerContinuousAut (rr' π' K j) := by
    intro j hj
    obtain ⟨e1, e1', he1, he1', hc1, hc1'⟩ := hj
    have hjf := j.2
    obtain ⟨w, hw⟩ := exists_cjk_eq_conj (π := π) (a := (j : E × E').1) he1 hc1
    obtain ⟨w', hw'⟩ := exists_cjk_eq_conj (π := π') (a := (j : E × E').2) (he1'.trans hjf.1) hc1'
    refine ⟨⟨be0 w, fun y => ?_⟩, ⟨w', fun y => hw' y⟩⟩
    rw [transportedKernelAction_apply, hw]; simp
  have hdens : closure {y : fib π π' K | ∃ p ∈ LD, ∃ k : ℕ, 1 ≤ k ∧ ∃ j ∈ J, y = p.1 ^ k * j} =
      Set.univ := by
    have hd := hDn G E E' π π' h1 h2 h3 h4 DD Q hQ G0 hG0 hG0n hDen
    refine Set.eq_univ_of_univ_subset (hd ▸ closure_mono ?_)
    rintro y ⟨s, hs, k, hk1, e, e', he, he', hq, a, a', haa, hakr, hy⟩
    have hyK := y.2
    have hek : π (e ^ k) ∈ K := by
      have : π (e ^ k) = π (y : E × E').1 * (π a)⁻¹ := by rw [hy]; simp
      rw [this]; exact K.mul_mem hyK.2 (K.inv_mem ((le_sup_right : krSubgroup π π' ≤ K) hakr))
    refine ⟨(⟨(e ^ k, e' ^ k), ⟨by simp [he, he'], hek⟩⟩, be0.symm.trans s.2.1, s.2.2 ^ k),
      ⟨s, hs, k, hk1, e, e', he, he', hq, rfl, rfl, rfl⟩, 1, le_rfl,
      ⟨(a, a'), haa, (le_sup_right : krSubgroup π π' ≤ K) hakr⟩, hakr, ?_⟩
    apply Subtype.ext; rw [hy]; simp
  have hw := hW l π'.ker (Fin (n - 1)) (fun i => c' (Fin.castLE (Nat.sub_le n 1) i))
    ⟨0, by omega⟩ ch hne hdok (fib π π' K) (rr be0 K) (rr' (π := π) π' K)
    (actOK_rr_of_keeps _ be0 (hbe t0 ht0) hk K) (act_rr' _ hk' K) LD hLD h0 (t0.2.2 ^ m) hh0 J hJ hdens
  obtain ⟨e, e', he, he', hqt⟩ := hQ t ht
  have hpt : ((⟨(e ^ m, e' ^ m), hmem e e' t.1 he he' m ((le_sup_left : G0 ≤ K) (hmG t.1))⟩ :
      fib π π' K), be0.symm.trans t.2.1, t.2.2 ^ m) ∈ LD :=
    ⟨t, ht, m, hm, e, e', he, he', hqt, rfl, rfl, rfl⟩
  obtain ⟨g, hg⟩ := hw.2 _ hpt
  refine ⟨g, fun z => ?_⟩
  have := hg (be0 z)
  simpa [be0] using this

end Nf0SL2F
end G
end PadicSections
