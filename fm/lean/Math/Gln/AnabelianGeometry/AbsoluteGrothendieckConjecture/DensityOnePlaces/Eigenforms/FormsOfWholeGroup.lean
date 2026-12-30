import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.DensityOnePlaces.Statement
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.DensityOnePlaces.Eigenforms.CuspElements

namespace AbsoluteGrothendieck.ProLQuotientsDensityOne.DensityOneEigenforms
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.ProfiniteSurfaceGroupLocal AbsoluteGrothendieck.ProfiniteSurfaceGroupLocal.FieldAction₂
open AbsoluteGrothendieck.L0 (Qb chi)
open AbsoluteGrothendieck.LocalLinesDensityOne (ContainsConstants)
noncomputable section

variable {p : ℕ} [Fact p.Prime] {Γ : Subgroup (padicAbsGaloisGroup p)} {E : Type} [Group E] [TopologicalSpace E]
  [IsTopologicalGroup E] [CompactSpace E] [T2Space E] [TotallyDisconnectedSpace E] {π : E →* Γ} {U : Subgroup π.ker}

theorem exists_eigenforms_wholeGroup (hF : Forms_Cut p) (hT : OpenSubgroupProPQuotientType p) (hUp : Up_Cut) (malnormal_quotientKernel : Mal_Cut p) (hSt : Step_Cut p)
    (hSub : Sub_Cut) (hp : p ≠ 2) (hΓ : IsOpen (Γ : Set (padicAbsGaloisGroup p))) (hπ : Continuous π)
    (hs : Function.Surjective π) {m : ℕ} {x : Fin (m + 3) → π.ker} (hP : PreAll (g := 0) Fin.elim0 Fin.elim0 x)
    (hN : IsOpenNormalInExtension p π U) {KK : Type} [Field KK] [Algebra (Qb p) KK] {ac : E →* RingAut KK} (hA : IsSemilinearTowerAction₂ p π ⊥ x 0 ac) {t : KK}
    (t1 : Transcendental (Qb p) t) (t2 : ∀ e : E, ac e t = t) {w1 : π.ker → ℂ_[p]} (w0 : ∃ u ∈ U, w1 u ≠ 0)
    (wc : ContinuousOn w1 (U : Set π.ker)) (wa : ∀ u ∈ U, ∀ v ∈ U, w1 (u * v) = w1 u + w1 v)
    (ww : ∃ W : Subgroup E, IsOpen (W : Set E) ∧ ∀ e ∈ W, ∀ u ∈ U,
      w1 (MulAut.conjNormal e u) = chi p (π e : padicAbsGaloisGroup p) * (π e : padicAbsGaloisGroup p) • w1 u) {M : ℕ} (hM : 0 < M)
    (wk : ∀ (c : Fin (m + 3)) (f : π.ker), f * x c ^ M * f⁻¹ ∈ U ∧ w1 (f * x c ^ M * f⁻¹) = 0) :
    ∃ g0 : KK, g0 ≠ 0 ∧
      (∀ (O : ValuationSubring KK) (a : Qb p), ContainsConstants p O → t - algebraMap (Qb p) KK a ∈ O.nonunits →
        g0 * (t - algebraMap (Qb p) KK a) ∈ O.nonunits) ∧
      (∀ O : ValuationSubring KK, ContainsConstants p O → t ∉ O → g0 * t ∈ O.nonunits) ∧
      ∀ (f : π.ker) (c : Qb p), (∀ u ∈ U, w1 (f * u * f⁻¹) = algebraMap (Qb p) ℂ_[p] c * w1 u) →
        algebraMap (Qb p) KK c * ac (f : E) g0 = g0 := by
  have := TowerChain.as_cpt p hπ
  have hUn := TowerChain.as_normal p hN
  obtain ⟨⟨F1, _, _, _, _, _, _, q, hq⟩, ⟨n1, cb, tb0, hL0⟩, T⟩ :=
    hT π.ker 0 (m + 3) Fin.elim0 Fin.elim0 x U (by omega) (by omega) hP hN.1
  obtain ⟨hP1, g1, α1, β1, y, u0, hL, hI, hMs, hnum⟩ := T F1 q n1 cb tb0 hq hL0
  obtain ⟨m1, -, -⟩ := malnormal_quotientKernel hp π.ker (m + 3) x U F1 q g1 n1 α1 β1 y cb _ hN.1 hUn hq hL hI hMs
  obtain ⟨κ, hκ⟩ := ac_kap p hUp hπ hN hq
  obtain ⟨-, hcl, -⟩ := (hUp p π.ker U hN.1).2 F1 q hq
  obtain ⟨L, _, _, al, i, b1, b2, b3⟩ := hSt Γ E π 0 (m + 3) x ⊥ (QuotientKernel q) KK ac hπ hA bot_le hcl fun e u hu =>
    (Malnormality.mem_quotientKernel_iff_mulAut_mem (MulAut.conjNormal e) (κ e) (TowerChain.as_iff p hN e) (hκ e).2 u).1 hu
  obtain ⟨af, g2, a1, a2, a3⟩ := hSub (Qb p) π.ker 0 (m + 3) x _ U F1 q n1 y cb _ L _ b1.2.2 m1 hN.1 hq.1 hq.2.1 rfl
    hL hI
  obtain rfl : g1 = g2 := by
    rw [show 2 * 0 + (m + 3) - 2 = m + 1 by omega] at hnum
    have e2 : ((2 * g1 + n1 : ℕ) : ℤ) = ((U.index * (m + 1) + 2 : ℕ) : ℤ) := congrArg _ hnum
    push_cast at e2 a3
    have : (2 : ℤ) * g1 = 2 * g2 := by linear_combination e2 - a3
    omega
  have hn : 2 ≤ n1 := by
    have hsj : Function.Surjective cb := fun c => (hL c 1).exists.imp fun _ h => h.1
    have := Fintype.card_le_of_surjective cb hsj
    simp only [Fintype.card_fin] at this
    omega
  obtain ⟨EU, hE, hm⟩ := exists_isOpen_subgroup_inter_ker_eq hN.1
  have : CompactSpace EU := isCompact_iff_compactSpace.1 (EU.isClosed_of_isOpen hE).isCompact
  obtain ⟨t', rfl⟩ := b3 t fun f _ => t2 f
  have s2 : ∀ e : E, al e t' = t' := fun e => i.injective ((b2 e t').trans (t2 e))
  obtain ⟨w, c1, c2, c3⟩ := ad_lift hN.1 hq wc wa
  obtain ⟨W, hW, hW'⟩ := ww
  obtain ⟨g0, r0, r1, r2, r3⟩ := hF hp F1 g1 n1 α1 β1 y L af EU (subgroupGaloisProjection p π EU) (al.comp EU.subtype)
    (κ.comp EU.subtype) t' w hP1 hMs hn a2
    (action_compatible_subgroupGaloisProjection p hπ hq.2.1 hm (isOpen_range_proj_of_isOpen hΓ hπ hs hE) (fun d => b1.1 d)
      (fun z => (b1.2.1 z).preimage continuous_subtype_val) a1)
    (fun d f => extendedAction_conj_eq p hq.2.1 hm (fun e => (hκ e).2) a1 d f) (fun h => t1 (h.algHom i))
    (fun f => by obtain ⟨u, rfl⟩ := hq.2.1 f; rw [← a1]; exact s2 _)
    (by obtain ⟨u, hu, h⟩ := w0; exact fun e => h ((c3 ⟨u, hu⟩).symm.trans (congrFun e _))) c1 c2
    ⟨W.comap EU.subtype, hW.preimage continuous_subtype_val, fun d hd v => by
      obtain ⟨u, rfl⟩ := hq.2.1 v
      have h := (hκ d).2 u ⟨_, hN.2 d _ u.2⟩ rfl
      show w (κ d (q u)) = _
      rw [← h, c3, c3]; exact hW' d hd u u.2⟩
    (fun b => by
      obtain ⟨h0, h1⟩ := cuspElement_map_eq_zero wa hM _ (x (cb b)) (wk (cb b) (u0 b * tb0 b)).1 (wk (cb b) _).2
      rw [← hI b ⟨_, h0⟩ rfl, c3]; exact h1)
  have cn : ∀ O : ValuationSubring KK, ContainsConstants p O → ContainsConstants p (O.comap (i : L →+* KK)) := fun O h s => by
    show i (algebraMap (Qb p) L s) ∈ O
    rw [i.commutes]; exact h s
  refine ⟨i g0, (map_ne_zero i).2 r0, fun O a h1 h2 => ?_, fun O h1 h2 => ?_, fun f c h => ?_⟩
  · have := (nu_comap _ O _).1 (r1 _ a (cn O h1) ((nu_comap _ O _).2 (by simpa using h2)))
    simpa using this
  · have := (nu_comap _ O _).1 (r2 _ (cn O h1) h2)
    simpa using this
  · have h1 := r3 (al f) (κ f) c (hκ f).1 (fun s => by
      have := b1.1 f s
      rwa [show π (f : E) = 1 from f.2] at this) (s2 f) (fun v => by
      obtain ⟨u, rfl⟩ := hq.2.1 v
      rw [← (hκ f).2 u ⟨_, hN.2 f _ u.2⟩ rfl, ← a1, ← a1]
      show al f * al _ * (al f)⁻¹ = al _
      rw [← map_inv, ← map_mul, ← map_mul]; rfl) (fun v => by
      obtain ⟨u, rfl⟩ := hq.2.1 v
      rw [← (hκ f).2 u ⟨_, hN.2 f _ u.2⟩ rfl, c3, c3]; exact h u u.2)
    rw [← b2, ← i.commutes, ← map_mul, h1]

end
end AbsoluteGrothendieck.ProLQuotientsDensityOne.DensityOneEigenforms
