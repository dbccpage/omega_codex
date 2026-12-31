import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.MarkedLineExtensions.CoverStatement

namespace AbsoluteGrothendieck.LocalLinesDensityOne.MarkedLineAssembly
open NumberField IsDedekindDomain AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.ConfigurationProductFibres AbsoluteGrothendieck.DegreeOnePrimeRigidity AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.L0 AbsoluteGrothendieck.L1
  AbsoluteGrothendieck.CrossedProductTowers AbsoluteGrothendieck.ClassGroupPTorsion AbsoluteGrothendieck.ProPCurveIsomorphisms
noncomputable section

theorem character_eq_zero_on_closedCyclic_of_isClosed {E : Type} [Group E] [TopologicalSpace E] [IsTopologicalGroup E] {F : Subgroup E}
    (hF : IsClosed (F : Set E)) {M : ℕ+} {l : E → ZMod M} (hl : IsCharacterModOn F M l) {y : E} (hy : y ∈ F) (h0 : l y = 0) :
    ∀ z ∈ ClosedCyclicSubgroup₂ y, z ∈ F ∧ l z = 0 := by
  have h1 : l 1 = 0 := by
    have h := hl.2 1 F.one_mem 1 F.one_mem
    rw [one_mul] at h
    exact left_eq_add.1 h
  let W : Subgroup E :=
    { carrier := {z | z ∈ F ∧ l z = 0}
      one_mem' := ⟨F.one_mem, h1⟩
      mul_mem' := fun {a b} ha hb => ⟨F.mul_mem ha.1 hb.1, by rw [hl.2 a ha.1 b hb.1, ha.2, hb.2, add_zero]⟩
      inv_mem' := fun {a} ha => ⟨F.inv_mem ha.1, by
        have h := hl.2 a ha.1 a⁻¹ (F.inv_mem ha.1)
        rw [mul_inv_cancel, h1, ha.2, zero_add] at h
        exact h.symm⟩ }
  have hW : IsClosed (W : Set E) := by
    have h2 : IsClosed {u : F | l u = 0} := (hl.1.isClopen_fiber 0).1
    have h3 := hF.isClosedEmbedding_subtypeVal.isClosedMap _ h2
    convert h3 using 1
    ext z
    constructor
    · rintro ⟨a, b⟩; exact ⟨⟨z, a⟩, b, rfl⟩
    · rintro ⟨u, b, rfl⟩; exact ⟨u.2, b⟩
  have hle : ClosedCyclicSubgroup₂ y ≤ W := Subgroup.topologicalClosure_minimal _ (by
    rw [Subgroup.zpowers_le]; exact ⟨hy, h0⟩) hW
  exact fun z hz => hle hz

theorem as_nrm {k : Type} [Field k] [CharZero k] {E : Type} [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
    {pr : E →* AbsGaloisGroup₂ k} {n : ℕ} {x : Fin n → E} (hm : Mark pr x) {N : Subgroup E} [N.Normal] {M : ℕ+}
    (hk : KilledByCharacters pr N M) (hN : N ≤ pr.ker)
    (h : ∀ (c : Fin n), ∀ f ∈ pr.ker, f ∈ Subgroup.normalizer ((ClosedCyclicSubgroup₂ (x c) ⊔ N : Subgroup E) : Set E) →
      f ∈ ClosedCyclicSubgroup₂ (x c) ⊔ N) : Nrm pr.ker N M x := by
  intro c f hf hn l hl h0
  have hF : IsClosed (pr.ker : Set E) := by
    have : (pr.ker : Set E) = pr ⁻¹' {1} := by ext z; simp [MonoidHom.mem_ker]
    rw [this]; exact isClosed_singleton.preimage hm.cont
  have h2 : f ∈ ((ClosedCyclicSubgroup₂ (x c) ⊔ N : Subgroup E) : Set E) := h c f hf hn
  rw [Subgroup.mul_normal] at h2
  obtain ⟨a, ha, b, hb, rfl⟩ := h2
  obtain ⟨h3, h4⟩ := character_eq_zero_on_closedCyclic_of_isClosed hF hl (hm.mem c) h0 a ha
  show l (a * b) = 0
  rw [hl.2 a h3 b (hN hb), h4, hk l hl b hb, add_zero]

theorem as_lp (p : ℕ) [Fact p.Prime] (hL : W83.LocalTheoremOpenSubgroup p) (hD : DescentTheorem p) (hK : Kap_Cut p) (hT : Tw_Cut p)
    (hn : LineGroupFromField p) (h1 : T1_Cut p) (hU : Unif_Cut) (h2 : T2_Cut) : CoverToLineLocal p := by
  intro k _ _ E _ _ _ _ _ _ pr ε m x _ v hm hε hM hW
  obtain ⟨hp, hI, hv, M, ι, F1, _, _, _, _, _, _, q, G1, H0, ρ1, ρ, s, g, n', α, β, y1, cb, tb, c0, hMp, hι, hC,
    hcnt, hyp, hw, hE, hH, hA, hNS, hTW⟩ := hW
  have hP : ProP p F1 := hyp.1.2.2.1
  obtain ⟨-, -, hNn, k1, k2, k3, k4, -, k5, κ, k6, k7⟩ :=
    hK hp k E pr m x ι M F1 q G1 ρ1 s g n' α β y1 cb tb hM hι hC hP hyp.2.1
  obtain ⟨Mf, _, _, _, _, _, b, S, π1, a, ε1, hc⟩ := (isCurve1_iff p ρ1 y1 g).1
    (hL G1 H0 F1 ρ1 ρ g n' α β y1 c0 hyp hw hE hH hA (by omega) hNS)
  obtain ⟨ac, d1, d2, d3⟩ := hD hp G1 F1 ρ1 g n' y1 Mf b S π1 a ε1 (Gam pr p ι) (prG pr p ι) κ hc hC.opn
    (by omega) (by omega) k7
  have hd : IsInducingFieldAction p pr ι ρ1 π1 κ ac := ⟨d1, d2, d3 hE.2.1⟩
  obtain ⟨t, y, ht⟩ := hT hp k E pr m x ι M F1 q G1 ρ1 s g n' α β y1 cb tb Mf b S π1 a ε1 κ ac hM hι hC hP
    hyp.2.1 hcnt hc k6 hd
  have hf := h1 hp k E pr ε m x ι M F1 q G1 ρ1 s g n' α β y1 cb tb Mf b S π1 a ε1 κ ac H0 ρ c0 t y hM hι hC hyp
    hw hE hH hA hNS hc k6 hd ht hTW
  have hNF : CoverQuotientKernel pr M q ≤ pr.ker := by
    rintro _ ⟨u, -, rfl⟩; exact u.2.1
  obtain ⟨Ω, _, _, _, _, _, ι', π, l0, l1⟩ := hn k E pr m x ι (CoverQuotientKernel pr M q) (KernelFixedField₃ π1) ac _ y hM hNF hι k4 ht
  refine ⟨y, hI, ht.inj, fun M' hM' => ?_, fun B => ?_⟩
  · obtain rfl : M' = M := PNat.eq (by omega)
    exact h2 k E pr ε m x ℚ_[p] y Ω ι' _ π M' hm hε hM ht.inj l0 k1 (as_nrm hM k1 hNF k3) (l1 ε M' k1 hf)
  · have hp0 : 0 < p ^ B := pow_pos (Fact.out : p.Prime).pos B
    have kk := k2 B ⟨p ^ B, hp0⟩ rfl
    obtain ⟨h, hh, hl⟩ := hU k E pr ε m x ℚ_[p] y Ω ι' _ π ⟨p ^ B, hp0⟩ hε hM ht.inj l0 kk (as_nrm hM kk hNF k3)
    exact ⟨⟨p ^ B, hp0⟩, h, Nat.lt_pow_self (Fact.out : p.Prime).one_lt, hh, hl⟩

theorem as_glob (hT : MarkedExtensionProperties) (hE : MarkedClassesExistUnique) (hD : LinesAtDensityOne) (hL : ∀ (p : ℕ) [Fact p.Prime], CoverToLineLocal p) :
    CoverToLineGlobal := by
  intro k _ _ E _ _ _ _ _ _ pr ε m x e P he hB hε hc hs hP hk
  have hM : Mark pr x := hT k E pr (m + 3) x (by omega) hc hs hP hk
  have hm : 1 ≤ m := by
    rcases hB with h | h | ⟨n0, h1, h2, -⟩ <;> omega
  refine ⟨(hE k E pr ε m x hε hM).1, fun d hd hV hden hloc => ?_⟩
  obtain ⟨z, z0, z1, z2, z3, z4, -⟩ := hD k E pr ε m x e d P he hB hε hM hd hV hden (fun v hv => by
    obtain ⟨p, _, _, hW⟩ := hloc v hv
    obtain ⟨y, hy⟩ := hL p k E pr ε m x v hm hε hM hW
    exact ⟨ℚ_[p], _, _, _, y, hy⟩)
  refine ⟨z, z0, z1, z2, z3, fun v p _ _ hW => ?_⟩
  obtain ⟨y, hy⟩ := hL p k E pr ε m x v hm hε hM hW
  exact ⟨y, hy, z4 v ℚ_[p] _ y hy⟩

end
end AbsoluteGrothendieck.LocalLinesDensityOne.MarkedLineAssembly
