import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProfiniteSurfaceGroup.TowerChain.Chain

namespace AbsoluteGrothendieck.ProfiniteSurfaceGroupLocal.TowerChain
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.ClassGroupPTorsion
open AbsoluteGrothendieck.L0 (Qb)
noncomputable section
variable (p : ℕ) [Fact p.Prime]
variable {Γ : Subgroup (padicAbsGaloisGroup p)} {E : Type} [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
  [CompactSpace E] [T2Space E] [TotallyDisconnectedSpace E]

theorem exists_level_of_quotientIsMarkedExtension (hT : CrossedProductExtension.NonsplitLocalTheoremAtLeastOneCusp p) (hU : Up_Cut) (hA : Act_Cut p) (hC : ComparisonStatement p) (hp : p ≠ 2) {π : E →* Γ}
    {g n : ℕ} {α β : Fin g → π.ker} {x : Fin n → π.ker} (hπ : Continuous π) (h1 : 1 ≤ n) (h3 : 3 ≤ 2 * g + n)
    (hP : PreAll α β x) (hK : ∀ e : E, PreservesCuspClasses₂ x (MulAut.conjNormal e)) {U : Subgroup π.ker} (hN : IsOpenNormalInExtension p π U)
    (hH : QuotientIsMarkedExtension p π x U) : ∃ L : TowerWithResidualKernel p π x g, L.U = U := by
  have := as_cpt p hπ
  obtain ⟨EU, Γ1, E1, _, _, _, _, _, _, π1, Q, q, g1, n1, α1, β1, y, cb, tb, hQ, hL, hI, hM, a1, a2, a3⟩ := hH
  have hQ' := hQ
  obtain ⟨q1, q2, q3, q4, q5, -, -, -, -, q10⟩ := hQ'
  have := as_cpt p q4
  have hpro : ProP p π1.ker := ((hU p π.ker U hN.1).2 π1.ker q q10).1
  have hc := hT hp Γ1 E1 π1 g1 n1 α1 β1 y q3 q4 q5 hpro hM a1 a2 a3
  obtain ⟨KK, _, _, ac, af, b1, b2, b3, b4⟩ := hA hp Γ E π n x U EU Γ1 E1 π1 Q q g1 n1 α1 β1 y cb tb hπ hK hN hQ hL hI hM hc
  have hlin : Lin (Qb p) (ac.comp π.ker.subtype) := by
    refine ⟨fun f c => ?_, fun z => (b2 z).preimage continuous_subtype_val⟩
    have h := b1 (f : E) c
    rw [show π (f : E) = 1 from f.2] at h
    exact h
  have hg := hC hp (Qb p) π.ker g n α β x U π1.ker q g1 n1 α1 β1 y cb tb KK (ac.comp π.ker.subtype) af h1 h3 hP hN.1
    (as_normal p hN) q10 hL hI hM hlin b3 b4
  exact ⟨{ U := U, EU := EU, F1 := π1.ker, q := q, g1 := g1, n1 := n1, α1 := α1, β1 := β1, y := y, cb := cb, tb := tb,
           KK := KK, ac := ac, nml := hN, opn := q1, mem := q2, up := q10, listsCuspDoubleCosets₂ := hL, img := hI, mark := hM,
           at_ := ⟨b1, b2, hg⟩ }, rfl⟩

theorem as_step (hU : Up_Cut) (hS : Step_Cut p) (hI : Iso_Cut p) (hp : p ≠ 2) {π : E →* Γ}
    {g n : ℕ} {α β : Fin g → π.ker} {x : Fin n → π.ker} (hΓ : IsOpen (Γ : Set (padicAbsGaloisGroup p))) (hπ : Continuous π)
    (hs : Function.Surjective π) (h1 : 1 ≤ n) (h3 : 3 ≤ 2 * g + n)
    (hP : PreAll α β x) (hK : ∀ e : E, PreservesCuspClasses₂ x (MulAut.conjNormal e)) (L L' : TowerWithResidualKernel p π x g) (hle : L'.U ≤ L.U) :
    ∃ j : L.KK →ₐ[Qb p] L'.KK, (∀ (e : E) (z : L.KK), j (L.ac e z) = L'.ac e (j z)) ∧
      ∀ z : L'.KK, (∀ f ∈ QuotientKernel L.q, L'.ac (f : E) z = z) → ∃ w : L.KK, j w = z := by
  have := as_cpt p hπ
  obtain ⟨-, u2, -, u4, u5⟩ := (hU p π.ker L.U L.nml.1).2 L.F1 L.q L.up
  have hn : ∀ (e : E), ∀ u ∈ QuotientKernel L.q, MulAut.conjNormal e u ∈ QuotientKernel L.q := by
    rintro e _ ⟨u, hu, rfl⟩
    obtain ⟨κ, -, hκ⟩ := u4 (MulAut.conjNormal e) (as_cont p π e) (as_iff p L.nml e)
    refine ⟨⟨_, L.nml.2 e u u.2⟩, ?_, rfl⟩
    have h := hκ u ⟨_, L.nml.2 e u u.2⟩ rfl
    rw [show L.q u = 1 from hu, map_one] at h
    exact h
  obtain ⟨K, _, _, al, i, c1, c2, c3⟩ := hS Γ E π g n x (QuotientKernel L'.q) (QuotientKernel L.q) L'.KK L'.ac hπ L'.at_
    (u5 L'.U L'.F1 L'.q hle L'.nml.1 L'.up) u2 hn
  obtain ⟨θ, hθ⟩ := hI hp Γ E π g n α β x L.U L.EU L.F1 L.q L.g1 L.n1 L.α1 L.β1 L.y L.cb L.tb L.KK L.ac K al hΓ hπ hs
    h1 h3 hP hK L.nml L.opn L.mem L.up L.listsCuspDoubleCosets₂ L.img L.mark L.at_ c1
  refine ⟨i.comp θ.toAlgHom, fun e z => ?_, fun z hz => ?_⟩
  · change i (θ _) = L'.ac e (i (θ z))
    rw [hθ, c2]
  · obtain ⟨w, rfl⟩ := c3 z hz
    exact ⟨θ.symm w, by simp⟩

theorem as_core (hT : CrossedProductExtension.NonsplitLocalTheoremAtLeastOneCusp p) (hF : Fr_Cut) (hU : Up_Cut) (hA : Act_Cut p) (hC : ComparisonStatement p)
    (hS : Step_Cut p) (hI : Iso_Cut p) (hM : Mal_Cut p) (hKp : MarkedExtensionKeepsCuspClasses p) (hL : TowerChainUnion p) (hE : End_Cut p)
    (hPf : PerfectnessStatement) (full : Prop) (hFu : full → Full_Cut p) (hp : p ≠ 2) {π : E →* Γ}
    {g n : ℕ} {α β : Fin g → π.ker} {x : Fin n → π.ker} (hΓ : IsOpen (Γ : Set (padicAbsGaloisGroup p))) (hπ : Continuous π)
    (hs : Function.Surjective π) (h1 : 1 ≤ n) (h3 : 3 ≤ 2 * g + n) (hP : PreAll α β x) (hMk : MkAll p π x)
    (hH : ∀ N : Subgroup π.ker, IsOpen (N : Set π.ker) → ∃ U ≤ N, IsOpenNormalInExtension p π U ∧ QuotientIsMarkedExtension p π x U) :
    IsQuotE p π.ker.subtype π x g full := by
  have := as_cpt p hπ
  have hK := hKp Γ E π n x hπ hMk
  obtain ⟨e, he⟩ := hF π.ker g n α β x h1 hP
  obtain ⟨V, hV, hV1⟩ := as_seq e he
  have key : ∀ N : Subgroup π.ker, IsOpen (N : Set π.ker) → ∃ L : TowerWithResidualKernel p π x g, L.U ≤ N := fun N hN => by
    obtain ⟨U, u1, u2, u3⟩ := hH N hN
    obtain ⟨L, hL⟩ := exists_level_of_quotientIsMarkedExtension p hT hU hA hC hp hπ h1 h3 hP hK u2 u3
    exact ⟨L, hL ▸ u1⟩
  choose nx hnx using key
  obtain ⟨L, hle⟩ : ∃ L : ℕ → TowerWithResidualKernel p π x g, ∀ i : ℕ, (L (i + 1)).U ≤ V i ⊓ (L i).U :=
    ⟨fun i => Nat.rec (nx ⊤ isOpen_univ) (fun i L => nx (V i ⊓ L.U) ((hV i).inter L.nml.1)) i, fun i => hnx _ _⟩
  let NN : ℕ → Subgroup π.ker := fun i : ℕ => QuotientKernel (L i).q
  choose j hj1 hj2 using fun i : ℕ =>
    as_step p hU hS hI hp hΓ hπ hs h1 h3 hP hK (L i) (L (i + 1)) ((hle i).trans inf_le_right)
  obtain ⟨m0, K, _, _, al, hal⟩ := hL Γ E π g n x NN (fun i : ℕ => (L i).KK) (fun i => (L i).ac) j hπ
    (fun i => ⟨(L i).at_, (hM hp π.ker n x (L i).U (L i).F1 (L i).q (L i).g1 (L i).n1 (L i).α1 (L i).β1 (L i).y
      (L i).cb (L i).tb (L i).nml.1 (as_normal p (L i).nml) (L i).up (L i).listsCuspDoubleCosets₂ (L i).img (L i).mark).1⟩) hj1 hj2
    (fun f hf => hV1 f fun i => by
      obtain ⟨u, -, rfl⟩ := hf (i + 1)
      exact (hle i u.2).1)
  obtain ⟨M, _, _, _, _, _, b, S, ρ, a, ε, Φ, hq⟩ := hE Γ E π g n α β x K al hΓ hπ hs h1 h3 hP hK m0 hal
  have hq' := hq
  obtain ⟨q1, q2, q3, q4, q5, q6, -⟩ := hq'
  have hSe : S = Finset.univ.map ⟨b, q2⟩ := Finset.ext fun W => by simp [q3]
  have hc : S.card = n := by rw [hSe]; simp
  have hne : S.Nonempty := Finset.card_pos.1 (by omega)
  have hnum : 2 * g + n - 1 + 1 = 2 * FunctionFieldAdelesRiemannRoch.gen (Qb p) M + S.card := by rw [q1, hc]; omega
  exact ⟨M, _, _, _, _, _, b, S, ρ, a, ε, Φ, hq, hPf (Qb p) M π.ker S ρ _ e hne q4 q5 q6 he (by omega) hnum,
    fun hf => hFu hf M π.ker S ρ _ e hne q4 q5 q6 he hnum⟩

end
end AbsoluteGrothendieck.ProfiniteSurfaceGroupLocal.TowerChain
