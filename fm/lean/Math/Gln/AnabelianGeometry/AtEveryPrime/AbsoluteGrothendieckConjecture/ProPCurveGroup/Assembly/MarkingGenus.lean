import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProPCurveGroup.Assembly.MarkingGenus
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.ProPCurveGroup.Assembly.CuspsAndCapping
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.ProPCurveGroup.Defs

namespace AbsoluteGrothendieck.CurveSurfaceGroup
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.L0 AbsoluteGrothendieck.L1 AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch

noncomputable section
variable {p : ℕ} [Fact p.Prime]
variable {M : Type} [Field M] [Algebra (RatFunc (Qb p)) M]
  [FiniteDimensional (RatFunc (Qb p)) M] [Algebra (Qb p) M] [IsScalarTower (Qb p) (RatFunc (Qb p)) M]
  {Ω : Type} [Field Ω] [Algebra M Ω] [IsAlgClosure M Ω]
  {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] [T2Space F]
  [TotallyDisconnectedSpace F]

theorem exists_marking_and_hodgeTate_weights_le_one_atEveryPrime (hB : as_B_atEveryPrime p) (hC : EigensectionCountBoundAtEveryPrime p) (hp : 2 ≤ p) {G1 : Subgroup (padicAbsGaloisGroup p)} {H0 : Subgroup (padicInertiaSubgroup p)}
    {ρ1 : G1 →* MulAut F} {ρ : H0 →* MulAut F} {s : G1 →* RingAut Ω} {π : (Ω ≃ₐ[M] Ω) →* F} {D : Finset (Qb p)}
    {S : Finset (Place (Qb p) M)} {ε : ℕ → Qb p} {n : ℕ} {b : Fin n → Place (Qb p) M} {x : Fin n → F}
    (hL : IsBranchLocusOverLine D S) (hπ : Grp p S π) (hε : Eps p ε) (hc : IsCuspGeneratorFamily p ε S π b x) (hn : 1 ≤ n) (ha : Act p ρ1 ρ)
    (hs : Sec p M s) (hf : ∀ V ∈ S, Fx p s V) (hj : IsConjugationAction₂ p s π ρ1)
    (hx : ∀ σ : G1, s σ (algebraMap M Ω (algebraMap (RatFunc (Qb p)) M RatFunc.X)) =
      algebraMap M Ω (algebraMap (RatFunc (Qb p)) M RatFunc.X)) :
    (∃ (α β : Fin (gen (Qb p) M) → F) (x' : Fin n → F), (∀ c : Fin n, IsConj (x c) (x' c)) ∧ Pre p α β x') ∧
      HasHodgeTateWeightsLeOne p ρ ⊤ := by
  obtain ⟨m, e, g, α, β, x', he, h1, h2, h3, h4⟩ := as_mark hB.grp hB.vals hB.free hB.cup hB.mark hπ hε hc hn
  have hP := ((hB.grp (Qb p) M Ω S).2.2 F π hπ).1
  have hZ := hB.vz F m n e x hP he (hB.vals (Qb p) M Ω F π S ε n b x hπ hε hc).1
  obtain ⟨h5, h6⟩ := hC hp M Ω F G1 H0 ρ1 ρ s π D S ε n m b x e hL hπ hε hc hP he hZ ha hs hf hj hx
  have h7 := (hB.lay (Qb p) M).2 D S hL
  have h8 := as_card hc
  have hg : g = gen (Qb p) M := by omega
  subst hg
  exact ⟨⟨α, β, x', h3, h4⟩, h6 (by omega)⟩

theorem curveGroupMarkedType_of_coreStatement_atEveryPrime (hB : as_B_atEveryPrime p) (hC : EigensectionCountBoundAtEveryPrime p) : CurveGroupMarkedTypeAtEveryPrime p := by
  classical
  intro hp M _ _ _ _ _ Ω _ _ _ F _ _ _ _ _ _ π S ε n b x hπ hε hc
  refine ⟨((hB.grp (Qb p) M Ω S).2.2 F π hπ).1, ?_⟩
  have := infinite_places (k := Qb p) (F := M)
  obtain ⟨V0⟩ : Nonempty (Place (Qb p) M) := inferInstance
  obtain ⟨D, S', hS, hL⟩ := (hB.lay (Qb p) M).1 (insert V0 S)
  have hSS : S ⊆ S' := (Finset.subset_insert V0 S).trans hS
  obtain ⟨F', _, _, _, _, _, _, π', hπ'⟩ := (hB.grp (Qb p) M Ω S').2.1
  let r := (S' \ S).card
  let b2 : Fin r → Place (Qb p) M := fun j => ((S' \ S).equivFin.symm j : Place (Qb p) M)
  have hb2 : ∀ j : Fin r, b2 j ∈ S' ∧ b2 j ∉ S := fun j => Finset.mem_sdiff.1 ((S' \ S).equivFin.symm j).2
  have hbS : ∀ c : Fin n, b c ∈ S := fun c => (hc.2.1 _).2 ⟨c, rfl⟩
  choose γ hγ hγx using hc.2.2
  choose γ2 hγ2 using fun j : Fin r => as_nu (Ω := Ω) hB.grp hB.pow hε (b2 j)
  have hc' : IsCuspGeneratorFamily p ε S' π' (Fin.append b b2) (fun c => π' (Fin.append γ γ2 c)) := by
    refine ⟨?_, fun V => ⟨fun hV => ?_, ?_⟩, fun c => ⟨Fin.append γ γ2 c, ?_, IsConj.refl _⟩⟩
    · intro c c'
      refine Fin.addCases (fun c => ?_) (fun c => ?_) c <;> refine Fin.addCases (fun c' => ?_) (fun c' => ?_) c' <;>
        simp only [Fin.append_left, Fin.append_right] <;> intro h
      · rw [hc.1 h]
      · exact absurd (h ▸ hbS c) (hb2 c').2
      · exact absurd (h ▸ hbS c') (hb2 c).2
      · rw [(S' \ S).equivFin.symm.injective (Subtype.ext h)]
    · by_cases h : V ∈ S
      · obtain ⟨c, rfl⟩ := (hc.2.1 V).1 h
        exact ⟨Fin.castAdd r c, by simp⟩
      · exact ⟨Fin.natAdd n ((S' \ S).equivFin ⟨V, Finset.mem_sdiff.2 ⟨hV, h⟩⟩), by simp [b2]⟩
    · rintro ⟨c, rfl⟩
      refine Fin.addCases (fun c => ?_) (fun c => ?_) c
      · simpa using hSS (hbS c)
      · simpa using (hb2 c).1
    · refine Fin.addCases (fun c => ?_) (fun c => ?_) c
      · simpa using hγ c
      · simpa using hγ2 c
  have hn : 1 ≤ n + r := by
    rw [← as_card hc']
    exact Finset.card_pos.2 ⟨V0, hS (Finset.mem_insert_self _ _)⟩
  obtain ⟨O, hO⟩ := (hB.pow (Qb p) M Ω ε V0 hε).1
  obtain ⟨G1, s, hG1, -, hs, hf, hx, -⟩ := hB.sec M Ω S'
    {algebraMap M Ω (algebraMap (RatFunc (Qb p)) M RatFunc.X)} V0 O ⊤ hO isOpen_univ
  obtain ⟨H0, ρ1, ρ, ha, hj⟩ := hB.rho M Ω F' π' S' G1 s hG1 hπ' hs hf
  obtain ⟨⟨α, β, x', h1, h2⟩, -⟩ := exists_marking_and_hodgeTate_weights_le_one_atEveryPrime hB hC hp hL hπ' hε hc' hn ha hs hf hj
    (fun σ => hx σ _ (Finset.mem_singleton_self _))
  obtain ⟨q, hq, hqπ, hq1, hq2⟩ := hB.cap (Qb p) M Ω F F' π π' S S' ε (n + r) _ x' hπ hπ' hSS hε (cusps_of_isConj hc' h1)
  have hqs : Function.Surjective q := fun y => by
    obtain ⟨δ, rfl⟩ := hπ.2.1 y
    exact ⟨π' δ, hqπ δ⟩
  have hpre := as_pre_cap q hq hqs h2 (fun c => hq1 _ (by simpa using (hb2 c).2))
    (fun P _ _ t hP ht h => hq2 P t hP ht (fun c => by
      refine Fin.addCases (fun c => ?_) (fun c => ?_) c
      · intro h'
        exact absurd (hbS c) (by simpa using h')
      · exact fun _ => h c))
  refine ⟨_, _, _, fun c => ?_, hpre, fun h3 h4 => ⟨h3, h4, hpre.1, hpre.2⟩⟩
  have h5 := q.map_isConj (h1 (Fin.castAdd r c))
  simp only [Fin.append_left, hqπ] at h5
  exact (hγx c).symm.trans h5

end

end AbsoluteGrothendieck.CurveSurfaceGroup
