import Gln.AbelianVarieties.UniformBounds.Part01

set_option autoImplicit false
namespace AndrePinkZannierTheory
open SiegelZilberPink SiegelEffective

theorem lev_le (g h : ℕ) : lev g ∣ lev (g + h) :=
  Nat.factorial_dvd_factorial (ack_le_ack le_rfl (by omega))

theorem words_of (orb : IsogenyOrbitPairs) (snd : CongruenceSubgroupFrame) : Words := ⟨orb.1, fun g h s hs => ⟨(orb.2 g h s).1, (orb.2 g h s).2.1,
  fun 𝔱 _ e => let ⟨𝔥, a, b⟩ := (orb.2 g h s).2.2 𝔱; ⟨𝔥, a, b.trans e⟩, fun Γ c => (snd g h s hs Γ c).sound⟩⟩

theorem uniform_of (few : FewOptimalAtLevel) (thn : FewOptimalOfBoundedDegree) (snd : CongruenceSubgroupFrame) (cnm : LevelChangeOfCuts) (num : AckermannInequalities) (f1 : OptimalDefectZeroBound) (f2 : IsolatedPointsBound) (f3 : PinkAtFrames) : Uniform := by
  rintro g h M h0 h1 Γ hΓ V hV δ hc s hs _ rfl
  obtain ⟨R, r1, r2, r3, r4, r5⟩ := (num g M δ h0 h1).2 h
  have p : 0 < M * lev (g + h) := Nat.mul_pos h0 (Nat.factorial_pos _)
  have d : lev (g + h) ∣ M * lev (g + h) := Dvd.intro_left _ rfl
  have a := cnm g h _ (few g _ p ((lev_le g h).trans d)).1 (few _ _ p d).1 s hs M δ _ R Γ V (few g M h0 h1).1
    (Dvd.intro _ rfl) hΓ hV hc (fun c => thn g h _ δ V p d c s hs) r1 r2 r3 r4
  have f := snd g h s hs Γ ⟨M, h0, hΓ⟩
  exact ⟨(f1 g h Γ s M _ _ V f hV a r5).1, (f1 g h Γ s M _ _ V f hV a r5).2, f2 g h Γ s M _ _ V f hV a r5,
    f3 g h Γ s M _ _ V f hV a r5⟩

theorem degree_of (few : FewOptimalAtLevel) (thn : FewOptimalOfBoundedDegree) (snd : CongruenceSubgroupFrame) (pas : QuotientPassage) (isl : IsolatedPointOptimal) (dgp : OptimalPointDegreeBound) (num : AckermannInequalities) : Degree := by
  intro g h M h0 h1 Γ hΓ V hV δ K hc s hs hd τ hτ H
  have f := snd g h s hs Γ ⟨M, h0, hΓ⟩
  have h2 := (lev_le g h).trans h1
  have l := (few g M h0 h2).1
  have l' := (few _ M h0 h1).1
  obtain ⟨-, p1, p2, -⟩ := f.pts τ (let ⟨_, _, e⟩ := hV; (e.subset hτ).1)
  obtain ⟨W, w1, w2, w3⟩ := ((pas g h M l l' s hs Γ hΓ).2.2.2 V _ hV (H.elim id fun a => isl g h Γ s V f hV τ a.1 a.2)).2 τ p1
  obtain ⟨L, a, b, c⟩ := dgp g h M l l' s hs K δ _ V τ hc hd (thn g h M δ V h0 h1
    (hc.imp fun _ x => ⟨fun P y => ⟨(x.1 P y).1, fun _ => trivial⟩, x.2⟩) s hs) ⟨W, w1, w2, w3.trans p2⟩
  exact ⟨L, a, b.trans (num g M δ h0 h2).1, c⟩

theorem core (few : FewOptimalAtLevel) (cxf : CXF) (bdg : BDG) (cpx : CPX) (num : AbelianUniformBounds.NumericalBounds₂) (num8 : UniformBoundsDef1) {g h M D d : ℕ} {K} (h0 : 0 < M)
    (h1 : lev (g + h) ∣ M) (hK : IsFiniteOverPurelyTranscendental D K) {τ s} (hτ : τ ∈ siegel g) (hs : s ∈ siegel h) (a : DegLe K.toSubfield M d τ)
    (b : DegLe K.toSubfield M d s) : ∃ (R X : ℕ) (γ : Sp g) (γ' : Sp h), AbelianUniformBounds.IsScaleUpToGenus (g + h) R ∧ AbelianUniformBounds.pw 30 R X ≤ size M (D * d) ∧
      Reduced (1 / SiegelZilberPink.N.red (g + h)) (act γ.1 τ) ∧ Reduced (1 / SiegelZilberPink.N.red (g + h)) (act γ'.1 s) ∧
        AbelianUniformBounds.Core (blk (act γ.1 τ) (act γ'.1 s)) X := by
  obtain ⟨R, r1, r2, r3⟩ := num8 _ M h0 h1
  obtain ⟨x1, x2⟩ := bdg g h M d _ τ hτ s hs a b
  obtain ⟨N, n1, n2⟩ := cxf _ M R D _ K (few _ M h0 h1).1 r1 r2 hK _ x1 x2
  obtain ⟨γ, γ', c⟩ := cpx g h R N r1 τ hτ s hs n2
  refine ⟨R, _, γ, γ', r1, (num.1 30 31 32 R _ _ r1.1 (by norm_num) (by norm_num)
    (num.1 13 30 31 R _ _ r1.1 (by norm_num) (by norm_num) n1)).trans (r3 D d ?_ ?_), c⟩
  · obtain ⟨_, _, _, -, _, u, -⟩ := hK
    exact Module.finrank_pos.trans_le u
  · obtain ⟨_, _, u, -⟩ := a
    exact Module.finrank_pos.trans_le u

theorem complexity_of (few : FewOptimalAtLevel) (cxf : CXF) (bdg : BDG) (cpx : CPX) (num : AbelianUniformBounds.NumericalBounds₂) (num8 : UniformBoundsDef1) (smp : SMP) : Complexity := by
  intro g h M h0 h1 D d K hK τ hτ s hs a b
  obtain ⟨R, X, γ, γ', r, x, c1, c2, c3⟩ := core few cxf bdg cpx num num8 h0 h1 hK hτ hs a b
  exact ⟨γ, γ', smp g h X _ _ c1.1 _ c2.1 c3 ((num.2.1 30 R X r.1).1.trans x)⟩

theorem isogeny_of (few : FewOptimalAtLevel) (cxf : CXF) (bdg : BDG) (cpx : CPX) (num : AbelianUniformBounds.NumericalBounds₂) (num8 : UniformBoundsDef1) (isf : ISF) (isg : ISG) :
    Isogeny := by
  intro g M h0 h1 D d K hK τ hτ s hs a b n hn
  obtain ⟨R, X, γ, γ', r, x, c1, c2, c3⟩ := core few cxf bdg cpx num num8 h0 h1 hK hτ hs a b
  obtain ⟨α, u1, u2, u3⟩ := (isg g _ γ γ' τ hτ s hs).1 (isf g R X n _ _ r c1 c2 c3 ((isg g n γ γ' τ hτ s hs).2 hn))
  exact ⟨α, u1, u2, u3.trans x⟩

end AndrePinkZannierTheory
