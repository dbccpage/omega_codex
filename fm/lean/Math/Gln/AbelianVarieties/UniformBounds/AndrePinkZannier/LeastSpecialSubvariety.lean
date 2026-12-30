import Gln.AbelianVarieties.UniformBounds.RelativeStatements

set_option autoImplicit false
open SiegelZilberPink SiegelEffective SiegelEffective.U Matrix in
theorem AndrePinkZannierTheory.P.leastSpecialSubvariety_of_weaklySpecialAlgebraicity (mov : AndrePinkZannierTheory.FibreSymplecticTranslation) (slc : AndrePinkZannierTheory.BlockSumLieSlices) (fib : AndrePinkZannierTheory.FibreLieAlgebra) (dmn : AndrePinkZannierTheory.SecondProjectionDimension) (l1 : SiegelZilberPink.L1) (l2 : SiegelZilberPink.L2) (l4 : SiegelZilberPink.L4) (al : SiegelZilberPink.WeaklySpecialAlgebraicity) : AndrePinkZannierTheory.LeastSpecialSubvariety := by
  intro g h N lv _ s hs
  have alg := (al g N _ lv.1).1
  refine ⟨?_, fun p hp => ?_⟩
  · rintro _ ⟨𝔥, li, ⟨τ, m⟩, rfl⟩
    obtain ⟨𝔩, -, f⟩ := fib g h 𝔥 li
    obtain ⟨n, e⟩ := f s τ m
    rw [e]
    exact (alg 𝔩 τ n).1
  have hb : AndrePinkZannierTheory.blk p s ∈ siegel (g + h) := by
    apply AbelianUniformBounds.P.MarkedBlockSum.sg <;> assumption
  have ic := ((l1 _).1 _ hb).2.2.2.2
  obtain ⟨ad, le⟩ := (l4 _).2.2.2.2 _ hb
  obtain ⟨𝔥, li, hm, e⟩ := (slc g h).1 (SiegelZilberPink.mt (AndrePinkZannierTheory.blk p s))
  have m : p ∈ AndrePinkZannierTheory.fibre 𝔥 s := (e s hs).superset ⟨hp, hb, _, ad.2.2, (ic _).2 rfl⟩
  have sp : AndrePinkZannierTheory.specialSubvarietyAt N s p = orb (stab g N) (AndrePinkZannierTheory.fibre 𝔥 s) := congrArg (orb (stab g N)) (e s hs).symm
  obtain ⟨a1, a2, a3, a4⟩ := l2 g
  refine ⟨⟨⟨⟨𝔥, li, ⟨p, m⟩, sp⟩, sp.superset ⟨1, one_mem _, p, m, ?_⟩⟩, ?_⟩, ?_⟩
  · have q : toQ (1 : Sp g).1 = 1 := Matrix.map_one _ Int.cast_zero Int.cast_one
    rw [a1, q, (a3 p).1]
  · rintro _ ⟨⟨𝔨, lk, -, rfl⟩, γ, mγ, τ, mτ, eτ⟩ _ ⟨δ, mδ, y, my, rfl⟩
    obtain ⟨𝔨', lk', f⟩ := (mov g h γ).1 𝔨 lk
    obtain ⟨𝔪, -, e'⟩ := (slc g h).2 𝔨' lk'
    obtain ⟨-, -, J, j1, j2⟩ := (e' s hs).subset ((f s).superset ⟨τ, mτ, eτ.symm⟩)
    obtain rfl := (ic J).1 j2
    obtain ⟨y1, y2, J', j3, j4⟩ := my
    obtain ⟨z, mz, rfl⟩ := (f s).subset ((e' s hs).superset ⟨y1, y2, J', Submodule.span_mono (Set.image_mono (le 𝔪 j1)) j3, j4⟩)
    have q : toQ (δ * γ).1 = toQ δ.1 * toQ γ.1 := Matrix.map_mul (f := Int.castRingHom ℚ)
    refine ⟨δ * γ, mul_mem mδ mγ, z, mz, ?_⟩
    rw [a1, a1, a1, q, ((a4 _ (a2 γ).1).2 z mz.1).2.2 _ (a2 δ).1]
  · obtain ⟨𝔩, k, f⟩ := fib g h 𝔥 li
    obtain ⟨n, e'⟩ := f s p m
    rw [sp, e']
    exact (congrArg (· + sd s) (alg 𝔩 p n).2).trans (dmn g h 𝔩 p s hs n fun A => (k A).trans (and_congr_right fun _ => hm (A, 0)))
