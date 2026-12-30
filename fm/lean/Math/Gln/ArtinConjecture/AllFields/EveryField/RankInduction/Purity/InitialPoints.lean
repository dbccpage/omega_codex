import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Purity.ThetaValues
import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.InductionSteps
import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.AutomorphicLocus.PureSpecialisation
import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.AutomorphicLocus.Diagonal
noncomputable section
namespace ArtinAllFields.EF.RankInduction₂.Purity₃
open CategoryTheory IsLocalRing Gal Filter
open Pat (OO ultraLimitHom StageIndex₂)
variable {p : ℕ} [Fact p.Prime] {W : Type} [CommRing W] [IsScal p W] [Algebra ℤ_[p] W] {D : Setting p} {A : D.Cls} {n b : ℕ} {S T : D.K.Lev} {𝔱 : ComplexChoices W D}
  {𝔶 𝔰 𝔭 𝔮 : Ideal (𝒰 (OO W) D.K n)} {C : Cut n}

theorem atSeeds {W₀ : Type} [CommRing W₀] [Algebra ℤ_[p] W₀] [IsCoef p W₀] [Algebra W₀ W] [Module.Finite W₀ W] (𝒪 : OrdTh D.E W₀) (𝔱 : ComplexChoices W D) (y : IsBase A 𝔶) (b) :
    ∀ᶠ S in high A, ∀ 𝔞 : LevelAlphabet 𝔱 S, 𝔞.HasKatz 𝒪 S → Ready 𝔱 A 𝔶 S → 𝔞.AtSeeds 𝔶 b := by
  filter_upwards [Sh.AutomorphicLocus.eventually_high y] with S H 𝔞 kz r
  obtain ⟨K, L, z, φ, F⟩ := H.start (𝒪 := 𝒪) (Z := 𝔞.set n) (Set.forall_mem_range.2 (𝔞.letter n)) (fun a => (kz a.1 a.2).elim fun l h => ⟨_, ⟨l, rfl⟩, h n⟩) r.line
  have N {𝔰} (h : Seed b 𝔶 S 𝔰) : Nice (Cond.locus {} 𝔶 S) 𝔰 𝔶 := h.nice ⟨h.prime, h.locus_le r.unob ⟨nofun, nofun⟩ ⟨h.prime, (sheet_le_all _).trans h.ge, le_rfl⟩, le_rfl⟩
  constructor
  · rintro 𝔰 𝔭 _ sd inn ⟨M, oc, rfl⟩ le ce
    obtain ⟨s, Λ, _, _, _, π, G, ⟨sees, ker, rfl, hG, th⟩, -⟩ := H.at_seed K F (Sh.AutomorphicLocus.chain_of_seed sd) (N sd)
    have fine : TowerConstituents.Fine S 𝔶 π := ⟨ker.ge, _, N sd, fun _ => not_not.1⟩
    have key (I : Ideal Λ) [q : I.IsPrime] {f} (m : f ∈ 𝔞.P 𝔶 (I.comap π)) : G (K.pol f) ∈ I := by
      obtain ⟨k, _, i, hi⟩ := Sh.AutomorphicLocus.exists_field I
      rw [← TowerConstituents.kerOf_eq r (Sh.AutomorphicLocus.nice_under (N sd) (q.comap π) (ker.ge.trans (Ideal.ker_le_comap _)) (Ideal.comap_mono (le_maximalIdeal q.ne_top)))
        (s := i.comp π) (Ideal.ext fun _ => hi _), fine.map r] at m
      refine (hi _).1 ((RingHom.congr_fun (TowerConstituents.ext (f := (i.comp G).comp K.pol) (fun a => ?_) fun l => ?_) f).trans m) <;>
        simp only [RingHom.comp_apply, Sh.AutomorphicLocus.HeckeValueRing.pol, TowerConstituents.ev_C, TowerConstituents.ev_X]
      · exact congrArg i (hG a)
      · obtain ⟨a, c, u, t⟩ := (TowerConstituents.rat r (N sd) l).2
        exact congrArg i (IsUnit.mul_left_cancel (not_not.1 u) ((fine.spec r t).trans (th (Sh.AutomorphicLocus.generatorOperator n 𝔞 (.inl l)) a c t)).symm)
    obtain ⟨V, a, nV, na, k⟩ := sees.alone (H.off r.line inn)
    refine fun f m => K.constituent H.deep (Sh.AutomorphicLocus.w_hecke H.nice.ge) ?_ (r.line.finite H.deep H.nice.prime H.nice.ge) oc (fun z => na (ce ((TowerConstituents.centre_ker M).ge z)))
      (fun i U z => k i U (.inr z)) (fun f m e => nV (e ▸ key _ (le m))) ?_
    · have := H.nice.prime
      have l := le_sup_left.trans H.nice.ge
      have := Sh.AutomorphicLocus.isCNL_quotient_of_sols_le l
      have := Ideal.Quotient.nontrivial_iff.2 H.nice.prime.ne_top
      have : IsLocalHom (Ideal.Quotient.mkₐ (OO W) (Cond.locus {} 𝔶 S)) := ⟨(IsLocalHom.of_surjective (Ideal.Quotient.mk (Cond.locus {} 𝔶 S)) Quot.mk_surjective).1⟩
      exact fun _ m => Ideal.Quotient.eq_zero_iff_mem.1 ((Sh.AutomorphicLocus.sol_dat (Ideal.Quotient.mkₐ (OO W) (Cond.locus {} 𝔶 S)) (l.trans Ideal.mk_ker.ge)).2 m) |> Ideal.mem_comap.2
    · have z : G (K.pol f) = 0 := key ⊥ (by rwa [← ker] at m)
      obtain ⟨a, c, nc, e⟩ := K.frac (K.pol f)
      exact (mul_eq_zero.1 (e.trans (K.ker.2 (ker.le (show π _ = 0 by rw [← hG, ← e, map_mul, z, mul_zero]))))).resolve_left (mt K.ker.1 nc)
  · intro 𝔰 𝔭 sd w ch t
    obtain ⟨_, _, _, _, _, _, _, -, k⟩ := H.at_seed K F (Sh.AutomorphicLocus.chain_of_seed sd) (N sd)
    exact k 𝔭 w.le (sd.inner ⟨w.prime, sd.locus_le r.unob ⟨nofun, nofun⟩ w, w.le⟩ ch t)

end ArtinAllFields.EF.RankInduction₂.Purity₃
