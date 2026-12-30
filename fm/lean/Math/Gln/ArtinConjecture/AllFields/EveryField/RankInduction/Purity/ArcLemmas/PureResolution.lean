import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Purity.ArcLemmas.HeckeEigenlines
import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Purity.ArcLemmas.ScalarCompressions
import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Purity.ThetaDeformationDefs
import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Purity.FaceDefs
noncomputable section
open scoped Classical
namespace ArtinAllFields.EF.RankInduction₂.Purity₃.ArcLemmas.ScalarCompressions
open CategoryTheory IsLocalRing Gal Function
open Pat (OO ultraLimitHom StageIndex₂)
open Ex (OrdinaryComplexParts Unital emap)
open PurityFamilies hiding ev
open scoped Fr
variable {p : ℕ} [Fact p.Prime] {W R B : Type} [CommRing W] [IsScal p W] [Algebra ℤ_[p] W] [CommRing R] [CommRing B] {D : Setting p} {A : D.Cls} {n b : ℕ} {S : D.K.Lev} {𝔱 : ComplexChoices W D}
  {𝔶 Y : Ideal (𝒰 (OO W) D.K n)}

seal Sh.Num.cx Sh.Num.op Sh.Num.sharp Sh.Num.blkWild Sh.Num.ordWild Frame.cxR
set_option maxHeartbeats 600000

theorem of_res {𝔞 𝔞' : LevelAlphabet 𝔱 S} (H : (𝔱.fr n S).HasTheta (𝔞.set n) (hecke (Cond.locus {} 𝔶 S))) {ι : 𝔞.L → 𝔞'.L} (hι : ∀ l, 𝔞'.op n (ι l) = 𝔞.op n l) [IsLocalRing R] [IsLocalRing B]
    {s : 𝒰 (OO W) D.K n →+* ResidueField R} (hs : Cond.locus {} 𝔶 S ≤ RingHom.ker s) {g : 𝕋 (OO W) D.K n →+* R} (ov : ∀ r, (residue R).comp g r = s (data _ _ n r))
    (kg : rel₀ _ n S ⊔ relWt _ n (blk D b) ≤ RingHom.ker g) (M : GeometricPointModule R 𝔞'.L) (inj : Injective M.g) {τ} (h : 𝔞'.OccursInTower τ (M.on (M.g.comp g) M.ρ))
    (le : kerOf M.g (M.ρ ∘ ι) ≤ kerOf (residue R) (𝔞.val 𝔶 s)) {ρ} {f : B →+* R} {e I θ val} (comm : f.comp ρ = g.comp (𝔱.fr n S).ι)
    (res : ((𝔱.fr n S).cxR τ ρ).Resolves e (Sh.top (n + 1) 𝔱.𝔫.K) I val) (un : Unital ((𝔱.fr n S).monos (𝔞.set n) : Set ((𝔱.fr n S).Ops 𝔱.𝔫)) θ e)
    (th₀ : ∀ T ∈ (𝔱.fr n S).monos (𝔞.set n), (𝔱.fr n S).ThVal (hecke (Cond.locus {} 𝔶 S)) ((residue R).comp g) T (residue R (f (θ T))))
    (th : ∀ T ∈ (𝔱.fr n S).polys (𝔞.set n), (𝔱.fr n S).ThVal (hecke (Cond.locus {} 𝔶 S)) ((residue R).comp g) T (residue R (f (val T)))) :
    ∃ (val : _) (e : Pol R 𝔞.L), 𝔞.Deforms 𝔶 b τ s g val ∧ 𝔞.Cuts τ g val ∧ ev (residue R) (𝔞.val 𝔶 s) e ≠ 0 ∧ ∀ w,
      ev M.g (M.ρ ∘ ι) e * FreeMonoid.lift M.ρ w * ev M.g (M.ρ ∘ ι) e = M.g (val (FreeMonoid.lift (𝔞'.op n) w)) • ev M.g (M.ρ ∘ ι) e := by
  have k : hecke (Cond.locus {} 𝔶 S) ≤ RingHom.ker ((residue R).comp g) := fun r m => (ov r).trans (hs m)
  have U (T) (m) := exists_theta_fraction_of_thetaValue hs ov (th T m)
  have key := ScalarCompressions.of_sub res M inj ((𝔱.fr n S).cxR_baseChange τ ρ (M.g.comp f)) (Frame.exists_ringHom_cxR_op ..) (𝔞'.op n) (fun a : HIx S => 𝔱.𝔫.hecke _ S _ a.1.1.1 a.2) (fun a => g ((uT _ _ n).rev a.1.1 a.2))
    (by rw [RingHom.comp_assoc, comm, ← RingHom.comp_assoc, complexWithOperators_comp_eq]; exact h.2) le un (fun T => residue R (f (val T))) (fun T m => (th₀ T m).unique k (th T (Frame.monos_le m))) ((th _ (Subring.one_mem _)).unique k H.one)
    fun T m T' m' => (th _ (Frame.monos_le (Submonoid.mul_mem _ m m'))).unique k (H.mul (Frame.monos_le m) (Frame.monos_le m') (th _ (Frame.monos_le m)) (th _ (Frame.monos_le m')))
  obtain ⟨z, eig, Q, hQ⟩ := key fun T m => by
    have l : T ∈ (𝔱.fr n S).polys (𝔞.set n) := Frame.monos_le (Submonoid.subset_closure m)
    obtain ⟨x, rfl⟩ | ⟨v, i, rfl⟩ := m
    · obtain ⟨a, c, u, t, e⟩ := Classical.epsilon_spec (p := fun r => ∃ a b, IsUnit (s b) ∧ (𝔱.fr n S).ThU (Cond.locus {} 𝔶 S) (𝔞.op n x) a b ∧ s b * r = s a) ⟨_, (U _ l).1⟩
      exact .inl ⟨x, hι x, u.mul_left_cancel (e.trans ((U _ l).2 a c t).symm)⟩
    by_cases m : v ∈ S.primes
    · have z := H.linear.1 0 0
      rw [add_zero, left_eq_add] at z
      exact .inr (.inl ⟨funext fun _ => if_pos ⟨v, m, rfl⟩, (th _ (Subring.zero_mem _)).unique k ⟨0, 1, by rw [Frame.Th, z, mul_zero, map_zero], by simp⟩⟩)
    have w : ¬ Wild v := fun w => m (S.mem_primes.2 (S.isLevel.2 w))
    exact .inr (.inr ⟨(⟨⟨v, w⟩, m⟩, i), rfl, (th _ l).unique k (H.hecke (v := ⟨v, w⟩) m i)⟩)
  have supp (T) (m : T ∈ (emap f e).support) : T ∈ (𝔱.fr n S).polys (𝔞.set n) := Frame.monos_le (un.supp T (Finsupp.support_mapRange m))
  have o := on_of H.letter supp (res.vec z ((𝔱.fr n S).cxR_baseChange τ ρ f)) comm.symm fun v m i => (eig (⟨v, m⟩, i)).symm
  exact ⟨_, Q, ⟨ov, kg, ⟨o.1, o.2.imp fun _ h => h.2⟩, fun T m => (U T m).2⟩, ⟨_, o, supp⟩, hQ⟩

end ArtinAllFields.EF.RankInduction₂.Purity₃.ArcLemmas.ScalarCompressions
