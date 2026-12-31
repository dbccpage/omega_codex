import Gln.ArtinConjecture.AllFields.EveryField.ParallelLoci.FiniteHeckeLoci.HeckeRingFiniteness
import Gln.ArtinConjecture.AllFields.EveryField.ParallelLoci.FiniteHeckeLoci.SpacedWeights
import Gln.ArtinConjecture.AllFields.EveryField.ParallelLoci.ParallelWeights
import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.Scalar
noncomputable section
namespace ArtinAllFields.EF.ParallelLoci
open ArtinSoluble ArtinSoluble.CA IsLocalRing Gal RankInduction₂ LocalAtP
open Pat (OO)
variable {p n : ℕ} [Fact p.Prime] {W R : Type} [CommRing W] [IsScal p W] [CommRing R] [IsCNL R] {D : Setting p} {S : D.K.Lev}

theorem hecke_lifts {𝔮 : Ideal (𝒰 W D.K n)} {𝔓} (l : LocalAtP.Lifts 𝔮 𝔓) : RankInduction₂.hecke 𝔮 = 𝔓.comap ((uP W D Empty n).dat.hom W) := by
  have u (a) : (uP W D Empty n).toSol.co a ∈ maximalIdeal _ := LocalAtP.Pl.uP_mem' (.inl a)
  have key {σ} (P : RankInduction₂.Sol D.K n (Ser W σ)) (m : ∀ a, P.co a ∈ maximalIdeal _) (l : Empty → _) :
      ((plain P l).hom W).comp ((uP W D Empty n).dat.hom W) = P.dat.hom W := by
    refine (Dat.hom_map _).symm.trans (congrArg _ ?_)
    show ((uT W D.K n).map ((uP W D Empty n).dat.hom W)).map ((plain P l).hom W).toRingHom = _
    rw [Dat.map_hom (RankInduction₂.Rep.dat_mem u), ← Sol.dat_map]
    exact congrArg (·.dat) (LocalAtP.Pl.map_hom (O := W) (P := plain P l) (LocalAtP.Pl.plain_mem m nofun))
  have := congrArg (Ideal.comap ((uP W D Empty n).dat.hom W)) l
  rwa [Ideal.comap_comapₐ, Ideal.comap_comapₐ, plainToLadder, LocalAtP.toK, key _ RankInduction₂.Rep.universalSolution_coord_mem_maximalIdeal, key _ u] at this

namespace FiniteHeckeLoci
theorem exists_point {I : Ideal (𝒰 W D.K n)} [q : I.IsPrime] (le : sols W n S ≤ I) :
    ∃ (R : Type) (_ : CommRing R) (_ : Algebra W R) (_ : IsCNL R) (_ : IsDomain R) (f : 𝒰 W D.K n →ₐ[W] R), IsLocalHom f ∧ RingHom.ker f = I :=
  ⟨_, _, _, isCNL_of_surjective_of_nontrivial _ (Ideal.Quotient.factor_surjective le), inferInstance, Ideal.Quotient.mkₐ W I,
    ⟨(IsLocalHom.of_surjective (Ideal.Quotient.mk I) Ideal.Quotient.mk_surjective).1⟩, I.mk_ker⟩

theorem rel_le {I : Ideal (𝒰 W D.K n)} (q : I.IsPrime) (le : sols W n S ≤ I) : rel₀ W n S ≤ RankInduction₂.hecke I := by
  obtain ⟨R, _, _, _, _, f, _, rfl⟩ := exists_point le
  have s := (sols_le_ker f).1 le
  have := RankInduction₂.Rep.local_comp f (data W D.K n)
  refine (rel₀_le_ker (f.comp (data W D.K n))).2 (show (∀ v i, RankInduction₂.IsChar fun g => f (((uT W D.K n).map (data W D.K n)).δ v g i)) ∧
    ∀ v : TamePrime D.K, v.1 ∉ S.primes → ∀ i, f (((uT W D.K n).map (data W D.K n)).η v i) = 0 from ?_)
  rw [map_data]; exact ⟨s.chr, fun v h => congrFun (s.η_zero v h)⟩

theorem δ_fibre (k : WildPrime D.K → ℕ → ℤ) (v : WildPrime D.K) (g : Dec v.1) (i : Fin (n + 1)) (m : g.1.1 ∈ v.1.place.I) : (uT W D.K n).δ v g i - epow W g.1 (k v i.1) ∈ ParallelLoci.fibre W n k :=
  Ideal.mem_sup_left (Ideal.subset_span ⟨v, g, i, _, rfl, m, rfl⟩)

theorem η_fibre (k v i) : (uT W D.K n).η v i ∈ ParallelLoci.fibre W n k := Ideal.mem_sup_right (Ideal.subset_span ⟨v, i, rfl⟩)

theorem radical_max {J : Ideal (𝕋 W D.K n)} (ne : J ≠ ⊤) (w : (uT W D.K n).w ∈ J) (k)
    (h : ∀ 𝔮 ≥ J, 𝔮.IsPrime → ↑p ∈ 𝔮 → (∀ a, IsWt a → Ser.X _ a ∈ 𝔮) → 𝔮.IsMaximal) : (J ⊔ ParallelLoci.fibre W n k ⊔ .span {(p : 𝕋 W D.K n)}).radical.IsMaximal := by
  have δ {I : Ideal (𝕋 W D.K n)} (hp : ↑p ∈ I) (v g i h) : (uT W D.K n).δ v g i - epow W g.1 h ∈ I ↔ Ser.X W (.par (.δ v g i)) ∈ I := by
    simp only [← Ideal.Quotient.eq_zero_iff_mem, map_natCast] at hp ⊢
    rw [map_sub, show Ideal.Quotient.mk I (epow W g.1 h) = 1 from RankInduction₂.Rep.epow_eq_one (O := W) D.K hp g.1 h]
    rw [show (uT W D.K n).δ v g i = 1 + Ser.X W (.par (.δ v g i)) from rfl, RingHom.map_add, RingHom.map_one, add_sub_cancel_left]
  have hp : (p : 𝕋 W D.K n) ∈ maximalIdeal _ := Ser.mem_max_iff.2 (by rw [map_natCast]; exact IsScal.p_mem)
  convert maximalIdeal.isMaximal (𝕋 W D.K n)
  refine le_antisymm ((Ideal.IsPrime.radical_le_iff inferInstance).2 (sup_le (sup_le (le_maximalIdeal ne)
    (sup_le (Ideal.span_le.2 ?_) (Ideal.span_le.2 ?_))) ((Ideal.span_singleton_le_iff_mem _).2 hp))) ?_
  · rintro _ ⟨v, g, i, h, -, -, rfl⟩; exact (δ hp ..).2 (Ser.X_mem _)
  · rintro _ ⟨v, i, rfl⟩; exact Ser.X_mem _
  rw [Ideal.radical_eq_sInf]
  refine le_sInf fun 𝔮 ⟨l, q⟩ => ?_
  rw [sup_le_iff, sup_le_iff, Ideal.span_singleton_le_iff_mem] at l
  refine (eq_maximalIdeal (h 𝔮 l.1.1 q l.2 ?_)).ge
  rintro _ (_ | ⟨v, a, i, m⟩ | ⟨v, i⟩)
  exacts [l.1.1 w, (δ l.2 ..).1 (l.1.2 (δ_fibre k v a i m)), l.1.2 (η_fibre k v i)]

def Full (b : ℕ) (J : Ideal (𝕋 W D.K n)) : Prop := ∀ k : WildPrime D.K → ℕ → ℤ, (∀ v i, k v i = (if up v.1 then 1 else -1) * k (base D v) i) →
  (∀ v i h, (RankInduction₂.blk D b).wt v i = some h → k v i = h) → IsCNL (𝕋 W D.K n ⧸ J) → (J ⊔ ParallelLoci.fibre W n k ⊔ .span {(p : 𝕋 W D.K n)}).radical.IsMaximal →
  ∃ 𝔷 ≥ J ⊔ ParallelLoci.fibre W n k, 𝔷.IsPrime ∧ (p : 𝕋 W D.K n) ∉ 𝔷

theorem multiplicitySumUpperBound_of_full [IsDomain R] [Algebra (OO W) R] [Algebra ℤ_[p] R] (zp : ∀ a, algebraMap ℤ_[p] R a = algebraMap _ R (padicIntHom p (OO W) a)) (dp : S.IsDeep)
    (f : 𝒰 (OO W) D.K n →ₐ[OO W] R) [IsLocalHom f] {𝔠 : RankInduction₂.Cond D.K} (le : 𝔠.all (OO W) n S ≤ RingHom.ker f) {b} (full : Full b (RankInduction₂.hecke (RingHom.ker f)))
    (𝔣 : RankInduction₂.Frame W n S) (𝔫 : Sh.Num D.K) : letI e := MC.eig 𝔣 (f.comp (data (OO W) D.K n)).toRingHom
    𝔫.MultiplicityLowerBound e ⊥ → 𝔫.MultiplicitySumUpperBound ⊤ e ⊥ ∧ 𝔫.MultiplicitySumUpperBound ⊥ e ⊥ := by
  obtain ⟨P, -, -, rep, dat, -⟩ := Sh.SolutionCorrespondence.exists_rep f le
  have rel := rel_le (RingHom.ker_isPrime f) (le_sup_left.trans le)
  have w : (uT (OO W) D.K n).w ∈ RankInduction₂.hecke (RingHom.ker f) := le (Ideal.mem_sup_right (Ideal.subset_span
    (Set.mem_of_eq_of_mem (congrArg (·.w) (map_data (O := OO W) (F := D.K) (n := n))) RankInduction₂.Cond.Eqn.w)))
  have lo := RankInduction₂.Rep.local_comp f (data (OO W) D.K n)
  rw [show RankInduction₂.hecke (RingHom.ker f) = RingHom.ker (f.comp (data (OO W) D.K n)).toRingHom from rfl] at rel w full
  generalize f.comp (data (OO W) D.K n) = g at *
  intro r
  have : IsLocalHom g.toRingHom := ⟨lo.1⟩
  obtain ⟨_, max⟩ := finite 𝔣 𝔫 g rel dp r
  obtain ⟨k, sp, gap, par, wt⟩ := exists_spaced D 𝔫 n b
  have ne := RingHom.ker_ne_top g.toRingHom
  obtain ⟨𝔷, ge, _, h0⟩ := full (k ·) par wt (Ser.isCompleteNoetherianLocal_series_quotient ne) (radical_max ne w _ max)
  obtain ⟨A, _, _, q, _, su, e⟩ := exists_quot ne
  obtain ⟨φ, _, c⟩ := exists_factor su g.toRingHom e.le
  have l : RingHom.ker q ≤ 𝔷 := e.le.trans (le_sup_left.trans ge)
  have := Ideal.map_isPrime_of_surjective su l
  have mem {x y} (m : x ∈ ParallelLoci.fibre (OO W) n fun v : WildPrime D.K => k v) (h : y = g x) : y ∈ φ '' 𝔷.map q :=
    ⟨q x, Ideal.mem_map_of_mem _ (ge (Ideal.mem_sup_right m)), (RingHom.congr_fun c x).trans h.symm⟩
  refine 𝔫.poor_top_and_poor_bot_of_parallel_weights φ ((injective_iff_map_eq_zero φ).2 (su.forall.2 fun x h => e.ge (c ▸ h))) dp rep (Sh.SolutionCorrespondence.eig_of 𝔣 g.toRingHom dat rel) r
    (𝔷 := 𝔷.map q) ?_ (fun v i => mem (η_fibre _ ⟨v.1.1, v.2⟩ i) (by rw [Sh.SolutionCorrespondence.eig_datum]; exact congrArg g (𝔣.η v i))) sp (fun v _ i j => gap v i j)
    fun v w a m i => mem (δ_fibre _ ⟨v, w⟩ ⟨a, Place.I_le_D _ m⟩ i m) ?_
  · rwa [← map_natCast q, ← Ideal.mem_comap, Ideal.comap_map_of_surjective' q su, sup_of_le_left l]
  · rw [map_sub, epow, g.commutes, zp]; exact congrArg (· - _) (dat.δ ⟨v, w⟩ ⟨a, Place.I_le_D _ m⟩ i).symm

end ArtinAllFields.EF.ParallelLoci.FiniteHeckeLoci
