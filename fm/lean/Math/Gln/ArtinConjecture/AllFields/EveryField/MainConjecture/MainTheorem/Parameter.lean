import Gln.ArtinConjecture.AllFields.EveryField.MainConjecture.Thin.Main
import Gln.ArtinConjecture.AllFields.EveryField.MainConjecture.Removal
import Gln.ArtinConjecture.AllFields.EveryField.LocalAtP.ParallelSolutions.FreenessAtPrimes
noncomputable section
open scoped Classical
namespace ArtinAllFields.EF.MC.Mn
open ArtinSoluble hiding eps
open ArtinSoluble.CA IsLocalRing RankInduction₂ Function
open Gal (frob wildLev Wild GPt Mat toMat)
open RingHom (ker mem_ker)
open LocalAtP
variable {p n : ℕ} [Fact p.Prime] {O R Λ σ : Type} [CommRing O] [IsScal p O] [CommRing R] [CommRing Λ] {D : Setting p} {S : D.K.Lev}

theorem sep_of {k k' : Type} [Field k] [Field k'] (t) (y : Mat n R) (f : R →+* k) (g : R →+* k') (le : ∀ a, g a = 0 → f a = 0)
    (h : (toMat (f ∘ t) (y.map f)).charpoly.Separable) : (toMat (g ∘ t) (y.map g)).charpoly.Separable := by
  rw [← Gal.map_toMat, Matrix.charpoly_map, LocalAtP.TwistedMatrixFreeness.sep_iff (Matrix.charpoly_monic _)] at h ⊢
  exact mt (le _) h

theorem toMat_chart (t) (l : Empty → R) (η) (y : Mat n R) :
    toMat t (1 + ∑ i : Fin (n + 1), η i • (scaledMul 0 t l (y - 1))^[i] 1) = 1 + Polynomial.aeval (toMat t y - 1) (poly (R := R) η) := by
  simp only [dmul_zero_exp_eq_omul, iterate_omul_one_eq_opow, ← Gal.Ot.mat_of]
  simp [-Gal.Ot.mat_of, poly, Gal.Ot.of_opow, ← Algebra.smul_def]

theorem blk_ideal [Algebra O R] (P : Loc D.K n R) : (blk D (n + 1)).ideal O P = Cond.ideal O {} P := by
  refine congrArg Ideal.span (Set.ext fun r => ⟨?_, ?_⟩) <;> rintro (_ | ⟨v, g, i, k, o⟩ | ⟨v, g, i⟩ | ⟨v, g, j, t⟩ | ⟨v, g, i, h, e⟩ | ⟨_, ⟨⟩⟩ | ⟨_, _, _, _, _, ⟨⟩, _⟩ |
    ⟨_, _, _, _, ⟨⟩⟩ | ⟨_, _, _, _, ⟨⟩⟩ | ⟨_, ⟨⟩⟩)
  exacts [.w, .tri v g i k o, .chr v g i, .tors v g j t, absurd (FlaggedLoci.blk_wt.1 e).1.2.1 i.2.not_ge, .w, .tri v g i k o, .chr v g i, .tors v g j t, nomatch e]

theorem parallelLocus_blk (𝔭 : Ideal (PlainUniversalRing O D Empty n)) : parallelLocus 0 𝔭 (blk D (n + 1)) S = parallelLocus 0 𝔭 {} S := by
  simp only [parallelLocus, conditionSolutionIdeal, FlaggedLoci.diag_ideal, blk_ideal]

theorem dim_of_finite {π : R →+* Λ} (h : π.Finite) : ringKrullDim Λ = ringKrullDim (R ⧸ ker π) :=
  ringKrullDim_eq_of_isIntegral π.kerLift (RingHom.Finite.of_comp_finite (f := Ideal.Quotient.mk (ker π)) h).to_isIntegral π.kerLift_injective

variable [Algebra O Λ]

theorem map_dat (π : PlainUniversalRing O D Empty n →ₐ[O] Λ) : (uT O D.K n).map (π.comp ((uP O D Empty n).dat.hom O)) = ((uP O D Empty n).map π).dat :=
  (congrArg (Dat.map π) (Dat.map_hom (O := O) (RankInduction₂.Rep.dat_mem (P := (uP O D Empty n).toSol) fun a => Pl.uP_mem' (.inl a)))).trans (Sol.dat_map _ π.toRingHom).symm

variable [IsCNL R] [IsCNL Λ]

include p in
theorem rad_eq (π : Ser O σ →ₐ[O] Λ) [IsLocalHom π] (fin : π.toRingHom.Finite) (φ : R →+* Λ) [IsLocalHom φ] (h : ∀ c, π (Ser.X O c) ∈ (maximalIdeal R).map φ) :
    ((maximalIdeal R).map φ).radical = maximalIdeal Λ := by
  have := ThinLocus.local_alg π
  have hp : (p : R) ∈ maximalIdeal R := fun u => map_nonunit (algebraMap O Λ) _ (IsScal.p_mem (p := p)) (by rw [map_natCast, ← map_natCast φ]; exact u.map φ)
  rw [Ideal.radical_eq_sInf]
  refine le_antisymm (sInf_le ⟨Ideal.map_le_iff_le_comap.2 (map_nonunit φ), inferInstance⟩) (le_sInf fun Q ⟨l, _⟩ =>
    (eq_maximalIdeal (isMaximal_of_map_le fin.to_isIntegral (Ideal.map_le_iff_le_comap.2 fun r m => ?_))).ge)
  have a : Ideal.span (Set.range (Ser.X O)) ≤ Q.comap π.toRingHom := Ideal.span_le.2 (Set.range_subset_iff.2 fun c => l (h c))
  have b : (Q.comap (algebraMap O Λ)).IsMaximal := IsPrime.to_maximal_ideal <| (Submodule.ne_bot_iff _).2
    ⟨p, by simpa using l (Ideal.mem_map_of_mem φ hp), Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero⟩
  refine (Submodule.sub_mem_iff_left _ ?_).1 (a (Ser.sub_const_mem r))
  exact Set.mem_of_eq_of_mem (s := (Q : Set Λ)) (π.commutes _) ((eq_maximalIdeal b).ge (Ser.mem_max_iff.1 m))

theorem exists_emb [IsDomain R] [IsDomain Λ] [Algebra ℤ_[p] R] {P : Pl D Empty n R} {Z} {π : PlainUniversalRing O D Empty n →ₐ[O] Λ} [IsLocalHom π] (z : IsZForm S (ker π) P Z)
    (fin : π.toRingHom.Finite) (ge : conditionSolutionIdeal O 0 D.F {} S ≤ ker π) {A : D.Cls} {𝔭} (big : IsBig 0 A 𝔭) (le : ker π ≤ 𝔭) (lev : D.IsLevel A.set S) :
    ∃ φ : R →+* Λ, Injective φ ∧ IsLocalHom φ ∧ (uP O D Empty n).map π = P.map φ ∧ ((maximalIdeal R).map φ).radical = maximalIdeal Λ ∧
      ringKrullDim Λ = ringKrullDim R ∧ { Z.dat D.K with η := P.η } = P.dat ∧ ⇑(Z.rep D.K) = P.mat ∧ ∀ v : TamePrime D.K, v.1 ∈ S.primes →
      Z.rep D.K (Gal.tau v.1) = 1 + Polynomial.aeval (Z.rep D.K (frob v.1) - 1) (poly (P.η v)) ∧
      ((Z.rep D.K (frob v.1)).charpoly.map (algebraMap R (FractionRing R))).Separable := by
  obtain ⟨φ, inj, lo, co⟩ := ThinLocus.local_emb z
  have e : (uP O D Empty n).map π = P.map φ := Pl.co_inj.2 fun c => by rw [ThinLocus.co_uP, Pl.co_map, co]
  have g := (ThinLocus.good_iff π).1 ge
  rw [e] at g
  have w : P.w = 0 := inj (g.w.trans φ.map_zero.symm)
  have x a : (P.x a).y = P.r a := Matrix.map_injective inj (congrArg Gal.El.y (g.pl.x a))
  have rep a : Z.rep D.K a = toMat P.t (P.r a) := by rw [z.isRep.rep_apply, z.t, z.x]
  refine ⟨φ, inj, lo, e, rad_eq π fin φ fun c => co c ▸ Ideal.mem_map_of_mem φ (z.small c), (dim_of_finite fin).trans z.dim.symm,
    Dat.ext w.symm (funext₂ fun v => (z.j v).2) rfl (by simp only [MC.Rep.dat, Sol.dat, Sol.mat, x, z.t, z.x]), funext fun a => by rw [rep, Sol.mat, x], fun v m => ⟨?_, ?_⟩⟩
  · rw [rep, rep, ← toMat_chart _ P.l]
    exact congrArg _ (Matrix.map_injective inj ((g.pl.chart v).trans (map_chart φ _ _).symm))
  have sc {k : Type} [CommRing k] (l : Empty → k) (y : Mat n k) : scale 0 l y = y := by ext; simp [scale]
  have s := big.sep v ((lev.mem _ (S.mem_primes.1 m)).resolve_left v.2)
  rw [Pl.charpoly, sc] at s
  have := big.prime
  let i := algebraMap Λ (FractionRing Λ)
  have s : (toMat (i ∘ ((uP O D Empty n).map π).t) ((((uP O D Empty n).map π).r (frob v.1)).map i)).charpoly.Separable :=
    sep_of (uP O D Empty n).t ((uP O D Empty n).r (frob v.1)) (LocalAtP.TwistedMatrixFreeness.toFrac 𝔭) (i.comp π.toRingHom)
      (fun a z => LocalAtP.TwistedMatrixFreeness.toFrac_eq_zero.2 (le (IsFractionRing.to_map_eq_zero_iff.1 z))) s
  rw [e] at s
  rw [rep, ← Matrix.charpoly_map, Gal.map_toMat]
  exact sep_of _ _ (i.comp φ) _ (fun a z => by rw [IsFractionRing.to_map_eq_zero_iff.1 z, map_zero]) s

end ArtinAllFields.EF.MC.Mn
