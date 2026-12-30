import Gln.ArtinConjecture.AllFields.EveryField.LocalAtP.ParallelSolutions.ParallelLoci
import Gln.ArtinConjecture.AllFields.EveryField.ParallelLoci.ParallelWeights.HeckeFibre
noncomputable section
namespace ArtinAllFields.EF.ParallelLoci
open ArtinSoluble ArtinSoluble.CA Gal RankInduction₂ LocalAtP Filter
variable {p : ℕ} [Fact p.Prime] {O : Type} [CommRing O] [IsScal p O] {D : Setting p} {A : D.Cls}

variable (O) in
def fibre (n : ℕ) (k : WildPrime D.K → ℕ → ℤ) : Ideal (𝕋 O D.K n) :=
  relWt O n { wt := fun v i => some (k v i) } ⊔ .span {r | ∃ v i, r = (uT O D.K n).η v i}

namespace ParallelWeights
open LocalAtP.Lo IsLocalRing
open scoped Classical
variable {n b : ℕ} {S : D.K.Lev} {𝔭 : Ideal (PlainUniversalRing O D Empty n)} {E : Scal O} (f : PlainUniversalRing O D Empty n →ₐ[O] E.Λ) [lf : IsLocalHom f] [Algebra O E.κ]
  [IsScalarTower O E.Λ E.κ] (L : IsLocus 𝔭 (RankInduction₂.blk D b) S (RingHom.ker f))

theorem span_map {K K' G : Type} [CommRing K] [CommRing K'] (ι : K →+* K') (r : G → Mat n K) (s : Submodule.span K (.range r) = ⊤) :
    Submodule.span K' (.range fun g => (r g).map ι) = ⊤ := by
  let F : Mat n K →ₛₗ[ι] Mat n K' := ⟨⟨(·.map ι), fun _ _ => by ext; simp⟩, fun _ _ => by ext; simp⟩
  have le : ⊤ ≤ (Submodule.span K' (.range fun g => (r g).map ι)).comap F := by
    rw [← s, Submodule.span_le]; rintro _ ⟨g, rfl⟩; exact Submodule.mem_comap.2 (Submodule.subset_span ⟨g, rfl⟩)
  exact (Submodule.eq_top_iff_forall_basis_mem (Matrix.stdBasis ..)).2 fun ⟨i, k⟩ => by simpa [F, Matrix.stdBasis_eq_single] using le (x := .single i k 1) trivial

include L

theorem generic (big : IsBig 0 A 𝔭) (lev : D.IsLevel A.set S) : Generic A O E.Λ S b ((uP O D Empty n).map (bar f)) := by
  have q := L.min.1.1
  have le := L.min.1.2
  have z {r} : bar f r = 0 ↔ r ∈ RingHom.ker f := FaithfulSMul.algebraMap_eq_zero_iff ..
  have pm : (p : E.Λ) ∈ maximalIdeal _ := by simpa using map_nonunit (algebraMap O E.Λ) _ (IsScal.p_mem (p := p))
  have fam : TwistedMatrixFreeness.Fam 0 D.F S ((uP O D Empty n).map f) := ⟨isAssociativeExponents_zero, .inr rfl, pm, (std.plainSolutionIdeal_le f).1 (le_sup_left.trans le), fun g i k => Pl.uP_mem f (.inr (.inr (g, i, k)))⟩
  replace big := big.mono q L.le
  obtain ⟨ι, e⟩ : ∃ ι : FractionRing (_ ⧸ RingHom.ker f) →+* E.κ, ∀ r, ι (algebraMap _ _ (Ideal.Quotient.mk (RingHom.ker f) r)) = bar f r :=
    ⟨IsFractionRing.lift (RingHom.lift_injective_of_ker_le_ideal (f := bar f) (RingHom.ker f) (fun _ => z.2) fun _ => z.1), fun _ => IsFractionRing.lift_algebraMap ..⟩
  replace e : (atP (RingHom.ker f)).map ι = (uP O D Empty n).map (bar f) := congrArg (Pl.map · (uP O D Empty n)) (funext e)
  refine ⟨⟨fun j => Ne.isUnit fun h => (L.t_mem j).1 (z.1 h)⟩, pm, lev, fam.sol.map isAssociativeExponents_zero (algebraMap E.Λ E.κ) (fun c => c.map (Algebra.linearMap E.Λ E.κ)) (isAssociativeExponents_zero.units (Pl.uP_mem f)).j,
    (ideal_le_ker ((IsScalarTower.toAlgHom O E.Λ E.κ).comp f)).1 fun r h => z.2 (le (Ideal.mem_sup_right h)), fun g m e => 
      (congrArg (Matrix.map · (algebraMap E.Λ E.κ)) (fam.unr ⟨g, g.2, e⟩ m)).trans (by simp),
    fun v => ((isAssociativeExponents_zero.units (Pl.uP_mem f)).j v).map (f := algebraMap E.Λ E.κ), by rw [← e]; exact span_map ι _ big.span_atP_eq_top, fun v a => ?_, fun v i k l => ?_⟩
  · have k {K : Type} [CommRing K] (ι : K →+* E.κ) (Q : Pl D Empty n K) (g) : (toMat (Q.map ι).t ((Q.map ι).r g)).charpoly = (Q.charpoly 0 g).map ι := by
      rw [Pl.charpoly, ← Matrix.charpoly_map, map_toMat, show scale 0 Q.l (Q.r g) = Q.r g by ext; simp [scale]]; rfl
    rw [← e, k]; exact (big.sep v a).map
  by_contra! eq
  have c : IsPar (RankInduction₂.blk D b) n := par_blk
  have m (g) : ((uL O D.K n).c v.1 g).y k k - ((uL O D.K n).c v.1 g).y i i ∈ sat ((RankInduction₂.blk D b).loc O n) ((RankInduction₂.blk D b).diag.loc O n) := by
    have a (i) : plainLocalToUniversal O D Empty n (((uQ O D Empty n).c v.1 g).y i i) = ((uP O D Empty n).c v.1 g).y i i := 
      congrArg (fun P : RankInduction₂.Loc D.K n (PlainUniversalRing O D Empty n) => (P.c v.1 g).y i i) (map_plainLocalToUniversal (O := O))
    have r (i) : ret O D n (((uQ O D Empty n).c v.1 g).y i i) = ((uL O D.K n).c v.1 g).y i i :=
      (congrArg (fun P : RankInduction₂.Loc D.K n (𝕃 O D.K n) => (P.c v.1 g).y i i) (map_ret (O := O))).trans (congrFun₂ (par_base (y := ys (uL O D.K n)) v.2 g) i i)
    obtain ⟨u, x, y⟩ := (mem_sat (Lo.prime_diag c)).1 (L.comap.le (x := ((uQ O D Empty n).c v.1 g).y k k - ((uQ O D Empty n).c v.1 g).y i i)
      (by rw [Ideal.mem_comap, map_sub, a, a, ← z, map_sub, sub_eq_zero]; exact (eq g).symm))
    rw [ploc_eq_comap_ret c.diag] at x
    rw [ploc_eq_comap_ret c, Ideal.mem_comap, map_mul, map_sub, r, r] at y
    exact Ideal.subset_span ⟨_, x, y⟩
  obtain ⟨g, h, ne⟩ := FlaggedLoci.exists_commutatorEntry_notMem_sat (O := O) c.toValid D.f1 (fun v => lt_of_lt_of_le (by positivity) (D.le_locDeg (M := D.K.K) inf_le_right D.K_le_F v.2)) (v := v.1) rfl id
    (i := k) (k := i) (by simpa [Out, v.isUp])
  exact ne (sub_mem (Ideal.mul_mem_right _ _ (m g)) (Ideal.mul_mem_left _ _ (m h)))

omit L in
theorem map_dat {R : Type} [CommRing R] (g : PlainUniversalRing O D Empty n →+* R) : (uT O D.K n).map (fun r => g ((uP O D Empty n).dat.hom O r)) = ((uP O D Empty n).map g).dat :=
  (congrArg (Dat.map g) (Dat.map_hom (O := O) (RankInduction₂.Rep.dat_mem fun a => Pl.uP_mem' (.inl a)))).trans (RankInduction₂.Rep.dat_map _ g).symm

variable {T : Type} [CommRing T] [IsCNL T] [Algebra O T] [Algebra T E.Λ] [Algebra T E.κ] [IsScalarTower T E.Λ E.κ] [IsScalarTower O T E.κ] [FaithfulSMul T E.κ]
  (q : 𝕋 O D.K n →ₐ[O] T) (onto : Function.Surjective q) (hq : ∀ r, algebraMap T E.Λ (q r) = f ((uP O D Empty n).dat.hom O r))
  (G : Generic A O E.Λ S b ((uP O D Empty n).map (bar f)))
include onto hq G

theorem exists_der {h} (hh : h ∈ G.Z) (hc : h ⟨_, D.c_mem⟩ = 0) (o : ∀ v : BaseWildPrime D, ∃ x, G.Ord h v x) :
    ∃ d : Derivation O T E.κ, (∃ M : Submodule E.Λ E.κ, M.FG ∧ ∀ a, d a ∈ M) ∧ ∀ v, d (-q ((uT O D.K n).a v (.last n))) = G.tr h v := by
  obtain ⟨R, e, s, sq, s1, se, mul⟩ : ∃ (R : ArtinLocalAlgebra E.κ) (e : R) (s : R →ₗ[E.κ] E.κ), e * e = 0 ∧ s 1 = 0 ∧ s e = 1 ∧ ∀ a b, s (a * b) = R.r a * s b + s a * R.r b :=
    have : Module.Finite E.κ (DualNumber E.κ) := inferInstanceAs (Module.Finite E.κ (E.κ × E.κ))
    ⟨⟨DualNumber E.κ, TrivSqZeroExt.fstHom ..⟩, DualNumber.eps, TrivSqZeroExt.sndHom .., DualNumber.eps_mul_eps, rfl, rfl, DualNumber.snd_mul⟩
  have : IsScalarTower O E.κ R := .to₁₃₄ O E.Λ E.κ R
  obtain ⟨Q, sol, cond, res, tr⟩ := G.exists_sol sq R.r ⟨fun _ u => Lat.unit_iff_r.2 u.ne_zero⟩ hh hc o
  obtain ⟨x, pt, rfl⟩ := (std.exists_jet f sol res).exists
  have : IsLocalHom x.pt := pt ▸ lf
  have ker (r) (z : f r = 0) : x.f r = 0 := by
    obtain ⟨u, ne, m⟩ := (mem_sat L.min.1.1).1 ((L.smooth _ L.min.1.1 le_rfl L.le L.avoids).2.ge z)
    have : x.f (u * r) = 0 := sup_le ((std.jet_iff x).2 sol) ((ideal_le_ker x.f).2 cond) m
    rwa [map_mul, (Lat.unit_iff_r.2 (by simpa [x.res, pt] using ne)).mul_right_eq_zero] at this
  obtain ⟨φ, k⟩ : ∃ φ : T →ₐ[O] R, ∀ r, φ (q r) = x.f ((uP O D Empty n).dat.hom O r) :=
    ⟨_, AlgHom.liftOfSurjective_apply q onto (x.f.comp ((uP O D Empty n).dat.hom O)) fun r (z : q r = 0) => ker _ ((hq r).symm.trans (by rw [z, map_zero]))⟩
  have r : ∀ a, R.r (φ a) = algebraMap T E.κ a := onto.forall.2 fun a => by rw [k, x.res, pt, ← hq, ← IsScalarTower.algebraMap_apply]
  obtain ⟨M, fg, m⟩ := x.fin
  refine ⟨.mk' (s.restrictScalars O ∘ₗ φ.toLinearMap) fun a b => by simp [mul, r, Algebra.smul_def, mul_comm (s _)],
    ⟨_, fg.map (s.restrictScalars E.Λ), onto.forall.2 fun a => ⟨φ (q a), k a ▸ m _, rfl⟩⟩, fun v => ?_⟩
  have : φ (-q ((uT O D.K n).a v (.last n))) = (x.sol.mat (frob v.1) - 1).trace := by
    rw [map_neg, k, Matrix.trace_eq_neg_charpoly_coeff, Fintype.card_fin]
    exact congrArg (fun d => -d.a v (.last n)) (map_dat x.f.toRingHom)
  refine (congrArg s this).trans ?_
  rw [Matrix.trace_sub, tr, Matrix.trace_one, ← map_natCast (algebraMap E.κ R)]
  simp only [Algebra.algebraMap_eq_smul_one, mul_smul_comm, mul_one, map_sub, map_add, map_smul, s1, se, smul_eq_mul, mul_zero, zero_add, sub_zero]; rfl

theorem main {k : WildPrime D.K → ℕ → ℤ} (pk : ∀ v i, k v i = (if up v.1 then 1 else -1) * k (base D v) i) (bk : ∀ v i h, (RankInduction₂.blk D b).wt v i = some h → k v i = h)
    (max : (RingHom.ker q ⊔ fibre O n k ⊔ .span {(p : 𝕋 O D.K n)}).radical = maximalIdeal _) :
    ∃ 𝔷 ≥ RingHom.ker q ⊔ fibre O n k, 𝔷.IsPrime ∧ (p : 𝕋 O D.K n) ∉ 𝔷 := by
  obtain ⟨m, w, hw⟩ := exists_reps ⟨S, G.lev⟩
  obtain ⟨U, dim, hU⟩ := G.exists_traces ((algebraMap O E.Λ).comp (padicIntHom p O)) hw
  have hd : ((uT O D.K n).map q).map (algebraMap T E.κ) = ((uP O D Empty n).map (bar f)).dat := by
    rw [← map_dat]
    exact congrArg (Dat.map · (uT O D.K n)) (funext fun r => (IsScalarTower.algebraMap_apply T E.Λ E.κ (q r)).trans (congrArg _ (hq r)))
  let x : Var D n b m → 𝕋 O D.K n := Sum.elim (fun ⟨(⟨v, a⟩, i), _⟩ => (uT O D.K n).δ v.1 (inertiaGenerator v.1 a) i - epow O (inertiaGenerator v.1 a).1 (k v i)) fun a => (uT O D.K n).η (w a.1) a.2
  have cut (I : Ideal T) (h : ∀ a, q (x a) ∈ I) : RingHom.ker q ⊔ fibre O n k ≤ I.comap q := by
    refine sup_le (Ideal.ker_le_comap _) (sup_le (Ideal.span_le.2 ?_) (Ideal.span_le.2 ?_))
    · rintro _ ⟨v, g, i, _, ⟨⟩, m, rfl⟩
      rw [SetLike.mem_coe, Ideal.mem_comap, map_sub, FlaggedLoci.map_epow]
      exact G.weight_mem hd pk bk i (fun v a e => by simpa [x] using h (.inl ⟨(⟨v, a⟩, i), e⟩)) v g m
    · rintro _ ⟨v, i, rfl⟩; exact G.chart_mem hd hw (fun j i => h (.inr (j, i))) v i
  have mem : ∀ a, x a ∈ fibre O n k := by
    rintro (⟨⟨⟨v, a⟩, i⟩, _⟩ | a)
    exacts [Ideal.mem_sup_left (Ideal.subset_span ⟨v.1, _, i, _, rfl, (inertiaGenerator_spec₂ v.1).1 a, rfl⟩), Ideal.mem_sup_right (Ideal.subset_span ⟨_, _, rfl⟩)]
  have lq := IsLocalHom.of_surjective q.toRingHom onto
  have co := RankInduction₂.Rep.dat_mem (P := (uP O D Empty n).toSol) fun a => Pl.uP_mem' (.inl a)
  have ld : IsLocalHom ((uP O D Empty n).dat.hom O) := (Ser.isLocalHom_iff _).2 fun a => by rw [Dat.hom, Ser.ev_X co]; exact co a
  have : IsLocalHom (algebraMap T E.Λ) := ⟨onto.forall.2 fun r u => (ld.1 r (lf.1 _ (hq r ▸ u))).map q⟩
  have : IsLocalHom (algebraMap O T) := ⟨fun a u => (AnalyticLocalRing.loc (O := O) (B := 𝕋 O D.K n)).1 a (lq.1 _ (by simpa using u))⟩
  obtain ⟨Q, pr, h, ne⟩ := exists_prime (O := O) (Λ := E.Λ) (p := p) IsScal.p_mem (fun a => q (x a))
    (fun a => map_nonunit q.toRingHom _ (max.le (Ideal.le_radical (Ideal.mem_sup_left (Ideal.mem_sup_right (mem a))))))
    (onto.forall.2 fun r => ⟨Ser.const O r, by simpa using map_nonunit q.toRingHom _ (Ser.sub_const_mem_max r)⟩)
    (fun I h hp => onto.forall.2 fun r m => (Ideal.comap_radical q I).ge
      (Ideal.radical_mono (sup_le (cut I h) (by simpa [Ideal.span_singleton_le_iff_mem])) (max.ge (x := r) fun u => m (u.map q))))
    (fun v => -q ((uT O D.K n).a v (.last n))) U dim fun u m => by obtain ⟨h, a, c, o, rfl⟩ := hU u m; exact exists_der f L q onto hq G a c o
  exact ⟨_, cut Q h, inferInstance, by simpa⟩

end ParallelWeights

theorem exists_weight {n : ℕ} {𝔭 : Ideal (PlainUniversalRing O D Empty n)} {X} (h : IsPBase 0 A 𝔭 X) (hX : DistinguishedWildPrimes D ⊆ X) (b : ℕ) : ∀ᶠ S in far A, ∀ (k : WildPrime D.K → ℕ → ℤ) (J : Ideal (𝕋 O D.K n)),
    (∀ v i, k v i = (if up v.1 then 1 else -1) * k (base D v) i) → (∀ v i h, (RankInduction₂.blk D b).wt v i = some h → k v i = h) →
    J = (parallelLocus 0 𝔭 (RankInduction₂.blk D b) S).comap ((uP O D Empty n).dat.hom O) → IsCNL (𝕋 O D.K n ⧸ J) →
    (J ⊔ fibre O n k ⊔ .span {(p : 𝕋 O D.K n)}).radical.IsMaximal →
    ∃ 𝔷 ≥ J ⊔ fibre O n k, 𝔷.IsPrime ∧ (p : 𝕋 O D.K n) ∉ 𝔷 := by
  obtain ⟨S₀, core⟩ := h.level
  filter_upwards [h.isLocus, far_isLevel] with S L lev k J pk bk e _ max
  specialize L (RankInduction₂.blk D b) Lo.par_blk ((Lo.le_core (fun _ _ _ h => hX (Lo.blk_wt.1 h).1.1) nofun).trans core)
  generalize parallelLocus 0 𝔭 (RankInduction₂.blk D b) S = 𝔓 at L e
  have := L.min.1.1
  have : IsNoetherianRing (_ ⧸ 𝔓) := FlaggedLoci.noeth (le_sup_left.trans L.min.1.2) (have := (Lo.std (D := D) (n := n)).isCNL_quotient_plainSolutionIdeal₂ (O := O) (S := S); inferInstance)
  obtain ⟨E, f, _, rfl, -⟩ := LocalAtP.exists_scal (p := p) (𝔭 := 𝔓) L.p_mem.1 Polynomial.monic_one
  obtain ⟨T, _, _, _, q, onto, rfl⟩ : ∃ (T : Type) (_ : CommRing T) (_ : IsCNL T) (_ : Algebra O T) (q : 𝕋 O D.K n →ₐ[O] T), Function.Surjective q ∧ RingHom.ker q = J :=
    ⟨_ ⧸ J, inferInstance, ‹_›, inferInstance, Ideal.Quotient.mkₐ O J, Ideal.Quotient.mk_surjective, Ideal.mk_ker⟩
  obtain ⟨ι, hι⟩ : ∃ ι : T →ₐ[O] E.Λ, ∀ r, ι (q r) = f ((uP O D Empty n).dat.hom O r) := ⟨_, AlgHom.liftOfSurjective_apply q onto (f.comp ((uP O D Empty n).dat.hom O)) e.le⟩
  let := ι.toRingHom.toAlgebra
  let : Algebra T E.κ := .compHom _ ι.toRingHom
  let : Algebra O E.κ := .compHom _ (algebraMap O E.Λ)
  have : IsScalarTower O E.Λ E.κ := .of_algebraMap_eq' rfl
  have : IsScalarTower T E.Λ E.κ := .of_algebraMap_eq' rfl
  have : IsScalarTower O T E.κ := .of_algebraMap_eq fun a => congrArg (algebraMap E.Λ E.κ) (ι.commutes a).symm
  have : FaithfulSMul T E.Λ := (faithfulSMul_iff_algebraMap_injective ..).2 ((injective_iff_map_eq_zero ι).2 (onto.forall.2 fun r z => e.ge ((hι r).symm.trans z)))
  have := FaithfulSMul.trans T E.Λ E.κ
  exact ParallelWeights.main f L q onto hι (ParallelWeights.generic f L h.toIsBig lev.1) pk bk (IsLocalRing.eq_maximalIdeal max)

end ArtinAllFields.EF.ParallelLoci
