import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Purity.EdgeLemmas.SiteDefs
import Gln.ForMathlib.Compatibility.MemLp
import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Purity.RootNumbering
import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Purity.Clear
import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Purity.Interior
import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Purity.Boundary
import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.NumberedRoots.FlatOffDiscriminant
import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.CorrespondenceLoci
import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.AutomorphicLocus.Diagonal
import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.Words
noncomputable section
open scoped Classical
namespace ArtinAllFields.EF.RankInduction₂.Purity₃.EdgeLemmas
open CategoryTheory IsLocalRing Gal Filter ArtinSoluble.CA
open Pat (OO ultraLimitHom StageIndex₂)
variable {p : ℕ} [Fact p.Prime] {W W₀ R : Type} [CommRing W] [IsScal p W] [Algebra ℤ_[p] W] [CommRing W₀] [Algebra ℤ_[p] W₀] [IsCoef p W₀] [Algebra W₀ W] [CommRing R]
  {D : Setting p} {A : D.Cls} {n b : ℕ} {S : D.K.Lev} {𝔱 : ComplexChoices W D} {𝒪 : OrdTh D.E W₀} {𝔶 𝔰 𝔦 : Ideal (𝒰 (OO W) D.K n)} {C : Cut n} {ν : NumberedSplittingAlgebra (𝔱.fr n S)}

namespace EdgeStalks
open Sh.ChartCharacters (At Chars)
open EisensteinLadder.FlagFilling (ch)
variable {Z G O : Type} [CommRing Z] [CommRing G] [CommRing O]

theorem exists_geo [IsNoetherianRing R] [FFinite p R] (Q : Ideal R) [Q.IsPrime] (hp : (p : R) ∈ Q) :
    ∃ (G : Type) (_ : CommRing G) (_ : IsCNL G) (f : R →+* G), IsAlgClosed (ResidueField G) ∧ ArtinAllFields.IsStalk p f (residue G) ∧ (maximalIdeal G).comap f = Q := by
  obtain ⟨K, _, _, x, rfl⟩ : ∃ (K : Type) (_ : Field K) (_ : IsAlgClosed K) (x : R →+* K), RingHom.ker x = Q :=
    let ⟨L, _, g, e⟩ := Sh.ChartCharacters.exists_field Q
    ⟨AlgebraicClosure L, inferInstance, inferInstance, _, (RingHom.ker_comp_of_injective g (algebraMap L _).injective).trans e⟩
  have : CharP K p := (CharP.charP_iff_prime_eq_zero Fact.out).2 (by simpa using hp)
  obtain ⟨G, _, f, r, h, rfl⟩ := exists_isStalk p x
  have := h.cnl
  have := IsLocalHom.of_surjective r h.surj
  exact ⟨G, _, h.cnl, f, .of_ringEquiv K _ (RingEquiv.ofBijective (ResidueField.lift r) ⟨RingHom.injective _, .of_comp (g := residue G) h.surj⟩).symm,
    ⟨h.cnl, residue_surjective, h.etale, h.flat⟩, congrArg (Ideal.comap f) (ker_eq_maximalIdeal r h.surj).symm⟩

theorem exists_lift [IsNoetherianRing R] (_ : FFinite p R) [IsCNL G] [IsAlgClosed (ResidueField G)] (a : R →+* G) (hp : (p : G) ∈ maximalIdeal G) :
    ∃ (B : Type) (_ : CommRing B) (_ : IsCNL B) (_ : Algebra R B) (γ : B →+* G), IsLocalHom γ ∧ (∀ r, γ (algebraMap R B r) = a r) ∧
      ArtinAllFields.IsStalk p (algebraMap R B) ((residue G).comp γ) := by
  have : CharP (ResidueField G) p := (CharP.charP_iff_prime_eq_zero Fact.out).2 ((residue_eq_zero_iff _).2 hp)
  obtain ⟨B, _, f, r, h, e⟩ := exists_isStalk p ((residue G).comp a)
  obtain ⟨γ, ⟨k, rfl⟩, -⟩ := ArtinAllFields.Stalk.lift h.etale residue_surjective a r e
  have := h.cnl
  have := IsLocalHom.of_surjective _ h.surj
  exact ⟨B, _, h.cnl, f.toAlgebra, γ, isLocalHom_of_comp γ (residue G), RingHom.congr_fun k, h⟩

theorem map_sat [IsLocalRing G] (f : Z →+* G) (I : Ideal Z) : (sat I ((maximalIdeal G).comap f)).map f = I.map f :=
  le_antisymm (Ideal.map_le_of_le_comap (Ideal.span_le.2 fun r ⟨u, h, m⟩ => ((I.map f).unit_mul_mem_iff_mem (not_not.1 h)).1 (f.map_mul u r ▸ Ideal.mem_map_of_mem f m)))
    (Ideal.map_mono fun r m => Ideal.subset_span ⟨1, by simp, by simpa⟩)

variable {P : GPt D.K n R}

theorem rep_map [IsCNL R] [IsCNL Z] (h : Sh.IsRep S P) (j : R →+* Z) [IsLocalHom j] : Sh.IsRep S (P.map j) where
  repIsFlagged := h.repIsFlagged.map j (by simp only [ringJacobson_eq_maximalIdeal]; exact map_nonunit _) _ fun _ => rfl
  chart v := (congrArg (Matrix.map · j) (h.chart v)).trans (by rw [Matrix.map_add _ j.map_add, Matrix.map_one _ j.map_zero j.map_one, map_orderPolyShift]; rfl)
  p_mem := map_natCast j p ▸ map_nonunit j _ h.p_mem
  y_mem g i k := show ¬ IsUnit ((j.mapMatrix (P.x g).y - 1) i k) by rw [← j.mapMatrix.map_one, ← map_sub]; exact map_nonunit j _ (h.y_mem g i k)
  η_mem v i := map_nonunit j _ (h.η_mem v i)

theorem dat_map {d} (h : Sh.SolutionCorrespondence.IsDat P d) (j : R →+* Z) : Sh.SolutionCorrespondence.IsDat (P.map j) (d.map j) where
  δ v g i := by rw [P.δ_map]; exact congrArg j (h.δ v g i)
  η v := congrArg (j ∘ ·) (h.η v)
  a v i := (congrArg j (h.a v i)).trans (by rw [P.mat_map, ← Polynomial.coeff_map, ← Matrix.charpoly_map, Matrix.map_sub _ j.map_sub, Matrix.map_one _ j.map_zero j.map_one])

open Polynomial in
theorem numbers [IsCNL R] [IsCNL Z] (h : Sh.IsRep S P) {d} (e : Sh.SolutionCorrespondence.IsDat P d) {j : R →+* Z} {ψ : _ → S.H →* Z} (c : Chars P j ψ) (sm : ∀ i a, ψ i a - 1 ∈ maximalIdeal Z) :
    Numbers S (d.map j) fun i => (ψ i).toHomUnits where
  small := sm
  wild v g i := (c.wild v v.2 g g.2 i).trans (congrArg j (e.δ v g i).symm)
  chart v m i := by rw [(dat_map e j).η]; exact (c.numbered h).τ ⟨⟨v, m⟩, v.2⟩ i
  roots v m := by
    have : (d.map j).Q v = ((P.map j).mat (frob v.1) - Matrix.scalar _ 1).charpoly := by
      conv_rhs => rw [map_one, (Matrix.charpoly_monic _).as_sum, Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin, Finset.sum_range]
      simp only [← (dat_map e j).a]; rfl
    rw [this, Matrix.charpoly_sub_scalar, P.mat_map, Matrix.charpoly_map, c.roots ⟨⟨v, m⟩, v.2⟩, Polynomial.prod_comp]
    simp [Sh.Tame.φ, sub_sub_eq_add_sub]

variable (𝒪 P) in
structure Sits [IsCNL G] (f : R →+* G) (x : ArtinAllFields.Pt (OO W₀) (S.Tor (n + 1)) G) : Prop where
  chain : EisensteinLadder.IsChainPt x.centre
  const : ∀ I, S.IsFamily I → S.famIdeal (OO W₀) I ≤ x.centre → ∃ J, I = fun _ => J
  above : (P.map f).Above x
  disc : IsUnit (Sh.disc fun (v : Sh.Tame S) i => ch x i v.φ)
  diag : ∀ (v : Sh.Tame S) i, ch x i v.φ - f ((P.x (frob v.1.1)).y i i) ∈ maximalIdeal G
  on : 𝒪.Th.IsPointOfSheet x
  hecke : ∀ v ∉ S.primes, ∀ i, (𝒪.Th.hecke x v).coeff i = f ((P.mat (frob v)).charpolyRev.coeff i)

theorem sits [IsCNL R] [IsCNL Z] [IsCNL G] [Algebra Z G] (dp : S.IsDeep) {f : R →+* G} {x : ArtinAllFields.Pt (OO W₀) (S.Tor (n + 1)) G} (w : At Z P f x) : Sits 𝒪 P f x := by
  have large := w.seed.large
  obtain ⟨o, ma⟩ := Top.Gen.on_of_fills (A := Z) 𝒪.real.partI large (𝒪.partIII D.f1 dp large n).fills w.seed.seed w.seed.chain w.top w.mapIsFlagged w.above
  refine ⟨w.seed, fun I a b => (isEmpty_or_nonempty S.primes).elim (fun e => ⟨∅, funext e.elim⟩) fun ⟨v⟩ => ⟨I v, funext (w.reg I a b · v)⟩, w.above, ?_, fun v i => ?_, o, fun v nv i => ?_⟩
  · simp only [← residue_ne_zero_iff_isUnit, Sh.disc, map_prod, map_sub, Finset.prod_ne_zero_iff, sub_ne_zero]
    exact fun v _ i m => (w.sep v).ne (Finset.mem_offDiag.1 m).2.2
  · have := Sh.AutomorphicLocus.characters_eq_of_eisenstein_le_ker large (y := x.map (residue G)) (fun a m => (residue_eq_zero_iff _).2 (w.seed.seed.eis_le m))
      (S.artin_loc (S.mem_primes.1 v.1.2) _ (frob_mem v.1.1)).symm i
    exact Ideal.Quotient.eq.1 ((congrArg Units.val this).trans ((Ideal.Quotient.eq (I := maximalIdeal G)).2 (w.above.diag (frob v.1.1) i)).symm)
  have := ma v.place (mt S.mem_primes.2 nv) _ (isFrob_frob v)
  rw [D.K.prime_place, P.mat_map] at this
  simp only [this, ← Matrix.reverse_charpoly, Polynomial.coeff_reverse, Matrix.charpoly_natDegree_eq_dim]
  rw [Matrix.charpoly_map, Polynomial.coeff_map]

theorem Sits.lift [IsCNL Z] [IsCNL G] {f : R →+* G} {x'} (w : Sits 𝒪 P f x') {x : ArtinAllFields.Pt (OO W₀) (S.Tor (n + 1)) Z} {γ : Z →+* G} [IsLocalHom γ] (e : x.map γ = x') :
    x.centre = x'.centre ∧ 𝒪.Th.sheet x ≤ RingHom.ker γ ∧ (∀ v ∉ S.primes, ∀ i, γ ((𝒪.Th.hecke x v).coeff i) = f ((P.mat (frob v)).charpolyRev.coeff i)) ∧
      ∀ J, ((S.famIdeal (OO W₀) fun _ => J).map x).map γ = .span ((fun a => ∏ i ∈ J, ch x' i a - 1) '' S.U) := by
  subst e
  have seed : S.IsSeedPt x.centre := x.centre_map γ ▸ w.chain.seed
  have near : S.Near x := ⟨Top.ResolutionSupport.complete _ seed.eis_le, seed⟩
  have L := 𝒪.real.partI.atLevel w.chain.large n
  refine ⟨(x.centre_map γ).symm, ?_, fun v m i => ?_, fun J => (Ideal.map_map x γ).trans (((x.map γ).map_augIdeal _).trans ?_)⟩
  · rw [← Ideal.map_eq_bot_iff_le_ker, ← L.sheet_map x γ near w.on.1]; exact w.on.eq_bot
  · rw [← w.hecke v m, ← D.K.prime_place v, L.hecke_map x γ near w.on v.place (mt S.mem_primes.2 m), Polynomial.coeff_map]
  simp only [Set.image_image, Sh.ChartCharacters.chr_prod, S.torusElementOfFamily_const, apply_ite (ch _ _), map_one, Finset.prod_ite_mem, Finset.univ_inter]

theorem coef_local [IsCoef p O] [IsLocalRing R] (ι : O →+* R) (hp : ¬ IsUnit (p : R)) : IsLocalHom ι :=
  ((local_hom_TFAE ι).out 4 1).1 (by rw [IsCoef.maximalIdeal_eq (p := p)]; simpa using hp)

variable (𝒪) in
theorem exists_roots [IsCNL R] [IsCNL G] (h : Sh.IsRep S P) (dp : S.IsDeep) (large : S.Large) {f : R →+* G} (s : Sh.IsSeedAt S P ((maximalIdeal G).comap f)) (ι : OO W₀ →+* R) :
    ∃ (Z : Type) (_ : CommRing Z) (_ : IsCNL Z) (_ : Algebra Z G) (j : R →+* Z) (x : ArtinAllFields.Pt (OO W₀) (S.Tor (n + 1)) Z), IsLocalHom j ∧ Function.Injective (algebraMap Z G) ∧
      (algebraMap Z G).comp j = f ∧ x.comp (algebraMap _ _) = j.comp ι ∧ Chars P j (ch x) ∧ (∀ i a, ch x i a - 1 ∈ maximalIdeal Z) ∧ Sits 𝒪 P f (x.map (algebraMap Z G)) := by
  have := coef_local ι h.p_mem
  obtain ⟨Y, _, _, _, j, x, _, rfl, sc, c, sm, w⟩ := Sh.ChartCharacters.exists_at_over h dp large s D.f1 (.id R) ι f rfl
  replace w := sits (𝒪 := 𝒪) dp w
  obtain ⟨Z, _, _, q, _, k, su, -⟩ := Sh.ChartCharacters.exists_quot (RingHom.ker_ne_top (algebraMap Y G))
  obtain ⟨i, e⟩ : ∃ i : Z →+* G, i.comp q = algebraMap Y G := ⟨_, q.liftOfSurjective_comp su ⟨_, k.le⟩⟩
  rw [← e] at w k ⊢
  exact ⟨Z, _, ‹_›, i.toAlgebra, q.comp j, x.map q, inferInstance, (injective_iff_map_eq_zero i).2 (su.forall.2 k.ge), rfl, congrArg q.comp sc, c.map q,
    fun i a => by have := map_nonunit q _ (sm i a); rwa [map_sub, map_one] at this, w⟩

theorem exists_sol [IsScal p O] {𝔶 𝔰 : Ideal (𝒰 O D.K n)} (sd : Seed b 𝔶 S 𝔰) : ∃ (R G : Type) (_ : CommRing R) (_ : IsCNL R) (_ : CommRing G) (_ : IsCNL G)
    (π : 𝒰 O D.K n →+* R) (f : R →+* G) (P : GPt D.K n R), IsLocalHom π ∧ IsAlgClosed (ResidueField G) ∧ Cond.all O n {} S ≤ RingHom.ker π ∧ (maximalIdeal G).comap (f.comp π) = 𝔰 ∧
      (∀ k, ArtinAllFields.IsStalk p (Ideal.Quotient.lift (Cond.all O n {} S) (f.comp π) k) (residue G)) ∧ P.t = ((uS _ _ n).map π).t ∧ P.x = ((uS _ _ n).map π).x ∧ Sh.IsRep S P ∧
      Sh.SolutionCorrespondence.IsDat P ((uT _ _ n).map (π.comp (data O _ n).toRingHom)) ∧ rel₀ O n S ≤ RingHom.ker (π.comp (data O _ n).toRingHom) ∧ Sh.IsSeedAt S P ((maximalIdeal G).comap f) := by
  have le := (sheet_le_all _).trans sd.ge
  have pr := sd.prime
  have so : sols O n S ≤ Cond.all O n {} S := le_sup_left
  obtain ⟨R, _, _, _, π, su, k, st⟩ : ∃ (R : Type) (_ : CommRing R) (_ : IsCNL R) (_ : Algebra O R) (π : 𝒰 O D.K n →ₐ[O] R), Function.Surjective π.toRingHom ∧
      RingHom.ker π.toRingHom = Cond.all O n {} S ∧ ∀ (G : Type) [CommRing G] [IsCNL G] (f : R →+* G), ArtinAllFields.IsStalk p f (residue G) →
        ∀ k, ArtinAllFields.IsStalk p (Ideal.Quotient.lift (Cond.all O n {} S) (f.comp π.toRingHom) k) (residue G) := by
    generalize Cond.all O n {} S = I at le so
    have := Ideal.Quotient.nontrivial_iff.2 (ne_top_of_le_ne_top pr.ne_top le)
    exact ⟨_ ⧸ I, inferInstance, isCNL_of_surjective_of_nontrivial _ (Ideal.Quotient.factor_surjective so), inferInstance, Ideal.Quotient.mkₐ O I, Ideal.Quotient.mk_surjective, I.mk_ker,
      fun G _ _ f h k => by rwa [show Ideal.Quotient.lift I _ k = f from Ideal.Quotient.ringHom_ext rfl]⟩
  have l := IsLocalHom.of_surjective _ su
  have : IsLocalHom π := ⟨l.1⟩
  have := ((algebraMap O R).comp (padicIntHom p O)).toAlgebra
  have := Sh.SolutionCorrespondence.fFinite π su
  have := Ideal.map_isPrime_of_surjective su (k.le.trans le)
  obtain ⟨P, t, x, h, d, -⟩ := Sh.SolutionCorrespondence.exists_rep π k.ge
  obtain ⟨G, _, _, f, cl, s, e⟩ := exists_geo (p := p) (𝔰.map π.toRingHom) (map_natCast π.toRingHom p ▸ Ideal.mem_map_of_mem _ sd.p_mem)
  replace e : ((maximalIdeal G).comap f).comap π.toRingHom = 𝔰 := by rw [e, Ideal.comap_map_of_surjective _ su]; exact sup_of_le_left (k.le.trans le)
  exact ⟨R, G, _, ‹_›, _, ‹_›, π.toRingHom, f, P, l, cl, k.ge, e, st G f s, t, x, h, d, (Sh.AutomorphicLocus.sol_dat π (so.trans k.ge)).2,
    Sh.SolutionCorrespondence.isSeedAt_map (P := ⟨(uS O D.K n).t, (uS O D.K n).x, 0, 0⟩) su (by rw [e]; exact sd.seed 0 0) t x⟩

open scoped ArtinAllFields.EF.RankInduction₂.Fr
variable {𝔣 : RankInduction₂.Frame W n S} (μ : NumberedSplittingAlgebra 𝔣)

variable (W₀) in
theorem exists_torus [Module.Finite W₀ W] [Algebra W₀ μ.Λ] (_ : IsScalarTower W₀ W μ.Λ) (dp : S.IsDeep) : ∃ δ : ArtinAllFields.Pt (OO W₀) (S.Tor (n + 1)) (OO μ.Λ), IsLocalHom δ ∧
    μ.y.st.Under (Sh.lim _) δ ∧ (∀ i a, ch δ i a = Fr.const _ (μ.y.δ i a).1) ∧ ∃ κ : OO W₀ →+* OO 𝔣.Λ, δ.comp (algebraMap _ _) = μ.oo.comp κ := by
  obtain ⟨_, δ, un, hδ⟩ := μ.exists_under dp W₀
  have l : Pat.IsLim Pat.StageUltrafilter₃ (Sh.lim μ.Λ) := Sh.isLim_lim μ.Λ
  refine ⟨δ, Sh.ScalarKoszulComplex.under_local (μ.isOk dp) l un, un, hδ, ?_⟩
  have := coef_local ((algebraMap W 𝔣.Λ).comp (algebraMap W₀ W)) (NumberedRoots.p_of (MvPowerSeries.C (σ := Fin 𝔣.r) (R := W)))
  obtain ⟨φ, -, d⟩ := un
  refine (NumberedRoots.exists_ringHom_limO ((algebraMap W 𝔣.Λ).comp (algebraMap W₀ W))).imp fun κ k => RingHom.ext (Sh.Tot.ultralimit_surjective.forall.2 fun w => ?_)
  rw [RingHom.comp_apply, RingHom.comp_apply, k, μ.oo_limO_eq_limO_algebraMap, ← Pat.lim_algebraMap, d, ← NumberedRoots.lim_red]
  simp only [AlgHom.commutes, RingHom.comp_apply, ← IsScalarTower.algebraMap_apply W 𝔣.Λ μ.Λ, ← IsScalarTower.algebraMap_apply W₀ W μ.Λ]; rfl

theorem exists_point [IsCNL R] [IsCNL Z] (dp : S.IsDeep) (h : Sh.IsRep S P) {g : 𝕋 (OO W) D.K n →+* R} [IsLocalHom g] (d : Sh.SolutionCorrespondence.IsDat P ((uT _ _ n).map g))
    (rel : rel₀ _ n S ≤ RingHom.ker g) {j : R →+* Z} [IsLocalHom j] {ψ : _ → S.H →* Z} (c : Chars P j ψ) (sm : ∀ i a, ψ i a - 1 ∈ maximalIdeal Z) :
    ∃ z : OO μ.Λ →+* Z, IsLocalHom z ∧ z.comp μ.oo = (j.comp g).comp 𝔣.ι ∧ (∀ i a, z (Fr.const _ (μ.y.δ i a).1) = ψ i a) ∧
      z (Sh.lim _ μ.y.st.disc) = Sh.disc fun (v : Sh.Tame S) i => ψ i v.φ := by
  have sa := c.same (Sh.SolutionCorrespondence.eig_of 𝔣 g d rel)
  rw [Sh.SolutionCorrespondence.eig_map, Sh.SolutionCorrespondence.eig_datum] at sa
  obtain ⟨z, l, ⟨ov, e⟩, -⟩ := μ.point dp ((j.comp g).comp 𝔣.ι) (δ := (Sh.ChartCharacters.dat P j ψ).δ) sm
    (fun v t i => by rw [← NumberedRoots.wildProjection_loc v]; exact congrArg Units.val (sa.δ i _)) (by dsimp only; rw [← sa.η, ← sa.s]; exact c.numbered h)
  refine ⟨z, l, ov, e, ?_⟩
  rw [NumberedRoots.disc_map, NumberedRoots.lim_const]; simp only [Sh.Datum.disc, Sh.disc, map_prod, map_sub, e]; rfl

theorem map_disc {ι : Type} [Fintype ι] (f : Z →+* G) (x : ι → Fin n → Z) : f (Sh.disc x) = Sh.disc fun v i => f (x v i) := by simp [Sh.disc]

theorem span_eq [IsLocalRing G] {f : Z →+* G} {α β ι : Type} {J : Finset ι} {ψ : ι → α → Z} {t : β → Z} {U V}
    (h : sat (.span ((fun a => ∏ i ∈ J, ψ i a - 1) '' U)) ((maximalIdeal G).comap f) = sat (.span (t '' V)) ((maximalIdeal G).comap f)) :
    Ideal.span ((fun a => ∏ i ∈ J, f (ψ i a) - 1) '' U) = .span ((fun j => f (t j)) '' V) := by
  simpa [map_sat, Ideal.map_span, Set.image_image] using congrArg (Ideal.map f) h
end EdgeStalks

set_option maxHeartbeats 400000 in
variable (𝔱 𝒪) in
theorem nonempty_site [Module.Finite W₀ W] (y : IsBase A 𝔶) : ∀ᶠ S in high A, ∀ (ν : NumberedSplittingAlgebra (𝔱.fr n S)) b 𝔰, Seed b 𝔶 S 𝔰 → Nonempty (Site 𝒪 𝔰 ν) := by
  filter_upwards [Purity₃.jump y, far_isLevel.filter_mono high_le, (mem_inf_of_right (mem_principal_self _) : {S | S.Large} ∈ high A)] with S jump ⟨_, dp⟩ large ν b 𝔰 sd
  obtain ⟨R, G, _, _, _, _, π, f, P, _, cl, ker, cen, st, ht, hx, h, d, rel, s⟩ := EdgeStalks.exists_sol sd
  obtain ⟨δ, lδ, under, hδ, κ, hκ⟩ := EdgeStalks.exists_torus W₀ ν (.of_algebraMap_eq' rfl) dp
  obtain ⟨Z, _, _, _, j, x, _, inj, rfl, sc, c, sm, w⟩ := EdgeStalks.exists_roots 𝒪 h dp large s (((π.comp (data _ _ n).toRingHom).comp (𝔱.fr n S).ι).comp κ)
  have : IsLocalHom (data (OO W) D.K n).toRingHom := ⟨IsLocalHom.map_nonunit (f := data (OO W) D.K n)⟩
  obtain ⟨z, lz, ov, hz, di⟩ := EdgeStalks.exists_point ν dp h d rel c sm
  have ex : δ.map z = x := Sh.ChartCharacters.pt_ext (EdgeStalks.rep_map h j).p_mem sm (((congrArg z.comp hκ).trans (congrArg (·.comp κ) ov)).trans sc.symm) fun i t => (congrArg z (hδ i t)).trans (hz i t)
  obtain ⟨B, _, _, _, γ, _, hγ, stB⟩ := EdgeStalks.exists_lift ν.regular.2 ((algebraMap Z G).comp z) (by simpa only [Ideal.mem_comap, map_natCast] using Sh.ChartCharacters.seed_p s)
  obtain ⟨ce, sheet, hk, fam⟩ := w.lift (x := δ.map (algebraMap _ B)) (γ := γ) (ex ▸ RingHom.ext fun _ => hγ _)
  have d' : Sh.SolutionCorrespondence.IsDat P ((uS _ _ n).dat.map π) := by rw [← map_data]; exact d
  have nb := EdgeStalks.numbers h d' c sm
  have k {T : Type} [CommRing T] (f : R →+* T) : Cond.all _ n {} S ≤ RingHom.ker (f.comp π) := fun _ m => (congrArg f (ker m)).trans f.map_zero
  exact ⟨{
    Z, G, B, z, γ, δ, inj, under
    j := j.comp π
    u := ((algebraMap Z G).comp j).comp π
    u_eq := rfl
    γ_eq := hγ
    z_eq := RingHom.congr_fun ov
    ker := k _
    centre := cen
    stalkG := st _
    stalkB := stB
    flatG := (st _).flat
    flatB := stB.flat
    disc := .of_map γ _ (by rw [hγ, RingHom.comp_apply, di, EdgeStalks.map_disc]; exact w.disc)
    numbers := ⟨_, nb, hz⟩
    diag v i := by
      have := w.diag v i
      rw [hx] at this; exact Set.mem_of_eq_of_mem (congrArg (· - _) ((hγ _).trans (congrArg (algebraMap Z G) (hz i v.φ)))) this
    chain := by rw [ce]; exact w.chain
    rep := ⟨P.map j, congrArg (j ∘ ·) ht, congrArg (fun x g => El.map j (x g)) hx, EdgeStalks.rep_map h j, EdgeStalks.dat_map d' j, by
      rw [show (δ.map (algebraMap _ B)).map γ = x.map (algebraMap Z G) from ex ▸ RingHom.ext fun _ => hγ _]; exact w.above⟩
    on := sheet
    hecke v m i := (hk v m i).trans (congrArg ((algebraMap Z G).comp j) ((Fr.map_rev (π.comp (data _ _ n).toRingHom) (P := uT _ _ n) (by exact fun _ => rfl) i).trans (d.rev v i)).symm)
    const := by rw [ce]; exact w.const
    jump J := (fam J).trans <| EdgeStalks.span_eq (ψ := fun i => EisensteinLadder.FlagFilling.ch x i) <| jump Z (j.comp π) _ ((maximalIdeal G).comap (algebraMap Z G)) inferInstance (k j) nb inferInstance (cen.le.trans sd.le)
      (fun l => cen.ge ((sd.seed 0 0).t l)) (fun v m t i => by
        have := w.diag ⟨⟨v, m⟩, t⟩ i
        rw [hx] at this; rw [Ideal.mem_comap, RingHom.map_sub]; exact this) J S.U subset_rfl fun _ m _ => m }⟩

end ArtinAllFields.EF.RankInduction₂.Purity₃.EdgeLemmas
