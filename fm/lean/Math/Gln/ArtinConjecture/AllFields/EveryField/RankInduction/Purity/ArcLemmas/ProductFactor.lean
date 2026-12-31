import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Purity.ArcLemmas.CompressionSimpleModule
import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Purity.ArcLemmas.ComplementarySummand
import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Purity.ArcLemmas.Cancellation
import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Purity.ArcLemmas.Pure
import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.SummandsAndTwists
import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Purity.ThetaValues
import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Purity.Constituents
import Gln.ArtinConjecture.AllFields.EveryField.ParallelLoci.RegularCompressions.ThetaValues
noncomputable section
namespace ArtinAllFields.EF.RankInduction₂.Purity₃.ArcLemmas
open CategoryTheory IsLocalRing Gal Filter Function
open Pat (OO ultraLimitHom StageIndex₂)
open Ex (OrdinaryComplexParts Unital emap)
open ArtinSoluble.CA (IsCNL)
variable {p : ℕ} [Fact p.Prime] {W R B : Type} [CommRing W] [IsScal p W] [Algebra ℤ_[p] W] [CommRing R] [CommRing B] {D : Setting p} {A : D.Cls} {n b : ℕ} {S : D.K.Lev} {𝔱 : ComplexChoices W D}
  {𝔶 𝔦 : Ideal (𝒰 (OO W) D.K n)}
namespace ArcCohomologyAlgebra
open ParallelLoci
open Finsupp renaming linearCombination → lc
variable {O k : Type} [CommRing O] [Field k] {𝔞 𝔞' : LevelAlphabet 𝔱 S} {C : Cut n} {ν : NumberedSplittingAlgebra (𝔱.fr n S)} {τ : (𝔱.fr n S).Tower 𝔱.𝔫}

theorem op_scalar (g : 𝕋 (OO W) D.K n →+* R) (a : Sh.StageRingProduct (Sh.TruncatedStageRing (𝔱.fr n S).Λ)) (T : (𝔱.fr n S).Ops 𝔱.𝔫) :
    (𝔱.fr n S).op τ g (fun i => a i • T i) = g ((𝔱.fr n S).x a) • (𝔱.fr n S).op τ g T := by
  have key {A : ℕ → Type} [∀ j, CommRing (A j)] (x : Sh.StageRingProduct A →+* R) (a : Sh.StageRingProduct A) (T : 𝔱.𝔫.Ops (n + 1) S A) (V) :
    (𝔱.𝔫.op x ⊥ fun i => a i • T i).app V = x a • (𝔱.𝔫.op x ⊥ T).app V := NatTrans.congr_app (Sh.patchOp_smul ..) V
  exact key _ a T _

seal Sh.Num.cx Sh.Num.op Sh.Num.sharp

theorem splits_map {f : OO ν.Λ →+* R} {g} (h : ν.Splits C f g) (φ : R →+* B) : ν.Splits C (φ.comp f) (φ.comp g) := fun v => by
  rw [RingHom.comp_assoc, ← Polynomial.map_map, h v, Polynomial.map_prod]
  exact Finset.prod_congr rfl fun _ _ => by rw [Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C, φ.map_sub, φ.map_one]; rfl

theorem theta_map {s : _ →+* R} {val} (h : 𝔞.IsTheta 𝔶 s val) (φ : R →+* B) : 𝔞.IsTheta 𝔶 (φ.comp s) (φ ∘ val) :=
  fun T m a c u => (φ.map_mul _ _).symm.trans (congrArg φ (h T m a c u))

theorem nice (E : 𝔞.Edge A 𝔶 b C 𝔦) : Nice ((blk D (C.c + b)).locus 𝔶 S) 𝔦 𝔶 := E.eq ▸ Branches₂.nice_blk E.whole.unob (Branches₂.std_edgeDivisor _ _)

section
variable {s : 𝒰 (OO W) D.K n →+* k} (E : 𝔞.Edge A 𝔶 b C (RingHom.ker s)) {θ θ' : (𝔱.fr n S).Ops 𝔱.𝔫 → k} (h : 𝔞.IsTheta 𝔶 s θ)
include E h

theorem theta_eq (h' : 𝔞.IsTheta 𝔶 s θ') (T) (m : T ∈ (𝔱.fr n S).polys (𝔞.set n)) : θ T = θ' T := by
  obtain ⟨a, c, ne, u⟩ := RegularCompressions.exists_thetaValue E.whole.1 (nice E) m
  exact mul_left_cancel₀ ne ((h T m a c u).trans (h' T m a c u).symm)

omit E h in
theorem op_mem (l) : 𝔞.op n l ∈ ((𝔱.fr n S).polys (𝔞.set n)).toSubmonoid := Subring.subset_closure (.inl ⟨l, rfl⟩)

theorem theta_op (l) : θ (𝔞.op n l) = 𝔞.val 𝔶 s l := by
  have m : 𝔞.op n l ∈ (𝔱.fr n S).polys (𝔞.set n) := op_mem l
  obtain ⟨a, c, ne, u⟩ := RegularCompressions.exists_thetaValue E.whole.1 (nice E) m
  have le := (RegularCompressions.sheet_le E.whole.unob).trans (nice E).ge
  have fi : TowerConstituents.Fine S 𝔶 s := TowerConstituents.fine (𝔭 := RingHom.ker s) ⟨(nice E).prime, le, (nice E).le, (nice E).avoids⟩ le le_rfl
  exact mul_left_cancel₀ (a := s c) ne ((h _ m a c u).trans (fi.spec E.whole.1 u).symm)

theorem theta_word (one : θ 1 = 1) (w) : θ (FreeMonoid.lift (𝔞.op n) w) = FreeMonoid.lift (𝔞.val 𝔶 s) w := by
  have mul := RegularCompressions.theta_mul E.whole.1 (nice E) rfl h
  rw [← funext (theta_op E h)]
  exact lift_char (op_mem (𝔞 := 𝔞) (n := n)) θ one mul w
end

theorem exists_onFace [IsNoetherianRing O] [IsDomain R] {q : O →+* R} (su : Surjective q) {t e F} (fa : IsFace b ν C t e F) {f : OO ν.Λ →+* O}
    (un : IsUnit (p * f (Sh.lim _ ν.y.st.disc))) {G : _ →+* R} (ov : (q.comp f).comp ν.oo = G.comp (𝔱.fr n S).ι) {val : _ → O} (cu : 𝔞.Cuts τ G (q ∘ val)) (le : 𝔞.set n ⊆ 𝔞'.set n)
    (kill : ∀ z : _ →₀ O, (∀ T ∈ z.support, T ∈ (𝔱.fr n S).polys (𝔞'.set n)) → (∀ j, HomologicalComplex.homologyMap ((F.bc f).act z) j = 0) → q (lc O val z) = 0) :
    ∃ M : GeometricPointModule R 𝔞'.L, Injective M.g ∧ M.Simple ∧ Coef M.g M.ρ (q ∘ val) (𝔞'.op n) ∧ ν.OnFace b 𝔞' C t e (M.on (M.g.comp G) M.ρ) (M.g.comp (q.comp f)) := by
  obtain ⟨z, o, supp⟩ := cu
  have := TowerConstituents.charZero ((q.comp f).comp ((ultraLimitHom ν.Λ).comp (algebraMap ℤ_[p] _))) (by simpa using ((isUnit_of_mul_isUnit_left un).map q).ne_zero)
  have mul := form_mul ((𝔱.fr n S).exists_opHom τ G) o.2 supp su (𝔞'.ops n) <| by
    rintro T (m | ⟨v, k, rfl⟩ | ⟨a, rfl⟩)
    · exact .inl ((le m).elim fun l e => ⟨.inl l, e⟩)
    · by_cases h : v ∈ S.primes
      · exact .inr (.inl (funext fun i => by rw [Sh.Num.hecke, Sh.Oper.hecke, if_pos ⟨v, h, rfl⟩]; rfl))
      · exact .inl ⟨.inr (⟨⟨v, fun w => h (w.mem S)⟩, h⟩, k), rfl⟩
    · exact .inr (.inr ⟨_, op_scalar G a 1⟩)
  obtain ⟨M, inj, s, co, sub⟩ := exists_simple (𝔐 := ((𝔱.fr n S).polys (𝔞'.set n)).toSubmonoid) su (val := val) (t := 𝔞'.ops n)
    (Sum.rec op_mem fun h => Subring.subset_closure (.inr (.inl ⟨h.1.1.1, h.2, rfl⟩))) (ThetaCoefficients.val_one o.has) mul (fun h => G ((uT _ _ n).rev h.1.1 h.2))
    (fun h _ a _ b => (RegularCompressions.has_sandwich o.has (RegularCompressions.letter (𝔞 := 𝔞')) h.1.1 h.1.2 h.2 1 a b).1) (fa.fin f un) kill
  exact ⟨M, inj, s, co, fa.sub 𝔞' (M.on (M.g.comp G) M.ρ) _ (congrArg M.g.comp ov) ((isUnit_of_mul_isUnit_right un).map (M.g.comp q)).ne_zero (sub_eqv (F.baseChange_baseChange₂ f (M.g.comp q)) sub)⟩

variable [Algebra (ArtinSoluble.L.Op.Witt p) W] {𝔷 : ZetaOperatorFamily 𝔱}

variable (b C 𝔶) in
structure Factor [IsLocalRing R] (u : 𝔷.Units n S) (r : Bool) (t : Test) (s : 𝒰 (OO W) D.K n →+* ResidueField R) (G : 𝕋 (OO W) D.K n →+* R) (val : (𝔱.fr n S).Ops 𝔱.𝔫 → R) where
  g : C.𝕋₃ (OO W) D.K →+* R
  val₂ : (𝔱.fr C.k' S).Ops 𝔱.𝔫 → R
  M : GeometricPointModule R (𝔷.zetaAlphabet r S).L
  ρ : (𝔷.zetaAlphabet r S).L → Module.End M.k M.V
  eq : g.comp (C.in₀ _ _).toRingHom = G
  ov : ∀ r, residue R (g r) = s (C.data₃ _ _ r)
  prod : C.prod (rel₀ _ _ S ⊔ relWt _ _ (blk D b)) (hecke (Cond.locus {} (summand 𝔶 C.c' C.k') S)) ≤ RingHom.ker g
  has : (𝔱.fr C.k' S).Has ((𝔱.fr _ S).ord 𝔱.𝔫) (g.comp (C.in₂ _ _).toRingHom) val₂
  inj : Injective M.g
  occ : (𝔷.zetaAlphabet r S).OccursInTower (t.tower C.k b S 𝔱) (M.on (M.g.comp (g.comp (C.in₁ _ _).toRingHom)) M.ρ)
  isProd : ZetaOperatorFamily.IsProd u (M.g.comp g) M.ρ (fun l => M.g (val₂ ((𝔷.zetaAlphabet r S).op _ l))) ρ
  coef : Coef M.g ρ val ((𝔷.zetaAlphabet r S).op n)
  cancel : ∀ a, ∃ a', ev M.g (M.ρ ∘ inc 𝔷 r S) a = ev M.g (ρ ∘ inc 𝔷 r S) a' ∧
    ev (residue R) ((𝔷.zetaAlphabet true S).val (summand 𝔶 C.c C.k) (s.comp (C.constituentSubMap _ _).toRingHom)) a = ev (residue R) ((𝔷.zetaAlphabet true S).val 𝔶 s) a'
  le : kerOf M.g (M.ρ ∘ inc 𝔷 r S) ≤ kerOf (residue R) ((𝔷.zetaAlphabet true S).val (summand 𝔶 C.c C.k) (s.comp (C.constituentSubMap _ _).toRingHom))

variable (𝔷 C) in
theorem exists_factor (y : ∀ c k, c + k ≤ n → MC.SimpleBase A (summand 𝔶 c k)) (y' : MC.SimpleBase A 𝔶) (b) : ∀ᶠ S in high A,
    ∀ r {u : 𝔷.Units n S} {ν : NumberedSplittingAlgebra (𝔱.fr n S)} {O R : Type} [CommRing O] [IsNoetherianRing O] [CommRing R] [IsCNL R] [IsDomain R] {q : O →+* R} {t e F} {f : OO ν.Λ →+* O} {τ s} {G : _ →+* R} {val : _ → O},
    Surjective q → (𝔷.zetaAlphabet true S).Deforms 𝔶 (C.c + b) τ s G (q ∘ val) → (𝔷.zetaAlphabet true S).Cuts τ G (q ∘ val) → (𝔷.zetaAlphabet true S).Edge A 𝔶 b C (RingHom.ker s) → ZetaOperatorFamily.IsUnits u C 𝔶 b →
    IsFace (C.c + b) ν C t e F → IsUnit (p * f (Sh.lim _ ν.y.st.disc)) → (q.comp f).comp ν.oo = G.comp (𝔱.fr n S).ι → t.ideal W n (C.c + b) S ≤ RingHom.ker G →
    ν.Splits C ((residue R).comp (q.comp f)) (s.comp (C.data₃ _ _).toRingHom) →
    (∀ z : _ →₀ O, (∀ T ∈ z.support, T ∈ (𝔱.fr n S).polys ((𝔷.zetaAlphabet r S).set n)) → (∀ j, HomologicalComplex.homologyMap ((F.bc f).act z) j = 0) → q (lc O val z) = 0) →
    Nonempty (Factor b 𝔶 C u r t s G (q ∘ val)) := by
  filter_upwards [exists_other 𝔷 C y y' b, exists_cancel 𝔷 C y y' b] with S oth can r u ν O R _ _ _ _ _ q t e F f τ s G val su df cu E U fa un ov ker sp kill
  obtain ⟨M, inj, si, co, h⟩ := exists_onFace (𝔞' := 𝔷.zetaAlphabet r S) su fa un ov cu (Set.range_subset_iff.2 fun l => ⟨inc 𝔷 r S l, rfl⟩) kill
  obtain ⟨g, e₀, pr, sp', ⟨j, oc⟩, H⟩ := U.face e r ν t _ _ (.inr E.ours.fits) h si fun x m => (congrArg M.g (ker m)).trans M.g.map_zero
  obtain ⟨g, val₂, rfl, res, prod, has, only⟩ := oth ν R M.k M.g s G (q.comp f) g j E inj df.ov df.ker ov sp e₀ pr sp' oc
  obtain ⟨m, ρ₁, ρ, occ, ip, sq⟩ := H _ (only _)
  obtain ⟨d, d₁, d₂⟩ := can r u R M.k _ M.g s g val₂ ρ₁ ρ E U inj res ((sup_le_sup_right (sup_le_sup_right (Ideal.map_mono bot_le) _) _).trans prod) has ip
  have le := (co.sub sq).ker inj (residue R) (inc 𝔷 r S) (theta_word E df.theta ((congrArg _ (ThetaCoefficients.val_one df.has)).trans (residue R).map_one)) d
  have c (a) := And.intro (ev_subst M.g (ρ ∘ inc 𝔷 r S) d a) (ev_subst (residue R) ((𝔷.zetaAlphabet true S).val 𝔶 s) d a)
  rw [d₁, d₂] at le c
  exact ⟨g, val₂, ⟨M.k, Fin (m + 1) → M.k, M.g, ρ₁⟩, ρ, RingHom.ext fun x => inj (RingHom.congr_fun e₀ x), res, prod, has, inj, occ, ip, co.sub sq, fun a => ⟨_, c a⟩, le⟩

namespace Factor
variable [IsCNL R] {u : 𝔷.Units n S} {r : Bool} {t : Test} {s : 𝒰 (OO W) D.K n →+* ResidueField R} {G : 𝕋 (OO W) D.K n →+* R} {val : (𝔱.fr n S).Ops 𝔱.𝔫 → R}

theorem ker₁ (h : Factor b 𝔶 C u r t s G val) : rel₀ _ _ S ⊔ relWt _ _ (blk D b) ≤ RingHom.ker (h.g.comp (C.in₁ _ _).toRingHom) :=
  fun _ m => h.prod (Ideal.mem_sup_left (Ideal.mem_sup_left (Ideal.mem_map_of_mem _ m)))

theorem ov₁ (h : Factor b 𝔶 C u r t s G val) (x) : residue R (h.g.comp (C.in₁ _ _).toRingHom x) = s.comp (C.constituentSubMap _ _).toRingHom (data _ _ _ x) :=
  (h.ov _).trans (congrArg s (AlgHom.congr_fun (C.data₃_comp (O := OO W) (D := D)).2.1 x))

variable (E : (𝔷.zetaAlphabet true S).Edge A 𝔶 b C (RingHom.ker s))
include E

theorem not_comp (h : Factor b 𝔶 C u true .comp s G val) (w : G (uT _ _ n).w = 0) : False := by
  have N := Branches₂.nice_blk E.ours.unob (Branches₂.std_blk b)
  have := N.prime
  have := TowerConstituents.charZero_gen (p := p) (E.ours.unob.p_mem (E.ours.unob.at_of_std (Branches₂.std_blk b))).1
  obtain ⟨M, si, k⟩ : ∃ M : GeometricPointModule _ _, M.Simple ∧ M.ker = (𝔷.zetaAlphabet true S).P (summand 𝔶 C.c C.k) ((blk D b).locus (summand 𝔶 C.c C.k) S) := by
    have key {R K L : Type} [CommRing R] [Field K] [CharZero K] (s : R →+* K) (θ : L → K) : ∃ M : GeometricPointModule R L, M.Simple ∧ M.ker = kerOf s θ := by
      obtain ⟨M, φ, a, b, c, -⟩ := TowerConstituents.exists_char s θ
      exact ⟨M, c, by rw [GeometricPointModule.ker, a, b, TowerConstituents.kerOf_char]⟩
    exact key ..
  have fx : fixed _ _ b S ≤ RingHom.ker (h.g.comp (C.in₁ _ _).toRingHom) := sup_le h.ker₁ ((Ideal.span_singleton_le_iff_mem _).2
    (((RingHom.sub_mem_ker_iff h.g).1 (h.prod (Ideal.mem_sup_right (Ideal.subset_span Cut.Eqn.w)))).symm.trans ((RingHom.congr_fun h.eq _).trans w)))
  refine E.ours.good ⟨M, LevelAlphabet.Con.occurs (RegularCompressions.deep E.ours.1) ⟨_, ⟨h.occ.1, fun _ m => (congrArg h.M.g (fx m)).trans h.M.g.map_zero, h.occ.2⟩, rfl⟩ si ?_, k⟩
  rw [k, ← TowerConstituents.kerOf_eq E.ours.1 { N with ge := RegularCompressions.sheet_le E.ours.unob } (s := s.comp (C.constituentSubMap _ _).toRingHom) E.comap_eq_locus,
    ← show (residue R).comp (h.g.comp (C.in₁ _ _).toRingHom) = (s.comp (C.constituentSubMap _ _).toRingHom).comp (data _ _ _).toRingHom from RingHom.ext h.ov₁]
  exact fun a z => (ev_comp ..).trans (h.le ((ev_comp h.M.g h.M.ρ _ a).symm.trans z))

theorem arc [IsDomain R] (h : Factor b 𝔶 C u false .crit s G val) (df : (𝔷.zetaAlphabet true S).Deforms 𝔶 (C.c + b) (𝔱.crit n (C.c + b) S) s G val)
    (cu : (𝔷.zetaAlphabet true S).Cuts (𝔱.crit n (C.c + b) S) G val) (w : G (uT _ _ n).w ≠ 0) (ks : RingHom.ker s = 𝔦) : ∃ (a : (𝔷.zetaAlphabet true S).Arc 𝔶 b C 𝔦)
    (M : GeometricPointModule a.R (𝔷.zetaAlphabet false S).L) (ρ₁ : (𝔷.zetaAlphabet false S).L → Module.End M.k M.V) (val₂ : _) (v : M.V) (f : M.V →ₗ[M.k] M.k), Injective M.g ∧
    (𝔱.fr C.k' S).Has ((𝔱.fr _ S).ord 𝔱.𝔫) (a.g.comp (C.in₂ _ _).toRingHom) val₂ ∧
    ZetaOperatorFamily.IsProd u (M.g.comp a.g) ρ₁ (fun l => M.g (val₂ ((𝔷.zetaAlphabet false S).op _ l))) M.ρ ∧ ∀ w : FreeMonoid (𝔷.zetaAlphabet false S).L,
      M.g (a.val (FreeMonoid.lift ((𝔷.zetaAlphabet false S).op n) w)) = f (FreeMonoid.lift M.ρ w v) ∧
      M.g (a.val₁ (FreeMonoid.lift ((𝔷.zetaAlphabet false S).op C.k) w)) = f (FreeMonoid.lift ρ₁ w v) := by
  obtain ⟨val₁, a₁, d₁, c₁, ne, comp⟩ := exists_pure E.ours (ι := inc 𝔷 false S) (fun _ => rfl) (s := s.comp (C.constituentSubMap _ _).toRingHom) E.comap_eq_locus h.ov₁ h.ker₁ h.M h.inj h.occ h.le
  obtain ⟨a, e₁, e₂⟩ := h.cancel a₁
  obtain ⟨e, o, supp⟩ := cu
  rw [← h.eq] at o df w
  rw [e₂, ev_sum] at ne
  simp only [← theta_word E df.theta ((congrArg _ (ThetaCoefficients.val_one df.has)).trans (residue R).map_one)] at ne
  have mem := lift_mem (op_mem (𝔞 := 𝔷.zetaAlphabet true S) (n := n))
  obtain ⟨e', c, vec, su, hc, res⟩ := move (𝔐 := ((𝔱.fr n S).polys ((𝔷.zetaAlphabet true S).set n)).toSubmonoid) (((𝔱.fr n S).exists_opHom _ _).elim fun f h => ⟨f.toMonoidHom, h⟩) o.2 supp
    (RegularCompressions.theta_mul E.whole.1 (nice E) rfl df.theta) a.coeff mem ne
  obtain ⟨v, f, rd⟩ := h.coef.move (ι := inc 𝔷 false S) hc e₁ (fun w => val₁ (FreeMonoid.lift ((𝔷.zetaAlphabet false S).op C.k) w)) (ThetaCoefficients.val_one d₁.has) comp
  have o' : (𝔱.fr n S).CutsOutRankOneEigenmodule (𝔱.crit n (C.c + b) S) (h.g.comp (C.in₀ _ _).toRingHom) e' fun T => c * mid₂ val a.coeff (FreeMonoid.lift ((𝔷.zetaAlphabet true S).op n)) T := by
    refine ⟨fun v m i T => ?_, vec⟩
    have k (x y) := RegularCompressions.has_sandwich o.has RegularCompressions.letter v m i T (mem x) (mem y)
    simp only [mid₂, Finset.mul_sum]
    constructor <;> refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun x _ => ?_
    · rw [(k x y).1]; ring
    · rw [(k x y).2]; ring
  exact ⟨⟨R, s, h.g, ks, h.ov, w, (sup_le_sup_right (sup_le_sup_right (Ideal.map_mono bot_le) _) _).trans h.prod, _, val₁,
    ⟨df.ov, df.ker, o'.has, fun T m a c u => (congrArg _ (res T m)).trans (df.theta T m a c u)⟩, d₁, ⟨e', o', su⟩, c₁⟩, h.M.on h.M.g h.ρ, h.M.ρ, h.val₂, v, f, h.inj, h.has, h.isProd, rd⟩

end Factor
end ArcCohomologyAlgebra

end ArtinAllFields.EF.RankInduction₂.Purity₃.ArcLemmas
