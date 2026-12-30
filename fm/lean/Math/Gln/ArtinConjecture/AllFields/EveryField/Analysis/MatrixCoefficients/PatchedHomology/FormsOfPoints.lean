import Gln.ArtinConjecture.AllFields.EveryField.Analysis.MatrixCoefficients.PatchedHomology.CycleCocycle
import Gln.ArtinConjecture.AllFields.EveryField.Analysis.MatrixCoefficients.PatchedHomology.OrdinaryRootForms
import Gln.ArtinConjecture.AllFields.EveryField.Analysis.MatrixCoefficients.PatchedHomology.EndomorphismAction
import Gln.ArtinConjecture.AllFields.EveryField.Analysis.MatrixCoefficients.PatchedHomology.SingularCofactor
import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Complexes.FramePolydisc
import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.PurePointDefs
noncomputable section
open scoped Classical Polynomial
namespace ArtinAllFields.EF.An.Find
open ArtinSoluble ArtinSoluble.L ArtinSoluble.CA IsLocalRing Iwasawa Filter
open ArtinSoluble.L.Loc (Curve Model Z2 Weight algHom algHom_apply)
open ArtinSoluble.L.Op (Witt)
open scoped MC
open MC (𝕆)
open Pat (OO)
attribute [local irreducible] Sh.Num.cx Sh.Num.op Sh.Num.sharp Sh.Num.blkWild
variable {p n : ℕ} [Fact p.Prime] [Fact (7 ≤ p)]

abbrev par (s : Bool) (𝒱 : Weight (n + 1)) (o : Bool) : Par (n + 1) := ⟨s, 𝒱, o, cond o 𝒱.low (-𝒱.shift)⟩

theorem par_weights_eq_cond (s) (𝒱 : Weight (n + 1)) (o i) : (par s 𝒱 o).twistedWeights i = cond o (-𝒱.wt i.rev) (𝒱.wt i) := by
  have a := 𝒱.highestWeightEq i
  have b := 𝒱.highestWeightEq i.rev
  cases o <;> simp only [Par.twistedWeights, cond_true, cond_false, Weight.shift, Fin.val_rev] at a b ⊢ <;> omega

section
variable {K : PField p} [FiniteDimensional ℚ_[p] K] [HasQuad K] {P : Par (n + 1)} {Q : Piece K P.s P.𝒱} {m : Emb p K → ℤ}

theorem big_shift {a} (h : bound P.twistedWeights ≤ a) : (n + 1 + ∑ i, P.𝒱.hw i : ℕ) ≤ a + ((∑ i, P.𝒱.hw i : ℕ) - P.k) := by
  have := big_le.trans h
  have := Int.natCast_nonneg (∑ i, P.𝒱.hw i)
  unfold Par.big at *; push_cast at *; linarith [le_abs_self P.k]

theorem neg_shift (o : ¬ (P.o ∧ n ≠ 0)) (a) : a + ((∑ i, P.𝒱.hw i : ℕ) - P.k) = (∑ i with i ≠ 0, P.𝒱.hw i : ℕ) + (a + P.twistedWeights 0) := by
  rw [Finset.filter_ne', ← Finset.sum_erase_add _ _ (Finset.mem_univ 0), Par.twistedWeights, Fin.rev_zero, hw_last_eq_zero, Fin.val_zero]
  cases h : P.o
  · rw [cond_false]; omega
  obtain rfl : n = 0 := by simpa [h] using o
  rw [cond_true, show P.𝒱.hw 0 = 0 from hw_last_eq_zero _]; omega

variable (lo : ∀ f : Crit K P.s P.𝒱, (.X : (NormalClosureIntegers K)[X]) • f ∈ Q.lo) (big : ∀ σ ∈ cmType K P.s, bound P.twistedWeights ≤ m σ)
include lo big

theorem inRange_crit (neg : ∀ σ ∈ cmType K !P.s, m σ + P.twistedWeights 0 ≤ 0) : InRange P Q.ρ m := by
  unfold InRange; split_ifs with o; exact neg
  obtain ⟨h, c, k⟩ := CofactorAnalyticity.under_cof (s := P.s) (𝒱 := P.𝒱) (m := (m · + ((∑ i, P.𝒱.hw i : ℕ) - P.k))) two_lt (fun σ h => big_shift (big σ h))
    fun σ h => (neg_shift o _).trans_le (add_le_of_nonpos_right (neg σ h))
  obtain ⟨b, dv⟩ := piece_dvd Q
  refine ⟨piece_kill Q lo, h, b + c, fun d e su sm => dv d _ e (fun x h => CofactorAnalyticity.cof_mem_mon (su h)) fun f _ => ?_⟩
  rw [← add_assoc] at sm
  refine (small_dvd (e := e + b) fun ω z => le_of_eq_of_le (congrArg norm ?_) (k d _ su sm f ω z)).imp fun g ⟨g', e⟩ => (congrArg (· ∈ Q.lo) e).mpr (lo g')
  rw [Finsupp.sum, RatioSeries.crit_sum]
  exact Finset.sum_congr rfl fun x h => by rw [Crit.smul_apply, Polynomial.aeval_C, Crit.act_apply two_lt (CofactorAnalyticity.cof_mem_mon (su h))]

theorem inRange_comp (ho : P.o = false) {𝔰 T} (le : insert 𝔰 T ⊆ cmType K !P.s) (hi : Q.hi = Crit.fil _ _ (insert 𝔰 T)) (lo' : Q.lo = Crit.fil _ _ T) (one : m 𝔰 + P.twistedWeights 0 ≤ 1)
    (neg : ∀ σ ∈ cmType K !P.s, σ ≠ 𝔰 → m σ + P.twistedWeights 0 ≤ 0) : InRange P Q.ρ m := by
  have o : ¬ (P.o ∧ n ≠ 0) := by simp [ho]
  rw [InRange, if_neg o]
  obtain ⟨h, c, k⟩ := under_companion (m := (m · + ((∑ i, P.𝒱.hw i : ℕ) - P.k))) (hp := two_lt) (s := P.s) (𝒱 := P.𝒱) (hS := le) (big := fun σ h => big_shift (big σ h))
    (neg := fun σ h => (neg_shift o _).trans_le (add_le_add le_rfl (by split_ifs with e; exacts [e ▸ one, neg σ h e])))
  obtain ⟨b, dv⟩ := piece_dvd Q
  refine ⟨piece_kill Q lo, h, b + c, fun d e su sm => dv d _ e (fun x h => CofactorAnalyticity.cof_mem_mon (su h)) ?_⟩
  rw [← add_assoc] at sm
  rw [hi, lo']; exact k d _ su sm
end

variable {D : Setting p} {𝔫 : Sh.Num D.K} {S : D.K.Lev} {W A Q : Type} [CommRing A] [CommRing Q]

theorem reg_gap [IsLocalRing A] {q : A} (r : IsRegular q) (m : q ∈ maximalIdeal A) {s t : ℕ} (ne : s ≠ t) (a b : Aˣ) : IsRegular (q ^ s * a - q ^ t * b) := by
  wlog l : s < t generalizing s t a b
  · simpa [neg_add_eq_sub] using this ne.symm (-b) (-a) (by omega)
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_lt l
  rw [add_assoc, pow_add, mul_assoc, ← mul_sub]
  exact (r.pow _).mul ((residue_ne_zero_iff_isUnit _).1 (by simp [(residue_eq_zero_iff _).2 m])).isRegular

theorem exists_flat [IsNoetherianRing A] [Algebra A Q] [IsFractionRing A Q] {w : A} {m : ℕ} (h : ∀ a : Q, w ^ m • a = 0 ↔ ∃ b, a = w • b) :
    w ^ (m + 1) = 0 ∧ ∃ a, IsRegular a ∧ ∀ b, w ^ m * b = 0 → w ∣ a * b := by
  have inj := IsFractionRing.injective A Q
  refine ⟨inj (by simpa [Algebra.smul_def, pow_succ] using (h _).2 ⟨1, rfl⟩), ?_⟩
  have (b : A) (z : w ^ m * b = 0) : ∃ a, IsRegular a ∧ w ∣ a * b := by
    obtain ⟨c, e⟩ := (h (algebraMap A Q b)).1 (by rw [Algebra.smul_def, ← map_mul, z, map_zero])
    obtain ⟨⟨x, a⟩, s⟩ := IsLocalization.surj (nonZeroDivisors A) c
    exact ⟨a, isRegular_iff_mem_nonZeroDivisors.2 a.2, x, inj (by rw [map_mul, map_mul, e, ← s, Algebra.smul_def]; ring)⟩
  choose! a r d using this
  obtain ⟨s, e⟩ := IsNoetherian.noetherian (LinearMap.ker (LinearMap.mulLeft A (w ^ m)))
  have z (b) (h : b ∈ s) : w ^ m * b = 0 := e.le (Submodule.subset_span h)
  exact ⟨∏ b ∈ s, a b, .prod fun b h => r b (z b h), fun b h => Ideal.mem_span_singleton.1 <|
    (Submodule.span_le (p := Submodule.comap (LinearMap.mulLeft A (∏ b ∈ s, a b)) (Ideal.span {w}))).2
      (fun b h => Ideal.mem_span_singleton.2 ((d b (z b h)).trans (mul_dvd_mul_right (Finset.dvd_prod_of_mem a h) b))) (e.ge h)⟩

variable (𝔫 S) in
def centre (N) (R : ℕ → Type) [∀ j, CommRing (R j)] : Subring (𝔫.Ops N S R) :=
  have key {B : Type 1} [Ring B] (a b h : B) : (a + b) * h - h * (a + b) = a * h - h * a + (b * h - h * b) ∧
    a * b * h - h * (a * b) = 1 * (a * h - h * a) * b + a * (b * h - h * b) * 1 ∧ -a * h - h * -a = -1 * (a * h - h * a) * 1 := by refine ⟨?_, ?_, ?_⟩ <;> noncomm_ring
  { carrier := {T | MC.Central 𝔫 T}
    zero_mem' _ _ := .of_forall fun _ => (congrArg Sh.Oper.Null (sub_eq_zero.2 (Commute.zero_left _))).mpr Sh.Oper.null_zero
    one_mem' _ _ := .of_forall fun _ => (congrArg Sh.Oper.Null (sub_eq_zero.2 (Commute.one_left _))).mpr Sh.Oper.null_zero
    add_mem' a b v k := ((a v k).and (b v k)).mono fun _ h => (congrArg Sh.Oper.Null (key ..).1).mpr (h.1.add h.2)
    mul_mem' a b v k := ((a v k).and (b v k)).mono fun _ h => (congrArg Sh.Oper.Null (key ..).2.1).mpr ((h.1.sandwich ..).add (h.2.sandwich ..))
    neg_mem' a v k := (a v k).mono fun _ h => (congrArg Sh.Oper.Null (key _ 0 _).2.2).mpr (h.sandwich ..) }

variable [CommRing W] [EF.IsScal p W] [Algebra ℤ_[p] W] [Algebra (Witt p) W] [IsCNL A] [PComplete p A] [Algebra (Z2 p) A] [IsAddTorsionFree A]
  {𝔣 : RankInduction₂.Frame W n S} {g : RankInduction₂.𝕋 (OO W) D.K n →+* A} {e : W →+* ℂ_[p]} {U : Std 𝔫} {𝒱 : Weight (n + 1)} {θ : 𝔣.Ops 𝔫 → A}

theorem polys_le {Z : Set (𝔣.Ops 𝔫)} (h : ∀ T ∈ Z, MC.Central 𝔫 T) : 𝔣.polys Z ≤ centre 𝔫 S _ _ := Subring.closure_le.2 <| Set.union_subset h <| by
  rintro _ (⟨v, k, rfl⟩ | ⟨a, rfl⟩) w l <;> refine .of_forall fun i => (congrArg Sh.Oper.Null (sub_eq_zero.2 ?_)).mpr Sh.Oper.null_zero
  exacts [(Sh.ExactFreeChains.hecke_comm (𝔫.isLev S i.2) ..).eq, ((Commute.one_left _).smul_left (a i)).eq]

theorem isChr_of (ch : MC.IsOpChar 𝔣 𝔫 g θ) {Z : Subring (𝔣.Ops 𝔫)} (le : Z ≤ centre 𝔫 S _ _) (f : A →+* Q) : IsChr (Z : Set (𝔣.Ops 𝔫)) (f ∘ θ) := by
  have := ch.scalar 1
  simp only [Pi.one_apply, RingHom.map_one] at this
  exact ⟨⟨Z.one_mem, (congrArg f this).trans f.map_one⟩, fun T a T' b => ⟨Z.mul_mem a b, (congrArg f (ch.mul T T' (le a) (le b))).trans (f.map_mul ..)⟩⟩

variable (A Q) in
theorem p_unit [Algebra A Q] [IsFractionRing A Q] : IsUnit (p : Q) := by
  simpa using IsLocalization.map_units (M := nonZeroDivisors A) Q ⟨p, (reg_nat (NeZero.ne p)).mem_nonZeroDivisors⟩

theorem Std.HasUnramifiedWeights.isCrys (wt : U.HasUnramifiedWeights 𝒱 𝔣.y (pt 𝔣 g)) (u s dual) : IsCrys (par s 𝒱 (inP (U.pr u) == dual)) (U.ϖ u) (U.units 𝒱 𝔣.y (pt 𝔣 g) u) (chars 𝔣 g (U.pr u) dual) := fun i w e h => by
  obtain ⟨Φ, hΦ⟩ := Blk.recip_surjective (U.ϖ u)
  have dg {w : Blk.weil (U.pr u).K} {e} (h : ‖(Blk.recip w).val‖ = ‖(U.ϖ u).val‖ ^ e) : Blk.deg w.1 = ((wp (U.pr u)).1.place.resDeg D.K.G * e : ℕ) := by
    have := pow_deg (U.unif u) h
    rwa [U.q_eq, Nat.cast_pow, ← pow_mul, ← zpow_natCast, zpow_right_inj₀ (Nat.cast_pos.2 (NeZero.pos p)) (Nat.cast_ne_one.2 (Fact.out : p.Prime).ne_one)] at this
  have d1 := dg (w := Φ) (e := 1) (by rw [hΦ, pow_one])
  rw [mul_one] at d1
  have a (i) : Units.map (pt 𝔣 g).toMonoidHom (unr (𝔣.y.δ i) (inP (U.pr u)) (𝒱.wt i) (D.B.place (U.pr u).emb) (D.B.dec (U.pr u).emb (Blk.weilToGalois w))) = (U.units 𝒱 𝔣.y (pt 𝔣 g) u i)⁻¹ ^ e :=
    U.s_eq u ▸ Units.ext ((wt u i).weil (Φ := Φ) (w := w) d1 ((dg h).trans (congrArg (· * (e : ℤ)) d1.symm)))
  have b : Units.map (pt 𝔣 g).toMonoidHom (Units.map (algebraMap ℤ_[p] 𝔣.Λ).toMonoidHom (MC.fixingCyclotomicCharacter (Blk.weilToGalois w))) = cyc A w := Units.ext <|
    RingHom.congr_fun ((padicIntHom_unique (f := (pt 𝔣 g).comp (algebraMap ℤ_[p] _))).trans (padicIntHom_unique (f := (algebraMap (Z2 p) A).comp Vec.toUnramifiedQuadraticIntegers)).symm) _
  rw [chars_eq (k := 𝒱.wt (cond (inP (U.pr u) == dual) i.rev i)), a, b, par_weights_eq_cond, Units.val_inj]
  cases inP (U.pr u) == dual <;> simp only [unit, cond_true, cond_false, zpow_one, zpow_neg, mul_inv, inv_pow, inv_inv]

theorem exists_alg {O : Type} [CommRing O] (f : O →+* A) : ∃ (_ : Algebra O A) (_ : Algebra O (𝕆 A)), IsScalarTower O A (𝕆 A) ∧ algebraMap O A = f :=
  let _ := f.toAlgebra
  let _ := Algebra.compHom (𝕆 A) f
  ⟨‹_›, ‹_›, .of_algebraMap_eq fun _ => rfl, rfl⟩

variable (g) in
def alg {O : Type} [CommRing O] (j : O →+* W) (w : 𝔣.Λ) : O[X] →+* A := (pt 𝔣 g).comp (Polynomial.eval₂RingHom ((algebraMap W _).comp j) w)

theorem alg_C {O : Type} [CommRing O] (j : O →+* W) (w : 𝔣.Λ) (a) : alg g j w (.C a) = scalars g (j a) := (congrArg (pt 𝔣 g) (Polynomial.eval₂_C ..)).trans (pt_scalar ..)
theorem alg_X {O : Type} [CommRing O] (j : O →+* W) (w : 𝔣.Λ) : alg g j w .X = pt 𝔣 g w := congrArg (pt 𝔣 g) (Polynomial.eval₂_X ..)

section
variable {K : PField p} [FiniteDimensional ℚ_[p] K] [HasQuad K] {j : NormalClosureIntegers K →+* W} {w : 𝔣.Λ} [Algebra (NormalClosureIntegers K)[X] A] (hj : ∀ a, e (j a) = (a : PadicAlgCl p)) (al : algebraMap _ A = alg g j w)
include hj al

theorem tower (cs : Consts g e) : IsScalarTower (Z2 p) (NormalClosureIntegers K)[X] A := .of_algebraMap_eq fun z => by rw [al, Polynomial.algebraMap_apply, alg_C]; exact (cs.z2 z _ (hj _)).symm

theorem ptW [Algebra (NormalClosureIntegers K)[X] (𝕆 A)] [IsScalarTower (NormalClosureIntegers K)[X] A (𝕆 A)] {C : Type} [NormedField C] [NormedAlgebra ℂ_[p] C] {x : BanachAlgebraPoint p A C} (fit : x.Fits g e) : IsPointWithWeightVariable K x.ι :=
  ⟨x.pt, fun a => by rw [IsScalarTower.algebraMap_apply _ A, al, alg_C, ← hj]; exact fit _⟩
end

theorem map_roots_eq_roots_perm {Λ : Type} [CommRing Λ] [IsLocalRing Λ] [Algebra ℤ_[p] Λ] (y : Sh.Datum (n + 1) Λ S) (x : Sh.StageRingProduct (Sh.TruncatedStageRing Λ) →+* A) (σ u k) :
    x (U.permutedOrdinaryRoots 𝒱 y σ u k) = roots 𝒱 (U.q u) (U.units 𝒱 y (x.comp (algebraMap _ _)) u) (σ k) := by
  rw [show U.permutedOrdinaryRoots 𝒱 y σ u k = roots 𝒱 (U.q u) (U.units 𝒱 y (algebraMap _ _) u) (σ k) from rfl, roots, x.map_mul, x.map_pow, map_natCast x]; rfl

theorem of_smul (c : MC.ThetaCoefficientIndex D.K) (a : A) (Θ : MC.Sys D.K A) : c.of (fun T => a • Θ T) = a • c.of Θ := by
  simp only [MC.ThetaCoefficientIndex.of, MC.co]
  rw [← (MC.𝕆.isLinear_coeff _).map_smul, ← algebraMap_smul (𝕆 A) a, map_smul, Algebra.smul_def a]; rfl

variable [IsLocalHom g]

open scoped RankInduction₂.Fr in
instance : IsLocalHom (pt 𝔣 g) := ⟨fun a u => by
  obtain ⟨e, h⟩ := RankInduction₂.Fr.frame_equiv 𝔣
  rw [pt_apply, h] at u
  exact isUnit_of_map_unit (RankInduction₂.Fr.const _) _ (isUnit_of_map_unit e _ (isUnit_of_map_unit _ _ (isUnit_of_map_unit g _ u)))⟩

theorem Holds.shows [Algebra A Q] [IsFractionRing A Q] [IsLocalRing Q] [IsArtinianRing Q] {𝓜 : Fam n 𝔣.Λ U} {σ 𝒵}
    (top : Holds U.V 𝔣.y.st ((algebraMap A Q).comp (g.comp 𝔣.x)) (fun _ => Top 𝒵 (algebraMap A Q ∘ θ)) (test 𝓜.st (U.permutedOrdinaryRoots 𝒱 𝔣.y σ))) (deep : S.IsDeep) (cs : Consts g e)
    (gap : ∀ a b, 𝒱.wt a + 1 ≠ 𝒱.wt b) (rz : IsRieszModule U.V 𝓜.st) {u Δ} (le : mon _ _ ≤ Δ) (act : ∀ i, IsAct Δ fun g => (𝓜.st i u).A g) {j : NormalClosureIntegers (U.pr u).K →+* W} {w : 𝔣.Λ} [Algebra (NormalClosureIntegers (U.pr u).K)[X] A]
    [Algebra (NormalClosureIntegers (U.pr u).K)[X] (𝕆 A)] [IsScalarTower (NormalClosureIntegers (U.pr u).K)[X] A (𝕆 A)] (hj : ∀ a, e (j a) = (a : PadicAlgCl p)) (al : algebraMap _ A = alg g j w) {m : ℕ}
    (flat : ∀ a : Q, pt 𝔣 g w ^ m • a = 0 ↔ ∃ b, a = pt 𝔣 g w • b) {s} (P : Piece (U.pr u).K s 𝒱) (kill : ∀ f : Crit (U.pr u).K s 𝒱, (.X ^ (m + 1) : (NormalClosureIntegers (U.pr u).K)[X]) • f ∈ P.lo)
    (acts : ∀ (R : Type) [CommRing R] (a : 𝔣.Λ →+* R), a w ^ (m + 1) = 0 → PieceEndomorphismsAct P (U.k 𝒱 u) (a.comp ((algebraMap W _).comp j)) (𝓜.M R a u) (a w)) :
    ∃ c : A, IsRegular c ∧ ∀ {𝔨 : MC.GlobalChoices₂ D.B} {𝔬 : MC.FieldChoices 𝔨 𝔫} {dual 𝔷 Θ T o}, s = 𝔨.s → o = (inP (U.pr u) == dual) → IsKind 𝔬 dual 𝔷 → 𝔷.IsSys 𝔣 θ Θ → 𝔷.X ⊔ S ≤ T →
      (∀ c : MC.ThetaCoefficientIndex D.K, c.S = T → (∀ a, IsOfFinOrder a → a ∈ c.U) → ∃ c', c.Terms c' ∧ 𝔷.seq 𝔣 c' ∈ 𝒵) → ∀ {𝒯 : Torus (U.pr u).K} {π}, 𝒯.IsGlobalTwistAt T π → ∀ i k : Fin (n + 1),
      σ k = cond o i.rev i → k = cond o (.last n) 0 ∨ k ≠ 0 ∧ cond o (Fin.last n) 0 ≠ 0 ∨ Δ = intg _ _ →
      Shows (𝔬.M (U.pr u)) (par s 𝒱 o) P.ρ 𝒯 (c • push _ π (Θ T)) (U.ϖ u) (U.q u) (U.units 𝒱 𝔣.y (pt 𝔣 g) u) i := by
  have ok := RankInduction₂.InductionComplexes.frame_datum_valid_of_isDeep 𝔣 deep
  have ae := RankInduction₂.InductionComplexes.frame_ae 𝔣 g
  have rq := reg_nat (A := A) (q_ne (U.unif u))
  have mq : (U.q u : A) ∈ maximalIdeal A := by
    have c := (U.unif u).card
    rw [U.q_eq, Nat.cast_pow] at c ⊢
    refine Ideal.pow_mem_of_mem _ (PComplete.mem_maximalIdeal p A) _ (Nat.pos_of_ne_zero fun z => ?_)
    rw [z, pow_zero, one_mul] at c
    exact (pow_lt_one₀ (norm_nonneg _) (((U.unif u).lt _).2 le_rfl) Module.finrank_pos.ne').ne c
  obtain ⟨c, rc, h⟩ := top.1.gives two_lt ok rz (U.permutedOrdinaryRoots_dvd_pow 𝒱 𝔣.y σ).choose_spec ae (p_unit A Q) (fun _ => 𝓜.good _ _ (ok.ring _).nil) le act
    (z := roots 𝒱 (U.q u) (U.units 𝒱 𝔣.y (pt 𝔣 g) u) ∘ σ) (funext fun k => map_roots_eq_roots_perm ..) (fun _ => (rq.pow _).mul (Units.isRegular _)) fun a b => by
      simp only [Function.comp_apply, roots, ← mul_assoc, ← pow_succ']
      exact reg_gap rq mq (by have := 𝒱.highestWeightEq (σ a); have := 𝒱.highestWeightEq (σ b); have := gap (σ a) (σ b); simp only [Fin.val_rev]; omega) _ _
  obtain ⟨nil, a, ra, fl⟩ := exists_flat flat
  have := tower hj al cs
  refine ⟨a ^ (m + 1) * c, (ra.pow _).mul rc, fun {𝔨 𝔬 dual 𝔷 Θ T o} hs ho kind sys le mem 𝒯 π at_ i k hk or => ?_⟩
  obtain ⟨τ, d, L, hτ, gv, eig⟩ := h _ _ or
  refine ⟨σ * τ, (congrArg σ hτ).trans hk, ?_⟩
  rw [mul_smul, ← algebraMap_smul (𝕆 A) c, ← map_smul (push _ π), algebraMap_smul]
  refine core (Θ := fun T => c • Θ T) (Piece.isSub (par s 𝒱 o) P) (piece_kill P kill) (al ▸ alg_X j w) nil fl kind hs (U.s_eq u ▸ ho) rfl le at_ <|
    gv.coef (f := pt 𝔣 g) ok ae rfl (fun i h u => 𝔣.small.δ i h (.of_map (pt 𝔣 g) _ (by rwa [RingHom.map_sub, RingHom.map_one]))) (rz.isTower two_lt ok)
      (fun a b h => ?_) al (fun R _ a z => acts R a (a.map_pow .. ▸ z _ ((RingHom.map_pow ..).trans nil))) eig kind le fun c e t => (mem c e t).imp fun c' h => ⟨h.1, h.2, ?_⟩
  · rw [RingHom.comp_apply, cs.inj ((hj a).trans (h.trans (cs.witt b).symm)), ← IsScalarTower.algebraMap_apply]
  · exact (of_smul ..).trans (congrArg _ (sys c c' (e ▸ le) h.1))

end ArtinAllFields.EF.An.Find
