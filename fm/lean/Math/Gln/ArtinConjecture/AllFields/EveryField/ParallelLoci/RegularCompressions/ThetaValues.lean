import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Purity.ThetaDeformationDefs
import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.ThetaRules
import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Branches.Loci
import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.AutomorphicLocus.ResolvingSummand
import Gln.ArtinConjecture.AllFields.RigidSpaces.Summand.Localization
namespace ArtinAllFields.EF.ParallelLoci.RegularCompressions
open CategoryTheory IsLocalRing RankInduction₂ RankInduction₂.Purity₃ HomologicalComplex
open Pat (OO)
variable {R k : Type} [CommRing R] [Field k]

theorem sandwich {E : Type*} [Ring E] (F : E →+ R) {h : E} {s : Set E} {t} (e : ∀ T, F (T * h) = t * F T ∧ F (h * T) = t * F T)
    (c : ∀ u ∈ s, ∀ x y, F (x * (u * h) * y) = F (x * (h * u) * y)) (T) {x y} (a : x ∈ Subring.closure s) (b : y ∈ Subring.closure s) :
    F (x * (T * h) * y) = t * F (x * T * y) ∧ F (x * (h * T) * y) = t * F (x * T * y) := by
  have k {u} (m : u ∈ Subring.closure s) : ∀ x y, F (x * (u * (h * y))) = F (x * (h * (u * y))) := by
    induction m using Subring.closure_induction with
    | mem u m => simpa only [mul_assoc] using c u m
    | mul u v _ _ a b => intro x y; simpa only [mul_assoc, a] using b (x * u) y
    | _ => clear e c; simp [*, mul_add, add_mul]
  exact ⟨by rw [← (e _).1]; simpa [mul_assoc] using (k b (x * T) 1).symm, by rw [← (e _).2]; simpa [mul_assoc] using k a 1 (T * y)⟩

theorem exists_gen {g : R →+* k} {J} (e : RingHom.ker g = J) : ∃ φ : _ →+* k, φ.comp (gen J) = g := by
  subst e
  have := RingHom.ker_isPrime g
  exact ⟨IsFractionRing.lift g.kerLift_injective, RingHom.ext fun r => IsFractionRing.lift_algebraMap g.kerLift_injective (Ideal.Quotient.mk _ r)⟩

theorem frac_iff {U : Type} [CommRing U] (f : R →+* U) (Y : Ideal U) [Y.IsPrime] {J} (e : Y.comap f = J) : ∃ ι : _ →+* _, ∀ θ a c,
    (∀ a' c', gen J c' * θ = gen J a' → a * f c' - f a' * c ∈ Y) ↔ gen Y c * ι θ = gen Y a := by
  subst e
  obtain ⟨ι, h⟩ := exists_gen (g := (gen Y).comp f) (J := Y.comap f) (Ideal.ext fun _ => ThetaCoefficients.gen_eq_zero (J := Y))
  replace h (r) : gen Y (f r) = ι (gen _ r) := congr($h r).symm
  refine ⟨ι, fun θ a c => ?_⟩
  simp only [← ThetaCoefficients.gen_eq_zero (J := Y), map_sub, map_mul, h]
  refine ⟨fun H => ?_, fun H a' c' e => by rw [← H, ← e, map_mul]; ring⟩
  obtain ⟨a', c', m, e⟩ := ThetaCoefficients.exists_frac θ
  have := H a' c' e
  rw [← e, map_mul] at this
  exact mul_left_cancel₀ ((map_ne_zero ι).2 (ThetaCoefficients.gen_eq_zero.not.2 m)) (by linear_combination -this)

open _root_.ArtinAllFields.OperatorCalculus.OperatorSummand in
theorem kills_ext {Ω : Type*} {Y : ArtinAllFields.OperatorCalculus.Cx k} {Y' : ArtinAllFields.OperatorCalculus.Cx R} {a : Ω → (Y ⟶ Y)} {b : Ω → (Y' ⟶ Y')} {φ T j} (e : Sh.AutomorphicLocus.Ext a b φ) (z : homologyMap (a T) j = 0) :
    homologyMap (b T) j = 0 := by
  refine (Sh.AutomorphicLocus.Kills.flat (fun x h => ?_) e (let := φ.toAlgebra; (inferInstance : Module.Flat k R))).homology
  obtain ⟨c, m⟩ := cls_of_d h
  exact Cls.exists_d (by simpa [H, z] using m.map (a T)) (by omega)

variable {p : ℕ} [Fact p.Prime] {W : Type} [CommRing W] [IsScal p W] [Algebra ℤ_[p] W] {D : Setting p} {A : D.Cls} {n b : ℕ} {S : D.K.Lev} {𝔱 : ComplexChoices W D}
  {𝔶 𝔭 Y : Ideal (𝒰 (OO W) D.K n)} {𝔞 : LevelAlphabet 𝔱 S}

section
variable {𝔣 : Frame W n S} {𝔫 : Sh.Num D.K} {Z : Set (𝔣.Ops 𝔫)} {τ : 𝔣.Tower 𝔫} {x y : 𝔣.Ops 𝔫}

theorem kills_map {g : 𝕋 (OO W) D.K n →+* k} {J j} (e : RingHom.ker g = J) (z : homologyMap (𝔣.op τ (gen J) x) j = 0) : homologyMap (𝔣.op τ g x) j = 0 := by
  have : J.IsPrime := e ▸ RingHom.ker_isPrime g
  obtain ⟨φ, rfl⟩ := exists_gen e
  exact kills_ext (a := 𝔣.op τ (gen J)) (𝔣.exists_iso τ _ φ) z

theorem has_sandwich {g : 𝕋 (OO W) D.K n →+* R} {val} (h : 𝔣.Has τ g val) (hZ : ∀ T ∈ Z, 𝔣.IsLetter T) (v : TamePrime D.K) (m : v.1 ∉ S.primes) (i T) (a : x ∈ 𝔣.polys Z) (b : y ∈ 𝔣.polys Z) :
    val (x * (T * 𝔫.hecke _ S _ v.1 i) * y) = g ((uT _ _ n).rev v i) * val (x * T * y) ∧
      val (x * (𝔫.hecke _ S _ v.1 i * T) * y) = g ((uT _ _ n).rev v i) * val (x * T * y) := by
  have k {T U} (H : ArtinAllFields.OperatorCalculus.Htpy (𝔣.op τ g T) (𝔣.op τ g U)) (x y) : val (x * T * y) = val (x * U * y) := by
    obtain ⟨c, e⟩ := h.2
    rw [← e, ← e, ThetaCoefficients.op_mul _ y, ThetaCoefficients.op_mul _ y, ThetaCoefficients.op_mul x, ThetaCoefficients.op_mul x]
    exact ThetaCoefficients.val_htpy c ((H.some.compRight _).compLeft _)
  refine sandwich (ThetaCoefficients.valAdd h) (h.1 v m i) (fun u l => k ?_) T a b
  obtain l | ⟨w, j, rfl⟩ | ⟨c, rfl⟩ := l
  · apply Sh.patchOp_htpy; exacts [ThetaCoefficients.isAE_comp_lim (g.comp 𝔣.ι), (hZ u l).comm v.1 i]
  · exact 𝔣.hecke_comm ..
  · exact ⟨.ofEq (congrArg (𝔣.op τ g) (funext fun j => (smul_one_mul (c j) (𝔫.hecke (n + 1) S (Sh.TruncatedStageRing 𝔣.Λ) v.1 i j)).trans (mul_smul_one _ _).symm))⟩

theorem thetaValue_mul (q : Y.IsPrime) (h : 𝔣.IsLine 𝔫 (hecke Y)) (hZ : ∀ T ∈ Z, 𝔣.IsLetter T) (m : y ∈ 𝔣.polys Z) {a c a' c'} (u : 𝔣.ThU Y x a c) (v : 𝔣.ThU Y y a' c') :
    𝔣.ThU Y (x * y) (a * a') (c * c') := by
  obtain ⟨ι, i⟩ := frac_iff (data (OO W) D.K n).toRingHom Y (J := hecke Y) rfl
  obtain ⟨e, su, k⟩ := h.line
  refine (i (𝔣.theta _ (x * y)) _ _).2 ?_
  rw [ThetaCoefficients.val_mul k su hZ y m, ι.map_mul, RingHom.map_mul, RingHom.map_mul, ← (i (𝔣.theta _ x) _ _).1 u, ← (i (𝔣.theta _ y) _ _).1 v, mul_mul_mul_comm]
end

theorem letter : ∀ T ∈ 𝔞.set n, (𝔱.fr n S).IsLetter T := Set.forall_mem_range.2 (𝔞.letter n)

theorem cuts_map {R' : Type} [CommRing R'] {τ val} {g : 𝕋 (OO W) D.K n →+* R} (h : 𝔞.Cuts τ g val) (φ : R →+* R') : 𝔞.Cuts τ (φ.comp g) (φ ∘ val) :=
  h.elim fun _ h => ⟨_, h.1.map φ, fun T m => h.2 T (Finsupp.support_mapRange m)⟩

theorem sheet_le (U : IsUnobstructed₃ 𝔶 S) : Cond.locus {} 𝔶 S ≤ (blk D b).locus 𝔶 S := by
  refine locus_mono (Ideal.span_mono fun r h => ?_) le_rfl U U Branches₂.std_sheet.valid (U.at_of_std (Branches₂.std_blk b))
  induction h with
  | w => exact .w
  | tri _ _ _ _ h => exact .tri _ _ _ _ h
  | chr => exact .chr ..
  | tors _ _ _ h => exact .tors _ _ _ h
  | _ => simp_all [Across]

variable (r : Ready 𝔱 A 𝔶 S)
include r

theorem deep : S.IsDeep := (show A.Level from ⟨S, r.level⟩).isDeep

variable (N : Nice ((blk D b).locus 𝔶 S) 𝔭 𝔶)
include N

theorem exists_thetaValue {T} (m : T ∈ (𝔱.fr n S).polys (𝔞.set n)) : ∃ a, ∃ c ∉ 𝔭, (𝔱.fr n S).ThU (Cond.locus {} 𝔶 S) T a c :=
  have M := Branches₂.nice r.unob Branches₂.std_sheet
  (r.line.defAtU (deep r) M.prime M.ge letter (r.unob.regAt (r.unob.at_of_std Branches₂.std_sheet) { N with ge := (sheet_le r.unob).trans N.ge }) m).2

theorem theta_mul {s : 𝒰 (OO W) D.K n →+* k} (e : RingHom.ker s = 𝔭) {val} (h : 𝔞.IsTheta 𝔶 s val) :
    ∀ x ∈ (𝔱.fr n S).polys (𝔞.set n), ∀ y ∈ (𝔱.fr n S).polys (𝔞.set n), val (x * y) = val x * val y := fun x i y j => by
  obtain ⟨a, c, m, u⟩ := exists_thetaValue r N i
  obtain ⟨a', c', m', v⟩ := exists_thetaValue r N j
  have := h _ (Subring.mul_mem _ i j) _ _ (thetaValue_mul (Branches₂.nice r.unob Branches₂.std_sheet).prime r.line letter j u v)
  rw [s.map_mul, s.map_mul, ← h x i _ _ u, ← h y j _ _ v, mul_mul_mul_comm] at this
  exact mul_left_cancel₀ (mul_ne_zero (fun z => m (e.le z)) fun z => m' (e.le z)) this

end ArtinAllFields.EF.ParallelLoci.RegularCompressions
