import Gln.ArtinConjecture.AllFields.EveryField.Compressions.ThinPolynomialHartogs
import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.ThetaRules
import Gln.ArtinConjecture.AllFields.EveryField.Compressions.JetComparison.MeasureRatio
import Gln.ArtinConjecture.AllFields.EveryField.Compressions.JetComparison.GermDescent
import Gln.ArtinConjecture.AllFields.EveryField.Compressions.JetComparison.JetSummand
noncomputable section
namespace ArtinAllFields.EF.Rat.JetComparison
open ArtinSoluble ArtinSoluble.CA Gal RankInduction₂ LocalAtP Filter IsLocalRing
open Pat (OO)
open scoped Classical TensorProduct
variable {p : ℕ} [Fact p.Prime] {W : Type} [CommRing W] [IsScal p W] [Algebra ℤ_[p] W] {D : Setting p} {A : D.Cls} {n n' b b' m : ℕ} {S : D.K.Lev}
  {𝔭 I : Ideal (PlainUniversalRingEmpty (OO W) D n)} {X : Ctx W A} {E : LocalAtP.Scal (OO W)}

theorem near_and {Φ Ψ} (q : 𝔭.IsPrime) : Rat.Near 𝔭 Φ → Rat.Near 𝔭 Ψ → Rat.Near 𝔭 fun E z => Φ E z ∧ Ψ E z
  | ⟨f, a, h⟩, ⟨g, b, k⟩ => ⟨f * g, q.mul_notMem a b, fun E z i l ne => (mul_ne_zero_iff.1 (map_mul z f g ▸ ne)).imp (h E z i l) (k E z i l)⟩
theorem near_mono {Φ Ψ : ∀ E : LocalAtP.Scal (OO W), (PlainUniversalRingEmpty (OO W) D n →ₐ[OO W] E.Λ) → Prop} (h : Rat.Near 𝔭 Φ)
    (H : ∀ (E : LocalAtP.Scal (OO W)) (z : PlainUniversalRingEmpty (OO W) D n →ₐ[OO W] E.Λ), IsLocalHom z → 𝔭 ≤ RingHom.ker z → Φ E z → Ψ E z) : Rat.Near 𝔭 Ψ :=
  h.imp fun _ h => ⟨h.1, fun E z i l ne => H E z i l (h.2 E z i l ne)⟩
theorem near_comap {Φ 𝔮} (g : PlainUniversalRingEmpty (OO W) D n' →ₐ[OO W] PlainUniversalRingEmpty (OO W) D n) (e : 𝔭.comap g = 𝔮) : Rat.Near 𝔮 Φ → Rat.Near 𝔭 fun E z => Φ E (z.comp g)
  | ⟨f, a, h⟩ => ⟨g f, fun m => a (e.le m), fun E _ i l => h E _ (LocalAtP.NearRatio.loc_comp i g) fun _ m => l (e.ge m)⟩
theorem near_ne {u} (h : u ∉ overK 𝔭) : Rat.Near 𝔭 fun _ z => z.comp (toK _ D Empty n) u ≠ 0 := ⟨_, h, fun _ _ _ _ => id⟩
theorem near_sat (q : 𝔭.IsPrime) (l : plainSolutionIdeal _ 0 D.K.G S ≤ I) :
    Rat.Near 𝔭 fun E z => ∀ {R} (x : Tay E _ R), x.pt = z.comp (toK _ D Empty n) → I ≤ x.ker → sat I (overK 𝔭) ≤ x.ker := by
  have := (RealPair.std_zero_K_G (n := n)).isCNL_quotient_plainSolutionIdeal₂ (O := OO W) (S := S)
  obtain ⟨u, ne, h⟩ := FlaggedLoci.exists_denom (𝔭 := overK 𝔭) (q.comap _) (isNoetherianRing_of_surjective _ _ _ (Ideal.Quotient.factor_surjective l))
  exact ⟨_, ne, fun E z _ _ ne R x e l r m => kill x ((unit_iff x).2 (e ▸ ne)) (l (h r m))⟩

variable (X S b 𝔭) in
structure Spot : Prop extends X.Smooth n b S 𝔭 where
  le : 𝔭 ≤ X.B.pt 0 n
  flag : conditionSolutionIdeal _ 0 D.F (RankInduction₂.blk D b) S ≤ 𝔭
  avoids : (uP (OO W) D Empty n).Avoids (OO W) 1 𝔭
  based : JetLifting.Based S
  unob : IsUnobstructed₃ (X.𝔜.pt 0 n) S
  nice : RankInduction₂.Nice (X.Y n b S) (JetLifting.lifts S (overK 𝔭)) (X.𝔜.pt 0 n)
  lifts : (JetLifting.lifts S (overK 𝔭)).comap (plainToLadder _ D n) = overK 𝔭

theorem spot (ok : X.Ok) {𝔠} (c : IsPar 𝔠 n) (le : ∀ {S}, 𝔠.ideal (OO W) (uP (OO W) D Empty n).toLoc ≤ parallelDiagonalIdeal _ 0 (quiet D (0 + n)) S) :
    ∀ᶠ S in high A, ∀ {b}, X.Smooth n b S (parallelLocus 0 (X.B.pt 0 n) 𝔠 S) → Spot b S (parallelLocus 0 (X.B.pt 0 n) 𝔠 S) X := by
  filter_upwards [high_le (Lo.eventually_far_un (X.B.isBase 0 n)), high_le (X.𝔜.base 0 n).eventually_isUnobstructed, high_le JetLifting.far_based] with S (U : Lo.IsUnobstructedBasePoint _ _ _) V B b s
  have L := U.isLocus c (le.trans U.core)
  have N := JetLifting.nice_par U B V (ok.under 0 n) c (le.trans U.core)
  exact ⟨s, L.le, (U.isLocus Lo.par_blk (Lo.blk_core.trans U.core)).min.1.2.trans s.ge, L.avoids, B, V, ⟨N.1.1,
    (JetLifting.nice_par U B V (ok.under 0 n) Lo.par_blk (Lo.blk_core.trans U.core)).1.ge.trans (sup_le_sup_left (Ideal.map_mono (Ideal.comap_mono s.ge)) _), N.1.3, N.1.4⟩, N.2⟩

theorem formAt_mono {a : X.OperatorForm n S} (h : X.FormAt b m 𝔭 a) (l : I ≤ 𝔭) : X.FormAt b m I a := h.imp fun _ h => h.mono l
theorem mem_polys {T} (h : T ∈ X.Z n S) : T ∈ X.polys n S := Subring.subset_closure (.inl h)

namespace Spot
variable (h : Spot b S 𝔭 X)
include h
theorem Y_le (l : conditionSolutionIdeal _ 0 D.K.G (RankInduction₂.blk D b) S ≤ I) : X.Y n b S ≤ sat (JetLifting.lifts S I) (JetLifting.lifts S (overK 𝔭)) :=
  (h.unob.sat_eq (h.unob.at_of_std std_blk) h.nice).ge.trans (sat_mono (JetLifting.all_le l) le_rfl)

theorem near (l : (sheet X.𝔜 S n).comap (plainToLadder _ D n) ≤ I) (le : I ≤ overK 𝔭) : Rat.Near 𝔭 fun E z => ∀ {R} (x : Tay E _ R), x.pt = z.comp (toK _ D Empty n) →
    I ≤ x.ker → ∀ r, plainToLadder _ D n r ∈ sat (JetLifting.lifts S I) (JetLifting.lifts S (overK 𝔭)) → r ∈ x.ker :=
  near_mono (near_sat h.prime (le_sup_left.trans ((parallelIdeal_le_comap_locus h.unob std_nil).trans l))) fun _ _ _ _ H _ x e k _ m =>
    H x e k (h.lifts ▸ descend h.based h.nice.1 (good_sheet h.unob l) (sup_le_sup_left (Ideal.map_mono le) _) m)

theorem near_Y : Rat.Near 𝔭 fun E z => ∀ {R} (x : Tay E _ R), x.pt = z.comp (toK _ D Empty n) → (sheet X.𝔜 S n).comap (plainToLadder _ D n) ≤ x.ker →
    x.sol.toPar = x.const.toPar → X.PlainLocus n b S ≤ x.ker := by
  have a := (parallelIdeal_le_comap_locus h.unob std_blk).trans h.reg.le
  refine near_mono (h.near le_sup_left (sup_le ((Ideal.comap_mono (sheet_le h.unob)).trans h.reg.le) a)) fun E z _ k H R x e l c r m => ?_
  have f := sup_le_iff.1 ((parallelIdeal_le_comap_locus h.unob std_nil).trans l)
  refine H x e (sup_le l (sup_le f.1 (blk_le f.2 fun v g i j w ι => ?_))) r (h.Y_le le_sup_right m)
  have d : x.f ((uP _ D Empty n).δ v g i) = algebraMap _ _ (x.pt ((uP _ D Empty n).δ v g i)) := congrArg (·.δ v g i) c
  have : x.pt ((uP _ D Empty n).δ v g i - epow (OO W) g.1 j) = 0 := e ▸ k (a (Ideal.mem_sup_right (Ideal.subset_span (.wt v g i j w ι))))
  rw [map_sub, sub_eq_zero] at this
  rw [RingHom.mem_ker, map_sub, d, this, epow, AlgHom.commutes, AlgHom.commutes]
  exact sub_self _
end Spot

theorem smul_eps {T : Type} [CommRing T] {J : Ideal T} {x u v} (th : RankInduction₂.gen J v * x = RankInduction₂.gen J u) (i : IsIntegral T x) :
    v • (Classical.epsilon fun h : integralClosure T (FractionRing (T ⧸ J)) => h.1 = x) = algebraMap _ _ u := Subtype.ext <| by
  rw [Subalgebra.coe_smul, Classical.epsilon_spec (p := fun h : integralClosure T (FractionRing (T ⧸ J)) => h.1 = x) ⟨⟨_, i⟩, rfl⟩, Algebra.smul_def]
  exact th

theorem cross {R : Type} [CommRing R] {J : Ideal R} {a b c d s t : R} (h : a * t - s * b ∈ J) (k : c * t - s * d ∈ J) : t * (a * d - c * b) ∈ J := by
  convert sub_mem (J.mul_mem_left d h) (J.mul_mem_left b k) using 1; ring

variable (X) in
def ordOf (T : X.Ops n S) : NormalisedHeckeRing X.𝔜 S n := Classical.epsilon fun h : NormalisedHeckeRing X.𝔜 S n => h.1 = (X.𝔱.fr n S).theta (RankInduction₂.hecke (sheet X.𝔜 S n)) T

variable (ok : X.Ok) (s : IsSeg D 0 n b) (pos : 0 < m)
include ok s pos

theorem theta : ∀ᶠ S in high A, ∀ {𝔭} {a : X.OperatorForm n S}, Spot b S 𝔭 X → X.FormAt b m 𝔭 a → ∀ T ∈ X.polys n S,
    DefAt ((X.𝔱.fr n S).ThU (sheet X.𝔜 S n) T) (JetLifting.lifts S (overK 𝔭)) ∧ ∃ u v, (X.𝔱.fr n S).Th (RankInduction₂.hecke (sheet X.𝔜 S n)) T u v ∧ v • ordOf X T = algebraMap _ _ u ∧
      ∀ c d, c * RankInduction₂.data _ _ n v - RankInduction₂.data _ _ n u * d ∈ sheet X.𝔜 S n → plainToLadder _ D n (a T) * d - c * plainToLadder _ D n (a 1) ∈ X.Y n b S := by
  filter_upwards [ok.line 0 n (n + 1), ok.line 0 n b, ok.letter n, high_le far_isLevel, ok.form_comp s] with S L L' hZ ⟨lev, dp⟩ comp 𝔭 a h fa T hT
  rw [locus_nil] at L
  have U := h.unob
  have N := U.nice (U.at_of_std std_nil)
  have := L.noeth dp N.1 N.2
  have := L.prime
  have i := inner (b := b) U
  have le := sheet_le (b := b) U
  obtain ⟨u, v, ne, th⟩ := L.defAt dp N.1 N.2 hZ (i.smooth (X.𝔜.base 0 n) lev U (U.at_of_std std_nil) rfl).1 hT
  obtain ⟨γ, c⟩ := comp m pos a (formAt_mono fa h.ge)
  have c := (c T hT).2 u v (L.th_mono dp N.1 N.2 hZ L' (Ideal.comap_mono le) hT th)
  have r := U.regAt (U.at_of_std std_nil) ⟨h.nice.1, le.trans h.nice.ge, h.nice.3, h.nice.4⟩
  have e := L.integral dp hZ hT
  have e := smul_eps (J := RankInduction₂.hecke (sheet X.𝔜 S n)) th e
  exact ⟨(L.defAtU dp N.1 N.2 hZ r hT).2, u, v, th, e, fun _ _ k => (i.prime.mem_or_mem (cross c (le k))).resolve_left ne⟩

theorem near_two (s' : IsSeg D 0 n b') : ∀ᶠ S in high A, ∀ {𝔭} {a a' : X.OperatorForm n S}, Spot b S 𝔭 X → Spot b' S 𝔭 X → X.FormAt b m 𝔭 a → X.FormAt b' m 𝔭 a' →
    Rat.Near 𝔭 fun E z => ∀ {R} (x : Tay E _ R), x.pt = z.comp (toK _ D Empty n) → onC X.V S 1 n b ⊔ onC X.V S 1 n b' ≤ x.ker →
      ∀ T ∈ X.polys n S, x.f (a' T) * x.f (a 1) = x.f (a T) * x.f (a' 1) := by
  filter_upwards [theta ok s pos, theta ok s' pos, ok.ribbon s, ok.ribbon s'] with S t t' r r' 𝔭 a a' h h' f f'
  refine near_mono (near_and h.prime (near_sat (I := onC X.V S 1 n b ⊔ onC X.V S 1 n b') h.prime (le_sup_of_le_left plainSolutionIdeal_le_onC))
    (h.near (I := X.PlainLocus n b S ⊔ X.PlainLocus n b' S) (le_sup_of_le_left (Ideal.comap_mono (sheet_le h.unob))) (sup_le h.reg.le h'.reg.le))) fun E z _ _ H R x e l T hT => ?_
  have cut {b I} (h : Spot b S 𝔭 X) (l : onC X.V S 1 n b ≤ I) : X.C n b 1 S ≤ sat I (overK 𝔭) := fun r m =>
    Ideal.subset_span ((h.cut 1).imp fun _ k => ⟨k.1, l (k.2 r m)⟩)
  rw [← map_mul, ← map_mul, ← sub_eq_zero, ← map_sub]
  refine H.2 x e ((sup_le (r.1.one.ge.trans (cut h le_sup_left)) (r'.1.one.ge.trans (cut h' le_sup_right))).trans (H.1 x e l)) _ ?_
  obtain ⟨⟨c, d, ne, k⟩, u, v, th, -, y⟩ := t h f T hT
  obtain ⟨-, u', v', th', -, y'⟩ := t' h' f' T hT
  have := h.nice.1
  rw [map_sub, map_mul, map_mul]
  exact Smo.sat_cancel ne (cross (h'.Y_le (le_sup_of_le_right (parallelIdeal_le_comap_locus h.unob std_blk)) (y' _ _ (k _ _ th')))
    (h.Y_le (le_sup_of_le_left (parallelIdeal_le_comap_locus h.unob std_blk)) (y _ _ (k _ _ th))))

variable [Algebra (ArtinSoluble.L.Op.Witt p) W]

structure AdmissibleNeighbourhood (𝔷 : MC.OperatorMeasure X.𝔱.𝔫) (k : Kind (OO W) D) (b m : ℕ) (a : X.OperatorForm n S) (z : PlainUniversalRingEmpty (OO W) D n →ₐ[OO W] E.Λ) : Prop where
  seg : IsSeg D 0 n b
  ne : 1 ∉ X.B.P 0 n b S
  loc : IsLocalHom z
  flag : conditionSolutionIdeal _ 0 D.F (RankInduction₂.blk D b) S ≤ RingHom.ker z
  mem : onC X.V S m n b ≤ RingHom.ker (z.comp (toK _ D Empty n))
  big : Big z
  letter : ∀ τ : Line k S, Prim k τ.T' → ∀ c, X.letter n S 𝔷 τ.T' c ∈ X.Z n S
  good : ∀ {τ : Line k S} {χ α}, Prim k τ.T' → Line.IsSmall χ → τ.Fits χ z α →
    Good τ χ (onC X.V S m n b) (a 1) (a ∘ X.letter n S 𝔷 τ.T') (z.comp (toK _ D Empty n)) α
  main : ∀ {τ : Line k S} {χ α}, Prim k τ.T' → Line.IsSmall χ → τ.Fits χ z α →
    ∀ x : Tay E _ E.pt, x.pt = z.comp (toK _ D Empty n) → X.ratio 𝔷 τ χ a x α = τ.Γ χ x.sol.mat α
  ord : ∀ {R} (x : Tay E _ R) (h : Tay E (NormalisedHeckeRing X.𝔜 S n) R), x.pt = z.comp (toK _ D Empty n) → Above h.f x.f → x.sol.toPar = x.const.toPar →
    onC X.V S m n b ≤ x.ker ∧ ∀ T ∈ X.polys n S, h.f (ordOf X T) = Ctx.value a x T

theorem eventually_near_fair {𝔷 k} (bd : X.Bounded 𝔷 k) (main : X.Main 𝔷 k) : ∀ᶠ S in high A, ∀ {𝔭} {a : X.OperatorForm n S}, Spot b S 𝔭 X → X.FormAt b m 𝔭 a →
    Rat.Near 𝔭 fun _ z => AdmissibleNeighbourhood 𝔷 k b m a z := by
  filter_upwards [theta ok s pos, ok.ribbon s, bd s, main s, ok.form_le s] with S t ⟨r, _⟩ bd main low 𝔭 a h fa
  have q := h.prime
  have ⟨g, fg⟩ := fa
  obtain ⟨f, ne, cut⟩ := h.cut m
  obtain ⟨u, hu, sp⟩ := LocalAtP.TwistedMatrixFreeness.spans_nakayama (X.B.isBase 0 n).prime (X.B.isBase 0 n).spans
  have big : Rat.Near 𝔭 fun _ z => Big z := ⟨u, fun m => hu (h.le m), fun _ _ _ _ ne => ⟨u, ne, sp⟩⟩
  have le : onC X.V S m n b ≤ X.PlainLocus n b S := (le_sat r.prime).trans ((r.anti pos).trans r.one.le)
  refine near_mono (near_and q (main 𝔭 q h.ge h.le h.avoids a ⟨g, low _ _ _ _ h.1 fg 1 pos⟩) (near_and q (near_ne ne) (near_and q (near_ne fg.one)
    (near_and q big h.near_Y)))) fun E z loc l ⟨M, ne, one, big, Y⟩ => ?_
  refine ⟨s, fun m => q.one_notMem (h.ge m), loc, h.flag.trans l, fun _ m => l (h.reg.le (le m)), big, fun τ pr => (bd _ (τ.le.trans τ.le') pr).1,
    fun {τ χ α} pr sm fit => ⟨sm, plainSolutionIdeal_le_onC, LocalAtP.NearRatio.loc_comp loc _, one, fits_toK fit, fun x e => (M τ χ α pr sm fit x e).1, _, f, ne, cut,
      fun B _ _ π => (bd _ (τ.le.trans τ.le') pr).2 m pos a B π (formAt_mono fa h.ge)⟩,
    fun pr sm fit x e => (M _ _ _ pr sm fit x e).2, fun x y e ab c => ⟨le.trans (Y x e ab.1 c), fun T hT => ?_⟩⟩
  obtain ⟨-, u, v, -, th, H⟩ := t h fa T hT
  obtain ⟨i, j, reg, val, k⟩ := ab.2 (ordOf X T)
  have d (u) : plainToLadder (OO W) D n (plainDataHom _ D n u) = RankInduction₂.data _ _ n u := DFunLike.congr_fun JetLifting.plainToLadder_data u
  have k := k u v th
  rw [map_sub, map_mul, map_mul, d, d, mul_comm] at k
  have k := H _ _ k
  rw [← map_mul, ← map_mul, ← map_sub] at k
  have k := Y x e ab.1 c k
  rw [RingHom.mem_ker, map_sub, map_mul, map_mul] at k
  exact (Ring.eq_mul_inverse_iff_mul_eq _ _ _ ((unit_iff x).2 (e ▸ one))).2 (reg.1 (by linear_combination x.f (a 1) * val - k))

end ArtinAllFields.EF.Rat.JetComparison
