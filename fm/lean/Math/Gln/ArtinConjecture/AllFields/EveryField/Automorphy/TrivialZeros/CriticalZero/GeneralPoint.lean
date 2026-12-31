import Gln.ArtinConjecture.AllFields.EveryField.Automorphy.TrivialZeros.CriticalZero.FlatOrder
import Gln.ArtinConjecture.AllFields.EveryField.MainConjecture.OverWitt
import Gln.ArtinConjecture.AllFields.EveryField.Automorphy.TrivialZeros.ProductFormula.Normalisations
import Gln.ArtinConjecture.AllFields.EveryField.Automorphy.TrivialZeros.ProductFormula.EulerNormRelation
import Gln.ArtinConjecture.AllFields.EveryField.MainConjecture.Duality.Laws
import Gln.ArtinConjecture.AllFields.EveryField.MainConjecture.Sheet
import Gln.ArtinConjecture.AllFields.EveryField.MainConjecture.Theta
import Gln.ArtinConjecture.AllFields.EveryField.MainConjecture.LValues
import Gln.ArtinConjecture.AllFields.EveryField.Companions.ParallelLocusDefs
import Gln.ArtinConjecture.AllFields.EveryField.Compressions.OperatorZeta
import Gln.ArtinConjecture.AllFields.EveryField.Compressions.JetComparison.Neighbourhoods
import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.TangentVectors
attribute [-instance] ArtinAllFields.GaloisLifts.Classicality₂.ClassicalControl.instFactPrimeCh
noncomputable section
namespace ArtinAllFields.EF.LocalAtP.TrivialZeros₂.CompressionModel.GeneralPointResidue
open TrivialZeroProductFormula (std)
open ArtinSoluble ArtinSoluble.CA Gal RankInduction₂ Filter IsLocalRing
open scoped Classical Matrix TensorProduct
variable {p : ℕ} [Fact p.Prime] {O : Type} [CommRing O] [IsScal p O] {D : Setting p} {A : D.Cls} {S : D.K.Lev} {n : ℕ}
open Pat (OO)
open scoped MC JetLifting RankInduction₂.Fr
open MC (IsOpChar IsVal Central)
variable {W R : Type} [CommRing W] [IsScal p W] [Algebra ℤ_[p] W] [CommRing R] {𝔫 : Sh.Num D.K} {𝔣 : Frame W n S} {J : Ideal (𝕋 (OO W) D.K n)}
  {𝔜 : Chain (OO W) A} {B : Bases (OO W) A}

variable (𝔣 J) in
def th (T : 𝔣.Ops 𝔫) : integralClosure (𝕋 (OO W) D.K n) (FractionRing (_ ⧸ J)) := Classical.epsilon fun h => h.1 = 𝔣.theta J T

theorem simple [MC.OverWitt p W] (inp : MC.Inputs) (h : B.Under 𝔜) (n) : ∀ᶠ S in high A, ∀ (𝔣 : Frame W n S) 𝔫, MC.Simple 𝔣 𝔫 (hecke (sheet 𝔜 S n)) := by
  filter_upwards [MC.simple_sheet inp (𝔜.base 0 n) (B.isBase 0 n) (fun v h => by simp [quiet, h]) (h 0 n) 0,
    (𝔜.base 0 n).eventually_isUnobstructed.filter_mono (inf_le_left : high A ≤ _)] with S h U 𝔣 𝔫
  exact h.2 𝔣 𝔫 _ ⟨le_rfl, h.1.1.trans h.1.2⟩ ((U.nice (U.at_of_std (std ∅))).prime.comap _)

section
variable (a : MC.Simple 𝔣 𝔫 J)
include a
theorem has_theta : 𝔣.Has (𝔣.ord 𝔫) (gen J) (𝔣.theta J) := by
  have := a.prime
  obtain ⟨_, val, ⟨ei, c, -, e⟩, -⟩ := a.on (g := gen J) (Ideal.ext fun _ => (IsFractionRing.to_map_eq_zero_iff (R := _ ⧸ J)).trans Ideal.Quotient.eq_zero_iff_mem)
  exact Classical.epsilon_spec ⟨val, ei, c, e⟩

theorem integral {K : Type} [Field K] {g : _ →+* K} (ker : RingHom.ker g = J) {val} (h : 𝔣.Has (𝔣.ord 𝔫) g val) {T} (c : Central 𝔫 T) : g.IsIntegralElem (val T) := by
  let _ := (g.comp 𝔣.ι).toAlgebra
  obtain ⟨N, fg, hN⟩ := (a.tight ker).bounded
  have : IsIntegral (OO 𝔣.Λ) (val T) := .of_mem_of_fg (Algebra.adjoin _ {val T}) (fg.of_le (by
    rw [Algebra.adjoin_eq_span, Submodule.span_le, ← Submonoid.powers_eq_closure]
    rintro _ ⟨k, rfl⟩; exact (hN _ _ ((a.sc ker h c).pow k)).1)) _ (Algebra.subset_adjoin rfl)
  exact .of_comp (f := 𝔣.ι) this

theorem coe_th {T} (c : Central 𝔫 T) : (th 𝔣 J T).1 = 𝔣.theta J T :=
  have := a.prime
  Classical.epsilon_spec (p := fun h : integralClosure (𝕋 (OO W) D.K n) (FractionRing (_ ⧸ J)) => h.1 = 𝔣.theta J T) ⟨⟨_, integral a (g := gen J)
    (Ideal.ext fun _ => (IsFractionRing.to_map_eq_zero_iff (R := _ ⧸ J)).trans Ideal.Quotient.eq_zero_iff_mem) (has_theta a) c⟩, rfl⟩

end

theorem exists_field {T U : Type} [CommRing T] [CommRing U] (d : T →+* U) (I : Ideal U) [I.IsPrime] :
    ∃ (K : Type) (_ : Field K) (g : U →+* K) (j : FractionRing (T ⧸ I.comap d) →+* K), RingHom.ker g = I ∧ j.comp (gen _) = g.comp d ∧
    ∀ (θ : integralClosure T (FractionRing (T ⧸ I.comap d))) (a b), (∀ s t : T, t • θ = algebraMap _ _ s → d t * a - d s * b ∈ I) → g b * j θ = g a := by
  obtain ⟨K, _, g, rfl, -⟩ := MC.LValueAlgebra.point I ‹_›
  obtain ⟨j, hj⟩ : ∃ j : FractionRing (T ⧸ (RingHom.ker g).comap d) →+* K, ∀ t, j (algebraMap T _ t) = g (d t) :=
    ⟨IsFractionRing.lift (A := T ⧸ (RingHom.ker g).comap d) (RingHom.kerLift_injective (g.comp d)), fun t => IsFractionRing.lift_algebraMap (A := T ⧸ (RingHom.ker g).comap d) _ t⟩
  refine ⟨K, _, g, j, rfl, RingHom.ext hj, fun θ a b h => ?_⟩
  obtain ⟨s, t, ne, e⟩ := JetLifting.norm_frac θ
  have k : j (algebraMap T _ t * θ.1) = j (algebraMap T _ s) := congrArg j ((Algebra.smul_def t θ.1).symm.trans (congrArg Subtype.val e))
  have h : g _ = 0 := h s t e
  simp only [map_sub, map_mul, hj] at h k
  exact mul_left_cancel₀ (a := g (d t)) ne (by linear_combination g b * k - h)

theorem isVal_plain [IsDomain R] [Algebra (OO W) R] (a : MC.Simple 𝔣 𝔫 (hecke (sheet 𝔜 S n))) (U : IsUnobstructed₃ (𝔜.pt 0 n) S) {x} {h : NormalisedHeckeRing 𝔜 S n →ₐ[OO W] R} (ab : Above h x) :
    IsVal 𝔣 𝔫 (plainDataHom (OO W) D n).toRingHom ((sheet 𝔜 S n).comap (plainToLadder _ D n)) x.toRingHom (h ∘ th 𝔣 _) := by
  have := (U.nice (U.at_of_std (std ∅))).prime
  obtain ⟨K, _, g, j, ker, e, fr⟩ := exists_field (data (OO W) D.K n).toRingHom (sheet 𝔜 S n)
  have e : j.comp (gen _) = (g.comp (plainToLadder (OO W) D n).toRingHom).comp (plainDataHom (OO W) D n).toRingHom := e.trans (congrArg (g.comp ·.toRingHom) JetLifting.plainToLadder_data.symm)
  refine ⟨ab.1, K, _, g.comp (plainToLadder (OO W) D n).toRingHom, j ∘ 𝔣.theta (hecke (sheet 𝔜 S n)), congrArg (Ideal.comap (plainToLadder (OO W) D n)) ker,
    by rw [← e]; exact (has_theta a).map j, fun T c => ?_⟩
  obtain ⟨x, y, r, e, m⟩ := ab.2 (th 𝔣 _ T)
  refine ⟨x, y, r.ne_zero, (congrArg (_ * j ·) (coe_th a c)).symm.trans (fr _ _ _ fun s t k => ?_), e⟩
  have := m s t k
  rw [map_sub, map_mul, map_mul] at this
  rw [← JetLifting.plainToLadder_data]; exact this

end ArtinAllFields.EF.LocalAtP.TrivialZeros₂.CompressionModel.GeneralPointResidue

namespace ArtinAllFields.EF.LocalAtP.TrivialZeros₂.CompressionModel
open ArtinSoluble ArtinSoluble.CA Gal RankInduction₂ Filter IsLocalRing
open Pat (OO)
open Rat.JetComparison (near_and near_mono near_ne seg_one)
variable {p : ℕ} [Fact p.Prime] {W : Type} [CommRing W] [IsScal p W] {D : Setting p} {A : D.Cls} {S : D.K.Lev}

theorem toK_comp_dataP₂ {n} : (toK W D Empty n).comp (plainDataHom W D n) = plainDataHom W D n := by
  have := Ser.isLocalHom_ser ((toK W D Empty n).comp (plainDataHom W D n))
  refine (Dat.hom_map _).symm.trans (congrArg (Dat.hom W) ?_)
  refine (congrArg (Dat.map (toK W D Empty n)) (Dat.map_hom (RankInduction₂.Rep.dat_mem (P := (uP W D Empty n).toSol) fun a => Pl.uP_mem' (.inl a)))).trans ?_
  exact (Sol.dat_map _ (toK W D Empty n).toRingHom).symm.trans (congrArg (·.dat) (JetLifting.map_toK_eq_plain (O := W) (D := D) (n := n)))

theorem order_open {τ : Type} {w : Ser W τ} {I Y 𝔭} (h : IsRibbon w I Y) (fl : FlatAt w I 𝔭) (reg : RegAt Y 𝔭) (ch : ↑p ∉ 𝔭) {m J} (_ : IsNoetherianRing (Ser W τ ⧸ (J : Ideal _)))
    (le : J ≤ I (m + 1)) (cut : ∃ f ∉ 𝔭, ∀ r ∈ I (m + 1), f * r ∈ J) : ∃ u ∉ 𝔭, ∀ (E : Scal W) [Module.Finite W E.Λ] [Module.Flat W E.Λ] {R} (x : Tay E _ R), x.pt u ≠ 0 → J ≤ x.ker →
      Nonempty (Order x (I (m + 1)) w m) := by
  have no {K} (l : J ≤ K) := isNoetherianRing_of_surjective _ _ _ (Ideal.Quotient.factor_surjective l)
  have := no le
  have := no (K := Y) (le.trans (h.one ▸ h.anti (by omega)))
  have pr := reg.1
  obtain ⟨a, ha, cut⟩ := cut
  obtain ⟨b, hb, sm⟩ := (reg.smoothAt ch).isOpen
  obtain ⟨c, hc, fl⟩ := LocalRingUniversalProperty.uniform pr (h.le_sat fl pr 1 (m + 1))
  rw [h.one, pow_one] at fl
  refine ⟨a * b * c, pr.mul_notMem (pr.mul_notMem ha hb) hc, fun E _ _ R x ne l => ?_⟩
  rw [map_mul, map_mul, mul_ne_zero_iff, mul_ne_zero_iff] at ne
  have q : x.prime.IsPrime := RingHom.ker_isPrime _
  replace l : I (m + 1) ≤ x.ker := fun r m => (unit_jet.2 ne.1.1).mul_right_eq_zero.1 ((map_mul x.f _ _).symm.trans (l (cut r m)))
  have l' : I (m + 1) ≤ x.prime := fun r m => by_contra fun n => (unit_jet.2 n).ne_zero (l m)
  have hw : w ∈ x.prime := q.mem_of_pow_mem (m + 1) (l' (by simpa [h.zero] using h.pow_mul (m + 1) 0 1))
  exact nonempty_order h (fun r m => (mem_sat q).2 ⟨c, ne.2, fl r m⟩) (SmoothAt.regAt (.of_ringEquiv (RingEquiv.quotientBot W).symm)
    (sm _ q (fun r m => (q.mem_or_mem (sup_le l' ((Ideal.span_singleton_le_iff_mem _).2 hw) (fl r m))).resolve_left ne.2) ne.1.2)) l

variable [Algebra ℤ_[p] W] {X : Rat.Ctx W A}

theorem near_comp (ok : X.Ok) : ∀ᶠ S in high A, ∀ {f : X.Ops _ S}, X.Picks f → ∀ m, Rat.Near (X.B.P 0 (2 * D.b) 0 S) fun E z => Module.Finite (OO W) E.Λ → Module.Flat (OO W) E.Λ →
    ∀ {R} {x : Tay E _ R} {val}, X.JetAt 0 (m + 1) z x S → X.IsCompressionAtJet f x val → ∃ (J : _) (M : Order x J (uP _ D Empty _).w m) (val' : _), plainSolutionIdeal _ 0 D.K.G S ≤ J ∧
      Rat.IsComp X.𝔱 _ 0 S (X.Z _ S) ((algebraMap M.Λ M.Q).comp (M.y.comp (plainDataHom _ D _)).toRingHom) val' ∧ ∀ T ∈ X.polys _ S, M.o (val' T) = val T := by
  filter_upwards [ok.ribbon seg_one, ok.smooth seg_one] with S ⟨rb, no⟩ ⟨sm, _⟩ f pk m
  obtain ⟨a, ⟨_, form, -⟩, own, u, hu, comp⟩ := pk (m + 1) m.succ_pos
  have le : onC X.V S (m + 1) (2 * D.b) 0 ≤ X.C _ 0 (m + 1) S := le_sat rb.prime
  obtain ⟨v, hv, ord⟩ := order_open rb sm.flat sm.reg (by rw [Ideal.mem_comap, map_natCast]; exact sm.char) (no (m + 1)).1 le (sm.cut _)
  refine near_mono (near_and sm.prime (near_and sm.prime own (near_ne hu)) (near_and sm.prime (near_ne hv) (near_ne form.one)))
    fun E z _ _ ⟨⟨own, hu⟩, hv, one⟩ _ _ R x val jet o => ?_
  rw [← jet.1] at hu hv one
  obtain ⟨M⟩ := ord E x hv jet.2
  obtain ⟨val', comp, e⟩ := comp M.Q ((algebraMap M.Λ _).comp M.y.toRingHom) (M.unit.2 ((M.e_y u).trans_ne hu))
    fun r m => (congrArg (algebraMap M.Λ M.Q) (M.ker m)).trans (RingHom.map_zero _)
  refine ⟨_, M, val', Rat.JetComparison.plainSolutionIdeal_le_onC.trans le, comp, fun T m => ?_⟩
  rw [(own R x jet).2 val o T m, Rat.Ctx.value, Ring.eq_mul_inverse_iff_mul_eq _ _ _ (unit_jet.2 one), ← M.o_y, ← M.o_y, mul_comm, ← RingHom.map_mul]
  exact congrArg M.o (e T m)

theorem Order.has {n b} {E : Scal (OO W)} {R} {x : Tay E (PlainUniversalRingEmpty (OO W) D n) R} {J w m} (M : Order x J w m) {val Z}
    (h : Rat.IsComp X.𝔱 n b S Z ((algebraMap M.Λ M.Q).comp (M.y.comp (plainDataHom _ D _)).toRingHom) val) :
    (X.𝔱.fr n S).Has ((X.𝔱.fr n S).ord X.𝔱.𝔫) (((algebraMap E.Λ E.κ).comp x.pt.toRingHom).comp (plainDataHom (OO W) D n).toRingHom) fun T => R.r (M.o (val T)) := by
  have := isLocalHom_of_nontrivial (R.r.toRingHom.comp M.o)
  have := h.ord.map (ResidueField.lift (R.r.toRingHom.comp M.o))
  exact Eq.mp (congrArg₂ _ (RingHom.ext fun a => (M.res _).trans (congrArg _ (M.e_y _))) rfl) this

theorem near_theta [MC.OverWitt p W] (inp : MC.Inputs) (un : X.B.Under X.𝔜) (n) : ∀ᶠ S in high A, S.IsDeep ∧ Rat.Near (X.B.P 0 n 0 S) fun E z => ∀ {h : NormalisedHeckeRing X.𝔜 S n →ₐ[OO W] E.Λ} {y val},
    y = z.comp (toK _ D Empty n) → Above h (z.comp (toK _ D Empty n)) →
    (X.𝔱.fr n S).Has ((X.𝔱.fr n S).ord X.𝔱.𝔫) (((algebraMap E.Λ E.κ).comp y.toRingHom).comp (plainDataHom (OO W) D n).toRingHom) val →
      ∀ T, MC.Central X.𝔱.𝔫 T → val T = algebraMap _ _ (h (GeneralPointResidue.th (X.𝔱.fr n S) _ T)) := by
  filter_upwards [MC.simple_sheet inp (X.𝔜.base 0 n) (X.B.isBase 0 n) (fun v h => by simp [quiet, h]) (un 0 n) 0, GeneralPointResidue.simple inp un n,
    high_le (X.𝔜.base 0 n).eventually_isUnobstructed, high_le (Lo.eventually_far_un (X.B.isBase 0 n))] with S par sh V (U : Lo.IsUnobstructedBasePoint _ _ _)
  specialize sh (X.𝔱.fr n S) X.𝔱.𝔫
  obtain ⟨c, hc, tight⟩ := (par.2 (X.𝔱.fr n S) X.𝔱.𝔫 _ ⟨par.1.1.trans par.1.2, le_rfl⟩ ((U.isLocus Lo.par_blk (Lo.blk_core.trans U.core)).min.1.1.comap _)).tight_open
  refine ⟨sh.deep, plainDataHom _ D n c, hc, fun E z loc le ne h y val ey ab has T cen => ?_⟩
  have dat (a) : y (plainDataHom _ D n a) = z (plainDataHom _ D n a) := ey ▸ congrArg z (DFunLike.congr_fun toK_comp_dataP₂ a)
  rw [← ey] at ab
  obtain ⟨l, K, _, g, v, ker, has', fr⟩ := GeneralPointResidue.isVal_plain sh V ab
  obtain ⟨a, b, hb, e, e'⟩ := fr T cen
  have inj := FaithfulSMul.algebraMap_injective E.Λ E.κ
  have nz {a : E.Λ} := map_eq_zero_iff _ inj (x := a)
  have := MC.Simple.carry (g := g) (by rwa [ker, show Ideal.comap _ (Ideal.comap _ _) = hecke (sheet X.𝔜 S n) from congrArg (Ideal.comap · (sheet X.𝔜 S n)) JetLifting.plainToLadder_data])
    (tight _ _ (fun a m => by exact nz.2 ((dat a).trans (le m))) (by exact nz.not.2 ((dat c).trans_ne ne))) (fun a m => by exact nz.2 (l (ker.le m))) has' has cen e
  exact mul_left_cancel₀ (nz.not.2 hb) (this.trans ((congrArg (algebraMap E.Λ E.κ) e').symm.trans (RingHom.map_mul ..)))

variable [Algebra (L.Op.Witt p) W] {n : ℕ} {T : D.K.Lev}

variable (X) in
theorem letter_eq (c : OpenSubgroup T.LevelClassGroup × T.LevelClassGroup × ℤ) : ∃ c', MC.ThetaCoefficientIndex.Terms ⟨T, c.1, c.2.1, c.2.2⟩ c' ∧ ∀ 𝔷, X.letter n S 𝔷 T c = 𝔷.seq _ c' := by
  have h := Classical.epsilon_spec (MC.ThetaCoefficientIndex.exists_terms D.fixed_K ⟨T, c.1, c.2.1, 0⟩)
  refine ⟨_, ?_, fun _ => by rw [Rat.Ctx.letter]⟩
  exact ⟨h.stages, fun _ => rfl, h.mem⟩

theorem central {𝔨 : MC.GlobalChoices₂ D.B} (𝔬 : MC.FieldChoices 𝔨 X.𝔱.𝔫) (d) (l : 𝔬.X ⊔ S ≤ T) (c) : MC.Central X.𝔱.𝔫 (X.letter n S (Companions₂.zetaOfOperator 𝔬 d) T c) := by
  obtain ⟨c', t, e⟩ := letter_eq (n := n) (S := S) X c
  rw [e, Companions₂.zetaOfOperator]; cases d
  exacts [𝔬.central (𝔬.isSeq l t), 𝔬.central_dual (𝔬.isSeq l t)]

end ArtinAllFields.EF.LocalAtP.TrivialZeros₂.CompressionModel
