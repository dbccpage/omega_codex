import Gln.ArtinConjecture.AllFields.EveryField.MainConjecture.OverWitt
import Gln.ArtinConjecture.AllFields.EveryField.Automorphy.TrivialZeros.ProductFormula.Normalisations
import Gln.ArtinConjecture.AllFields.EveryField.Automorphy.TrivialZeros.ProductFormula.EulerNormRelation
import Gln.ArtinConjecture.AllFields.EveryField.MainConjecture.Duality.Laws
import Gln.ArtinConjecture.AllFields.EveryField.MainConjecture.Sheet
import Gln.ArtinConjecture.AllFields.EveryField.MainConjecture.Theta
import Gln.ArtinConjecture.AllFields.EveryField.MainConjecture.LValues
import Gln.ArtinConjecture.AllFields.EveryField.MainConjecture.Edge
import Gln.ArtinConjecture.AllFields.EveryField.Companions.ParallelLocusDefs
import Gln.ArtinConjecture.AllFields.EveryField.Compressions.OperatorZeta
attribute [-instance] ArtinAllFields.GaloisLifts.Classicality₂.ClassicalControl.instFactPrimeCh
noncomputable section
namespace ArtinAllFields.EF.LocalAtP.TrivialZeros₂.TrivialZeroProductFormula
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

theorem norm : IsNorm (integralClosure (𝕋 (OO W) D.K n) (FractionRing (_ ⧸ J))) J := by
  have := a.prime
  have : IsCNL (_ ⧸ J) := by
    obtain ⟨Λ, _, _, _, _, c, -, su, rfl⟩ := a.exists_ring
    exact isCNL_of_surjective_of_nontrivial (RingHom.quotientKerEquivOfSurjective su).symm.toRingHom (RingEquiv.surjective _)
  exact isNorm J (JetLifting.residue_quot (p := p) J) _

theorem char_aux [IsCNL R] {K : Type} [Field K] (i : R →+* K) (inj : Function.Injective i) (g : _ →+* R) (l : IsLocalHom g) (ker : ∀ x, g x = 0 ↔ x ∈ J) {val θ}
    (h : 𝔣.Has (𝔣.ord 𝔫) (i.comp g) val) (e : ∀ T, Central 𝔫 T → i (θ T) = val T) : IsOpChar 𝔣 𝔫 g θ :=
  have := inj.isDomain i
  IsVal.isOpChar (I := ⊥) (h := g) (s := .id R) (by rwa [show Ideal.comap g ⊥ = J from Ideal.ext ker])
    ⟨bot_le, K, _, i, val, (RingHom.injective_iff_ker_eq_bot _).1 inj, h, fun T c => ⟨θ T, 1, by simp [e T c]⟩⟩ l

theorem isOpChar [IsLocalRing R] (h : integralClosure (𝕋 (OO W) D.K n) (FractionRing (_ ⧸ J)) →+* R) (l : IsLocalHom (h.comp (algebraMap (𝕋 (OO W) D.K n) _))) :
    IsOpChar 𝔣 𝔫 (h.comp (algebraMap _ _)) (h ∘ th 𝔣 J) := by
  have := a.prime
  obtain ⟨c, loc, _, -, ker⟩ := norm a
  have := c.isLocalRing
  have := local_of_comp (algebraMap (𝕋 (OO W) D.K n) _) integralClosure.isIntegral h l
  exact (char_aux a (Subalgebra.val _).toRingHom Subtype.val_injective _ loc ker (has_theta a) fun _ => coe_th a).map h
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

theorem isVal [IsDomain R] [Algebra (OO W) R] (a : MC.Simple 𝔣 𝔫 (hecke (sheet 𝔜 S n))) (U : IsUnobstructed₃ (𝔜.pt 0 n) S) (b : JetLifting.Based S) {s : _ →ₐ[OO W] R}
    (fl : Cond.all (OO W) n {} S ≤ RingHom.ker s) {h : NormalisedHeckeRing 𝔜 S n →ₐ[OO W] R} (ab : Above h (s.comp (plainToLadder _ D n))) :
    IsVal 𝔣 𝔫 (data (OO W) D.K n).toRingHom (sheet 𝔜 S n) s.toRingHom (h ∘ th 𝔣 _) := by
  have := (U.nice (U.at_of_std (std ∅))).prime
  obtain ⟨K, _, g, j, ker, e, fr⟩ := exists_field (data (OO W) D.K n).toRingHom (sheet 𝔜 S n)
  refine ⟨locus_le U ∅ b (good U) fl ab.1, K, _, g, j ∘ 𝔣.theta (hecke (sheet 𝔜 S n)), ker, by rw [← e]; exact (has_theta a).map j, fun T c => ?_⟩
  obtain ⟨x, y, r, e, m⟩ := ab.2 (th 𝔣 _ T)
  refine ⟨plainToLadder _ D n x, plainToLadder _ D n y, r.ne_zero, (congrArg (_ * j ·) (coe_th a c)).symm.trans (fr _ _ _ fun s t k => ?_), e⟩
  have := m s t k
  rw [map_sub, map_mul, map_mul] at this
  rw [← JetLifting.plainToLadder_data]; exact this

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

theorem above_comp [Algebra O R] {𝔜 : Chain O A} {h : NormalisedHeckeRing 𝔜 S n →ₐ[O] R} {x} (ab : Above h x) :
    h.toRingHom.comp (algebraMap (𝕋 O D.K n) _) = (x.comp (plainDataHom O D n)).toRingHom := RingHom.ext fun t => by
  obtain ⟨a, b, r, e, m⟩ := ab.2 (algebraMap _ _ t)
  have : x _ = 0 := ab.1 (m t 1 (one_smul ..))
  rw [map_one, one_mul, map_sub, sub_eq_zero, map_mul, mul_comm] at this
  exact r.1 (e.trans this)

theorem exists_rep [IsCNL R] [Algebra (OO W) R] (s : 𝒰 (OO W) D.K n →ₐ[OO W] R) [IsLocalHom s] (le : sols (OO W) n S ≤ RingHom.ker s) :
    ∃ x : MatRep D.K.G (Fin (n + 1)) R, ⇑x = ((uS (OO W) D.K n).map s).mat ∧
      ∀ q, ((uT (OO W) D.K n).Q q).map (s.toRingHom.comp (data (OO W) D.K n).toRingHom) = (x (frob q.1) - 1).charpoly := by
  have := JetLifting.local_alg (p := p) s
  have h := ((sols_le_ker s).1 le).rep
  refine ⟨⟨⟨((uS (OO W) D.K n).map s).mat, by rw [Sol.mat, h.one]; exact toMat_one _⟩, fun g k => by
    show toMat _ _ = _; rw [h.mul]; exact toMat_orderMul ..⟩, rfl, fun q => ?_⟩
  rw [← Polynomial.map_map, ← Summands₂.Q_map, show Dat.map (data (OO W) D.K n).toRingHom _ = _ from map_data, Summands₂.Q_dat, ← Matrix.charpoly_map,
    ← RingHom.mapMatrix_apply, map_sub, map_one, RingHom.mapMatrix_apply, Sol.mat, map_toMat]; rfl

theorem hecke_eq [Nontrivial R] {g : 𝕋 (OO W) D.K n →+* R} {x : MatRep D.K.G (Fin (n + 1)) R} (h : ∀ q, ((uT (OO W) D.K n).Q q).map g = (x (frob q.1) - 1).charpoly) :
    ∀ v ∉ S.primes, (MC.eig 𝔣 g).hecke v = (x (frob v)).charpolyRev := fun v m => by
  refine (dif_neg fun w : Wild v => m (w.mem S)).trans ?_
  rw [← Polynomial.reflect_map, Polynomial.map_comp, h, ← (Matrix.scalar _).map_one, Matrix.charpoly_sub_scalar, Polynomial.comp_assoc, ← Matrix.reverse_charpoly]
  simp [Polynomial.reverse]

variable [Algebra (L.Op.Witt p) W] {𝔨 : MC.GlobalChoices₂ D.B} (𝔬 : MC.FieldChoices 𝔨 𝔫) [IsCNL R] {Θ Θ' : MC.Sys D.K R} {T : D.K.Lev}

theorem sys_unique {𝔷 : MC.OperatorMeasure 𝔫} {θ} (h : 𝔷.IsSys 𝔣 θ Θ) (h' : 𝔷.IsSys 𝔣 θ Θ') (l : 𝔷.X ⊔ S ≤ T) : Θ T = Θ' T := meas_inj <| funext fun c =>
  let ⟨_, t⟩ := MC.ThetaCoefficientIndex.exists_terms D.fixed_K ⟨T, c.1, c.2.1, c.2.2⟩; (h _ _ l t).trans (h' _ _ l t).symm

theorem terms_k {c : MC.ThetaCoefficientIndex D.K} {c'} (h : c.Terms c') (k) : MC.ThetaCoefficientIndex.Terms { c with k } fun m => { c' m with k } := by
  cases h; constructor <;> first | assumption | simp

theorem meas_eq (X : Rat.Ctx W A) {𝔷 : MC.OperatorMeasure X.𝔱.𝔫} {θ} (h : 𝔷.IsSys (X.𝔱.fr n S) θ Θ) (l : 𝔷.X ⊔ S ≤ T) : meas (Θ T) = θ ∘ X.letter n S 𝔷 T :=
  funext fun c => h ⟨T, c.1, c.2.1, c.2.2⟩ _ l (terms_k (Classical.epsilon_spec (MC.ThetaCoefficientIndex.exists_terms D.fixed_K ⟨T, c.1, c.2.1, 0⟩)) c.2.2)

theorem zetaOfOperator_X (d) : (Companions₂.zetaOfOperator 𝔬 d).X = 𝔬.X := by cases d <;> rfl

theorem exists_sys [PComplete p R] [Algebra (OO W) R] (d) {g : _ →+* R} {θ} (dp : S.IsDeep) (v : IsOpChar 𝔣 𝔫 g θ) : ∃ Θ, (Companions₂.zetaOfOperator 𝔬 d).IsSys 𝔣 θ Θ := by
  cases d; exacts [𝔬.exists_sys dp v, (𝔬.exists_sys_dual dp v).imp fun _ => And.left]

theorem down_eq [PComplete p R] [Algebra (OO W) R] (k : Kind (OO W) D) {g : _ →+* R} {θ} (dp : S.IsDeep) (v : IsOpChar 𝔣 𝔫 g θ) (h : (Companions₂.zetaOfOperator 𝔬 k.dual).IsSys 𝔣 θ Θ)
    {x : MatRep D.K.G (Fin (n + 1)) R} (hx : ∀ q, ((uT (OO W) D.K n).Q q).map g = (x (frob q.1) - 1).charpoly) :
    ∃ y : MatRep D.K.G _ R, (∀ g, y g = k.rep x g) ∧ ∀ T ≥ 𝔬.X ⊔ S, ∀ T' (l : T ≤ T'), MC.down l (Θ T') = MC.euler y T T' * Θ T := by
  obtain ⟨_ | _, _, _, _⟩ := k
  · exact ⟨x, fun _ => rfl, fun T m T' => 𝔬.down_eq dp v h (hecke_eq hx) m⟩
  obtain ⟨Θ', h', e⟩ := 𝔬.exists_sys_dual dp v
  exact ⟨MC.dualRep x, fun _ => rfl, fun T m T' l => by rw [sys_unique h h' m, sys_unique h h' (le_trans m l)]; exact e x (hecke_eq hx) T m T' l⟩

variable (𝔜 S) in
def SysAt [Algebra (OO W) R] {𝔱 : ComplexChoices W D} (𝔷 : MC.OperatorMeasure 𝔱.𝔫) (x : PlainUniversalRingEmpty (OO W) D n →ₐ[OO W] R) (Θ : MC.Sys D.K R) : Prop :=
  ∃ h : NormalisedHeckeRing 𝔜 S n →ₐ[OO W] R, Above h x ∧ 𝔷.IsSys (𝔱.fr n S) (h ∘ th (𝔱.fr n S) _) Θ

def faceUnit [PComplete p R] (f : L.Op.Witt p →+* R) [IsLocalHom f] (a b : ℕ) (P : Par D.K n R) : Bool → MC.𝔸 R (wildLev D.K).H
  | false => 𝔬.unit f a b (MC.determinantAboveP (P.sub 0 a)) (MC.determinantAboveP (P.sub (a + 1) b))
  | true => 𝔬.unit f b a (MC.determinantAboveP (P.sub (a + 1) b))⁻¹ (MC.determinantAboveP (P.sub 0 a))⁻¹

theorem isUnit_faceUnit [PComplete p R] (f : L.Op.Witt p →+* R) [IsLocalHom f] (a b) (P : Par D.K n R) (d) : IsUnit (faceUnit 𝔬 f a b P d) := by
  cases d <;> exact (((𝔬.isUnit_kap _ _).map (MC.measureRingMap f)).map (MC.tw _)).map (Iwasawa.push _ _)

variable [MC.OverWitt p W] (inp : MC.Inputs) (un : B.Under 𝔜) (lt : n < 3 * D.N)
include inp un lt

theorem simpleBase {c k} (l : c + k ≤ n) : MC.SimpleBase A (summand (𝔜.pt 0 n) c k) :=
  ⟨(𝔜.base 0 n).summand l, by filter_upwards [sheet_summand un lt l, simple inp un k] with S e h; rwa [e]⟩

theorem at_face (𝔱 : ComplexChoices W D) (a : ℕ) : ∀ᶠ S in high A, ∀ (R : Type) [CommRing R] [IsCNL R] [IsDomain R] [Algebra (OO W) R] (x : PlainUniversalRingEmpty (OO W) D n →ₐ[OO W] R), IsLocalHom x →
    (Cond.locus { zero := {a} } (𝔜.pt 0 n) S).comap (plainToLadder _ D n) ≤ RingHom.ker x → ∃ s, JetLifting.IsLift S s x ∧ Cond.locus { zero := {a} } (𝔜.pt 0 n) S ≤ RingHom.ker s ∧
    ∀ (𝔷 : MC.OperatorMeasure 𝔱.𝔫) Θ, (SysAt S 𝔜 𝔷 x Θ → 𝔷.IsSheetEigenvalue 𝔱 (𝔜.pt 0 n) S s.toRingHom Θ) ∧ ∀ c k, c + k ≤ n → (∀ j < n, j + 1 = c ∨ j = c + k → j = a) →
      SysAt S 𝔜 𝔷 (x.comp (subSolutionHom _ D n c k)) Θ → 𝔷.IsSheetEigenvalue 𝔱 (summand (𝔜.pt 0 n) c k) S (s.comp (subMap _ _ _ c k)).toRingHom Θ := by
  have F := Set.finite_Iic n
  filter_upwards [F.eventually_all.2 fun k _ => (simple inp un k).and ((𝔜.base 0 k).eventually_isUnobstructed.filter_mono inf_le_left),
    F.eventually_all.2 fun c _ => F.eventually_all.2 fun k _ => eventually_imp_distrib_left.2 (sheet_summand (c := c) (k := k) un lt),
    JetLifting.far_based.filter_mono (inf_le_left : high A ≤ _)] with S H eq b R _ _ _ _ x _ le₀
  obtain ⟨s, l, le⟩ := exists_lift (H n (le_refl n)).2 _ b x le₀
  obtain rfl := l.eq
  refine ⟨s, l, le, fun 𝔷 Θ => ⟨fun ⟨h, ab, sy⟩ => ⟨_, isVal ((H n (le_refl n)).1 ..) (H n (le_refl n)).2 b l.le ab, sy⟩, fun c k m t ⟨h, ab, sy⟩ => ?_⟩⟩
  have hk : k ≤ n := by omega
  refine ⟨_, ?_, sy⟩
  rw [eq c (by omega : c ≤ n) k hk m]
  rw [AlgHom.comp_assoc, plainToLadder_sub m] at ab
  have U := (H n (le_refl n)).2
  exact isVal ((H k hk).1 ..) (H k hk).2 b (fun r h => le ((U.nice (U.at_of_std (std {a}))).ge (Cond.all_le_summand (𝔠 := { zero := {a} }) m t (JetLifting.flag_le h)))) ab

theorem product {𝔱 : ComplexChoices W D} (𝔬 : MC.FieldChoices 𝔨 𝔱.𝔫) (d) {a b : ℕ} (e : a + b + 1 = n) : ∀ᶠ S in high A, ∃ u : (L.Op.Witt p)ˣ,
    ∀ (R : Type) [CommRing R] [IsCNL R] [IsDomain R] [PComplete p R] [Algebra (OO W) R]
    (f : L.Op.Witt p →+* R) [IsLocalHom f] (x : PlainUniversalRingEmpty (OO W) D n →ₐ[OO W] R) (Θ Θ₁ Θ₂), f = (MC.const W R).comp (algebraMap _ _) →
    IsLocalHom x → (Cond.locus { zero := {a} } (𝔜.pt 0 n) S).comap (plainToLadder _ D n) ≤ RingHom.ker x →
    SysAt S 𝔜 (Companions₂.zetaOfOperator 𝔬 d) x Θ → SysAt S 𝔜 (Companions₂.zetaOfOperator 𝔬 d) (x.comp (subSolutionHom _ D n 0 a)) Θ₁ → SysAt S 𝔜 (Companions₂.zetaOfOperator 𝔬 d) (x.comp (subSolutionHom _ D n (a + 1) b)) Θ₂ →
    ∀ T ≥ 𝔬.X ⊔ S, Θ T = f u • (MC.glob (wildLev D.K) T (faceUnit 𝔬 f a b ((uP (OO W) D Empty n).map x).toPar d) * Θ₁ T * Θ₂ T) := by
  filter_upwards [at_face inp un lt 𝔱 a, 𝔬.edge 𝔱 inp d e (fun _ _ => simpleBase inp un lt) ⟨𝔜.base 0 n, simple inp un n⟩] with S F P
  refine P.imp fun u P R _ _ _ _ _ f _ x Θ Θ₁ Θ₂ hf lx le h h₁ h₂ => ?_
  obtain ⟨s, l, le, F⟩ := F R x lx le
  have h := (F _ _).1 h
  have h₁ := (F _ _).2 _ _ (by omega) (by intros; omega) h₁
  have h₂ := (F _ _).2 _ _ (by omega) (by intros; omega) h₂
  rw [show ((uP (OO W) D Empty n).map x).toPar = ((uS (OO W) D.K n).map s).toPar by rw [← l.eq, JetLifting.map_comp, JetLifting.map_plainToLadder]; rfl]
  cases d <;> exact P R f s _ _ _ hf l.loc le h h₁ h₂

end ArtinAllFields.EF.LocalAtP.TrivialZeros₂.TrivialZeroProductFormula
