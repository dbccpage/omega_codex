import Gln.ArtinConjecture.AllFields.EveryField.LocalAtP.Lift
import Gln.ForMathlib.Compatibility.MemLp
import Gln.ArtinConjecture.AllFields.EveryField.LocalAtP.Lifting.Normalisation
import Gln.ArtinConjecture.AllFields.EveryField.LocalAtP.Lifting.Polydisc
import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.SummandsAndTwists
import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Unobstructedness
noncomputable section
namespace ArtinAllFields.EF.LocalAtP.TrivialZeros₂.TrivialZeroProductFormula
open ArtinSoluble ArtinSoluble.CA Gal RankInduction₂ Filter IsLocalRing
open scoped Classical Matrix TensorProduct
variable {p : ℕ} [Fact p.Prime] {O : Type} [CommRing O] [IsScal p O] {D : Setting p} {A : D.Cls} {S : D.K.Lev} {n : ℕ}

section
variable {T B : Type} [CommRing T] [IsLocalRing T] [CommRing B] [IsDomain B] (J : Ideal T) [IsCNL (T ⧸ J)]

theorem isCNL_and_isLocalHom_of_finite (f : T →+* B) (fin : f.Finite) (le : J ≤ RingHom.ker f) : IsCNL B ∧ IsLocalHom f := by
  have := isCNL_of_finite_of_isDomain (Ideal.Quotient.lift J f le) (.of_comp_finite (f := Ideal.Quotient.mk J) fin)
  exact ⟨this, ((local_hom_TFAE f).out 1 5).2 (eq_maximalIdeal (Ideal.isMaximal_comap_of_isIntegral_of_isMaximal' f fin.to_isIntegral _))⟩

variable (B) in
structure IsNorm [Algebra T B] : Prop where
  normalisationCompleteNoetherianLocal : IsCNL B
  loc : IsLocalHom (algebraMap T B)
  fin : Module.Finite T B
  normal : IsIntegrallyClosed B
  ker : ∀ a, algebraMap T B a = 0 ↔ a ∈ J

theorem isNorm [J.IsPrime] (res : CharP (ResidueField (T ⧸ J)) p ∧ IsAlgClosed (ResidueField (T ⧸ J))) (K : Type) [Field K] [Algebra T K] [Algebra (T ⧸ J) K]
    [IsScalarTower T (T ⧸ J) K] [IsFractionRing (T ⧸ J) K] : IsNorm (integralClosure T K) J := by
  obtain ⟨_, _⟩ := res
  have := finite_integralClosure p (T ⧸ J) K K
  have := integralClosure.isIntegrallyClosedOfFiniteExtension (R := T ⧸ J) K (L := K)
  have := Module.Finite.trans (R := T) (T ⧸ J) (integralClosure (T ⧸ J) K)
  have e : integralClosure (T ⧸ J) K ≃ₐ[T] integralClosure T K := Subalgebra.equivOfEq ((integralClosure (T ⧸ J) K).restrictScalars T) _
    (Subalgebra.ext fun x => ⟨isIntegral_trans (A := T ⧸ J) x, IsIntegral.tower_top⟩)
  have fin := Module.Finite.equiv e.toLinearEquiv
  have ker (a) : algebraMap T (integralClosure T K) a = 0 ↔ a ∈ J := Subtype.ext_iff.trans <| show algebraMap T K a = 0 ↔ _ by
    rw [IsScalarTower.algebraMap_apply T (T ⧸ J) K, IsFractionRing.to_map_eq_zero_iff]; exact Ideal.Quotient.eq_zero_iff_mem
  have h := isCNL_and_isLocalHom_of_finite J _ (RingHom.finite_algebraMap.2 fin) fun a => (ker a).2
  exact ⟨h.1, h.2, fin, .of_equiv e.toRingEquiv, ker⟩

theorem inj_aux {T H R : Type} [CommRing T] [CommRing H] [CommRing R] [Algebra T H] [Algebra T R] (f : H →ₐ[T] R)
    (h : ∀ x : H, ∃ a t : T, t • x = algebraMap _ _ a ∧ (algebraMap T R a = 0 → x = 0)) : Function.Injective f :=
  (injective_iff_map_eq_zero _).2 fun x z => let ⟨a, t, e, k⟩ := h x; k (by rw [← f.commutes, ← e, map_smul, z, smul_zero])

theorem exists_over {T' : Type} [CommRing T'] [Algebra O T] [J.IsPrime] (res : CharP (ResidueField (T ⧸ J)) p ∧ IsAlgClosed (ResidueField (T ⧸ J))) (d : T' →+* T) :
    ∃ (R : Type) (_ : CommRing R) (_ : IsCNL R) (_ : Algebra O R) (s : T →ₐ[O] R) (f : integralClosure T' (FractionRing (T' ⧸ J.comap d)) →+* R),
      IsLocalHom s ∧ J ≤ RingHom.ker s ∧ Function.Injective f ∧ f.comp (algebraMap T' _) = s.toRingHom.comp d := by
  obtain ⟨R, _, _, _, _, _, s, l, ker⟩ : ∃ (R : Type) (_ : CommRing R) (_ : IsDomain R) (_ : IsCNL R) (_ : IsIntegrallyClosed R) (_ : Algebra O R) (s : T →ₐ[O] R),
      IsLocalHom s ∧ ∀ a, s a = 0 ↔ a ∈ J :=
    have h := isNorm J res (FractionRing (T ⧸ J))
    letI := ((algebraMap T (integralClosure T (FractionRing (T ⧸ J)))).comp (algebraMap O T)).toAlgebra
    ⟨_, _, inferInstance, h.normalisationCompleteNoetherianLocal, h.normal, this, ⟨algebraMap T _, fun _ => rfl⟩, ⟨h.loc.1⟩, h.ker⟩
  let := (s.toRingHom.comp d).toAlgebra
  obtain ⟨f⟩ := JetLifting.exists_norm (A := R) (I := J.comap d) fun a => ker (d a)
  refine ⟨R, _, ‹_›, _, s, f.toRingHom, l, fun a => (ker a).2, inj_aux f fun x => ?_, f.comp_algebraMap⟩
  obtain ⟨a, t, ne, e⟩ := JetLifting.norm_frac x
  have k (a) : algebraMap T' (FractionRing (T' ⧸ J.comap d)) a = 0 ↔ a ∈ J.comap d :=
    (IsFractionRing.to_map_eq_zero_iff (R := T' ⧸ J.comap d)).trans Ideal.Quotient.eq_zero_iff_mem
  refine ⟨a, t, e, fun this => ?_⟩
  exact Subtype.ext ((mul_eq_zero.1 ((Algebra.smul_def t x.1).symm.trans ((congrArg Subtype.val e).trans ((k a).2 ((ker _).1 this))))).resolve_left (mt (k t).1 ne))

omit [IsDomain B] in
theorem local_of_comp {R : Type} [CommRing R] [IsLocalRing R] [IsLocalRing B] (g : T →+* B) (int : g.IsIntegral) (f : B →+* R) (l : IsLocalHom (f.comp g)) : IsLocalHom f :=
  ((local_hom_TFAE f).out 1 5).2 (eq_maximalIdeal (Ideal.isMaximal_of_isIntegral_of_isMaximal_comap' g int _ (by
    rw [Ideal.comap_comap, maximalIdeal_comap]; infer_instance)))
end

variable {𝔶 : Ideal (𝒰 O D.K n)} {R : Type} [CommRing R] [IsCNL R] [Algebra O R] {c k : ℕ}

theorem std (Z) : ({ zero := Z } : Cond D.K).Std n (n + 1) := ⟨fun _ i h => (if_neg (by omega)).symm, nofun⟩

section
variable (U : IsUnobstructed₃ 𝔶 S) (Z : Set ℕ)
include U
theorem conditionSolutionIdeal_le : conditionSolutionIdeal O 0 D.K.G { zero := Z } S ≤ (Cond.locus { zero := Z } 𝔶 S).comap (plainToLadder O D n) :=
  (JetLifting.pall_le_comap_sup_ideal JetLifting.map_plainToLadder plainSolutionIdeal_plainToLadder).trans (Ideal.comap_mono (U.nice (U.at_of_std (std Z))).ge)

theorem good : JetLifting.Good S ((Cond.locus {} 𝔶 S).comap (plainToLadder O D n)) :=
  ⟨_, le_rfl, (U.nice (U.at_of_std (std ∅))).prime.comap _, conditionSolutionIdeal_le U ∅, fun j h =>
    (U.t_mem (U.at_of_std (std ∅)) j).1 (JetLifting.f_t (JetLifting.map_plainToLadder (O := O) (D := D)) j ▸ Ideal.mem_comap.1 h)⟩

theorem locus_le (b : JetLifting.Based S) (g : JetLifting.Good S ((Cond.locus { zero := Z } 𝔶 S).comap (plainToLadder O D n))) {I} (fl : Cond.all O n {} S ≤ I)
    (le : (Cond.locus { zero := Z } 𝔶 S).comap (plainToLadder O D n) ≤ I.comap (plainToLadder O D n)) : Cond.locus { zero := Z } 𝔶 S ≤ I :=
  have a := U.at_of_std (std Z)
  (sat_le (b.prime ((U.nice a).prime.comap _) g).1 (JetLifting.all_le (conditionSolutionIdeal_le U Z))
    ((JetLifting.lifts_le.2 ⟨JetLifting.flag_le.trans (U.nice a).ge, le_rfl⟩).trans (U.locus_le_diag a))).trans (JetLifting.lifts_le.2 ⟨fl, le⟩)

theorem exists_lift (b : JetLifting.Based S) (x : PlainUniversalRingEmpty O D n →ₐ[O] R) [IsLocalHom x] (le : (Cond.locus { zero := Z } 𝔶 S).comap (plainToLadder O D n) ≤ RingHom.ker x) :
    ∃ s, JetLifting.IsLift S s x ∧ Cond.locus { zero := Z } 𝔶 S ≤ RingHom.ker s := by
  have g := (good U).mono (Ideal.comap_mono (locus_mono (𝔠' := { zero := Z }) (Ideal.span_mono fun r h => by
    cases h <;> first | contradiction | (apply Cond.Eqn.cut; assumption) | (constructor <;> assumption)) le_rfl U U (std ∅).valid (U.at_of_std (std Z))))
  obtain ⟨_, _, h⟩ := id b
  obtain ⟨s, l, -⟩ := h.exists_lift x (g.mono le) 0 fun _ => zero_mem _
  exact ⟨s, l, locus_le U Z b g l.le fun a h => (DFunLike.congr_fun l.eq a).trans (le h)⟩
end

theorem plainToLadder_sub (h : c + k ≤ n) : (plainToLadder O D n).comp (subSolutionHom O D n c k) = (subMap O D.K n c k).comp (plainToLadder O D k) := by
  refine JetLifting.hom_ext ((plainToLadder O D n).comp (((uP O D Empty n).sub c k).hom O)) _ ?_
  rw [JetLifting.map_comp, JetLifting.map_comp, JetLifting.map_plainToLadder, JetLifting.map_plain, map_subMap h, JetLifting.plain_sub h, ← JetLifting.map_plainToLadder, Pl.map_hom (Pl.sub_mem Pl.uP_mem' h)]
  exact Pl.sub_map (plainToLadder O D n).toRingHom ⟨(Ser.isLocalHom_ser _).1⟩ _

theorem sheet_summand {B : Bases O A} {𝔜} (h : B.Under 𝔜) (lt : n < 3 * D.N) (l : c + k ≤ n) :
    ∀ᶠ S in high A, Cond.locus {} (summand (𝔜.pt 0 n) c k) S = sheet 𝔜 S k := by
  filter_upwards [h.sheet_eq (a := 0 + c) (n := k) (by omega), (((𝔜.akin 0 n c k l).locus_eq ((𝔜.base 0 n).summand l) (𝔜.base _ _)).and
    ((𝔜.base (0 + c) k).eventually_isUnobstructed.and ((𝔜.base 0 k).eventually_isUnobstructed.and JetLifting.far_based))).filter_mono (inf_le_left : high A ≤ _)] with S e ⟨ak, U, V, b⟩
  exact (ak _ _ (std ∅)).trans ((locus_le U ∅ b (good U) (V.nice (V.at_of_std (std ∅))).ge e.le).antisymm
    (locus_le V ∅ b (good V) (U.nice (U.at_of_std (std ∅))).ge e.ge))

end ArtinAllFields.EF.LocalAtP.TrivialZeros₂.TrivialZeroProductFormula
