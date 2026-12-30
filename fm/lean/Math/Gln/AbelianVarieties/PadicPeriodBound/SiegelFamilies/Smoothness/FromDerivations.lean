import Gln.AbelianVarieties.PadicPeriodBound.SiegelFamilies.Derivations.Rules
import Gln.AbelianVarieties.PadicPeriodBound.SiegelFamilies.Smoothness.GenericSmoothness

open MvPolynomial
noncomputable section
namespace MumfordTateTateForms.LG.LevelRing
open E

theorem jacRow_of : JacRow := by
  intro K B _ _ _ _ _ _ r δ h1 h2 h3
  classical
  obtain ⟨n, f, hf⟩ := Algebra.FiniteType.iff_quotient_mvPolynomial''.1 ‹Algebra.FiniteType K B›
  rw [aeval_unique f] at hf
  generalize f ∘ X = u at hf
  have vt : ∀ D : Derivation K B B, IsVerticalDerivation K D.toLinearMap.toAddMonoidHom := fun D => ⟨fun x y => D.leibniz x y, D.map_algebraMap⟩
  let d : Fin r → B →+ B := fun k => (δ k).toLinearMap.toAddMonoidHom
  have hd : ∀ k, IsVerticalDerivation K (d k) := fun k => vt _
  have s1 : S1 (fun k j => d k (u j)) 1 := by
    have : Submodule.span B (Set.range fun x i => δ i x) ≤ Submodule.span B (Set.range fun j k => d k (u j)) := by
      refine Submodule.span_le.2 ?_
      rintro _ ⟨x, rfl⟩
      obtain ⟨p, rfl⟩ := hf x
      exact (Submodule.mem_span_range_iff_exists_fun _).2 ⟨gr u p, funext fun k => (Finset.sum_apply _ _ _).trans ((hd k).gr p)⟩
    choose b hb using fun l => (Submodule.mem_span_range_iff_exists_fun _).1 (this (x := Pi.single l 1) (h3 ▸ Submodule.mem_top))
    exact ⟨b, fun k l => ((Finset.sum_apply _ _ _).symm.trans (congrFun (hb l) k)).trans (Pi.single_apply _ _ _)⟩
  have hD : GeneratorDependenceCondition K u r := fun x a => by
    have := a.cardinalMk_le_trdeg
    rw [h1, Cardinal.mk_fintype, Fintype.card_option, Fintype.card_fin, Nat.cast_le] at this
    omega
  have s2 : S2 K u (fun k j => d k (u j)) 1 := (Ideal.eq_top_iff_one _).1
    ((h2 _ fun k _ a => J2_st hf hd (hd k).hz a).resolve_left (J2_ne hf hd hD one_ne_zero s1))
  have s3 : S3 (L := K) u 1 := J3_mem hf (((h2 _ fun k _ a => J3_st hf (hd k).hz a).resolve_left J3_ne) ▸ Submodule.mem_top)
  refine ⟨smooth_of hf hd s1 s2 s3, eq_top_iff.2 fun D _ => ?_⟩
  obtain ⟨b, hb⟩ := s1
  obtain ⟨a, ha⟩ := om hf hd b hb s2 (RingHom.id B) _ (vt D).1 (vt D).2
  refine (Submodule.mem_span_range_iff_exists_fun _).2 ⟨a, Derivation.ext fun x => Eq.trans ?_ (ha x).symm⟩
  exact (congrFun (map_sum (Derivation.coeFnAddMonoidHom (R := K) (A := B) (M := B)) _ _) x).trans (Finset.sum_apply _ _ _)

namespace E
variable {A κ : Type} [CommRing A] [Fintype κ] {n g : ℕ} {X : Dat A n g κ}

def rs (δ : Derivation ℤ A A) {T : Subring A} (h : ∀ x ∈ T, δ x ∈ T) : T →+ T :=
  AddMonoidHom.mk' (fun x => ⟨δ x, h _ x.2⟩) fun x y => Subtype.ext (map_add δ x.1 y.1)
theorem leibniz_restrict_derivation (δ : Derivation ℤ A A) {T : Subring A} (h : ∀ x ∈ T, δ x ∈ T) : SatisfiesLeibniz id (rs δ h) := fun x y => Subtype.ext (δ.leibniz x.1 y.1)

variable (h : Q.Gen1 X) (R : X.Rules) (i : κ)
abbrev al : Algebra X.L (X.B {i}) := (Subring.inclusion (h.base_le_chartRing_of_generated _)).toAlgebra
def uB (j : κ) : X.B {i} := ⟨X.u i j, h.u (Set.mem_singleton i) j⟩
def dB (k : Fin g) : X.B {i} →+ X.B {i} := rs (X.d (zi k)) (h.dB _ le_rfl (fun x hx => (R.base.1 _ x hx).symm ▸ zero_mem _) (by
  rintro _ rfl j
  exact (R.du _ j k).2.2))
def SS (m : ℤ) : Prop := letI := al h i
  S1 (fun k j => dB h R i k (uB h i j)) m ∧ S2 X.L (uB h i) (fun k j => dB h R i k (uB h i j)) m ∧ S3 (L := X.L) (uB h i) m

omit [Fintype κ] in
theorem chartMap_surjective : letI := al h i; Function.Surjective (aeval (R := X.L) (uB h i)) := by
  letI := al h i
  intro x
  have : X.B {i} ≤ ((X.B {i}).subtype.comp (aeval (R := X.L) (uB h i)).toRingHom).range := (h _).1.trans_le (Subring.closure_le.2 (by
    rintro y (hy | ⟨_, rfl, j, rfl⟩)
    · exact ⟨C ⟨y, hy⟩, congrArg Subtype.val (aeval_C _ _)⟩
    · exact ⟨MvPolynomial.X j, congrArg Subtype.val (aeval_X _ _)⟩))
  obtain ⟨p, hp⟩ := this x.2
  exact ⟨p, Subtype.ext hp⟩

omit [Fintype κ] in
theorem chartDerivation_spec (k) : letI := al h i; IsVerticalDerivation X.L (dB h R i k) := ⟨leibniz_restrict_derivation _ _, fun l => Subtype.ext (R.base.1 _ l.1 l.2)⟩

theorem smooth_of_charts₂ [IsNoetherianRing X.L] (H : ∀ i, SS h R i 1) : X.Smo := by
  refine ⟨fun i => ?_, fun i _ => ?_⟩
  · letI := al h i
    obtain ⟨⟨b, hb⟩, h2, -⟩ := H i
    rw [Int.cast_one] at hb h2
    refine ⟨b, fun k l => ?_, fun M _ f δ _ a c => ?_⟩
    · have := congrArg (X.B {i}).subtype (hb k l)
      rw [map_sum, apply_ite (X.B {i}).subtype] at this
      exact this
    · obtain ⟨e, he⟩ := om (chartMap_surjective h i) (chartDerivation_spec h R i) b hb h2 f δ a fun l => c _ l.2
      exact ⟨e, fun x x' w => (he x).trans (Finset.sum_congr rfl fun k _ => congrArg (e k * f ·) (Subtype.ext (w k).symm))⟩
  · letI := al h i
    obtain ⟨h1, h2, h3⟩ := H i
    rw [Int.cast_one] at h1 h2 h3
    exact smooth_of (chartMap_surjective h i) (chartDerivation_spec h R i) h1 h2 h3

theorem dat_core [IsNoetherianRing X.L] [IsDomain X.L] [CharZero X.L] [IsDomain (X.B {i})] (hD : letI := al h i; GeneratorDependenceCondition X.L (uB h i) g) {s : X.L} (s0 : s ≠ 0)
    (h1 : S1 (fun k j => dB h R i k (uB h i j)) (Subring.inclusion (h.base_le_chartRing_of_generated _) s))
    (k4 : ∀ x : X.L, IsAlgebraic (Algebra.adjoin ℤ (Set.range fun ν => (⟨X.y ν, (R.base.2 ν).2.2.1⟩ : X.L))) x) : ∃ m ≠ 0, SS h R i m := by
  letI := al h i
  haveI : FaithfulSMul X.L (X.B {i}) := (faithfulSMul_iff_algebraMap_injective _ _).2 (Subring.inclusion_injective _)
  let D : Fin n → Derivation ℤ A A := fun ν => X.D ν + ∑ k, ∑ l, (X.c ν (zi k) (wi l) * X.ph i l) • X.d (zi k)
  have e : ∀ ν x, D ν x = X.D ν x + ∑ k, ∑ l, X.c ν (zi k) (wi l) * X.ph i l * X.d (zi k) x := fun ν x => by
    change Derivation.coeFnAddMonoidHom (D ν) x = _
    simp only [D, map_add, map_sum, Pi.add_apply, Finset.sum_apply]
    rfl
  have eL : ∀ ν, ∀ x ∈ X.L, D ν x = X.D ν x := fun ν x hx => by simp [e, R.base.1 _ x hx]
  have st : ∀ ν, ∀ x ∈ X.B {i}, D ν x ∈ X.B {i} := fun ν => h.dB _ le_rfl (fun x hx => (eL ν x hx).symm ▸ h.base_le_chartRing_of_generated _ ((R.base.2 ν).1 x hx)) (by
    rintro _ rfl j
    rw [e]
    exact (R.hor ν _).2 j)
  have dw : ∀ k (x : X.B {i}), X.d (wi k) x = 0 := fun k x => by
    obtain ⟨p, rfl⟩ := chartMap_surjective h i x
    refine (chain' (uB h i) (X.B {i}).subtype ((X.d (wi k)).toLinearMap.toAddMonoidHom.comp (X.B {i}).subtype.toAddMonoidHom)
      (fun x y => (X.d (wi k)).leibniz x.1 y.1) (fun l => R.base.1 _ l.1 l.2) p).trans ?_
    exact Finset.sum_eq_zero fun j _ => mul_eq_zero_of_right _ (R.du i j k).1
  refine core (chartMap_surjective h i) (chartDerivation_spec h R i) (fun k l x => Subtype.ext (R.com.1 _ _ _)) hD s0 h1 (fun ν => rs (D ν) (st ν))
    (fun ν => rs (X.D ν) (R.base.2 ν).1) (fun ν => ⟨X.y ν, (R.base.2 ν).2.2.1⟩) (fun ν => ⟨leibniz_restrict_derivation _ _, leibniz_restrict_derivation _ _, fun l => Subtype.ext (eL ν l.1 l.2)⟩) (fun ν => ?_)
    (fun ν μ => Subtype.ext (((R.base.2 ν).2.2.2 μ).trans (by split_ifs <;> rfl))) k4
  have cL := (R.base.2 ν).2.1
  refine ⟨fun k m => ⟨X.c ν (zi m) (zi k) + ∑ l, X.c ν (zi m) (wi l) * X.d (zi k) (X.ph i l), add_mem (h.base_le_chartRing_of_generated _ (cL _ _))
    (sum_mem fun l _ => mul_mem (h.base_le_chartRing_of_generated _ (cL _ _)) (R.dph i k l).2.2)⟩, fun k x => (X.B {i}).subtype_injective ?_⟩
  rw [map_add, map_sum]
  change X.d (zi k) (D ν x) = D ν (X.d (zi k) x) + ∑ m, (X.c ν (zi m) (zi k) + ∑ l, X.c ν (zi m) (wi l) * X.d (zi k) (X.ph i l)) * X.d (zi m) x
  simp only [e, R.com.2.2, Fin.sum_univ_add, dw, mul_zero, Finset.sum_const_zero, add_zero, map_add, map_sum, Derivation.leibniz, smul_eq_mul,
    R.base.1 _ _ (cL _ _), R.com.1 (zi k), add_mul, Finset.sum_add_distrib, Finset.sum_mul, mul_comm (X.d (zi _) x.1)]
  ring

end E
end MumfordTateTateForms.LG.LevelRing
