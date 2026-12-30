import Gln.ArtinConjecture.AllFields.Complexes.ZetaOperator.ThetaLift.RankOneTorus.Main
import Gln.ArtinConjecture.AllFields.Complexes.ZetaOperator.RankOneMeasure
noncomputable section
open scoped Classical TensorProduct Pointwise
namespace ArtinAllFields.Zeta.ZetaThetaLift
open Matrix Ch ArtinAllFields.Cx
variable {p n q : ℕ} [Fact p.Prime] {K R : Type} [Field K] [NumberField K] [CommRing R] [Algebra ℤ_[p] R] {X : Side p K} {S : Set (Pl K)}
  {H : Hyp n R X S} {χ : (Af K)ˣ →* Rˣ} {O : Subgroup (GA K 1)}

theorem exists_one (X : Side p K) (n : ℕ) (lv : IsLev p S) (ch : (p : R) = 0) {τ : Chr q K} (hτ : IsRetr p S τ) : ∃ O, IsLastVectorLevel X S (univ R τ) O ∧
    (∃ U, (big n X S O).V ≤ U ∧ Kron.IsTest .univ (U : Set (GA K (n + 1))) ∧ ∀ a : GA K (n + 1), a • (U : Set (GA K (n + 1))) ∈ X.good) ∧
    ∃ (F₁ : _) (β : Fix R q (line X S (univ R τ)).Ch), (one X S O).IsLift (· * ·) (deg K - 1) F₁ ∧ β ∈ DifferentialGrading.X S.ncard ∧ d β = 0 ∧
      IsTop X S τ (Fix.map (push₁ X S _ O ∘ₗ (one X S O).real _ F₁) β) := by
  have sm := RankOneTorus.isSm_univ_small (R := R) X hτ
  have ok : RankOneChains.Ok p S (univ R τ) :=
    ⟨lv, ⟨1, by rw [pow_one, ← map_natCast (algebraMap R _), ch, map_zero]⟩, fun _ => .desc _ Units.val (hτ.smooth.comp (MonoidAlgebra.of R _)) Units.val_injective⟩
  refine ⟨_, sm, RankOneTorus.exists_big X hτ n lv, ?_⟩
  obtain ⟨F, l, o⟩ := RankOneTorus.exists_pull (Cyc R q) S (RankOneTorus.good_small X hτ).1 (RankOneTorus.good_small X hτ).2
  obtain ⟨Q, hQ, unit⟩ := RankOneTorus.exists_units (X := X) hτ ch
  choose π t hπ using RankOneTorus.exists_unif X hτ
  obtain ⟨β, m, cy, β0⟩ := RankOneTorus.exists_torus (X := X) hτ ch (l := lv.finite.toFinset.toList.map π) (List.forall_mem_map.2 fun v _ => t v)
  rw [List.length_map, Finset.length_toList, ← Set.ncard_eq_toFinset_card S lv.finite] at m
  refine ⟨F, β, l, m, cy, ?_⟩
  obtain ⟨h, val⟩ := RankOneTorus.push_real sm ok l
  generalize push₁ X S (univ R τ) (RankOneTorus.small X S τ) ∘ₗ (one X S (RankOneTorus.small X S τ)).real (line X S (univ R τ)) F = f at h val ⊢
  obtain ⟨fix, dvd⟩ := RankOneTorus.top_class sm ok (RankOneTorus.isCoc_lift l) o (fun v => (congrArg (MonoidAlgebra.of R _) (t v)).trans (map_one _)) hπ
    (fun _ => lv.finite.mem_toFinset) hQ (ω := Fix.map f β 0) ((congrArg f β0).trans (by simp only [RankOneTorus.map_tor, val]))
  replace m := (Fix.isHom_map h).deg m
  rw [show (S.ncard + (deg K - 1) : ℤ) = rk S by have : 0 < deg K := Fintype.card_pos; unfold rk; omega] at m
  replace cy : d (Fix.map f β) = 0 := by rw [(Fix.isHom_map h).comm, cy, map_zero]
  generalize Fix.map f β = ω at m cy fix dvd ⊢
  have cy0 : d (ω 0) = 0 := (Fix.d_zero ω).symm.trans (congrFun cy 0)
  obtain ⟨ε, bd, inj, surj, tr, top⟩ := RankOneChains.exists_coord X lv ch hτ
  obtain ⟨a, ha⟩ : ∃ a, ε (ω 0) = fun _ => a := ⟨ε (ω 0) (QuotientGroup.mk 1), funext (QuotientGroup.mk_surjective.forall.2 fun g => by
    obtain ⟨w, e⟩ := fix g
    have := (tr g (QuotientGroup.mk 1) _ cy0).symm
    rwa [eq_add_of_sub_eq e, map_add, bd, zero_add, MulAction.Quotient.smul_mk, smul_eq_mul, mul_one] at this)⟩
  obtain ⟨x, mx, dx, ex⟩ := surj 1
  obtain ⟨w, e⟩ := inj (ω 0 - algebraMap R (Cyc R q) a • x) (sub_mem (Fix.mem_iff.1 m 0) ((BorelIwasawa.valid_sys X).isDifferentialGraded₂.smul_mem _ mx))
    (by rw [map_sub, Sys.d_smul, cy0, dx, smul_zero, sub_zero])
    (by rw [map_sub, ε.map_smulₛₗ, ha, ex, sub_eq_zero]; exact funext fun _ => ((mul_one _).trans ((Cyc.aug R q).commutes a)).symm)
  exact (top ω m cy).2.2 ⟨(unit a (dvd _ x w dx (by rw [e, add_sub_cancel]))).unit, ha⟩

end ArtinAllFields.Zeta.ZetaThetaLift
