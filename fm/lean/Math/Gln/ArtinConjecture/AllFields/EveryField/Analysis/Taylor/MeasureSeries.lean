import Gln.ArtinConjecture.AllFields.EveryField.Analysis.MatrixCoefficients.TwoVariables.CosetParts
import Gln.ArtinConjecture.AllFields.EveryField.Analysis.MatrixCoefficients.TwoVariables.BoundaryTwist
noncomputable section
open scoped Classical PowerSeries
namespace ArtinAllFields.EF.An.MeasureTaylorSeries
open ArtinSoluble ArtinSoluble.L ArtinSoluble.CA IsLocalRing Iwasawa Filter Topology
open scoped MC Diag
variable {p : ℕ} [Fact p.Prime]
local notation "𝐙" => Multiplicative ℤ_[p]

theorem padicInt_closed_induction {P : 𝐙 → Prop} (c : IsClosed {z | P z}) (h : ∀ n : ℕ, P (.ofAdd 1 ^ n)) (z) : P z :=
  PadicInt.denseRange_natCast.induction_on (p := (P <| .ofAdd ·)) z.toAdd c fun n => by simpa [← ofAdd_nsmul] using h n

section
variable {R R' B : Type} [CommRing R] [CommRing R'] [CommRing B] [IsNoetherianRing R] [IsNoetherianRing R'] {I : Ideal R} {I' : Ideal R'} {T : R} {T' : R'}

theorem mem_C {n : ℕ} {s : R⟦X⟧} : s ∈ I.map PowerSeries.C ^ n ↔ ∀ k, s.coeff k ∈ I ^ n := by
  rw [← Ideal.map_pow]; generalize I ^ n = I
  refine ⟨fun h k => ?_, fun h => ?_⟩
  · have : s ∈ RingHom.ker (PowerSeries.map (Ideal.Quotient.mk I)) := Ideal.map_le_iff_le_comap.2 (fun a m => by simp [Ideal.Quotient.eq_zero_iff_mem.2 m]) h
    exact Ideal.Quotient.eq_zero_iff_mem.1 (congrArg (PowerSeries.coeff k) this)
  obtain ⟨t, rfl⟩ := I.fg_of_isNoetherianRing
  choose c _ e using fun k => Submodule.mem_span_finset.1 (h k)
  rw [show s = ∑ a ∈ t, .mk (c · a) * PowerSeries.C a by ext k; simp [← e]]
  exact sum_mem fun a m => Ideal.mul_mem_left _ _ (Ideal.mem_map_of_mem _ (Ideal.subset_span m))

scoped instance complete_C [IsAdicComplete I R] : IsAdicComplete (I.map PowerSeries.C) R⟦X⟧ := by
  refine { haus' := ?_, prec' := ?_ } <;> simp only [SModEq.sub_mem, smul_eq_mul, Ideal.mul_top, mem_C] <;> intro s h
  · exact PowerSeries.ext fun k => EF.Op.LocalMeasure.eq_of_sub I (h · k)
  choose y k using fun k => EF.Op.LocalMeasure.exists_lim I (fun n => (s n).coeff k) fun _ _ l => h l k
  exact ⟨.mk y, by simp [k]⟩

structure Lifts (Δ : R' →+* R⟦X⟧) (D : Bdry I' T' →+* (Bdry I T)⟦X⟧) : Prop where
  le : I' ≤ (I.map PowerSeries.C).comap Δ
  elt : Δ T' = .C T
  eq : ∀ a, D (algebraMap R' _ a) = (Δ a).map (algebraMap R _)

variable {Δ : R' →+* R⟦X⟧} {D : Bdry I' T' →+* (Bdry I T)⟦X⟧}

theorem map_mem {J : Ideal B} (f : R →+* B) (l : I ≤ J.comap f) : I.map PowerSeries.C ≤ (J.map PowerSeries.C).comap (PowerSeries.map f) :=
  Ideal.map_le_iff_le_comap.2 fun a m => by simpa using Ideal.mem_map_of_mem PowerSeries.C (Ideal.mem_comap.1 (l m))

theorem exists_lifts (le : I' ≤ (I.map PowerSeries.C).comap Δ) (elt : Δ T' = .C T) : ∃ D : Bdry I' T' →+* (Bdry I T)⟦X⟧, Lifts Δ D :=
  (Bdry.exists_lift ((Bdry.ideal I T).map PowerSeries.C) ((PowerSeries.map (algebraMap R _)).comp Δ) (Ideal.map_le_iff_le_comap.2 fun _ m => map_mem _ Ideal.le_comap_map (le m))
    (by rw [RingHom.comp_apply, elt, PowerSeries.map_C]; exact (Bdry.isUnit_T I T).map _)).imp fun _ h => ⟨le, elt, h⟩

theorem Lifts.natural (h : Lifts Δ D) [IsNoetherianRing B] (J : Ideal B) [IsAdicComplete J B] (f : Bdry I T →+* B) (g : Bdry I' T' →+* B⟦X⟧) {φ : R →+* B} (l : I.map φ ≤ J)
    (a : ∀ r, f (algebraMap R _ r) = φ r) (b : ∀ r, g (algebraMap R' _ r) = (Δ r).map φ) (x) : g x = (D x).map f :=
  RingHom.congr_fun (Bdry.hom_ext (F := g) (F' := (PowerSeries.map f).comp D) (J.map PowerSeries.C) (fun r m => by rw [b]; exact map_mem φ (Ideal.le_comap_of_map_le l) (h.le m))
    fun r => by ext k; simp [b, h.eq, a]) x

theorem Lifts.const (h : Lifts Δ D) {i : Bdry I T →+* Bdry I' T'} {i₀} (e : Bdry.Extends i i₀) (k : ∀ a, Δ (i₀ a) = .C a) (x) : D (i x) = .C x :=
  RingHom.congr_fun (Bdry.hom_ext (F := PowerSeries.C) (F' := D.comp i) ((Bdry.ideal I T).map PowerSeries.C) (fun _ m => Ideal.mem_map_of_mem _ (Ideal.mem_map_of_mem _ m))
    fun r => by rw [RingHom.comp_apply, e.eq, h.eq, k, PowerSeries.map_C]).symm x

theorem Lifts.hasExp (h : Lifts Δ D) {c m x b} (e : Bdry.HasExp c m x b) (k) : Bdry.HasExp c m ((D x).coeff k) fun j => (Δ (b j)).coeff k := by
  refine ⟨fun j => mem_C.1 (Diag.map_mem_pow Δ h.le (e.1 j)) k, fun n => ?_⟩
  have i : D (Bdry.inv I' T') = .C (Bdry.inv I T) := ((Bdry.isUnit_T I' T').map D).mul_left_cancel <| by
    rw [← map_mul, h.eq, h.elt, PowerSeries.map_C, ← map_mul, Bdry.T_mul_inv, Bdry.T_mul_inv, map_one, map_one]
  have le : Bdry.ideal I' T' ≤ ((Bdry.ideal I T).map PowerSeries.C).comap D := Ideal.map_le_iff_le_comap.2 fun a m => by
    rw [Ideal.mem_comap, Ideal.mem_comap, h.eq, ← Ideal.mem_comap]; exact map_mem (I := I) (algebraMap R (Bdry I T)) Ideal.le_comap_map (h.le m)
  have := mem_C.1 (Diag.map_mem_pow D le (e.2 n)) k
  simpa only [map_sub, map_sum, D.map_mul, D.map_pow, i, h.eq, ← map_pow PowerSeries.C, PowerSeries.coeff_mul_C, PowerSeries.coeff_map] using this
end

variable [Fact (7 ≤ p)] {A B G H : Type} [CommRing A] [IsCNL A] [PComplete p A] [CommRing B] [IsCNL B] [PComplete p B]
  [CommGroup G] [TopologicalSpace G] [IsFiniteZpModule p G] [CommGroup H] [TopologicalSpace H] [IsFiniteZpModule p H] {β : A} (hβ : β - 1 ∈ maximalIdeal A)

variable (p A G) in
def inl : Iwasawa A G →+* Iwasawa A (G × 𝐙) := (push A (.inl G 𝐙)).toRingHom
@[simp] theorem inl_of (g : G) : inl p A G (of A g) = of A (g, 1) := push_of ..
@[simp] theorem inl_alg (a : A) : inl p A G (algebraMap A _ a) = algebraMap A _ a := AlgHom.commutes ..
theorem fst_inl (a) : push A (.fst G 𝐙) (inl p A G a) = a := (push_push ..).trans (push_id a)

variable (p G β) in
def var : Iwasawa A (G × 𝐙) := of A (1, .ofAdd 1) - algebraMap A _ β

include hβ
variable (p G) in
theorem exists_tay : ∃ Δ : Iwasawa A (G × 𝐙) →+* (Iwasawa A G)⟦X⟧, (∀ a, Δ (inl p A G a) = .C a) ∧ Δ (var p G β) = .X ∧ ∀ a, ∃ b c, a = inl p A G b + var p G β * c := by
  have pm := PComplete.mem_maximalIdeal p (Iwasawa A G)⟦X⟧
  have iff (s : (Iwasawa A G)⟦X⟧) : s - 1 ∈ maximalIdeal _ ↔ aug A G s.constantCoeff - 1 ∈ maximalIdeal A := not_congr <| by
    simp only [PowerSeries.isUnit_iff_constantCoeff, Iwasawa.isUnit_iff (p := p), map_sub, map_one]
  obtain ⟨χ, sm, one⟩ := exists_char_padicInt _ pm ((iff (.C (algebraMap A _ β) + .X)).2 (by simpa using hβ))
  obtain ⟨ψ, h⟩ : ∃ ψ : G × 𝐙 →* (Iwasawa A G)⟦X⟧ˣ, ∀ g, (ψ g).1 = .C (of A g.1) * χ g.2 :=
    ⟨((PowerSeries.C.toMonoidHom.comp (of A)).coprod ((Units.coeHom _).comp χ)).toHomUnits, fun _ => by simp⟩
  obtain ⟨Δ, a, b⟩ : ∃ Δ : Iwasawa A (G × 𝐙) →+* (Iwasawa A G)⟦X⟧, (∀ a, Δ (algebraMap A _ a) = .C (algebraMap A _ a)) ∧ ∀ g, Δ (of A g) = .C (of A g.1) * χ g.2 :=
    ⟨eval (PowerSeries.C.comp (algebraMap A _)) _ ψ (.of_sub_one_mem pm fun g => (iff _).2 (by simpa [h] using (iff _).1 (sm g.2))), by simp, by simp [h]⟩
  refine ⟨Δ, RingHom.congr_fun (ringHom_ext' (F := PowerSeries.C) (F' := Δ.comp (inl p A G)) _ pm (fun g => (iff _).2 (by simp)) (by simp [a]) (by simp [b])).symm,
    by simp [var, a, b, one], fun x => ⟨(Δ x).constantCoeff, ?_⟩⟩
  obtain ⟨χ', h'⟩ : ∃ χ' : 𝐙 →* (Iwasawa A (G × 𝐙))ˣ, ∀ z, (χ' z).1 = inl p A G (χ z).1.constantCoeff :=
    ⟨(Units.map ((inl p A G).comp PowerSeries.constantCoeff).toMonoidHom).comp χ, fun _ => by simp⟩
  have c : AdicCont (maximalIdeal _) χ' := .of_sub_one_mem (PComplete.mem_maximalIdeal p _) fun z u => (iff _).1 (sm z) (by simpa [h', inl] using u.map (aug A _))
  have key (z) : (χ' z).1 - of A (ContinuousMonoidHom.inr G 𝐙 z) ∈ Ideal.span {var p G β} := EF.Op.LocalMeasure.krull (maximalIdeal _) fun e => by
    refine padicInt_closed_induction (P := fun z => (χ' z).1 - of A (ContinuousMonoidHom.inr G 𝐙 z) ∈ Ideal.span {var p G β} ⊔ maximalIdeal _ ^ e) ?_ (fun n => Ideal.mem_sup_left ?_) z
    · have := ((Diag.smooth_char c continuous_id e).comp₂ (Diag.smooth_char (Diag.cont_univ A _) (map_continuous (ContinuousMonoidHom.inr G 𝐙)) e)
        (· - · ∈ (Ideal.span {var p G β}).map (Ideal.Quotient.mk _))).isClosed_fiber True
      simpa only [Function.comp, ← map_sub, Ideal.mem_quotient_iff_mem_sup, eq_iff_iff, iff_true, id, coe_univChar] using this
    · simp only [map_pow, Units.val_pow_eq_pow_val]
      rw [Ideal.mem_span_singleton, dvd_sub_comm, show (χ' (.ofAdd 1)).1 = algebraMap A _ β by simp [h', one]]; exact sub_dvd_pow_sub_pow ..
  simp only [← sub_eq_iff_eq_add', ← dvd_def, ← Ideal.mem_span_singleton]
  generalize Ideal.span {var p G β} = J at key
  refine Ideal.Quotient.eq.1 (Diag.hom_ext (p := p) (Ideal.Quotient.mk J) (f := Ideal.Quotient.mk J) (f' := (((Ideal.Quotient.mk J).comp (inl p A G)).comp PowerSeries.constantCoeff).comp Δ)
    (fun _ => Ideal.Quotient.mk_surjective _) (fun _ => Ideal.Quotient.mk_surjective _) (by simp [a]) (fun g => ⟨_, Diag.of_mem A g, rfl, ?_⟩) x)
  simp only [RingHom.comp_apply, b, map_mul, ← h', Ideal.Quotient.eq.2 (key _), PowerSeries.constantCoeff_C, inl_of]
  rw [← map_mul, ← map_mul]; exact congrArg _ (congrArg _ g.fst_mul_snd)

variable (p G) in
def tay : Iwasawa A (G × 𝐙) →+* (Iwasawa A G)⟦X⟧ := (exists_tay p G hβ).choose
@[simp] theorem tay_inl (a) : tay p G hβ (inl p A G a) = .C a := (exists_tay p G hβ).choose_spec.1 a
@[simp] theorem tay_var : tay p G hβ (var p G β) = .X := (exists_tay p G hβ).choose_spec.2.1
theorem exists_div (a) : ∃ b c, a = inl p A G b + var p G β * c := (exists_tay p G hβ).choose_spec.2.2 a

theorem tay_unique {B : Type} [CommRing B] (F : Iwasawa A (G × 𝐙) →+* B⟦X⟧) (f : Iwasawa A G →+* B) (i : ∀ a, F (inl p A G a) = .C (f a)) (v : F (var p G β) = .X) (a) :
    F a = (tay p G hβ a).map f := by
  ext k; induction k generalizing a <;> obtain ⟨b, c, rfl⟩ := exists_div hβ a <;> simp [*, PowerSeries.coeff_C]

theorem tay_map (f : A →+* B) {β'} (h : β' - 1 ∈ maximalIdeal B) (e : f β = β') (a) : tay p G h (mapCoeff _ f a) = (tay p G hβ a).map (mapCoeff G f) :=
  tay_unique hβ ((tay p G h).comp (mapCoeff _ f)) _ (fun a => (congrArg (tay p G h) (push_mapCoeff ..).symm).trans (tay_inl h _))
    ((congrArg (tay p G h) (by simp [var, e])).trans (tay_var h)) a

theorem tay_zero (e : β = 1) (a) : (tay p G hβ a).coeff 0 = push A (.fst G 𝐙) a := by
  obtain ⟨b, c, rfl⟩ := exists_div hβ a
  simp [fst_inl, show push A (.fst G 𝐙) (var p G β) = 0 by simp [var, e]]

theorem taylor (n : ℕ) (a) : ∃ c, a = ∑ k ∈ .range n, var p G β ^ k * inl p A G ((tay p G hβ a).coeff k) + var p G β ^ n * c := by
  induction n generalizing a with
  | zero => simp
  | succ n ih =>
    obtain ⟨b, c, rfl⟩ := exists_div hβ a
    refine (ih c).imp fun d h => ?_
    simp [Finset.sum_range_succ', pow_succ', mul_assoc, ← Finset.mul_sum, PowerSeries.coeff_C]; linear_combination var p G β * h

end ArtinAllFields.EF.An.MeasureTaylorSeries
