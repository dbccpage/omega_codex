import Gln.AnabelianGeometry.TeichmullerForms.Prym.Families.Atlas
import Gln.AnabelianGeometry.TeichmullerForms.Moduli.NodalFibre
import Gln.AnabelianGeometry.TeichmullerForms.Moduli.Nodal.Global

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.Forms.Prym.Families.Normalisation
open Moduli Series Polynomial Rigidity Filter WithZero
open Nodal (Coordinate Gluing Component IsFunctionRing)

variable {G E : Type} [Group G] [Fintype G] {n : ℕ} {W : Cover G n ℂ} {Δ : ℂ[X]} [CommRing E] [Algebra ℂ E]
  [IsFunctionRing ℂ E] [MulSemiringAction G E] [SMulCommClass G ℂ E] {j : Coordinate ℂ G n E}
  {Y : Gluing ℂ E} {P : Nodal.Point ℂ E} {f : E}

def IsEtale (Δ : ℂ[X]) (x : E) (P : Nodal.Point ℂ E) : Prop := x ∈ P.stalk 0 ∧ ¬ Δ.IsRoot (P.eval x)

omit [Fintype G] [SMulCommClass G ℂ E] in
variable (j) in
theorem expand_aeval (q : ℂ[X]) : j.expand (aeval j.x q) = poly q := by
  rw [← aeval_algHom_apply, j.expand_x]

variable (j) in
theorem finite_roots {q : ℂ[X]} (hq : q ≠ 0) :
    {P : Nodal.Point ℂ E | j.x ∈ P.stalk 0 ∧ q.IsRoot (P.eval j.x)}.Finite := by
  obtain ⟨u, hu⟩ := (j.isNonconstant.isUnit_aeval hq).exists_right_inv
  refine (eventually_cofinite.1 (Nodal.eventually_mem_stalk (k := ℂ) u)).subset fun P hP h => ?_
  have := Nodal.Point.eval_mul (Nodal.Point.aeval_mem hP.1 q) h
  rw [hu, Nodal.Point.eval_aeval hP.1, hP.2] at this
  simp [Nodal.Point.coeff_one] at this

variable (h : Y.Models j W Δ)
include h

omit [Fintype G] in
theorem IsEtale.notMem (hP : IsEtale Δ j.x P) : P ∉ Y.branches := fun hb => by
  simpa [rootMultiplicity_eq_zero hP.2] using h.branch.node P hb

theorem IsEtale.ordDiff (hP : IsEtale Δ j.x P) : P.ordDiff j.x = 0 :=
  le_antisymm (not_lt.1 fun hb => by
    simpa [rootMultiplicity_eq_zero hP.2] using h.branch.smooth P (hP.notMem h) hb)
    (Nodal.Point.ordDiff_nonneg j.isNonconstant hP.1)

omit [Fintype G] in
theorem mem_ring (hf : ∀ P : Nodal.Point ℂ E, j.x ∈ P.stalk 0 → f ∈ P.stalk 0)
    (h₀ : ∀ P ∈ Y.branches, P.eval f = 0) : j.expand f ∈ W.ring := by
  refine (h.mem_ring f).2 fun P hP => Y.mem_regular.2 ?_
  by_cases e : Y.partner P = P
  · simpa [e] using hf P hP
  have hb : Y.partner P ∈ Y.branches := (Y.mem_branches _).2 (by simpa [eq_comm] using e)
  exact ⟨hf P hP, hf _ (h.finite _ hb), by rw [h₀ _ hb, h₀ P ((Y.mem_branches P).2 e)]⟩

theorem mem_etaleRing : j.expand f ∈ etaleRing W Δ ↔ ∀ P, IsEtale Δ j.x P → f ∈ P.stalk 0 := by
  have key (m : ℕ) : poly Δ ^ m * j.expand f = j.expand (f * aeval j.x Δ ^ m) := by
    rw [map_mul, map_pow, expand_aeval, mul_comm]
  have unit {P} (hP : IsEtale Δ j.x P) (m : ℕ) : f * aeval j.x Δ ^ m ∈ P.stalk 0 ↔ f ∈ P.stalk 0 := by
    simp [Nodal.Point.mem_stalk, Nodal.Point.valuation_aeval j.isNonconstant hP.1 h.branch.monic.ne_zero,
      rootMultiplicity_eq_zero hP.2]
  refine ⟨fun ⟨m, hm⟩ P hP => (unit hP m).1 (j.mem_stalk_of_mem_ring (key m ▸ hm) hP.1), fun hf => ?_⟩
  obtain ⟨m, hm⟩ := ((finite_roots j h.branch.monic.ne_zero).eventually_all (l := atTop)
    (p := fun P (m : ℕ) => f * aeval j.x Δ ^ m ∈ P.stalk (-1))).2 (fun P hP => by
      obtain ⟨r, hr⟩ := P.exists_mem_stalk f
      filter_upwards [eventually_gt_atTop r] with m hm
      refine Nodal.Point.mul_mem hr
        (Nodal.Point.pow_mem (Nodal.Point.aeval_mem_of_isRoot j.isNonconstant hP.1 hP.2) m) ?_
      nlinarith [Nodal.Point.ordDiff_nonneg j.isNonconstant hP.1]) |>.exists
  refine ⟨m, key m ▸ mem_ring h (fun P hP => ?_) fun P hP => ?_⟩
  · by_cases hr : Δ.IsRoot (P.eval j.x)
    · exact Nodal.Point.mem_of_le (hm P ⟨hP, hr⟩)
    · exact (unit ⟨hP, hr⟩ m).2 (hf P ⟨hP, hr⟩)
  · exact Nodal.Point.coeff_eq_zero (hm P ⟨h.finite P hP, by_contra fun hr =>
      IsEtale.notMem h ⟨h.finite P hP, hr⟩ hP⟩)

theorem etaleRing_le_range : etaleRing W Δ ≤ j.expand.range :=
  h.range_eq ▸ fun _ ⟨m, hm⟩ => ⟨Δ ^ m, h.branch.monic.pow m, by rwa [map_pow]⟩

def lift : etaleRing W Δ →ₐ[ℂ] E :=
  (AlgEquiv.ofInjective j.expand j.injective).symm.toAlgHom.comp (Subalgebra.inclusion (etaleRing_le_range h))

@[simp] theorem expand_lift (u : etaleRing W Δ) : j.expand (lift h u) = u :=
  congrArg Subtype.val ((AlgEquiv.ofInjective j.expand j.injective).apply_symm_apply _)

@[simp] theorem lift_expand (hf : j.expand f ∈ etaleRing W Δ) : lift h ⟨_, hf⟩ = f := j.injective (by simp)

theorem lift_injective : Function.Injective (lift h) := fun u u' e => by simpa using congrArg j.expand e

theorem lift_mem (hP : IsEtale Δ j.x P) (u : etaleRing W Δ) : lift h u ∈ P.stalk 0 :=
  (mem_etaleRing h).1 (by simp) P hP

theorem exists_lift (hf : ∀ P, IsEtale Δ j.x P → f ∈ P.stalk 0) : ∃ u, lift h u = f :=
  ⟨_, lift_expand h ((mem_etaleRing h).2 hf)⟩

theorem exists_point (φ : Families.Point W Δ) : ∃ P, IsEtale Δ j.x P ∧ ∀ u, φ u = P.eval (lift h u) := by
  classical
  by_contra! H
  obtain ⟨x, hx⟩ := exists_lift h (f := j.x) fun _ hP => hP.1
  have hq := X_sub_C_ne_zero (φ x)
  have (P : Nodal.Point ℂ E) : ∃ u, φ u ≠ 0 ∧ (IsEtale Δ j.x P → P.eval (lift h u) = 0) := by
    by_cases hP : IsEtale Δ j.x P
    · obtain ⟨u, hu⟩ := H P hP
      refine ⟨u - algebraMap ℂ _ (P.eval (lift h u)), by simpa [sub_eq_zero] using hu, fun _ => ?_⟩
      simp [Nodal.Point.coeff_algebraMap]
    · exact ⟨1, by simp, fun h => (hP h).elim⟩
  choose u hu₁ hu₂ using this
  obtain ⟨r, hr⟩ := (j.isNonconstant.isUnit_aeval hq).dvd (a := lift h (∏ P ∈ (finite_roots j hq).toFinset, u P))
  obtain ⟨r, rfl⟩ := exists_lift h (f := r) fun P hP => by
    have hv := Nodal.Point.valuation_aeval j.isNonconstant hP.1 hq
    have e := Nodal.Point.mul_mem_iff (f := r) (m := -(rootMultiplicity (P.eval j.x) (X - Polynomial.C (φ x)) *
      (P.ordDiff j.x + 1))) hv
    rw [sub_self, mul_comm r, ← hr, hP.ordDiff h, rootMultiplicity_X_sub_C] at e
    rw [← e]
    split_ifs with hc
    · refine Nodal.Point.mem_of_coeff (lift_mem h hP _) ?_ (by simp)
      rw [map_prod]
      exact (Nodal.Point.eval_prod fun _ => lift_mem h hP _).trans
        (Finset.prod_eq_zero (i := P) (by simp [hP.1, hc]) (hu₂ P hP))
    · exact Nodal.Point.mem_of_le (lift_mem h hP _) (by simp)
  have e : ∏ P ∈ (finite_roots j hq).toFinset, u P = (x - algebraMap ℂ _ (φ x)) * r :=
    lift_injective h (hr.trans (by simp [hx]))
  simpa [Finset.prod_eq_zero_iff, hu₁] using congrArg φ e

theorem exists_fraction (hP : IsEtale Δ j.x P) (hf : f ∈ P.stalk 0) :
    ∃ a b, P.eval (lift h b) ≠ 0 ∧ lift h a = f * lift h b := by
  classical
  have ex (Q : Nodal.Point ℂ E) := Q.exists_mem_stalk f
  obtain ⟨b, h₁, h₂⟩ := j.isNonconstant.exists_single hP.1 1 (-1) (m := fun Q => -(Nat.find (ex Q) : ℤ))
    ((Nodal.eventually_mem_stalk (k := ℂ) f).mono fun Q hQ => by simpa using hQ)
  have hb : b ∈ P.stalk 0 := by
    simpa using add_mem (Nodal.Point.mem_of_le (m := 0) h₁) Nodal.Point.one_mem
  have both (Q) (hQ : IsEtale Δ j.x Q) : b ∈ Q.stalk 0 ∧ f * b ∈ Q.stalk 0 := by
    rcases eq_or_ne Q P with rfl | hne
    · exact ⟨hb, Nodal.Point.mul_mem hf hb⟩
    · exact ⟨Nodal.Point.mem_of_le (h₂ Q hne hQ.1), Nodal.Point.mul_mem (Nat.find_spec (ex Q)) (h₂ Q hne hQ.1)⟩
  obtain ⟨a, ha⟩ := exists_lift h fun Q hQ => (both Q hQ).2
  obtain ⟨b, rfl⟩ := exists_lift h fun Q hQ => (both Q hQ).1
  exact ⟨a, b, by rw [Nodal.Point.eval_eq_of_sub_mem (a := 1) (by simpa using h₁)]; exact one_ne_zero, ha⟩

theorem exists_atlas {ι : Type} [Finite ι] {F : ι → Type} [∀ i, Field (F i)] [∀ i, Algebra ℂ (F i)]
    [∀ i, IsFunctionField ℂ (F i)] (ρ : ∀ i, E →ₐ[ℂ] F i) (onto : ∀ a : ∀ i, F i, ∃ f, ∀ i, ρ i f = a i)
    (inj : ∀ f, (∀ i, ρ i f = 0) → f = 0) : ∃ A : Atlas W Δ F fun i => ρ i j.x,
      (∀ i u, A.restrict i u = ρ i (lift h u)) ∧
      ∀ f, (∀ i, ρ i f ∈ sections (canonicalDivisor ℂ (ρ i j.x))) → j.expand f ∈ etaleRing W Δ := by
  classical
  have hρ (i) : Function.Surjective (ρ i) := fun a => (onto (Pi.single i a)).imp fun f hf => by simp [hf]
  have all (P : Nodal.Point ℂ E) : ∃ i v, Nodal.Point.ofPlace (ρ i) (hρ i) v = P :=
    (Component.exists_ofHom_eq ρ hρ inj P.component).imp fun i hi => Nodal.Point.exists_ofPlace_eq _ hi.symm
  have mem {i v f} : f ∈ (Nodal.Point.ofPlace (ρ i) (hρ i) v).stalk 0 ↔ ρ i f ∈ v.ring := by
    rw [Nodal.Point.mem_stalk, Nodal.Point.valuation_ofPlace, exp_zero, v.valuation_le_one_iff]
  have ev {i v f} (hf : f ∈ (Nodal.Point.ofPlace (ρ i) (hρ i) v).stalk 0) :=
    Nodal.Point.eval_ofPlace (ρ i) (hρ i) v (mem.1 hf)
  have et {i v} : IsEtale Δ j.x (.ofPlace (ρ i) (hρ i) v) ↔ v ∈ etaleLocus Δ (ρ i j.x) :=
    ⟨fun hv => ⟨mem.1 hv.1, ev hv.1 ▸ hv.2⟩, fun hv => ⟨mem.2 hv.1, (ev (mem.2 hv.1)).symm ▸ hv.2⟩⟩
  have unr {i v} (hv : v ∈ etaleLocus Δ (ρ i j.x)) : canonicalDivisor ℂ (ρ i j.x) v = 0 :=
    (Nodal.Point.ordDiff_ofPlace _ (hρ i) v j.isNonconstant).symm.trans ((et.2 hv).ordDiff h)
  refine ⟨⟨fun i => (ρ i).comp (lift h), h.branch.monic.ne_zero,
    fun i => congrArg (ρ i) (j.injective (by simp [j.expand_x])), fun i ⟨q, hq, e⟩ => ?_,
    fun hv u => mem.1 (lift_mem h (et.2 hv) u), unr, fun φ => ?_, fun {i v} hv f hf => ?_, fun i => ?_⟩,
    fun _ _ => rfl, fun f hf => (mem_etaleRing h).2 fun P hP => ?_⟩
  · exact ((j.isNonconstant.isUnit_aeval hq).map (ρ i)).ne_zero (by rwa [← aeval_algHom_apply])
  · obtain ⟨P, hP, e⟩ := exists_point h φ
    obtain ⟨i, v, rfl⟩ := all P
    exact ⟨i, v, et.1 hP, fun u => (e u).trans (ev (lift_mem h hP u))⟩
  · obtain ⟨f, rfl⟩ := hρ i f
    obtain ⟨a, b, hb, e⟩ := exists_fraction h (et.2 hv) (mem.2 hf)
    rw [ev (lift_mem h (et.2 hv) b)] at hb
    exact ⟨a, b, hb, by simp [e]⟩
  · obtain ⟨e, he⟩ := onto fun l => if l = i then 1 else 0
    obtain ⟨e, rfl⟩ := exists_lift h (f := e) fun P _ => by
      obtain ⟨l, v, rfl⟩ := all P
      rw [mem, he]
      split_ifs <;> simp
    exact ⟨e, by simp [he], fun l hl => by simp [he, hl]⟩
  · obtain ⟨i, v, rfl⟩ := all P
    rw [mem, ← v.valuation_le_one_iff, ← exp_zero, ← unr (et.1 hP)]
    exact hf i v

theorem mem_stalk_of_isIntegral (hf : IsIntegral W.ring (j.expand f)) (hP : j.x ∈ P.stalk 0) :
    f ∈ P.stalk 0 := by
  let e : W.ring →+* E := (lift h).comp (Subalgebra.inclusion (ring_le_etaleRing W Δ))
  have he (w) : j.expand (e w) = w := expand_lift h _
  obtain ⟨q, hq, h₀⟩ := hf
  have h₁ : q.eval₂ e f = 0 := j.injective <| by
    rw [map_zero, ← h₀]
    exact (hom_eval₂ q e j.expand.toRingHom f).trans (congrArg (eval₂ · _ q) (RingHom.ext he))
  let e' : W.ring →+* P.valuation.integer := e.codRestrict _ fun w =>
    j.mem_stalk_of_mem_ring (W := W) (by rw [he]; exact w.2) hP
  exact (Valuation.integer.integers P.valuation).mem_of_integral ⟨q.map e', hq.map _, by rwa [eval₂_map]⟩

theorem forall_mem_stalk_iff : (∀ P : Nodal.Point ℂ E, f ∈ P.stalk (P.ordDiff j.x)) ↔
    j.expand f ∈ W.differentials 1 ∧
      ∀ w ∈ W.fractions, IsIntegral W.ring w → Series.residue (j.expand f * w) = 0 := by
  classical
  have hx := j.isNonconstant
  rw [h.mem_differentials le_rfl, ← h.range_eq]
  refine ⟨fun hf => ⟨fun P => ⟨Nodal.Point.mem_of_le (hf P) ?_, fun _ => ?_⟩, ?_⟩, fun ⟨hf, hr⟩ P => ?_⟩
  · unfold Gluing.canonical
    split_ifs <;> simp
  · have (Q : Nodal.Point ℂ E) : Q.iteratedResidue j.x 1 f = 0 := by
      rw [Nodal.Point.iteratedResidue_one hx (Nodal.Point.mem_of_le (hf Q)), Nodal.Point.residue_eq_zero hx (hf Q)]
    simp [this]
  · rintro _ ⟨w, rfl⟩ hw
    simpa using j.residue_expand (f * w) ∅ (by simp) fun P _ hP =>
      Nodal.Point.residue_eq_zero hx (Nodal.Point.mul_mem (hf P) (mem_stalk_of_isIntegral h hw hP))
  have smooth (Q) (hQ : Q ∉ Y.branches) : f ∈ Q.stalk (Q.ordDiff j.x) := by
    simpa [Gluing.canonical, hQ] using (hf Q).1
  have node (Q) (hQ : Q ∈ Y.branches) : f ∈ Q.stalk (Q.ordDiff j.x + 1) := by
    simpa [Gluing.canonical, hQ] using (hf Q).1
  by_contra hP
  have hb : P ∈ Y.branches := by_contra fun hb => hP (smooth P hb)
  obtain ⟨w, hw⟩ := hx.exists_values Y.branches fun Q => if Q = P then 1 else 0
  have hw₂ : j.expand (w * w - w) ∈ W.ring :=
    mem_ring h (fun Q hQ => sub_mem (Nodal.Point.mul_mem (hw Q hQ).1 (hw Q hQ).1) (hw Q hQ).1) fun Q hQ => by
      obtain ⟨h₁, h₂⟩ := hw Q (h.finite Q hQ)
      rw [map_sub, Nodal.Point.eval_mul h₁ h₁, h₂ hQ]
      split_ifs <;> simp
  have e := hr (j.expand w) ⟨w, rfl⟩ ⟨X ^ 2 - X - Polynomial.C ⟨_, hw₂⟩, by nontriviality W.ring; monicity!,
    by simp [sq]⟩
  rw [← map_mul, j.residue_expand _ Y.branches h.finite fun Q hQ hQ' =>
      Nodal.Point.residue_eq_zero hx (Nodal.Point.mul_mem (smooth Q hQ) (hw Q hQ').1),
    Finset.sum_congr rfl fun Q hQ => by
      rw [Nodal.Point.residue_mul hx (node Q hQ) (hw Q (h.finite Q hQ)).1, (hw Q (h.finite Q hQ)).2 hQ]] at e
  exact Nodal.Point.residue_ne_zero hx (Nodal.Point.valuation_eq_of_notMem (node P hb) hP) (by simpa [hb] using e)

end MainClauses.AnabelianReciprocity.Forms.Prym.Families.Normalisation
