import Gln.AnabelianGeometry.TeichmullerForms.Moduli.Nodal.Admissible

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section
namespace MainClauses.AnabelianReciprocity.Forms.Moduli
open Series Polynomial Covers

variable {k A G G' : Type} [Field k] [IsAlgClosed k] [CharZero k] [CommRing A] [Algebra ℚ A] [Group G] [Fintype G]
  [Group G'] [Fintype G'] {n g : ℕ} {π : G' →* G}

namespace Nodal

theorem eq_zero_of_sum_pow {K ι : Type} [Field K] [CharZero K] [Fintype ι] {a : ι → K}
    (h : ∀ m : ℕ, ∑ i, a i ^ (m + 1) = 0) (i : ι) : a i = 0 := by
  classical
  obtain ⟨p, hp⟩ : ∃ p : K[X], ∀ l, p.eval (a l) = if a l = a i then 1 else 0 :=
    ⟨_, fun l => Lagrange.eval_interpolate_at_node (s := Finset.univ.image a) (fun b => if b = a i then 1 else 0)
      (Set.injOn_id _) (Finset.mem_image_of_mem a (Finset.mem_univ l))⟩
  have : ∑ l, p.eval (a l) * a l = 0 := by
    simp only [eval_eq_sum_range, Finset.sum_mul]
    rw [Finset.sum_comm]; simp [mul_assoc, ← Finset.mul_sum, ← pow_succ, h]
  simp +contextual [hp, ← Finset.sum_filter] at this
  exact this.resolve_left fun e => e rfl

open Point Gluing in
theorem vectorField_eq_zero_iff {W : Cover G n k} {Δ : k[X]} {η : Series G n k} (h : IsGenerator W Δ η) (hm : Δ.Monic)
    (hΔ : Ideal.span {Δ, Δ.derivative, Δ.derivative.derivative} = ⊤) :
    (∀ ξ ∈ Series.degreeLE G n k 2, (∀ w ∈ W.ring, ξ * Series.deriv w ∈ W.ring) → ξ = 0) ↔
      ∀ f ∈ invariants G n k, f ∈ W.ring → ∀ m : ℕ, 0 < m → f ∈ Series.degreeLE G n k (m * 2) →
        (∀ l : ℕ, poly Δ * (f * η ^ m) ^ l ∈ W.ring) → f = 0 := by
  obtain ⟨E, _, _, _, _, _, j, hj⟩ := exists_functionRing W
  obtain ⟨X, H⟩ := (h.isAdmissible hm).exists_models hΔ j hj
  obtain ⟨η, rfl⟩ := H.exists_of_mem_dualizing h.mem
  have hx := j.isNonconstant
  refine ⟨fun hv f _ hf m h₀ hd hl => ?_, fun hv ξ hd hξ => ?_⟩
  · obtain ⟨f, rfl⟩ := H.exists_of_mem_ring hf
    simp only [← j.expand_aeval, ← map_pow, ← map_mul] at hl
    rw [eq_zero_of_degree_neg (f := f) (fun c => -(m • X.divisor j.x c))
      (by simp [degree_divisor hx, h₀, H.degree_pos_iff.2 hv]) fun P => ?_, map_zero]
    obtain ⟨i, rfl⟩ | fin := (j.finite_or_pole P).symm
    · simpa [H.canonical_pole] using j.expand_mem_degreeLE.1 hd i
    rcases (X.canonical_nonneg fin).eq_or_lt with e | hP
    · simpa [← e] using j.mem_stalk_of_mem_ring hf fin
    suffices f * η ^ m ∈ P.stalk 0 by
      simpa [mul_mem_iff (valuation_pow ((Generates.of_isGenerator h hm hΔ hj).valuation_eq H.toPresents hP) m)] using this
    by_contra e
    obtain ⟨a, ha, e⟩ := exists_valuation_eq e
    obtain ⟨l, _⟩ := exists_nat_gt (2 * X.canonical j.x P)
    nlinarith [(mem_iff_le (valuation_mul (H.valuation_branch hP) (valuation_pow e l) rfl)).1 (j.mem_stalk_of_mem_ring (hl l) fin)]
  have mem : ξ ∈ W.ring := by simpa [deriv_coord] using hξ _ W.coord_mem
  have : CharZero (LaurentSeries k) := charZero_of_injective_ringHom HahnSeries.C_injective
  suffices ∀ m : ℕ, ∑ γ : G, γ • ξ ^ (m + 1) = 0 from ext_sheet fun i => by
    simpa using eq_zero_of_sum_pow (a := fun γ : G => sheet i (γ • ξ)) (fun m => by simpa using congrArg (sheet i) (this m)) 1
  obtain ⟨f, rfl⟩ := H.exists_of_mem_ring mem
  intro m
  refine hv _ (mem_invariants.2 fun γ => by simpa only [Finset.smul_sum, smul_smul, Equiv.coe_mulLeft] using Equiv.sum_comp (.mulLeft γ) (· • _))
    (sum_mem fun γ _ => W.smul_mem γ _ (W.ring.pow_mem mem _)) (m + 1) m.succ_pos ?_ fun l => ?_ <;>
    simp only [← j.expand_aeval, ← map_pow, ← j.expand_smul, ← map_sum, ← map_mul]
  · exact j.expand_mem_degreeLE.2 fun i => sum_mem fun γ _ => by
      rw [Point.smul_mem_iff, j.smul_pole]; exact Point.pow_mem (j.expand_mem_degreeLE.1 hd _) _
  refine H.mem_ring_of_stalk fun P fin => ?_
  have : ∑ γ : G, γ • f ^ (m + 1) ∈ P.stalk ((m + 1 : ℕ) * -X.canonical j.x P) := sum_mem fun γ _ => by
    rw [Point.smul_mem_iff, ← smul_canonical H.partner_smul γ⁻¹]
    exact Point.pow_mem (H.vectorField_iff.1 hξ _ (by simpa)) _
  exact Point.mul_mem (H.branch_mem fin) (Point.pow_mem (Point.mul_mem (r := 0) this
    (Point.pow_mem (H.mem_dualizing.1 h.mem P fin).1 _) (by linarith)) l)
    (by linarith [ordDiff_nonneg hx fin, X.canonical_nonneg fin])

section surjective
variable (hπ : Function.Surjective π) {f : Series G n A}
include hπ

theorem comap_injective : Function.Injective (Series.comap π : Series G n A → _) := fun _ _ h =>
  ext_sheet fun ⟨γ, i⟩ => by obtain ⟨γ, rfl⟩ := hπ γ; exact congrArg (sheet (γ, i)) h

theorem comap_mem_degreeLE_iff {m : ℤ} : Series.comap π f ∈ Series.degreeLE G' n A m ↔ f ∈ Series.degreeLE G n A m := by
  simp [Series.mem_degreeLE, hπ.forall]

theorem invariants_eq_map : invariants G' n A = (invariants G n A).map (Series.comap π).toLinearMap := by
  ext f
  refine ⟨fun h => ⟨Series.comap (fun _ => 1) f, fun _ => rfl, ext_sheet fun i => ?_⟩, ?_⟩
  · conv_rhs => rw [← mem_invariants.1 h i.1, sheet_smul, inv_mul_cancel]
    rfl
  · rintro ⟨f, h, rfl⟩ γ
    ext i l
    simpa using congrArg (Series.coeff (π i.1, i.2) l) (mem_invariants.1 h (π γ))

theorem forall_invariants {p : Series G' n A → Prop} :
    (∀ f ∈ invariants G' n A, p f) ↔ ∀ f ∈ invariants G n A, p (Series.comap π f) := by
  simp [invariants_eq_map hπ]

theorem pushforward_comap_mul (w : Series G' n A) : pushforward hπ (Series.comap π f * w) = f * pushforward hπ w := by
  simp only [pushforward, LinearMap.sum_apply, Finset.mul_sum, AlgHom.toLinearMap_apply, map_mul]
  congr! 2 with κ
  ext i l
  simp [MonoidHom.mem_ker.1 κ.2, Function.surjInv_eq hπ]

theorem residue_pushforward (w : Series G' n A) : Series.residue (pushforward hπ w) = Series.residue w := by
  simp only [residue_apply, coeff_pushforward]
  rw [← Finset.sum_product']
  refine Finset.sum_nbij' (fun p => (p.2 * Function.surjInv hπ p.1.1, p.1.2))
    (fun i => ((π i.1, i.2), ⟨i.1 * (Function.surjInv hπ (π i.1))⁻¹, ?_⟩)) ?_ ?_ ?_ ?_ ?_ <;>
    simp +contextual [Function.surjInv_eq hπ]

end surjective

section quotient
variable {W : Cover G n A} {W' : Cover G' n A} {Δ : A[X]} (hπ : W.IsQuotient π W') {f : Series G n A}
include hπ

theorem comap_mem_ring_iff : Series.comap π f ∈ W'.ring ↔ f ∈ W.ring := by rw [hπ.2]; rfl

theorem pushforward_mem {w : Series G' n A} (hw : w ∈ W'.ring) : pushforward hπ.1 w ∈ W.ring :=
  (comap_mem_ring_iff hπ).1 (comap_pushforward_mem hπ.1 hw)

theorem comap_mem_dualizing_iff : Series.comap π f ∈ W'.dualizing ↔ f ∈ W.dualizing := by
  refine ⟨fun h w hw => ?_, fun h w hw => ?_⟩
  · have := h _ ((comap_mem_ring_iff hπ).2 hw)
    rwa [← map_mul, ← residue_pushforward hπ.1, pushforward_comap, map_smul, (Covers.isUnit_card A _).smul_eq_zero] at this
  · rw [← residue_pushforward hπ.1, pushforward_comap_mul]
    exact h _ (pushforward_mem hπ hw)

theorem exists_isGenerator_comap (h : W'.IsAdmissible Δ) :
    ∃ η, IsGenerator W Δ η ∧ IsGenerator W' Δ (Series.comap π η) := by
  obtain ⟨_, H⟩ := exists_isGenerator h
  obtain ⟨η, hη, rfl⟩ := (invariants_eq_map hπ.1).le H.invariant
  refine ⟨η, ⟨(comap_mem_dualizing_iff hπ).1 H.mem, hη, fun p => ?_, fun f hf => ?_, fun f hf => ?_⟩, H⟩
  · simp [← H.dvd_iff, ← comap_mem_ring_iff hπ, comap_poly]
  · have := H.cyclic _ ((comap_mem_dualizing_iff hπ).2 (average_dualizing hf))
    rw [average_eq ((invariants_eq_map hπ.1).ge ⟨_, average_mem_invariants f, rfl⟩ : Series.comap π _ ∈ _)] at this
    simpa [← comap_mem_ring_iff hπ, comap_poly] using this
  obtain ⟨u, hu⟩ := (Covers.isUnit_card A π.ker).exists_right_inv
  obtain ⟨w, hw, e⟩ := H.generates _ ((comap_mem_dualizing_iff hπ).2 (W.dualizing.smul_mem u hf))
  replace e := pushforward_mem hπ e
  rw [map_sub, pushforward_comap, smul_smul, hu, one_smul, mul_comm, AlgHom.toLinearMap_apply, pushforward_comap_mul, mul_comm] at e
  exact ⟨_, pushforward_mem hπ hw, e⟩

end quotient

theorem fibreConditions_iff {W : Cover G n k} {W' : Cover G' n k} {Δ : k[X]} (hπ : W.IsQuotient π W')
    (h : W'.IsAdmissible Δ) (hΔ : Ideal.span {Δ, Δ.derivative, Δ.derivative.derivative} = ⊤)
    (hc : W'.ring.toSubmodule ⊓ Series.degreeLE G' n k 0 = 1) : FibreConditions W' ↔ FibreConditions W := by
  obtain ⟨η, H, H'⟩ := exists_isGenerator_comap hπ h
  have inj := comap_injective (A := k) (n := n) hπ.1
  have h₁ : W.ring.toSubmodule ⊓ Series.degreeLE G n k 0 = 1 := by
    ext f
    simpa [comap_mem_ring_iff hπ, comap_mem_degreeLE_iff hπ.1, ← inj.eq_iff] using SetLike.ext_iff.1 hc (Series.comap π f)
  have h₂ : W'.dualizing ⊓ invariants G' n k ⊓ Series.degreeLE G' n k (-3) = ⊥ ↔
      W.dualizing ⊓ invariants G n k ⊓ Series.degreeLE G n k (-3) = ⊥ := by
    simp only [inf_comm _ (invariants ..), Submodule.eq_bot_iff, Submodule.mem_inf, and_imp, forall_invariants hπ.1,
      comap_mem_dualizing_iff hπ, comap_mem_degreeLE_iff hπ.1, map_eq_zero_iff _ inj]
  have h₃ := vectorField_eq_zero_iff H' h.monic hΔ
  simp only [forall_invariants hπ.1, ← comap_poly π, ← map_pow, ← map_mul, comap_mem_ring_iff hπ, comap_mem_degreeLE_iff hπ.1,
    map_eq_zero_iff _ inj, ← vectorField_eq_zero_iff H h.monic hΔ] at h₃
  exact ⟨fun e => ⟨h₁, h₂.1 e.2, h₃.1 e.3⟩, fun e => ⟨hc, h₂.2 e.2, h₃.2 e.3⟩⟩

theorem isStable_of_geometric {W : Cover G n A} {W' : Cover G' n A} {Δ : A[X]} (h : W.IsAdmissible Δ) (h' : W'.IsStable g Δ)
    (H : ∀ (k : Type) [Field k] [IsAlgClosed k] [CharZero k] (t : A →+* k),
      FibreConditions (W'.map t) → FibreConditions (W.map t)) : W.IsStable g Δ := by
  have (K : Type) [Field K] (t : A →+* K) : FibreConditions (W.map t) := by
    have := charZero_of_injective_ringHom (t.comp (algebraMap ℚ A)).injective
    obtain ⟨a, ha, e⟩ := (H _ ((algebraMap K (AlgebraicClosure K)).comp t)
      ⟨h'.connected _ _, h'.nonspecial _ _, h'.vectorField _ _⟩).nearby h'.pos
    exact e K t (by simpa using ha)
  exact ⟨h, h'.natDegree, h'.nodal, h'.pos, fun K _ t => (this K t).1, fun K _ t => (this K t).2, fun K _ t => (this K t).3⟩

end Nodal

variable {W : Cover G n A} {Δ : A[X]}

theorem Cover.IsQuotient.isStable {W' : Cover G' n A} {π : G' →* G} (hπ : W.IsQuotient π W') (h : W'.IsStable g Δ) :
    W.IsStable g Δ :=
  let ⟨_, H, _⟩ := Nodal.exists_isGenerator_comap hπ h.toIsAdmissible
  Nodal.isStable_of_geometric (H.isAdmissible h.monic) h fun k _ _ _ t =>
    (Nodal.fibreConditions_iff (hπ.map t) (h.map t).toIsAdmissible (h.map t).nodal (h.connected k t)).1

theorem Cover.IsQuotient.isStable_cover {W' : Cover G' n A} {π : G' →* G} (hπ : W.IsQuotient π W') (h : W.IsStable g Δ)
    (h' : W'.IsAdmissible Δ)
    (hc : ∀ (K : Type) [Field K] (t : A →+* K), (W'.map t).ring.toSubmodule ⊓ degreeLE G' n K 0 = 1) :
    W'.IsStable g Δ :=
  Nodal.isStable_of_geometric h' h fun k _ _ _ t =>
    (Nodal.fibreConditions_iff (hπ.map t) (h'.map t) (h.map t).nodal (hc k t)).2

end MainClauses.AnabelianReciprocity.Forms.Moduli
