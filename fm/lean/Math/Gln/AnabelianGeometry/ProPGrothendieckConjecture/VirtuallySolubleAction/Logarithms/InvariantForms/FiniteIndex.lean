import Mathlib

noncomputable section
namespace ProPGrothendieck.VirtuallySolubleAction
open LieAlgebra LieModule Module
attribute [local instance 100] LieRing.ofAssociativeRing
variable {C g L V : Type} [Field C] [LieRing g] [LieAlgebra C g] [LieRing L] [LieAlgebra C L] [AddCommGroup V] [Module C V]
theorem mem_of_mem_lie_ideal_submodule [LieRingModule g V] [LieModule C g V] {I : LieIdeal C g} {N : LieSubmodule C g V} (S : Submodule C V) (h : ∀ x ∈ I, ∀ y ∈ N, ⁅x, y⁆ ∈ S) {z} (m : z ∈ ⁅I, N⁆) : z ∈ S := by
  rw [← LieSubmodule.mem_toSubmodule, LieSubmodule.lieIdeal_oper_eq_linear_span'] at m
  exact Submodule.span_le.2 (by rintro _ ⟨x, a, y, b, rfl⟩; exact h x a y b) m
theorem derivedSeriesOfIdeal_comap_le_of_lieHom (f : g →ₗ⁅C⁆ L) (J : LieIdeal C L) (d : ℕ) : derivedSeriesOfIdeal C g d (J.comap f) ≤ (derivedSeriesOfIdeal C L d J).comap f := by
  induction d with
  | zero => exact le_rfl
  | succ d i =>
    rw [derivedSeriesOfIdeal_succ, derivedSeriesOfIdeal_succ, LieSubmodule.lie_le_iff]
    exact fun x a y b => LieIdeal.mem_comap.2 (f.map_lie x y ▸ LieSubmodule.lie_mem_lie (i a) (i b))
theorem isSolvable_map_of_derivedSeriesOfIdeal_le_ker {f : g →ₗ⁅C⁆ L} (s : Function.Surjective f) {J : LieIdeal C g} {d : ℕ} (h : derivedSeriesOfIdeal C g d J ≤ f.ker) : IsSolvable (J.map f) := by
  have : ∀ d, derivedSeriesOfIdeal C L d (J.map f) = (derivedSeriesOfIdeal C g d J).map f := fun d => by
    induction d with
    | zero => rfl
    | succ d i => rw [derivedSeriesOfIdeal_succ, derivedSeriesOfIdeal_succ, LieIdeal.map_bracket_eq _ s, i]
  exact .mk ((LieIdeal.derivedSeries_eq_bot_iff _ d).2 ((this d).trans (LieIdeal.map_eq_bot_iff.2 h)))
variable [CharZero C] [FiniteDimensional C V]
theorem isNilpotent_of_trace_pow_succ_eq_zero {x : End C V} (h : ∀ n, LinearMap.trace C V (x ^ (n + 1)) = 0) : IsNilpotent x := by
  have : IsArtinianRing (Algebra.adjoin C {x}) := IsArtinianRing.of_finite C _
  let y : Algebra.adjoin C {x} := ⟨x, Algebra.self_mem_adjoin_singleton C x⟩
  obtain ⟨m, u, e⟩ := IsArtinian.exists_pow_succ_smul_dvd y (1 : Algebra.adjoin C {x})
  simp only [smul_eq_mul, mul_one, Nat.succ_eq_add_one] at e
  have k : ∀ j, y ^ m * (y * u) ^ j = y ^ m := fun j => by
    induction j with
    | zero => simp
    | succ j ih => rw [pow_succ, ← mul_assoc, ih, ← mul_assoc, ← pow_succ, e]
  have id : IsIdempotentElem ((y * u) ^ (m + 1)) := by
    have := k (m + 1)
    rw [IsIdempotentElem]
    linear_combination (y * u ^ (m + 1)) * this
  have z := LinearMap.IsIdempotentElem.eq_zero_of_trace_eq_zero (id.map (Algebra.adjoin C {x}).val) (by
    rw [pow_succ', mul_assoc]
    obtain ⟨P, e⟩ := Algebra.adjoin_mem_exists_aeval C x (u * (y * u) ^ m).2
    show LinearMap.trace C V (x * (u * (y * u) ^ m).1) = 0
    rw [← e, Polynomial.aeval_eq_sum_range, Finset.mul_sum, map_sum]
    exact Finset.sum_eq_zero fun i _ => by rw [mul_smul_comm, ← pow_succ', map_smul, h, smul_zero])
  have z' : (y * u) ^ (m + 1) = 0 := Subtype.ext z
  exact ⟨m, congrArg Subtype.val ((k (m + 1)).symm.trans (by rw [z', mul_zero]))⟩
theorem derivedSeriesOfIdeal_le_ker_of_unipotent_commutators {K : Type} [Group K] (ρ : K →* End C V) (h : ∀ k ∈ commutator K, IsNilpotent (ρ k - 1)) (φ : g →ₗ⁅C⁆ End C V) (I : LieIdeal C g) (s : ∀ x ∈ I, φ x ∈ Submodule.span C (Set.range ρ)) :
    ∃ d, derivedSeriesOfIdeal C g d I ≤ φ.ker := by
  let J := Submodule.span C ((ρ · - 1) '' (commutator K : Set K))
  have j : ∀ k ∈ commutator K, ρ k - 1 ∈ J := fun k m => Submodule.subset_span ⟨k, m, rfl⟩
  have mu : J * J ≤ J := by
    rw [Submodule.span_mul_span, Submodule.span_le]
    rintro _ ⟨_, ⟨a, u, rfl⟩, _, ⟨b, w, rfl⟩, rfl⟩
    show (ρ a - 1) * (ρ b - 1) ∈ J
    convert sub_mem (sub_mem (j _ (mul_mem u w)) (j a u)) (j b w) using 1
    rw [map_mul]; noncomm_ring
  have tr : J ≤ (LinearMap.trace C V).ker := Submodule.span_le.2 (by rintro _ ⟨a, u, rfl⟩; exact (LinearMap.isNilpotent_trace_of_isNilpotent (h a u)).eq_zero)
  let J' : LieSubalgebra C (End C V) := { J with lie_mem' := fun a b => sub_mem (mu (Submodule.mul_mem_mul a b)) (mu (Submodule.mul_mem_mul b a)) }
  have : LieModule.IsNilpotent J' V := (isNilpotent_iff_forall' (R := C)).2 fun x => isNilpotent_of_trace_pow_succ_eq_zero fun n => tr (by
    induction n with
    | zero => exact x.2
    | succ n i => exact mu (Submodule.mul_mem_mul i x.2))
  obtain ⟨n, hn⟩ := LieModule.IsNilpotent.nilpotent C J' V
  let T (d : ℕ) : Submodule C (End C V) := ⨅ (i) (v ∈ lowerCentralSeries C J' V i), (lowerCentralSeries C J' V (i + d)).toSubmodule.comap (LinearMap.applyₗ v)
  have t : ∀ d x, x ∈ T d ↔ ∀ i, ∀ v ∈ lowerCentralSeries C J' V i, x v ∈ lowerCentralSeries C J' V (i + d) := fun d x => by simp [T]
  have t1 : ∀ x ∈ J, x ∈ T 1 := fun x m => (t _ _).2 fun i v a => lowerCentralSeries_succ C J' V i ▸ LieSubmodule.lie_mem_lie (x := (⟨x, m⟩ : J')) trivial a
  have tm : ∀ {a b x y}, x ∈ T a → y ∈ T b → x * y ∈ T (b + a) := fun u w => (t _ _).2 fun i v m => add_assoc i _ _ ▸ (t _ _).1 u _ _ ((t _ _).1 w i v m)
  have t0 : ∀ k, ρ k ∈ T 0 := fun k => (t _ _).2 fun i => by
    have cj : J ≤ J.comap (LinearMap.mulLeft C (ρ k) ∘ₗ LinearMap.mulRight C (ρ k⁻¹)) := Submodule.span_le.2 (by
      rintro _ ⟨a, u, rfl⟩
      convert j _ (Subgroup.Normal.conj_mem inferInstance a u k) using 1
      simp [mul_sub, sub_mul, ← map_mul, mul_assoc])
    induction i with
    | zero => exact fun _ _ => trivial
    | succ i ih =>
      refine fun v m => mem_of_mem_lie_ideal_submodule (Submodule.comap (ρ k) (lowerCentralSeries C J' V (i + 1)).toSubmodule) (fun x _ y b => ?_) (lowerCentralSeries_succ C J' V i ▸ m)
      have := (t _ _).1 (t1 _ (cj x.2)) i _ (ih y b)
      change ρ k (x.1 ((ρ k⁻¹ * ρ k) y)) ∈ _ at this
      rwa [← map_mul, inv_mul_cancel, map_one] at this
  have D : ∀ d, ∀ x ∈ derivedSeriesOfIdeal C g (d + 1) I, φ x ∈ T (d + 1) := fun d => by
    induction d with
    | zero =>
      refine fun x m => mem_of_mem_lie_ideal_submodule ((T 1).comap φ.toLinearMap) (fun x a y b => ?_) m
      have : Submodule.map₂ (LinearMap.mul C _ - (LinearMap.mul C _).flip) (Submodule.span C (Set.range ρ)) (Submodule.span C (Set.range ρ)) ≤ T 1 := by
        rw [Submodule.map₂_span_span, Submodule.span_le]
        rintro _ ⟨_, ⟨a, rfl⟩, _, ⟨b, rfl⟩, rfl⟩
        convert tm (t1 _ (j _ (Subgroup.commutator_mem_commutator (Subgroup.mem_top a) (Subgroup.mem_top b)))) (t0 (b * a)) using 1
        simp [sub_mul, ← map_mul, commutatorElement_def, mul_assoc]
      show φ ⁅x, y⁆ ∈ T 1
      rw [φ.map_lie]
      exact this (Submodule.apply_mem_map₂ _ (s x a) (s y b))
    | succ d i =>
      refine fun x m => mem_of_mem_lie_ideal_submodule ((T _).comap φ.toLinearMap) (fun x a y b => ?_) (derivedSeriesOfIdeal_succ C g I _ ▸ m)
      have : φ ⁅x, y⁆ ∈ T (d + 1 + (d + 1)) := by rw [φ.map_lie]; exact sub_mem (tm (i x a) (i y b)) (tm (i y b) (i x a))
      exact (t _ _).2 fun j v m => antitone_lowerCentralSeries C J' V (by omega) ((t _ _).1 this j v m)
  exact ⟨n + 1, fun x m => LieHom.mem_ker.2 (LinearMap.ext fun v => hn.le (antitone_lowerCentralSeries C J' V (by omega) ((t _ _).1 (D n x m) 0 v trivial)))⟩
variable [IsAlgClosed C]
theorem traceForm_lie_eq_zero_of_isSolvable [LieRingModule g V] [LieModule C g V] (J : LieIdeal C g) [IsSolvable J] {x} (m : x ∈ J) (y z : g) : traceForm C g V x ⁅y, z⁆ = 0 := by
  rw [← traceForm_apply_lie_apply, traceForm_apply_apply]
  refine (LinearMap.isNilpotent_trace_of_isNilpotent ?_).eq_zero
  obtain ⟨N, ⟨n, hn⟩, mx⟩ := wellFounded_gt.has_min {N : LieSubmodule C g V | ∃ n, ∀ v ∈ N, ((toEnd C g V ⁅x, y⁆ ∘ₗ toEnd C g V z) ^ n) v = 0} ⟨⊥, 0, fun _ => id⟩
  refine ⟨n, LinearMap.ext fun v => hn v (by_contra fun o => ?_)⟩
  have : Nontrivial (V ⧸ N) := ⟨_, 0, mt (LieSubmodule.Quotient.mk_eq_zero N).1 o⟩
  obtain ⟨χ, ⟨u, u0⟩⟩ : ∃ χ : Dual C J, ∃ u : weightSpace (V ⧸ N) χ, u ≠ 0 := (exists_nontrivial_weightSpace_of_isSolvable C J (V ⧸ N)).imp fun _ h => @exists_ne _ h 0
  let W : LieSubmodule C g (V ⧸ N) := weightSpaceOfIsLieTower C (V ⧸ N) χ
  have w : ∀ a ∈ W, ⁅x, a⁆ = χ ⟨x, m⟩ • a := fun a k => (mem_weightSpace _ _).1 k ⟨x, m⟩
  obtain ⟨a, ha⟩ := LieSubmodule.Quotient.surjective_mk' N u
  refine mx (W.comap (LieSubmodule.Quotient.mk' N)) ⟨n + 1, fun b k => hn _ ((LieSubmodule.Quotient.mk_eq_zero N).1 ?_)⟩ (SetLike.lt_iff_le_and_exists.2 ⟨fun b k => ?_, a, ?_, fun k => u0 (Subtype.ext (ha.symm.trans ((LieSubmodule.Quotient.mk_eq_zero N).2 k)))⟩)
  · have k : ⁅z, LieSubmodule.Quotient.mk' N b⁆ ∈ W := W.lie_mem k
    show LieSubmodule.Quotient.mk' N ⁅⁅x, y⁆, ⁅z, b⁆⁆ = 0
    rw [LieModuleHom.map_lie, LieModuleHom.map_lie, lie_lie, w _ k, w _ (W.lie_mem k), lie_smul, sub_self]
  · rw [LieSubmodule.mem_comap, (LieSubmodule.Quotient.mk_eq_zero N).2 k]
    exact zero_mem _
  · rw [LieSubmodule.mem_comap, ha]
    exact u.2
theorem traceForm_lie_eq_zero_of_derivedSeries_le_ker [LieRingModule g V] [LieModule C g V] {J : LieIdeal C g} {d : ℕ} (h : derivedSeriesOfIdeal C g d J ≤ LieModule.ker C g V) {x} (m : x ∈ J) (y z : g) : traceForm C g V x ⁅y, z⁆ = 0 := by
  have := isSolvable_map_of_derivedSeriesOfIdeal_le_ker (toEnd C g V).surjective_rangeRestrict (J := J) (d := d) fun a k => Subtype.ext (h k)
  have := traceForm_lie_eq_zero_of_isSolvable (V := V) _ (LieIdeal.mem_map (f := (toEnd C g V).rangeRestrict) m) ((toEnd C g V).rangeRestrict y) ((toEnd C g V).rangeRestrict z)
  rwa [← LieHom.map_lie] at this
variable [FiniteDimensional C L] {Γ : Type} [Group Γ]
omit [CharZero C] [IsAlgClosed C] [FiniteDimensional C L] in
theorem lie_self_eq_of_isAtom [IsSemisimple C L] {I : LieIdeal C L} (a : IsAtom I) : ⁅I, I⁆ = I :=
  (a.le_iff.1 (LieSubmodule.lie_le_left I I)).resolve_left (mt (LieSubmodule.lie_abelian_iff_lie_self_eq_bot I).2 (IsSemisimple.non_abelian_of_isAtom I a))
omit [CharZero C] in
theorem invariant_forms_preserved_on_finite_index [IsKilling C L] (σ : Γ → L →ₗ⁅C⁆ L) (h1 : ∀ x, σ 1 x = x) (hm : ∀ a b x, σ (a * b) x = σ a (σ b x)) : ∃ Δ : Subgroup Γ, Δ.index ≠ 0 ∧ (∀ k, (∀ x, σ k x = x) → k ∈ Δ) ∧
    ∀ k ∈ Δ, ∀ β : LinearMap.BilinForm C L, (∀ x y z, β ⁅x, y⁆ z = β x ⁅y, z⁆) → ∀ x y, β (σ k x) (σ k y) = β x y := by
  have fi := WellFoundedGT.finite_of_sSupIndep (IsSemisimple.sSupIndep_isAtom (R := C) (L := L))
  have : Finite (LieIdeal C L) := Set.finite_univ_iff.1 ((fi.finite_subsets.image sSup).subset fun I _ =>
    ((IsSemisimple.booleanGenerators C L).atomistic I (le_top.trans IsSemisimple.sSup_atoms_eq_top.ge)).imp fun _ h => ⟨h.1, h.2.symm⟩)
  let : MulAction Γ (LieIdeal C L) :=
    { smul := fun k I => I.comap (σ k⁻¹)
      mul_smul := fun a b I => LieSubmodule.ext _ _ fun x => show σ _ x ∈ I ↔ σ b⁻¹ (σ a⁻¹ x) ∈ I by rw [mul_inv_rev, hm]
      one_smul := fun I => LieSubmodule.ext _ _ fun x => show σ _ x ∈ I ↔ _ by rw [inv_one, h1] }
  have i : ∀ k x, σ k⁻¹ (σ k x) = x := fun k x => by rw [← hm, inv_mul_cancel, h1]
  refine ⟨(MulAction.toPermHom Γ (LieIdeal C L)).ker, Subgroup.FiniteIndex.index_ne_zero, fun k h => Equiv.ext fun I => LieSubmodule.ext _ _ fun x => show σ k⁻¹ x ∈ I ↔ x ∈ I by rw [← h x, i, h], fun k m β b x y => ?_⟩
  have f : ∀ (I : LieIdeal C L), ∀ x ∈ I, σ k x ∈ I := fun I x a => (show k • I = I from Equiv.congr_fun m I).le (show σ k⁻¹ _ ∈ I by rwa [i])
  have nd := IsKilling.killingForm_nondegenerate C L
  let T : End C L := ((killingForm C L).toDual nd).symm.toLinearMap ∘ₗ β
  have t : ∀ x y, killingForm C L (T x) y = β x y := fun x y => LinearMap.BilinForm.apply_toDual_symm_apply (hB := nd) _ _
  have t1 : ∀ x y : L, T ⁅x, y⁆ = ⁅T x, y⁆ := fun x y => sub_eq_zero.1 (nd.1 _ fun z => by rw [map_sub, LinearMap.sub_apply, t, traceForm_apply_lie_apply, t, b, sub_self])
  have t2 : ∀ x y : L, T ⁅x, y⁆ = ⁅x, T y⁆ := fun x y => by rw [← lie_skew, map_neg, t1, lie_skew]
  let E : LieIdeal C L := { LinearMap.eqLocus (T ∘ₗ (σ k).toLinearMap) ((σ k).toLinearMap ∘ₗ T) with
    lie_mem := fun {y x} (h : T (σ k x) = σ k (T x)) => show T (σ k _) = σ k (T _) by rw [LieHom.map_lie, t2, t2, LieHom.map_lie, h] }
  have : ⊤ ≤ E := (IsSemisimple.sSup_atoms_eq_top (R := C) (L := L)).ge.trans (sSup_le fun I a => by
    have r : ∀ x ∈ I.toSubmodule, T x ∈ I.toSubmodule := fun x m => mem_of_mem_lie_ideal_submodule (I.toSubmodule.comap T) (fun x _ y m => show T _ ∈ I from t1 x y ▸ I.lie_mem m) ((lie_self_eq_of_isAtom a).ge m)
    have : Nontrivial I.toSubmodule := (LieSubmodule.nontrivial_iff_ne_bot C L L).2 a.1
    obtain ⟨c, hc⟩ := End.exists_eigenvalue (T.restrict r)
    obtain ⟨u, u1⟩ := hc.exists_hasEigenvector
    let F : LieIdeal C L := { LinearMap.eqLocus T (c • (LinearMap.id : L →ₗ[C] L)) with lie_mem := fun {y x} (h : T x = c • x) => (t2 y x).trans (by rw [h, lie_smul]; rfl) }
    have l : I ≤ F := inf_eq_left.1 ((a.le_iff.1 inf_le_left).resolve_left fun o => u1.2 (Subtype.ext (o.le ⟨u.2, congrArg Subtype.val u1.apply_eq_smul⟩)))
    exact fun x m => (show T _ = c • σ k x from f F x (l m)).trans (by rw [← map_smul]; exact congrArg _ (show T x = c • x from l m).symm))
  rw [← t, show T (σ k x) = σ k (T x) from this trivial, ← t]
  exact killingForm_of_equiv_apply (LieEquiv.ofBijective (σ k) ⟨Function.LeftInverse.injective (i k), Function.RightInverse.surjective (g := σ k⁻¹) fun x => by rw [← hm, mul_inv_cancel, h1]⟩) _ _
theorem form_on_brackets_preserved_of_derivedSeries_le_ker (π : g →ₗ⁅C⁆ L) (s : Function.Surjective π) (σ : Γ → g →ₗ⁅C⁆ g) (h1 : ∀ x, σ 1 x = x) (hm : ∀ a b x, σ (a * b) x = σ a (σ b x)) (hk : ∀ k, ∀ x ∈ π.ker, σ k x ∈ π.ker) :
    ∃ Δ : Subgroup Γ, Δ.index ≠ 0 ∧ (∀ k, (∀ x, π (σ k x) = π x) → k ∈ Δ) ∧ ∀ k ∈ Δ, ∀ β : LinearMap.BilinForm C g, (∀ x y z : g, β ⁅x, y⁆ z = β x ⁅y, z⁆) → (∀ x y, β x y = β y x) →
      (∀ J d, derivedSeriesOfIdeal C g d J ≤ π.ker → ∀ x ∈ J, ∀ y z : g, β x ⁅y, z⁆ = 0) → ∀ x y : g, β (σ k ⁅x, y⁆) (σ k ⁅x, y⁆) = β ⁅x, y⁆ ⁅x, y⁆ := by
  let q : L →ₗ⁅C⁆ L ⧸ radical C L := ⟨(radical C L).toSubmodule.mkQ, rfl⟩
  have qk : ∀ x, q x = 0 ↔ x ∈ radical C L := fun _ => Submodule.Quotient.mk_eq_zero _
  have qs : Function.Surjective q := Submodule.mkQ_surjective _
  obtain ⟨d, hd⟩ := IsSolvable.solvable C (radical C L)
  rw [LieIdeal.derivedSeries_eq_bot_iff] at hd
  have : HasTrivialRadical C (L ⧸ radical C L) := hasTrivialRadical_of_no_solvable_ideals fun J j => by
    obtain ⟨e, he⟩ := IsSolvable.solvable C J
    rw [LieIdeal.derivedSeries_eq_bot_iff] at he
    have : IsSolvable (J.comap q) := .mk ((LieIdeal.derivedSeries_eq_bot_iff _ (d + e)).2 (eq_bot_iff.2 (by
      rw [derivedSeriesOfIdeal_add]
      exact (derivedSeriesOfIdeal_mono (fun x m => (qk x).1 (he.le (derivedSeriesOfIdeal_comap_le_of_lieHom q J e m))) d).trans hd.le)))
    exact eq_bot_iff.2 (qs.forall.2 fun x m => (qk x).2 ((LieIdeal.solvable_iff_le_radical C L _).1 this m))
  let r := q.comp π
  have rs : Function.Surjective r := qs.comp s
  have R : derivedSeriesOfIdeal C g d r.ker ≤ π.ker := fun x m => hd.le (derivedSeriesOfIdeal_comap_le_of_lieHom π _ d (derivedSeriesOfIdeal_mono (J := (radical C L).comap π) (fun y o => (qk (π y)).1 o) d m))
  have i : ∀ k x, σ k⁻¹ (σ k x) = x := fun k x => by rw [← hm, inv_mul_cancel, h1]
  have rk : ∀ k x y, r x = r y → r (σ k x) = r (σ k y) := fun k x y e => by
    have := isSolvable_map_of_derivedSeriesOfIdeal_le_ker s (J := r.ker.comap (σ k⁻¹)) (d := d) fun z m => by simpa only [← hm, mul_inv_cancel, h1] using hk k (σ k⁻¹ z) (R (derivedSeriesOfIdeal_comap_le_of_lieHom _ _ d m))
    rw [← sub_eq_zero, ← map_sub, ← map_sub]
    exact (qk _).2 ((LieIdeal.solvable_iff_le_radical C L _).1 this (LieIdeal.mem_map (show r (σ k⁻¹ _) = 0 by rw [i, map_sub, e, sub_self])))
  have pf : derivedSeries C (L ⧸ radical C L) 1 = ⊤ := eq_top_iff.2 ((IsSemisimple.sSup_atoms_eq_top (R := C)).ge.trans (sSup_le fun I a => (lie_self_eq_of_isAtom a).ge.trans (LieSubmodule.mono_lie le_top le_top)))
  obtain ⟨ι, hι⟩ := (r.toLinearMap ∘ₗ (derivedSeries C g 1).toSubmodule.subtype).exists_rightInverse_of_surjective (LinearMap.range_eq_top.2 fun y =>
    LieIdeal.mem_map_of_surjective rs (((LieIdeal.derivedSeries_map_eq 1 rs).trans pf).ge trivial))
  replace hι : ∀ y, r (ι y) = y := fun y => LinearMap.congr_fun hι y
  obtain ⟨Δ, a, b, c⟩ := invariant_forms_preserved_on_finite_index (fun k => ⟨r.toLinearMap ∘ₗ (σ k).toLinearMap ∘ₗ (Submodule.subtype _) ∘ₗ ι, fun {x y} => (rk k _ ⁅(ι x).1, (ι y).1⁆ (by rw [LieHom.map_lie, hι, hι]; exact hι _)).trans (by rw [LieHom.map_lie, LieHom.map_lie]; rfl)⟩)
    (fun x => (congrArg r (h1 _)).trans (hι x)) fun a b x => (congrArg r (hm _ _ _)).trans (rk _ _ _ (hι _).symm)
  refine ⟨Δ, a, fun k h => b k fun x => (congrArg q (h _)).trans (hι x), fun k m β b1 b2 b3 x y => ?_⟩
  have e : ∀ x x' y, r x = r x' → y ∈ derivedSeries C g 1 → β x y = β x' y := fun x x' y o m => by
    rw [← sub_eq_zero, ← LinearMap.sub_apply, ← map_sub]
    exact mem_of_mem_lie_ideal_submodule (β _).ker (fun y _ z _ => b3 _ d R _ (show r _ = 0 by rw [map_sub, o, sub_self]) y z) m
  have e' : ∀ x ∈ derivedSeries C g 1, β (ι (r x)) (ι (r x)) = β x x := fun x m => by rw [e _ x _ (hι _) (ι _).2, b2, e _ x _ (hι _) m]
  have u : ∀ x y : g, ⁅x, y⁆ ∈ derivedSeries C g 1 := fun x y => LieSubmodule.lie_mem_lie trivial trivial
  have := c k m (β.comp (Submodule.subtype _ ∘ₗ ι) (Submodule.subtype _ ∘ₗ ι)) (fun x y z => show β (ι _) (ι _) = β (ι _) (ι _) by
    rw [e _ ⁅(ι x).1, (ι y).1⁆ _ (by rw [LieHom.map_lie, hι, hι, hι]) (ι _).2, b1, b2, b2 (ι x), e (ι _) ⁅(ι y).1, (ι z).1⁆ _ (by rw [LieHom.map_lie, hι, hι, hι]) (ι _).2]) (r ⁅x, y⁆) (r ⁅x, y⁆)
  change β (ι (r (σ k (ι _)))) (ι (r (σ k (ι _)))) = β (ι _) (ι _) at this
  rwa [rk k _ _ (hι _), e' _ (u x y), e' _ ((σ k).map_lie x y ▸ u _ _)] at this
end ProPGrothendieck.VirtuallySolubleAction
