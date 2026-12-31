import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.RepresentationDeformations.SurfaceGroups.DegreeOneFunctions

noncomputable section
namespace ProPGrothendieck.SurfaceGroupOuterActions.A
open AbsoluteGrothendieck AbsoluteGrothendieck.SecondMomentDistributions
section
variable {p : ℕ} [Fact p.Prime] {V : Type} [Group V] [TopologicalSpace V] [IsTopologicalGroup V] [CompactSpace V] [T2Space V]
  [TotallyDisconnectedSpace V] {g : ℕ} {a b : Fin g → V} (l : Fin g ⊕ Fin g → V →* Multiplicative ℤ_[p]) (lc : ∀ i, Continuous (l i))
  (lz : ∀ i k, (l i (Sum.elim a b k)).toAdd = if i = k then 1 else 0)
include lc lz
omit [T2Space V] in
theorem map_eq_one_of_coordinates_toZModPow_eq_zero (hP : ProP p V) (h : IsProPSurfaceGroup p a b) {A : Type} [CommGroup A] [TopologicalSpace A] [DiscreteTopology A]
    (π : V →* A) (hπ : Continuous π) (E : ℕ) (hE : 1 ≤ E) (hA : ∀ u : A, u ^ p ^ E = 1) (q : V)
    (hq : ∀ i, PadicInt.toZModPow E (l i q).toAdd = 0) : π q = 1 := by
  have : NeZero (p ^ E) := ⟨pow_ne_zero _ (Fact.out : p.Prime).ne_zero⟩
  have : Fact (1 < p ^ E) := ⟨Nat.one_lt_pow (by omega) (Fact.out : p.Prime).one_lt⟩
  have hm : ∀ (u : A) (m : ℕ), u ^ (m % p ^ E) = u ^ m := fun u m => by
    conv_rhs => rw [← Nat.div_add_mod m (p ^ E), pow_add, pow_mul, hA, one_pow, one_mul]
  let K : V → (Fin g ⊕ Fin g → ZMod (p ^ E)) := fun x i => PadicInt.toZModPow E (l i x).toAdd
  have Kc : Continuous K := continuous_pi fun i => (continuous_toZModPow_reduction E).comp (continuous_toAdd.comp (lc i))
  let τ : V →* A := {
    toFun := fun x => ∏ i, π (Sum.elim a b i) ^ (K x i).val
    map_one' := by simp [K]
    map_mul' := fun x y => by
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun i _ => ?_
      simp only [K, map_mul, toAdd_mul, map_add, ZMod.val_add, hm, pow_add] }
  have e := monoidHom_ext_surface_generators hP h τ π ((continuous_of_discreteTopology (f := fun v : Fin g ⊕ Fin g → ZMod (p ^ E) => ∏ i, π (Sum.elim a b i) ^ (v i).val)).comp Kc) hπ fun k => by
    show ∏ i, π (Sum.elim a b i) ^ (PadicInt.toZModPow E (l i (Sum.elim a b k)).toAdd).val = π (Sum.elim a b k)
    rw [Finset.prod_eq_single k (fun i _ hi => by rw [lz, if_neg hi, map_zero, ZMod.val_zero, pow_zero]) (by simp), lz, if_pos rfl,
      map_one, ZMod.val_one, pow_one]
  rw [← DFunLike.congr_fun e q]
  show ∏ i, _ ^ (K q i).val = 1
  simp [K, hq]
omit [T2Space V] in
theorem mem_of_commutators_mem_of_coordinates (hP : ProP p V) (h : IsProPSurfaceGroup p a b) (D : Subgroup V) (hD : IsClosed (D : Set V)) (hc : ∀ x y : V, x * y * x⁻¹ * y⁻¹ ∈ D)
    (q : V) (hq : (∀ i, (l i q).toAdd = 0) ∨ (∀ x : V, x ^ p ∈ D) ∧ ∀ i, (p : ℤ_[p]) ∣ (l i q).toAdd) : q ∈ D := by
  by_contra nq
  obtain ⟨N, hN⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one (U := (fun n => q * n) ⁻¹' (D : Set V)ᶜ)
    (hD.isOpen_compl.preimage (continuous_const.mul continuous_id)) (by simpa using nq)
  have Dn : D.Normal := ⟨fun d hd x => by simpa [mul_assoc] using D.mul_mem (hc x d) hd⟩
  have := N.isNormal'
  let W := D ⊔ N.toSubgroup
  have Wo : IsOpen (W : Set V) := Subgroup.isOpen_mono le_sup_right N.isOpen
  have qW : q ∉ W := fun m => by
    rw [← SetLike.mem_coe, Subgroup.mul_normal, Set.mem_mul] at m
    obtain ⟨d, hd, n, hn, rfl⟩ := m
    exact hN (N.toSubgroup.inv_mem hn) (by simpa using hd)
  obtain ⟨n, hn⟩ := hP W Wo inferInstance
  have Wc : ∀ u v : V ⧸ W, u * v = v * u := by
    intro u v
    induction u using QuotientGroup.induction_on
    induction v using QuotientGroup.induction_on
    rename_i x y
    rw [← QuotientGroup.mk_mul, ← QuotientGroup.mk_mul, QuotientGroup.eq]
    exact Subgroup.mem_sup_left (by simpa [mul_assoc] using hc y⁻¹ x⁻¹)
  letI : CommGroup (V ⧸ W) := { (inferInstance : Group (V ⧸ W)) with mul_comm := Wc }
  have := QuotientGroup.discreteTopology Wo
  apply qW
  rw [← QuotientGroup.eq_one_iff]
  obtain ⟨E, hE, hA, hk⟩ : ∃ E, 1 ≤ E ∧ (∀ u : V ⧸ W, u ^ p ^ E = 1) ∧ ∀ i, PadicInt.toZModPow E (l i q).toAdd = 0 := by
    rcases hq with hq | ⟨hx, hd⟩
    · refine ⟨n + 1, by omega, fun u => ?_, fun i => by rw [hq, map_zero]⟩
      have : u ^ W.index = 1 := pow_card_eq_one'
      rw [hn] at this
      rw [pow_succ, pow_mul, this, one_pow]
    · refine ⟨1, le_rfl, fun u => ?_, fun i => RingHom.mem_ker.1 (by
        rw [PadicInt.ker_toZModPow, pow_one]; exact Ideal.mem_span_singleton.2 (hd i))⟩
      induction u using QuotientGroup.induction_on
      rename_i x
      rw [pow_one, ← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff]
      exact Subgroup.mem_sup_left (hx x)
  exact map_eq_one_of_coordinates_toZModPow_eq_zero l lc lz hP h (QuotientGroup.mk' W) QuotientGroup.continuous_mk E hE hA q hk
end
theorem padicCharacterCoordinates_holds : PadicCharacterCoordinates := by
  intro p _ V _ _ _ _ _ _ g a b hP h
  choose c hc hm hz using exists_coordinate_hom_dual_to_generators hP h
  let l : Fin g ⊕ Fin g → V →* Multiplicative ℤ_[p] := fun i => MonoidHom.mk' (fun q => Multiplicative.ofAdd (c i q)) fun x y => by
    rw [hm]; rfl
  have lc : ∀ i, Continuous (l i) := fun i => continuous_ofAdd.comp (hc i)
  have lz : ∀ i k, (l i (Sum.elim a b k)).toAdd = if i = k then 1 else 0 := fun i k => hz i k
  exact ⟨l, fun i => ⟨lc i, lz i⟩, exists_coordinates_eq l lc lz, fun f hf q => hom_eq_sum_coordinates_mul l lc lz hP h f hf q, fun f => pv_two_iff_eq_sum_smul_generators l lc lz hP h f,
    fun D hD hc q hq => mem_of_commutators_mem_of_coordinates l lc lz hP h D hD hc q hq⟩
end ProPGrothendieck.SurfaceGroupOuterActions.A
