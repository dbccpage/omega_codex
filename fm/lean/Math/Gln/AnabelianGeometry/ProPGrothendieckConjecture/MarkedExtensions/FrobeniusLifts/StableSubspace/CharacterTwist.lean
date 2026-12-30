import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MarkedExtensions.FrobeniusLifts.StableSubspace.HomomorphismExtension

noncomputable section
namespace ProPGrothendieck.MarkedExtensions₂.B
open Multiplicative ProPGrothendieck.MeasureValuedCocycles Filter Topology Subgroup Module
open scoped Pointwise
variable {p : ℕ} [hp : Fact p.Prime] {E : Type} [Group E] [TopologicalSpace E] [Pf E] {W : FrobeniusGroupData₂ p E} (H : WeightsForIrreducibleSheaves W) {U : Subgroup E}
  {V : Type} [AddCommGroup V] [Module (PadicAlgCl p) V] {ρ : U →* End (PadicAlgCl p) V}
include H

theorem exists_pow_mem_normalCore_frobenius (o : IsOpen (U : Set E)) {x q} (m : (x, q) ∈ W.Ph) : ∃ k > 0, x ^ k ∈ U.normalCore ∧ (x ^ k, q ^ k) ∈ W.Ph := by
  have := U.quotient_finite_of_isOpen o
  have := U.finiteIndex_of_finite_quotient
  obtain ⟨k, a, -, b⟩ := exists_pow_mem_of_index_ne_zero (H := U.normalCore) FiniteIndex.index_ne_zero x
  exact ⟨k, a, b, (H.2.2.2.2.2.2.1 x q m).2.2.2.1 k a⟩

theorem exists_frobenius_mem_open_subgroup (o : IsOpen (U : Set E)) : ∃ (x : U) (q : ℝ), (x.1, q) ∈ W.Ph := by
  obtain ⟨⟨x, q⟩, m⟩ := H.2.2.2.2.2.1
  obtain ⟨k, -, a, b⟩ := exists_pow_mem_normalCore_frobenius H o m
  exact ⟨⟨_, U.normalCore_le a⟩, _, b⟩

theorem isOpen_of_isClosed_of_frobenius_mem (o : IsOpen (U : Set E)) {C : Subgroup E} (c : IsClosed (C : Set E)) (le : W.G ⊓ U ≤ C) {y q} (m : (y, q) ∈ W.Ph) (a : y ∈ U) (b : y ∈ C) : IsOpen (C : Set E) := by
  have := H.1
  refine isOpen_mono (H₁ := U ⊓ (W.G ⊔ zpowers y).topologicalClosure) (o.inter_closure.trans (closure_minimal ?_ c)) (o.inter (H.2.2.2.2.2.2.1 y q m).2.2.2.2.1)
  rw [normal_mul]
  rintro _ ⟨u, g, hg, _, ⟨k, rfl⟩, rfl⟩
  exact mul_mem (le ⟨hg, (U.mul_mem_cancel_right (zpow_mem a k)).1 u⟩) (zpow_mem b k)

theorem sheaf_of_finite_of_weakly_continuous (o : IsOpen (U : Set E)) [Module.Finite (PadicAlgCl p) V] (c : ∀ v, IsWeaklyContinuous (PadicAlgCl p) fun x => ρ x v) : W.IsSheafRepresentation ρ :=
  sh_iff.2 ⟨o, inferInstance, weaklyContinuous_linearMap_of_apply c, .of_forall fun x h => by
    rw [H.2.2.1, Subgroup.mem_bot] at h
    rw [show x = 1 from Subtype.ext h, map_one]⟩

theorem isOfFinOrder_character_of_mem_geometric (o : IsOpen (U : Set E)) (ψ : U →* PadicAlgCl p) (c : Continuous ψ) (x : U) (g : x.1 ∈ W.G) : IsOfFinOrder (ψ x) :=
  (Function.Injective.isOfFinOrder_iff (f := (algebraMap _ (End (PadicAlgCl p) (PadicAlgCl p))).toMonoidHom) (RingHom.injective _)).1
    ((H.2.2.2.2.2.2.2 U _ ((algebraMap _ (End (PadicAlgCl p) (PadicAlgCl p))).toMonoidHom.comp ψ) (sheaf_of_finite_of_weakly_continuous H o fun v l =>
      (c.mul continuous_const).congr fun y => (l.map_smul (ψ y) v).symm)).1 (finrank_self _) x g)

theorem additive_eq_zero_of_frobenius_conj_invariant (ba : CompactMatrixGroupFiniteEntryField) (o : IsOpen (U : Set E)) {x : U} {q} (m : (x.1, q) ∈ W.Ph) (z : U → PadicAlgCl p) (cz : Continuous z)
    (ad : ∀ a b : U, a.1 ∈ W.G → b.1 ∈ W.G → z (a * b) = z a + z b) (iv : ∀ a : U, a.1 ∈ W.G → z (x⁻¹ * a * x) = z a) (y : U) (g : y.1 ∈ W.G) : z y = 0 := by
  classical
  have := H.1
  obtain ⟨q1, q2, -⟩ := H.2.2.2.2.2.2.1 _ q m
  let z' : E → PadicAlgCl p := fun e => if h : e ∈ U then z ⟨e, h⟩ else 0
  have e : ∀ a : U, z' a = z a := fun a => dif_pos a.2
  obtain ⟨C, le, c, ge, xC, f, cf, hf⟩ := exists_closed_subgroup_extend_additive_hom W.χ H.2.1 (U.isClosed_of_isOpen o) H.2.2.2.1 (x := x) (fun h => by
      obtain ⟨n, n0, hn⟩ := isOfFinOrder_iff_pow_eq_one.1 h
      refine (one_lt_pow₀ q1 n0.ne').ne' ?_
      rw [← q2, ← norm_pow, ← map_pow, ← map_pow, ← PadicInt.coe_pow, ← Units.val_pow_eq_pow_val, hn]; simp) x.2 z'
    (((continuousOn_iff_continuous_domRestrict (f := z')).2 (cz.congr fun a => (e a).symm)).mono Set.inter_subset_right)
    (fun a u b v => (e (⟨a, u.2⟩ * ⟨b, v.2⟩)).trans ((ad _ _ u.1 v.1).trans (by rw [← e, ← e]))) fun a u => (e (x⁻¹ * ⟨a, u.2⟩ * x)).trans ((iv _ u.1).trans (e _).symm)
  have : CompactSpace C := isCompact_iff_compactSpace.1 c.isCompact
  have : Pf C := {}
  by_contra n
  obtain ⟨ψ, u, v⟩ := exists_continuous_character_not_isOfFinOrder ba f cf (y := ⟨y, ge ⟨g, y.2⟩⟩) fun h => n ((e y).symm.trans ((hf ⟨y, ge ⟨g, y.2⟩⟩ g).symm.trans (congrArg toAdd h)))
  exact v (isOfFinOrder_character_of_mem_geometric H (isOpen_of_isClosed_of_frobenius_mem H o c ge m x.2 xC) ψ u _ g)

theorem exists_continuous_root_character_on_open_subgroup (o : IsOpen (U : Set E)) (d : U →* PadicAlgCl p) (c : Continuous d) {r : ℕ} (r0 : r ≠ 0) : ∃ (U' : Subgroup E) (h : U' ≤ U), IsOpen (U' : Set E) ∧
    ∃ η : U' →* PadicAlgCl p, Continuous η ∧ (∀ x, η x ^ r = d (inclusion h x)) ∧ ∀ x : U', x.1 ∈ W.G → η x = 1 := by
  have : CompactSpace U := isCompact_iff_compactSpace.1 (U.isClosed_of_isOpen o).isCompact
  let O : Subgroup U :=
    { carrier := {u | ‖d u - 1‖ < ‖(p : PadicAlgCl p)‖}
      one_mem' := by simpa using hp.out.ne_zero
      mul_mem' := fun {a b} u v => by simpa using (norm_eq_one_and_norm_mul_sub_one_lt u v).2
      inv_mem' := fun {a} u => by
        change ‖d a⁻¹ - 1‖ < _
        rwa [← one_mul ‖_‖, ← (norm_eq_one_and_norm_mul_sub_one_lt u u).1, ← norm_mul, mul_sub, ← map_mul, mul_inv_cancel, map_one, mul_one, norm_sub_rev] }
  have oO : IsOpen (O : Set U) := isOpen_lt (c.sub continuous_const).norm continuous_const
  have uq : ∀ a ∈ O, ∀ b ∈ O, d a ^ r = d b ^ r → d a = d b := fun a u b v e => by
    have := torsion_eq_one_of_pow_eq_one_of_norm_sub_one_lt₃ r0 (O.mul_mem u (O.inv_mem v)) (by rw [map_mul, mul_pow, e, ← mul_pow, ← map_mul]; simp)
    rw [← inv_mul_cancel_right a b, map_mul, this, one_mul]
  have g1 : ∀ a ∈ O, IsOfFinOrder (d a) → d a = 1 := fun a u f => (isOfFinOrder_iff_pow_eq_one.1 f).elim fun n h => torsion_eq_one_of_pow_eq_one_of_norm_sub_one_lt₃ h.1.ne' u h.2
  let U' : Subgroup E :=
    { carrier := (fun x : U × U => x.1.1) '' {x | x.2 ∈ O ∧ d x.2 ^ r = d x.1}
      one_mem' := ⟨1, ⟨one_mem _, by simp⟩, rfl⟩
      mul_mem' := by rintro _ _ ⟨a, u, rfl⟩ ⟨b, v, rfl⟩; exact ⟨a * b, ⟨mul_mem u.1 v.1, by simp [mul_pow, u.2, v.2]⟩, rfl⟩
      inv_mem' := by rintro _ ⟨a, u, rfl⟩; exact ⟨a⁻¹, ⟨inv_mem u.1, by simp [u.2]⟩, rfl⟩ }
  have cl : ∀ C : Set (PadicAlgCl p), IsClosed C → IsClosed ((fun x : U × U => x.1.1) '' {x | (x.2 ∈ O ∧ d x.2 ^ r = d x.1) ∧ d x.2 ∈ C}) := fun C h =>
    (((((O.isClosed_of_isOpen oO).preimage continuous_snd).inter (isClosed_eq (by fun_prop) (by fun_prop))).inter (h.preimage (by fun_prop))).isCompact.image (by fun_prop)).isClosed
  have le : U' ≤ U := by rintro _ ⟨a, -, rfl⟩; exact a.1.2
  have oO' : IsOpen (O.map U.subtype : Set E) := o.isOpenMap_subtype_val _ oO
  obtain ⟨⟨_, y, hy, rfl⟩, q, m⟩ := exists_frobenius_mem_open_subgroup H oO'
  have ex : ∀ x : U', ∃ a ∈ O, d a ^ r = d (inclusion le x) := by rintro ⟨_, a, u, rfl⟩; exact ⟨a.2, u⟩
  choose a a1 a2 using ex
  refine ⟨U', le, isOpen_of_isClosed_of_frobenius_mem H oO' (by have := cl _ isClosed_univ; simp only [Set.mem_univ, and_true] at this; exact this) ?_ ((H.2.2.2.2.2.2.1 _ q m).2.2.2.1 r r0.bot_lt) ((O.map U.subtype).pow_mem ⟨y, hy, rfl⟩ r) ⟨(y ^ r, y), ⟨hy, (map_pow ..).symm⟩, rfl⟩,
    ⟨⟨fun x => d (a x), (uq _ (a1 _) 1 (one_mem _) (by simp [a2])).trans d.map_one⟩, fun x y => (uq _ (a1 _) _ (mul_mem (a1 x) (a1 y)) (by simp [a2, mul_pow])).trans (d.map_mul ..)⟩,
    continuous_iff_isClosed.2 fun C h => ?_, a2, fun x g => g1 _ (a1 x) (isOfFinOrder_pow.1 (a2 x ▸ isOfFinOrder_character_of_mem_geometric H o d c _ g) |>.resolve_right r0)⟩
  · rintro _ ⟨g, u, hu, rfl⟩
    exact ⟨(u, 1), ⟨one_mem _, by simp [g1 u hu (isOfFinOrder_character_of_mem_geometric H o d c u g)]⟩, rfl⟩
  · convert (cl C h).preimage (continuous_subtype_val (p := (· ∈ U'))) using 1
    ext x
    refine ⟨fun t => ⟨(inclusion le x, a x), ⟨⟨a1 x, a2 x⟩, t⟩, rfl⟩, fun ⟨b, t, e⟩ => ?_⟩
    change d (a x) ∈ C
    rw [uq _ (a1 x) _ t.1.1 ((a2 x).trans ((congrArg d (Subtype.ext e.symm)).trans t.1.2.symm))]
    exact t.2

theorem exists_twist_isIrreducibleWithFiniteDeterminant (bu : BU) (s : W.IsSheafRepresentation ρ) {B : Submodule (PadicAlgCl p) V} (b0 : B ≠ ⊥) (st : ∀ x, ∀ v ∈ B, ρ x v ∈ B) : ∃ (U' : Subgroup E) (h : U' ≤ U) (A : Submodule (PadicAlgCl p) V)
    (η : U' →* PadicAlgCl p) (σ : U' →* End (PadicAlgCl p) A), A ≤ B ∧ A ≠ ⊥ ∧ W.IsSheafRepresentation σ ∧ IsIrreducibleWithFiniteDeterminant σ ∧ (∀ x : U', x.1 ∈ W.G → η x = 1) ∧ ∀ x (a : A), ρ (inclusion h x) a = η x • σ x a := by
  classical
  have := s.2.1
  have ex : ∃ n, ∃ A ≤ B, A ≠ ⊥ ∧ finrank (PadicAlgCl p) A = n ∧ ∃ (O : Subgroup E) (h : O ≤ U), IsOpen (O : Set E) ∧ ∀ x, ∀ v ∈ A, ρ (inclusion h x) v ∈ A :=
    ⟨_, B, le_rfl, b0, rfl, U, le_rfl, s.1, st⟩
  obtain ⟨A, le, a0, rk, O, h, o, sa⟩ := Nat.find_spec ex
  have := Submodule.nontrivial_iff_ne_bot.2 a0
  let τ : O →* End (PadicAlgCl p) A := Representation.subrepresentation (ρ.comp (inclusion h)) A sa
  have cτ : IsWeaklyContinuous (PadicAlgCl p) τ := (sh_iff.1 (sh_sub (ρ := ρ.comp (inclusion h)) (sheaf_of_finite_of_weakly_continuous H o fun v => ((sh_iff.1 s).2.2.1.lin (LinearMap.applyₗ v)).co (continuous_inclusion h))
    A.subtype A.injective_subtype fun _ => rfl)).2.2.1
  obtain ⟨U', h', o', η, cη, e, g⟩ := exists_continuous_root_character_on_open_subgroup H o (LinearMap.det.comp τ) (((continuous_matrix fun i j => cτ ((Matrix.entryLinearMap _ _ i j) ∘ₗ (LinearMap.toMatrix (finBasis _ A) (finBasis _ A)).toLinearMap)).matrix_det).congr
    fun x => LinearMap.det_toMatrix (finBasis _ A) (τ x)) (finrank_pos (R := PadicAlgCl p) (M := A)).ne'
  let σ : U' →* End (PadicAlgCl p) A := ⟨⟨fun x => η x⁻¹ • τ (inclusion h' x), by simp⟩, fun x y => by simp [smul_smul]⟩
  have hσ : ∀ x (a : A), ρ (inclusion (h'.trans h) x) a = η x • σ x a := fun x a => by
    change _ = η x • η x⁻¹ • _
    rw [smul_smul, ← map_mul, mul_inv_cancel, map_one, one_smul]; rfl
  have ir : HasNoProperStableSubspace σ := fun C c => or_iff_not_imp_left.2 fun c0 => Submodule.eq_top_of_finrank_eq (le_antisymm C.finrank_le (rk.trans_le (Nat.find_min' ex
    ⟨C.map A.subtype, (A.map_subtype_le C).trans le, fun t => c0 (Submodule.map_injective_of_injective A.injective_subtype (t.trans (Submodule.map_bot _).symm)), Submodule.finrank_map_subtype_eq .., U', h'.trans h, o', by
      rintro x _ ⟨a, u, rfl⟩; exact ⟨η x • σ x a, C.smul_mem _ (c x a u), (hσ x a).symm⟩⟩)))
  refine ⟨U', h'.trans h, A, η, σ, le, a0, sheaf_of_finite_of_weakly_continuous H o' fun v l => ?_, ⟨((bu _ _ Unit (fun _ => A) fun _ => σ).1 ()).2 ⟨ir, fun t c => ?_⟩, 1, one_pos, fun x => ?_⟩, g, hσ⟩
  · exact ((cη.comp continuous_inv).mul (((cτ.lin (LinearMap.applyₗ v)) l).comp (continuous_inclusion h'))).congr fun x => (l.map_smul ..).symm
  · obtain ⟨a, u⟩ := End.exists_eigenvalue t
    exact ⟨a, LinearMap.ext fun v => End.mem_eigenspace_iff.1 (((ir _ fun x => End.mapsTo_genEigenspace_of_comm (c x) a 1).resolve_left u).ge trivial)⟩
  · change LinearMap.det (η x⁻¹ • τ (inclusion h' x)) ^ 1 = 1
    rw [pow_one, LinearMap.det_smul, show LinearMap.det (τ _) = _ from (e x).symm, ← mul_pow, ← map_mul]; simp
end ProPGrothendieck.MarkedExtensions₂.B
