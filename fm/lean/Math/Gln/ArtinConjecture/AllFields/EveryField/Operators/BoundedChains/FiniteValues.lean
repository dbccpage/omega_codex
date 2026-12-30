import Gln.ArtinConjecture.AllFields.EveryField.Operators.BoundedChains.HeightsLatticeFlow
import Gln.ArtinConjecture.AllFields.EveryField.Operators.TestVectors.CoefficientMaps
import Gln.ArtinConjecture.AllFields.EveryField.Operators.TestVectors.PartialKernel.BoxDistributions
import Gln.ArtinConjecture.AllFields.EveryField.Operators.SemilocalMeasure
noncomputable section
open scoped Classical Pointwise
namespace ArtinAllFields.EF.Op.BoundedChains
open Ch _root_.ArtinAllFields.Cx Lc Filter Topology Function TestVectors₂

section
variable {p N M : ℕ} [Fact p.Prime] [NeZero N] {K R A W : Type} [Field K] [NumberField K] [CommRing R] [CommRing A] [AddCommGroup W] [Module R W] {X : Side p K} {S : Set (Pl K)}

variable (p M) in
def IsLeftLevelInvariant (Y : Set (Mat K N N)) : Prop := ∀ u ∈ cong M K N, part (wild p K) u = u → ∀ y ∈ Y, u.val * y ∈ Y

theorem IsLeftLevelInvariant.iff {Y : Set (Mat K N N)} (h : IsLeftLevelInvariant p M Y) {u y} (m : u ∈ cong M K N) (w : part (wild p K) u = u) : u.val * y ∈ Y ↔ y ∈ Y :=
  ⟨fun k => u.inv_mul_cancel_left y ▸ h _ (inv_mem m) (by rw [map_inv, w]) _ k, h u m w y⟩

theorem bdd_mono {M'} (le : cong M' K N ≤ cong M K N) (Ψ : OrdinaryCoefficientSystem N K R W) : Bdd X M Ψ ≤ Bdd X M' Ψ :=
  Submodule.span_mono fun _ ⟨s, f, m, e, h⟩ => ⟨s, f, m, e, fun u m => h u (le m)⟩

theorem bdd_le_ker (lev : IsLev p S) {c : Ker N N K A} {ρ la} {ℓ : A →+ R} {𝒮 : Submodule R (GA K N → W)} {𝒜} (h : IsTest X S ∅ (cong p K N) (coeffTest la ℓ .id) ρ 𝒮 𝒮)
    (hA : 𝒜 = ∅ ∨ 𝒜 = .univ) (hc : IsKer S ∅ c ρ) (inv : ∀ u ∈ cong M K N, part (wild p K) u = u → ∀ x, la (x * u.det) = la x)
    (kill : ∀ r Y, Kron.IsTest (invOn N S) Y → IsLeftLevelInvariant p M Y → ∀ x, ℓ (la x * c r Y) = 0) :
    Bdd X M _ ≤ (TestVectors₂.op X S ∅ (cong p K N) c (coeffTest la ℓ .id) (X.sys 𝒮 𝒜) (X.sys 𝒮 𝒜)).ker := Submodule.span_le.2 <| by
  rintro _ ⟨s, f, m, rfl, sm⟩
  refine (h.op_of hA hc m).trans ?_
  rw [← List.map_id s]
  refine (Fib.pull_eq_of_coef (f' := fun _ _ => 0) (ℓ' := fun _ (_ : Unit) => ()) (η' := fun _ _ => 0) (x' := fun _ => (0 : ℤ)) id fun s' le t r o => ?_).trans
    (by simp [Fib.pull, Fib.sum])
  refine .trans (congrArg ((X.sys 𝒮 𝒜).of _) (funext fun a => finsum_eq_zero_of_forall_eq_zero fun w => ?_)) Sys.of_zero
  have sch := isSch_apply_of_locally_constant (Ch.Pl.coef_sub (h.isPull hA) (X.isFund N N).1 (s := s) m le o).1.1 (fun _ F => F a) (fun _ => rfl) fun _ _ => .of_forall fun _ => rfl
  obtain rfl | ne := eq_or_ne w 0; · rfl
  rw [List.map_id]
  by_contra nz
  obtain ⟨y₀, e₀⟩ := Set.nonempty_iff_ne_empty.2 fun e => nz ((congrArg w ((congrArg (c _) e).trans (hc.dist _).empty)).trans w.map_zero)
  have wz (D) (z : ∀ x, ℓ (la x * D) = 0) : w D = 0 := by
    rw [← show _ = w from e₀]
    refine smul_eq_zero_of_right (M := ℤ) _ (show corr X S ∅ (coeffTest la ℓ .id · f) (a, y₀) D = 0 from ?_)
    rw [corr]; split_ifs
    exacts [finsum_induction (fun F : A →+ W => F D = 0) rfl (by simp +contextual) (by simp [term_eq, z]), rfl]
  refine nz (wz _ (kill _ _ (sch.fibre ne) fun u mu wu y e => Eq.trans ?_ e))
  have iy := (sch.fibre ne).sub e
  obtain ⟨g, rel⟩ := exists_rel lev.finite iy
  have rel' : Tr.Rel S (u.val * y) (u * g) := by rw [Tr.Rel, Units.val_mul, ← mul_smul_comm, ← mul_smul_comm]; exact congrArg _ rel
  have iy' : u.val * y ∈ invOn N S := fun v m => by rw [Matrix.det_mul, map_mul]; exact mul_ne_zero (evU v u.det).ne_zero (iy v m)
  have su : part S u = u := by rw [← wu, part_part, Set.inter_eq_right.2 lev.wild]
  have gf : gOf S (u.val * y) = u * gOf S y := by rw [gOf_eq rel le_rfl, gOf_eq rel' le_rfl, map_mul, su]
  obtain ⟨fix, fr⟩ := sm (X.nat u) (mix_mem_cong X.P (contra_mem_cong mu) mu) (by rw [← X.nat_part, wu])
  simp only [Ch.Pl.coef, Set.diff_empty]
  refine congrArg₂ (X.fund N N · t • ·) (List.map_congr_left fun j mj => ?_) ?_
  · simp only [lat, gf]
    rw [leftCoset_eq_iff, ← map_inv (mix (B := Mat K N N) S), ← map_mul]
    exact mix_mem_cong S (by simpa [mul_assoc] using fr j (le mj)) (by simp)
  · have one (y : Mat K N N) : gOf ∅ y = 1 := part_empty _
    simp only [corr, iy, iy', one, one_mem, and_self, if_true, Set.diff_empty, gf, term_eq]
    refine finsum_congr fun q => congrArg₂ (· • ·) ?_ (AddMonoidHom.ext fun D => ?_)
    · have := st_conj (S := S) (b := q.out) (y := y) (a := a) 1 u
      rw [Units.val_one, mul_one, one_mul] at this
      exact this.trans (st_congr (by rw [← su]; simp [part_part]) rfl)
    · have := mix_left (S := S) (g := X.nat u) (b := X.nat (gOf S y) * a) (o := q.out) le_rfl
      rw [← X.nat_part, su] at this
      rw [coeffTest_apply, coeffTest_apply, X.nat.map_mul, mul_assoc, this, fix, X.cls.map_mul, cls_nat, div_mul_eq_div_div_swap, ← inv u mu wu, div_mul_cancel]
end

section
open IsLocalRing
variable {Λ A ι : Type} [CommRing Λ] [IsLocalRing Λ] [AddCommGroup A] [Module Λ A] {x : ι → A} {y : A} (h : FSum Λ x y)
include h

theorem exists_fg_submodule_forall_mem : ∃ B : Submodule Λ A, B.FG ∧ ∀ i, x i ∈ B := by
  obtain ⟨B, fg, h⟩ := h
  obtain ⟨s, h⟩ := eventually_atTop.1 (h 0)
  refine ⟨_, fg.sup (Submodule.fg_span (s.finite_toSet.image x)), fun i => ?_⟩
  by_cases m : i ∈ s
  · exact Submodule.mem_sup_right (Submodule.subset_span ⟨i, m, rfl⟩)
  · exact Submodule.mem_sup_left (by simpa [m] using sub_mem (h s le_rfl) (h _ (s.subset_insert i)))

theorem mem_submodule_of_sum_of_forall_mem [IsNoetherianRing Λ] {C : Submodule Λ A} (m : ∀ i, x i ∈ C) : y ∈ C := by
  obtain ⟨B, fg, h⟩ := h
  have k (n : ℕ) : C.mkQ y ∈ maximalIdeal Λ ^ n • B.map C.mkQ := by
    obtain ⟨s, h⟩ := (h n).exists
    rw [← Submodule.map_smul'']
    exact ⟨_, h, by rw [map_sub, sub_eq_self]; exact (Submodule.Quotient.mk_eq_zero _).2 (sum_mem fun i _ => m i)⟩
  have := Module.Finite.iff_fg.2 (fg.map C.mkQ)
  exact (Submodule.Quotient.mk_eq_zero _).1 (congrArg Subtype.val (IsHausdorff.haus' (I := maximalIdeal Λ) (⟨_, Submodule.smul_le_right (k 0)⟩ : B.map C.mkQ)
    fun n => SModEq.zero.2 ((Submodule.mem_smul_top_iff ..).2 (k n))))
end

open ArtinSoluble.L.Loc (Curve Model)
open ArtinSoluble.L.Op (Quad)
open TestVectors₂.PartialKernel
variable {p : ℕ} [Fact p.Prime] {𝔈 : Curve p} {k : Type} [Field k] [NumberField k] {Q : Quad p k 𝔈} {K : IntermediateField ℚ ArtinSoluble.Qb} [NumberField K] [Algebra k K]
  {P : Type} [Fintype P] [DecidableEq P] {𝒦 : P → ArtinSoluble.L.PField p} [∀ v, FiniteDimensional ℚ_[p] (𝒦 v)] {F : ∀ v, Model 𝔈 (𝒦 v)} (N M : ℕ) [NeZero N] [NeZero M] (𝔰 : Stage Q K F)

theorem exists_level : ∃ U : ∀ v, Set (GL (Fin N) (𝒦 v)), (∀ v, Kron.IsTest .univ (U v)) ∧
    ∀ y, (∀ v, ∃ g ∈ U v, lo 𝔰 v y = g.val) ↔ ∃ g ∈ cong M K N, Tr.Rel (wild p K) y g := by
  choose L hL using fun v => PartialKernel.exists_at N 𝔰 v
  have eq {y : Mat K N N} {g} (r : Tr.Rel (wild p K) y g) (v) : lo 𝔰 v y = ((L v).loc g).val := by
    rw [hL, lo_eq]; exact (congrArg _ (r.map ((PartialKernel.mem_wild 𝔰).2 ⟨v, rfl⟩))).trans (lo_eq 𝔰 v).symm
  have mem (v) {g} (m : g ∈ cong M K N) : (L v).inc ((L v).loc g) ∈ cong M K N := by rw [At.inc_loc]; exact part_mem_cong _ m
  refine ⟨fun v => (L v).inc ⁻¹' cong M K N, fun v => ⟨((isCompact_cong (p := M)).image (L v).cont_loc).of_isClosed_subset (isCompact_cong.isClosed.preimage (L v).cont_inc)
    fun g m => ⟨_, m, (L v).loc_inc g⟩, isOpen_cong.preimage (L v).cont_inc, Set.subset_univ _⟩, fun y => ⟨fun h => ?_, fun ⟨g, m, r⟩ v => ⟨_, mem v m, eq r v⟩⟩⟩
  choose u mu e using h
  obtain ⟨g, r⟩ := exists_rel (y := y) (finite_wild p K) (PartialKernel.mem_invOn.2 fun w m => by
    obtain ⟨v, rfl⟩ := (PartialKernel.mem_wild 𝔰).1 m; exact (isUnit_lo 𝔰).1 ⟨_, (e v).symm⟩)
  refine ⟨part (wild p K) g, mem_cong_of_local fun w => ⟨M, le_rfl, ?_⟩, Eq.trans r (part_eq_iff.1 (by simp [part_part]))⟩
  rw [evalGL_part]; split_ifs with m
  · obtain ⟨v, rfl⟩ := (PartialKernel.mem_wild 𝔰).1 m
    exact ⟨_, mu v, by rw [Units.ext ((e v).symm.trans (eq r v)), At.inc_loc, evalGL_part, if_pos (Set.mem_singleton _)]⟩
  · exact ⟨1, one_mem _, (map_one _).symm⟩

theorem exists_boxes : ∃ U : ∀ v, Set (GL (Fin N) (𝒦 v)), (∀ v, Kron.IsTest .univ (U v)) ∧ ∀ {A : Type} [AddCommGroup A] (B : AddSubgroup A) {S μ},
    wild p K ⊆ S → Kron.IsDist (invOn N S) μ →
    (∀ γ Y, Kron.IsTest (invOn N S) Y → 𝔰.box (move .univ γ '' Y) U = move .univ γ '' Y → μ Y ∈ B) → ∀ Y, Kron.IsTest (invOn N S) Y → IsLeftLevelInvariant p M Y → μ Y ∈ B := by
  obtain ⟨U, hU, iff⟩ := exists_level N M 𝔰
  refine ⟨U, hU, fun {A} _ B {S μ} le dist base Y test inv => ?_⟩
  have cl : IsClopen {y | ∃ g ∈ cong M K N, Tr.Rel (wild p K) y g} := by
    refine ⟨?_, by simpa only [← iff, Set.setOf_forall] using isOpen_iInter_of_finite fun v => open_lo 𝔰 (hU v).isOpen⟩
    have c : Continuous fun y : Mat K N N => idem (wild p K) • y := continuous_const_smul _
    convert ((isCompact_cong (p := M)).image (c.comp Units.continuous_val)).isClosed.preimage c using 1
    exact Set.ext fun _ => exists_congr fun _ => and_congr_right' eq_comm
  obtain ⟨O, cO, mO⟩ : ∃ O : GeneralLinearOver K N → Set (Mat K N N), (∀ γ, IsClopen (O γ)) ∧ ∀ γ y, y ∈ O γ ↔ ∃ g ∈ cong M K N, Tr.Rel (wild p K) (y * (rat γ).val) g :=
    ⟨_, fun γ => cl.preimage (continuous_mul_const (rat γ).val), fun _ _ => Iff.rfl⟩
  have iO (γ) : IsLeftLevelInvariant p M (O γ) := fun u mu _ y m => let ⟨g, m, r⟩ := (mO γ y).1 m; (mO ..).2 ⟨_, mul_mem mu m, by
    rw [Tr.Rel, Units.val_mul, mul_assoc, ← mul_smul_comm, ← mul_smul_comm _ u.val]; exact congrArg _ r⟩
  obtain ⟨s, cov⟩ := test.compact.elim_finite_subcover O (fun γ => (cO γ).2) fun y m => by
    obtain ⟨g, r⟩ := exists_rel (y := y) (finite_wild p K) fun v h => test.sub m v (le h)
    obtain ⟨γ, h⟩ := ArtinAllFields.Bd.LatticeCount₂.exists_rat (finite_wild p K) g⁻¹ (((isOpen_cong (p := M)).preimage (continuous_const_mul (part (wild p K) g))).mem_nhds (by simp))
    refine Set.mem_iUnion.2 ⟨γ, (mO ..).2 ⟨_, h, Eq.trans ?_ ((part_eq_iff (x := g * rat γ)).1 (by simp [part_part]))⟩⟩
    rw [Units.val_mul, ← smul_mul_assoc, ← smul_mul_assoc]; exact congrArg (· * _) r
  induction s using Finset.induction generalizing Y with
  | empty => rw [show Y = ∅ by simpa using cov, dist.empty]; exact zero_mem _
  | insert γ s _ ih =>
  have t1 : Kron.IsTest (invOn N S) (Y ∩ O γ) := ⟨test.1.inter_right (cO γ).1, test.2.inter (cO γ).2, fun _ m => test.3 m.1⟩
  have t2 : Kron.IsTest (invOn N S) (Y \ O γ) := ⟨test.1.diff (cO γ).2, test.2.sdiff (cO γ).1, fun _ m => test.3 m.1⟩
  rw [← Set.diff_union_inter Y (O γ), dist _ _ t2 t1 Set.disjoint_sdiff_inter]
  refine add_mem (ih _ t2 (fun u m w y h => ⟨inv u m w y h.1, mt ((iO γ).iff m w).1 h.2⟩) (by rwa [Set.diff_subset_iff, ← Finset.set_biUnion_insert])) (base (γ⁻¹, 1) _ t1 ?_)
  rw [show move .univ (γ⁻¹, 1) = (· * (rat γ).val) from funext fun y => by simp only [move, part_univ, map_one, inv_inv, Units.val_one, one_mul]]
  have i : IsLeftLevelInvariant p M ((· * (rat γ).val) '' (Y ∩ O γ)) := by rintro u m w _ ⟨y, h, rfl⟩; exact ⟨_, ⟨inv u m w y h.1, iO γ u m w y h.2⟩, mul_assoc ..⟩
  have sub : ∀ y ∈ (· * (rat γ).val) '' (Y ∩ O γ), ∃ g ∈ cong M K N, Tr.Rel (wild p K) y g := Set.forall_mem_image.2 fun y m => (mO ..).1 m.2
  ext y
  rw [PartialKernel.mem_box, iff, ← and_iff_left_of_imp (sub y)]
  refine and_congr_left fun ⟨g, m, r⟩ => ?_
  rw [← i.iff (part_mem_cong (wild p K) m) (by simp [part_part]), show _ * sl (wild p K) y = y from component_ext₂ fun w => ?_]
  rw [map_mul, cp_part_eq_ite, component_slice]; split_ifs with h
  exacts [(mul_one _).trans (r.map h).symm, one_mul _]

variable {𝔰 N} [Fact (7 ≤ p)] {Λ A : Type} [CommRing Λ] [IsLocalRing Λ] [IsNoetherianRing Λ] [IsAdicComplete (IsLocalRing.maximalIdeal Λ) Λ] [ArtinSoluble.PComplete p Λ]
  [Algebra (Witt p) Λ] [CommRing A] [Algebra Λ A] {τ : 𝔰.Twist Λ A}

theorem exists_bound {c} (h : τ.IsPre (N := N) c) (int : ∀ x, τ.χ x ∈ Set.range (algebraMap Λ A)) : ∃ B : Submodule Λ A, B.FG ∧
    ∀ S, wild p K ⊆ S → invOn N S ⊆ dom p 𝔰.j K N → ∀ r Y, Kron.IsTest (invOn N S) Y → IsLeftLevelInvariant p M Y → c r Y ∈ B := by
  obtain ⟨U, hU, ind⟩ := exists_boxes N M 𝔰
  obtain ⟨_, s, -⟩ := existsUnique_familySum_semilocal (F := F) τ.𝔟 τ.s (χ := fun v => τ.ψ.comp (𝔰.X.inc v).toMonoidHom) τ.unit 1 (f := fun v => (U v).indicator fun _ => 1)
    fun v => have s := IsSch.ite (hU v) (1 : A); ⟨s.1, s.2⟩
  obtain ⟨B, fg, mem⟩ := exists_fg_submodule_forall_mem s
  simp only [Pi.one_apply, map_one, one_smul] at mem
  refine ⟨B, fg, fun S le dm r => ?_⟩
  have up {Y} (t : Kron.IsTest (invOn N S) Y) : Kron.IsTest (dom p 𝔰.j K N) Y := ⟨t.1, t.2, t.3.trans dm⟩
  refine ind B.toAddSubgroup le (fun _ _ a b => h.dist r trivial _ _ (up a) (up b)) fun γ Y t e => ?_
  obtain ⟨x, hx⟩ := int (γ.1.det / γ.2.det)
  have := B.smul_mem x (mem_submodule_of_sum_of_forall_mem (h.box (r.map (MatrixSiteVertex.act γ)) _ U (up (test_move t .univ γ)) hU) fun α => B.smul_mem _ (mem α))
  rw [e, Algebra.smul_def, hx] at this
  rwa [← h.sym _ ⟨γ, rfl⟩ r Y trivial (up t)]

end ArtinAllFields.EF.Op.BoundedChains
