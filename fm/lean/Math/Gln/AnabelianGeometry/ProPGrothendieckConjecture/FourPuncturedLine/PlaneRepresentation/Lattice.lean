import Gln.AnabelianGeometry.ProPGrothendieckConjecture.FourPuncturedLine.PlaneStatements

noncomputable section
namespace ProPGrothendieck.FourPuncturedLine.A
open Module Function TensorProduct ProPGrothendieck.AbsoluteGenusZero.N
theorem a0_proj {E C V : Type} [Field E] [NumberField E] [Field C] [AddCommGroup V] [Module C V] (ι : E →+* C) (b : E →+ End C V) (hm : ∀ x y, b (x * y) = b x * b y) :
    ∃ π : End C V, (∀ e, b e * π = ι e • π) ∧ (∀ v, (∀ e, b e v = ι e • v) → π v = v) ∧ ∀ B, (∀ e, Commute B (b e)) → Commute B π := by
  obtain ⟨t, h1, h2⟩ := Algebra.FormallyUnramified.iff_exists_tensorProduct.1 (Algebra.FormallyUnramified.of_isSeparable ℚ E)
  let f : E →+ E →+ End C V := AddMonoidHom.mk' (fun x => ι x • b) fun x y => by rw [map_add, add_smul]
  let φ : E ⊗[ℚ] E →+ End C V := liftAddHom f fun r x y => by
    change ι (r • x) • b y = ι x • b (r • y)
    rw [show b (r • y) = (r : C) • b y from map_ratCast_smul b ℚ C r y, Rat.smul_def, map_mul, map_ratCast, smul_smul, mul_comm]
  have hφ : ∀ x y, φ (x ⊗ₜ y) = ι x • b y := fun _ _ => rfl
  refine ⟨φ t, fun e => ?_, fun v hv => ?_, fun B hB => ?_⟩
  · have k : ∀ s, φ (((1 : E) ⊗ₜ[ℚ] e - e ⊗ₜ[ℚ] (1 : E)) * s) = b e * φ s - ι e • φ s := fun s => by
      induction s with
      | zero => simp
      | add x y u w => rw [mul_add, map_add, u, w, map_add, mul_add, smul_add]; abel
      | tmul x y => rw [sub_mul, map_sub, Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.tmul_mul_tmul, hφ, hφ, hφ, one_mul, one_mul, hm, map_mul, mul_smul, mul_smul_comm]
    rw [← sub_eq_zero, ← k, h1, map_zero]
  · have k : ∀ s, φ s v = ι (Algebra.TensorProduct.lmul' ℚ s) • v := fun s => by
      induction s with
      | zero => simp
      | add x y u w => rw [map_add, LinearMap.add_apply, u, w, map_add, map_add, add_smul]
      | tmul x y => rw [hφ, LinearMap.smul_apply, hv, Algebra.TensorProduct.lmul'_apply_tmul, map_mul, mul_smul]
    rw [k, h2, map_one, one_smul]
  · clear h1 h2
    induction t with
    | zero => simp
    | add x y u w => rw [map_add]; exact u.add_right w
    | tmul x y => exact (hB y).smul_right (ι x)
theorem a0_split {K C Z : Type} [Field K] [Field C] [Algebra K C] [AddCommGroup Z] [Module K Z] {w : ℕ} (F : C ⊗[K] (Fin w → K) →ₗ[C] C ⊗[K] Z) :
    F ∈ Submodule.span C ((fun k => k.baseChange C) '' {k : (Fin w → K) →ₗ[K] Z | ∀ (B : End K (Fin w → K)) (T : End K Z), F ∘ₗ B.baseChange C = T.baseChange C ∘ₗ F → k ∘ₗ B = T ∘ₗ k}) := by
  classical
  let c := Free.chooseBasis K C
  let e := equivFinsuppOfBasisLeft (N := Z) c
  let k := fun β => Finsupp.lapply β ∘ₗ e.toLinearMap ∘ₗ F.restrictScalars K ∘ₗ mk K C (Fin w → K) 1
  have hk : ∀ β x, k β x = e (F (1 ⊗ₜ x)) β := fun _ _ => rfl
  let s := Finset.univ.biUnion fun i => (e (F (1 ⊗ₜ Pi.basisFun K (Fin w) i))).support
  have : F = ∑ β ∈ s, c β • (k β).baseChange C := ((Pi.basisFun K (Fin w)).baseChange C).ext fun i => by
    rw [Basis.baseChange_apply, ← e.symm_apply_apply (F _), equivFinsuppOfBasisLeft_symm_apply, Finsupp.sum_of_support_subset (s := s) _ (fun β o => Finset.mem_biUnion.2 ⟨i, Finset.mem_univ i, o⟩) _ fun _ _ => tmul_zero _ _, LinearMap.sum_apply]
    refine Finset.sum_congr rfl fun β _ => ?_
    rw [LinearMap.smul_apply, LinearMap.baseChange_tmul, hk, smul_tmul', smul_eq_mul, mul_one]
  refine this ▸ Submodule.sum_mem _ fun β _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨k β, fun B T h => LinearMap.ext fun x => ?_, rfl⟩)
  rw [← this] at h
  have u : ∀ y, e (T.baseChange C y) β = T (e y β) := fun y => by
    induction y with
    | zero => simp
    | add x y u w => simp only [map_add, Finsupp.add_apply, u, w]
    | tmul x y => simp [e]
  exact (congrArg (e · β) (LinearMap.congr_fun h (1 ⊗ₜ x))).trans (u _)
theorem a0_q {l : ℕ} [Fact l.Prime] (c : RationalSubfieldOfPadics l) : ∃ q : ℚ, c = q := by
  obtain ⟨q, e⟩ := Subfield.bot_eq_of_charZero.le c.2
  exact ⟨q, Subtype.ext (e.symm.trans (eq_ratCast _ q))⟩
theorem a0_b {l : ℕ} [Fact l.Prime] (E : Subfield ℂ_[l]) [NumberField E] : ∃ b : Fin (finrank ℚ E) → E, LinearIndependent (RationalSubfieldOfPadics l) fun i => (b i).1 := by
  refine ⟨finBasis ℚ E, Fintype.linearIndependent_iff.2 fun c h i => ?_⟩
  choose q hq using fun i => a0_q (c i)
  rw [hq, Fintype.linearIndependent_iff.1 (finBasis ℚ E).linearIndependent q (Subtype.ext ?_) i, Rat.cast_zero]
  rw [ZeroMemClass.coe_zero, ← h, AddSubmonoidClass.coe_finsetSum]
  exact Finset.sum_congr rfl fun i _ => (hq i).symm ▸ map_ratCast_smul E.subtype ℚ (RationalSubfieldOfPadics l) (q i) _
theorem linearIndependent_of_map_eq {R M N ι : Type} [Ring R] [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N] (f : M →ₗ[R] N) {y : ι → M} {x : ι → N} (e : ∀ i, f (y i) = x i) (h : LinearIndependent R x) :
    LinearIndependent R y := .of_comp f ((funext e : f ∘ y = x).symm ▸ h)
theorem a0_fin {C V : Type} [Field C] [AddCommGroup V] [Module C V] {s : Set V} (h : finrank C (Submodule.span C s) = 4) : ∃ f : Fin 4 → V, (∀ i, f i ∈ s) ∧ LinearIndependent C f ∧
    ∀ R : Subfield C, (∀ y ∈ s, ∃ (n : ℕ) (q : Fin n → ℚ) (c : Fin n → R) (j : Fin n → Fin 4), y = ∑ i, (q i : C) • (c i).1 • f (j i)) → finrank R (Submodule.span R s) = 4 := by
  have := finite_of_finrank_eq_succ h
  obtain ⟨f, f1, -, f2⟩ := h ▸ Submodule.exists_fun_fin_finrank_span_eq C s
  refine ⟨f, f1, f2, fun R o => ?_⟩
  rw [show Submodule.span R s = Submodule.span R (Set.range f) from le_antisymm (Submodule.span_le.2 fun y m => ?_) (Submodule.span_mono (Set.range_subset_iff.2 f1)),
    finrank_span_eq_card (f2.restrict_scalars' R), Fintype.card_fin]
  obtain ⟨n, q, c, j, rfl⟩ := o y m
  exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ (q i : R) (Submodule.smul_mem _ (c i) (Submodule.subset_span ⟨_, rfl⟩))
section
variable {l : ℕ} [Fact l.Prime] {w : ℕ} {G Z : Type} [Group G] [AddCommGroup Z] [Module ℚ_[l] Z] (C : Cy l G Z) (g : G → End ℚ_[l] (Fin w → ℚ_[l])) {E : Subfield ℂ_[l]} (a : E →ₙ+* End ℚ_[l] (Fin w → ℚ_[l]))
  {U : Submodule ℚ_[l] (Fin w → ℚ_[l])} (L : Submodule (RationalSubfieldOfPadics l) (U →ₗ[ℚ_[l]] Z))
def latticeOnWholeSpace : Set ((Fin w → ℚ_[l]) →ₗ[ℚ_[l]] Z) := {k | ∃ h, ∃ j ∈ L, k = j ∘ₗ (a 1).codRestrict U h}
def equivariantMapsOnRange : Set ((Fin w → ℚ_[l]) →ₗ[ℚ_[l]] Z) := {k | k ∘ₗ a 1 = k ∧ ∀ σ ∈ C.H, k ∘ₗ g σ = C.t σ ∘ₗ k}
def a0r : ((Fin w → ℚ_[l]) →ₗ[ℚ_[l]] Z) →ₗ[ℚ_[l]] pl a →ₗ[ℂ_[l]] ℂ_[l] ⊗[ℚ_[l]] Z where
  toFun k := k.baseChange ℂ_[l] ∘ₗ (pl a).subtype
  map_add' k k' := by rw [LinearMap.baseChange_add, LinearMap.add_comp]
  map_smul' c k := by rw [LinearMap.baseChange_smul, LinearMap.smul_comp]; rfl
def actionOnProjectorRange (σ : G) : End ℚ_[l] (a 1).range := (a 1).rangeRestrict ∘ₗ g σ ∘ₗ (a 1).range.subtype
theorem a0_lp : lp a L = a0r a '' latticeOnWholeSpace a L := Set.ext fun _ => ⟨fun ⟨h, j, m, e⟩ => ⟨_, ⟨h, j, m, rfl⟩, e.symm⟩, fun ⟨_, ⟨h, j, m, e⟩, e'⟩ => ⟨h, j, m, e'.symm.trans (congrArg (a0r a) e)⟩⟩
theorem a0_l (e : E) (x) : a 1 (a e x) = a e x := by rw [← End.mul_apply, ← map_mul, one_mul]
theorem a0_r (e : E) (x) : a e (a 1 x) = a e x := by rw [← End.mul_apply, ← map_mul, mul_one]
theorem mem_plane_iff {v} : v ∈ pl a ↔ ∀ e, (a e).baseChange ℂ_[l] v = e.1 • v := by simp only [pl, Submodule.mem_iInf, End.mem_eigenspace_iff]
theorem a0_ae (k : (Fin w → ℚ_[l]) →ₗ[ℚ_[l]] Z) (e : E) : a0r a (k ∘ₗ a e) = e.1 • a0r a k := LinearMap.ext fun v => by
  change (k ∘ₗ a e).baseChange ℂ_[l] v.1 = e.1 • k.baseChange ℂ_[l] v.1
  rw [LinearMap.baseChange_comp, LinearMap.comp_apply, (mem_plane_iff a).1 v.2, map_smul]
variable {C g a L} (h : IsEndomorphismLatticeOnPart C g a L)
include h
theorem a0_g {σ} (m : σ ∈ C.H) (x) : a 1 (g σ x) = g σ x := by
  obtain ⟨u, -, c⟩ := h.2.2.2.1 σ (.inl m)
  rw [← End.mul_apply, ← (c 1).eq, u]
theorem a0_bij {σ} (m : σ ∈ C.H) : Bijective (actionOnProjectorRange g a σ) := by
  suffices i : Injective (actionOnProjectorRange g a σ) from ⟨i, LinearMap.injective_iff_surjective.1 i⟩
  refine (injective_iff_map_eq_zero _).2 fun ⟨_, x, rfl⟩ o => Subtype.ext ?_
  exact (a0_l a 1 x).symm.trans ((h.2.2.2.1 σ (.inl m)).2.1 ((a0_g h m _).symm.trans (congrArg Subtype.val o)))
theorem a0_res {k} (m : k ∈ latticeOnWholeSpace a L) (e : E) : (k ∘ₗ a e) ∘ₗ U.subtype ∈ L := by
  obtain ⟨u, j, m, rfl⟩ := m
  obtain ⟨j', m', o⟩ := (h.2.2.2.2 j m).2.1 e
  convert m' using 1
  exact LinearMap.ext fun v => (o v ⟨_, u _⟩ (a0_l a e _)).symm
theorem comp_mem_latticeOnWholeSpace {k} (m : k ∈ latticeOnWholeSpace a L) (e : E) : k ∘ₗ a e ∈ latticeOnWholeSpace a L := ⟨m.1, _, a0_res h m e, LinearMap.ext fun x => congrArg k (a0_r a e x).symm⟩
theorem mem_equivariantMapsOnRange_of_mem_lattice {k} (m : k ∈ latticeOnWholeSpace a L) : k ∈ equivariantMapsOnRange C g a := by
  obtain ⟨u, j, m, rfl⟩ := m
  refine ⟨LinearMap.ext fun x => congrArg j (Subtype.ext (a0_l a 1 x)), fun σ s => LinearMap.ext fun x => (h.2.2.2.2 j m).2.2.1 σ s _ _ (a0_l a 1 x) ?_⟩
  exact (LinearMap.congr_fun ((h.2.2.2.1 σ (.inl s)).2.2 1).eq x).symm
theorem a0_id {n} (x : Fin n → _) (m : ∀ i, x i ∈ latticeOnWholeSpace a L) (i : LinearIndependent (RationalSubfieldOfPadics l) x) : LinearIndependent ℚ_[l] x := by
  refine linearIndependent_of_map_eq (LinearMap.lcomp ℚ_[l] Z U.subtype) (fun _ => rfl) (h.2.1 n (fun i => x i ∘ₗ U.subtype) (fun i => ?_)
    (linearIndependent_of_map_eq ((LinearMap.lcomp ℚ_[l] Z ((a 1).codRestrict U fun y => h.2.2.1 ⟨y, rfl⟩)).restrictScalars (RationalSubfieldOfPadics l)) (fun i => (mem_equivariantMapsOnRange_of_mem_lattice h (m i)).1) i))
  simpa only [(mem_equivariantMapsOnRange_of_mem_lattice h (m i)).1] using a0_res h (m i) 1
theorem a0_M {n} (x : Fin n → _) (m : ∀ i, x i ∈ equivariantMapsOnRange C g a) (i : LinearIndependent ℚ_[l] x) :
    (∀ i, x i ∘ₗ (a 1).range.subtype ∈ C.EquivariantMaps₂ (actionOnProjectorRange g a)) ∧ LinearIndependent ℚ_[l] fun i => x i ∘ₗ (a 1).range.subtype :=
  ⟨fun i σ s => LinearMap.ext fun v => (congrArg (x i) (a0_g h s v.1)).trans (LinearMap.congr_fun ((m i).2 σ s) v.1),
    linearIndependent_of_map_eq (LinearMap.lcomp ℚ_[l] Z (a 1).rangeRestrict) (fun i => (m i).1) i⟩
theorem a0_bd {x : Fin (2 * finrank ℚ_[l] (a 1).range + 1) → _} (m : ∀ i, x i ∈ equivariantMapsOnRange C g a) : ¬ LinearIndependent ℚ_[l] x := fun i =>
  (C.rb _ (actionOnProjectorRange g a) _ _ (fun σ s => ⟨a0_bij h s, fun j => (a0_M h x m i).1 j σ s⟩) (a0_M h x m i).2).not_gt (Nat.lt_succ_self _)
theorem a0_to {F} (m : F ∈ Submodule.span ℂ_[l] (lp a L)) {σ} (s : σ ∈ C.H) (A) (hA : ActsOnPlaneAs a (g σ) A) : F ∘ₗ A = (C.t σ).baseChange ℂ_[l] ∘ₗ F := by
  induction m using Submodule.span_induction with
  | mem z m =>
    obtain ⟨y, o, rfl⟩ := (a0_lp a L).subset m
    refine LinearMap.ext fun v => (congrArg (y.baseChange ℂ_[l]) (hA v)).trans ?_
    rw [← LinearMap.comp_apply, ← LinearMap.baseChange_comp, (mem_equivariantMapsOnRange_of_mem_lattice h o).2 σ s, LinearMap.baseChange_comp]
    rfl
  | zero => rw [LinearMap.zero_comp, LinearMap.comp_zero]
  | add _ _ _ _ u v => rw [LinearMap.add_comp, LinearMap.comp_add, u, v]
  | smul c _ _ u => rw [LinearMap.smul_comp, LinearMap.comp_smul, u]
theorem a0_back (F : pl a →ₗ[ℂ_[l]] ℂ_[l] ⊗[ℚ_[l]] Z) (hF : ∀ σ ∈ C.H, ∀ A, ActsOnPlaneAs a (g σ) A → F ∘ₗ A = (C.t σ).baseChange ℂ_[l] ∘ₗ F) : F ∈ Submodule.span ℂ_[l] (a0r a '' equivariantMapsOnRange C g a) := by
  have := h.1.1
  obtain ⟨π, p1, p2, p3⟩ := a0_proj E.subtype (AddMonoidHom.mk' (fun e => (a e).baseChange ℂ_[l]) fun _ _ => by rw [map_add, LinearMap.baseChange_add])
    fun y z => (congrArg (LinearMap.baseChange ℂ_[l]) (map_mul a y z)).trans (LinearMap.baseChange_mul _ _)
  have pm : ∀ v, π v ∈ pl a := fun v => (mem_plane_iff a).2 fun e => LinearMap.congr_fun (p1 e) v
  have pc : ∀ B, (∀ e, Commute B (a e)) → ∀ e, Commute (B.baseChange ℂ_[l]) ((a e).baseChange ℂ_[l]) := fun B c e =>
    (LinearMap.baseChange_mul _ _).symm.trans ((congrArg (LinearMap.baseChange ℂ_[l]) (c e).eq).trans (LinearMap.baseChange_mul _ _))
  have e : F = LinearMap.lcomp ℂ_[l] _ (pl a).subtype (F ∘ₗ π.codRestrict _ pm) := LinearMap.ext fun v => congrArg F (Subtype.ext (p2 _ ((mem_plane_iff a).1 v.2)).symm)
  rw [e]
  refine Submodule.mem_comap.1 (Submodule.span_le.2 ?_ (a0_split (F ∘ₗ π.codRestrict _ pm)))
  rintro _ ⟨y, m, rfl⟩
  refine Submodule.subset_span ⟨y, ⟨m (a 1) .id (LinearMap.ext fun v => ?_), fun σ s => m _ _ (LinearMap.ext fun v => ?_)⟩, rfl⟩
  · rw [LinearMap.baseChange_id]
    have c := (p3 _ (pc _ fun e => (Commute.one_left e).map a)).eq
    refine congrArg F (Subtype.ext ((LinearMap.congr_fun c v).symm.trans ?_))
    exact ((mem_plane_iff a).1 (pm v) 1).trans (one_smul _ _)
  · have c := pc _ (h.2.2.2.1 σ (.inl s)).2.2
    have u := hF σ s (((g σ).baseChange ℂ_[l]).restrict fun v o => (mem_plane_iff a).2 fun e => by
      rw [← End.mul_apply, ← (c e).eq, End.mul_apply, (mem_plane_iff a).1 o, map_smul]) fun _ => rfl
    exact (congrArg F (Subtype.ext (LinearMap.congr_fun (p3 _ c).eq v).symm)).trans (LinearMap.congr_fun u ⟨_, pm v⟩)
theorem a0_fam {f : Fin 4 → _} (f1 : ∀ i, f i ∈ lp a L) (f2 : LinearIndependent ℂ_[l] f) : ∃ (x : Fin (2 * finrank ℚ_[l] (a 1).range) → _) (b : _ → E) (j : _ → Fin 4),
    (∀ i, x i ∈ latticeOnWholeSpace a L) ∧ (∀ i, a0r a (x i) = (b i).1 • f (j i)) ∧ LinearIndependent (RationalSubfieldOfPadics l) x := by
  have := h.1.1
  choose k k1 k2 using fun i => (a0_lp a L).subset (f1 i)
  obtain ⟨b, hb⟩ := a0_b E
  let ε := (Fintype.equivFinOfCardEq (α := Fin (finrank ℚ E) × Fin 4) (n := 2 * finrank ℚ_[l] (a 1).range)
    (by rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, h.1.2]; ring)).symm
  have xr : ∀ i, a0r a (k (ε i).2 ∘ₗ a (b (ε i).1)) = (b (ε i).1).1 • f (ε i).2 := fun i => by rw [a0_ae, k2]
  exact ⟨_, _, _, fun i => comp_mem_latticeOnWholeSpace h (k1 _) _, xr, linearIndependent_of_map_eq ((a0r a).restrictScalars (RationalSubfieldOfPadics l)) xr ((linearIndependent_smul hb f2).comp ε ε.injective)⟩
end
theorem a0_holds : A0 := fun l _ w G Z _ _ _ C g E a U L h fs => by
  obtain ⟨f, f1, f2, f3⟩ := a0_fin fs.1
  obtain ⟨x, b, j, xS, xr, xq⟩ := a0_fam h f1 f2
  have xD := fun i => mem_equivariantMapsOnRange_of_mem_lattice h (xS i)
  have xk := a0_id h x xS xq
  refine ⟨⟨actionOnProjectorRange g a, ⟨fun σ => a0_bij h, _, a0_M h x xD xk⟩, fun σ s v => a0_g h s _⟩, fun R hR => f3 R fun z m => ?_, fun F => ⟨fun m σ s => a0_to h m s, fun hF => Submodule.span_le.2 ?_ (a0_back h F hF)⟩⟩
  · obtain ⟨y, o, rfl⟩ := (a0_lp a L).subset m
    have hS : ∀ i, Fin.cons (α := fun _ => _) y x i ∈ latticeOnWholeSpace a L := Fin.cons o xS
    obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun _).1 (of_not_not fun n => a0_bd h (fun i => mem_equivariantMapsOnRange_of_mem_lattice h (hS i)) (a0_id h _ hS (xq.finCons n)))
    choose q e using fun i => a0_q (c i)
    refine ⟨_, q, fun i => ⟨_, hR (b i).2⟩, j, (map_sum (a0r a) _ _).trans (Finset.sum_congr rfl fun i _ => ?_)⟩
    rw [e, ← xr]
    exact map_ratCast_smul (a0r a) (RationalSubfieldOfPadics l) ℂ_[l] _ _
  · rintro _ ⟨y, yD, rfl⟩
    obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun _).1 (of_not_not fun n => a0_bd h (Fin.cons yD xD) (xk.finCons n))
    rw [map_sum]
    refine Submodule.sum_mem _ fun i _ => ?_
    rw [map_smul]
    exact Submodule.smul_of_tower_mem _ _ (Submodule.subset_span ((a0_lp a L).superset ⟨_, xS i, rfl⟩))
end ProPGrothendieck.FourPuncturedLine.A
