import Gln.ArtinConjecture.AllFields.Assembly.Induction.FlagsLatticesDefs
import Gln.ArtinConjecture.AllFields.IwahoriLevel.Completions
import Gln.ArtinConjecture.AllFields.IwahoriLevel.IwahoriSubgroup
noncomputable section
open CategoryTheory MonoidalCategory NumberField IsLocalRing Topology
open scoped Classical
open AdelicSymplecticBasics (Pl Fv)
open ArithmeticGroupCohomology (GLa GLq rationalToAdelicGL₅ localToAdelicGL localComponentGL)
namespace ArtinAllFields.Top.InductionDescent₂
variable {K : Type} [Field K] [NumberField K] {N : ℕ} {v w : Pl K}

theorem cmp_loc (x : GL (Fin N) (Fv K v)) : localComponentGL v (localToAdelicGL v x) = x :=
  Units.ext (Matrix.ext fun _ _ => AutomorphicRepresentationsGL.ev_update_self _ _ _)

theorem cmp_loc_ne (h : w ≠ v) (x : GL (Fin N) (Fv K v)) : localComponentGL w (localToAdelicGL v x) = 1 :=
  Units.ext (Matrix.ext fun a b => (AutomorphicRepresentationsGL.ev_update_ne h _ _).trans (by simp [Matrix.one_apply, apply_ite (AutomorphicRepresentationsGL.ev w)]))

theorem gl_ext {g g' : GLa K N} (h : ∀ w, localComponentGL w g = localComponentGL w g') : g = g' :=
  Units.ext (Matrix.ext fun a b => AutomorphicRepresentationsGL.ext_ev fun w => congrArg (fun x : GL (Fin N) (Fv K w) => x.val a b) (h w))

theorem comm_loc {y : GLa K N} (hy : localComponentGL v y = 1) (h : GL (Fin N) (Fv K v)) : y * localToAdelicGL v h = localToAdelicGL v h * y := by
  refine gl_ext fun u => ?_
  rw [map_mul, map_mul]
  by_cases e : u = v
  · subst e; rw [hy, one_mul, mul_one]
  · rw [cmp_loc_ne e, one_mul, mul_one]

theorem continuous_cmp (v : Pl K) : Continuous (localComponentGL (ι := Fin N) v) := AutomorphicRepresentationsGL.Loc.continuous_localComponent₂ v

theorem mem_Kf {g : GLa K N} : g ∈ AutomorphicRepresentationsGL.Loc.Kf K (Fin N) ↔ ∀ v, localComponentGL v g ∈ Loc.maxCompact (Fin N) (Fv K v) :=
  AutomorphicRepresentationsGL.Loc.mem_Kf.trans (forall_congr' fun _ => SymplecticTransfer.mem_integralGLSubgroup.trans (Iff.trans
    ⟨fun h i j => ⟨h.1 i j, h.2 i j⟩, fun h => ⟨fun i j => (h i j).1, fun i j => (h i j).2⟩⟩ Loc.mem_maxCompact.symm))

theorem loc_mem_Kf {k : GL (Fin N) (Fv K v)} (h : k ∈ Loc.maxCompact _ _) : localToAdelicGL v k ∈ AutomorphicRepresentationsGL.Loc.Kf K (Fin N) := by
  refine mem_Kf.2 fun u => ?_
  by_cases e : u = v
  · subst e; rwa [cmp_loc]
  · rw [cmp_loc_ne e]; exact one_mem _

theorem isOpen_Kf : IsOpen (AutomorphicRepresentationsGL.Loc.Kf K (Fin N) : Set (GLa K N)) := by
  have : (AutomorphicRepresentationsGL.Loc.Kf K (Fin N) : Set (GLa K N)) = ⋂ i, ⋂ j, {g | g.val i j ∈ AutomorphicRepresentationsGL.IntegralFiniteAdeles₃ K} ∩ {g | g⁻¹.val i j ∈ AutomorphicRepresentationsGL.IntegralFiniteAdeles₃ K} := by
    ext g
    simp only [SetLike.mem_coe, AutomorphicRepresentationsGL.Loc.mem_Kf, SymplecticTransfer.mem_integralGLSubgroup, Set.mem_iInter]
    exact ⟨fun h i j => ⟨fun v => (h v).1 i j, fun v => (h v).2 i j⟩, fun h v => ⟨fun i j => (h i j).1 v, fun i j => (h i j).2 v⟩⟩
  rw [this]
  exact isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite fun j =>
    (AutomorphicRepresentationsGL.isOpen_integralFiniteAdeles₄.preimage (Units.continuous_val.matrix_elem i j)).inter
      (AutomorphicRepresentationsGL.isOpen_integralFiniteAdeles₄.preimage (Units.continuous_coe_inv.matrix_elem i j))

theorem totallyDisconnected : TotallyDisconnectedSpace (GLa K N) :=
  ⟨isTotallyDisconnected_of_image (f := fun (g : GLa K N) (v : Pl K) (i j : Fin N) => (localComponentGL v g).val i j)
    (continuous_pi fun v => continuous_pi fun i => continuous_pi fun j =>
      (Units.continuous_val.comp (continuous_cmp v)).matrix_elem i j).continuousOn
    (fun _ _ h => gl_ext fun v => Units.ext (congrFun h v)) (isTotallyDisconnected_of_totallyDisconnectedSpace _)⟩

theorem exists_small {W : Set (GLa K N)} (hW : W ∈ 𝓝 1) :
    ∃ J : Subgroup (GLa K N), IsOpen (J : Set (GLa K N)) ∧ IsCompact (J : Set (GLa K N)) ∧ (J : Set (GLa K N)) ⊆ W := by
  have := totallyDisconnected (K := K) (N := N)
  have : CompactSpace (AutomorphicRepresentationsGL.Loc.Kf K (Fin N)) := isCompact_iff_compactSpace.1 AutomorphicRepresentationsGL.Loc.Kf_compact
  obtain ⟨U, hU, h1, sub⟩ := loc_compact_Haus_tot_disc_of_zero_dim.mem_nhds_iff.1 hW
  obtain ⟨H, hH⟩ := IsTopologicalGroup.exist_openSubgroup_sub_clopen_nhds_of_one (G := AutomorphicRepresentationsGL.Loc.Kf K (Fin N))
    (IsClopen.preimage hU continuous_subtype_val) h1
  refine ⟨H.1.map (Subgroup.subtype _), isOpen_Kf.isOpenMap_subtype_val _ H.isOpen,
    H.isClosed.isCompact.image continuous_subtype_val, ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  exact sub (hH hx)

theorem locallyConstant_chr {Λ : Type} [CommRing Λ] [Finite Λ] (χ : (Fv K v)ˣ →* Λ) : IsLocallyConstant χ := by
  have n0 : Nat.card Λˣ ≠ 0 := Nat.card_pos.ne'
  have h := (hasStrictDerivAt_pow (Nat.card Λˣ) (1 : Fv K v)).map_nhds_eq (by simpa only [one_pow, mul_one] using Nat.cast_ne_zero.2 n0)
  rw [one_pow] at h
  have h1 : Set.range (fun x : Fv K v => x ^ Nat.card Λˣ) ∈ 𝓝 (1 : Fv K v) := h.ge Filter.range_mem_map
  refine (IsLocallyConstant.iff_eventually_eq _).2 fun x => ?_
  have c : Continuous fun y : (Fv K v)ˣ => (x⁻¹ * y).val := Units.continuous_val.comp (continuous_const_mul _)
  filter_upwards [c.tendsto' x 1 (by simp) h1]
  rintro y ⟨z, hz⟩
  have z0 : z ≠ 0 := ne_zero_pow n0 (ne_of_eq_of_ne hz (Units.ne_zero _))
  have e : y = x * Units.mk0 z z0 ^ Nat.card Λˣ := inv_mul_eq_iff_eq_mul.1 (Units.ext hz.symm)
  have : χ (Units.mk0 z z0) ^ Nat.card Λˣ = 1 := congrArg Units.val (pow_card_eq_one' (x := χ.toHomUnits (Units.mk0 z z0)))
  rw [e, map_mul, map_pow, this, mul_one]

theorem tri_mul_diag {F : Type} [CommRing F] {a b : Matrix (Fin N) (Fin N) F} (ha : ∀ i j, j < i → a i j = 0)
    (hb : ∀ i j, j < i → b i j = 0) (i : Fin N) : (a * b) i i = a i i * b i i := by
  refine Fintype.sum_eq_single i fun j hj => ?_
  rcases lt_or_gt_of_ne hj with h | h
  · simp [ha i j h]
  · simp [hb j i h]

variable {Λ : Type} {c : Chr K N Λ} {h h' : GLa K N} {t t' : ∀ v : Pl K, Fin N → (Fv K v)ˣ}

theorem isBorelAt_one_of_cmpGL_eq_one (off : ∀ v ∉ c.S, localComponentGL v h ∈ Loc.maxCompact _ _) (on : ∀ v ∈ c.S, localComponentGL v h = 1) : c.IsBorelAt h 1 :=
  ⟨off, fun v hv i j l => by rw [on v hv]; exact Matrix.one_apply_ne l.ne',
    fun v hv i => ⟨by rw [on v hv]; exact Matrix.one_apply_eq i, one_mem _⟩⟩

theorem isBorelAt_one_one : c.IsBorelAt 1 1 := isBorelAt_one_of_cmpGL_eq_one (fun v _ => by rw [map_one]; exact one_mem _) fun _ _ => map_one _

theorem isBorelAt_locGL_one (hv : v ∉ c.S) {k : GL (Fin N) (Fv K v)} (hk : k ∈ Loc.maxCompact _ _) : c.IsBorelAt (localToAdelicGL v k) 1 :=
  isBorelAt_one_of_cmpGL_eq_one (fun w _ => mem_Kf.1 (loc_mem_Kf hk) w) fun _ hw => cmp_loc_ne (ne_of_mem_of_not_mem hw hv) _

theorem isBorelAt_mul (H : c.IsBorelAt h t) (H' : c.IsBorelAt h' t') : c.IsBorelAt (h * h') (t * t') := by
  refine ⟨fun v hv => ?_, fun v hv i j l => ?_, fun v hv i => ⟨?_, mul_mem (H.diag v hv i).2 (H'.diag v hv i).2⟩⟩ <;> rw [map_mul]
  · exact mul_mem (H.off v hv) (H'.off v hv)
  · exact Matrix.BlockTriangular.mul (b := id) (fun i j => H.tri v hv i j) (fun i j => H'.tri v hv i j) l
  · rw [Units.val_mul, tri_mul_diag (H.tri v hv) (H'.tri v hv), (H.diag v hv i).1, (H'.diag v hv i).1]; rfl

theorem isBorelAt_inv (H : c.IsBorelAt h t) : c.IsBorelAt h⁻¹ t⁻¹ := by
  have tri (v) (hv : v ∈ c.S) (i j) (l : j < i) : (localComponentGL v h⁻¹).val i j = 0 := by
    have := (localComponentGL v h).invertible
    rw [map_inv, Matrix.coe_units_inv]
    exact Matrix.blockTriangular_inv_of_blockTriangular (b := id) (fun i j => H.tri v hv i j) l
  refine ⟨fun v hv => by rw [map_inv]; exact inv_mem (H.off v hv), tri, fun v hv i => ⟨?_, inv_mem (H.diag v hv i).2⟩⟩
  have := tri_mul_diag (tri v hv) (H.tri v hv) i
  rw [← Units.val_mul, ← map_mul, inv_mul_cancel, map_one, Units.val_one, Matrix.one_apply_eq, (H.diag v hv i).1] at this
  exact Units.eq_inv_of_mul_eq_one_right this.symm

theorem isBorelAt_exists_eq_mul_locGL (H : c.IsBorelAt h t) (hv : v ∉ c.S) :
    ∃ h', c.IsBorelAt h' t ∧ localComponentGL v h' = 1 ∧ ∃ k ∈ Loc.maxCompact (Fin N) (Fv K v), h = h' * localToAdelicGL v k :=
  ⟨h * (localToAdelicGL v (localComponentGL v h))⁻¹, by simpa only [inv_one, mul_one] using isBorelAt_mul H (isBorelAt_inv (isBorelAt_locGL_one hv (H.off v hv))),
    by rw [map_mul, map_inv, cmp_loc, mul_inv_cancel], _, H.off v hv, (inv_mul_cancel_right _ _).symm⟩

theorem right_inv [CommRing Λ] {M : Type} [AddCommGroup M] [Module Λ M] {f : GLa K N → M} (hf : f ∈ c.ind M) (hv : v ∉ c.S)
    {k : GL (Fin N) (Fv K v)} (hk : k ∈ Loc.maxCompact _ _) (g : GLa K N) : f (g * localToAdelicGL v k) = f g := by
  rw [← hf.2.1 _ _ (isBorelAt_locGL_one hv hk) g]
  simpa only [mul_one] using (hf.2.1 _ _ isBorelAt_one_one (g * localToAdelicGL v k)).symm
end ArtinAllFields.Top.InductionDescent₂
