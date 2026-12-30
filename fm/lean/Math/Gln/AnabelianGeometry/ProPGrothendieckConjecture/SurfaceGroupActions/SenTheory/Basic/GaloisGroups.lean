import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.TraceOneStatements

noncomputable section
namespace ProPGrothendieck.SenTheoryCharts
open NormedSpace IntermediateField Polynomial AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal Filter
open scoped Pointwise

theorem mem_fixingSubgroup_adjoin_iff {F E : Type} [Field F] [Field E] [Algebra F E] (S : Set E) (s : E ≃ₐ[F] E) :
    s ∈ (adjoin F S).fixingSubgroup ↔ ∀ x ∈ S, s x = x := by
  rw [IntermediateField.mem_fixingSubgroup_iff]
  refine ⟨fun h x hx => h x (subset_adjoin F S hx), fun h => ?_⟩
  have : adjoin F S ≤ fixedField (Subgroup.zpowers s) := by
    rw [adjoin_le_iff]
    intro x hx
    have : Subgroup.zpowers s ≤ MulAction.stabilizer _ x := by
      rw [Subgroup.zpowers_le]; exact h x hx
    exact fun g => this g.2
  exact fun x hx => this hx ⟨s, Subgroup.mem_zpowers s⟩

theorem isTorsionFree_of_field_algebra (F E : Type) [Field F] [Field E] [Algebra F E] : Module.IsTorsionFree F E := inferInstance

theorem isGalois_of_isAlgClosed_charZero (F E : Type) [Field F] [Field E] [Algebra F E] [CharZero F] [IsAlgClosed E] [Algebra.IsAlgebraic F E] : IsGalois F E := by
  have : IsAlgClosure F E := ⟨inferInstance, inferInstance⟩
  infer_instance

variable {p : ℕ} [Fact p.Prime] {X : ClosedCurveField p}

theorem charZero_ambientField : CharZero X.Ω := charZero_of_injective_algebraMap (algebraMap ℚ_[p] _).injective

instance instIsTorsionFreeIntermediateField (F : IntermediateField ℚ_[p] X.Ω) : Module.IsTorsionFree F X.Ω := isTorsionFree_of_field_algebra F X.Ω

theorem mem_pointwiseFixer_iff {S : Set X.Ω} {s : X.Au} : s ∈ X.PointwiseFixingSubgroup S ↔ ∀ x ∈ S, s x = x :=
  _root_.mem_fixingSubgroup_iff _

theorem pointwiseFixer_antitone {S T : Set X.Ω} (h : S ⊆ T) : X.PointwiseFixingSubgroup T ≤ X.PointwiseFixingSubgroup S :=
  fun _ hs => mem_pointwiseFixer_iff.2 fun x hx => mem_pointwiseFixer_iff.1 hs x (h hx)

theorem Fx_union_eq_inf (S T : Set X.Ω) : X.PointwiseFixingSubgroup (S ∪ T) = X.PointwiseFixingSubgroup S ⊓ X.PointwiseFixingSubgroup T := by
  ext s; simp only [Subgroup.mem_inf, mem_pointwiseFixer_iff, Set.mem_union, or_imp, forall_and]

theorem mem_Fx_singleton_iff {t : X.Ω} {s : X.Au} : s ∈ X.PointwiseFixingSubgroup {t} ↔ s t = t := by simp [mem_pointwiseFixer_iff]

theorem Fx_insert_eq_inf (t : X.Ω) (T : Set X.Ω) : X.PointwiseFixingSubgroup (insert t T) = X.PointwiseFixingSubgroup {t} ⊓ X.PointwiseFixingSubgroup T := by
  rw [Set.insert_eq, Fx_union_eq_inf]

theorem mem_Fx_insert_iff {t : X.Ω} {T : Set X.Ω} {s : X.Au} : s ∈ X.PointwiseFixingSubgroup (insert t T) ↔ s t = t ∧ s ∈ X.PointwiseFixingSubgroup T := by
  rw [Fx_insert_eq_inf, Subgroup.mem_inf, mem_Fx_singleton_iff]

theorem Fx_iUnion_eq_iInf {ι : Sort*} (A : ι → Set X.Ω) : X.PointwiseFixingSubgroup (⋃ i, A i) = ⨅ i, X.PointwiseFixingSubgroup (A i) := by
  ext s; simp only [Subgroup.mem_iInf, mem_pointwiseFixer_iff, Set.mem_iUnion]
  exact ⟨fun h i x hx => h x ⟨i, hx⟩, fun h x ⟨i, hx⟩ => h i x hx⟩

theorem Fx_intermediateField_eq_fixingSubgroup (F : IntermediateField ℚ_[p] X.Ω) : X.PointwiseFixingSubgroup F = F.fixingSubgroup := rfl

theorem Fx_adjoin_eq (S : Set X.Ω) : X.PointwiseFixingSubgroup (adjoin ℚ_[p] S) = X.PointwiseFixingSubgroup S := by
  ext s; rw [Fx_intermediateField_eq_fixingSubgroup, mem_fixingSubgroup_adjoin_iff, mem_pointwiseFixer_iff]

theorem apply_eq_self_of_mem_Fx_of_mem_adjoin {S : Set X.Ω} {s : X.Au} (hs : s ∈ X.PointwiseFixingSubgroup S) {f : X.Ω} (hf : f ∈ adjoin ℚ_[p] S) : s f = f :=
  mem_pointwiseFixer_iff.1 (Fx_adjoin_eq S ▸ hs) f hf

theorem mem_Fx_Cs_iff {s : X.Au} : s ∈ X.PointwiseFixingSubgroup X.ConstantField₃ ↔ ∀ a, s (X.c a) = X.c a := by simp [mem_pointwiseFixer_iff, ClosedCurveField.ConstantField₃]

theorem mem_adjoin_Qb_iff_mem_adjoin_union_Cs (S : Set X.Ω) (f : X.Ω) : f ∈ adjoin (Qb p) S ↔ f ∈ adjoin ℚ_[p] (S ∪ X.ConstantField₃) := by
  constructor
  · intro hf
    induction hf using adjoin_induction with
    | mem x hx => exact subset_adjoin _ _ (Or.inl hx)
    | algebraMap x => exact subset_adjoin _ _ (Or.inr ⟨x, rfl⟩)
    | add x y _ _ h1 h2 => exact add_mem h1 h2
    | inv x _ h => exact inv_mem h
    | mul x y _ _ h1 h2 => exact mul_mem h1 h2
  · have : adjoin ℚ_[p] (S ∪ X.ConstantField₃) ≤ (adjoin (Qb p) S).restrictScalars ℚ_[p] := by
      rw [adjoin_le_iff]
      rintro x (hx | ⟨a, rfl⟩)
      exacts [subset_adjoin (Qb p) S hx, (adjoin (Qb p) S).algebraMap_mem a]
    exact fun h => this h

theorem Fx_adjoin_Qb_eq_Fx_union_Cs (S : Set X.Ω) : X.PointwiseFixingSubgroup (adjoin (Qb p) S) = X.PointwiseFixingSubgroup (S ∪ X.ConstantField₃) := by
  rw [← Fx_adjoin_eq (S ∪ X.ConstantField₃)]; congr 1; exact Set.ext (mem_adjoin_Qb_iff_mem_adjoin_union_Cs S)

def galEquivFixingSubgroup (F : IntermediateField ℚ_[p] X.Ω) : (X.Ω ≃ₐ[F] X.Ω) ≃* X.PointwiseFixingSubgroup F := (fixingSubgroupEquiv F).symm

@[simp] theorem galEquivFixingSubgroup_apply (F : IntermediateField ℚ_[p] X.Ω) (s : X.Ω ≃ₐ[F] X.Ω) (x : X.Ω) : (galEquivFixingSubgroup F s).1 x = s x := rfl
@[simp] theorem galEquivFixingSubgroup_symm_apply (F : IntermediateField ℚ_[p] X.Ω) (s : X.PointwiseFixingSubgroup F) (x : X.Ω) : (galEquivFixingSubgroup F).symm s x = s.1 x := rfl
theorem galEquivFixingSubgroup_coe (F : IntermediateField ℚ_[p] X.Ω) (s : X.Ω ≃ₐ[F] X.Ω) : (galEquivFixingSubgroup F s).1 = s.restrictScalars ℚ_[p] := rfl

theorem c_res_apply (s : X.Au) (a : Qb p) : X.c (X.res s a) = s (X.c a) :=
  AlgEquiv.restrictNormal_commutes s (Qb p) a

theorem c_injective₂ : Function.Injective X.c := X.c.injective

theorem res_eq_one_iff_mem_Fx_Cs {s : X.Au} : X.res s = 1 ↔ s ∈ X.PointwiseFixingSubgroup X.ConstantField₃ := by
  rw [mem_Fx_Cs_iff, AlgEquiv.ext_iff]
  exact forall_congr' fun a => by rw [← c_res_apply, c_injective₂.eq_iff]; rfl

theorem apply_c_zeta_eq_pow_chi (s : X.Au) (m : ℕ) : s (X.c (X.ζ m)) = X.c (X.ζ m) ^ (PadicInt.toZModPow m (X.χ s : ℤ_[p])).val := by
  rw [← c_res_apply, ← map_pow]; exact congrArg _ (padicCyclotomicChar_bar m _ (X.ep m).1.pow_eq_one _)

theorem apply_c_zeta_eq_self_iff {s : X.Au} {m : ℕ} : s (X.c (X.ζ m)) = X.c (X.ζ m) ↔ PadicInt.toZModPow m (X.χ s : ℤ_[p]) = 1 := by
  have h1 := apply_c_zeta_eq_pow_chi (1 : X.Au) m
  rw [map_one, Units.val_one, map_one, AlgEquiv.one_apply] at h1
  have : NeZero (p ^ m) := ⟨pow_ne_zero _ (Fact.out : p.Prime).ne_zero⟩
  refine ⟨fun h => ?_, fun h => by rw [apply_c_zeta_eq_pow_chi, h, ← h1]⟩
  rw [apply_c_zeta_eq_pow_chi] at h
  exact ZMod.val_injective _ (((X.ep m).1.map_of_injective c_injective₂).pow_inj (ZMod.val_lt _) (ZMod.val_lt _) (h.trans h1))

theorem chi_eq_one_iff_fixes_zeta {s : X.Au} : X.χ s = 1 ↔ ∀ m, s (X.c (X.ζ m)) = X.c (X.ζ m) := by
  simp only [apply_c_zeta_eq_self_iff]
  refine ⟨fun h m => by simp [h], fun h => Units.ext (PadicInt.ext_of_toZModPow.1 fun m => by simp [h m])⟩

theorem chi_eq_one_of_mem_Fx_Cs {s : X.Au} (h : s ∈ X.PointwiseFixingSubgroup X.ConstantField₃) : X.χ s = 1 := chi_eq_one_iff_fixes_zeta.2 fun _ => mem_Fx_Cs_iff.1 h _

section
variable (ev : PlaceValuesAndConjugacy) (hp : p ≠ 2) {t : X.Ω} (ht : Transcendental (Qb p) t)
include ev hp ht

theorem isAlgebraic_intermediateField_of_mem {F : IntermediateField ℚ_[p] X.Ω} (h : t ∈ F) : Algebra.IsAlgebraic F X.Ω := by
  have h0 := ((ev p X hp).2 t ht).1
  have hle : ℚ_[p]⟮t⟯ ≤ F := adjoin_simple_le_iff.2 h
  let : Algebra ℚ_[p]⟮t⟯ F := (inclusion hle).toAlgebra
  have : IsScalarTower ℚ_[p]⟮t⟯ F X.Ω := IsScalarTower.of_algebraMap_eq fun _ => rfl
  exact Algebra.IsAlgebraic.tower_top (K := ℚ_[p]⟮t⟯) F

theorem isAlgClosure_intermediateField_of_mem {F : IntermediateField ℚ_[p] X.Ω} (h : t ∈ F) : IsAlgClosure F X.Ω :=
  ⟨inferInstance, isAlgebraic_intermediateField_of_mem ev hp ht h⟩

theorem isGalois_intermediateField_of_mem {F : IntermediateField ℚ_[p] X.Ω} (h : t ∈ F) : IsGalois F X.Ω := by
  have := isAlgebraic_intermediateField_of_mem ev hp ht h
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap ℚ_[p] _).injective
  exact isGalois_of_isAlgClosed_charZero F X.Ω

theorem forall_Fx_apply_eq_iff_mem_field {F : IntermediateField ℚ_[p] X.Ω} (h : t ∈ F) (f : X.Ω) : (∀ s ∈ X.PointwiseFixingSubgroup F, s f = f) ↔ f ∈ F := by
  refine ⟨fun H => ?_, fun hf s hs => mem_pointwiseFixer_iff.1 hs f hf⟩
  have := isGalois_intermediateField_of_mem ev hp ht h
  obtain ⟨y, rfl⟩ := (InfiniteGalois.mem_range_algebraMap_iff_fixed (k := F) f).2 fun s => H _ (galEquivFixingSubgroup F s).2
  exact y.2

theorem forall_Fx_apply_eq_iff_mem_adjoin {S : Set X.Ω} (h : t ∈ S) (f : X.Ω) : (∀ s ∈ X.PointwiseFixingSubgroup S, s f = f) ↔ f ∈ adjoin ℚ_[p] S := by
  rw [← Fx_adjoin_eq, forall_Fx_apply_eq_iff_mem_field ev hp ht (subset_adjoin _ _ h)]

theorem finite_orbit_Fx_singleton (f : X.Ω) : {g | ∃ s ∈ X.PointwiseFixingSubgroup {t}, s f = g}.Finite := by
  have h := mem_adjoin_simple_self ℚ_[p] t
  have := isAlgebraic_intermediateField_of_mem ev hp ht h
  refine ((minpoly ℚ_[p]⟮t⟯ f).rootSet_finite X.Ω).subset ?_
  rintro _ ⟨s, hs, rfl⟩
  rw [← Fx_adjoin_eq] at hs
  rw [mem_rootSet_of_ne (minpoly.ne_zero (Algebra.IsIntegral.isIntegral f))]
  have := aeval_algHom_apply ((galEquivFixingSubgroup _).symm ⟨s, hs⟩) f (minpoly ℚ_[p]⟮t⟯ f)
  rw [minpoly.aeval, map_zero] at this
  exact this

theorem exists_finite_superset_stable_Fx_singleton {S : Set X.Ω} (hS : S.Finite) : ∃ T ⊇ S, T.Finite ∧ (∀ s ∈ X.PointwiseFixingSubgroup {t}, ∀ x ∈ T, s x ∈ T) ∧ ∀ y ∈ T, ∃ s ∈ X.PointwiseFixingSubgroup {t}, ∃ x ∈ S, s x = y := by
  refine ⟨⋃ x ∈ S, {g | ∃ s ∈ X.PointwiseFixingSubgroup {t}, s x = g}, fun x hx => Set.mem_biUnion hx ⟨1, one_mem _, rfl⟩,
    hS.biUnion fun x _ => finite_orbit_Fx_singleton ev hp ht x, fun s hs y hy => ?_, fun y hy => ?_⟩ <;>
  obtain ⟨x, hx, u, hu, rfl⟩ := Set.mem_iUnion₂.1 hy
  exacts [Set.mem_biUnion hx ⟨s * u, mul_mem hs hu, rfl⟩, ⟨u, hu, x, hx, rfl⟩]

theorem finiteIndex_Fx_subgroupOf {J : Subgroup X.Au} (hJ : J ≤ X.PointwiseFixingSubgroup {t}) {S : Set X.Ω} (hS : S.Finite) : ((X.PointwiseFixingSubgroup S).subgroupOf J).FiniteIndex := by
  have : (X.PointwiseFixingSubgroup S).subgroupOf J = ⨅ x : S, MulAction.stabilizer J x.1 := by
    ext s; simp only [Subgroup.mem_subgroupOf, mem_pointwiseFixer_iff, Subgroup.mem_iInf, Subtype.forall]; rfl
  rw [this]
  have := hS.to_subtype
  refine Subgroup.finiteIndex_iInf fun x => ?_
  have : Finite (MulAction.orbit J x.1) := ((finite_orbit_Fx_singleton ev hp ht x.1).subset (by rintro _ ⟨s, rfl⟩; exact ⟨s, hJ s.2, rfl⟩)).to_subtype
  have := Finite.of_equiv _ (MulAction.orbitEquivQuotientStabilizer J x.1)
  exact Subgroup.finiteIndex_of_finite_quotient
end

theorem conj_mem_Fx_of_apply_mem_adjoin {J : Subgroup X.Au} {S : Set X.Ω} (h : ∀ s ∈ J, ∀ x ∈ S, s x ∈ adjoin ℚ_[p] S) {g s : X.Au} (hg : g ∈ J) (hs : s ∈ X.PointwiseFixingSubgroup S) :
    g * s * g⁻¹ ∈ X.PointwiseFixingSubgroup S := mem_pointwiseFixer_iff.2 fun x hx => by
  rw [AlgEquiv.mul_apply, AlgEquiv.mul_apply, apply_eq_self_of_mem_Fx_of_mem_adjoin hs (h _ (inv_mem hg) x hx), ← AlgEquiv.mul_apply, mul_inv_cancel, AlgEquiv.one_apply]

theorem normal_Fx_subgroupOf_of_apply_mem_adjoin {J : Subgroup X.Au} {S : Set X.Ω} (h : ∀ s ∈ J, ∀ x ∈ S, s x ∈ adjoin ℚ_[p] S) : ((X.PointwiseFixingSubgroup S).subgroupOf J).Normal :=
  ⟨fun _ hs g => conj_mem_Fx_of_apply_mem_adjoin h g.2 hs⟩

variable (c : AnnulusChart X)

theorem conj_mem_Fx_of_St {S : Set X.Ω} (h : c.IsFiniteStableSet S) {g s : X.Au} (hg : g ∈ c.G) (hs : s ∈ X.PointwiseFixingSubgroup S) : g * s * g⁻¹ ∈ X.PointwiseFixingSubgroup S :=
  conj_mem_Fx_of_apply_mem_adjoin (fun s hs x hx => subset_adjoin _ _ (h.2 s hs x hx)) hg hs

theorem normal_Fx_subgroupOf_of_St {S : Set X.Ω} (h : c.IsFiniteStableSet S) {J : Subgroup X.Au} (hJ : J ≤ c.G) : ((X.PointwiseFixingSubgroup S).subgroupOf J).Normal :=
  ⟨fun _ hs g => conj_mem_Fx_of_St c h (hJ g.2) hs⟩

theorem mem_H_iff_fixes_tau_and_chi_eq_one {s : X.Au} : s ∈ c.H ↔ (∀ m, s (c.τ m) = c.τ m) ∧ X.χ s = 1 := by
  simp [AnnulusChart.H, Fx_union_eq_inf, mem_pointwiseFixer_iff, chi_eq_one_iff_fixes_zeta]

theorem mem_Hg_iff_fixes_tau_and_mem_Fx_Cs {s : X.Au} : s ∈ c.GeometricTowerGroup ↔ (∀ m, s (c.τ m) = c.τ m) ∧ s ∈ X.PointwiseFixingSubgroup X.ConstantField₃ := by
  rw [AnnulusChart.GeometricTowerGroup, Fx_union_eq_inf, Subgroup.mem_inf, mem_pointwiseFixer_iff, Set.forall_mem_range]

theorem tower_Hg_le_H : c.GeometricTowerGroup ≤ c.H := fun _ h => (mem_H_iff_fixes_tau_and_chi_eq_one c).2 ⟨((mem_Hg_iff_fixes_tau_and_mem_Fx_Cs c).1 h).1, chi_eq_one_of_mem_Fx_Cs ((mem_Hg_iff_fixes_tau_and_mem_Fx_Cs c).1 h).2⟩

theorem tower_H_le_G : c.H ≤ c.G := fun _ h => mem_Fx_singleton_iff.2 (((mem_H_iff_fixes_tau_and_chi_eq_one c).1 h).1 0)

theorem Hg_eq_H_inf_Fx_Cs : c.GeometricTowerGroup = c.H ⊓ X.PointwiseFixingSubgroup X.ConstantField₃ := by
  ext s; rw [Subgroup.mem_inf, mem_H_iff_fixes_tau_and_chi_eq_one, mem_Hg_iff_fixes_tau_and_mem_Fx_Cs]
  exact ⟨fun h => ⟨⟨h.1, chi_eq_one_of_mem_Fx_Cs h.2⟩, h.2⟩, fun h => ⟨h.1.1, h.2⟩⟩

theorem tau_add_pow_prime_pow (k m : ℕ) : c.τ (k + m) ^ p ^ m = c.τ k := by
  induction m with
  | zero => simp
  | succ m ih => rw [pow_succ', pow_mul, ← add_assoc, c.rt, ih]

theorem tau_pow_prime_pow_eq_tau_zero (m : ℕ) : c.τ m ^ p ^ m = c.τ 0 := by simpa using tau_add_pow_prime_pow c 0 m

theorem tau_transcendental_Qb (m : ℕ) : Transcendental (Qb p) (c.τ m) := fun h => c.tr (tau_pow_prime_pow_eq_tau_zero c m ▸ h.pow _)

theorem tower_tau_ne_zero (m : ℕ) : c.τ m ≠ 0 := fun h => tau_transcendental_Qb c m (h ▸ isAlgebraic_zero)

theorem exists_apply_tau_eq_zeta_pow_mul {s : X.Au} (hs : s ∈ c.G) (m : ℕ) : ∃ i < p ^ m, s (c.τ m) = X.c (X.ζ m) ^ i * c.τ m := by
  have : NeZero (p ^ m) := ⟨pow_ne_zero _ (Fact.out : p.Prime).ne_zero⟩
  have h : (s (c.τ m) / c.τ m) ^ p ^ m = 1 := by
    rw [div_pow, ← map_pow, tau_pow_prime_pow_eq_tau_zero, mem_Fx_singleton_iff.1 hs, div_self (tower_tau_ne_zero c 0)]
  obtain ⟨i, hi, e⟩ := ((X.ep m).1.map_of_injective c_injective₂).eq_pow_of_pow_eq_one h
  exact ⟨i, hi, by rw [e, div_mul_cancel₀ _ (tower_tau_ne_zero c m)]⟩

theorem conj_mem_H_of_mem_G {g s : X.Au} (hg : g ∈ c.G) (hs : s ∈ c.H) : g * s * g⁻¹ ∈ c.H := by
  refine conj_mem_Fx_of_apply_mem_adjoin (J := c.G) (fun u hu x hx => ?_) hg hs
  have hz : ∀ m, X.c (X.ζ m) ∈ adjoin ℚ_[p] (Set.range c.τ ∪ Set.range (X.c ∘ X.ζ)) := fun m => subset_adjoin _ _ (Or.inr ⟨m, rfl⟩)
  rcases hx with ⟨m, rfl⟩ | ⟨m, rfl⟩
  · obtain ⟨i, -, e⟩ := exists_apply_tau_eq_zeta_pow_mul c hu m
    exact e ▸ mul_mem (pow_mem (hz m) _) (subset_adjoin _ _ (Or.inl ⟨m, rfl⟩))
  · rw [Function.comp_apply, apply_c_zeta_eq_pow_chi]; exact pow_mem (hz m) _

theorem Fx_Cs_normal : (X.PointwiseFixingSubgroup X.ConstantField₃).Normal := by
  have : X.PointwiseFixingSubgroup X.ConstantField₃ = X.res.ker := by ext s; rw [MonoidHom.mem_ker, res_eq_one_iff_mem_Fx_Cs]
  rw [this]; infer_instance

theorem conj_mem_Hg_of_mem_G {g s : X.Au} (hg : g ∈ c.G) (hs : s ∈ c.GeometricTowerGroup) : g * s * g⁻¹ ∈ c.GeometricTowerGroup := by
  rw [Hg_eq_H_inf_Fx_Cs] at hs ⊢
  exact ⟨conj_mem_H_of_mem_G c hg hs.1, Fx_Cs_normal.conj_mem _ hs.2 _⟩

theorem normal_H_subgroupOf {J : Subgroup X.Au} (hJ : J ≤ c.G) : (c.H.subgroupOf J).Normal := ⟨fun _ hs g => conj_mem_H_of_mem_G c (hJ g.2) hs⟩

theorem normal_Hg_subgroupOf {J : Subgroup X.Au} (hJ : J ≤ c.G) : (c.GeometricTowerGroup.subgroupOf J).Normal := ⟨fun _ hs g => conj_mem_Hg_of_mem_G c (hJ g.2) hs⟩
end ProPGrothendieck.SenTheoryCharts
