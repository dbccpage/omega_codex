import Gln.AnabelianGeometry.CoveringTowers.Crowell.Trace

set_option autoImplicit false

noncomputable section

namespace MainClauses.AnabelianReciprocity.Tower.Crowell

open Matrix

variable {p : ℕ} [Fact p.Prime] {T T' : Type} [CommGroup T] [TopologicalSpace T] [CommGroup T']
  [TopologicalSpace T'] {K : Crowell p T} {K' : Crowell p T'} {R : Type*} [CommRing R]
  {φ : Iwasawa p T →+* R}

namespace Frame

variable {s : Iwasawa p T} (D : K.Frame s)

def matrix (f : K.module → K.module) : Matrix (Fin (K.rank - 2)) (Fin (K.rank - 2)) (Iwasawa p T) :=
  .of fun i k => D.toFree (f (D.ofFree (Pi.single k 1))) i

theorem toMatrix_eq (f : Module.End (Iwasawa p T) K.module) :
    LinearMap.toMatrix' (D.toFree ∘ₗ f ∘ₗ D.ofFree) = D.matrix f := rfl

theorem comp_toFree_ofFree (k : Fin (K.rank - 2)) :
    φ ∘ D.toFree (D.ofFree (Pi.single k 1)) = φ s • Pi.single k 1 := by
  ext i
  simp [D.toFree_ofFree, Pi.single_apply, apply_ite φ]

theorem exists_lift (hs : IsUnit (φ s)) {V : Type*} [AddCommGroup V] [Module R V] (g : K.module →ₛₗ[φ] V) :
    ∃ g' : (Fin (K.rank - 2) → R) →ₗ[R] V, ∀ v, g v = g' (φ ∘ D.toFree v) := by
  refine ⟨hs.unit⁻¹ • Fintype.linearCombination R fun k => g (D.ofFree (Pi.single k 1)), fun v => ?_⟩
  rw [LinearMap.smul_apply, eq_inv_smul_iff, Units.smul_isUnit, ← map_smulₛₗ, ← D.ofFree_toFree]
  conv_lhs => rw [pi_eq_sum_univ' (D.toFree v)]
  simp only [map_sum, map_smulₛₗ, Fintype.linearCombination_apply, Function.comp_apply, RingHom.id_apply]

end Frame

variable (K)

structure Fibre (φ : Iwasawa p T →+* R) where
  map : K.module →ₛₗ[φ] Fin (K.rank - 2) → R
  span_eq_top : Submodule.span R (Set.range map) = ⊤
  exists_isUnit : ∃ a ∈ Iwasawa.augmentationIdeal p T, IsUnit (φ a)

variable {K} in
theorem Fibre.matrix_ext (F : K.Fibre φ) {ι : Type*} {B B' : Matrix ι (Fin (K.rank - 2)) R}
    (h : ∀ v, B *ᵥ F.map v = B' *ᵥ F.map v) : B = B' :=
  toLin'.injective (LinearMap.ext_on_range F.span_eq_top h)

variable [IsLocalRing R]

theorem exists_frame_isUnit (h : ∃ a ∈ Iwasawa.augmentationIdeal p T, IsUnit (φ a)) :
    ∃ s, IsUnit (φ s) ∧ Nonempty (K.Frame s) := by
  obtain ⟨a, ha, hu⟩ := h
  simpa using K.exists_frame ((IsLocalRing.maximalIdeal R).comap φ) fun h => h ha hu

theorem nonempty_fibre (h : ∃ a ∈ Iwasawa.augmentationIdeal p T, IsUnit (φ a)) :
    Nonempty (K.Fibre φ) := by
  obtain ⟨s, hs, ⟨D⟩⟩ := K.exists_frame_isUnit h
  refine ⟨⟨⟨fun v => φ ∘ D.toFree v, fun _ _ => by ext; simp⟩, fun _ _ => by ext; simp⟩, ?_, h⟩
  refine (Submodule.eq_top_iff_forall_basis_mem (Pi.basisFun _ _)).2 fun k => ?_
  rw [← Submodule.smul_mem_iff_of_isUnit _ hs, Pi.basisFun_apply]
  exact Submodule.subset_span ⟨_, D.comp_toFree_ofFree k⟩

theorem nonempty_fibre_of_injective {L : Type*} [Field L] {φ : Iwasawa p T →+* L}
    (h : Function.Injective φ) : Nonempty (K.Fibre φ) :=
  K.nonempty_fibre ⟨_, K.param_mem ⟨3, K.four_le⟩,
    ((map_ne_zero_iff φ h).2 (K.prime_param _).ne_zero).isUnit⟩

theorem nonempty_fibre_eval {χ : T →* PadicAlgCl p} (hχ : IsOpen (χ.ker : Set T)) (h : χ ≠ 1) :
    Nonempty (K.Fibre (Iwasawa.eval p χ hχ).toRingHom) := by
  obtain ⟨x, hx⟩ := DFunLike.ne_iff.1 h
  exact K.nonempty_fibre ⟨_, Iwasawa.of_sub_one_mem x, by simpa [Iwasawa.eval_of, sub_eq_zero] using hx⟩

variable {K}

namespace Fibre

variable (F : K.Fibre φ)

theorem exists_frame : ∃ (s : Iwasawa p T) (D : K.Frame s) (P : GL (Fin (K.rank - 2)) R),
    IsUnit (φ s) ∧ ∀ v, F.map v = P.val *ᵥ (φ ∘ D.toFree v) := by
  obtain ⟨s, hs, ⟨D⟩⟩ := K.exists_frame_isUnit F.exists_isUnit
  obtain ⟨g, hg⟩ := D.exists_lift hs F.map
  obtain ⟨P, rfl⟩ := toLin'.surjective g
  have : LinearMap.range (toLin' P) = ⊤ := by
    rw [eq_top_iff, ← F.span_eq_top, Submodule.span_le]
    exact Set.range_subset_iff.2 fun v => ⟨_, (hg v).symm⟩
  exact ⟨s, D, (mulVec_surjective_iff_isUnit.1 (LinearMap.range_eq_top.1 this)).unit, hs, hg⟩

theorem exists_conj : ∃ (s : Iwasawa p T) (D : K.Frame s) (P : GL (Fin (K.rank - 2)) R), IsUnit (φ s) ∧
    ∀ (f : K.module → K.module) B, (∀ v, F.map (f v) = B *ᵥ F.map v) →
      φ s • B = P.val * (D.matrix f).map φ * P⁻¹.val := by
  obtain ⟨s, D, P, hs, hP⟩ := F.exists_frame
  refine ⟨s, D, P, hs, fun f B h => P.eq_mul_inv_iff_mul_eq.2 (ext_of_mulVec_single fun k => ?_)⟩
  have := h (D.ofFree (Pi.single k 1))
  rw [hP, hP, D.comp_toFree_ofFree, mulVec_smul, mulVec_smul] at this
  rw [← mulVec_mulVec, smul_mulVec, ← this, ← mulVec_mulVec, mulVec_single_one]
  rfl

theorem exists_lift {V : Type*} [AddCommGroup V] [Module R V] (g : K.module →ₛₗ[φ] V) :
    ∃ g' : (Fin (K.rank - 2) → R) →ₗ[R] V, ∀ v, g v = g' (F.map v) := by
  obtain ⟨s, D, P, hs, hP⟩ := F.exists_frame
  obtain ⟨g', hg⟩ := D.exists_lift hs g
  exact ⟨g' ∘ₗ toLin' P⁻¹.val, fun v => by simp [hg, hP]⟩

theorem injective (h : Function.Injective φ) : Function.Injective F.map := fun v w e => by
  have := K.isFree
  obtain ⟨s, D, P, hs, hP⟩ := F.exists_frame
  rw [hP, hP] at e
  apply smul_right_injective K.module (ne_zero_of_map hs.ne_zero)
  simpa only [D.ofFree_toFree] using congrArg D.ofFree (h.comp_left (mulVec_injective_of_isUnit P.isUnit e))

theorem exists_mulVec {ι : Type*} (g : K.module →ₛₗ[φ] ι → R) :
    ∃ B : Matrix ι (Fin (K.rank - 2)) R, ∀ v, g v = B *ᵥ F.map v :=
  toLin'.surjective.exists.1 (F.exists_lift g)

theorem exists_matrix {φ' : Iwasawa p T' →+* R} (F' : K'.Fibre φ') {j : T →ₜ* T'}
    {f : K.module → K'.module} (hf : IsSemilinear j f) (h : ∀ a, φ' (Iwasawa.map p j a) = φ a) :
    ∃ B : Matrix (Fin (K'.rank - 2)) (Fin (K.rank - 2)) R, ∀ v, F'.map (f v) = B *ᵥ F.map v :=
  F.exists_mulVec ⟨⟨fun v => F'.map (f v), by simp [hf.map_add]⟩, by simp [hf.map_smul, h]⟩

private theorem exists_ringHom :
    ∃ m : Module.End (Iwasawa p T) K.module →+* Matrix (Fin (K.rank - 2)) (Fin (K.rank - 2)) R,
      ∀ f v, F.map (f v) = m f *ᵥ F.map v := by
  choose m hm using fun f : Module.End (Iwasawa p T) K.module => F.exists_mulVec (F.map.comp f)
  refine ⟨.mk' ⟨⟨m, ?_⟩, fun f g => ?_⟩ fun f g => ?_, hm⟩ <;>
    exact F.matrix_ext fun v => by simp [← hm, add_mulVec, ← mulVec_mulVec]

def matrix : Module.End (Iwasawa p T) K.module →+* Matrix (Fin (K.rank - 2)) (Fin (K.rank - 2)) R :=
  F.exists_ringHom.choose

theorem map_apply (f : Module.End (Iwasawa p T) K.module) (v : K.module) :
    F.map (f v) = F.matrix f *ᵥ F.map v :=
  F.exists_ringHom.choose_spec f v

theorem matrix_smul (a : Iwasawa p T) (f : Module.End (Iwasawa p T) K.module) :
    F.matrix (a • f) = φ a • F.matrix f :=
  F.matrix_ext fun v => by simp [← F.map_apply, smul_mulVec]

theorem span_matrix : Submodule.span R (Set.range F.matrix) = ⊤ := by
  obtain ⟨s, D, P, hs, hP⟩ := F.exists_frame
  have key (N : Matrix _ _ (Iwasawa p T)) :
      P.val * N.map φ * P⁻¹.val ∈ Submodule.span R (Set.range F.matrix) := by
    rw [← Submodule.smul_mem_iff_of_isUnit _ hs]
    refine Submodule.subset_span ⟨D.ofFree ∘ₗ toLin' N ∘ₗ D.toFree, F.matrix_ext fun v => ?_⟩
    rw [← F.map_apply, hP, hP, smul_mulVec, mulVec_mulVec, P.inv_mul_cancel_right, ← mulVec_mulVec,
      ← mulVec_smul]
    congr 1
    ext i
    simp [D.toFree_ofFree, φ.map_mulVec]
  have (B : Matrix _ _ R) : P.val * B * P⁻¹.val ∈ Submodule.span R (Set.range F.matrix) := by
    induction B using Matrix.induction_on' with
    | h_zero => simp
    | h_add _ _ h h' => simpa only [mul_add, add_mul] using add_mem h h'
    | h_std_basis i k r =>
      have := Submodule.smul_mem _ r (key (single i k 1))
      rwa [← smul_mul_assoc, ← mul_smul_comm, map_single, smul_single, map_one, smul_eq_mul, mul_one] at this
  exact Submodule.eq_top_iff'.2 fun B => by simpa [mul_assoc] using this (P⁻¹.val * B * P.val)

theorem trace_matrix (f : Module.End (Iwasawa p T) K.module) : (F.matrix f).trace = φ (K.trace f) := by
  obtain ⟨s, D, P, hs, hP⟩ := F.exists_conj
  apply hs.mul_left_cancel
  rw [← map_mul, D.mul_trace, D.toMatrix_eq, ← smul_eq_mul, ← trace_smul, hP f _ (F.map_apply f),
    trace_units_conj, AddMonoidHom.map_trace]

theorem det_matrix (f : Module.End (Iwasawa p T) K.module) : (F.matrix f).det = φ (K.det f) := by
  obtain ⟨s, D, P, hs, hP⟩ := F.exists_conj
  have := congrArg Matrix.det (hP f _ (F.map_apply f))
  rw [Matrix.det_smul, Fintype.card_fin, det_units_conj] at this
  apply (hs.pow (K.rank - 2)).mul_left_cancel
  rw [this, ← map_pow, ← map_mul, D.pow_mul_det, D.toMatrix_eq, φ.map_det, φ.mapMatrix_apply]

end Fibre

section Character

variable {χ : T →* PadicAlgCl p} {hχ : IsOpen (χ.ker : Set T)} {f : K.module → K.module}
  {t t' : PadicAlgCl p}

theorem Fibre.hasFibreTrace_iff (F : K.Fibre (Iwasawa.eval p χ hχ).toRingHom) :
    K.HasFibreTrace f χ hχ t ↔ ∃ B : Matrix (Fin (K.rank - 2)) (Fin (K.rank - 2)) (PadicAlgCl p),
      (∀ v, F.map (f v) = B *ᵥ F.map v) ∧ B.trace = t := by
  refine ⟨fun ⟨q, B, hq, hs, hB, ht⟩ => ?_,
    fun ⟨B, h⟩ => ⟨F.map.toAddMonoidHom, B, F.map.map_smulₛₗ, F.span_eq_top, h⟩⟩
  let F' : K.Fibre (Iwasawa.eval p χ hχ).toRingHom := ⟨⟨q, hq⟩, hs, F.exists_isUnit⟩
  obtain ⟨P, hP⟩ := F'.exists_mulVec F.map
  obtain ⟨Q, hQ⟩ := F.exists_mulVec F'.map
  have : Q * P = 1 := F'.matrix_ext fun v => by rw [← mulVec_mulVec, ← hP, ← hQ, one_mulVec]
  refine ⟨P * B * Q, fun v => ?_, by rw [trace_mul_cycle, this, one_mul, ht]⟩
  rw [← mulVec_mulVec, ← hQ, ← mulVec_mulVec, hP]
  exact congrArg _ (hB v)

theorem HasFibreTrace.unique (h : K.HasFibreTrace f χ hχ t) (h' : K.HasFibreTrace f χ hχ t')
    (hne : χ ≠ 1) : t = t' := by
  obtain ⟨F⟩ := K.nonempty_fibre_eval hχ hne
  obtain ⟨B, hB, rfl⟩ := F.hasFibreTrace_iff.1 h
  obtain ⟨B', hB', rfl⟩ := F.hasFibreTrace_iff.1 h'
  rw [F.matrix_ext fun v => (hB v).symm.trans (hB' v)]

theorem hasFibreTrace_trace (f : Module.End (Iwasawa p T) K.module) (hχ : IsOpen (χ.ker : Set T))
    (hne : χ ≠ 1) : K.HasFibreTrace f χ hχ (Iwasawa.eval p χ hχ (K.trace f)) :=
  (K.nonempty_fibre_eval hχ hne).elim fun F => F.hasFibreTrace_iff.2 ⟨_, F.map_apply f, F.trace_matrix f⟩

theorem HasFibreTrace.smul (h : K.HasFibreTrace f χ hχ t) (a : Iwasawa p T) :
    K.HasFibreTrace (fun v => a • f v) χ hχ (Iwasawa.eval p χ hχ a * t) := by
  obtain ⟨q, B, hq, hs, hB, rfl⟩ := h
  exact ⟨q, Iwasawa.eval p χ hχ a • B, hq, hs, fun v => by rw [hq, hB, smul_mulVec], trace_smul ..⟩

theorem HasFibreTrace.of_linearEquiv {K' : Crowell p T} {f' : K'.module → K'.module}
    (h : K.HasFibreTrace f χ hχ t) (e : K.module ≃ₗ[Iwasawa p T] K'.module)
    (he : ∀ v, e (f v) = f' (e v)) : K'.HasFibreTrace f' χ hχ t := by
  obtain ⟨q, B, hq, hs, hB, ht⟩ := h
  rw [HasFibreTrace, K'.rank_eq K]
  refine ⟨q.comp e.symm.toAddMonoidHom, B, by simp [hq], ?_, e.surjective.forall.2 fun v => ?_, ht⟩
  · rwa [← e.symm.surjective.range_comp] at hs
  · simp [← he, hB]

end Character

end MainClauses.AnabelianReciprocity.Tower.Crowell
