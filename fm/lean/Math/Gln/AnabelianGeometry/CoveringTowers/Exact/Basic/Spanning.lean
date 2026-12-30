import Gln.AnabelianGeometry.CoveringTowers.Exact.Basic.Rigidity
import Gln.AnabelianGeometry.CoveringTowers.First.Main

set_option autoImplicit false

namespace MainClauses.AnabelianReciprocity.Tower.Exact.Model

open First IsLocalRing

variable {p g : ℕ} [Fact p.Prime] {G : ProfiniteGrp.{0}} {ρ : FullRepresentation p g G}
  {Φ : Extension (SurfaceGroup p g) G} (M : Model Φ) (h : Setting ρ Φ) {s : Set Φ.group}

local notation "Λ" => Iwasawa p (Layer (Extension.kernel Φ))

theorem not_dvd_param (i : Fin M.complex.rank) : ¬(p : Λ) ∣ M.complex.param i := fun h =>
  M.complex.isBasis.notMem_span_insert_image M.complex.span_param (Set.notMem_empty _)
    (Ideal.mem_of_dvd _ h (Ideal.subset_span (Set.mem_insert _ _)))

include M in
theorem exists_not_dvd_mem_pow (n : ℕ) : ∃ a ∈ maximalIdeal Λ ^ n, ¬(p : Λ) ∣ a :=
  ⟨_, Ideal.pow_mem_pow ((Iwasawa.augmentationIdeal_lt_maximalIdeal p _).le (M.complex.param_mem _)) n,
    mt (Iwasawa.prime_p p _).dvd_of_dvd_pow (M.not_dvd_param ⟨0, M.complex.rank_pos⟩)⟩

section Generic

variable {L : Type} [Field L] [Algebra (Reduced p (Layer Φ.kernel)) L]
  [IsFractionRing (Reduced p (Layer Φ.kernel)) L]

variable (L) in
theorem nonempty_genericFibre : Nonempty (M.complex.Fibre (genericPoint p (Layer Φ.kernel) L)) :=
  M.complex.nonempty_fibre ⟨_, M.complex.param_mem ⟨0, M.complex.rank_pos⟩,
    Ne.isUnit (mt genericPoint_eq_zero.1 (M.not_dvd_param _))⟩

include h

theorem span_matrix_eq_top (hs : s ∈ large p Φ.group)
    (F : M.complex.Fibre (genericPoint p (Layer Φ.kernel) L)) :
    Submodule.span L (F.matrix '' linearMaps M.action s) = ⊤ := by
  obtain ⟨b, hb⟩ := exists_layerEquiv h.liesOver
  exact span_linearMaps_eq_top (ρ := ρ.comap Φ.proj Φ.proj_surjective) M.action hb h.two_le
    (by have := h.genus; have := h.prime; omega) hs (fun _ => genericPoint_eq_zero.1) F

theorem closure_pow_smul_matrix_eq_top (hs : s ∈ large p Φ.group)
    (F : M.complex.Fibre (genericPoint p (Layer Φ.kernel) L)) (j : ℕ) :
    AddSubgroup.closure {x | ∃ a : L, ∃ y ∈ F.matrix '' linearMaps M.action s, x = a ^ p ^ j • y} = ⊤ := by
  obtain ⟨b, hb⟩ := exists_layerEquiv h.liesOver
  obtain ⟨C, _, -, hC, hCs⟩ := Large.exists_subgroup hs
  refine eq_top_mono (AddSubgroup.closure_mono ?_)
    (closure_linearMaps_eq_top (ρ := ρ.comap Φ.proj Φ.proj_surjective) M.action C hb
      (by have := h.genus; have := h.prime; have := M.rank_eq; omega) F (M.span_matrix_eq_top h hC F) j)
  rintro _ ⟨a, _, ⟨f, ⟨e, he, hf⟩, rfl⟩, rfl⟩
  exact ⟨a, _, ⟨f, ⟨e, hCs he, hf⟩, rfl⟩, rfl⟩

end Generic

theorem layerAction_eq_id_of_linear {e : Φ.group} {f : Module.End Λ M.complex.module}
    (hf : ∀ v, f v = M.action.rep e v) : layerAction Φ e = .id _ :=
  (M.action.isSemilinear e).unique (funext hf ▸ Crowell.isSemilinear_linearMap f)
    ((exists_ne 0).imp fun _ => M.action.rep_ne_zero e)

include h

theorem exists_smul_mem_powerSpan (hs : s ∈ large p Φ.group) (j : ℕ) :
    ∃ n : ℕ, ∀ a ∈ maximalIdeal Λ ^ n, ∀ f : Module.End Λ M.complex.module,
      a • f ∈ powerSpan Λ p (p ^ j) (linearMaps M.action s) := by
  obtain ⟨C, _, -, hC, hCs⟩ := Large.exists_subgroup hs
  obtain ⟨F⟩ := M.nonempty_genericFibre (FractionRing (Reduced p (Layer Φ.kernel)))
  obtain ⟨ν, hpν, hν⟩ := exists_conductor F (M.closure_pow_smul_matrix_eq_top h hC F j)
  let I : Ideal Λ :=
    { carrier := {a | ∀ f : Module.End Λ M.complex.module,
        a • f ∈ powerSpan Λ p (p ^ j) (linearMaps M.action C)}
      zero_mem' := fun f => by rw [zero_smul]; exact zero_mem _
      add_mem' := fun h h' f => by rw [add_smul]; exact add_mem (h f) (h' f)
      smul_mem' := fun c s h f => by rw [smul_eq_mul, mul_comm, mul_smul]; exact h _ }
  obtain ⟨n, hn⟩ := exists_maximalIdeal_pow_le h.liesOver ⊤ (I := I) (ν := ν ^ p ^ j)
    (fun f => by rw [Nat.cast_smul_eq_nsmul]; exact nsmul_mem_powerSpan f) hν
    (mt (Iwasawa.prime_p p _).dvd_of_dvd_pow hpν) fun e _ a ha f => by
      obtain ⟨u, -, hu, huS⟩ := exists_conj M.action C e
      obtain ⟨f, rfl⟩ := u.surjective f
      rw [← hu]
      exact map_mem_powerSpan u.toAddMonoidHom (fun a y hy =>
        ⟨Iwasawa.map p (layerAction Φ e) a, _, huS hy, (hu _ _).trans (by rw [map_pow])⟩) (ha f)
  refine ⟨n, fun a ha f => (hn ha f).imp fun _ hf => AddSubgroup.closure_mono ?_ hf⟩
  rintro _ ⟨a, f, ⟨e, he, hf⟩, rfl⟩
  exact ⟨a, f, ⟨e, hCs he, hf⟩, rfl⟩

theorem exists_smul_mem_of_isClosed (O : OpenSubgroup Φ.group) :
    ∃ n : ℕ, ∀ N : AddSubgroup (M.complex.module → M.complex.module),
      IsClosed (N : Set (M.complex.module → M.complex.module)) →
      (∀ u : M.complex.module → M.complex.module, p • u ∈ N) →
      (∀ e ∈ O, layerAction Φ e = .id _ → ⇑(M.action.rep e) ∈ N) →
      ∀ a ∈ maximalIdeal Λ ^ n, ∀ f : Module.End Λ M.complex.module, a • ⇑f ∈ N := by
  obtain ⟨j, hj⟩ := IsProP.exists_index_eq p (Tower.Profinite.isOpen_normalCore
    (U := O.toSubgroup.subgroupOf Φ.kernel) (O.isOpen.preimage continuous_subtype_val))
  have hO (x : Φ.kernel) : (x ^ p ^ j).1 ∈ O :=
    (O.toSubgroup.subgroupOf Φ.kernel).normalCore_le (hj ▸ Subgroup.pow_index_mem _ x)
  obtain ⟨n, hn⟩ := M.exists_smul_mem_powerSpan h (Large.mem_of_isOpen (H := O.toSubgroup) O.isOpen) j
  refine ⟨n, fun N hN hp hrep a ha f => ?_⟩
  obtain ⟨f', hf⟩ := hn a ha f
  refine (add_mem_cancel_right (hp f')).1 ((AddSubgroup.closure_le (N.comap
    (AddMonoidHom.mk' (fun f : Module.End Λ M.complex.module => ⇑f) fun _ _ => rfl))).2 ?_ hf)
  rintro _ ⟨b, u, ⟨e, he, hu⟩, rfl⟩
  change b ^ p ^ j • ⇑u ∈ N
  induction b using Iwasawa.induction_on with
  | closed => exact hN.preimage ((continuous_pow _).smul continuous_const)
  | of x =>
    obtain ⟨x, rfl⟩ := Layer.mk_surjective _ x
    have hx (v) : (Iwasawa.of p (Layer.mk _ x) ^ p ^ j • u) v = M.action.rep ((x ^ p ^ j).1 * e) v := by
      rw [map_mul, Module.End.mul_apply, M.inner, map_pow, map_pow, ← hu, LinearMap.smul_apply]
    have := hrep _ (mul_mem (hO x) he) (M.layerAction_eq_id_of_linear hx)
    rwa [← funext hx] at this
  | add b c hb hc =>
    obtain ⟨r, hr⟩ := exists_add_pow_prime_pow_eq (Fact.out : p.Prime) b c j
    rw [hr, add_smul, add_smul, mul_assoc, mul_assoc, mul_smul, Nat.cast_smul_eq_nsmul]
    exact add_mem (add_mem hb hc) (hp _)

theorem exists_smul_mem_of_stable (O : OpenSubgroup Φ.group) {N : AddSubgroup M.complex.module}
    (hN : IsClosed (N : Set M.complex.module)) (hp : ∀ v : M.complex.module, p • v ∈ N)
    (hO : ∀ e ∈ O, ∀ v ∈ N, M.action.rep e v ∈ N) {v : M.complex.module} (hv : v ∈ N)
    (hpv : ∀ w : M.complex.module, v ≠ p • w) :
    ∃ n : ℕ, ∀ a ∈ maximalIdeal Λ ^ n, ∀ w : M.complex.module, a • w ∈ N := by
  obtain ⟨n, hn⟩ := M.exists_smul_mem_of_isClosed h O
  obtain ⟨l, hl⟩ := not_forall.1 (mt (M.complex.exists_eq_smul_of_dvd (a := p) (v := v))
    fun ⟨w, hw⟩ => hpv w (hw.trans (Nat.cast_smul_eq_nsmul ..)))
  obtain ⟨a, ha, hpa⟩ := M.exists_not_dvd_mem_pow n
  let I : Ideal Λ :=
    { carrier := {a | ∀ w : M.complex.module, a • w ∈ N}
      zero_mem' := fun f => by rw [zero_smul]; exact zero_mem _
      add_mem' := fun h h' f => by rw [add_smul]; exact add_mem (h f) (h' f)
      smul_mem' := fun c s h f => by rw [smul_eq_mul, mul_comm, mul_smul]; exact h _ }
  refine exists_maximalIdeal_pow_le h.liesOver O (I := I) (ν := a * l v) (fun w => ?_) (fun w => ?_)
    ((Iwasawa.prime_p p _).not_dvd_mul hpa hl) fun e he b hb w => ?_
  · rw [Nat.cast_smul_eq_nsmul]
    exact hp w
  · rw [mul_smul]
    exact hn (N.comap (Pi.evalAddMonoidHom _ v)) (hN.preimage (continuous_apply v)) (fun _ => hp _)
      (fun e he _ => hO e he v hv) a ha (l.smulRight w)
  · obtain ⟨w, rfl⟩ := (M.action.rep.apply_bijective e).2 w
    rw [← M.action.semilinear]
    exact hO e he _ (hb w)

end MainClauses.AnabelianReciprocity.Tower.Exact.Model
