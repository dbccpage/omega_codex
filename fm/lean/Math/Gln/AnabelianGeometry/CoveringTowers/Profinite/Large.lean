import Gln.AnabelianGeometry.CoveringTowers.Profinite.Layer
import Gln.AnabelianGeometry.CoveringTowers.Profinite.Power

set_option autoImplicit false

namespace MainClauses.AnabelianReciprocity.Tower.Large

open Filter Function Topology

variable {p : ℕ} [Fact p.Prime] {E E' : Type} [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
  [Group E'] [TopologicalSpace E'] [IsTopologicalGroup E'] {s : Set E}
  {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

omit [IsTopologicalGroup E] in
private theorem exists_fin (r : E →ₜ* Matrix ι ι ℤ_[p]) :
    ∃ (n : ℕ) (r' : E →ₜ* Matrix (Fin n) (Fin n) ℤ_[p]), r'.toMonoidHom.ker = r.toMonoidHom.ker :=
  ⟨_, .comp ⟨(Matrix.reindexAlgEquiv ℤ_[p] ℤ_[p] (Fintype.equivFin ι)).toMonoidHom,
    continuous_id.matrix_reindex _ _⟩ r, Subgroup.ext fun _ =>
      (Matrix.reindexAlgEquiv ℤ_[p] ℤ_[p] (Fintype.equivFin ι)).map_eq_one_iff⟩

omit [IsTopologicalGroup E] in
private theorem exists_directSum (r : E →ₜ* Matrix ι ι ℤ_[p]) (r' : E →ₜ* Matrix κ κ ℤ_[p]) :
    ∃ R : E →ₜ* Matrix (ι ⊕ κ) (ι ⊕ κ) ℤ_[p],
      R.toMonoidHom.ker = r.toMonoidHom.ker ⊓ r'.toMonoidHom.ker := by
  refine ⟨⟨⟨⟨fun e => .fromBlocks (r e) 0 0 (r' e), by simp⟩, by simp [Matrix.fromBlocks_multiply]⟩,
    r.continuous.matrix_fromBlocks continuous_const continuous_const r'.continuous⟩, ?_⟩
  ext e
  change Matrix.fromBlocks (r e) 0 0 (r' e) = 1 ↔ r e = 1 ∧ r' e = 1
  rw [← Matrix.fromBlocks_one, Matrix.fromBlocks_inj]
  simp

theorem mem_iff : s ∈ large p E ↔ ∃ (n : ℕ) (r : E →ₜ* Matrix (Fin n) (Fin n) ℤ_[p]) (j : ℕ),
    (derived r.toMonoidHom.ker j : Set E) ⊆ s := by
  have : Nonempty (Σ n, (E →ₜ* Matrix (Fin n) (Fin n) ℤ_[p]) × ℕ) := ⟨0, 1, 0⟩
  have h : large p E = ⨅ i : Σ n, (E →ₜ* Matrix (Fin n) (Fin n) ℤ_[p]) × ℕ,
      𝓟 (derived i.2.1.toMonoidHom.ker i.2.2 : Set E) := by
    simp only [large, iInf_sigma, iInf_prod]
  rw [h, (hasBasis_iInf_principal _).mem_iff]
  · simp only [true_and, Sigma.exists, Prod.exists]
  rintro ⟨_, r, j⟩ ⟨_, r', j'⟩
  obtain ⟨R, hR⟩ := exists_directSum r r'
  obtain ⟨n, R', hR'⟩ := exists_fin R
  have hc := Profinite.isClosed_ker R'
  rw [hR] at hR'
  exact ⟨⟨n, R', max j j'⟩,
    (derived_antitone hc (le_max_left j j')).trans (derived_mono (hR'.trans_le inf_le_left) j),
    (derived_antitone hc (le_max_right j j')).trans (derived_mono (hR'.trans_le inf_le_right) j')⟩

theorem ker_mem (r : E →ₜ* Matrix ι ι ℤ_[p]) : (r.toMonoidHom.ker : Set E) ∈ large p E :=
  have ⟨n, r', h⟩ := exists_fin r
  mem_iff.2 ⟨n, r', 0, h.le⟩

theorem derived_mem {N : Subgroup E} (hN : (N : Set E) ∈ large p E) (j : ℕ) :
    (derived N j : Set E) ∈ large p E := by
  obtain ⟨n, r, i, h⟩ := mem_iff.1 hN
  exact mem_iff.2 ⟨n, r, i + j, (derived_derived _ i j).ge.trans (derived_mono h j)⟩

theorem exists_subgroup (hs : s ∈ large p E) :
    ∃ N : Subgroup E, N.Normal ∧ IsClosed (N : Set E) ∧ (N : Set E) ∈ large p E ∧ (N : Set E) ⊆ s := by
  obtain ⟨n, r, j, h⟩ := mem_iff.1 hs
  exact ⟨derived r.toMonoidHom.ker j, inferInstance, isClosed_derived (Profinite.isClosed_ker r) j,
    derived_mem (ker_mem r) j, h⟩

theorem eventually_forall_conj {P : E → Prop} (h : ∀ᶠ n in large p E, P n) :
    ∀ᶠ n in large p E, ∀ e, P (e * n * e⁻¹) :=
  have ⟨_, hn, _, hN, h⟩ := exists_subgroup h
  mem_of_superset hN fun n hx e => h (hn.conj_mem n hx e)

theorem tendsto_conj (e : E) : Tendsto (fun n => e * n * e⁻¹) (large p E) (large p E) :=
  fun s hs => (eventually_forall_conj (P := (· ∈ s)) hs).mono fun _ h => h e

theorem tendsto (f : E →ₜ* E') : Tendsto f (large p E) (large p E') := fun s hs => by
  obtain ⟨n, r, j, h⟩ := mem_iff.1 hs
  exact mem_iff.2 ⟨n, r.comp f, j, fun x hx => h (derived_comap_le f r.toMonoidHom.ker j hx)⟩

theorem eventually_character_eq_one {A : Type*} [CommMonoid A] [TopologicalSpace A] [T1Space A]
    {N : Subgroup E} (hN : (N : Set E) ∈ large p E) (ψ : N →ₜ* A) :
    ∀ᶠ n in large p E, ∃ hn : n ∈ N, ψ ⟨n, hn⟩ = 1 := by
  filter_upwards [hN, derived_mem hN 1] with n hn hn' using ⟨hn, Layer.apply_eq_one ψ hn'⟩

section Open

variable [CompactSpace E] {H : Subgroup E}

open Classical in
private theorem eventually_extension_eq_one (hH : IsOpen (H : Set E)) (r : H →ₜ* Matrix ι ι ℤ_[p]) :
    ∀ᶠ n in large p E, (if h : n ∈ H then r ⟨n, h⟩ else 0) = 1 := by
  have := H.quotient_finite_of_isOpen hH
  have := Fintype.ofFinite (E ⧸ H)
  let t (n : E) := if h : n ∈ H then r ⟨n, h⟩ else 0
  have zero {x : E} (hx : x ∉ H) : t x = 0 := dite_eq_right hx
  have val (x : H) : t x = r x := dite_eq_left x.2
  have mul (x : E) {y : E} (hy : y ∈ H) : t x * t y = t (x * y) := by
    by_cases hx : x ∈ H
    · rw [val ⟨x, hx⟩, val ⟨y, hy⟩, ← map_mul, ← val]
      rfl
    · rw [zero hx, zero_mul, zero ((H.mul_mem_cancel_right hy).not.2 hx)]
  have ht : Continuous t := by
    rw [← continuousOn_univ, ← Set.union_compl_self (H : Set E)]
    exact .union_of_isOpen (continuousOn_iff_continuous_domRestrict.2
      (r.continuous.congr fun x => (val x).symm)) (continuousOn_const.congr fun _ => zero) hH
      (H.isClosed_of_isOpen hH).isOpen_compl
  have mem (a : E ⧸ H) (x : E) : a.out⁻¹ * x ∈ H ↔ a = x := by
    rw [← QuotientGroup.eq, QuotientGroup.out_eq']
  let R : E →* Matrix (E ⧸ H) (E ⧸ H) (Matrix ι ι ℤ_[p]) :=
    { toFun e := .of fun a b => t (a.out⁻¹ * (e * b.out))
      map_one' := Matrix.ext fun a b => by
        rcases eq_or_ne a b with rfl | h
        · simpa using val 1
        · rw [Matrix.one_apply_ne h]
          exact zero (by simpa [mem] using h)
      map_mul' e e' := Matrix.ext fun a c => by
        simp only [Matrix.mul_apply, Matrix.of_apply]
        rw [Fintype.sum_eq_single (↑(e' * c.out) : E ⧸ H), mul _ ((mem _ _).2 rfl)]
        · group
        · exact fun b hb => mul_eq_zero_of_right _ (zero ((mem _ _).not.2 hb)) }
  let R' : E →ₜ* Matrix ((E ⧸ H) × ι) ((E ⧸ H) × ι) ℤ_[p] :=
    ⟨(Matrix.compRingEquiv (E ⧸ H) ι ℤ_[p]).toMonoidHom.comp R, continuous_matrix fun a b =>
      (ht.comp (by fun_prop : Continuous fun e => a.1.out⁻¹ * (e * b.1.out))).matrix_elem a.2 b.2⟩
  obtain ⟨a⟩ : Nonempty (E ⧸ H) := inferInstance
  filter_upwards [tendsto_conj a.out (ker_mem R')] with n hn
  have h : R (a.out * n * a.out⁻¹) = 1 := (Matrix.compRingEquiv (E ⧸ H) ι ℤ_[p]).map_eq_one_iff.1 hn
  show t n = 1
  simpa [R] using congr($h a a)

theorem mem_of_isOpen (hH : IsOpen (H : Set E)) : (H : Set E) ∈ large p E := by
  filter_upwards [eventually_extension_eq_one (p := p) (ι := Unit) hH 1] with n hn
  by_contra h
  exact zero_ne_one ((dite_eq_right h).symm.trans hn)

theorem map_subtype (hH : IsOpen (H : Set E)) : map Subtype.val (large p H) = large p E := by
  refine le_antisymm (tendsto (Profinite.subtypeMap H)) fun s hs => ?_
  obtain ⟨n, r, j, hj⟩ := mem_iff.1 (mem_map.1 hs)
  refine mem_of_superset (derived_mem (N := r.toMonoidHom.ker.map H.subtype) ?_ j) ?_
  · filter_upwards [eventually_extension_eq_one hH r, mem_of_isOpen hH] with x hx h
    exact ⟨⟨x, h⟩, (dite_eq_left h).symm.trans hx, rfl⟩
  · rw [← map_subtype_derived (H.isClosed_of_isOpen hH)]
    exact Set.image_subset_iff.2 hj

theorem eventually_of_isOpen (hH : IsOpen (H : Set E)) {P : H → Prop} (h : ∀ᶠ n in large p H, P n) :
    ∀ᶠ n in large p E, ∃ hn : n ∈ H, P ⟨n, hn⟩ := by
  rw [← map_subtype hH, eventually_map]
  exact h.mono fun n hn => ⟨n.2, hn⟩

end Open

section Free

variable {M : Type*} [AddCommGroup M] [Module ℤ_[p] M] [Module.Finite ℤ_[p] M] [Module.Free ℤ_[p] M]
  [TopologicalSpace M] [ContinuousAdd M] [ContinuousSMul ℤ_[p] M] [T2Space M]

omit [IsTopologicalGroup E] in
private theorem exists_matrix (r : Representation ℤ_[p] E M) (hr : ∀ v, Continuous fun e => r e v) :
    ∃ (n : ℕ) (R : E →ₜ* Matrix (Fin n) (Fin n) ℤ_[p]), ∀ e, R e = 1 ↔ r e = 1 := by
  let b := Module.finBasis ℤ_[p] M
  have hb : Continuous b.equivFun := Continuous.continuous_symm_of_equiv_compact_to_t2
    (f := b.equivFun.symm.toEquiv) b.equivFun.symm.toLinearMap.continuous_on_pi
  refine ⟨_, ⟨(LinearMap.toMatrixAlgEquiv b).toMonoidHom.comp r, continuous_matrix fun i j => ?_⟩,
    fun e => (LinearMap.toMatrixAlgEquiv b).map_eq_one_iff⟩
  exact ((continuous_apply i).comp (hb.comp (hr (b j)))).congr fun e =>
    (LinearMap.toMatrixAlgEquiv_apply b (r e) i j).symm

theorem eventually_rep_eq_one (r : Representation ℤ_[p] E M) (hr : ∀ v, Continuous fun e => r e v) :
    ∀ᶠ n in large p E, r n = 1 :=
  have ⟨_, R, h⟩ := exists_matrix r hr
  mem_of_superset (ker_mem R) fun e => (h e).1

end Free

theorem eventually_action_eq_id {T : Type} [CommGroup T] [TopologicalSpace T] [IsFree p T]
    (α : E → T →ₜ* T) (one : α 1 = .id T) (mul : ∀ e e', α (e * e') = (α e).comp (α e'))
    (hα : ∀ x, Continuous fun e => α e x) : ∀ᶠ n in large p E, α n = .id T := by
  obtain ⟨d, -, b, -⟩ := IsFree.exists_basis (p := p) (T := T)
  let a (e : E) : (Fin d → ℤ_[p]) →+ Fin d → ℤ_[p] :=
    .mk' (fun v => (b (α e (b.symm (.ofAdd v)))).toAdd) fun _ _ => by simp
  let r : Representation ℤ_[p] E (Fin d → ℤ_[p]) :=
    { toFun e := ⟨a e, Profinite.map_padic_smul (a e) <|
        (map_continuous b).comp ((map_continuous (α e)).comp (map_continuous b.symm))⟩
      map_one' := LinearMap.ext fun v => show a 1 v = v by simp [a, one]
      map_mul' e e' := LinearMap.ext fun v => show a (e * e') v = a e (a e' v) by simp [a, mul] }
  filter_upwards [eventually_rep_eq_one r fun v => (map_continuous b).comp (hα _)] with n hn
  ext x
  have h : a n (b x).toAdd = (b x).toAdd := congr($hn _)
  simpa [a] using h

theorem eventually_act_eq_id [CompactSpace E] (U : Subgroup E) [IsFree p (Layer U)]
    (hU : IsOpen (Subgroup.normalizer (U : Set E) : Set E)) :
    ∀ᶠ n in large p E, ∃ hn : n ∈ Subgroup.normalizer (U : Set E), Layer.act U ⟨n, hn⟩ = .id _ :=
  eventually_of_isOpen hU (P := fun n => Layer.act U n = .id _)
    (eventually_action_eq_id _ Layer.act_one Layer.act_mul Layer.continuous_act_apply)

variable [CompactSpace E] [TotallyDisconnectedSpace E] {N P : Subgroup E}

theorem eventually_commutator_mem [P.Normal] (h : IsOpenIn N P) :
    ∀ᶠ n in large p E, ∀ x ∈ P, n * x * n⁻¹ * x⁻¹ ∈ N := by
  obtain ⟨W, hW⟩ := h.exists_openNormal_commutator_le
  exact mem_of_superset (mem_of_isOpen (H := W.toSubgroup) W.isOpen) (Subgroup.commutator_le.1 hW)

theorem eventually_commutator_mem_derived [N.Normal] [P.Normal] [IsFree p (Layer N)] (h : IsOpenIn N P) :
    ∀ᶠ n in large p E, ∀ x ∈ P, n * x * n⁻¹ * x⁻¹ ∈ derived N 1 := by
  obtain ⟨C, _, -, hC, hs⟩ := exists_subgroup <| (eventually_commutator_mem (p := p) h).and <|
    eventually_act_eq_id N h.isOpen_normalizer
  have h₁ : ⁅C, P⁆ ≤ N := Subgroup.commutator_le.2 fun n hn => (hs hn).1
  have h₂ : ⁅C, N⁆ ≤ derived N 1 :=
    Subgroup.commutator_le.2 fun n hn => Layer.act_eq_id_iff.1 (hs hn).2.2
  have h₃ : ⁅⁅C, C⁆, P⁆ ≤ derived N 1 := by
    have h₄ := (Subgroup.commutator_mono le_rfl h₁).trans h₂
    rw [Subgroup.commutator_comm] at h₄
    rw [← QuotientGroup.ker_mk' (derived N 1), ← Subgroup.map_eq_bot_iff, Subgroup.map_commutator,
      Subgroup.map_commutator] at h₄ ⊢
    exact Subgroup.commutator_commutator_eq_bot_of_rotate h₄
      (by rwa [Subgroup.commutator_comm (P.map _)])
  filter_upwards [derived_mem hC 1] with n hn x hx
  exact closure_minimal (t := (fun n => n * x * n⁻¹ * x⁻¹) ⁻¹' derived N 1)
    (fun m hm => Subgroup.commutator_le.1 h₃ m hm x hx)
    ((Subgroup.isClosed_topologicalClosure _).preimage (by fun_prop)) hn

end MainClauses.AnabelianReciprocity.Tower.Large
