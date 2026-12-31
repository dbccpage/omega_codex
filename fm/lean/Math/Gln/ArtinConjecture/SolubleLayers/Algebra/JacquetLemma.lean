import Gln.ArtinConjecture.SolubleLayers.Algebra.JacquetLemma.Main
noncomputable section
open Filter Topology
namespace ArtinSoluble.Jacquet
variable {N : ℕ} {K C M M' Γ : Type} [NormedField K] [Field C] [AddCommGroup M] [Module C M] [AddCommGroup M'] [Module C M']
  {ϑ ϑ' : Fin N → Kˣ →* C} {r : Fin N → Fin N → ℝ} {v : M}

theorem Smooth.comp {Γ' : Type} [Group Γ] [TopologicalSpace Γ] [Group Γ'] [TopologicalSpace Γ'] {ρ : Representation C Γ M}
    (h : Smooth ρ) (f : Γ' →* Γ) (hf : Continuous f) : Smooth (ρ.comp f) := fun v => (hf.tendsto' 1 1 f.map_one).eventually (h v)

theorem norm_det_elementary {i j : Fin N} (h : i ≠ j) (b : K) : ‖(el i j b).val.det‖ = 1 := by simp [coe_elementary_eq_transvection h, h]
theorem norm_det_diag {t : Fin N → Kˣ} (h : ∀ k, ‖(t k : K)‖ = 1) : ‖(diag t).val.det‖ = 1 := by simp [coe_diag, h]

section one
variable {ρ : Representation C (GL (Fin N) K) M} {ρ' : Representation C (GL (Fin N) K) M'}

theorem unip_mem_killed {g} (h : g ∈ unip N K) (m : M) : ρ g m - m ∈ killed ρ ϑ := Submodule.mem_sup_left (sub_mem_co h m)

theorem diag_mem_killed {t : Fin N → Kˣ} (h : ∀ k, ‖(t k : K)‖ = 1) (m : M) : ρ (diag t) m - (∏ k, ϑ k (t k)) • m ∈ killed ρ ϑ :=
  Submodule.mem_sup_right (Submodule.subset_span ⟨t, h, m, rfl⟩)

theorem killed_le {P : Submodule C M} (h : ∀ i j, i < j → ∀ b m, ρ (el i j b) m - m ∈ P)
    (h' : ∀ t : Fin N → Kˣ, (∀ k, ‖(t k : K)‖ = 1) → ∀ m, ρ (diag t) m - (∏ k, ϑ k (t k)) • m ∈ P) : killed ρ ϑ ≤ P :=
  sup_le (co_unip_le h) (Submodule.span_le.2 fun _ ⟨t, ht, m, e⟩ => e ▸ h' t ht m)

theorem killed_diag (t : Fin N → Kˣ) : killed ρ ϑ ≤ (killed ρ ϑ).comap (ρ (diag t)) := by
  refine killed_le (fun i j c b m => ?_) fun s hs m => ?_ <;> rw [Submodule.mem_comap, map_sub, ← rep_mul]
  · rw [diag_mul_elementary c.ne, rep_mul]; exact unip_mem_killed (elementary_mem_unipotent c _) _
  · rw [((Commute.all t s).map diag).eq, rep_mul, map_smul]; exact diag_mem_killed hs _

variable {f : M →ₗ[C] M'} (hf : ∀ g : GL (Fin N) K, ‖g.val.det‖ = 1 → ∀ m, f (ρ g m) = ρ' g (f m))

include hf in
theorem killed_map : killed ρ ϑ ≤ (killed ρ' ϑ).comap f := by
  refine killed_le (fun i j c b m => ?_) fun s hs m => ?_ <;> rw [Submodule.mem_comap, map_sub]
  · rw [hf _ (norm_det_elementary c.ne b)]; exact unip_mem_killed (elementary_mem_unipotent c _) _
  · rw [hf _ (norm_det_diag hs), map_smul]; exact diag_mem_killed hs _

include hf in
theorem fix_map (h : v ∈ fix ρ ϑ r) : f v ∈ fix ρ' ϑ r :=
  ⟨fun t ht => by rw [← hf _ (norm_det_diag ht), h.1 t ht, map_smul], fun k l n b hb => by rw [← hf _ (norm_det_elementary n b), h.2 k l n b hb]⟩

namespace IsType
variable (T : IsType ϑ r) (h : Smooth ρ)

def proj : M →ₗ[C] M := LinearMap.ofIsCompl (T.isCompl h) (Submodule.subtype _) 0

theorem proj_eq {w : M} (a : w ∈ fix ρ ϑ r) (b : v - w ∈ killed ρ ϑ) : T.proj h v = w := by
  have a : T.proj h w = w := LinearMap.ofIsCompl_apply_left (T.isCompl h) ⟨w, a⟩
  have b : T.proj h (v - w) = 0 := LinearMap.ofIsCompl_apply_right (T.isCompl h) ⟨_, b⟩
  rwa [map_sub, a, sub_eq_zero] at b

theorem proj_spec (v : M) : T.proj h v ∈ fix ρ ϑ r ∧ v - T.proj h v ∈ killed ρ ϑ := by
  obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 ((T.isCompl h).sup_eq_top.ge (Submodule.mem_top (x := v)))
  rw [T.proj_eq h ha (by simpa)]
  exact ⟨ha, by simpa⟩

include hf in
theorem proj_map (h' : Smooth ρ') (v : M) : T.proj h' (f v) = f (T.proj h v) :=
  T.proj_eq h' (fix_map hf (T.proj_spec h v).1) (by rw [← map_sub]; exact killed_map hf (T.proj_spec h v).2)

include T in
theorem eventually_fixed [IsUltrametricDist K] (hϑ : ∀ k, IsLocallyConstant (ϑ k)) : ∀ᶠ g in 𝓝 1,
    ∀ (M : Type) [AddCommGroup M] [Module C M] (ρ : Representation C (GL (Fin N) K) M), ∀ v ∈ fix ρ ϑ r, ρ g v = v := by
  have := eventually_all.2 fun k => (hϑ k).eventually_eq 1
  rw [Units.isEmbedding_val₀.nhds_eq_comap, eventually_comap] at this
  obtain ⟨ε, h0, h1, h2, h3⟩ := ((eventually_lt_nhds one_pos).and ((eventually_closedBall_subset this).and
    (eventually_all.2 fun k => eventually_all.2 fun l => eventually_le_nhds (T.pos k l)))).exists_gt
  obtain ⟨A, hA⟩ : ∃ A : AddSubgroup K, ∀ a, a ∈ A ↔ ‖a‖ ≤ ε :=
    ⟨(IsUltrametricDist.closedBall_openAddSubgroup K h0).1, fun _ => mem_closedBall_zero_iff⟩
  filter_upwards [eventually_all.2 fun k => eventually_all.2 fun l =>
    ((Units.continuous_val.matrix_elem k l).tendsto (1 : GL (Fin N) K)).eventually_mem (Metric.closedBall_mem_nhds _ h0)] with g hg M _ _ ρ v hv
  let _ := MulAction.compHom M ρ
  refine mem_of_entries (fun _ _ => A) ?_ ?_ ?_ (MulAction.stabilizer (GL (Fin N) K) v) ?_ ?_ ?_ <;> simp only [hA]
  · exact fun _ _ _ a ha b hb => (norm_mul_le_of_le ha (hb.trans h1.le)).trans_eq (mul_one _)
  · simp [h1]
  · intro _ _ s hs; simp [norm_eq_one (hs.trans_lt h1)]
  · exact fun k l n b hb => hv.2 k l n b (hb.trans (h3 k l))
  · intro k s hs
    refine (hv.1 _ fun l => by by_cases e : l = k <;> simp [e, norm_eq_one (hs.trans_lt h1)]).trans ?_
    rw [Fintype.prod_eq_single k fun l e => by simp [e]]
    simp [h2 (mem_closedBall_iff_norm.2 hs) s rfl]
  · exact fun k l => mem_closedBall_iff_norm.1 (hg k l)

end IsType
end one

variable (ϑ ϑ') in
def killed₂ (ρ : Representation C (GL (Fin N) K × GL (Fin N) K) M) : Submodule C M :=
  killed (ρ.comp (.inl _ _)) ϑ ⊔ killed (ρ.comp (.inr _ _)) ϑ'

variable (ϑ ϑ') in
structure Projector where
  P : ∀ {M : Type} [AddCommGroup M] [Module C M], Representation C (GL (Fin N) K × GL (Fin N) K) M → M →ₗ[C] M
  level : OpenSubgroup (GL (Fin N) K)
  fixed : ∀ {M : Type} [AddCommGroup M] [Module C M] {ρ}, Smooth ρ → ∀ g ∈ level, ∀ g' ∈ level, ∀ v : M, ρ (g, g') (P ρ v) = P ρ v
  eigen : ∀ {M : Type} [AddCommGroup M] [Module C M] {ρ}, Smooth ρ → ∀ t t' : Fin N → Kˣ, (∀ k, ‖(t k : K)‖ = 1) → (∀ k, ‖(t' k : K)‖ = 1) →
    ∀ v : M, ρ (diag t, diag t') (P ρ v) = ((∏ k, ϑ k (t k)) * ∏ k, ϑ' k (t' k)) • P ρ v
  sub_mem : ∀ {M : Type} [AddCommGroup M] [Module C M] {ρ}, Smooth ρ → ∀ v : M, v - P ρ v ∈ killed₂ ϑ ϑ' ρ
  kills : ∀ {M : Type} [AddCommGroup M] [Module C M] {ρ}, Smooth ρ → ∀ v : M, v ∈ killed₂ ϑ ϑ' ρ → P ρ v = 0
  natural : ∀ {M M' : Type} [AddCommGroup M] [Module C M] [AddCommGroup M'] [Module C M'] {ρ ρ'}, Smooth ρ → Smooth ρ' → ∀ f : M →ₗ[C] M',
    (∀ g : GL (Fin N) K × GL (Fin N) K, ‖g.1.val.det‖ = 1 → ‖g.2.val.det‖ = 1 → ∀ m, f (ρ g m) = ρ' g (f m)) → ∀ v, P ρ' (f v) = f (P ρ v)

variable {ρ : Representation C (GL (Fin N) K × GL (Fin N) K) M}

theorem Smooth.inl (h : Smooth ρ) : Smooth (ρ.comp (.inl _ _)) := h.comp _ (continuous_id.prodMk continuous_const)
theorem Smooth.inr (h : Smooth ρ) : Smooth (ρ.comp (.inr _ _)) := h.comp _ (continuous_const.prodMk continuous_id)
theorem rep_pair (g g') (m : M) : ρ (g, g') m = ρ.comp (.inr _ _) g' (ρ.comp (.inl _ _) g m) := by simp [← rep_mul]

theorem IsType.comm {r'} (T : IsType ϑ r) (T' : IsType ϑ' r') (h : Smooth ρ) (v : M) :
    T.proj h.inl (T'.proj h.inr v) = T'.proj h.inr (T.proj h.inl v) :=
  T.proj_map (fun g _ => T'.proj_map (fun g' _ m => by simp [← rep_mul]) h.inr h.inr) _ _ v

theorem nonempty_projector [CharZero C] [ProperSpace K] [IsUltrametricDist K] {π : K} (ne : π ≠ 0) (lt : ‖π‖ < 1)
    (mx : ∀ a : K, ‖a‖ < 1 → ‖a‖ ≤ ‖π‖) (hϑ : ∀ k, IsLocallyConstant (ϑ k)) (hϑ' : ∀ k, IsLocallyConstant (ϑ' k)) :
    Nonempty (Projector ϑ ϑ') := by
  classical
  obtain ⟨r, T⟩ := exists_isType ne lt mx hϑ
  obtain ⟨r', T'⟩ := exists_isType ne lt mx hϑ'
  let H (ϑ : Fin N → Kˣ →* C) (r : Fin N → Fin N → ℝ) : Subgroup (GL (Fin N) K) :=
    { carrier := {g | ∀ (M : Type) [AddCommGroup M] [Module C M] (ρ : Representation C (GL (Fin N) K) M), ∀ v ∈ fix ρ ϑ r, ρ g v = v}
      one_mem' := by simp
      mul_mem' := fun a b M _ _ ρ v hv => by rw [rep_mul, b M ρ v hv, a M ρ v hv]
      inv_mem' := fun {g} a M _ _ ρ v hv => by simpa using congrArg (ρ g⁻¹) (a M ρ v hv).symm }
  refine ⟨fun ρ => if h : Smooth ρ then T.proj h.inl ∘ₗ T'.proj h.inr else 0,
    ⟨H ϑ r ⊓ H ϑ' r', Subgroup.isOpen_of_mem_nhds _ ((T.eventually_fixed hϑ).and (T'.eventually_fixed hϑ'))⟩,
    fun h g hg g' hg' v => ?_, fun h t t' ht ht' v => ?_, fun h v => ?_, fun h v hv => ?_, fun h h' f hf v => ?_⟩ <;>
    simp only [dif_pos h, LinearMap.comp_apply]
  · rw [rep_pair, hg.1 _ _ _ (T.proj_spec _ _).1, T.comm T' h, hg'.2 _ _ _ (T'.proj_spec _ _).1]
  · rw [rep_pair, (T.proj_spec _ _).1.1 t ht, map_smul, T.comm T' h, (T'.proj_spec _ _).1.1 t' ht', mul_smul]
  · exact sub_add_sub_cancel' _ (T.proj h.inl _) v ▸ Submodule.add_mem_sup (T.proj_spec h.inl (T'.proj h.inr v)).2 (T'.proj_spec h.inr v).2
  · obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 hv
    rw [map_add, T'.proj_eq h.inr (v := b) (zero_mem _) (by simpa), add_zero, T.comm T' h, T.proj_eq h.inl (zero_mem _) (by simpa), map_zero]
  · rw [dif_pos h', LinearMap.comp_apply, T'.proj_map ?_ h.inr, T.proj_map ?_ h.inl]
    exacts [fun g hg => hf (g, 1) hg (by simp), fun g hg => hf (1, g) (by simp) hg]

namespace Projector
variable (J : Projector ϑ ϑ')

theorem congr (h : Smooth ρ) {w : M} (e : v - w ∈ killed₂ ϑ ϑ' ρ) : J.P ρ v = J.P ρ w := by
  rw [← sub_eq_zero, ← map_sub, J.kills h _ e]

theorem idem (h : Smooth ρ) (v : M) : J.P ρ (J.P ρ v) = J.P ρ v := (J.congr h (J.sub_mem h v)).symm

theorem apply_unip (h : Smooth ρ) {g g'} (hg : g ∈ unip N K) (hg' : g' ∈ unip N K) (v : M) : J.P ρ (ρ (g, g') v) = J.P ρ v := by
  rw [rep_pair, J.congr h (Submodule.mem_sup_right (unip_mem_killed hg' _)), J.congr h (Submodule.mem_sup_left (unip_mem_killed hg _))]

theorem apply_diag (h : Smooth ρ) (t t' : Fin N → Kˣ) (v : M) : J.P ρ (ρ (diag t, diag t') (J.P ρ v)) = J.P ρ (ρ (diag t, diag t') v) := by
  obtain ⟨a, ha, b, hb, e⟩ := Submodule.mem_sup.1 (J.sub_mem h v)
  refine (J.congr h ?_).symm
  rw [← map_sub, ← e, map_add, rep_pair, rep_pair]
  exact Submodule.add_mem_sup (killed_map (by simp [← rep_mul]) (killed_diag t ha)) (killed_diag t' (killed_map (by simp [← rep_mul]) hb))

theorem exists_groupRing (H : OpenSubgroup (GL (Fin N) K × GL (Fin N) K)) : ∃ a : GL (Fin N) K × GL (Fin N) K →₀ C,
    ∀ {M : Type} [AddCommGroup M] [Module C M] {ρ : Representation C (GL (Fin N) K × GL (Fin N) K) M}, Smooth ρ →
      ∀ v, (∀ g ∈ H, ρ g v = v) → J.P ρ v = Finsupp.linearCombination C (ρ · v) a := by
  let Q := _ ⧸ H.toSubgroup
  obtain ⟨σ, hσ⟩ : ∃ σ : Representation C (GL (Fin N) K × GL (Fin N) K) (Q →₀ C), ∀ g q c, σ g (.single q c) = .single (g • q) c :=
    ⟨⟨⟨fun g => Finsupp.lmapDomain C C (g • ·), by ext; simp⟩, fun _ _ => by ext; simp [mul_smul]⟩, fun _ _ _ => Finsupp.mapDomain_single⟩
  have sm : Smooth σ := fun x => by
    induction x using Finsupp.induction_linear with
    | zero => simp
    | add x y a b => filter_upwards [a, b] with g a b; rw [map_add, a, b]
    | single q c =>
      filter_upwards [(stabilizer_isOpen (GL (Fin N) K × GL (Fin N) K) q).mem_nhds (one_mem _)] with g hg
      rw [hσ, show g • q = q from hg]
  refine ⟨(J.P σ (.single (QuotientGroup.mk 1) 1)).mapDomain Quotient.out, fun {M _ _ ρ} h v hv => ?_⟩
  have out g : ρ (QuotientGroup.mk g : Q).out v = ρ g v := by
    obtain ⟨x, e⟩ := QuotientGroup.mk_out_eq_mul H.toSubgroup g
    rw [e, rep_mul, hv x x.2]
  refine .trans ?_ (Finsupp.linearCombination_mapDomain _ _ _).symm
  refine .trans (by simp [out]) (J.natural sm h (Finsupp.linearCombination C fun q : Q => ρ q.out v) (fun g _ _ x => ?_) _)
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add x y a b => simp only [map_add, a, b]
  | single q c =>
    induction q using QuotientGroup.induction_on
    rw [hσ, Finsupp.linearCombination_single, Finsupp.linearCombination_single, map_smul, out, ← rep_mul]
    exact congrArg _ (out _)

end Projector
end ArtinSoluble.Jacquet
