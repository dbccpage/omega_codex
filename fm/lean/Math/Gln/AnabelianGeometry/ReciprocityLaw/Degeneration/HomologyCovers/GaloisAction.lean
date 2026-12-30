import Gln.AnabelianGeometry.ReciprocityLaw.Degeneration.Skeleta.Statements

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.Degeneration
open Filter Topology

namespace GaloisAction

variable {q ℓ : ℕ} [Fact q.Prime] [Fact ℓ.Prime] {G L : Type} [Group G] [TopologicalSpace G]

theorem norm_pow_sub_pow_le {a b : PadicAlgCl q} (ha : ‖a‖ ≤ 1) (hb : ‖b‖ ≤ 1) (n : ℕ) :
    ‖a ^ n - b ^ n‖ ≤ ‖a - b‖ := by
  rw [← geom_sum₂_mul, norm_mul]
  refine mul_le_of_le_one_left (norm_nonneg _)
    (IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg zero_le_one fun i _ => ?_)
  rw [norm_mul, norm_pow, norm_pow]
  exact (mul_le_of_le_one_left (by positivity) (pow_le_one₀ (norm_nonneg _) ha)).trans
    (pow_le_one₀ (norm_nonneg _) hb)

theorem isResidualPower_pow {σ : LocalGalois q} {Q : ℕ} (h : IsResidualPower σ Q) (n : ℕ) :
    IsResidualPower (σ ^ n) (Q ^ n) := by
  induction n with
  | zero => intro x _; simp
  | succ n ih =>
    intro x hx
    have hQ : ‖x ^ Q‖ ≤ 1 := norm_pow x Q ▸ pow_le_one₀ (norm_nonneg _) hx
    have hσ : ‖σ x‖ ≤ 1 := by
      rw [← sub_add_cancel (σ x) (x ^ Q)]
      exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (h x hx).le hQ)
    rw [pow_succ, pow_succ', pow_mul, AlgEquiv.mul_apply, ← sub_add_sub_cancel _ (σ x ^ Q ^ n)]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans_lt
      (max_lt (ih _ hσ) ((norm_pow_sub_pow_le hσ hQ _).trans_lt (h x hx)))

variable {π : G →* LocalGalois q} {U R : Subgroup G} {X Y : Set G} {f : G → ℚ_[ℓ]}

theorem mem_homs (hf : f ∈ homs ℚ_[ℓ] U X) (h : ∀ y ∈ Y, f y = 0) : f ∈ homs ℚ_[ℓ] U Y :=
  ⟨hf.1, hf.2.1, hf.2.2.1, h⟩

theorem apply_mul_inv (hf : f ∈ homs ℚ_[ℓ] U X) {x y : G} (hx : x ∈ U) (hy : y ∈ U) :
    f (x * y⁻¹) = f x - f y := by
  rw [eq_sub_iff_add_eq, ← hf.2.1 _ (mul_mem hx (inv_mem hy)) _ hy, inv_mul_cancel_right]

omit [TopologicalSpace G] in
theorem mul_inv_mem (hR : R ⊓ π.ker ≤ U) {a b : G} (ha : a ∈ R) (hb : b ∈ R) (h : π a = π b) :
    a * b⁻¹ ∈ U :=
  hR ⟨R.mul_mem ha (R.inv_mem hb), by simp [h]⟩

omit [TopologicalSpace G] in
theorem conj_mem_iff [hU : U.Normal] {a y : G} : a * y * a⁻¹ ∈ U ↔ y ∈ U := by
  rw [hU.mem_comm_iff, inv_mul_cancel_left]

theorem apply_conj_eq [U.Normal] (hf : f ∈ homs ℚ_[ℓ] U X) {a b : G} (h : a * b⁻¹ ∈ U) (y : G) :
    f (a * y * a⁻¹) = f (b * y * b⁻¹) := by
  by_cases hy : y ∈ U
  · have hb : b * y * b⁻¹ ∈ U := conj_mem_iff.2 hy
    rw [show a * y * a⁻¹ = a * b⁻¹ * (b * y * b⁻¹) * (a * b⁻¹)⁻¹ by group,
      apply_mul_inv hf (mul_mem h hb) h, hf.2.1 _ h _ hb, add_sub_cancel_left]
  · rw [hf.2.2.1 _ (conj_mem_iff.not.2 hy), hf.2.2.1 _ (conj_mem_iff.not.2 hy)]

theorem apply_conj_lift [U.Normal] [R.Normal] (hR : R ⊓ π.ker ≤ U) (hf : f ∈ homs ℚ_[ℓ] U X)
    {e a x : G} (he : e ∈ R) (ha : a ∈ R) (h : π a = π e) (hx : π x = 1) (y : G) :
    f (e * (x * y * x⁻¹) * e⁻¹) = f (x * (a * y * a⁻¹) * x⁻¹) := by
  rw [apply_conj_eq hf (b := x * a * x⁻¹) (mul_inv_mem hR he (conj_mem_iff.2 ha) (by simp [h, hx]))]
  congr 1
  group

omit [TopologicalSpace G] in
theorem forall_mem_conjugates {B : Type} {D : Subgroup G} {I : B → Subgroup G} {p : G → Prop} :
    (∀ y ∈ conjugates D I, p y) ↔ ∀ b, ∀ x ∈ D, ∀ y ∈ I b, p (x * y * x⁻¹) := by
  refine ⟨fun h b x hx y hy => h _ ⟨b, x, hx, by simpa [mul_assoc] using hy⟩, ?_⟩
  rintro h y ⟨b, x, hx, hy⟩
  simpa [mul_assoc] using h b x hx _ (mem_conjugate.1 hy)

theorem indicator_mem (hf : f ∈ homs ℚ_[ℓ] U X) (D : Subgroup G) :
    (D : Set G).indicator f ∈ homs ℚ_[ℓ] (U ⊓ D) ∅ := by
  refine ⟨(hf.1.mono fun _ h => h.1).congr fun x hx => Set.indicator_of_mem hx.2 _,
    fun x hx y hy => ?_, fun x hx => ?_, by simp⟩
  · obtain ⟨⟨hxU, hxD⟩, hyU, hyD⟩ := And.intro (Subgroup.mem_inf.1 hx) (Subgroup.mem_inf.1 hy)
    simp [hxD, hyD, mul_mem hxD hyD, hf.2.1 x hxU y hyU]
  · exact Set.indicator_apply_eq_zero.2 fun h => hf.2.2.1 x fun h' => hx ⟨h', h⟩

variable [IsTopologicalGroup G]

theorem comp_conj_mem [U.Normal] (hf : f ∈ homs ℚ_[ℓ] U X) (e : G) :
    f ∘ MulAut.conj e ∈ homs ℚ_[ℓ] U ∅ := by
  refine ⟨hf.1.comp (IsTopologicalGroup.continuous_conj e).continuousOn
    fun _ h => conj_mem_iff.2 h, fun x hx y hy => ?_,
    fun x hx => hf.2.2.1 _ (conj_mem_iff.not.2 hx), by simp⟩
  rw [Function.comp_apply, map_mul]
  exact hf.2.1 _ (conj_mem_iff.2 hx) _ (conj_mem_iff.2 hy)

section Skeleton
variable {C : L → Subgroup G} {m : ℤ} (S : Skeleton π π.ker C m)

theorem eq_of_connected (φ : S.V → π.ker → ℚ_[ℓ]) (hφ : ∀ v, Continuous (φ v))
    (hV : ∀ v (x d : π.ker), (d : G) ∈ S.N v → φ v (x * d) = φ v x)
    (hE : ∀ e x, φ (S.vertex (.inl (e, false))) (x * (S.t (.inl (e, false)))⁻¹) =
      φ (S.vertex (.inl (e, true))) (x * (S.t (.inl (e, true)))⁻¹)) (v w : S.V) (x y : π.ker) :
    φ v x = φ w y := by
  by_contra h
  obtain ⟨K, hK, hx, hy⟩ := exists_isClopen_of_totally_separated h
  refine hy (S.connected (fun v x => φ v x ∈ K) (fun v => ?_) (fun v x d hd => by rw [hV v x d hd])
    (fun e x => by rw [hE e x]) v w x y hx)
  refine (IsLocallyConstant.iff_isOpen_fiber).2 fun p => ?_
  by_cases hp : p
  · simpa [hp, Set.preimage] using hK.isOpen.preimage (hφ v)
  · simpa [hp, Set.preimage] using hK.compl.isOpen.preimage (hφ v)

variable [U.Normal] [R.Normal] {e : G}

theorem comp_conj_eq (hU : U ≤ π.ker) (hR : R ⊓ π.ker ≤ U) (he : e ∈ R)
    (hV : ∀ v, ∃ a ∈ S.N v, a ∈ R ∧ π a = π e)
    (hE : ∀ b : S.E × Bool, ∃ a ∈ S.N (S.vertex (.inl b)) ⊓ conjugate (S.t (.inl b) : G) (S.M b.1),
      a ∈ R ∧ π a = π e) (hf : f ∈ homs ℚ_[ℓ] U (conjugates π.ker S.vertexGroup)) :
    f ∘ MulAut.conj e = f := by
  choose a haN haR haπ using hV
  have hker (x : π.ker) : π x = 1 := x.2
  have hmem (x : π.ker) {c : G} (hc : c ∈ R) (h : π c = π e) : x * c * (x : G)⁻¹ * e⁻¹ ∈ U :=
    mul_inv_mem hR (conj_mem_iff.2 hc) he (by simp [h, hker])
  let φ (v : S.V) (x : π.ker) := f (x * a v * (x : G)⁻¹ * e⁻¹)
  have key (v : S.V) (x : π.ker) {c : G} (hN : c ∈ S.N v) (hc : c ∈ R) (h : π c = π e) :
      φ v x = f (x * c * (x : G)⁻¹ * e⁻¹) := by
    rw [← sub_eq_zero, ← apply_mul_inv hf (hmem x (haR v) (haπ v)) (hmem x hc h),
      ← forall_mem_conjugates.1 hf.2.2.2 v x x.2 (a v * c⁻¹)
        ⟨(S.N v).mul_mem (haN v) (inv_mem hN), by simp [haπ, h]⟩]
    congr 1
    group
  have hedge (b : S.E × Bool) (x : π.ker) {c : G} (hM : c ∈ S.M b.1) (hc : c ∈ R) (h : π c = π e) :
      φ (S.vertex (.inl b)) (x * (S.t (.inl b))⁻¹) = f (x * c * (x : G)⁻¹ * e⁻¹) := by
    obtain ⟨d, ⟨hdN, hdM⟩, -, hd⟩ := hE b
    have hcM : S.t (.inl b) * c * (S.t (.inl b) : G)⁻¹ ∈ conjugate (S.t (.inl b) : G) (S.M b.1) := by
      simpa [mul_assoc] using hM
    have hN := ((S.component _).curve.le ⟨.inl b, rfl⟩
      ⟨Subgroup.mul_mem _ hcM (Subgroup.inv_mem _ hdM), by simp [hker, h, hd]⟩).1
    rw [key _ _ (((S.N _).mul_mem_cancel_right ((S.N _).inv_mem hdN)).1 hN) (conj_mem_iff.2 hc)
      (by simp [hker, h])]
    simp [mul_assoc]
  have hconst := eq_of_connected S φ
    (fun v => hf.1.comp_continuous (by fun_prop) fun x => hmem x (haR v) (haπ v))
    (fun v x d hd => by
      rw [key v x (mul_mem (mul_mem hd (haN v)) (inv_mem hd)) (conj_mem_iff.2 (haR v))
        (by simp [hker, haπ])]
      simp [φ, mul_assoc])
    (fun i x => by
      obtain ⟨d, ⟨-, hdM⟩, hdR, hd⟩ := hE (i, true)
      have h (β : Bool) := hedge (i, β) x (mem_conjugate.1 hdM) (‹R.Normal›.conj_mem' _ hdR _)
        (by simp [hker, hd])
      rw [h, h])
  obtain ⟨v⟩ := S.nonempty
  funext u
  by_cases hu : u ∈ U
  · have hae := mul_inv_mem hR (haR v) he (haπ v)
    have h : f (u * (a v * e⁻¹) * (e * u * e⁻¹)⁻¹) = f (a v * e⁻¹) := by
      simpa [φ, mul_assoc] using hconst v v ⟨u, hU hu⟩ 1
    rw [apply_mul_inv hf (mul_mem hu hae) (conj_mem_iff.2 hu), hf.2.1 _ hu _ hae] at h
    change f (e * u * e⁻¹) = f u
    linear_combination -h
  · exact (hf.2.2.1 _ (conj_mem_iff.not.2 hu)).trans (hf.2.2.1 _ hu).symm

theorem comp_conj_sub_mem (hR : R ⊓ π.ker ≤ U) (he : e ∈ R)
    (hV : ∀ v, ∃ a ∈ Subgroup.centralizer (S.vertexGroup v : Set G), a ∈ R ∧ π a = π e)
    (hf : f ∈ homs ℚ_[ℓ] U ∅) :
    f ∘ MulAut.conj e - f ∈ homs ℚ_[ℓ] U (conjugates π.ker S.vertexGroup) := by
  refine mem_homs (sub_mem (comp_conj_mem hf e) hf) (forall_mem_conjugates.2 fun v x hx y hy => ?_)
  obtain ⟨a, ha, haR, haπ⟩ := hV v
  refine sub_eq_zero.2 ((apply_conj_lift hR hf he haR haπ hx y).trans ?_)
  rw [← ha y hy, mul_inv_cancel_right]

theorem mem_of_comp_conj_sub_mem (hU : IsOpenIn U π.ker) (hR : R ⊓ π.ker ≤ U) (he : e ∈ R)
    (hV : ∀ v, ∃ a ∈ S.N v, a ∈ R ∧ π a = π e) {Q : ℕ} (hQ : 1 < Q) (heQ : IsResidualPower (π e) Q)
    (hf : f ∈ homs ℚ_[ℓ] U ∅)
    (h : f ∘ MulAut.conj e - f ∈ homs ℚ_[ℓ] U (conjugates π.ker S.vertexGroup)) :
    f ∈ homs ℚ_[ℓ] U (conjugates π.ker S.vertexGroup) := by
  refine mem_homs hf (forall_mem_conjugates.2 fun v x hx y hy => ?_)
  obtain ⟨a, ha, haR, haπ⟩ := hV v
  have hopen : IsOpenIn (U ⊓ S.vertexGroup v) (S.vertexGroup v) := by
    refine ⟨inf_le_right, ?_⟩
    rw [Subgroup.inf_subgroupOf_right]
    exact hU.isOpen.preimage (f := fun z : S.vertexGroup v => ⟨z.1, z.2.2⟩) (by fun_prop)
  have hzero := (S.component v).frobenius _ hopen a ha Q hQ (haπ ▸ heQ) ℓ _
    (indicator_mem (comp_conj_mem hf x) (S.vertexGroup v)) fun z => by
      have hiff : a * z * a⁻¹ ∈ (S.vertexGroup v : Set G) ↔ z ∈ (S.vertexGroup v : Set G) :=
        and_congr ((mul_mem_cancel_right (inv_mem ha)).trans (mul_mem_cancel_left ha))
          (conj_mem_iff (U := π.ker))
      by_cases hz : z ∈ (S.vertexGroup v : Set G)
      · rw [Set.indicator_of_mem hz, Set.indicator_of_mem (hiff.2 hz)]
        exact (apply_conj_lift hR hf he haR haπ hx z).symm.trans
          (sub_eq_zero.1 (forall_mem_conjugates.1 h.2.2.2 v x hx z hz))
      · rw [Set.indicator_of_notMem hz, Set.indicator_of_notMem (hiff.not.2 hz)]
  exact (Set.indicator_apply_eq_zero.1 (congrFun hzero y) hy :)

end Skeleton

variable [CompactSpace G] [TotallyDisconnectedSpace G]

theorem tendsto_pow_factorial (e : G) : Tendsto (fun k : ℕ => e ^ k.factorial) atTop (𝓝 1) := by
  refine tendsto_nhds.2 fun O hO h => ?_
  obtain ⟨R, hR⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one hO h
  filter_upwards [eventually_ge_atTop R.toSubgroup.index] with k hk
  obtain ⟨c, hc⟩ := Nat.dvd_factorial (Nat.pos_of_ne_zero Subgroup.index_ne_zero_of_finite) hk
  rw [Set.mem_preimage, hc, pow_mul]
  exact hR (R.toSubgroup.pow_mem (R.toSubgroup.pow_index_mem e) c)

theorem eventually_lift (hπ : Continuous π) (hR : IsOpen (R : Set G)) {N : Subgroup G} (e : G)
    (h : ∀ᶠ σ in 𝓝 1, σ ∈ Submonoid.powers (π e) → ∃ a ∈ N, π a = σ) :
    ∀ᶠ k : ℕ in atTop, ∃ a ∈ N, a ∈ R ∧ π a = π (e ^ k.factorial) := by
  obtain ⟨i, hi⟩ := (((hπ.tendsto' 1 1 π.map_one).comp (tendsto_pow_factorial e)).eventually h).exists
  obtain ⟨a, ha, haπ⟩ := hi ⟨i.factorial, (map_pow π e _).symm⟩
  obtain ⟨j, hj⟩ := ((tendsto_pow_factorial a).eventually_mem (hR.mem_nhds R.one_mem)).exists
  filter_upwards [eventually_ge_atTop (i.factorial * j.factorial)] with k hk
  obtain ⟨c, hc⟩ := Nat.dvd_factorial (by positivity) hk
  exact ⟨(a ^ j.factorial) ^ c, pow_mem (pow_mem ha _) _, R.pow_mem hj _, by simp [haπ, hc, pow_mul]⟩

end GaloisAction

open GaloisAction in
theorem skeletonAction : SkeletonAction := by
  intro q ℓ _ _ G L _ _ _ _ _ _ _ π C m S U e hπ hU _ W
  obtain ⟨R, _, hopen, hR⟩ : ∃ R : Subgroup G, R.Normal ∧ IsOpen (R : Set G) ∧ R ⊓ π.ker ≤ U := by
    obtain ⟨O, hO, h⟩ := isOpen_induced_iff.1 hU.isOpen
    obtain ⟨R, hR⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one hO
      ((Set.ext_iff.1 h 1).2 U.one_mem)
    exact ⟨R.toSubgroup, inferInstance, R.isOpen, fun x hx => (Set.ext_iff.1 h ⟨x, hx.2⟩).1 (hR hx.1)⟩
  have hpow := (tendsto_pow_factorial e).eventually_mem (hopen.mem_nhds R.one_mem)
  have hV := eventually_all.2 fun v =>
    eventually_lift hπ hopen e ((S.component v).lifts.mono fun _ h _ => h)
  have hE := eventually_all.2 fun b : S.E × Bool =>
    eventually_lift hπ hopen e (((S.component _).lifts_flag ⟨.inl b, rfl⟩).mono fun _ h _ => h)
  obtain ⟨k, hk, hV, hE⟩ := (hpow.and (hV.and hE)).exists
  have hfix (f) (hf : f ∈ W) := comp_conj_eq S hU.le hR hk hV hE hf
  refine ⟨⟨_, k.factorial_pos, hfix⟩, fun he => ?_, fun Q hQ he f hf h => ?_⟩
  · have hI := eventually_all.2 fun v =>
      eventually_lift (N := Subgroup.centralizer (S.vertexGroup v : Set G)) hπ hopen e <| by
        filter_upwards [(S.component v).inertia]
        rintro _ h ⟨n, rfl⟩
        obtain ⟨a, -, haπ, ha⟩ := h (by simpa using isResidualPower_pow he n)
        exact ⟨a, fun d hd => (ha d hd).symm, haπ⟩
    obtain ⟨j, hj, hI⟩ := (hpow.and hI).exists
    exact ⟨_, j.factorial_pos, fun f hf => comp_conj_sub_mem S hR hj hI hf⟩
  have hfrob {g : G → ℚ_[ℓ]} := mem_of_comp_conj_sub_mem (f := g) S hU hR hk hV
    (one_lt_pow₀ hQ k.factorial_ne_zero) (map_pow π e _ ▸ isResidualPower_pow he _)
  have hcomp (g : G → ℚ_[ℓ]) (a b : G) :
      (g ∘ MulAut.conj a) ∘ MulAut.conj b = g ∘ MulAut.conj (a * b) := by
    rw [map_mul]; rfl
  have hstable (g) (hg : g ∈ W) : g ∘ MulAut.conj e ∈ W := hfrob (comp_conj_mem hg e) <| by
    rw [hcomp, ← pow_mul_comm', ← hcomp, hfix g hg, sub_self]
    exact zero_mem _
  have hall (n : ℕ) : f ∘ MulAut.conj (e ^ n) - f ∈ W := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ, ← hcomp, ← sub_add_sub_cancel _ (f ∘ MulAut.conj e)]
      exact W.add_mem (hstable _ ih) h
  exact hfrob hf (hall _)

end MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.Degeneration
