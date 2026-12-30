import Gln.GaussianModel.ArthurParameters.BaseChange.KatoIdentity.OrbitMeans
import Gln.GaussianModel.ArthurParameters.BaseChange.JointSpectrum

set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
noncomputable section
namespace ArthurParameters.Change.KatoIdentity
open Filter Topology
open scoped InnerProductSpace
variable {Γ H J : Type} [Group Γ] [TopologicalSpace Γ] [IsTopologicalGroup Γ] [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  (π : Γ →* H ≃ₗᵢ[ℂ] H) (S : Submodule ℂ (ℕ → H)) (I : Subgroup Γ) [Finitary (Γ ⧸ I) I] {φ : ℕ → H}

def HasEigen {V : Type} [AddCommGroup V] [Module ℂ V] (ρ : Representation ℂ Γ V) (x : J → Γ) (c : J → ℂ) : Prop :=
  ∃ ξ ≠ 0, Fixes I ρ ξ ∧ ∀ j, avg I I ρ (x j) ξ = c j • ξ

def HasApprox (x : J → Γ) (c : J → ℂ) : Prop := ∃ φ ∈ S, ¬Tendsto φ atTop (𝓝 0) ∧ (∀ k, φ k ∈ fixed π I) ∧ ∀ j, Acts φ (coset π I (x j)) (c j)

def level : Submodule ℂ (ℕ → H) where
  carrier := {φ | φ ∈ S ∧ ∃ N : OpenSubgroup Γ, ∀ k, φ k ∈ fixed π N}
  zero_mem' := ⟨zero_mem _, ⊤, fun _ => zero_mem _⟩
  add_mem' := fun ⟨a, M, p⟩ ⟨b, N, q⟩ => ⟨add_mem a b, M ⊓ N, fun k => Submodule.add_mem _ (fun x m => p k x m.1) fun x m => q k x m.2⟩
  smul_mem' c _ := fun ⟨a, N, p⟩ => ⟨S.smul_mem c a, N, fun k => Submodule.smul_mem _ c (p k)⟩

theorem exists_germs (stable : ∀ x, ∀ φ ∈ S, (fun k => π x (φ k)) ∈ S) : ∃ (V : Type) (_ : AddCommGroup V) (_ : Module ℂ V) (ρ : Representation ℂ Γ V),
    ∀ (I : Subgroup Γ) [Finitary (Γ ⧸ I) I] {J : Type} (x : J → Γ) (c), (IsOpen (I : Set Γ) → HasApprox π S I x c → HasEigen I ρ x c) ∧
      ∀ β : Γ →* Γ, Continuous β → IsCompact (I : Set Γ) → HasEigen I (ρ.comp β) x c → HasApprox (π.comp β) S I x c := by
  obtain ⟨σ, val⟩ : ∃ σ : Representation ℂ Γ (level π S), ∀ x φ k, (σ x φ).1 k = π x (φ.1 k) :=
    ⟨Representation.subrepresentation ⟨⟨fun x => (rep π x).compLeft ℕ, by ext; simp⟩, fun _ _ => by ext; simp⟩ _ fun x φ ⟨m, N, h⟩ =>
      ⟨stable x φ m, N.comap (MulAut.conj x⁻¹).toMonoidHom (IsTopologicalGroup.continuous_conj _), fun k y m => by simpa using congrArg (π x) (h k _ m)⟩, fun _ _ _ => rfl⟩
  let Z : Submodule ℂ (level π S) := ⟨⟨⟨{φ | Tendsto φ.1 atTop (𝓝 0)}, fun p q => by simpa using! Tendsto.add p q⟩, tendsto_const_nhds⟩,
    fun c _ p => by simpa using! Tendsto.const_smul p c⟩
  obtain ⟨ρ, mk⟩ : ∃ ρ : Representation ℂ Γ (_ ⧸ Z), ∀ x φ, Z.mkQ (σ x φ) = ρ x (Z.mkQ φ) :=
    ⟨σ.quotient Z fun x φ p => tendsto_zero_iff_norm_tendsto_zero.2 (by simpa [val] using Tendsto.norm p), fun _ _ => rfl⟩
  refine ⟨_, _, _, ρ, fun I _ J x c => ?_⟩
  have key (β : Γ →* Γ) {φ : level π S} (fix : ∀ k, φ.1 k ∈ fixed (π.comp β) I) (x) (c : ℂ) :
      avg I I (ρ.comp β) x (Z.mkQ φ) = c • Z.mkQ φ ↔ Acts φ.1 (coset (π.comp β) I x) c := by
    rw [← map_avg (ρ := σ.comp β) _ fun _ => mk _ _, ← map_smul]
    refine (Submodule.Quotient.eq Z).trans (tendsto_congr fun k => congrArg (· - c • φ.1 k) (?_ : (avg I I (σ.comp β) x φ).1 k = _))
    rw [coset_apply, proj_eq_self.2 (fix k), proj_eq_avg (fix k)]
    exact map_avg (ρ := σ.comp β) (σ := rep (π.comp β)) (ξ := φ) (.proj k ∘ₗ (level π S).subtype) (fun y => val (β y) φ k) x
  refine ⟨fun o ⟨φ, m, ne, fix, h⟩ => ⟨Z.mkQ ⟨φ, m, ⟨I, o⟩, fix⟩, mt (Submodule.Quotient.mk_eq_zero Z).1 ne, fun y p => ?_, fun j => (key (.id _) fix _ _).2 (h j)⟩,
    fun β cont comp ⟨ξ, ne, fix, h⟩ => ?_⟩
  · rw [← mk]; exact congrArg _ (Subtype.ext (funext fun k => (val ..).trans (fix k y p)))
  obtain ⟨φ, rfl⟩ := Z.mkQ_surjective ξ
  obtain ⟨N, p⟩ := φ.2.2
  have := finitary_of_compact I (N.1.comap β) comp le_rfl (N.2.preimage cont)
  have q : Fixes (N.1.comap β) (σ.comp β) φ := fun y m => Subtype.ext (funext fun k => (val ..).trans (p k _ m))
  have e : Z.mkQ (avg I (N.1.comap β) (σ.comp β) 1 φ) = Z.mkQ φ := by
    rw [avg_apply, map_mean]
    exact mean_const fun k m => (congrArg _ (q.out (k * 1))).trans (by rw [mul_one]; exact (mk _ _).trans (fix k m))
  have r (k) : (avg I (N.1.comap β) (σ.comp β) 1 φ).1 k ∈ fixed (π.comp β) I := fun y m => (val ..).symm.trans congr($(q.avg 1 y m).1 k)
  rw [← e] at ne h
  exact ⟨_, (avg I _ (σ.comp β) 1 φ).2.1, mt (Submodule.Quotient.mk_eq_zero Z).2 ne, r, fun j => (key β r _ _).1 (h j)⟩

def smooth : Submodule ℂ (ℕ → H) where
  carrier := {φ | IsSmooth π φ}
  zero_mem' _ p := by simp [p.le]
  add_mem' p q ε pos := ((p _ (half_pos pos)).and (q _ (half_pos pos))).mono fun g h k => by
    simpa [add_sub_add_comm] using norm_add_le_of_le (h.1 k) (h.2 k)
  smul_mem' c _ p ε pos := let ⟨δ, pos, lt⟩ := exists_pos_mul_lt pos ‖c‖; (p δ pos).mono fun g h k => by
    rw [Pi.smul_apply, map_smul, ← smul_sub, norm_smul]; grw [h k, lt]

theorem rep_smooth (x) (m : φ ∈ smooth π) : (fun k => π x (φ k)) ∈ smooth π := fun ε pos => by
  filter_upwards [(IsTopologicalGroup.continuous_conj x⁻¹).tendsto' 1 1 (by simp) (m ε pos)] with g h k
  exact .trans (by rw [← (π x⁻¹).norm_map, map_sub]; simp) (h k)

theorem exists_units (ne : ¬Tendsto φ atTop (𝓝 0)) : ∃ ψ : ℕ → H, (∀ k, ‖ψ k‖ = 1) ∧ (IsSmooth π φ → IsSmooth π ψ) ∧
    (∀ V : Submodule ℂ H, (∀ k, φ k ∈ V) → ∀ k, ψ k ∈ V) ∧ ∀ A a, Acts φ A a → Acts ψ A a := by
  simp only [NormedAddGroup.tendsto_nhds_zero, not_forall, not_eventually, not_lt] at ne
  obtain ⟨δ, pos, h⟩ := ne
  obtain ⟨s, mono, le⟩ := extraction_of_frequently_atTop h
  have bound (k) (x : H) : ‖(‖φ (s k)‖⁻¹ : ℂ) • x‖ ≤ δ⁻¹ * ‖x‖ := by simp only [norm_smul, norm_inv, Complex.norm_real, norm_norm]; gcongr; exact le k
  refine ⟨fun k => (‖φ (s k)‖⁻¹ : ℂ) • φ (s k), fun k => norm_smul_inv_norm (norm_pos_iff.1 (pos.trans_le (le k))),
    fun p ε q => (p _ (mul_pos pos q)).mono fun g h k => ?_, fun V m k => V.smul_mem _ (m _), fun A a p => ?_⟩
  · rw [map_smul, ← smul_sub]; exact (bound _ _).trans ((inv_mul_le_iff₀ pos).2 (h _))
  · refine squeeze_zero_norm (fun k => ?_) (by simpa using (p.comp mono.tendsto_atTop).norm.const_mul δ⁻¹)
    rw [map_smul, smul_comm a, ← smul_sub]; exact bound _ _

variable {π S I} in
theorem hasApprox_of_acts (one : ∀ k, ‖φ k‖ = 1) {A a} (p : Acts φ A a) (ne : a ≠ 0) (m : (A <| φ ·) ∈ S) (fix : ∀ y, A y ∈ fixed π I) {x : J → Γ} {c}
    (h : ∀ j, ∃ B, Acts φ B (c j) ∧ ∀ y, coset π I (x j) (A y) = A (B y)) : HasApprox π S I x c := by
  refine ⟨_, m, fun z => ne (p.unique (by simpa [Acts] using z) one), fun _ => fix _, fun j => ?_⟩
  obtain ⟨B, q, e⟩ := h j
  simpa [Acts, e, Function.comp_def] using (A.continuous.tendsto 0).comp q

variable {π I} in
theorem exists_fixed {z} (h : z ∈ joint (coset π I)) (one : z 1 = 1) (s : Finset Γ) {ε : ℝ} (pos : 0 < ε) :
    ∃ f ≠ 0, f ∈ fixed π I ∧ ∀ x ∈ s, ‖coset π I x f - z x • f‖ ≤ ε * ‖f‖ := by
  classical
  obtain ⟨φ, norm, acts⟩ := exists_acts fun _ => h (insert 1 s)
  obtain ⟨φ, -, ne, fix, h⟩ := hasApprox_of_acts (π := π) (S := ⊤) (x := fun x : s => x.1) (c := (z ·)) norm (acts 1 (by simp)) (by simp [one]) trivial (fun _ => proj_mem π I _)
    fun x => ⟨_, acts x (by simp), by simp [coset_apply]⟩
  obtain ⟨ψ, one, -, mem, acts⟩ := exists_units π ne
  obtain ⟨k, lt⟩ := (eventually_all.2 fun x => NormedAddGroup.tendsto_nhds_zero.1 (acts _ _ (h x)) ε pos).exists
  exact ⟨ψ k, norm_ne_zero_iff.1 (by simp [one]), mem _ fix k, fun x m => by simpa [one] using (lt ⟨x, m⟩).le⟩

variable {π S I} in
theorem HasApprox.mem_joint {z} (h : HasApprox π S I id z) : z ∈ joint (coset π I) := fun s ε pos => by
  obtain ⟨φ, -, ne, -, h⟩ := h
  obtain ⟨ψ, one, -, -, acts⟩ := exists_units π ne
  obtain ⟨k, lt⟩ := (s.eventually_all.2 fun x _ => NormedAddGroup.tendsto_nhds_zero.1 (acts _ _ (h x)) ε pos).exists
  exact ⟨ψ k, norm_ne_zero_iff.1 (by simp [one]), by simpa [one] using lt⟩

variable {π I} in
theorem joint_subset {σ : Γ →* H ≃ₗᵢ[ℂ] H} (U : H →ₗᵢ[ℂ] H) (e : ∀ x f, U (σ x f) = π x (U f)) {z} (one : z 1 = 1) (h : z ∈ joint (coset σ I)) :
    z ∈ joint (coset π I) := fun s ε pos => by
  obtain ⟨f, ne, p, le⟩ := exists_fixed h one s (half_pos pos)
  have q : U f ∈ fixed π I := fun k m => by rw [← e, p k m]
  refine ⟨U f, (map_ne_zero_iff _ U.injective).2 ne, fun x m => ((le x m).trans_eq' ?_).trans_lt (by rw [U.norm_map]; gcongr; linarith)⟩
  rw [← U.norm_map, map_sub, map_smul, coset_apply, coset_apply, proj_eq_self.2 p, proj_eq_self.2 q, proj_eq_avg p, proj_eq_avg q]
  exact congrArg (‖· - _‖) (map_avg (ρ := rep σ) (σ := rep π) U.toLinearMap (e · f) x)

theorem exists_near {S : Set (H →L[ℂ] H)} (count : S.Countable) (comm : ∀ A ∈ S, ∀ B ∈ S, Commute A B) (adj : ∀ A ∈ S, star A ∈ S) (s : Finset J)
    (T : J → H →L[ℂ] H) (mem : ∀ j, T j ∈ S) (c : J → ℂ) {x ε} (lt : ∑ j ∈ s, ‖T j x - c j • x‖ ^ 2 < ε * ‖x‖ ^ 2) :
    ∃ (φ : ℕ → H) (z : (H →L[ℂ] H) → ℂ), (∀ k, ‖φ k‖ = 1) ∧ (∀ A ∈ S, Acts φ A (z A)) ∧ ∑ j ∈ s, ‖z (T j) - c j‖ ^ 2 < ε := by
  have := nontrivial_of_ne x 0 fun e => by simp [e] at lt
  obtain ⟨Q, self, cQ, val⟩ : ∃ Q : H →L[ℂ] H, IsSelfAdjoint Q ∧ (∀ A ∈ S, Commute A Q) ∧ ∀ x, ⟪x, Q x⟫_ℂ = (∑ j ∈ s, ‖T j x - c j • x‖ ^ 2 : ℝ) := by
    refine ⟨∑ j ∈ s, star (T j - c j • 1) * (T j - c j • 1), isSelfAdjoint_sum _ fun _ _ => .star_mul_self _, fun A m => .sum_right _ _ _ fun j _ => ?_, fun x => ?_⟩
    · have {B} (h : B ∈ S) (c : ℂ) : Commute A (B - c • 1) := (comm A m B h).sub_right ((Commute.one_right A).smul_right c)
      rw [star_sub, star_smul, star_one]; exact (this (adj _ (mem j)) _).mul_right (this (mem j) _)
    · rw [_root_.sum_apply, inner_sum]; push_cast
      exact Finset.sum_congr rfl fun j _ => (ContinuousLinearMap.adjoint_inner_right ..).trans (inner_self_eq_norm_sq_to_K _)
  obtain ⟨R, self, cR, hR⟩ : ∃ R : H →L[ℂ] H, IsSelfAdjoint R ∧ (∀ A ∈ S, Commute A R) ∧ ∀ x, ⟪x, R x⟫_ℂ = (‖Q‖ * ‖x‖ ^ 2 - ∑ j ∈ s, ‖T j x - c j • x‖ ^ 2 : ℝ) :=
    ⟨(‖Q‖ : ℂ) • 1 - Q, by simp [IsSelfAdjoint, self.star_eq], fun A m => ((Commute.one_right A).smul_right _).sub_right (cQ A m), fun x => by
      simp [inner_sub_right, inner_smul_right, val, -Complex.coe_smul]⟩
  obtain ⟨a, top, h⟩ := exists_peripheral_approx_eigenvalue R
  have le : ‖R‖ ≤ ‖a‖ := show ‖R‖₊ ≤ ‖a‖₊ from ENNReal.coe_le_coe.1 (self.spectralRadius_eq_nnnorm.ge.trans (iSup₂_le fun y m => ENNReal.coe_le_coe.2 (show ‖y‖ ≤ ‖a‖ from (mem_quasispectrum_iff.1 m).elim (by simp +contextual) (top y))))
  have := (count.insert R).to_subtype
  obtain ⟨y, m, e⟩ := exists_joint (T := fun A : ↥(insert R S) => A.1) (z := fun _ => a) (by
    rintro ⟨A, rfl | p⟩ ⟨B, rfl | q⟩
    exacts [rfl, (cR _ q).symm, cR _ p, comm _ p _ q]) {A | A.1 = R} fun t sub δ pos => (h δ pos).imp fun x lt =>
      ⟨fun e => by simp [e] at lt, fun A m => by simpa only [show A.1 = R from sub m]⟩
  obtain ⟨φ, one, acts⟩ := mem_joint.1 m
  choose! z hz using fun A (m : A ∈ S) => (⟨_, acts ⟨A, .inr m⟩⟩ : ∃ z, Acts φ A z)
  have lim : Tendsto (fun k => ∑ j ∈ s, ‖T j (φ k) - c j • φ k‖ ^ 2) atTop (𝓝 (∑ j ∈ s, ‖z (T j) - c j‖ ^ 2)) := tendsto_finsetSum _ fun j _ =>
    (tendsto_sub_nhds_zero_iff.1 (squeeze_zero_norm (fun k => by
      simpa [norm_smul, one] using (abs_norm_sub_norm_le (T j (φ k) - c j • φ k) ((z (T j) - c j) • φ k)).trans_eq (by rw [sub_smul, sub_sub_sub_cancel_right]))
      (tendsto_zero_iff_norm_tendsto_zero.1 (hz _ (mem j))))).pow 2
  have bound (A : H →L[ℂ] H) (x) : (⟪x, A x⟫_ℂ).re ≤ ‖A‖ * ‖x‖ ^ 2 := by
    grw [Complex.re_le_norm, norm_inner_le_norm, A.le_opNorm]; linarith
  have : ‖a‖ = ‖Q‖ - ∑ j ∈ s, ‖z (T j) - c j‖ ^ 2 := by
    rw [← e ⟨R, .inl rfl⟩ rfl]
    refine tendsto_nhds_unique ((acts _).inner one).norm ((lim.const_sub _).congr fun k => ?_)
    have := bound Q (φ k)
    rw [val, Complex.ofReal_re] at this
    rw [hR, Complex.norm_of_nonneg (sub_nonneg.2 this), one, one_pow, mul_one]
  refine ⟨φ, z, one, hz, lt_of_mul_lt_mul_right (lt.trans_le' ?_) (sq_nonneg ‖x‖)⟩
  have b := bound R x
  grw [hR, Complex.ofReal_re, le, this] at b
  linarith

end ArthurParameters.Change.KatoIdentity
