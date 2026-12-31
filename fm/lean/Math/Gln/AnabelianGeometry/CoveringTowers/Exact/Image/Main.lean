import Gln.AnabelianGeometry.CoveringTowers.Exact.Image.AdjointSpan
import Gln.AnabelianGeometry.CoveringTowers.Exact.Image.Congruence
import Gln.AnabelianGeometry.CoveringTowers.Exact.Image.SecondOrder
import Gln.AnabelianGeometry.CoveringTowers.Exact.Members.Steps

set_option autoImplicit false

namespace MainClauses.AnabelianReciprocity.Tower.Exact

open Image Approximation IsLocalRing

variable {p g : ℕ} [Fact p.Prime] {G : ProfiniteGrp.{0}} {ρ : FullRepresentation p g G}
  {Φ : Extension (SurfaceGroup p g) G}

local notation "Λ" => Iwasawa p (Layer (Extension.kernel Φ))
local notation "ι" => Iwasawa.map p (ContinuousMonoidHom.inv (Layer (Extension.kernel Φ)))
local notation "𝔞" => Iwasawa.augmentationIdeal p (Layer (Extension.kernel Φ))

namespace Image

variable (Φ) in
noncomputable def invariantIdeal (j : ℕ) : Ideal Λ := .span {a | a ∈ 𝔞 ^ j ∧ ι a = a}

theorem invariantIdeal_le (j : ℕ) : invariantIdeal Φ j ≤ 𝔞 ^ j := Ideal.span_le.2 fun _ => And.left

theorem invariantIdeal_le_maximalIdeal (j : ℕ) : invariantIdeal Φ (j + 1) ≤ maximalIdeal Λ :=
  (invariantIdeal_le _).trans <| (Ideal.pow_le_self j.succ_ne_zero).trans <| by
    rw [Iwasawa.maximalIdeal_eq_span_sup]
    exact le_sup_right

variable (Φ) in
theorem exists_pow_le_invariantIdeal_pow (j n : ℕ) : ∃ k : ℕ, 𝔞 ^ k ≤ invariantIdeal Φ j ^ n := by
  refine Ideal.exists_pow_le_of_le_radical_of_fg (fun a ha => ⟨j * 2 * n, ?_⟩) (IsNoetherian.noetherian _)
  have hb := Ideal.pow_mem_pow ha j
  have hb' : ι (a ^ j) ∈ 𝔞 ^ j := by
    rw [map_pow]
    exact Ideal.pow_mem_pow (by rwa [Iwasawa.mem_augmentationIdeal, Iwasawa.augmentation_map]) j
  rw [pow_mul, pow_mul]
  generalize a ^ j = b at hb hb'
  rw [show b ^ 2 = b * (b + ι b) - b * ι b by ring]
  refine Ideal.pow_mem_pow (I := invariantIdeal Φ j) (Ideal.sub_mem _ (Ideal.mul_mem_left _ _ ?_) ?_) n <;>
    apply Ideal.subset_span
  · exact ⟨add_mem hb hb', by rw [map_add, Hermitian.inv_inv, add_comm]⟩
  · exact ⟨Ideal.mul_mem_left _ _ hb', by rw [map_mul, Hermitian.inv_inv, mul_comm]⟩

theorem mem_span_natCast_smul_top {R A : Type} [CommRing R] [AddCommGroup A] [Module R A] {n : ℕ} {x : A} :
    x ∈ Ideal.span {(n : R)} • (⊤ : Submodule R A) ↔ ∃ y, n • y = x := by
  simp [Submodule.ideal_span_singleton_smul, Submodule.mem_smul_pointwise_iff_exists, Nat.cast_smul_eq_nsmul]

theorem exists_hypotheses (h : Setting ρ Φ) {M : Model Φ} (B : M.Pairing ρ) {C : Subgroup Φ.group} [C.Normal]
    (hC : (C : Set Φ.group) ∈ large p Φ.group) (hle : C ≤ derived (torelli Φ) 1) (hT : C ≤ torelli Φ) :
    ∃ j, Hypotheses (Ideal.span {(p : Λ)}) (invariantIdeal Φ (j + 1)) (M.magnus.comp (Subgroup.inclusion hT))
      (specialUnitary B) (lieProjection B) := by
  obtain ⟨j, hj⟩ := exists_conj_approximation h B hC hle
  refine ⟨j, (invariantIdeal_le_maximalIdeal j).trans (maximalIdeal_le_jacobson _),
    fun c => ⟨form_magnus B h _, det_magnus (hle c.2)⟩, fun x hx => ?_,
    Ideal.span_mono fun a ha => ⟨Ideal.subset_span ha, fun y => ?_⟩,
    fun u hu h₁ V hV => sub_lieProjection_mem B h hu ?_ hV, fun T n hconj hn y hy φ a ha => ?_⟩
  · obtain ⟨y, rfl⟩ := mem_span_natCast_smul_top.1 hx
    exact mem_span_natCast_smul_top.2 ⟨_, (map_nsmul _ _ _).symm⟩
  · rw [lieProjection_smul_lieProjection B y h, ha.2, ← two_mul,
      Ring.inverse_mul_cancel_left _ _ (Hermitian.isUnit_two h)]
  · rw [filtration, pow_one, ← Submodule.sup_smul] at h₁
    have : Ideal.span {(p : Λ)} ⊔ invariantIdeal Φ (j + 1) ≤ maximalIdeal Λ :=
      sup_le (by rw [Iwasawa.maximalIdeal_eq_span_sup]; exact le_sup_left) (invariantIdeal_le_maximalIdeal j)
    exact this (by simpa only [Submodule.mem_comap, smul_eq_mul, Ideal.mul_top] using
      Submodule.smul_top_le_comap_smul_top _ M.complex.trace h₁)
  · obtain ⟨k, hk⟩ := exists_pow_le_invariantIdeal_pow Φ (j + 1) n
    obtain ⟨ψ, hψ, H⟩ := hj a (Ideal.pow_le_pow_right j.le_succ (invariantIdeal_le _ ha)) φ k
    have h₁ : ψ ∈ T.comap (Pi.evalAddMonoidHom _ (lieProjection B y)) := (AddSubgroup.closure_le _).2
      (Set.image_subset_iff.2 fun e he => show M.conj (⟨e, hT he⟩ : torelli Φ) _ ∈ T by
        rw [M.conj_torelli]
        exact hconj ⟨e, he⟩ _ hy) hψ
    rw [filtration, ← Submodule.sup_smul] at hn
    simpa using T.add_mem (hn _ (Submodule.smul_mono_left (sup_le_sup_left hk _) (H y))) h₁

end Image

theorem imageStep (h : Setting ρ Φ) : ImageStep ρ Φ := by
  intro M B O
  have hT : (torelli Φ : Set Φ.group) ∈ large p Φ.group := torelli_eq_ker h.liesOver ▸ Large.ker_mem _
  obtain ⟨C, _, hc, hC, hle⟩ := Large.exists_subgroup
    (Filter.inter_mem (Large.derived_mem hT 1) (Large.mem_of_isOpen (H := O.toSubgroup) O.isOpen))
  have hCT : C ≤ torelli Φ := fun e he => derived_le (isClosed_torelli Φ) 1 (hle he).1
  have : CompactSpace C := isCompact_iff_compactSpace.1 hc.isCompact
  obtain ⟨j, hj⟩ := exists_hypotheses h B hC (fun e he => (hle he).1) hCT
  obtain ⟨n, hn⟩ := hj.exists_sub_mem
    (fun u V => (isClosed_sub_magnus_mem M u V).preimage (continuous_inclusion hCT)) fun V hV hp H => by
      obtain ⟨k, hk⟩ := exists_pow_le_invariantIdeal_pow Φ (j + 1) 2
      refine (exists_smul_top_le M h hV
        (hp (Submodule.smul_mem_smul (Ideal.mem_span_singleton_self _) trivial)) ?_).imp fun n =>
          (Submodule.smul_mono_left (Ideal.pow_right_mono (invariantIdeal_le_maximalIdeal j) n)).trans
      filter_upwards [eventually_magnus_sub_one_mem M (1 + k), hC] with e he heC heT
      refine H ⟨e, heC⟩ ?_
      rw [filtration, ← Submodule.sup_smul]
      refine Submodule.smul_mono_left ?_ (he heT)
      rw [Iwasawa.maximalIdeal_eq_span_sup]
      exact Ideal.sup_pow_add_le_pow_sup_pow.trans (sup_le_sup (pow_one _).le hk)
  obtain ⟨k, hk⟩ := exists_pow_le_invariantIdeal_pow Φ (j + 1) n
  refine ⟨k, fun u hu hB hdet => ?_⟩
  obtain ⟨c, hc⟩ := hn u ⟨hB, IsFractionRing.injective Λ (FractionRing Λ)
    (by rw [M.complex.algebraMap_det, hdet, map_one])⟩ (Submodule.smul_mono_left hk hu)
  obtain ⟨y, hy⟩ := mem_span_natCast_smul_top.1 (sub_mem_comm_iff.1 hc)
  exact ⟨c, (hle c.2).2, (mem_torelli_iff_hom_eq_one h.liesOver).1 (hCT c.2),
    fun v => ⟨y v, LinearMap.congr_fun (eq_add_of_sub_eq' hy.symm) v⟩⟩

end MainClauses.AnabelianReciprocity.Tower.Exact
