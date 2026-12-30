import Gln.ArtinConjecture.AllFieldsProofs.HeckeAlgebras.SchwartzLifting.LiftStatements
set_option autoImplicit false
open scoped Pointwise TensorProduct Topology
open Filter
noncomputable section
namespace ArtinAllFieldsLemmas.SchwartzLiftWellDefined
open ArtinAllFieldsProofs.P3_11

theorem exists_pow_smul_eq_zero (p : ℕ) [hp : Fact p.Prime] {O M : Type} [CommRing O] [Algebra ℤ_[p] O]
    [AddCommGroup M] [Module O M] [Finite M] : ∃ a : ℕ, ∀ m : M, ((p : O) ^ a) • m = 0 := by
  obtain ⟨a, u, hu, hn⟩ := Nat.exists_eq_pow_mul_and_not_dvd (Nat.card_pos (α := M)).ne' p hp.out.ne_one
  have hcop : p.Coprime u := hp.out.coprime_iff_not_dvd.2 hu
  have huZ : IsUnit (u : ℤ_[p]) := by
    rw [PadicInt.isUnit_iff]
    exact (PadicInt.norm_natCast_eq_one_iff).2 hcop
  have huO : IsUnit (u : O) := by simpa using huZ.map (algebraMap ℤ_[p] O)
  refine ⟨a, fun m => huO.smul_eq_zero.1 ?_⟩
  rw [smul_smul, mul_comm, ← Nat.cast_pow, ← Nat.cast_mul, Nat.cast_smul_eq_nsmul, ← hn]
  exact card_nsmul_eq_zero'

theorem uniform_right {G M : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    {f : G → M} (hf : IsLocallyConstant f) {Ω : Set G} (hΩ : IsCompact Ω) :
    ∀ᶠ x in 𝓝 (1 : G), ∀ ω ∈ Ω, f (ω * x) = f ω := by
  refine hΩ.eventually_forall_of_forall_eventually fun ω _ => ?_
  rw [nhds_prod_eq]
  have h1 : ∀ᶠ z in 𝓝 (1 : G) ×ˢ 𝓝 ω, f (z.2 * z.1) = f ω := by
    rw [← nhds_prod_eq]
    have hc : Tendsto (fun z : G × G => z.2 * z.1) (𝓝 ((1 : G), ω)) (𝓝 ω) :=
      (continuous_snd.mul continuous_fst).tendsto' _ _ (mul_one ω)
    exact hc.eventually (hf.eventually_eq ω)
  have h2 : ∀ᶠ z in 𝓝 (1 : G) ×ˢ 𝓝 ω, f z.2 = f ω :=
    tendsto_snd.eventually (hf.eventually_eq ω)
  filter_upwards [h1, h2] with z a b using a.trans b.symm

section
variable {G O V M : Type} [Group G] [CommRing O] [AddCommGroup V] [Module O V] [AddCommGroup M] [Module O M]

theorem tensorCoeffAction_mul (J : Subgroup G) (σ : Representation O J V) (i j : J) (x : V ⊗[O] M) :
    SchwartzLifting.tensorCoeffAction J σ (i * j) x = SchwartzLifting.tensorCoeffAction J σ i (SchwartzLifting.tensorCoeffAction J σ j x) := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | tmul y m => simp [SchwartzLifting.tensorCoeffAction, map_mul]
  | add y z hy hz => simp [hy, hz]

theorem conj_mem_N {N : Subgroup G} {t : G} (h : ∀ n, n ∈ N ↔ t * n * t⁻¹ ∈ N) (l : ℕ) :
    ∀ n ∈ N, t ^ l * n * (t ^ l)⁻¹ ∈ N := by
  induction l with
  | zero => intro n hn; simpa using hn
  | succ l ih =>
    intro n hn
    have := (h _).1 (ih n hn)
    simpa [pow_succ', mul_assoc, mul_inv_rev] using this

variable [TopologicalSpace G]

theorem tensorCoeffAction_trivial_nhds (p a : ℕ) (J : Subgroup G) (hJ : IsOpen (J : Set G)) (σ : Representation O J V)
    (hc : IsOpen {j : J | ∀ x : V, ∃ y : V, σ j x - x = ((p : O) ^ a) • y})
    (ha : ∀ m : M, ((p : O) ^ a) • m = 0) :
    ∀ᶠ g in 𝓝 (1 : G), ∀ (hg : g ∈ J) (x : V ⊗[O] M), SchwartzLifting.tensorCoeffAction J σ ⟨g, hg⟩ x = x := by
  have hU := (hJ.isOpenMap_subtype_val _ hc).mem_nhds (x := (1 : G)) ⟨1, fun x => ⟨0, by simp⟩, rfl⟩
  filter_upwards [hU] with g hg hgJ x
  obtain ⟨j, hj, rfl⟩ := hg
  induction x using TensorProduct.induction_on with
  | zero => simp
  | tmul y m =>
    obtain ⟨z, hz⟩ := hj y
    rw [sub_eq_iff_eq_add] at hz
    simp [SchwartzLifting.tensorCoeffAction, hz, TensorProduct.add_tmul, TensorProduct.smul_tmul, ha m]
  | add y z hy hz => rw [map_add, hy, hz]

variable [IsTopologicalGroup G]

theorem wd (p : ℕ) [Fact p.Prime] [Algebra ℤ_[p] O] (N J Jm J0 : Subgroup G) (t : G)
    (σ : Representation O J V) (hJm : Jm ≤ J) (hJ0 : J0 ≤ J) (lam : J0 →* Oˣ) (v : V) (ell : V →ₗ[O] O)
    (H : SchwartzLifting.Hyp p N J Jm J0 t σ hJm hJ0 lam v ell) [Finite M] {Ω : Set G} (hΩ : IsCompact Ω)
    {φ : G → M} (hφ : φ ∈ SchwartzModule.sub M N J0 lam) :
    ∀ᶠ l in atTop, ∀ ω ∈ Ω, ∀ ω' ∈ Ω, ∀ j j' : J, ω * t ^ l * j = ω' * t ^ l * j' →
      SchwartzLifting.tensorCoeffAction J σ j⁻¹ (v ⊗ₜ[O] φ ω) = SchwartzLifting.tensorCoeffAction J σ j'⁻¹ (v ⊗ₜ[O] φ ω') := by
  obtain ⟨hN, hlam, hlc, -⟩ := hφ
  obtain ⟨a₀, ha₀⟩ := exists_pow_smul_eq_zero p (O := O) (M := M)
  have hC : IsCompact (((J : Set G) * (Ω⁻¹ * Ω)) ∩ (N : Set G)) :=
    (H.compactJ.mul (hΩ.inv.mul hΩ)).inter_right H.closedN
  have hW := (H.openJ.mem_nhds J.one_mem : (J : Set G) ∈ 𝓝 1)
  have hU := tensorCoeffAction_trivial_nhds p a₀ J H.openJ σ (H.cont a₀) ha₀
  filter_upwards [H.conj_Jm_tendsto_one _ (inter_mem hW (uniform_right hlc hΩ)),
    H.contrN _ Set.inter_subset_right hC _ hU] with l hlm hln
  intro ω hω ω' hω' j j' he
  obtain ⟨a, ha, b, hb, n, hn, hk⟩ := H.prod ((j' : G) * (j : G)⁻¹) (J.mul_mem j'.2 (J.inv_mem j.2))
  obtain ⟨hnJ, hnN⟩ := Subgroup.mem_inf.1 hn
  set T := t ^ l with hT
  have hcb : T * b = b * T := ((show Commute t b from H.commJ0 b hb).pow_left l).eq
  obtain ⟨haJ, hau⟩ := hlm a ha
  set A := T * a * T⁻¹ with hA
  set c := T * n * T⁻¹ with hc
  have hom : ω = ω' * A * b * c := by
    have h1 : ω = ω' * T * (j' * (j : G)⁻¹) * T⁻¹ := by
      rw [← mul_assoc (ω' * T), ← he]; group
    rw [h1, hk]
    calc ω' * T * (a * b * n) * T⁻¹ = ω' * A * (T * b) * T⁻¹ * c := by rw [hA, hc]; group
      _ = ω' * A * b * c := by rw [hcb]; group
  have hcN : c ∈ N := conj_mem_N H.normN l n hnN
  have hcC : c ∈ ((J : Set G) * (Ω⁻¹ * Ω)) ∩ (N : Set G) := by
    refine ⟨⟨b⁻¹ * A⁻¹, J.mul_mem (J.inv_mem (hJ0 hb)) (J.inv_mem haJ), ω'⁻¹ * ω,
      Set.mul_mem_mul (Set.inv_mem_inv.2 hω') hω, ?_⟩, hcN⟩
    rw [hom]; group
  have hn1 : T⁻¹ * c * T = n := by rw [hc]; group
  have hntriv : ∀ x : V ⊗[O] M, SchwartzLifting.tensorCoeffAction J σ ⟨n, hnJ⟩ x = x := by
    have h := hln c hcC
    rw [hn1] at h
    exact h hnJ
  have hv : φ ω = ((lam ⟨b, hb⟩ : Oˣ) : O) • φ ω' := by
    rw [hom, hN _ c hcN, hlam _ ⟨b, hb⟩, hau ω' hω']
  have hjk : j⁻¹ = j'⁻¹ * (⟨a, hJm ha⟩ * ⟨b, hJ0 hb⟩ * ⟨n, hnJ⟩) := by
    apply Subtype.ext
    simp only [Subgroup.coe_mul, Subgroup.coe_inv]
    rw [← hk]; group
  have hσb : σ ⟨b, hJ0 hb⟩ v = ((lam ⟨b, hb⟩⁻¹ : Oˣ) : O) • v := by
    have h := H.vector_character (⟨b, hb⟩ : J0)⁻¹
    rwa [map_inv lam, ← map_inv (Subgroup.inclusion hJ0), inv_inv, ← map_inv lam] at h
  have hσa : σ ⟨a, hJm ha⟩ v = v := H.vectorFixed ⟨a, ha⟩
  rw [hjk, tensorCoeffAction_mul, tensorCoeffAction_mul, hntriv, tensorCoeffAction_mul]
  congr 1
  simp [SchwartzLifting.tensorCoeffAction, hσb, hσa, hv, TensorProduct.smul_tmul, smul_smul]

end

end ArtinAllFieldsLemmas.SchwartzLiftWellDefined

namespace ArtinAllFieldsProofs.P3_11

theorem liftWellDefined_holds : ArtinAllFieldsProofs.P3_11.LiftWellDefined := by
  unfold ArtinAllFieldsProofs.P3_11.LiftWellDefined
  intro G _ _ _ _ p _ O V M _ _ _ _ _ _ N J Jm J0 t σ hJm hJ0 lam v ell H _ Ω hΩ φ hφ _
  filter_upwards [ArtinAllFieldsLemmas.SchwartzLiftWellDefined.wd p N J Jm J0 t σ hJm hJ0 lam v ell H hΩ hφ] with l hl
  have hs : ∀ ω ∈ Ω, ∀ j : J,
      SchwartzLifting.s J σ v t l Ω φ (ω * t ^ l * j) = SchwartzLifting.tensorCoeffAction J σ j⁻¹ (v ⊗ₜ[O] φ ω) := by
    intro ω hω j
    have h : ∃ ω' ∈ Ω, ∃ j' ∈ J, ω * t ^ l * (j : G) = ω' * t ^ l * j' := ⟨ω, hω, j, j.2, rfl⟩
    rw [SchwartzLifting.s, dif_pos h]
    exact (hl ω hω _ h.choose_spec.1 j ⟨_, h.choose_spec.2.choose_spec.1⟩ h.choose_spec.2.choose_spec.2).symm
  have h0 : ∀ x, (¬ ∃ ω ∈ Ω, ∃ j ∈ J, x = ω * t ^ l * j) → SchwartzLifting.s J σ v t l Ω φ x = 0 :=
    fun x hx => dif_neg hx
  refine ⟨hs, ?_, ?_⟩
  · refine HasCompactSupport.intro ((hΩ.mul (isCompact_singleton (x := t ^ l))).mul H.compactJ) fun x hx => h0 x ?_
    rintro ⟨ω, hω, j, hj, rfl⟩
    exact hx (Set.mul_mem_mul (Set.mul_mem_mul hω rfl) hj)
  · intro g i
    by_cases hg : ∃ ω ∈ Ω, ∃ j ∈ J, g = ω * t ^ l * j
    · obtain ⟨ω, hω, j, hj, rfl⟩ := hg
      rw [show ω * t ^ l * j * (i : G) = ω * t ^ l * ((⟨j, hj⟩ * i : J) : G) by simp [mul_assoc],
        hs ω hω _, show ω * t ^ l * j = ω * t ^ l * ((⟨j, hj⟩ : J) : G) from rfl, hs ω hω _, mul_inv_rev,
        ArtinAllFieldsLemmas.SchwartzLiftWellDefined.tensorCoeffAction_mul]
    · rw [h0 g hg, map_zero, h0]
      rintro ⟨ω, hω, j, hj, he⟩
      exact hg ⟨ω, hω, j * (i : G)⁻¹, J.mul_mem hj (J.inv_mem i.2), by rw [← mul_assoc, ← he, mul_inv_cancel_right]⟩

end ArtinAllFieldsProofs.P3_11
