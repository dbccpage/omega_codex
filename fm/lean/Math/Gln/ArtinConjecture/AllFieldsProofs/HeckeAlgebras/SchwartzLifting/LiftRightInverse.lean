import Gln.ArtinConjecture.AllFieldsProofs.HeckeAlgebras.SchwartzLifting.LiftStatements
set_option autoImplicit false
open scoped Pointwise TensorProduct Topology
open Filter
noncomputable section
namespace ArtinAllFieldsLemmas.ProjectionCompLift
open ArtinAllFieldsProofs.P3_11

variable {G : Type} [Group G]

theorem norm_pow {N : Subgroup G} {t : G} (h : ∀ n, n ∈ N ↔ t * n * t⁻¹ ∈ N) (l : ℕ) :
    ∀ n, n ∈ N ↔ t ^ l * n * (t ^ l)⁻¹ ∈ N := by
  induction l with
  | zero => intro n; simp
  | succ k ih =>
    intro n
    rw [ih n, h]
    simp only [pow_succ', mul_inv_rev, mul_assoc]

theorem shift {g ω n a b m T : G} (hc : Commute T b) (hx : g * T * n = ω * T * (a * b * m)) :
    g * (T * (n * m⁻¹) * T⁻¹) = ω * (T * a * T⁻¹) * b := by
  have e : T⁻¹ * b = b * T⁻¹ := hc.inv_left.eq
  calc g * (T * (n * m⁻¹) * T⁻¹) = g * T * n * (m⁻¹ * T⁻¹) := by group
    _ = ω * T * (a * b * m) * (m⁻¹ * T⁻¹) := by rw [hx]
    _ = ω * T * a * (b * T⁻¹) := by group
    _ = ω * (T * a * T⁻¹) * b := by rw [← e]; group

variable [TopologicalSpace G]

theorem unif [IsTopologicalGroup G] {M : Type} {φ : G → M} (hφ : IsLocallyConstant φ) {Ω : Set G} (hΩ : IsCompact Ω) :
    ∀ᶠ u in 𝓝 (1 : G), ∀ ω ∈ Ω, φ (ω * u) = φ ω := by
  refine hΩ.eventually_forall_of_forall_eventually fun ω _ => ?_
  have h1 : IsLocallyConstant fun z : G × G => φ (z.2 * z.1) :=
    hφ.comp_continuous (continuous_snd.mul continuous_fst)
  have h2 : IsLocallyConstant fun z : G × G => φ z.2 := hφ.comp_continuous continuous_snd
  have h3 : IsLocallyConstant fun z : G × G => φ (z.2 * z.1) = φ z.2 := h1.comp₂ h2 (fun x y => x = y)
  exact (h3.eventually_eq (1, ω)).mono fun z hz => by simpa using hz

end ArtinAllFieldsLemmas.ProjectionCompLift

namespace ArtinAllFieldsLemmas.ProjectionCompLift
open ArtinAllFieldsProofs.P3_11

theorem main {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G] (p : ℕ)
    {O V M : Type} [CommRing O] [AddCommGroup V] [Module O V] [AddCommGroup M] [Module O M]
    (N J Jm J0 : Subgroup G) (t : G) (σ : Representation O J V) (hJm : Jm ≤ J) (hJ0 : J0 ≤ J)
    (lam : J0 →* Oˣ) (v : V) (ell : V →ₗ[O] O) (H : SchwartzLifting.Hyp p N J Jm J0 t σ hJm hJ0 lam v ell)
    (Ω : Set G) (hΩ : IsCompact Ω) (φ : G → M) (hφ : φ ∈ SchwartzModule.sub M N J0 lam)
    (hsupp : ∀ x, φ x ≠ 0 → x ∈ Ω * (N : Set G)) :
    ∀ᶠ l in atTop, SchwartzLifting.e N J t l ell (SchwartzLifting.s J σ v t l Ω φ) = φ := by
  obtain ⟨hN, hT, hlc, -⟩ := hφ
  have hJ1 : (J : Set G) ∈ 𝓝 (1 : G) := H.openJ.mem_nhds J.one_mem
  let C : Set G := (N : Set G) ∩ ((J : Set G) * Ω⁻¹ * Ω * (J : Set G))
  have hC : IsCompact C :=
    (((H.compactJ.mul hΩ.inv).mul hΩ).mul H.compactJ).inter_left H.closedN
  filter_upwards [H.conj_Jm_tendsto_one _ (unif hlc hΩ), H.conj_Jm_tendsto_one _ hJ1,
    H.contrN C Set.inter_subset_left hC _ hJ1] with l hl1 hl2 hl3
  have hpow := norm_pow H.normN l
  have hcomm : ∀ b ∈ J0, Commute (t ^ l) b := fun b hb => Commute.pow_left (H.commJ0 b hb) l
  have key : ∀ g n : G, n ∈ N → ∀ ω ∈ Ω, ∀ j : J, g * t ^ l * n = ω * t ^ l * (j : G) →
      SchwartzLifting.ellTensorId ell (SchwartzLifting.tensorCoeffAction J σ j⁻¹ (v ⊗ₜ[O] φ ω)) = φ g := by
    intro g n hn ω hω j hx
    obtain ⟨a, ha, b, hb, m, hm, hj⟩ := H.prod _ j.2
    rw [hj] at hx
    have hjJ : j = Subgroup.inclusion hJm ⟨a, ha⟩ * Subgroup.inclusion hJ0 ⟨b, hb⟩ * ⟨m, hm.1⟩ :=
      Subtype.ext hj
    have h1 : φ g = ((lam ⟨b, hb⟩ : Oˣ) : O) • φ ω := by
      rw [← hl1 a ha ω hω, ← hT _ ⟨b, hb⟩, ← shift (hcomm b hb) hx,
        hN g _ ((hpow _).1 (N.mul_mem hn (N.inv_mem hm.2)))]
    have h2 : ell (σ j⁻¹ v) = ((lam ⟨b, hb⟩ : Oˣ) : O) := by
      have ha' : σ (Subgroup.inclusion hJm ⟨a, ha⟩)⁻¹ v = v := by
        simpa using H.vectorFixed (⟨a, ha⟩⁻¹ : Jm)
      have hm' : ∀ x, ell (σ (⟨m, hm.1⟩ : J)⁻¹ x) = ell x :=
        LinearMap.congr_fun (H.functional_invariant (⟨m, hm.1⟩ : J)⁻¹ (N.inv_mem hm.2))
      rw [hjJ, mul_inv_rev, mul_inv_rev, map_mul, map_mul, Module.End.mul_apply, Module.End.mul_apply,
        hm', ha', H.vector_character ⟨b, hb⟩, map_smul, H.functional_apply_eq_one, smul_eq_mul, mul_one]
    rw [h1, ← h2]
    simp [SchwartzLifting.ellTensorId, SchwartzLifting.tensorCoeffAction]
  funext g
  unfold SchwartzLifting.e
  have term : ∀ c : N ⧸ J.subgroupOf N,
      (∃ ω ∈ Ω, ∃ j ∈ J, g * t ^ l * ((Quotient.out c : N) : G) = ω * t ^ l * j) →
      SchwartzLifting.ellTensorId ell (SchwartzLifting.s J σ v t l Ω φ (g * t ^ l * ((Quotient.out c : N) : G))) = φ g := by
    intro c h
    rw [SchwartzLifting.s, dif_pos h]
    exact key g _ (Quotient.out c).2 _ h.choose_spec.1 _ h.choose_spec.2.choose_spec.2
  have off : ∀ c : N ⧸ J.subgroupOf N,
      ¬ (∃ ω ∈ Ω, ∃ j ∈ J, g * t ^ l * ((Quotient.out c : N) : G) = ω * t ^ l * j) →
      SchwartzLifting.ellTensorId ell (SchwartzLifting.s J σ v t l Ω φ (g * t ^ l * ((Quotient.out c : N) : G))) = 0 := by
    intro c h
    rw [SchwartzLifting.s, dif_neg h, map_zero]
  by_cases hg : φ g = 0
  · rw [hg]
    refine finsum_eq_zero_of_forall_eq_zero fun c => ?_
    by_cases h : ∃ ω ∈ Ω, ∃ j ∈ J, g * t ^ l * ((Quotient.out c : N) : G) = ω * t ^ l * j
    · rw [term c h, hg]
    · exact off c h
  · obtain ⟨ω, hω, n0, hn0, hgo⟩ := Set.mem_mul.1 (hsupp g hg)
    have hn : (t ^ l)⁻¹ * n0⁻¹ * t ^ l ∈ N := (hpow _).2 (by
      simpa [mul_assoc] using N.inv_mem hn0)
    let c0 : N ⧸ J.subgroupOf N := QuotientGroup.mk ⟨_, hn⟩
    obtain ⟨k, hk⟩ := QuotientGroup.mk_out_eq_mul (J.subgroupOf N) (⟨_, hn⟩ : N)
    have e0 : g * t ^ l * ((Quotient.out c0 : N) : G) = ω * t ^ l * ((k : N) : G) := by
      show g * t ^ l * ((Quotient.out (QuotientGroup.mk (⟨_, hn⟩ : N) : N ⧸ J.subgroupOf N) : N) : G) = _
      rw [hk, ← hgo, Subgroup.coe_mul]
      group
    have h0 : ∃ ω ∈ Ω, ∃ j ∈ J, g * t ^ l * ((Quotient.out c0 : N) : G) = ω * t ^ l * j :=
      ⟨ω, hω, _, Subgroup.mem_subgroupOf.1 k.2, e0⟩
    rw [finsum_eq_single _ c0 fun c hc => off c fun h => hc ?_, term c0 h0]
    obtain ⟨ω', hω', j', hj', e'⟩ := h
    obtain ⟨a, ha, b, hb, m, hm, rfl⟩ := H.prod _ hj'
    obtain ⟨a₀, ha₀, b₀, hb₀, m₀, hm₀, hk₀⟩ := H.prod _ (Subgroup.mem_subgroupOf.1 k.2)
    rw [hk₀] at e0
    rw [← QuotientGroup.out_eq' c, ← QuotientGroup.out_eq' c0, QuotientGroup.eq, Subgroup.mem_subgroupOf,
      Subgroup.coe_mul, Subgroup.coe_inv]
    generalize ((Quotient.out c : N) : G) = n, (Quotient.out c : N).2 = hnN at e' ⊢
    generalize ((Quotient.out c0 : N) : G) = n', (Quotient.out c0 : N).2 = hnN' at e0 ⊢
    have s1 := shift (hcomm b hb) e'
    have s2 := shift (hcomm b₀ hb₀) e0
    have hd : (n * m⁻¹)⁻¹ * (n' * m₀⁻¹) ∈ N :=
      N.mul_mem (N.inv_mem (N.mul_mem hnN (N.inv_mem hm.2))) (N.mul_mem hnN' (N.inv_mem hm₀.2))
    have hc' : t ^ l * ((n * m⁻¹)⁻¹ * (n' * m₀⁻¹)) * (t ^ l)⁻¹ ∈ C := by
      refine ⟨(hpow _).1 hd, ?_⟩
      have : t ^ l * ((n * m⁻¹)⁻¹ * (n' * m₀⁻¹)) * (t ^ l)⁻¹
          = (b⁻¹ * (t ^ l * a * (t ^ l)⁻¹)⁻¹) * ω'⁻¹ * ω * ((t ^ l * a₀ * (t ^ l)⁻¹) * b₀) := by
        calc _ = (g * (t ^ l * (n * m⁻¹) * (t ^ l)⁻¹))⁻¹ * (g * (t ^ l * (n' * m₀⁻¹) * (t ^ l)⁻¹)) := by group
          _ = _ := by rw [s1, s2]; group
      rw [this]
      exact Set.mul_mem_mul (Set.mul_mem_mul (Set.mul_mem_mul
        (J.mul_mem (J.inv_mem (hJ0 hb)) (J.inv_mem (hl2 a ha))) (Set.inv_mem_inv.2 hω')) hω)
        (J.mul_mem (hl2 a₀ ha₀) (hJ0 hb₀))
    have hd' : (n * m⁻¹)⁻¹ * (n' * m₀⁻¹) ∈ J := by simpa [mul_assoc] using hl3 _ hc'
    have := J.mul_mem (J.mul_mem (J.inv_mem hm.1) hd') hm₀.1
    simpa [mul_assoc] using this

end ArtinAllFieldsLemmas.ProjectionCompLift

namespace ArtinAllFieldsProofs.P3_11

theorem projectionLiftEqSelf_holds : ArtinAllFieldsProofs.P3_11.ProjectionLiftEqSelf := by
  unfold ArtinAllFieldsProofs.P3_11.ProjectionLiftEqSelf
  intro _ G _ _ _ _ p _ O V M _ _ _ _ _ _ N J Jm J0 t σ hJm hJ0 lam v ell H _ Ω hΩ φ hφ hs
  exact ArtinAllFieldsLemmas.ProjectionCompLift.main p N J Jm J0 t σ hJm hJ0 lam v ell H Ω hΩ φ hφ hs

end ArtinAllFieldsProofs.P3_11
