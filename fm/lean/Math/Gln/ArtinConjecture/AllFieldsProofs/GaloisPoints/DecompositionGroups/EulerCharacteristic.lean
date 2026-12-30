import Gln.ArtinConjecture.SolubleLayers.SelmerGroups.LimitFields.Main
import Gln.ArtinConjecture.SolubleLayers.SelmerGroups.Duality.LimitFields
import Gln.ArtinConjecture.SolubleLayers.Algebra.Presentations.Demushkin
import Gln.ArtinConjecture.SolubleLayers.ClassicalTheorems.LocalEulerCharacteristic.CocycleCount
set_option autoImplicit false
set_option maxSynthPendingDepth 3

noncomputable section
namespace ArtinAllFieldsProofs.YLocal
open ArtinSoluble ArtinSoluble.PoitouTate₃ Filter Topology Function
open IsLocalRing (maximalIdeal ResidueField)
variable {p : ℕ} [Fact p.Prime]

theorem exists_smooth_extension_of_subgroup {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [TotallyDisconnectedSpace G]
    {H : Subgroup G} {X : Type} (φ : H → X) (h : ∀ᶠ u in 𝓝 (1 : H), ∀ a, φ (a * u) = φ a) :
    ∃ f : G → X, IsContinuousCochain1 f ∧ ∀ a : H, f a = φ a := by
  rw [nhds_subtype_eq_comap] at h
  obtain ⟨t, ht, hts⟩ := h
  obtain ⟨t', ht', ho, h1⟩ := mem_nhds_iff.1 ht
  obtain ⟨N, hN⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one ho h1
  obtain ⟨r, rf, rH, re⟩ := exists_rep H N
  refine ⟨fun g => φ ⟨r g, rH g⟩, ⟨N, fun a j hj => congrArg φ (Subtype.ext (rf a j hj))⟩, fun a => ?_⟩
  have hu : (a : G)⁻¹ * r a ∈ N.toSubgroup := QuotientGroup.eq.1 (re a a.2).symm
  have := hts (show a⁻¹ * ⟨r a, rH a⟩ ∈ ((↑) : H → G) ⁻¹' t from ht' (hN hu)) a
  rwa [mul_inv_cancel_left] at this

theorem euler {K : LimitField p} {w : Place p} (hw : w ∈ pPlaces p) {Λ : Type} [CommRing Λ] [IsLocalRing Λ]
    [IsNoetherianRing Λ] [Finite (ResidueField Λ)] (hΛ : (p : Λ) ∈ maximalIdeal Λ)
    (χ : w.D.subgroupOf K.toSubgroup →* Λ) (hχ : ∀ j : ℕ, ∀ᶠ g in 𝓝 1, χ g - 1 ∈ maximalIdeal Λ ^ j)
    (ε : w.D.subgroupOf K.toSubgroup → Λ)
    (hε : ∀ (M : Type) [AddCommGroup M] [Module Λ M] [Finite M] (g : w.D.subgroupOf K.toSubgroup) (m : M),
      ε g • m = pmul (eps p g.1.1 : ℤ_[p]) m) :
    Demushkin.Euler (fun g => χ g) ε (w.locDeg K) := by
  classical
  intro M _ _ _
  have : IsTopologicalGroup (𝔾 p) := inferInstance
  let H : Subgroup (𝔾 p) := w.D ⊓ K.toSubgroup
  let toD (a : H) : w.D.subgroupOf K.toSubgroup := ⟨⟨a, a.2.2⟩, a.2.1⟩
  let ofD (a : w.D.subgroupOf K.toSubgroup) : H := ⟨a.1.1, a.2, a.1.2⟩
  have ct : Continuous toD := (continuous_subtype_val.subtype_mk _).subtype_mk _
  obtain ⟨j, hj⟩ := Demushkin.exists_pow_le Λ M
  have hM : ∀ m : M, p ^ j • m = 0 := fun m => by
    rw [← Nat.cast_smul_eq_nsmul Λ, Nat.cast_pow]; exact Module.mem_annihilator.1 (hj (Ideal.pow_mem_pow hΛ j)) m
  have t : IsTorsionKilledByPow p M := ⟨j, hM⟩
  have tA := IsTorsionKilledByPow.zmod (p := p) j
  have tend : Tendsto toD (𝓝 1) (𝓝 1) := ct.tendsto' 1 1 (Subtype.ext (Subtype.ext rfl))
  let act : H → M →+ M := fun a => smulAddHom Λ M (χ (toD a))
  have tm : ∀ a b : H, toD (a * b) = toD a * toD b := fun _ _ => rfl
  have near : ∀ᶠ u in 𝓝 (1 : H), ∀ m : M, χ (toD u) • m = m := (tend.eventually (hχ j)).mono fun u hu m => by
    simpa [sub_smul, sub_eq_zero] using Module.mem_annihilator.1 (hj hu) m
  obtain ⟨ρ, hρ, e⟩ := exists_smooth_extension_of_subgroup (fun a : H => (act a, act a⁻¹)) (by
    filter_upwards [near, (continuous_inv.tendsto' (1 : H) 1 inv_one).eventually near] with u h1 h2 a
    refine Prod.ext (AddMonoidHom.ext fun m => ?_) (AddMonoidHom.ext fun m => ?_)
    · simp [act, tm, mul_smul, h1]
    · simp [act, tm, mul_inv_rev, mul_smul, h2])
  let σ (g : 𝔾 p) : M →+ M := (ρ g).1
  let σ' (g : 𝔾 p) : (M →+ ZMod (p ^ j)) →+ (M →+ ZMod (p ^ j)) :=
    AddMonoidHom.mk' (fun f => (tw (epsL p) (ZMod (p ^ j)) g).comp (f.comp (ρ g).2)) fun _ _ => by ext; simp
  have s1 : ∀ a : H, σ a = act a := fun a => congrArg Prod.fst (e a)
  have s2 : ∀ (a : H) f m, σ' a f m = tw (epsL p) (ZMod (p ^ j)) a.1 (f (χ (toD a⁻¹) • m)) := fun a f m => by
    simp [σ', e a, act]
  have hA : ∀ (g : 𝔾 p) x, tw (epsL p) (ZMod (p ^ j)) g x = pmul (eps p g : ℤ_[p]) x := fun _ _ => rfl
  have : Finite (M →+ ZMod (p ^ j)) := DFunLike.finite _
  have d : PoitouTate₃.IsDual (epsL p) H σ σ' (AddMonoidHom.eval : M →+ (M →+ ZMod (p ^ j)) →+ ZMod (p ^ j)) := by
    refine ⟨⟨‹_›, t, hρ.comp Prod.fst, ⟨fun m => ?_, fun a ha b hb m => ?_⟩⟩,
      ⟨inferInstance, ⟨j, fun f => AddMonoidHom.ext fun m => by simp⟩, ?_, ⟨fun f => ?_, fun a ha b hb f => ?_⟩⟩,
      tA, inferInstance, fun g hg x y => ?_, eq_zero_of_hom hM, fun y h => AddMonoidHom.ext h⟩
    · rw [show (1 : 𝔾 p) = ((1 : H) : 𝔾 p) from rfl, s1]; simp [act, show toD 1 = 1 from rfl]
    · rw [show a * b = ((⟨a, ha⟩ * ⟨b, hb⟩ : H) : 𝔾 p) from rfl, show σ a = _ from s1 ⟨a, ha⟩, show σ b = _ from s1 ⟨b, hb⟩, s1]
      simp only [act, smulAddHom_apply, smul_smul, ← map_mul]
      rfl
    · exact (isContinuousCochain1_twist.comp₂ (hρ.comp Prod.snd) fun a b =>
        AddMonoidHom.mk' (fun f : M →+ ZMod (p ^ j) => a.comp (f.comp b)) fun _ _ => by ext; simp)
    · ext m
      rw [show (1 : 𝔾 p) = ((1 : H) : 𝔾 p) from rfl, s2]
      simp [hA, show toD 1 = 1 from rfl, pmul_one tA]
    · ext m
      rw [show a * b = ((⟨a, ha⟩ * ⟨b, hb⟩ : H) : 𝔾 p) from rfl, s2, show σ' a (σ' b f) m = _ from s2 ⟨a, ha⟩ _ m,
        show σ' b f _ = _ from s2 ⟨b, hb⟩ f _]
      simp only [smul_smul, ← map_mul χ, ← tm, ← mul_inv_rev]
      simp [hA, pmul_mul tA]
    · show σ' g y (σ g x) = _
      rw [show σ' g y _ = _ from s2 ⟨g, hg⟩ y _, show σ g = _ from s1 ⟨g, hg⟩]
      simp [act, smul_smul, ← map_mul, ← tm, show toD 1 = 1 from rfl]
  have E := eulerL w d
  rw [Dual.pDeg, if_pos hw, add_comm 1] at E
  have h0 : Nat.card (H0 σ' H) = (Demushkin.rel M (fun g => χ g) ε).index := by
    rw [AddSubgroup.index_eq_card, ← LocEuler.card_hom_zmod (M := M ⧸ Demushkin.rel M (fun g => χ g) ε) (n := p ^ j)
      (QuotientAddGroup.mk_surjective.forall.2 fun m => congrArg QuotientAddGroup.mk (hM m))]
    have hk : ∀ f : M →+ ZMod (p ^ j), f ∈ H0 σ' H ↔ Demushkin.rel M (fun g => χ g) ε ≤ f.ker := fun f => by
      rw [Demushkin.rel, AddSubgroup.closure_le, Set.range_subset_iff]
      constructor
      · rintro hf ⟨a, m⟩
        have := DFunLike.congr_fun (hf _ (ofD a).2) (χ a • m)
        rw [s2, hA] at this
        simp only [SetLike.mem_coe, AddMonoidHom.mem_ker, map_sub, hε, map_pmul t tA, sub_eq_zero]
        refine this.symm.trans ?_
        rw [show toD (ofD a)⁻¹ = a⁻¹ from rfl, smul_smul, ← map_mul, inv_mul_cancel, map_one, one_smul]
      · intro hf a ha
        ext m
        have := hf (toD ⟨a, ha⟩, χ (toD (⟨a, ha⟩ : H)⁻¹) • m)
        simp only [SetLike.mem_coe, AddMonoidHom.mem_ker, map_sub, hε, map_pmul t tA, sub_eq_zero] at this
        rw [s2 ⟨a, ha⟩ f m, hA]
        refine this.symm.trans ?_
        simp [smul_smul, ← map_mul, ← tm, show toD 1 = 1 from rfl]
    exact Nat.card_congr ⟨fun f => QuotientAddGroup.lift _ f.1 ((hk _).1 f.2), fun f => ⟨f.comp (QuotientAddGroup.mk' _),
      (hk _).2 fun m hm => by simp [(QuotientAddGroup.eq_zero_iff m).2 hm]⟩, fun _ => rfl, fun _ => by ext; rfl⟩
  rw [h0] at E
  rw [← E]
  have cof : Continuous ofD := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
  refine Nat.card_eq_of_bijective (fun h => ⟨fun a : H => h.1 (toD a), ?_⟩) ⟨fun h k e => ?_, ?_⟩
  · obtain ⟨c, l⟩ := h.2
    have h1 : h.1 1 = 0 := by simpa using c 1 1
    obtain ⟨f, sf, ef⟩ := exists_smooth_extension_of_subgroup (fun a : H => h.1 (toD a)) (by
      filter_upwards [tend.eventually (l.eventually_eq 1)] with u hu a
      rw [tm, c, hu, h1, smul_zero, add_zero])
    refine ⟨f, ⟨sf, fun a ha b hb => ?_⟩, funext ef⟩
    rw [show a * b = ((⟨a, ha⟩ * ⟨b, hb⟩ : H) : 𝔾 p) from rfl, ef, show f a = _ from ef ⟨a, ha⟩, show f b = _ from ef ⟨b, hb⟩,
      show σ a = _ from s1 ⟨a, ha⟩, tm, c]
    rfl
  · exact Subtype.ext (funext fun a => congrFun (congrArg Subtype.val e) (ofD a))
  · rintro ⟨_, f, z, rfl⟩
    refine ⟨⟨fun a => f (ofD a), fun a b => ?_, z.sm.isLocallyConstant.comp_continuous (continuous_subtype_val.comp cof)⟩, rfl⟩
    have := z.cyc _ (ofD a).2 _ (ofD b).2
    rwa [s1] at this
end ArtinAllFieldsProofs.YLocal
