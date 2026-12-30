import Gln.ArtinConjecture.SolubleLayers.SelmerGroups.Chebotarev.OpenSubgroups
import Gln.ArtinConjecture.SolubleLayers.SelmerGroups.LimitFields.Places
noncomputable section
namespace ArtinSoluble.Cheb
open Filter Topology
variable {p : ℕ}

theorem ae_ge (n : ℕ) : ∀ᶠ m in (NatHyperfilter : Filter ℕ), n ≤ m :=
  Nat.hyperfilter_le_atTop (eventually_ge_atTop n)

theorem saturation {α : Type*} [Nonempty α] (P : ℕ → ℕ → α → Prop)
    (h : ∀ n, ∀ᶠ m in NatHyperfilter, ∃ x, ∀ i < n, P i m x) : ∃ s : ℕ → α, ∀ i, ∀ᶠ m in NatHyperfilter, P i m (s m) := by
  classical
  have : ∀ m, ∃ x, ∀ i < Nat.findGreatest (fun n => ∃ x, ∀ i < n, P i m x) m, P i m x := fun m =>
    Nat.findGreatest_spec (P := fun n => ∃ x, ∀ i < n, P i m x) (Nat.zero_le m) (by simp)
  choose s hs using this
  refine ⟨s, fun i => ?_⟩
  filter_upwards [h (i + 1), ae_ge (i + 1)] with m h1 h2
  exact hs m i (Nat.le_findGreatest h2 h1)

theorem ae_bdd {B : ℕ} {P : ℕ → ℕ → Prop} (h : ∀ᶠ m in NatHyperfilter, ∃ k ≤ B, P k m) :
    ∃ k, ∀ᶠ m in NatHyperfilter, P k m :=
  ((Ultrafilter.eventually_exists_mem_iff (Set.finite_Iic B)).1 h).imp fun _ h => h.2

theorem exists_le (K : LimitField p) : ∃ M : GaloisSeq p, M.field ≤ K :=
  GaloisSeq.exists_field_subset K.mem_nhds_one

theorem approx_nhds (g : 𝔾 p) {V : Set (𝔾 p)} (h : V ∈ 𝓝 1) : ∃ s, (ofSeq p s)⁻¹ * g ∈ V :=
  (denseRange_ofSeq p).mem_nhds (x := g) (s := (fun x => x⁻¹ * g) ⁻¹' V)
    (Continuous.tendsto' (f := fun x : 𝔾 p => x⁻¹ * g) (by fun_prop) g 1 (inv_mul_cancel g) h)

theorem approx (g : 𝔾 p) (K : LimitField p) : ∃ s, (ofSeq p s)⁻¹ * g ∈ K :=
  approx_nhds g K.mem_nhds_one

theorem approx_countable (g : 𝔾 p) (M : ℕ → GaloisSeq p) :
    ∃ s, ∀ i, (ofSeq p s)⁻¹ * g ∈ (M i).field := by
  choose t ht using fun i => approx g (M i).field
  obtain ⟨s, hs⟩ := saturation (fun i m (x : GQ) => x⁻¹ * t i m ∈ (M i).U m) fun n => by
    obtain ⟨s, hs⟩ := approx_nhds g (V := ⋂ i ∈ Set.Iio n, (M i).field)
      ((biInter_mem (Set.finite_Iio n)).2 fun i _ => (M i).field.mem_nhds_one)
    refine ((Set.finite_Iio n).eventually_all.2 fun i hi =>
      ((M i).ofSeq_mem_field (s⁻¹ * t i)).1 ?_).mono fun m hm => ⟨s m, hm⟩
    have h1 : (ofSeq p s)⁻¹ * g ∈ (M i).field := Set.mem_iInter₂.1 hs i hi
    simpa [mul_assoc] using mul_mem h1 (inv_mem (ht i))
  refine ⟨s, fun i => ?_⟩
  simpa [mul_assoc] using mul_mem (((M i).ofSeq_mem_field (s⁻¹ * t i)).2 (hs i)) (ht i)

theorem mem_limSub {U : ℕ → Subgroup GQ} {s : ℕ → GQ} (h : ∀ᶠ m in NatHyperfilter, s m ∈ U m) :
    ofSeq p s ∈ limSub p U := Subgroup.le_topologicalClosure _ ⟨s, h, rfl⟩

theorem limSub_le {U : ℕ → Subgroup GQ} {M : GaloisSeq p} (h : ∀ᶠ m in NatHyperfilter, U m ≤ M.U m) :
    limSub p U ≤ M.field := by
  refine Subgroup.topologicalClosure_minimal _ ?_ M.field.isClosed
  rintro _ ⟨s, hs, rfl⟩
  exact (M.ofSeq_mem_field s).2 ((h.and hs).mono fun m h => h.1 h.2)

theorem mem_closure_iff {A : Set (𝔾 p)} {g : 𝔾 p} :
    g ∈ closure A ↔ ∀ M : GaloisSeq p, ∃ a ∈ A, a⁻¹ * g ∈ M.field := by
  rw [mem_closure_iff_nhds]
  refine ⟨fun h M => ?_, fun h V hV => ?_⟩
  · obtain ⟨a, h1, h2⟩ := h ((fun x => x⁻¹ * g) ⁻¹' M.field)
      (Continuous.tendsto' (f := fun x : 𝔾 p => x⁻¹ * g) (by fun_prop) g 1 (inv_mul_cancel g) M.field.mem_nhds_one)
    exact ⟨a, h2, h1⟩
  · obtain ⟨M, hM⟩ := GaloisSeq.exists_field_subset (V := (fun x => g * x⁻¹) ⁻¹' V)
      (Continuous.tendsto' (f := fun x : 𝔾 p => g * x⁻¹) (by fun_prop) 1 g (by simp) hV)
    obtain ⟨a, h1, h2⟩ := h M
    exact ⟨a, by simpa using hM h2, h1⟩

theorem approx_limSub {U : ℕ → Subgroup GQ} {g : 𝔾 p} (h : g ∈ limSub p U) (K : LimitField p) :
    ∃ s : ℕ → GQ, (∀ᶠ m in NatHyperfilter, s m ∈ U m) ∧ (ofSeq p s)⁻¹ * g ∈ K := by
  obtain ⟨M, hM⟩ := exists_le K
  obtain ⟨_, ⟨s, hs, rfl⟩, h2⟩ := mem_closure_iff.1 h M
  exact ⟨s, hs, hM h2⟩

theorem chebotarev_seq (g : 𝔾 p) {𝓕 : Set (LimitField p)} (h𝓕 : 𝓕.Countable) (b : ℕ → ℕ) :
    ∃ (v : ℕ → QPlace) (s : ℕ → GQ), (∀ m, b m < (v m).char) ∧ (∀ m, (v m).IsFrob (s m)) ∧
      ∀ K ∈ 𝓕, ∃ M : GaloisSeq p, M.field ≤ K ∧ (Place.ofSeq p v).I ≤ M.field ∧
        (ofSeq p s)⁻¹ * g ∈ M.field := by
  obtain ⟨K, hK⟩ := Set.countable_iff_exists_subset_range.1 h𝓕
  choose M hM using fun i => exists_le (K i)
  obtain ⟨t, ht⟩ := approx_countable g M
  choose v hb hI hF using fun m => GQ.chebotarev (U := ⨅ i : Fin m, (M i).U m)
    (by rw [Subgroup.coe_iInf]; exact isOpen_iInter_of_finite fun i => (M i).isOpen m) (t m) (b m)
  choose s hs using fun m => (v m).exists_isFrob
  refine ⟨v, s, hb, hs, fun L hL => ?_⟩
  obtain ⟨i, rfl⟩ := hK hL
  have hle : ∀ᶠ m in NatHyperfilter, ⨅ j : Fin m, (M j).U m ≤ (M i).U m :=
    (ae_ge (i + 1)).mono fun m hm => iInf_le (fun j : Fin m => (M j).U m) ⟨i, hm⟩
  refine ⟨M i, hM i, ?_, ?_⟩
  · rw [Place.I_ofSeq]; exact limSub_le (hle.mono fun m hm => (hI m _ rfl).trans hm)
  · simpa [mul_assoc] using mul_mem (((M i).ofSeq_mem_field (s⁻¹ * t)).2
      (hle.mono fun m hm => hm (hF m _ (hs m)))) (ht i)

theorem exists_index_prime {G : Type*} [Group G] [hp : Fact p.Prime] (L H : Subgroup G) [L.Normal]
    [L.FiniteIndex] (hL : ∀ g : G, ∃ n : ℕ, g ^ p ^ n ∈ L) (hle : L ≤ H) (hH : H ≠ ⊤) :
    ∃ U : Subgroup G, H ≤ U ∧ U.Normal ∧ U.index = p := by
  have hP : IsPGroup p (G ⧸ L) := fun g => by
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective g
    exact (hL g).imp fun n hn => (QuotientGroup.eq_one_iff _).2 hn
  obtain ⟨n, hn⟩ := hP.exists_card_eq
  obtain ⟨k, hk⟩ := (hP.to_subgroup (H.map (QuotientGroup.mk' L))).exists_card_eq
  have hkn : k < n := not_le.1 fun h => hH (by
    rw [← Subgroup.comap_map_eq_self (f := QuotientGroup.mk' L) (H := H) (by simpa using hle),
      Subgroup.eq_top_of_le_card (H.map _) (by rw [hn, hk]; exact Nat.pow_le_pow_right hp.out.pos h)]
    rfl)
  obtain ⟨n, rfl⟩ : ∃ j, n = j + 1 := ⟨n - 1, by omega⟩
  obtain ⟨U, hU, hHU⟩ := Sylow.exists_subgroup_card_pow_prime_le p (m := n)
    (hn ▸ pow_dvd_pow p n.le_succ) _ hk (by omega)
  have hi : U.index = p := by
    have := U.card_mul_index
    rw [hU, hn, pow_succ] at this
    exact Nat.eq_of_mul_eq_mul_left (pow_pos hp.out.pos n) this
  have : U.Normal := Subgroup.normal_of_index_eq_minFac_card (by
    rw [hi, hn, hp.out.pow_minFac n.succ_ne_zero])
  exact ⟨U.comap (QuotientGroup.mk' L), Subgroup.map_le_iff_le_comap.1 hHU, inferInstance,
    (U.index_comap_of_surjective (QuotientGroup.mk'_surjective L)).trans hi⟩

end ArtinSoluble.Cheb
