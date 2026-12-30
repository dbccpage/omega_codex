import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GenusZeroGluing.MarkedExtensions.Devissage

namespace AbsoluteGrothendieck.ThricePuncturedLine
open AbsoluteGrothendieck.GenusZeroProLGluing Filter Topology
variable {l : ℕ} [Fact l.Prime]

theorem padicInt_eq_zero_of_forall_pow_dvd₁₁ {a : ℤ_[l]} (h : ∀ n : ℕ, ∃ c : ℤ_[l], a = (l : ℤ_[l]) ^ n * c) : a = 0 := by
  refine PadicInt.ext_of_toZModPow.1 fun k => ?_
  obtain ⟨c, rfl⟩ := h k
  rw [map_mul, map_pow, map_natCast, ← Nat.cast_pow, ZMod.natCast_self, zero_mul, map_zero]

theorem pow_succ_dvd_pow_pow_sub_one {u : ℤ_[l]} (h : (l : ℤ_[l]) ∣ u - 1) (n : ℕ) : (l : ℤ_[l]) ^ (n + 1) ∣ u ^ l ^ n - 1 := by
  have := dvd_sub_pow_of_dvd_sub h n
  rwa [one_pow] at this

variable {A : Type} [Group A] {w : A →* ℤ_[l]ˣ} {J : ℕ → Subgroup A} {I : ℕ → Type}
  {φ : ∀ m : ℕ, I m → A → ℤ_[l]} {G : Type} [Group G]

theorem filtration_coord_pow (hF : Filt l w J I φ) {m : ℕ} (hm : 1 ≤ m) (i : I m) {a : A} (ha : a ∈ J m) (n : ℕ) :
    φ m i (a ^ n) = n * φ m i a := by
  induction n with
  | zero =>
    have h1 := (hF.2.2.2 m hm).2.1 i 1 (J m).one_mem 1 (J m).one_mem
    rw [one_mul] at h1
    rw [pow_zero, left_eq_add.1 h1]; simp
  | succ n ih => rw [pow_succ, (hF.2.2.2 m hm).2.1 i _ ((J m).pow_mem ha n) a ha, ih]; push_cast; ring

theorem map_eq_one_of_divisible_of_filtration (hF : Filt l w J I φ) (ρ : G →* A) {T : Set G} (hT : ∀ t ∈ T, ∃ s ∈ T, t = s ^ l)
    (hw : ∀ t ∈ T, (l : ℤ_[l]) ∣ (w (ρ t) : ℤ_[l]) - 1) : ∀ t ∈ T, ρ t = 1 := by
  have hn : ∀ n : ℕ, ∀ t ∈ T, ∃ s ∈ T, t = s ^ l ^ n := fun n => by
    induction n with
    | zero => exact fun t ht => ⟨t, ht, by simp⟩
    | succ n ih =>
      intro t ht
      obtain ⟨s, hs, rfl⟩ := ih t ht
      obtain ⟨s', hs', rfl⟩ := hT s hs
      exact ⟨s', hs', by rw [← pow_mul, pow_succ']⟩
  have key : ∀ m : ℕ, 1 ≤ m → ∀ t ∈ T, ρ t ∈ J m := fun m hm => by
    induction m, hm using Nat.le_induction with
    | base =>
      intro t ht
      rw [hF.1, MonoidHom.mem_ker]
      refine Units.ext (sub_eq_zero.1 (padicInt_eq_zero_of_forall_pow_dvd₁₁ fun n => ?_))
      obtain ⟨s, hs, rfl⟩ := hn n t ht
      rw [map_pow, map_pow, Units.val_pow_eq_pow_val]
      exact (pow_dvd_pow _ n.le_succ).trans (pow_succ_dvd_pow_pow_sub_one (hw s hs) n)
    | succ m hm ih =>
      intro t ht
      refine ((hF.2.2.2 m hm).1 _).2 ⟨ih t ht, fun i => padicInt_eq_zero_of_forall_pow_dvd₁₁ fun n => ?_⟩
      obtain ⟨s, hs, rfl⟩ := hn n t ht
      exact ⟨_, by rw [map_pow, filtration_coord_pow hF hm i (ih s hs)]; push_cast; rfl⟩
  exact fun t ht => hF.2.2.1 _ fun m hm => key m hm t ht

variable [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G]

theorem exists_divisible_subset_closure_zpowers (σ : G) : ∃ T : Set G, (∀ t ∈ T, ∃ s ∈ T, t = s ^ l) ∧ T ⊆ (Subgroup.zpowers σ).topologicalClosure ∧
    ∀ V : Subgroup G, IsOpen (V : Set G) → T ⊆ V → V.Normal → ∃ a : ℕ, σ ^ l ^ a ∈ V := by
  let C : ℕ → Set G := fun a => (fun x : G => x ^ l ^ a) '' ((Subgroup.zpowers σ).topologicalClosure : Set G)
  have hK : IsCompact ((Subgroup.zpowers σ).topologicalClosure : Set G) :=
    (Subgroup.isClosed_topologicalClosure _).isCompact
  have hC : ∀ a, IsCompact (C a) := fun a => hK.image (continuous_pow _)
  have hd : ∀ a, C (a + 1) ⊆ C a := by
    rintro a _ ⟨x, hx, rfl⟩
    exact ⟨x ^ l, Subgroup.pow_mem _ hx l, by simp only [← pow_mul, pow_succ']⟩
  refine ⟨⋂ a, C a, fun t ht => ?_, fun t ht => ?_, fun V hV hT hN => ?_⟩
  · have hcl : IsClosed {s : G | t = s ^ l} := isClosed_eq continuous_const (continuous_pow _)
    obtain ⟨s, hs⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
      (fun a => C a ∩ {s : G | t = s ^ l}) (fun a => Set.inter_subset_inter_left _ (hd a)) (fun a => by
        obtain ⟨x, hx, e⟩ := Set.mem_iInter.1 ht (a + 1)
        exact ⟨x ^ l ^ a, ⟨x, hx, rfl⟩, by rw [← e]; simp only [Set.mem_setOf_eq, ← pow_mul, pow_succ]⟩)
      ((hC 0).inter_right hcl) fun a => (hC a).isClosed.inter hcl
    exact ⟨s, Set.mem_iInter.2 fun a => (Set.mem_iInter.1 hs a).1, (Set.mem_iInter.1 hs 0).2⟩
  · obtain ⟨x, hx, e⟩ := Set.mem_iInter.1 ht 0
    rw [← e]; exact Subgroup.pow_mem _ hx _
  · by_contra hne
    push Not at hne
    obtain ⟨s, hs⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
      (fun a => C a ∩ (V : Set G)ᶜ) (fun a => Set.inter_subset_inter_left _ (hd a))
      (fun a => ⟨σ ^ l ^ a, ⟨σ, Subgroup.le_topologicalClosure _ (Subgroup.mem_zpowers σ), rfl⟩, hne a⟩)
      ((hC 0).inter_right hV.isClosed_compl) fun a => (hC a).isClosed.inter hV.isClosed_compl
    exact (Set.mem_iInter.1 hs 0).2 (hT (Set.mem_iInter.2 fun a => (Set.mem_iInter.1 hs a).1))

theorem relIndex_eq_prime_pow_of_ker_inf_ker_le (hF : Filt l w J I φ) (ρ ρ' : G →* A) {H : Subgroup G} (hH : IsClosed (H : Set G))
    (hw : ∀ t ∈ H, (l : ℤ_[l]) ∣ (w (ρ t) : ℤ_[l]) - 1) (hw' : ∀ t ∈ H, (l : ℤ_[l]) ∣ (w (ρ' t) : ℤ_[l]) - 1)
    (V : Subgroup G) (hN : V.Normal) (hV : IsOpen (V : Set G)) (h : ρ.ker ⊓ ρ'.ker ≤ V) :
    ∃ a : ℕ, V.relIndex H = l ^ a := by
  have : Finite (G ⧸ V) := Subgroup.quotient_finite_of_isOpen V hV
  have : V.FiniteIndex := Subgroup.finiteIndex_of_finite_quotient
  have : (V.subgroupOf H).FiniteIndex := Subgroup.instFiniteIndex_subgroupOf _ _
  have hp : IsPGroup l (H ⧸ V.subgroupOf H) := fun g => by
    obtain ⟨σ, rfl⟩ := QuotientGroup.mk_surjective g
    obtain ⟨T, h1, h2, h3⟩ := exists_divisible_subset_closure_zpowers (l := l) (σ : G)
    have h4 : ∀ t ∈ T, t ∈ H := fun t ht =>
      Subgroup.topologicalClosure_minimal _ ((Subgroup.zpowers_le).2 σ.2) hH (h2 ht)
    obtain ⟨a, ha⟩ := h3 V hV (fun t ht => h ⟨map_eq_one_of_divisible_of_filtration hF ρ h1 (fun t ht => hw t (h4 t ht)) t ht,
      map_eq_one_of_divisible_of_filtration hF ρ' h1 (fun t ht => hw' t (h4 t ht)) t ht⟩) hN
    exact ⟨a, by rw [← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff]; exact ha⟩
  exact IsPGroup.iff_card.1 hp

end AbsoluteGrothendieck.ThricePuncturedLine
