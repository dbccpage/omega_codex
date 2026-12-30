import Gln.ArtinConjecture.AllFields.PatchedComplexes.OneModule.Bockstein
import Gln.ArtinConjecture.AllFields.PatchedComplexes.OneModule.ExactPairs
namespace ArtinAllFields.CyclicPatchedModules.OneModule₂
open Ideal IsLocalRing
variable {A : Type} [CommRing A] {r p q : ℕ} {X : Cx A} {u dL : Fin (r + 1) → A}
  {σ a₀ a : Fin (r + 1)} {i j k : ℤ} {𝔰 𝔞 b c : Ideal A} {κ : Cap r → Mat X X} {v w : X.X k}

structure Gen (b 𝔞 : Ideal A) (v : X.X k) : Prop where
  mem : v ∈ cyc X b k
  gen : ∀ y ∈ cyc X b k, ∃ a : A, y - a • v ∈ boundary₂ X b k
  ann : ∀ a : A, a • v ∈ boundary₂ X b k ↔ a ∈ 𝔞

theorem Gen.le (g : Gen b 𝔞 v) (g' : Gen b 𝔰 w) : 𝔞 ≤ 𝔰 := fun a ha => by
  obtain ⟨c, hc⟩ := g.gen w g'.mem
  exact (g'.ann a).1 (by by_mem add_mem (sc a hc) (sc c ((g.ann a).2 ha)))

theorem Gen.fine (g : Gen ⊥ 𝔞 v) (f : Fine X k b) : Gen b (𝔞 ⊔ b) v where
  mem := Zmono bot_le g.mem
  gen y hy := by
    obtain ⟨z, hz, w, hw, rfl⟩ := Submodule.mem_sup.1 (f.surj k le_rfl hy)
    obtain ⟨a, ha⟩ := g.gen z hz
    exact ⟨a, by by_mem add_mem hw (boundaries_mono bot_le ha)⟩
  ann a := by
    refine ⟨fun H => ?_, fun H => ?_⟩
    · obtain ⟨z, hz, w, hw, e⟩ := Submodule.mem_sup.1 (f.inj k le_rfl ⟨sc a g.mem, H⟩)
      obtain ⟨c, hc, H⟩ : ∃ c ∈ b, w - c • v ∈ boundary₂ X ⊥ k := by
        refine Submodule.smul_induction_on hw (fun c hc y hy => ?_)
          fun x y ⟨c, hc, H⟩ ⟨d, hd, H'⟩ => ⟨c + d, add_mem hc hd, by by_mem add_mem H H'⟩
        obtain ⟨d, hd⟩ := g.gen y hy
        exact ⟨d * c, b.mul_mem_left d hc, by by_mem sc c hd⟩
      exact Submodule.mem_sup.2 ⟨a - c, (g.ann _).1 (by rw [sub_smul, ← e]; by_mem add_mem hz H), c, hc, by simp⟩
    · obtain ⟨c, hc, d, hd, rfl⟩ := Submodule.mem_sup.1 H
      by_mem add_mem (boundaries_mono bot_le ((g.ann c).2 hc)) (smB (smul_mem_idealSmulTop hd v))

theorem Gen.col (g : Gen ⊥ 𝔞 v) (ff : IsTermwiseFiniteFree X) (f : Fine X k b) (f' : Fine X k c) {x} (C : Col b x c)
    (ex : cyc X (b ⊔ span {x}) (k - 1) ≤ boundary₂ X (b ⊔ span {x}) (k - 1)) : Col (𝔞 ⊔ b) x (𝔞 ⊔ c) := fun z => by
  rw [← (g.fine f).ann, ← (g.fine f').ann, mul_smul, inj ff C ex]

variable [IsLocalRing A]
theorem span_prime_sup_parameterIdeal_le_jacobson (hu : IsUnits p q u σ) : spanPSupIU p u ≤ jacobson ⊥ :=
  (sup_le ((span_singleton_le_iff_mem _).2 hu.p_mem) (span_le.2 (Set.range_subset_iff.2 hu.u_mem))).trans (maximalIdeal_le_jacobson _)

variable [IsNoetherianRing A]
theorem fine_three (hu : IsUnits p q u σ) (ff : IsTermwiseFiniteFree X) (h : ∀ i > k, cyc X (spanPSupIU p u) i ≤ boundary₂ X (spanPSupIU p u) i) :
    Fine X k ⊥ ∧ Fine X k (ParameterIdeal u) ∧ Fine X k (spanPSupIU p u) := by
  rw [spanPSupIU, ← PJ_univ_eq_sup_span_range] at h ⊢
  exact ⟨by simpa using (fine_span ff hu h ∅).2, by simpa using (fine_span ff hu h .univ).2, primeParameterIdeal_fine ff hu h _⟩

variable (h : IsExterior p u κ k 𝔰 dL) (hu : IsUnits p q u σ) (ff : IsTermwiseFiniteFree X)
include h hu ff
local notation "𝐁" => boundary₂ X (spanPSupIU p u)

theorem fine_primeParameterIdeal (J) : Fine X k (PrimeParameterIdeal p u J) := primeParameterIdeal_fine ff hu (by rw [PJ_univ_eq_sup_span_range]; exact h.top.above) J
theorem fine_primeParameterIdeal_sup_span_pow {J} (hJ : σ ∉ J) : Fine X k (PrimeParameterIdeal p u J ⊔ span {u σ ^ (q - 1)}) :=
  fine_pow ff hu (by rw [PJ_univ_eq_sup_span_range]; exact h.top.above) hJ

theorem exists_gen : ∃ (𝔞 : Ideal A) (v : X.X k), Gen ⊥ 𝔞 v := by
  have := (ff k).1
  have f := (fine_three hu ff h.top.above).2.2
  obtain ⟨v, hv0, g, -⟩ := h.top.gen
  obtain ⟨v, hv, w, hw, rfl⟩ := Submodule.mem_sup.1 (f.surj k le_rfl hv0)
  refine ⟨(boundary₂ X ⊥ k).comap (LinearMap.toSpanSingleton A _ v), v, hv, fun y hy => ?_, fun _ => Iff.rfl⟩
  have : cyc X ⊥ k ≤ Submodule.span A {v} ⊔ boundary₂ X ⊥ k :=
    Submodule.le_of_le_smul_of_le_jacobson_bot (IsNoetherian.noetherian _) (span_prime_sup_parameterIdeal_le_jacobson hu) fun y hy => by
      obtain ⟨a, ha⟩ := g y (Zmono bot_le hy)
      have : y - a • v ∈ 𝐁 k := by by_mem add_mem ha (sc a hw)
      rw [sup_assoc]
      exact Submodule.mem_sup.2 ⟨_, Submodule.mem_span_singleton.2 ⟨a, rfl⟩, _, f.inj k le_rfl ⟨sub_mem hy (sc a hv), this⟩, by simp⟩
  obtain ⟨x, hx, z, hz, rfl⟩ := Submodule.mem_sup.1 (this hy)
  obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.1 hx
  exact ⟨a, by simpa using hz⟩

theorem quot_all (g : Gen ⊥ 𝔞 v) : 𝔞 ⊔ spanPSupIU p u = 𝔰 ∧ Gen (spanPSupIU p u) 𝔰 v := by
  have g := g.fine (fine_three hu ff h.top.above).2.2
  obtain ⟨w, h1, h2, h3⟩ := h.top.gen
  have := le_antisymm (g.le ⟨h1, h2, h3⟩) (Gen.le ⟨h1, h2, h3⟩ g)
  exact ⟨this, this ▸ g⟩

theorem law (g : Gen ⊥ 𝔞 v) (c : _ → A) (H : ∑ a, u a * c a ∈ 𝔞 ⊔ span {(p : A)}) : ∑ a, dL a * c a ∈ 𝔰 := by
  have e : k - 1 + 1 = k := by omega
  rw [← PJ_empty_eq_span (u := u), ← (g.fine (fine_primeParameterIdeal h hu ff ∅)).ann, mem_boundaries_iff_pred] at H
  obtain ⟨y, H⟩ := H
  have yZ : y ∈ cyc X (spanPSupIU p u) _ := (mem_cycles_iff e).2 (by
    have : ∑ a, u a * c a ∈ spanPSupIU p u := Submodule.sum_mem _ fun a _ => mul_mem_right _ _ (primeParameterIdeal_le_span_sup_span (mem_primeParameterIdeal (Set.mem_univ a)))
    by_mem add_mem (smul_mem_idealSmulTop this v) (idealSmulTop_mono primeParameterIdeal_le_span_sup_span H))
  have K : ∀ a, κ (some a) _ k y - c a • v ∈ 𝐁 k := fun a => bockstein_sub_mem_boundaries h (J := {a}ᶜ) (by simp) e (by
    rw [Fintype.sum_eq_add_sum_compl a] at H
    have : ∑ b ∈ {a}ᶜ, u b * c b ∈ PrimeParameterIdeal p u {a}ᶜ := Submodule.sum_mem _ fun b hb => mul_mem_right _ _ (mem_primeParameterIdeal (by simpa using hb))
    by_mem add_mem (smul_mem_idealSmulTop this v) (idealSmulTop_mono (primeParameterIdeal_mono (Set.empty_subset _)) H))
  have := sub_mem (rel h hu ff e yZ) (Submodule.sum_mem _ (t := .univ) fun a _ => sc (dL a) (K a))
  rw [← (quot_all h hu ff g).2.ann]
  simpa [smul_sub, Finset.sum_smul, mul_smul] using this

variable (ne : a₀ ≠ σ) (un : IsUnit (dL a₀))
include un

theorem two_inj {x} (hx : x ∈ cyc X (PrimeParameterIdeal p u {a₀, σ}) i) (H : x ∈ 𝐁 i) : x ∈ boundary₂ X (PrimeParameterIdeal p u {a₀, σ}) i := by
  have := (remove h hu ff un (T := {a₀, σ}ᶜ) (by simp) (by simp) i).1
  rw [Finset.coe_compl, compl_compl, Finset.coe_pair] at this
  exact this x hx H

theorem quot_two (g : Gen ⊥ 𝔞 v) : 𝔞 ⊔ PrimeParameterIdeal p u {a₀, σ} = 𝔰 := by
  ext c
  have g2 := g.fine (fine_primeParameterIdeal h hu ff {a₀, σ})
  rw [← g2.ann, ← (quot_all h hu ff g).2.ann]
  exact ⟨fun H => boundaries_mono primeParameterIdeal_le_span_sup_span H, two_inj h hu ff un (sc c g2.mem)⟩

theorem two_zero (e : i + 1 = j) {x} (hx : x ∈ cyc X (PrimeParameterIdeal p u {a₀, σ}) i) (H : j < k ∨ j = k ∧ κ (some σ) i j x ∈ 𝐁 j) :
    x ∈ boundary₂ X (PrimeParameterIdeal p u {a₀, σ}) i := by
  subst e
  have K : ∀ b, b ≠ a₀ → b ≠ σ → κ (some b) i (i + 1) x ∈ 𝐁 _ := fun b h1 h2 => by
    simpa using bockstein_sub_mem_boundaries h (a := b) (J := {a₀, σ}) (by simp [h1, h2]) rfl (y := x) (z := 0) (by simpa using (mem_cycles_iff rfl).1 hx)
  apply two_inj h hu ff un hx
  rcases H with H | ⟨e, H⟩
  · refine vanish h hu ff un (T := {a₀, σ}ᶜ) (by simp) ?_ (Zmono primeParameterIdeal_le_span_sup_span hx) (by simpa using K)
    have := Finset.card_le_two (a := a₀) (b := σ)
    rw [Finset.card_compl, Fintype.card_fin]; omega
  · refine vanish h hu ff un (T := {a₀}ᶜ) (by simp) (by simp [Finset.card_compl]; omega) (Zmono primeParameterIdeal_le_span_sup_span hx) fun b hb => ?_
    by_cases e : b = σ
    exacts [e ▸ H, K b (by simpa using hb) e]

include ne
theorem s_mem (g : Gen ⊥ 𝔞 v) : u σ ∈ 𝔞 ⊔ PrimeParameterIdeal p u {a₀} := by
  obtain ⟨k, rfl⟩ : ∃ j, j + 1 = k := ⟨k - 1, by omega⟩
  have gI := g.fine (fine_three hu ff h.top.above).2.2
  obtain ⟨x, hx, x1, x2⟩ := exact h hu ff un (a := σ) (T := {a₀, σ}ᶜ) (by simp) (by simp [ne]) gI.mem
    fun b _ => h.top.above _ (by omega) (bockstein_mem_cycles h b rfl gI.mem)
  obtain ⟨y, hy, y1⟩ := (remove h hu ff un (T := {a₀, σ}ᶜ) (by simp) (by simp) k).2 x hx x1
  rw [Finset.coe_compl, compl_compl, Finset.coe_pair, Set.pair_comm, PJ_insert_eq_sup_span] at hy
  obtain ⟨z, hz⟩ := conn rfl hy
  have hJ : σ ∉ ({a₀} : Set _) := ne.symm
  have C : Col (PrimeParameterIdeal p u {a₀}) (u σ) (PrimeParameterIdeal p u {a₀} ⊔ span {u σ ^ (q - 1)}) := hu.free _ hJ
  obtain ⟨c, hc⟩ := (g.fine (fine_primeParameterIdeal_sup_span_pow h hu ff hJ)).gen z (connecting_mem_cycles ff C rfl hz)
  have h1 : u σ * c ∈ 𝔞 ⊔ PrimeParameterIdeal p u {a₀} := ((g.fine (fine_primeParameterIdeal h hu ff _)).ann _).1 (by
    by_mem sub_mem ((mem_boundaries_iff₂ rfl).2 ⟨y, hz⟩) (smul_mem_boundaries_of_mem_colon ff C hc))
  have le : PrimeParameterIdeal p u {a₀} ⊔ span {u σ ^ (q - 1)} ≤ spanPSupIU p u :=
    sup_le primeParameterIdeal_le_span_sup_span ((span_singleton_le_iff_mem _).2 (pow_mem_of_mem _ (primeParameterIdeal_le_span_sup_span (mem_primeParameterIdeal (Set.mem_univ σ))) _ (by
      obtain ⟨e, he⟩ := hu.pow
      have := Nat.one_lt_pow (n := e + 1) (by omega) hu.prime.one_lt; omega)))
  have h2 : c - 1 ∈ 𝔞 ⊔ spanPSupIU p u := (gI.ann _).1 (by
    by_mem neg_mem (add_mem (add_mem (add_mem x2 (bockstein_mem_boundaries h σ rfl y1)) (bockstein_sub_mem_boundaries h hJ rfl hz)) (boundaries_mono le hc)))
  obtain ⟨α, hα, β, hβ, e⟩ := Submodule.mem_sup.1 h2
  rw [← mul_unit_mem_iff_mem _ (mem_jacobson_bot.1 (span_prime_sup_parameterIdeal_le_jacobson hu hβ) 1)]
  exact mem_eq (sub_mem h1 (mem_sup_left (𝔞.mul_mem_left (u σ) hα))) (by linear_combination u σ * e)

theorem first : ∃ 𝔞, IsTop X ⊥ k 𝔞 ∧ 𝔞 ⊔ span {(p : A), u a₀} = 𝔰 ∧
    ∀ b γ, u b - u a₀ * γ ∈ 𝔞 ⊔ span {(p : A)} → dL b - dL a₀ * γ ∈ 𝔰 := by
  obtain ⟨𝔞, v, g⟩ := exists_gen h hu ff
  refine ⟨𝔞, ⟨(fine_three hu ff h.top.above).1.ex, v, g.mem, g.gen, g.ann⟩, ?_, fun b γ => ?_⟩
  · rw [← quot_two h hu ff un g, Set.pair_comm a₀, PJ_insert_eq_sup_span, ← sup_assoc, sup_of_mem (s_mem h hu ff ne un g), PJ_singleton_eq_sup_span, span_insert]
  · simpa [mul_sub] using law h hu ff g fun a => (if a = b then 1 else 0) - if a = a₀ then γ else 0

theorem pair (g : Gen ⊥ 𝔞 v) (cm : IsCM (A ⧸ 𝔰)) (thin : 𝔰.minimalPrimes ⊆ (𝔞 ⊔ span {(p : A)}).minimalPrimes)
    {γ} (hγ : u σ - u a₀ * γ ∈ 𝔞 ⊔ span {(p : A)}) :
    (Ann (𝔞 ⊔ PrimeParameterIdeal p u {σ}) (u a₀) γ ∧ Ann (𝔞 ⊔ PrimeParameterIdeal p u {σ}) γ (u a₀)) ∧ ∀ i < k, cyc X (PrimeParameterIdeal p u {σ}) i ≤ boundary₂ X (PrimeParameterIdeal p u {σ}) i := by
  have e : k - 1 + 1 = k := by omega
  have gI := (quot_all h hu ff g).2
  have g1 := g.fine (fine_primeParameterIdeal h hu ff {σ})
  have E := quot_two h hu ff un g
  rw [PJ_insert_eq_sup_span, ← sup_assoc] at E
  have le : 𝔞 ⊔ span {(p : A)} ≤ 𝔞 ⊔ PrimeParameterIdeal p u {σ} := sup_le_sup_left le_sup_left _
  have reg : Reg (PrimeParameterIdeal p u {σ}) (u a₀) := hu.reg _ _ ne ne
  obtain ⟨x, hx⟩ := mem_boundaries_iff_pred.1 (((g.fine (fine_primeParameterIdeal h hu ff ∅)).ann (u σ - u a₀ * γ)).2 (by rwa [PJ_empty_eq_span]))
  have hx := fun J => idealSmulTop_mono (primeParameterIdeal_mono (Set.empty_subset J)) hx
  have mu := fun a => smul_mem_idealSmulTop (mem_primeParameterIdeal (p := p) (u := u) (Set.mem_singleton a)) v
  have Kx := bockstein_sub_mem_boundaries h (a := σ) (J := {a₀}) ne.symm e (y := x) (z := v) (by by_mem sub_mem (hx _) (sc γ (mu a₀)))
  have key : ∀ y z, dif X (k - 1) k y - (u a₀ * z) • v ∈ sm (PrimeParameterIdeal p u {σ}) _ →
      ∃ c, z - γ * c ∈ 𝔞 ⊔ PrimeParameterIdeal p u {σ} ∧ κ (some σ) _ k y + c • v ∈ 𝐁 k := fun y z H => by
    have Z : ∀ {y z}, dif X (k - 1) k y - u a₀ • z ∈ sm (PrimeParameterIdeal p u {σ}) _ → y ∈ cyc X (PrimeParameterIdeal p u {a₀, σ}) _ := fun H => by
      rw [PJ_insert_eq_sup_span, mem_cycles_iff e, mem_idealSmulTop_sup_span_iff]; exact ⟨_, H⟩
    rw [mul_smul] at H
    obtain ⟨c, hc⟩ := gI.gen _ (bockstein_mem_cycles h σ e (Zmono primeParameterIdeal_le_span_sup_span (Z H)))
    have H' : dif X _ k (y - c • x) - u a₀ • (z - γ * -c) • v ∈ sm (PrimeParameterIdeal p u {σ}) _ := by
      by_mem sub_mem H (sc c (add_mem (hx _) (mu σ)))
    have := two_zero h hu ff un e (Z H') (.inr ⟨rfl, by by_mem sub_mem hc (sc c Kx)⟩)
    rw [PJ_insert_eq_sup_span] at this
    exact ⟨-c, (g1.ann _).1 (connecting_mem_boundaries ff (col_reg reg) e this H'), by by_mem hc⟩
  have A1 : Ann (𝔞 ⊔ PrimeParameterIdeal p u {σ}) (u a₀) γ := ann_mk (by by_mem sub_mem (mem_sup_right (mem_primeParameterIdeal (Set.mem_singleton σ))) (le hγ))
    fun z hz => by
      obtain ⟨y, H⟩ := mem_boundaries_iff_pred.1 ((g1.ann _).2 hz)
      exact (key y z H).imp fun _ => And.left
  have A2 := ann_symm_of_cm A1 (by rwa [E]) fun P hP =>
    ⟨⟨hP.1.1, le_sup_left.trans hP.1.2⟩, fun Q hQ => (thin (E ▸ hP)).2 ⟨hQ.1, le.trans hQ.2⟩⟩
  refine ⟨⟨A1, A2⟩, fun i hi => ex_reg' ff (hu.u_mem a₀) reg fun y hy => ?_⟩
  rw [← PJ_insert_eq_sup_span]
  have hy' := Zmono (primeParameterIdeal_mono (Set.subset_insert a₀ _)) hy
  obtain hi | rfl : i + 1 < k ∨ i = k - 1 := by omega
  · exact two_zero h hu ff un rfl hy' (.inl hi)
  obtain ⟨c, c1, c2⟩ := key y 0 (by simpa using (mem_cycles_iff e).1 hy)
  rw [zero_sub, neg_mem_iff, A2, E, ← gI.ann] at c1
  exact two_zero h hu ff un e hy' (.inr ⟨rfl, by by_mem sub_mem c2 c1⟩)

theorem one (cm : IsCM (A ⧸ 𝔰)) (t : IsTop X ⊥ k 𝔞) (thin : 𝔰.minimalPrimes ⊆ (𝔞 ⊔ span {(p : A)}).minimalPrimes) :
    IsLine X ⊥ k 𝔞 ∧ IsCM (A ⧸ 𝔞) ∧ Reg 𝔞 (p : A) ∧ Ann (𝔞 ⊔ span {(p : A)}) (u σ) (u σ ^ (q - 1)) ∧
      ∀ γ, u σ - u a₀ * γ ∈ 𝔞 ⊔ span {(p : A)} →
        Ann (𝔞 ⊔ span {(p : A), u σ}) (u a₀) γ ∧ Ann (𝔞 ⊔ span {(p : A), u σ}) γ (u a₀) := by
  obtain ⟨v, g⟩ : ∃ v : X.X k, Gen ⊥ 𝔞 v := t.gen.imp fun _ g => ⟨g.1, g.2.1, g.2.2⟩
  have s := s_mem h hu ff ne un g
  rw [PJ_singleton_eq_sup_span, ← sup_assoc, mem_sup] at s
  obtain ⟨γ, hγ⟩ := s
  obtain ⟨⟨A1, A2⟩, ex⟩ := pair h hu ff ne un g cm thin hγ
  have cm1 := cm_pair (hu.u_mem a₀) A1 A2 (by rwa [sup_assoc, ← PJ_insert_eq_sup_span, quot_two h hu ff un g])
  have F : Ann (PrimeParameterIdeal p u ∅) _ _ := hu.free ∅ id
  have f0 := (fine_three hu ff h.top.above).1
  have f1 := fine_primeParameterIdeal h hu ff ∅
  have f2 := fine_primeParameterIdeal_sup_span_pow h hu ff (J := ∅) id
  rw [PJ_empty_eq_span] at F f1 f2
  rw [PJ_singleton_eq_sup_span] at ex cm1
  have exp : ∀ i < k, cyc X (⊥ ⊔ span {(p : A)}) i ≤ boundary₂ X (⊥ ⊔ span {(p : A)}) i := fun i hi => by
    rw [bot_sup_eq]; exact ex_nil ff F (ex i hi)
  have fr : Ann (𝔞 ⊔ span {(p : A)}) (u σ) (u σ ^ (q - 1)) := by
    rw [Ann, sup_assoc]; exact g.col ff f1 f2 F (ex _ (by omega))
  have rp : Reg 𝔞 (p : A) := fun z => by simpa using (g.col ff f0 f0 (col_reg hu.reg_p) (exp _ (by omega)) z).1
  refine ⟨⟨t, fun i hi => ex_reg ff hu.p_mem hu.reg_p (exp i hi)⟩,
    cm_up hu.p_mem rp (cm_pair (hu.u_mem σ) fr (ann_symm fr) (by rwa [sup_assoc])), rp, fr, fun γ hγ => ?_⟩
  rw [span_insert, ← PJ_singleton_eq_sup_span]
  exact (pair h hu ff ne un g cm thin hγ).1
end ArtinAllFields.CyclicPatchedModules.OneModule₂
