import Gln.ArtinConjecture.GaloisFields.PadicHodgeTheory.DeRhamFamilies.TrivialSubspace

set_option autoImplicit false
set_option maxHeartbeats 800000

open ArtinSoluble.P PadicHodge
open ArtinGalois.DeRhamFamilies (Tri rW restr Stable)

namespace ArtinGaloisProofs.s4m
noncomputable section
variable {p : ℕ} [Fact p.Prime]

section Gen
variable {V : Type} [AddCommGroup V] [Module (Qp p) V]

theorem twist_apply (T : Γ p → Module.End (Qp p) V) (μ : Γ p → (Qp p)ˣ) (g : Γ p) (x : V) :
    twist T μ g x = (μ g : Qp p) • T g x := rfl

theorem restr_apply {W : Submodule (Qp p) V} {T : Γ p → Module.End (Qp p) V} {g : Γ p}
    (h : ∀ x ∈ W, T g x ∈ W) (x : W) : (restr W T g x : V) = T g x := by
  rw [restr, dif_pos h, LinearMap.restrict_apply]

theorem twist_stable {W : Submodule (Qp p) V} {H : Subgroup (Γ p)} {T : Γ p → Module.End (Qp p) V}
    (h : Stable H T W) (μ : Γ p → (Qp p)ˣ) : Stable H (twist T μ) W :=
  fun g hg x hx => W.smul_mem _ (h g hg x hx)

def HasTriangularSpanningFamily {N : ℕ} (H : Subgroup (Γ p)) (T : Γ p → Module.End (Qp p) V) (ψ : Fin N → Γ p → (Qp p)ˣ)
    (W : Submodule (Qp p) V) : Prop :=
  ∃ (n : ℕ) (v : Fin n → V), LinearIndependent (Qp p) v ∧ Submodule.span (Qp p) (Set.range v) = W ∧
    ∀ j, ∃ i, ∀ g ∈ H, T g (v j) - (ψ i g : Qp p) • v j ∈ Submodule.span (Qp p) (v '' Set.Iio j)

theorem tri_step [FiniteDimensional (Qp p) V] {N : ℕ} {H : Subgroup (Γ p)} {T : Γ p → Module.End (Qp p) V}
    {ψ : Fin N → Γ p → (Qp p)ˣ} {G G' : Submodule (Qp p) V}
    (hG : ∀ W ≤ G, Stable H T W → HasTriangularSpanningFamily H T ψ W)
    (hs : ∃ i, ∀ g ∈ H, ∀ x ∈ G', T g x - (ψ i g : Qp p) • x ∈ G) :
    ∀ W ≤ G', Stable H T W → HasTriangularSpanningFamily H T ψ W := by
  intro W
  induction hk : Module.finrank (Qp p) W using Nat.strong_induction_on generalizing W with
  | _ k ih =>
    intro hW st
    by_cases hle : W ≤ G
    · exact hG W hle st
    obtain ⟨x, xW, xG⟩ := SetLike.not_le_iff_exists.1 hle
    obtain ⟨φ, hφ, hφG⟩ := Submodule.exists_dual_map_eq_bot_of_notMem xG inferInstance
    have kerG : ∀ y ∈ G, φ y = 0 := fun y hy => by
      have : φ y ∈ G.map φ := ⟨y, hy, rfl⟩
      rwa [hφG, Submodule.mem_bot] at this
    obtain ⟨i, hi⟩ := hs
    let W0 : Submodule (Qp p) V := W ⊓ LinearMap.ker φ
    have inW : ∀ g ∈ H, ∀ y ∈ W, T g y - (ψ i g : Qp p) • y ∈ W0 := fun g hg y hy =>
      ⟨sub_mem (st g hg y hy) (W.smul_mem _ hy), LinearMap.mem_ker.2 (kerG _ (hi g hg y (hW hy)))⟩
    have st0 : Stable H T W0 := fun g hg y hy => by
      have := add_mem (inW g hg y hy.1) (W0.smul_mem (ψ i g : Qp p) hy)
      rwa [sub_add_cancel] at this
    have x0 : x ∉ W0 := fun h => hφ (LinearMap.mem_ker.1 h.2)
    have lt : Module.finrank (Qp p) W0 < k :=
      hk ▸ Submodule.finrank_lt_finrank_of_lt (SetLike.lt_iff_le_and_exists.2 ⟨inf_le_left, x, xW, x0⟩)
    obtain ⟨n, v, li, sp, hv⟩ := ih _ lt W0 rfl (inf_le_left.trans hW) st0
    refine ⟨n + 1, Fin.snoc v x, linearIndependent_finSnoc.2 ⟨li, by rwa [sp]⟩, le_antisymm ?_ ?_, ?_⟩
    · rw [Submodule.span_le]
      rintro _ ⟨j, rfl⟩
      induction j using Fin.lastCases with
      | last => rw [Fin.snoc_last]; exact xW
      | cast j =>
        rw [Fin.snoc_castSucc]
        exact (sp.le (Submodule.subset_span (Set.mem_range_self j))).1
    · intro y hy
      have h1 : y - (φ y / φ x) • x ∈ W0 := ⟨sub_mem hy (W.smul_mem _ xW), LinearMap.mem_ker.2 (by
        rw [map_sub, map_smul, smul_eq_mul, div_mul_cancel₀ _ hφ, sub_self])⟩
      rw [← sub_add_cancel y ((φ y / φ x) • x)]
      refine add_mem ?_ (Submodule.smul_mem _ _ (Submodule.subset_span ⟨Fin.last n, Fin.snoc_last _ _⟩))
      rw [← sp] at h1
      refine Submodule.span_mono ?_ h1
      rintro _ ⟨j, rfl⟩
      exact ⟨j.castSucc, Fin.snoc_castSucc _ _ _⟩
    · intro j
      induction j using Fin.lastCases with
      | last =>
        refine ⟨i, fun g hg => ?_⟩
        rw [Fin.snoc_last]
        have h2 := inW g hg x xW
        rw [← sp] at h2
        refine Submodule.span_mono ?_ h2
        rintro _ ⟨j, rfl⟩
        exact ⟨j.castSucc, Fin.castSucc_lt_last j, Fin.snoc_castSucc _ _ _⟩
      | cast j =>
        obtain ⟨i', hi'⟩ := hv j
        refine ⟨i', fun g hg => ?_⟩
        rw [Fin.snoc_castSucc]
        refine Submodule.span_mono ?_ (hi' g hg)
        rintro _ ⟨l, hl, rfl⟩
        exact ⟨l.castSucc, Fin.castSucc_lt_castSucc_iff.2 hl, Fin.snoc_castSucc _ _ _⟩

theorem HasTriangularSpanningFamily.tri {N : ℕ} {H : Subgroup (Γ p)} {T : Γ p → Module.End (Qp p) V} {ψ : Fin N → Γ p → (Qp p)ˣ}
    {W : Submodule (Qp p) V} (h : HasTriangularSpanningFamily H T ψ W) (st : Stable H T W) :
    ∃ (n : ℕ) (η : Fin n → Γ p → (Qp p)ˣ), Tri H (restr W T) η ∧ ∀ j, ∃ i, η j = ψ i := by
  classical
  obtain ⟨n, v, li, sp, hv⟩ := h
  choose i hi using hv
  let b : Module.Basis (Fin n) (Qp p) W := (Module.Basis.span li).map (LinearEquiv.ofEq _ _ sp)
  have hb : ∀ j, (b j : V) = v j := fun j => by simp [b, Module.Basis.span_apply]
  refine ⟨n, fun j => ψ (i j), ⟨b, fun g hg => ?_⟩, fun j => ⟨i j, rfl⟩⟩
  have key : ∀ j k, j ≤ k → b.repr (restr W T g (b j) - (ψ (i j) g : Qp p) • b j) k = 0 := fun j k hjk => by
    have hm : restr W T g (b j) - (ψ (i j) g : Qp p) • b j ∈ Submodule.span (Qp p) (b '' Set.Iio j) := by
      have h' := hi j g hg
      rw [show v '' Set.Iio j = W.subtype '' (b '' Set.Iio j) by
        rw [Set.image_image]; exact Set.image_congr fun l _ => (hb l).symm, ← Submodule.map_span] at h'
      obtain ⟨z, hz, e⟩ := h'
      rw [show restr W T g (b j) - (ψ (i j) g : Qp p) • b j = z from Subtype.ext (by
        rw [Submodule.coe_sub, Submodule.coe_smul, restr_apply (st g hg), hb]; exact e.symm)]
      exact hz
    by_contra hne
    exact not_lt.2 hjk ((b.mem_span_image.1 hm) (Finsupp.mem_support_iff.2 hne))
  have entry : ∀ k j, j ≤ k → LinearMap.toMatrix b b (restr W T g) k j = if k = j then (ψ (i j) g : Qp p) else 0 :=
    fun k j hjk => by
      have := key j k hjk
      rw [map_sub, map_smul, Module.Basis.repr_self, Finsupp.sub_apply, Finsupp.smul_apply, Finsupp.single_apply,
        sub_eq_zero, smul_eq_mul, mul_ite, mul_one, mul_zero] at this
      rw [LinearMap.toMatrix_apply, this]
      exact if_congr eq_comm rfl rfl
  exact ⟨fun k j hjk => by rw [entry k j (le_of_lt hjk), if_neg (ne_of_gt (show j < k from hjk))],
    fun j => by rw [entry j j le_rfl, if_pos rfl]⟩

end Gen

theorem restrictedTwistRep_apply {A : Type} [CommRing A] [Algebra (Qp p) A] {N : ℕ} {ρ : Γ p → Matrix (Fin N) (Fin N) A}
    {H : Subgroup (Γ p)} {W : Submodule (Qp p) (Fin N → A)} (st : Stable H (ofMatrix ρ) W) (μ : Γ p → (Qp p)ˣ)
    {g : Γ p} (hg : g ∈ H) (x : W) : (rW (ρ := ρ) W μ g x : Fin N → A) = (μ g : Qp p) • ofMatrix ρ g x := by
  rw [rW, restr_apply (twist_stable st μ g hg), twist_apply]

theorem restrictedTwistRep_twist {A : Type} [CommRing A] [Algebra (Qp p) A] {N : ℕ} {ρ : Γ p → Matrix (Fin N) (Fin N) A}
    {H : Subgroup (Γ p)} {W : Submodule (Qp p) (Fin N → A)} (st : Stable H (ofMatrix ρ) W) (μ : Γ p → (Qp p)ˣ)
    {g : Γ p} (hg : g ∈ H) : rW (ρ := ρ) W μ g = twist (rW (ρ := ρ) W 1) μ g := by
  refine LinearMap.ext fun x => Subtype.ext ?_
  rw [twist_apply, Submodule.coe_smul, restrictedTwistRep_apply st μ hg, restrictedTwistRep_apply st 1 hg, Pi.one_apply, Units.val_one, one_smul]

theorem restrictedTwistRep_congr {A : Type} [CommRing A] [Algebra (Qp p) A] {N : ℕ} {ρ : Γ p → Matrix (Fin N) (Fin N) A}
    {H : Subgroup (Γ p)} {W : Submodule (Qp p) (Fin N → A)} (st : Stable H (ofMatrix ρ) W) {μ μ' : Γ p → (Qp p)ˣ}
    {g : Γ p} (hg : g ∈ H) (e : μ g = μ' g) : rW (ρ := ρ) W μ g = rW (ρ := ρ) W μ' g := by
  refine LinearMap.ext fun x => Subtype.ext ?_
  rw [restrictedTwistRep_apply st μ hg, restrictedTwistRep_apply st μ' hg, e]

theorem tri_stable {A : Type} [CommRing A] [Algebra (Qp p) A] [IsLocalRing A] [Module.Finite (Qp p) A] {f N : ℕ}
    {D : Seed p f N} {r : A →ₐ[Qp p] Qp p} {ρ : Γ p → Matrix (Fin N) (Fin N) A}
    (red : ∀ g ∈ D.H, (ρ g).map r = D.mat g) {W : Submodule (Qp p) (Fin N → A)}
    (st : Stable D.H (ofMatrix ρ) W) :
    ∃ (n : ℕ) (η : Fin n → Γ p → (Qp p)ˣ), Tri D.H (rW (ρ := ρ) W 1) η ∧ ∀ j, ∃ i, η j = D.ψ i := by
  have e1 : twist (ofMatrix ρ) (1 : Γ p → (Qp p)ˣ) = ofMatrix ρ := funext fun g => by simp [twist]
  suffices h : HasTriangularSpanningFamily D.H (ofMatrix ρ) D.ψ W by
    obtain ⟨n, η, ht, hη⟩ := h.tri st
    exact ⟨n, η, by rw [rW, e1]; exact ht, hη⟩
  let m : Ideal A := RingHom.ker r
  have : IsArtinianRing A := IsArtinianRing.of_finite (Qp p) A
  obtain ⟨M, hM⟩ : ∃ M, m ^ M = ⊥ := by
    obtain ⟨M, hM⟩ := IsArtinianRing.isNilpotent_jacobson_bot (R := A)
    refine ⟨M, le_bot_iff.1 ((Ideal.pow_right_mono (IsLocalRing.le_maximalIdeal (RingHom.ker_ne_top r)) M).trans ?_)⟩
    rw [← IsLocalRing.jacobson_eq_maximalIdeal (⊥ : Ideal A) bot_ne_top, hM]
    exact le_rfl
  let G : ℕ → ℕ → Submodule (Qp p) (Fin N → A) := fun s l =>
    { carrier := {v | ∀ i : Fin N, v i ∈ if (i : ℕ) < l then m ^ s else m ^ (s + 1)}
      zero_mem' := fun i => Ideal.zero_mem _
      add_mem' := fun h k i => Ideal.add_mem _ (h i) (k i)
      smul_mem' := fun c v h i => by
        rw [Pi.smul_apply, Algebra.smul_def]; exact Ideal.mul_mem_left _ _ (h i) }
  have hdiff : ∀ g ∈ D.H, ∀ i j, ρ g i j - algebraMap (Qp p) A (D.mat g i j) ∈ m := fun g hg i j => by
    rw [RingHom.mem_ker, map_sub, AlgHom.commutes, Algebra.algebraMap_self, RingHom.id_apply, sub_eq_zero,
      ← red g hg, Matrix.map_apply]
  have step : ∀ s l, l < N → (∀ U ≤ G s l, Stable D.H (ofMatrix ρ) U → HasTriangularSpanningFamily D.H (ofMatrix ρ) D.ψ U) →
      ∀ U ≤ G s (l + 1), Stable D.H (ofMatrix ρ) U → HasTriangularSpanningFamily D.H (ofMatrix ρ) D.ψ U := by
    intro s l hl h
    refine tri_step h ⟨⟨l, hl⟩, fun g hg x hx i => ?_⟩
    have xs : ∀ j, x j ∈ m ^ s := fun j => by
      have := hx j
      split_ifs at this with h'
      · exact this
      · exact Ideal.pow_le_pow_right (Nat.le_succ s) this
    have e : (ofMatrix ρ g x - (D.ψ ⟨l, hl⟩ g : Qp p) • x) i =
        (∑ j, (ρ g i j - algebraMap (Qp p) A (D.mat g i j)) * x j) +
          algebraMap (Qp p) A ((D.ψ i g : Qp p) - D.ψ ⟨l, hl⟩ g) * x i := by
      have : (ofMatrix ρ g x) i = ∑ j, ρ g i j * x j := rfl
      rw [Pi.sub_apply, Pi.smul_apply, this, Algebra.smul_def]
      simp only [sub_mul, Finset.sum_sub_distrib, map_sub, Seed.mat, Matrix.diagonal_apply, apply_ite
        (algebraMap (Qp p) A), map_zero, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true]
      ring
    rw [e]
    have big : (∑ j, (ρ g i j - algebraMap (Qp p) A (D.mat g i j)) * x j) ∈ m ^ (s + 1) := by
      refine Ideal.sum_mem _ fun j _ => ?_
      rw [pow_succ']
      exact Ideal.mul_mem_mul (hdiff g hg i j) (xs j)
    have hxi := hx i
    rcases lt_trichotomy (i : ℕ) l with hil | hil | hil
    · rw [if_pos hil]
      exact Ideal.add_mem _ (Ideal.pow_le_pow_right (Nat.le_succ s) big) (Ideal.mul_mem_left _ _ (xs i))
    · rw [if_neg (by omega), show i = ⟨l, hl⟩ from Fin.ext hil, sub_self, map_zero, zero_mul, add_zero]
      exact show _ ∈ m ^ (s + 1) from (show i = ⟨l, hl⟩ from Fin.ext hil) ▸ big
    · rw [if_neg (by omega)] at hxi ⊢
      exact Ideal.add_mem _ big (Ideal.mul_mem_left _ _ hxi)
  have all : ∀ k, ∀ U : Submodule (Qp p) (Fin N → A), (∀ v ∈ U, ∀ i, v i ∈ m ^ (M - k)) →
      Stable D.H (ofMatrix ρ) U → HasTriangularSpanningFamily D.H (ofMatrix ρ) D.ψ U := by
    intro k
    induction k with
    | zero =>
      intro U hU _
      refine ⟨0, ![], linearIndependent_empty_type, ?_, fun j => j.elim0⟩
      rw [Set.range_eq_empty, Submodule.span_empty, eq_comm, eq_bot_iff]
      intro v hv
      refine (Submodule.mem_bot _).2 (funext fun i => ?_)
      have := hU v hv i
      rwa [Nat.sub_zero, hM, Submodule.mem_bot] at this
    | succ k ih =>
      rcases Nat.lt_or_ge k M with hk | hk
      swap
      · intro U hU st
        refine ih U (fun v hv i => ?_) st
        have := hU v hv i
        rwa [show M - (k + 1) = M - k by omega] at this
      have hl : ∀ l ≤ N, ∀ U ≤ G (M - (k + 1)) l, Stable D.H (ofMatrix ρ) U → HasTriangularSpanningFamily D.H (ofMatrix ρ) D.ψ U := by
        intro l
        induction l with
        | zero =>
          intro _ U hU st
          refine ih U (fun v hv i => ?_) st
          have := hU hv i
          rwa [if_neg (Nat.not_lt_zero _), show M - (k + 1) + 1 = M - k by omega] at this
        | succ l ihl => exact fun hl => step _ l hl (ihl (by omega))
      intro U hU st
      refine hl N le_rfl U (fun v hv i => ?_) st
      rw [if_pos i.isLt]
      exact hU v hv i
  exact all M W (fun v _ i => by rw [Nat.sub_self, pow_zero, Ideal.one_eq_top]; trivial) st

end
end ArtinGaloisProofs.s4m
