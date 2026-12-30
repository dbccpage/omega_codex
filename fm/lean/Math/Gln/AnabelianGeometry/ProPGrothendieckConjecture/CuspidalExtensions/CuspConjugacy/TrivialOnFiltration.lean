import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CuspidalExtensions.Measures.Part05

noncomputable section
namespace ProPGrothendieck.CuspidalExtension
open Multiplicative ProPGrothendieck.MeasureValuedCocycles Classical

theorem mem_filtration_of_conj_pow {p : ℕ} [Fact p.Prime] {B F : Type} [Group B] [Group F] [TopologicalSpace F] [Pf F] {la : B →* ℤ_[p]ˣ} {ac : B →* MulAut F} (Γ : MeasureFilteredGroup₂ la ac)
    {G : Type} [Group G] [TopologicalSpace G] [Pf G] (ρ : G →* B) (R : Subgroup G) (hn : R.Normal) (hR : IsClosed (R : Set G)) (h1 : ∀ x ∈ R, ρ x ∈ Γ.H 1)
    (hχ : Continuous (la.comp ρ)) (hc : Continuous fun z : G × F => ac (ρ z.1) z.2) (hfix : ∀ x q, q ≠ 1 → ac (ρ x) q = q → IsOfFinOrder (la (ρ x)))
    (hl : ∀ j k φ, IsLocallyConstant fun x : (R ⊓ (Γ.H j).comap ρ : Subgroup G) => Γ.pr j (ρ x) k φ) (e : G) (he : e ∈ R) :
    (∀ W : Subgroup G, IsOpen (W : Set G) → W.Normal → (∀ x ∈ R, (∀ j, ρ x ∈ Γ.H j) → x ∈ W) → ∃ a, e ^ p ^ a ∈ W) ∧
    ∀ d, ¬ IsOfFinOrder (la (ρ d)) → (∀ (W : Subgroup G) (a : ℕ), IsOpen (W : Set G) → W.Normal → (∀ x ∈ R, (∀ j, ρ x ∈ Γ.H j) → x ∈ W) → e ^ p ^ a ∈ W →
      d * e * d⁻¹ * (e ^ (PadicInt.toZModPow a (la (ρ d) : ℤ_[p])).val)⁻¹ ∈ W) → ∀ j, ρ e ∈ Γ.H j := by
  let K : ℕ → Subgroup G := fun j => R ⊓ (Γ.H j).comap ρ
  have cl : ∀ j, IsClosed (K j : Set G) → ∀ k φ (s : Set (ZMod (p ^ k))), IsClosed {x | x ∈ K j ∧ Γ.pr j (ρ x) k φ ∈ s} := fun j h k φ s => by
    convert h.isClosedMap_subtype_val _ ⟨hl j k φ sᶜ⟩ using 1
    exact Set.ext fun x => ⟨fun ⟨a, b⟩ => ⟨⟨x, a⟩, b, rfl⟩, by rintro ⟨y, b, rfl⟩; exact ⟨y.2, b⟩⟩
  have Kc : ∀ j, IsClosed (K (j + 1) : Set G) := fun j => by
    induction j with
    | zero => convert hR using 1; exact Set.ext fun x => ⟨fun a => a.1, fun a => ⟨a, h1 x a⟩⟩
    | succ j ih =>
      convert isClosed_iInter fun k => isClosed_iInter fun φ => cl _ ih k φ {0}
      ext x
      simp only [Set.mem_iInter]
      exact ⟨fun a k φ => ⟨⟨a.1, Γ.anti _ a.2⟩, (Γ.ker _ _ (Γ.anti _ a.2)).1 a.2 k φ⟩, fun a => ⟨(a 0 0).1.1, (Γ.ker _ _ (a 0 0).1.2).2 fun k φ => (a k φ).2⟩⟩
  have pw : ∀ j k φ, ∀ x ∈ Γ.H j, ∀ N : ℕ, Γ.pr j (x ^ N) k φ = N * Γ.pr j x k φ := fun j k φ x hx N => by
    induction N with
    | zero => rw [pow_zero x, (Γ.ker j 1 (one_mem _)).1 (one_mem _)]; simp
    | succ N ih => rw [pow_succ, Γ.mul _ _ _ _ (pow_mem hx _) _ hx, ih]; push_cast; ring
  have A1 : ∀ W : Subgroup G, IsOpen (W : Set G) → W.Normal → (∀ x ∈ R, (∀ j, ρ x ∈ Γ.H j) → x ∈ W) → ∃ a, e ^ p ^ a ∈ W := by
    intro W w1 w2 w3
    have : DiscreteTopology (G ⧸ W) := QuotientGroup.discreteTopology w1
    let μ := QuotientGroup.mk' W
    let T : Set G := μ ⁻¹' Set.range fun a => μ e ^ p ^ a
    have Tc : IsClosed T := (isClosed_discrete _).preimage QuotientGroup.continuous_mk
    obtain ⟨x, hx⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed (fun j => T ∩ K (j + 1))
      (fun j x a => ⟨a.1, a.2.1, Γ.anti _ a.2.2⟩) (fun j => by
        induction j with
        | zero => exact ⟨e, ⟨0, by simp⟩, he, h1 e he⟩
        | succ j ih =>
          obtain ⟨y, ⟨a, ha⟩, hy⟩ := ih
          have c := fun N : ℕ => Tc.inter (isClosed_iInter fun k => isClosed_iInter fun _ : k ≤ N => isClosed_iInter fun φ => cl _ (Kc j) k φ {0})
          obtain ⟨x, hx⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
            (fun N : ℕ => T ∩ ⋂ k, ⋂ _ : k ≤ N, ⋂ φ, {x | x ∈ K (j + 1) ∧ Γ.pr (j + 1) (ρ x) k φ ∈ ({0} : Set _)})
            (fun N x a => ⟨a.1, by simp only [Set.mem_inter_iff, Set.mem_iInter] at a ⊢; exact fun k h => a.2 k (by omega)⟩)
            (fun N => ⟨y ^ p ^ N, ⟨a + N, by simp only [map_pow, ← ha, pow_add, pow_mul]⟩, by
              simp only [Set.mem_iInter]
              refine fun k h φ => ⟨pow_mem hy _, ?_⟩
              rw [map_pow, pw _ _ _ _ hy.2, (ZMod.natCast_eq_zero_iff _ _).2 (pow_dvd_pow p h), zero_mul]; rfl⟩) (c 0).isCompact c
          simp only [Set.mem_inter_iff, Set.mem_iInter] at hx
          exact ⟨x, (hx 0).1, ((hx 0).2 0 le_rfl 0).1.1, (Γ.ker _ _ ((hx 0).2 0 le_rfl 0).1.2).2 fun k φ => ((hx k).2 k le_rfl φ).2⟩)
      (Tc.inter (Kc 0)).isCompact fun j => Tc.inter (Kc j)
    rw [Set.mem_iInter] at hx
    obtain ⟨a, ha⟩ := (hx 0).1
    exact ⟨a, (QuotientGroup.eq_one_iff _).1 (ha.trans ((QuotientGroup.eq_one_iff _).2 (w3 x (hx 0).2.1 fun j => Γ.anti j (hx j).2.2)))⟩
  refine ⟨A1, fun d hd H j => Γ.anti j ?_⟩
  induction j with
  | zero => exact h1 e he
  | succ j ih =>
    have hno := Γ.no
    let _ : MulAction G (Fin (j + 1) → F) :=
      { smul := fun x t => ac (ρ x) ∘ t
        one_smul := fun t => by change ac (ρ 1) ∘ t = t; simp
        mul_smul := fun x y t => by change ac (ρ (x * y)) ∘ t = ac (ρ x) ∘ ac (ρ y) ∘ t; rw [map_mul, map_mul]; rfl }
    have : ContinuousSMul G (Fin (j + 1) → F) := ⟨continuous_pi fun i =>
      hc.comp (f := fun z : G × (Fin (j + 1) → F) => (z.1, z.2 i)) (by fun_prop)⟩
    have hm := Γ.ms _ _ ih
    have hH := wi_holds₃ p G (Fin (j + 1) → F) (la.comp ρ) ⊥ {1} j d (Γ.pr (j + 1) (ρ e)) hχ inferInstance isClosed_singleton bot_le isClosed_singleton
      (by rintro x _ rfl; funext i; exact map_one (ac (ρ x)))
      (fun x t ht h => by
        obtain ⟨i, hi⟩ := Function.ne_iff.1 ht
        exact hfix x (t i) hi (congrFun h i)) hd ⟨fun k φ ψ _ _ => hm.1 k φ ψ, fun k k' θ φ ψ _ => hm.2 k k' θ φ ψ⟩ fun k φ ψ _ hT => by
        obtain ⟨U, hU⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one (cl _ (Kc j) k φ {0}ᶜ).isOpen_compl fun o =>
          o.2 (by rw [map_one]; exact (Γ.ker _ 1 (one_mem _)).1 (one_mem _) k φ)
        have := U.isNormal'
        have n1 : (⨅ j, K j).Normal := Subgroup.normal_iInf_normal fun j => inferInstanceAs (R ⊓ (Γ.H j).comap ρ).Normal
        have w1 : IsOpen ((U.toSubgroup ⊔ ⨅ j, K j : Subgroup G) : Set G) := Subgroup.isOpen_mono le_sup_left U.isOpen
        have w3 : ∀ x ∈ R, (∀ j, ρ x ∈ Γ.H j) → x ∈ U.toSubgroup ⊔ ⨅ j, K j := fun x a b => Subgroup.mem_sup_right (Subgroup.mem_iInf.2 fun j => ⟨a, b j⟩)
        obtain ⟨a, ha⟩ := A1 _ w1 inferInstance w3
        obtain ⟨u, hu, z, hz, E⟩ := Subgroup.mem_sup_of_normal_right.1 (H _ (a + k) w1 inferInstance w3 (by rw [pow_add, pow_mul]; exact pow_mem ha _))
        rw [Subgroup.mem_iInf] at hz
        have k1 : d * e * d⁻¹ ∈ K (j + 1) := (inferInstance : (R ⊓ (Γ.H (j + 1)).comap ρ).Normal).conj_mem e ⟨he, ih⟩ d
        have k2 : u ∈ K (j + 1) := by
          rw [eq_mul_inv_of_mul_eq E]; exact mul_mem (mul_mem k1 (inv_mem (pow_mem (show e ∈ K _ from ⟨he, ih⟩) _))) (inv_mem (hz _))
        have k3 : Γ.pr (j + 1) (ρ u) k φ = 0 := not_not.1 fun o => hU hu ⟨k2, o⟩
        let θ := AddMonoidHom.mulLeft (PadicInt.toZModPow k (la (ρ d) : ℤ_[p]))
        have k4 := Γ.cj (ρ d) _ _ ih k φ (ψ.map θ) fun t => by
          rw [pow_succ', map_mul, mul_assoc]; exact congrArg θ (hT t)
        have : NeZero (p ^ (a + k)) := ⟨pow_ne_zero _ (Fact.out : p.Prime).ne_zero⟩
        rw [hm.2 k k θ ψ _ fun _ => rfl, ← map_inv, ← map_mul, ← map_mul, ← eq_mul_inv_iff_mul_eq.1 E, map_mul, map_mul, map_pow,
          Γ.mul _ _ _ _ (mul_mem k2.2 (hz _).2) _ (pow_mem ih _), Γ.mul _ _ _ _ k2.2 _ (hz _).2, k3, (Γ.ker _ _ (hz _).2).1 (hz _).2, pw _ _ _ _ ih,
          zero_add, zero_add, ZMod.natCast_val, PadicInt.cast_toZModPow _ _ (Nat.le_add_left k a)] at k4
        exact (((la (ρ d)).isUnit.map (PadicInt.toZModPow k)).mul_right_inj).1 k4
    refine (Γ.ker _ _ ih).2 fun k φ => ?_
    have h2 := hH k (φ - LocallyConstant.const _ (φ 1)) ⟨fun x t => by simp only [show x.1 = 1 from x.2, one_smul], by rintro _ rfl; exact sub_self (φ 1)⟩
    rwa [Mz_map_sub hm, Γ.co _ _ ih, sub_zero] at h2
end ProPGrothendieck.CuspidalExtension
