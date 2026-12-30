import Mathlib

noncomputable section

namespace PadicSections
namespace G
namespace DigitBackgroundSet

open Filter Topology

theorem exists_profinite_limit_exponents_of_infinite {ι : Type} [Fintype ι] (q : ℕ) (S : Set ℕ) (hS : S.Infinite)
    (cc : ℕ → ι → ℤ) (e : ℕ → ι → ℕ) (hb : ∀ i ∈ S, ∀ j, |cc i j| ≤ q) :
    ∃ (c0 : ι → ℤ) (mu : ι → (n : ℕ) → ZMod n),
      (∀ j a b, 1 ≤ b → a ∣ b → ZMod.cast (mu j b) = mu j a) ∧
      ∀ m, 1 ≤ m → ∀ i0, ∃ i ∈ S, i0 ≤ i ∧ cc i = c0 ∧ ∀ j, ((e i j : ℕ) : ZMod m) = mu j m := by
  let g : ℕ → (ι → ℤ) × (ι → ℕ → ℕ) := fun i => (cc i, fun j m => e i j % (m + 1))
  let Ks : Set ((ι → ℤ) × (ι → ℕ → ℕ)) :=
    (Set.pi Set.univ fun _ => Set.Icc (-(q : ℤ)) q) ×ˢ
      (Set.pi Set.univ fun _ => Set.pi Set.univ fun m => Set.Iic m)
  have hK : IsCompact Ks := by
    refine IsCompact.prod (isCompact_univ_pi fun _ => (Set.finite_Icc _ _).isCompact)
      (isCompact_univ_pi fun _ => isCompact_univ_pi fun m => (Set.finite_Iic m).isCompact)
  have hNe : NeBot (atTop ⊓ 𝓟 S) := by
    exact Filter.frequently_iff_neBot.mp (Nat.frequently_atTop_iff_infinite.mpr hS)
  have hle : map g (atTop ⊓ 𝓟 S) ≤ 𝓟 Ks := by
    rw [Filter.map_le_iff_le_comap, Filter.comap_principal]
    refine le_trans inf_le_right (Filter.principal_mono.mpr ?_)
    intro i hi
    refine ⟨fun j _ => abs_le.mp (hb i hi j), fun j _ m _ => ?_⟩
    exact Nat.lt_succ_iff.mp (Nat.mod_lt _ (Nat.succ_pos m))
  obtain ⟨x, -, hx⟩ := hK.exists_clusterPt hle
  have key : ∀ N : ℕ, ∀ i0, ∃ i ∈ S, i0 ≤ i ∧ cc i = x.1 ∧ ∀ j, ∀ m < N, e i j % (m + 1) = x.2 j m := by
    intro N i0
    let π : (ι → ℤ) × (ι → ℕ → ℕ) → (ι → ℤ) × (ι → Fin N → ℕ) := fun y => (y.1, fun j m => y.2 j m)
    have hπ : Continuous π := by fun_prop
    have hU : π ⁻¹' {π x} ∈ 𝓝 x := (isOpen_discrete {π x}).preimage hπ |>.mem_nhds rfl
    have hfr := (mapClusterPt_iff_frequently.mp hx) _ hU
    rw [Filter.frequently_inf_principal, Filter.frequently_atTop] at hfr
    obtain ⟨i, hi0, hiS, hi⟩ := hfr i0
    simp only [Set.mem_preimage, Set.mem_singleton_iff, π, Prod.mk.injEq, g] at hi
    refine ⟨i, hiS, hi0, hi.1, fun j m hm => ?_⟩
    exact congrFun (congrFun hi.2 j) ⟨m, hm⟩
  refine ⟨x.1, fun j m => ((x.2 j (m - 1) : ℕ) : ZMod m), ?_, ?_⟩
  · intro j a b hb1 hab
    have ha1 : 1 ≤ a := Nat.pos_of_dvd_of_pos hab hb1
    have hab' : a ≤ b := Nat.le_of_dvd hb1 hab
    obtain ⟨i, -, -, -, hi⟩ := key b 0
    have h1 := hi j (b - 1) (by omega)
    have h2 := hi j (a - 1) (by omega)
    rw [Nat.sub_add_cancel hb1] at h1
    rw [Nat.sub_add_cancel ha1] at h2
    dsimp only
    rw [← h1, ← h2, ZMod.natCast_mod, ZMod.natCast_mod, ZMod.cast_natCast hab]
  · intro m hm i0
    obtain ⟨i, hiS, hi0, hc, hi⟩ := key m i0
    refine ⟨i, hiS, hi0, hc, fun j => ?_⟩
    have h1 := hi j (m - 1) (by omega)
    rw [Nat.sub_add_cancel hm] at h1
    dsimp only
    rw [← h1, ZMod.natCast_mod]

end DigitBackgroundSet
end G
end PadicSections
