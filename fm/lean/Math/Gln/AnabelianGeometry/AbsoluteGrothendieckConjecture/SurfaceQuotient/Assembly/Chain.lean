import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SurfaceQuotient.FloorActionStatements

namespace AbsoluteGrothendieck.SurfaceGroupFreeCover
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SecondMomentModules AbsoluteGrothendieck.T0 AbsoluteGrothendieck.UniformWeightSurfaceGroups
noncomputable section
variable (p : ℕ) [Fact p.Prime]

theorem as_dvd_zmod (x : ℤ_[p]) : (p : ZMod (p ^ 2)) ∣ PadicInt.toZModPow 2 x ↔ (p : ℤ_[p]) ∣ x := by
  constructor
  · rintro ⟨c, hc⟩
    have h1 : x - p * (c.val : ℤ_[p]) ∈ RingHom.ker (PadicInt.toZModPow (p := p) 2) := by
      rw [RingHom.mem_ker, map_sub, map_mul, map_natCast, map_natCast, ZMod.natCast_zmod_val, hc, sub_self]
    rw [PadicInt.ker_toZModPow, Ideal.mem_span_singleton] at h1
    obtain ⟨d, hd⟩ := h1
    exact ⟨c.val + p * d, by linear_combination hd⟩
  · rintro ⟨c, rfl⟩
    rw [map_mul, map_natCast]
    exact Dvd.intro _ rfl

theorem chain_of_abelianization_dvd {G : Type} [Group G] {h : ℕ} (Z A W W' : Subgroup G) (ab : G → Fin h → ℤ_[p])
    (hadd : ∀ y ∈ W, ∀ z ∈ W, ∀ j : Fin h, ab (y * z) j = ab y j + ab z j)
    (hon : ∀ a : Fin h → ℤ_[p], ∃ v ∈ W, ab v = a) (hZ : ∀ y ∈ Z, ∀ j : Fin h, (p : ℤ_[p]) ^ 2 ∣ ab y j)
    (hW' : ∀ y : G, y ∈ W' ↔ y ∈ W ∧ ∀ j : Fin h, (p : ℤ_[p]) ∣ ab y j) (hc : IndexPCharacterChain p Z A W) : IndexPCharacterChain p Z A W' := by
  have h1 : ∀ j : Fin h, ab 1 j = 0 := fun j => by
    have := hadd 1 W.one_mem 1 W.one_mem j
    rw [mul_one] at this
    linear_combination -this
  let B : ℕ → Subgroup G := fun m =>
    { carrier := {y | y ∈ W ∧ ∀ j : Fin h, (j : ℕ) < m → (p : ℤ_[p]) ∣ ab y j}
      one_mem' := ⟨W.one_mem, fun j _ => by rw [h1]; exact dvd_zero _⟩
      mul_mem' := fun {y z} hy hz => ⟨W.mul_mem hy.1 hz.1, fun j hj => by
        rw [hadd y hy.1 z hz.1]; exact dvd_add (hy.2 j hj) (hz.2 j hj)⟩
      inv_mem' := fun {y} hy => ⟨W.inv_mem hy.1, fun j hj => by
        have := hadd y hy.1 y⁻¹ (W.inv_mem hy.1) j
        rw [mul_inv_cancel, h1] at this
        have e : ab y⁻¹ j = -ab y j := by linear_combination -this
        rw [e]; exact (dvd_neg).2 (hy.2 j hj)⟩ }
  have hB : ∀ (m : ℕ) (y : G), y ∈ B m ↔ y ∈ W ∧ ∀ j : Fin h, (j : ℕ) < m → (p : ℤ_[p]) ∣ ab y j :=
    fun _ _ => Iff.rfl
  have key : ∀ m : ℕ, m ≤ h → IndexPCharacterChain p Z A (B m) := by
    intro m
    induction m with
    | zero =>
      intro _
      have : B 0 = W := by ext y; simp [hB]
      rwa [this]
    | succ m ih =>
      intro hm
      let j0 : Fin h := ⟨m, hm⟩
      let lam : B m →* Multiplicative (ZMod (p ^ 2)) :=
        MonoidHom.mk' (fun y => Multiplicative.ofAdd (PadicInt.toZModPow 2 (ab y j0))) fun y z => by
          rw [Subgroup.coe_mul, hadd _ y.2.1 _ z.2.1, map_add, ofAdd_add]
      refine IndexPCharacterChain.step (B m) (B (m + 1)) lam (ih (by omega)) ?_ ?_ ?_ ?_
      · intro c
        obtain ⟨v, hv, e⟩ := hon (Pi.single j0 ((c.toAdd.val : ℕ) : ℤ_[p]))
        refine ⟨⟨v, hv, fun j hj => ?_⟩, ?_⟩
        · have : j ≠ j0 := fun hh => by rw [hh] at hj; exact lt_irrefl _ hj
          rw [e, Pi.single_eq_of_ne this]; exact dvd_zero _
        · show Multiplicative.ofAdd (PadicInt.toZModPow 2 (ab v j0)) = c
          rw [e, Pi.single_eq_same, map_natCast, ZMod.natCast_zmod_val, ofAdd_toAdd]
      · intro y hy
        show Multiplicative.ofAdd (PadicInt.toZModPow 2 (ab y j0)) = 1
        have : ab y j0 ∈ RingHom.ker (PadicInt.toZModPow (p := p) 2) := by
          rw [PadicInt.ker_toZModPow, Ideal.mem_span_singleton]; exact hZ _ hy j0
        rw [RingHom.mem_ker.1 this, ofAdd_zero]
      · exact fun y hy => ⟨hy.1, fun j hj => hy.2 j (by omega)⟩
      · intro y
        show _ ↔ (p : ZMod (p ^ 2)) ∣ PadicInt.toZModPow 2 (ab y j0)
        rw [as_dvd_zmod, hB]
        refine ⟨fun hy => hy.2 j0 (Nat.lt_succ_self m), fun hy => ⟨y.2.1, fun j hj => ?_⟩⟩
        rcases Nat.lt_succ_iff_lt_or_eq.1 hj with h2 | h2
        · exact y.2.2 j h2
        · have : j = j0 := Fin.ext h2
          rwa [this]
  have : B h = W' := by
    ext y
    rw [hB, hW']
    exact and_congr_right fun _ => ⟨fun hh j => hh j j.2, fun hh j _ => hh j⟩
  exact this ▸ key h le_rfl

theorem as_hom_pow {F : Type} [Group F] [TopologicalSpace F] {W : Subgroup F} {l : F → ℤ_[p]} (hl : IsHom p W l)
    {y : F} (hy : y ∈ W) (n : ℕ) : l (y ^ n) = n * l y := by
  induction n with
  | zero =>
    have := hl.2 1 W.one_mem 1 W.one_mem
    rw [mul_one] at this
    rw [pow_zero]; push_cast
    linear_combination -this
  | succ n ih => rw [pow_succ, hl.2 _ (W.pow_mem hy n) _ hy, ih]; push_cast; ring

theorem towerIndexPChains_holds : TowerIndexPChains p := by
  intro hTow H0 F _ _ _ _ _ _ ρ g a b s hH V hV
  obtain ⟨h1, h2, -, h4⟩ := hTow H0 F ρ g a b s hH V hV
  have t0 : tow p ρ V 0 = V := rfl
  have anti : Antitone (tow p ρ V) := antitone_nat_of_succ_le fun i => (h1 i).2.1.le
  have hle : ∀ i, tow p ρ V i ≤ V := fun i => anti (Nat.zero_le i)
  have hNle : ∀ i, TowerIntersection p ρ V ≤ tow p ρ V i := fun i => iInf_le _ i
  have cj : ∀ v ∈ V, ∀ y : F, v * y * v⁻¹ ∈ V ↔ y ∈ V := fun v hv y => by
    rw [V.mul_mem_cancel_right (V.inv_mem hv), V.mul_mem_cancel_left hv]
  have nrm : ∀ i, ((tow p ρ V i).subgroupOf V).Normal := fun i =>
    ⟨fun y hy v => (h1 i).2.2.1 v (cj v v.2) y hy⟩
  refine ⟨⟨⟨fun y hy v => ?_⟩, h2.preimage continuous_subtype_val, Subgroup.subgroupOf_self V, fun i =>
    ⟨nrm i, (h1 i).1.preimage continuous_subtype_val, Subgroup.comap_mono (h1 i).2.1.le,
      Subgroup.comap_mono (hNle i)⟩, fun O hO hN => ?_⟩, fun i => ⟨hle i, ?_⟩⟩
  · rw [Subgroup.mem_subgroupOf] at hy ⊢
    exact Subgroup.mem_iInf.2 fun i => (h1 i).2.2.1 v (cj v v.2) y (hNle i hy)
  · have ho : IsOpen (O.map V.subtype : Set F) := hV.isOpenMap_subtype_val _ hO
    obtain ⟨⟨i, hi⟩, -⟩ := h4 _ ho fun n hn => ⟨⟨n, hle 0 (hNle 0 hn)⟩, hN hn, rfl⟩
    refine ⟨i, fun y hy => ?_⟩
    obtain ⟨z, hz, e⟩ := hi hy
    have : z = y := Subtype.ext e
    rwa [← this]
  · have key : ∀ l : ℕ, l ≤ i → IndexPCharacterChain p ((tow p ρ V (i + 1)).subgroupOf V) ⊤ ((tow p ρ V l).subgroupOf V) := by
      intro l
      induction l with
      | zero =>
        intro _
        rw [t0, Subgroup.subgroupOf_self]
        exact IndexPCharacterChain.refl le_top
      | succ l ih =>
        intro hl
        obtain ⟨L⟩ := (h1 l).2.2.2.1
        obtain ⟨L'⟩ := (h1 (l + 1)).2.2.2.1
        obtain ⟨-, k2, -, -, k5⟩ := (h1 l).2.2.2.2 L
        obtain ⟨-, k2', -, -, -⟩ := (h1 (l + 1)).2.2.2.2 L'
        refine chain_of_abelianization_dvd p _ _ ((tow p ρ V l).subgroupOf V) _ (fun y : V => L.ab y) (fun y hy z hz j => (L.hom j).2 _ hy _ hz) (fun c => ?_)
          (fun y hy j => ?_) (fun y => k2 y) (ih (by omega))
        · obtain ⟨v, hv, e⟩ := L.onto c
          exact ⟨⟨v, hle l hv⟩, hv, e⟩
        · have hy2 : (y : F) ∈ tow p ρ V (l + 1 + 1) := anti (by omega) hy
          obtain ⟨hy1, hd⟩ := (k2' y).1 hy2
          choose c hc using hd
          obtain ⟨w, hw, e⟩ := L'.onto c
          have hm : (y : F) * (w ^ p)⁻¹ ∈ tow p ρ V (l + 1) :=
            Subgroup.mul_mem _ hy1 (Subgroup.inv_mem _ (Subgroup.pow_mem _ hw p))
          have e0 : (y : F) = y * (w ^ p)⁻¹ * w ^ p := by group
          have z' : L'.ab (y * (w ^ p)⁻¹) = 0 := by
            funext t
            have := (L'.hom t).2 _ hm _ (Subgroup.pow_mem _ hw p)
            beta_reduce at this
            rw [← e0, as_hom_pow p (L'.hom t) hw, e, hc t] at this
            show _ = (0 : ℤ_[p])
            linear_combination -this
          have z0 := k5 L' _ hm z'
          have lo : tow p ρ V (l + 1) ≤ tow p ρ V l := (h1 l).2.1.le
          have := (L.hom j).2 _ (lo hm) _ (lo (Subgroup.pow_mem _ hw p))
          beta_reduce at this
          rw [← e0, as_hom_pow p (L.hom j) (lo hw), z0] at this
          obtain ⟨d, hd⟩ := ((k2 w).1 hw).2 j
          exact ⟨d, by rw [this, hd]; simp; ring⟩
    exact key i le_rfl

end
end AbsoluteGrothendieck.SurfaceGroupFreeCover
