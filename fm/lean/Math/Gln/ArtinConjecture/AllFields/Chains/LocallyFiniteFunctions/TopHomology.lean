import Gln.ArtinConjecture.AllFields.Chains.LocallyFiniteFunctions.FundamentalFamilies
noncomputable section
open scoped Classical
open Function
namespace ArtinAllFields.Ch
variable {R G I 𝒜 M W Y : Type} [CommRing R] [Group G] [AddCommGroup M] [Module R M] [AddCommGroup W] [Module R W] {𝔉 : Fib G I} {D : ℕ}
  {α : G →* Equiv.Perm 𝒜} {good : Set 𝒜} {f : List 𝒜 → List I → ℤ}
  {ρ : Representation R G (Y → W)} {mv : G →* Equiv.Perm Y} {S : Submodule R (Y → W)} {ℓ ℓ' : Y → 𝒜} {u : Y → W}
namespace Fn
variable {n : ℕ} {U : 𝒜 → Y → W}

theorem exists_total (v : 𝔉.Valid) (Z : 𝒜 → List I → Y → W) (sup : ∀ a, Sup 𝔉 (stab α [a]) (n + 1) (Z a)) (mem : ∀ a t, Z a t ∈ S)
    (eqv : ∀ γ a t, Z (α γ a) (t.map (𝔉.act γ)) = ρ γ (Z a t)) (fin : ∃ T : Finset 𝒜, ∀ a t, Z a t ≠ 0 → ∃ γ, α γ a ∈ T) :
    ∃ w, IsCh 𝔉 ρ S (n + 1) w ∧ (∀ t y, w t y = ∑ᶠ a, Z a t y) ∧ ∀ t y, del 𝔉 w t y = ∑ᶠ a, del 𝔉 (Z a) t y := by
  obtain ⟨T, fin⟩ := fin
  choose L hL using fun a => (sup a).fin
  have rep a t (e : Z a t ≠ 0) : ∃ γ, α γ a ∈ T ∧ t.map (𝔉.act γ) ∈ T.biUnion L := by
    obtain ⟨γ, m⟩ := fin a t e
    obtain ⟨δ, k, l⟩ := hL (α γ a) (t.map (𝔉.act γ)) fun k => e (by simpa [eqv] using congrArg (ρ γ⁻¹) k)
    exact ⟨δ * γ, by simpa [mem_stab₁.1 k], Finset.mem_biUnion.2 ⟨_, m, by rwa [← mv_mv v]⟩⟩
  have loc (t : List I) (e : t ≠ []) : ∃ C : Finset 𝒜, ∀ r, t ⊆ r → ∀ a, Z a r ≠ 0 → a ∈ C := by
    refine ⟨Finset.image₂ (fun γ a => α γ⁻¹ a) ((T.biUnion L).biUnion fun s => (finite_mv v e s).toFinset) T, fun r l a e => ?_⟩
    obtain ⟨γ, x, y⟩ := rep a r e
    exact Finset.mem_image₂.2 ⟨γ, Finset.mem_biUnion.2 ⟨_, y, (Set.Finite.mem_toFinset _).2 (List.map_subset _ l)⟩, _, x, by simp⟩
  have fs t : (support (Z · t)).Finite := by
    by_cases e : t = []
    · simp [e, fun a => (sup a).eq_zero (t := []) (by simp)]
    · obtain ⟨C, k⟩ := loc t e; exact C.finite_toSet.subset (k t (by simp))
  have ne t (e : ∑ᶠ a, Z a t ≠ 0) : ∃ a, Z a t ≠ 0 := not_forall.1 fun k => e (by simp [k])
  refine ⟨fun t => ∑ᶠ a, Z a t, ⟨⟨fun t e => (ne t e).elim fun a => (sup a).supp t, _, fun t e => (ne t e).elim fun a e => (rep a t e).imp fun _ k => ⟨trivial, k.2⟩⟩,
    fun t => finsum_induction (· ∈ S) (zero_mem _) (fun _ _ => add_mem) (mem · t), fun γ t => ?_⟩,
    fun t y => (Pi.evalAddMonoidHom (fun _ => W) y).map_finsum (fs t), fun t y => ?_⟩
  · rw [map_finsum _ (fs t), ← finsum_comp_equiv (α γ)]; simp only [eqv]
  unfold del; split_ifs with e; swap; simp
  obtain ⟨C, k⟩ := loc t e.1
  choose V hV using fun a => (sup a).lf v t e.1
  have kV a r (l : t ⊆ r) (e : Z a r ≠ 0) : r ∈ C.biUnion V := Finset.mem_biUnion.2 ⟨a, k r l a e, hV a r l e⟩
  rw [bdry_congr fun r l _ => finsum_eq_sum_of_support_subset _ (k r l), finsum_eq_sum_of_support_subset (s := C), ← Finset.sum_apply,
    bdry_eq_sum _ fun r l e => (Finset.exists_ne_zero_of_sum_ne_zero e).elim fun a e => kV a r l e.2]
  · simp only [fun a => bdry_eq_sum _ (kV a), Finset.smul_sum]; rw [Finset.sum_comm]
  · exact fun a e => by_contra fun m => e (congrFun (bdry_eq_zero fun r l _ => by_contra fun e => m (k r l a e)) y)

variable (α good ρ S) in
structure Parts (U : 𝒜 → Y → W) : Prop where
  mem : ∀ a, U a ∈ S
  eqv : ∀ γ a, U (α γ a) = ρ γ (U a)
  good : ∀ a, U a ≠ 0 → a ∈ good
  fin : ∃ T : Finset 𝒜, ∀ a, U a ≠ 0 → ∃ γ, α γ a ∈ T

def topCycle (f : List 𝒜 → List I → ℤ) (ℓ : Y → 𝒜) (u : Y → W) (t : List I) (y : Y) : W := f [ℓ y] t • u y

theorem sum_cut (ℓ : Y → 𝒜) (u : Y → W) (y) : ∑ᶠ a, {y | ℓ y = a}.indicator u y = u y := by
  rw [finsum_eq_single _ (ℓ y) fun a e => by simp [e.symm]]; simp

theorem cut_topCycle (a t) : {y | ℓ y = a}.indicator (topCycle f ℓ u t) = f [a] t • {y | ℓ y = a}.indicator u := by
  ext y; by_cases e : ℓ y = a <;> simp [topCycle, e]

theorem eq_sum_cut {C : Finset 𝒜} (k : ∀ y, u y ≠ 0 → ℓ y ∈ C) (g : 𝒜 → ℤ) :
    (fun y => g (ℓ y) • u y) = ∑ a ∈ C, g a • {y | ℓ y = a}.indicator u := by
  ext y; by_cases e : u y = 0
  · simp [Set.indicator_apply, e]
  · simp [Set.indicator_apply, k y e]

variable (s : IsSoft α good ρ mv S ℓ)
include s

theorem soft_fin (m : u ∈ S) : ∃ C : Finset 𝒜, ∀ y, u y ≠ 0 → ℓ y ∈ C := ⟨(s.fin u m).toFinset, fun y e => (Set.Finite.mem_toFinset _).2 ⟨y, e, rfl⟩⟩

theorem soft_lat (m : ∀ a, {y | ℓ y = a}.indicator u ∈ S) (y) (e : u y ≠ 0) : ℓ y ∈ good ∧ ∀ γ, ℓ (mv γ y) = α γ (ℓ y) :=
  s.lat _ (m (ℓ y)) y (by simpa using e)

theorem soft_ne (m : u ∈ S) {y} (e : u y ≠ 0) (γ) : ∃ x, ρ γ u x ≠ 0 ∧ ℓ x = α γ (ℓ y) :=
  let ⟨_, k⟩ := s.act γ y; ⟨mv γ y, by simpa [k] using e, (s.lat u m y e).2 γ⟩

theorem soft_mul (m : ∀ a, {y | ℓ y = a}.indicator u ∈ S) (γ) (g g' : 𝒜 → ℤ) (k : ∀ a, g' (α γ a) = g a) :
    ρ γ (fun y => g (ℓ y) • u y) = fun y => g' (ℓ y) • ρ γ u y := by
  ext y; obtain ⟨y, rfl⟩ := (mv γ).surjective y; obtain ⟨_, r⟩ := s.act γ y
  by_cases e : u y = 0
  · simp [r, e]
  · simp [r, (soft_lat s m y e).2, k]

theorem soft_cut (m : ∀ a, {y | ℓ y = a}.indicator u ∈ S) (γ a) : ρ γ ({y | ℓ y = a}.indicator u) = {y | ℓ y = α γ a}.indicator (ρ γ u) := by
  unfold Set.indicator
  simpa using soft_mul s m γ (fun b => if b = a then 1 else 0) (fun b => if b = α γ a then 1 else 0) (by simp)

theorem parts_of (hu : IsSection α ρ S ℓ u) : Parts α good ρ S fun a => {y | ℓ y = a}.indicator u := by
  refine ⟨hu.cut, fun γ a => by rw [soft_cut s hu.cut, hu.inv], fun a e => ?_, hu.fin.imp fun T k a e => ?_⟩ <;>
    obtain ⟨y, rfl, e'⟩ := (ne_iff.1 e).imp fun _ => Set.indicator_apply_ne_zero.1
  exacts [(soft_lat s hu.cut y e').1, k y e']

theorem isCh_topCycle_and_del_eq_zero (h : 𝔉.IsFam D α good f) (hu : IsSection α ρ S ℓ u) : IsCh 𝔉 ρ S (D + 1) (topCycle f ℓ u) ∧ ∀ t, del 𝔉 (topCycle f ℓ u) t = 0 := by
  have p := parts_of s hu
  have k a : Sup 𝔉 (stab α [a]) (D + 1) (fun t => f [a] t • {y | ℓ y = a}.indicator u) ∧ ∀ t, del 𝔉 (fun t => f [a] t • {y | ℓ y = a}.indicator u) t = 0 := by
    by_cases e : {y | ℓ y = a}.indicator u = 0
    · simp only [e, smul_zero]; exact ⟨.zero, fun _ => del_zero⟩
    have g : ∀ x ∈ [a], x ∈ good := by simpa using p.good a e
    refine ⟨(h.per _ g).toSup.smul _, fun t => ?_⟩
    rw [((h.per _ g).toSup.lf h.valid).del_smul, del_eq_zero.2 fun t x y => by simp [h.closed _ g t x y, ArtinSoluble.Z.K.cob_cons, h.nil], zero_smul]
  obtain ⟨w, a, b, c⟩ := exists_total (ρ := ρ) (S := S) h.valid _ (k · |>.1) (fun a _ => zsmul_mem (p.mem a) _)
    (fun γ a t => by rw [map_zsmul, ← p.eqv, ← h.eqv γ [a] t]; rfl) (p.fin.imp fun _ k a _ e => k a (right_ne_zero_of_smul e))
  obtain rfl : w = topCycle f ℓ u := by ext t y; simp only [b, ← cut_topCycle, sum_cut]
  exact ⟨a, fun t => funext fun y => by simp only [c, (k _).2]; simp⟩

theorem Parts.sum (h : 𝔉.IsFam D α good f) (p : Parts α good ρ S U) : (∀ y, (support (U · y)).Finite) ∧ IsSection α ρ S ℓ fun y => ∑ᶠ a, U a y := by
  obtain ⟨T, fin⟩ := p.fin
  choose L hL using fun a => soft_fin s (p.mem a)
  have rep a y (e : U a y ≠ 0) : ∃ γ, α γ a ∈ T ∧ α γ (ℓ y) ∈ T.biUnion L := by
    obtain ⟨γ, m⟩ := fin a (ne_iff.2 ⟨y, e⟩); obtain ⟨x, k, l⟩ := soft_ne s (p.mem a) e γ
    exact ⟨γ, m, Finset.mem_biUnion.2 ⟨_, m, l ▸ hL _ x (by rwa [p.eqv])⟩⟩
  have orb b a₀ b₀ : {a | a ∈ good ∧ b ∈ good ∧ ∃ γ, α γ a = a₀ ∧ α γ b = b₀}.Finite := by
    by_contra k
    obtain ⟨a, x, y, γ, rfl, rfl⟩ := Set.Infinite.nonempty k
    obtain ⟨C, hC⟩ := exists_cosets (h.comm a x b y).1.relIndex_ne_zero
    refine k ((C.finite_toSet.image (α · a)).subset fun a' ⟨_, _, δ, e, e'⟩ => ?_)
    obtain ⟨c, m, k⟩ := hC (δ⁻¹ * γ) (mem_stab₁.2 (by simp [← e']))
    exact ⟨c, m, by simpa [← e] using congrArg (α c) (mem_stab₁.1 k).symm⟩
  have loc b : ∃ C : Finset 𝒜, ∀ y, ℓ y = b → support (U · y) ⊆ C := by
    refine ⟨T.biUnion fun a₀ => (T.biUnion L).biUnion fun b₀ => (orb b a₀ b₀).toFinset, ?_⟩
    rintro y rfl a e; obtain ⟨γ, m, m'⟩ := rep a y e
    exact Finset.mem_biUnion.2 ⟨_, m, Finset.mem_biUnion.2 ⟨_, m', (Set.Finite.mem_toFinset _).2
      ⟨p.good a (ne_iff.2 ⟨y, e⟩), (s.lat _ (p.mem a) y e).1, γ, rfl, rfl⟩⟩⟩
  choose C hC using loc
  have fs y := (C _).finite_toSet.subset (hC _ y rfl)
  refine ⟨fs, fun γ => ?_, fun b => ?_, T.biUnion L, fun y e => ?_⟩
  · ext y; obtain ⟨y, rfl⟩ := (mv γ).surjective y; obtain ⟨_, r⟩ := s.act γ y
    rw [r, map_finsum _ (fs y), eq_comm, ← finsum_comp_equiv (α γ)]; simp only [p.eqv, r]
  · rw [Set.indicator_congr (g := ∑ a ∈ C b, U a) fun y e => by simpa using finsum_eq_sum_of_support_subset _ (hC b y e)]
    exact s.cut _ (sum_mem fun a _ => p.mem a) b
  · obtain ⟨a, e⟩ : ∃ a, U a y ≠ 0 := not_forall.1 fun k => e (by simp [k])
    exact (rep a y e).imp fun _ => And.right

theorem Parts.homol (h : 𝔉.IsFam D α good f) (p : Parts α good ρ S U) :
    ∃ w, IsCh 𝔉 ρ S (D + 2) w ∧ ∀ t y, topCycle f ℓ (fun y => ∑ᶠ a, U a y) t y = ∑ᶠ a, f [a] t • U a y + del 𝔉 w t y := by
  have g {a y} (e : U a y ≠ 0) : a ∈ good ∧ ℓ y ∈ good := ⟨p.good a (ne_iff.2 ⟨y, e⟩), (s.lat _ (p.mem a) y e).1⟩
  have per a b (g : a ∈ good ∧ b ∈ good) : Sup 𝔉 (stab α [a]) (D + 2) (f [a, b]) := (h.per [a, b] (by simpa using g)).toSup.le (stab_anti (by simp))
  have k a : Sup 𝔉 (stab α [a]) (D + 2) fun t y => f [a, ℓ y] t • U a y := by
    obtain ⟨C, hC⟩ := soft_fin s (p.mem a)
    choose! L hL using fun b g => (per a b g).fin
    refine ⟨fun t e => ?_, C.biUnion L, fun t e => ?_⟩ <;> obtain ⟨y, e⟩ := ne_iff.1 e <;> have r := right_ne_zero_of_smul e
    · exact (per _ _ (g r)).supp t (left_ne_zero_of_smul e)
    · exact (hL _ (g r) t (left_ne_zero_of_smul e)).imp fun _ k => ⟨k.1, Finset.mem_biUnion.2 ⟨_, hC y r, k.2⟩⟩
  obtain ⟨w, a, -, c⟩ := exists_total (ρ := ρ) (S := S) h.valid _ k
    (fun a t => by
      obtain ⟨C, hC⟩ := soft_fin s (p.mem a)
      rw [eq_sum_cut hC (f [a, ·] t)]; exact sum_mem fun b _ => zsmul_mem (s.cut _ (p.mem a) b) _)
    (fun γ a t => by rw [soft_mul s (s.cut _ (p.mem a)) γ (f [a, ·] t) (f [α γ a, ·] (t.map (𝔉.act γ))) fun b => h.eqv γ [a, b] t, p.eqv])
    (p.fin.imp fun _ k a _ e => k a fun z => e (by ext; simp [z]))
  refine ⟨w, a, fun t y => ?_⟩
  have fs := (p.sum s h).1 y
  rw [c, ← sub_eq_iff_eq_add', topCycle, smul_finsum' _ fs, ← finsum_sub_distrib (fs.subset fun _ => right_ne_zero_of_smul) (fs.subset fun _ => right_ne_zero_of_smul)]
  refine finsum_congr fun a => ?_
  rw [((k a).lf h.valid).del_apply]
  by_cases e : U a y = 0
  · simp [e]
  · rw [((per _ _ (g e)).lf h.valid).del_smul, ← fam_edge h (g e).1 (g e).2, sub_smul]

theorem IsCh.cut (v : 𝔉.Valid) {z} (h : IsCh 𝔉 ρ S n z) :
    (∃ T : Finset 𝒜, ∀ t y, z t y ≠ 0 → ∃ γ, α γ (ℓ y) ∈ T) ∧ ∀ a, Sup 𝔉 (stab α [a]) n fun t => {y | ℓ y = a}.indicator (z t) := by
  obtain ⟨T, fin⟩ := h.sup.fin
  choose L hL using fun t => soft_fin s (h.mem t)
  have rep t y (e : z t y ≠ 0) : ∃ γ, t.map (𝔉.act γ) ∈ T ∧ α γ (ℓ y) ∈ T.biUnion L := by
    obtain ⟨γ, -, m⟩ := fin t (ne_iff.2 ⟨y, e⟩); obtain ⟨x, k, l⟩ := soft_ne s (h.mem t) e γ
    exact ⟨γ, m, Finset.mem_biUnion.2 ⟨_, m, l ▸ hL _ x (by rwa [h.eqv])⟩⟩
  refine ⟨⟨_, fun t y e => (rep t y e).imp fun _ => And.right⟩, fun a => ⟨fun t e => h.sup.supp t fun k => e (by simp [k]), ?_⟩⟩
  choose! g hg using fun b (k : ∃ γ, α γ b = a) => k
  refine ⟨Finset.image₂ (fun b t => t.map (𝔉.act (g b))) (T.biUnion L) T, fun t e => ?_⟩
  obtain ⟨y, rfl, e'⟩ := (ne_iff.1 e).imp fun _ => Set.indicator_apply_ne_zero.1
  obtain ⟨γ, m, m'⟩ := rep t y e'
  exact ⟨g (α γ (ℓ y)) * γ, mem_stab₁.2 (by simpa using hg (α γ (ℓ y)) ⟨γ⁻¹, by simp⟩), Finset.mem_image₂.2 ⟨_, m', _, m, mv_mv v _ _ _⟩⟩

theorem IsCh.parts (h : 𝔉.IsFund D α good f) {z} (hz : IsCh 𝔉 ρ S (n + 1) z) (l : D ≤ n) (cl : ∀ t, del 𝔉 z t = 0) :
    ∃ U w, Parts α good ρ S U ∧ (D < n → U = 0) ∧ IsCh 𝔉 ρ S (n + 2) w ∧ ∀ t y, z t y = ∑ᶠ a, f [a] t • U a y + del 𝔉 w t y := by
  have v := h.valid
  obtain ⟨⟨T, fin⟩, sup⟩ := hz.cut s v
  have ct t := soft_cut s (s.cut _ (hz.mem t))
  obtain ⟨σ, sol, hσ⟩ := eqv_choice (fun γ a => α γ a) (fun γ (x : (Y → W) × (List I → Y → W)) => (ρ γ x.1, fun t => ρ γ (x.2 (t.map (𝔉.act γ⁻¹)))))
    (by simp) (by simp) (fun _ _ _ => by simp only [mv_mv v, mul_inv_rev, map_mul, Module.End.mul_apply])
    (fun a x => x.1 ∈ S ∧ (∀ t, x.2 t ∈ S) ∧ (D < n → x.1 = 0) ∧ (x ≠ 0 → a ∈ good ∧ ∃ γ, α γ a ∈ T) ∧ Sup 𝔉 (stab α [a]) (n + 2) x.2 ∧
      ∀ t, {y | ℓ y = a}.indicator (z t) = f [a] t • x.1 + del 𝔉 x.2 t)
    (fun γ a x ⟨m, m', o, g, p, e⟩ => by
      refine ⟨s.stable _ _ m, fun _ => s.stable _ _ (m' _), fun l => by simp [o l], fun k => ?_, (p.move v γ).mono (by simp +contextual), fun t => ?_⟩
      · obtain ⟨g, δ, m⟩ := g fun e => k (by ext <;> simp [e])
        exact ⟨h.good_act γ a g, δ * γ⁻¹, by simpa⟩
      · have := congrArg (ρ γ) (e (t.map (𝔉.act γ⁻¹)))
        rwa [ct, ← hz.eqv, ← h.eqv γ [a], mv_inv v, map_add, map_zsmul, ← del_mv v, ← ((p.move v γ).lf v).del_map] at this)
    fun a => by
      obtain ⟨t, y, rfl, e⟩ | e := em (∃ t y, ℓ y = a ∧ z t y ≠ 0); swap
      · refine ⟨(0, fun _ => 0), ⟨zero_mem _, fun _ => zero_mem _, fun _ => rfl, fun k => (k rfl).elim, .zero, fun t => ?_⟩, by simp⟩
        ext y; simpa using fun k => by_contra fun l => e ⟨t, y, k, l⟩
      have g := (s.lat _ (hz.mem t) y e).1
      obtain ⟨b, w, m, m', i, o, p, k⟩ := dual_lift (R := R) v (h.dual _ g) (ρ.comp (Subgroup.subtype _)) S.toAddSubgroup (fun γ => s.stable γ) l
        ⟨sup (ℓ y), fun γ t => by simp [ct, hz.eqv, mem_stab₁.1 γ.2]⟩ (fun t => s.cut _ (hz.mem t) _)
        fun t => ((hz.sup.lf v).del_map (Set.indicatorHom W _) t).trans (by rw [cl, map_zero])
      exact ⟨(b, w), ⟨m, m', o, fun _ => ⟨g, fin t y e⟩, p.1, k⟩, fun γ k => Prod.ext (i ⟨γ, mem_stab₁.2 k⟩)
        (funext fun t => (p.2 ⟨γ, mem_stab₁.2 k⟩ _).symm.trans (congrArg w (mv_inv v _ _)))⟩
  choose m m' o g p e using sol
  have P : Parts α good ρ S fun a => (σ a).1 :=
    ⟨m, by simp [hσ], fun a k => (g a fun e => k (by simp [e])).1, T, fun a k => (g a fun e => k (by simp [e])).2⟩
  obtain ⟨w, a, -, c⟩ := exists_total (ρ := ρ) v _ p m' (fun γ a t => by simp only [hσ, inv_mv v]) ⟨T, fun a t k => (g a fun e => k (by simp [e])).2⟩
  refine ⟨_, w, P, fun l => funext (o · l), a, fun t y => ?_⟩
  rw [c, ← sub_eq_iff_eq_add', ← sum_cut ℓ (z t) y, ← finsum_sub_distrib _ (((P.sum s h.1).1 y).subset fun _ => right_ne_zero_of_smul)]
  · simp [e]
  · exact (Set.finite_singleton (ℓ y)).subset fun a k => (Set.indicator_apply_ne_zero.1 k).1.symm

end Fn
namespace Fib
open Fn

theorem IsFund.exactAt (h : 𝔉.IsFund D α good f) (s : IsSoft α good ρ mv S ℓ) {n : ℤ} (l : D < n) :
    ExactAt (𝔉.sys (fun γ => ρ γ) S).Ch n := by
  lift n to ℕ using by omega
  refine (exactAt_iff h.valid s.stable).2 fun z p cl => ?_
  obtain ⟨U, w, -, o, q, e⟩ := p.parts s h (by omega) cl
  exact ⟨w, q, fun t => funext fun y => by simp [e, o (by omega)]⟩

theorem IsFam.d_cls (h : 𝔉.IsFam D α good f) (s : IsSoft α good ρ mv S ℓ) (hu : IsSection α ρ S ℓ u) :
    𝔉.cls f ℓ (𝔉.sys (fun γ => ρ γ) S).of u ∈ DifferentialGrading.X D ∧ d (𝔉.cls f ℓ (𝔉.sys (fun γ => ρ γ) S).of u) = 0 :=
  let ⟨a, b⟩ := isCh_topCycle_and_del_eq_zero s h hu; ⟨a.deg, (a.closed h.valid s.stable).2 b⟩

theorem IsFam.desc_cls (h : 𝔉.IsFam D α good f) (s : IsSoft α good ρ mv S ℓ) (hu : IsSection α ρ S ℓ u) {η : _ → _ → M}
    (k : (𝔉.sys (fun γ => ρ γ) S).IsCo η) : Sys.desc _ η (𝔉.cls f ℓ (𝔉.sys (fun γ => ρ γ) S).of u) = 𝔉.cls f ℓ η u :=
  (isCh_topCycle_and_del_eq_zero s h hu).1.mixed.desc_chainOfFun h.valid k

theorem IsFund.top (h : 𝔉.IsFund D α good f) (s : IsSoft α good ρ mv S ℓ) {x : (𝔉.sys (fun γ => ρ γ) S).Ch} (deg : x ∈ DifferentialGrading.X D) (cl : d x = 0) :
    ∃! u, IsSection α ρ S ℓ u ∧ ∃ y, x = 𝔉.cls f ℓ (Sys.of _) u + d y := by
  have v := h.valid
  obtain ⟨z, p, rfl⟩ := exists_isEquivariantChain_chainOfFun_eq v s.stable deg
  have k {u} (hu : IsSection α ρ S ℓ u) := p.homol v s.stable (isCh_topCycle_and_del_eq_zero s h.1 hu).1
  refine existsUnique_of_exists_of_unique ?_ fun u u' ⟨a, e⟩ ⟨a', e'⟩ => funext fun y => ?_
  · obtain ⟨U, w, P, -, q, e⟩ := p.parts s h le_rfl ((p.closed v s.stable).1 cl)
    obtain ⟨w', q', e'⟩ := P.homol s h.1
    refine ⟨_, (P.sum s h.1).2, (k (P.sum s h.1).2).2 ⟨_, ⟨q.sup.sub q'.sup, fun t => sub_mem (q.mem t) (q'.mem t), by simp [q.eqv, q'.eqv]⟩, fun t => ?_⟩⟩
    ext y; simp [(q.sup.lf v).del_sub (q'.sup.lf v), e, e']
  by_cases g : ℓ y ∈ good; swap
  · exact (by_contra fun e => g (soft_lat s a.cut y e).1).trans (by_contra fun e => g (soft_lat s a'.cut y e).1).symm
  have ev {w} (q : IsCh 𝔉 ρ S (D + 2) w) : Sup 𝔉 (stab α [ℓ y]) (D + 2) (w · y) := ((q.cut s v).2 _).mono fun t e => by simpa using congrFun e y
  obtain ⟨w, q, e⟩ := (k a).1 e; obtain ⟨w', q', e'⟩ := (k a').1 e'
  refine sub_eq_zero.1 (dual_uniq v (h.dual _ g) ((ev q').sub (ev q)) fun t => ?_)
  rw [((ev q').lf v).del_sub ((ev q).lf v), ← (q.sup.lf v).del_apply, ← (q'.sup.lf v).del_apply, smul_sub, sub_eq_sub_iff_add_eq_add]
  exact (congrFun ((e t).symm.trans (e' t)) y).trans (add_comm (topCycle f ℓ u' t y) _)

theorem IsFam.cls_map {Y' : Type} {ρ' : Representation R G (Y' → M)} {mv' S' ℓ'} (h : 𝔉.IsFam D α good f) (s : IsSoft α good ρ mv S ℓ)
    (s' : IsSoft α good ρ' mv' S' ℓ') (hu : IsSection α ρ S ℓ u) {T : (Y → W) → Y' → M} (lin : LinOn S T) (mem : ∀ h ∈ S, T h ∈ S')
    (eqv : ∀ γ, ∀ h ∈ S, T (ρ γ h) = ρ' γ (T h)) :
    let u' := fun y' => ∑ᶠ a, T ({y | ℓ y = a}.indicator u) y'
    IsSection α ρ' S' ℓ' u' ∧ ∃ y, 𝔉.cls f ℓ' (𝔉.sys (fun γ => ρ' γ) S').of u' = 𝔉.cls f ℓ (fun t h => Sys.of _ t (T h)) u + d y := by
  have p := parts_of s hu
  have z {x} (e : x = 0) : T x = 0 := e ▸ lin.zero
  have P : Parts α good ρ' S' fun a => T ({y | ℓ y = a}.indicator u) := ⟨fun a => mem _ (p.mem a), fun γ a => by rw [p.eqv, eqv _ _ (p.mem a)],
    fun a e => p.good a (mt z e), p.fin.imp fun _ k a e => k a (mt z e)⟩
  have c := (isCh_topCycle_and_del_eq_zero s h hu).1
  obtain ⟨w, q, e⟩ := P.homol s' h
  refine ⟨(P.sum s' h).2, ((isCh_topCycle_and_del_eq_zero s' h (P.sum s' h).2).1.homol (z' := fun t => T (topCycle f ℓ u t)) h.valid s'.stable
    ⟨c.sup.mono fun _ => z, fun t => mem _ (c.mem t), fun γ t => by rw [c.eqv, eqv _ _ (c.mem t)]⟩).2 ⟨w, q, fun t => funext fun y => ?_⟩⟩
  have k x (m : x ∈ S) : T x y = ∑ᶠ a, T ({y | ℓ y = a}.indicator x) y := by
    obtain ⟨C, hC⟩ := soft_fin s m
    have : (⟨x, m⟩ : S) = ∑ a ∈ C, ⟨_, s.cut x m a⟩ := Subtype.ext (by simpa using eq_sum_cut hC 1)
    rw [finsum_eq_sum_of_support_subset (s := C), ← Finset.sum_apply]
    · exact congrFun ((congrArg lin.lm this).trans (map_sum _ _ _)) y
    · intro a e
      obtain ⟨y, rfl, e'⟩ := (ne_iff.1 (mt z (ne_iff.2 ⟨y, e⟩))).imp fun _ => Set.indicator_apply_ne_zero.1
      exact hC y e'
  rw [e, Pi.add_apply, k _ (c.mem t)]; congr 2; ext a
  rw [cut_topCycle]; exact (congrFun (map_zsmul lin.lm (f [a] t) ⟨_, p.mem a⟩) y).symm

theorem IsFam.cls_congr (h : 𝔉.IsFam D α good f) (s : IsSoft α good ρ mv S ℓ) (s' : IsSoft α good ρ mv S ℓ') (hu : IsSection α ρ S ℓ u) :
    IsSection α ρ S ℓ' u ∧ ∃ y, 𝔉.cls f ℓ' (𝔉.sys (fun γ => ρ γ) S).of u = 𝔉.cls f ℓ (Sys.of _) u + d y := by
  simpa only [sum_cut] using h.cls_map (T := fun x => x) s s' hu ⟨by simp, by simp⟩ (by simp) (by simp)

end ArtinAllFields.Ch.Fib
