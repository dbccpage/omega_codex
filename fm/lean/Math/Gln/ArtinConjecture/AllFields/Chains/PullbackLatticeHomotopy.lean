import Gln.ArtinConjecture.AllFields.Chains.Pullback
noncomputable section
open scoped Classical
open Function
set_option linter.unusedSectionVars false
namespace ArtinAllFields.Ch
variable {R G Γ I J 𝒜 B M N W Y : Type} [CommRing R] [Group G] [Group Γ] [AddCommGroup B] [Module R B] [AddCommGroup M] [AddCommGroup N]
  [AddCommGroup W] [Module R W] {𝔉 : Fib G I} {D : ℕ} {α : G →* Equiv.Perm 𝒜} {good : Set 𝒜} {f : List 𝒜 → List I → ℤ}
  {Ψ : Sys R Γ J B} {Φ : Sys R (G × Γ) (I × J) (Y → W)} {mv : G × Γ → Y → Y} {k : B → Y → W} {ℓ : J → Y → 𝒜}
  {ℓ' : J → Y → 𝒜}

namespace Pl

@[simps] def comap (Ψ : Sys R Γ J B) (act : Γ → I → I) (p : I → J) : Sys R Γ I B := ⟨act, Ψ.ρ, fun s => Ψ.sub (s.map p), fun s => Ψ.null (s.map p)⟩

theorem comap_valid (v : Ψ.Valid) {act : Γ → I → I} {p : I → J} (one : ∀ i, act 1 i = i) (mul : ∀ γ δ i, act (γ * δ) i = act γ (act δ i))
    (e : ∀ γ i, p (act γ i) = Ψ.act γ (p i)) : (comap Ψ act p).Valid :=
  ⟨one, mul, fun γ i h => v.free γ (p i) ((e γ i).symm.trans (congrArg p h)), v.lin, v.ρ_one, v.ρ_mul,
    fun _ _ n l => v.sub_anti (by simpa) (List.map_subset p l), fun _ _ n l => v.null_anti (by simpa) (List.map_subset p l),
    fun γ s a m => by simpa [comp_def, e] using v.sub_act γ (s.map p) a m, fun γ s a m => by simpa [comp_def, e] using v.null_act γ (s.map p) a m⟩

abbrev fold : J ⊕ J → J := Sum.elim id id

abbrev cylinderSystem (Ψ : Sys R Γ J B) : Sys R Γ (J ⊕ J) B := comap Ψ (fun γ => Sum.map (Ψ.act γ) (Ψ.act γ)) fold

variable (𝔉 Ψ Φ) in
abbrev productCylinder : Sys R (G × Γ) (I × (J ⊕ J)) (Y → W) := comap Φ (fun γ => Prod.map (𝔉.act γ.1) ((cylinderSystem Ψ).act γ.2)) (Prod.map id fold)

theorem fin_entry {Z : Set Y} {s : List J} (h : ((fun y => s.map (ℓ · y)) '' Z).Finite) {j} (m : j ∈ s) : (ℓ j '' Z).Finite := by
  refine (h.biUnion fun a _ => a.finite_toSet).subset ?_
  rintro _ ⟨y, my, rfl⟩; exact Set.mem_biUnion (Set.mem_image_of_mem _ my) (List.mem_map.2 ⟨j, m, rfl⟩)

end Pl
namespace Fib
open Pl
variable (h : 𝔉.IsPull α good Ψ Φ mv k ℓ) (h' : 𝔉.IsPull α good Ψ Φ mv k ℓ') (hf : 𝔉.IsFam D α good f)
    (fin : ∀ j, ∀ b ∈ Ψ.sub [j], ∀ a, (ℓ' j '' {y | k b y ≠ 0 ∧ ℓ j y = a}).Finite)
    (sub : ∀ s, ∀ b ∈ Ψ.sub s, ∀ a a' r, r ≠ [] → 𝔉.ok (r.map Prod.fst) → r.map Prod.snd ⊆ s →
      let x := {y | s.map (ℓ · y) = a ∧ s.map (ℓ' · y) = a'}.indicator (k b)
      x ∈ Φ.sub r ∧ (𝔉.bd (r.map Prod.fst) ∨ b ∈ Ψ.null s → x ∈ Φ.null r))
include h h' hf fin sub

theorem IsPull.cylinder : 𝔉.IsPull α good (Pl.cylinderSystem Ψ) (Pl.productCylinder 𝔉 Ψ Φ) mv k (Sum.elim ℓ ℓ') := by
  have orb {s b} (hb : b ∈ Ψ.sub s) (n : s ≠ []) (u : List (J ⊕ J)) (hu : ∀ j ∈ u, Pl.fold j ∈ s) :
      ∃ T : Finset (List 𝒜), ∀ y, k b y ≠ 0 → ∃ γ, u.map (fun j => α γ (Sum.elim ℓ ℓ' j y)) ∈ T := by
    obtain ⟨T, hT⟩ := h.fin s n b hb
    let Z := {y | k b y ≠ 0 ∧ s.map (ℓ · y) ∈ T}
    have F {j} (m : j ∈ s) : (ℓ j '' Z).Finite := fin_entry (T.finite_toSet.subset (Set.image_subset_iff.2 fun _ m => m.2)) m
    have : ∀ j ∈ u, (Sum.elim ℓ ℓ' j '' Z).Finite := by
      rintro (j | j) m; exact F (hu _ m)
      have m : j ∈ s := hu _ m
      refine ((F m).biUnion fun a _ => fin j b (mem_one h hb m) a).subset ?_
      rintro _ ⟨y, my, rfl⟩; exact Set.mem_biUnion (Set.mem_image_of_mem _ my) ⟨y, ⟨my.1, rfl⟩, rfl⟩
    refine ⟨(fin_map this).toFinset, fun y z => (hT y z).imp fun γ m => ?_⟩
    have E {ℓ} (h : 𝔉.IsPull α good Ψ Φ mv k ℓ) (j) (m : j ∈ s) : ℓ j (mv (γ, 1) y) = α γ (ℓ j y) := by
      simpa [h.base.act_one] using (h.lat j b (mem_one h hb m) y z).2 (γ, 1)
    refine (Set.Finite.mem_toFinset _).2 ⟨mv (γ, 1) y, ⟨?_, by rwa [List.map_congr_left (E h)]⟩, List.map_congr_left ?_⟩
    · obtain ⟨j, mj⟩ := List.exists_mem_of_ne_nil _ n
      obtain ⟨e, he⟩ := h.ρ (γ, 1) y
      have := he (k b)
      rw [h.eqv _ j b (mem_one h hb mj), h.base.ρ_one] at this
      simpa [this]
    · rintro (j | j) m; exacts [E h j (hu _ m), E h' j (hu _ m)]
  have lat : ∀ j, ∀ b ∈ (Pl.cylinderSystem Ψ).sub [j], ∀ y, k b y ≠ 0 →
      Sum.elim ℓ ℓ' j y ∈ good ∧ ∀ γ : G × Γ, Sum.elim ℓ ℓ' ((Pl.cylinderSystem Ψ).act γ.2 j) (mv γ y) = α γ.1 (Sum.elim ℓ ℓ' j y) := by
    rintro (j | j); exacts [h.lat j, h'.lat j]
  have key (u : List (J ⊕ J)) (b) (hb : b ∈ Ψ.sub (u.map Pl.fold)) (a) (r : List (I × (J ⊕ J))) (n : r ≠ []) (ok : 𝔉.ok (r.map Prod.fst))
      (l : r.map Prod.snd ⊆ u) : let x := {y | u.map (Sum.elim ℓ ℓ' · y) = a}.indicator (k b)
      x ∈ Φ.sub (r.map (Prod.map id Pl.fold)) ∧
        (𝔉.bd (r.map Prod.fst) ∨ b ∈ Ψ.null (u.map Pl.fold) → x ∈ Φ.null (r.map (Prod.map id Pl.fold))) := by
    have e₁ : (r.map (Prod.map id Pl.fold)).map Prod.fst = r.map Prod.fst := by simp
    have sub := fun a a' => sub _ b hb a a' (r.map (Prod.map id Pl.fold)) (by simpa) (e₁ ▸ ok) (by simpa [comp_def] using List.map_subset Pl.fold l)
    rw [e₁] at sub
    have hu : ∀ j ∈ u, Pl.fold j ∈ u.map Pl.fold := fun _ => List.mem_map_of_mem
    generalize u.map Pl.fold = s at hb sub hu ⊢
    obtain ⟨j, mj⟩ : ∃ j, j ∈ u := (List.exists_mem_of_ne_nil (r.map Prod.snd) (by simpa)).imp fun _ m => l m
    obtain ⟨T, hT⟩ := orb hb (List.ne_nil_of_mem (hu j mj)) (s.map .inl ++ s.map .inr) (by simp)
    let L (y) := (s.map (ℓ · y), s.map (ℓ' · y))
    obtain ⟨c, e⟩ := exists_piece L (fun y => if u.map (Sum.elim ℓ ℓ' · y) = a then 1 else 0) (k b) (fun y y' e => by
        have : u.map (Sum.elim ℓ ℓ' · y) = u.map (Sum.elim ℓ ℓ' · y') := by
          simp only [L, Prod.mk.injEq, List.map_inj_left] at e ⊢
          rintro (j | j) m; exacts [e.1 j (hu _ m), e.2 j (hu _ m)]
        simp only [this]) (by
      refine ((a.finite_toSet.biUnion fun x _ => fin_star hf.comm hf.good_act T x).image fun a => (a.take s.length, a.drop s.length)).subset ?_
      rintro _ ⟨y, ⟨z, e⟩, rfl⟩
      obtain rfl := (ite_ne_right_iff.1 e).1
      refine ⟨s.map (ℓ · y) ++ s.map (ℓ' · y), Set.mem_biUnion (List.mem_map_of_mem mj) ⟨?_, ?_, by simpa [comp_def] using hT y z⟩, by simp [L]⟩
      · simp only [List.forall_mem_append, List.forall_mem_map]
        exact ⟨fun j m => (h.lat j b (mem_one h hb m) y z).1, fun j m => (h'.lat j b (mem_one h hb m) y z).1⟩
      · simp only [List.mem_append, List.mem_map]
        rcases j with j | j; exacts [.inl ⟨j, hu _ mj, rfl⟩, .inr ⟨j, hu _ mj, rfl⟩])
    intro x
    rw [show x = fun y => c (L y) • k b y by rw [e]; ext; simp [x, Set.indicator_apply]]
    exact ⟨piece_mem (fun ⟨a, a'⟩ => by simpa only [L, Prod.mk.injEq] using (sub a a').1) c,
      fun z => piece_mem (fun ⟨a, a'⟩ => by simpa only [L, Prod.mk.injEq] using (sub a a').2 z) c⟩
  exact ⟨comap_valid h.base (by simp [h.base.act_one]) (by simp [h.base.act_mul]) (by simp),
    comap_valid h.valid (by simp [h.base.act_one, hf.valid.act_one]) (by simp [h.base.act_mul, hf.valid.act_mul]) (by simp [h.act]),
    fun _ => rfl, h.mv_one, h.mv_mul, h.ρ, fun s n => h.lin (s.map _) (by simpa), fun γ j => h.eqv γ _, lat,
    fun s n b hb => orb (s := s.map Pl.fold) hb (by simpa) s fun _ => List.mem_map_of_mem,
    fun u b hb a r n o l => (key u b hb a r n o l).1, fun u b hb a r n o l => (key u b hb a r n o l).2⟩

theorem IsPull.htpy : Htpy R D (Ψ.desc fun s b => 𝔉.pull D f ℓ Φ.of s (k b)) (Ψ.desc fun s b => 𝔉.pull D f ℓ' Φ.of s (k b)) := by
  have H := h.cylinder h' hf fin sub
  have p : (Pl.productCylinder 𝔉 Ψ Φ).IsMap Φ id (Prod.map id Pl.fold) id :=
    ⟨by simp [h.act], fun _ _ => ⟨by simp, by simp⟩, by simp, fun _ _ _ m => m, fun _ _ _ _ m => m⟩
  have i₁ : Ψ.IsMap (Pl.cylinderSystem Ψ) id .inl id := ⟨by simp, fun _ _ => ⟨by simp, by simp⟩, by simp, by simp, by simp⟩
  have i₂ : Ψ.IsMap (Pl.cylinderSystem Ψ) id .inr id := ⟨by simp, fun _ _ => ⟨by simp, by simp⟩, by simp, by simp, by simp⟩
  obtain ⟨co, e⟩ := H.isCo hf (p.isCo Φ.isCo_of)
  have hom := (p.isHom H.valid h.valid).comp (H.isHom hf)
  rw [← LinearMap.coe_comp, Sys.map, ← e] at hom
  have := (i₁.prism i₂ h.base H.base fun s n a m => by
    simpa using And.intro (h.base.sub_anti (t := s ++ s) (by simpa) (by simp) m) (@h.base.null_anti (s ++ s) s (by simpa) (by simp) a)).left hom
  rw [zero_add, add_zero, ← LinearMap.coe_comp, ← LinearMap.coe_comp] at this
  convert this using 2 <;> refine (Sys.hom_ext fun s _ b hb => ?_).symm
  · rw [LinearMap.comp_apply, i₁.map_of hb, co.desc_of (by simpa), (h.isCo_pull hf Φ.isCo_of).desc_of hb]
    exact pull_eq_of_coef _ fun u _ t r _ => by unfold Pl.coef; simp [comp_def, Prod.map]
  · rw [LinearMap.comp_apply, i₂.map_of hb, co.desc_of (by simpa), (h'.isCo_pull hf Φ.isCo_of).desc_of hb]
    exact pull_eq_of_coef _ fun u _ t r _ => by unfold Pl.coef; simp [comp_def, Prod.map]

end ArtinAllFields.Ch.Fib
