import Gln.ArtinConjecture.AllFields.Chains.FundamentalFamily
noncomputable section
open scoped Classical
open Function
namespace ArtinAllFields.Ch.Swap
open ArtinSoluble.Z.K hiding ExactAt cob
open Sys
variable {R Γ Γ' Γ₂ Δ I J J₂ L A B B₂ C M : Type} [CommRing R] [Group Γ] [Group Γ'] [Group Γ₂] [Group Δ] [AddCommGroup A] [Module R A] [AddCommGroup B]
  [Module R B] [AddCommGroup B₂] [Module R B₂] [AddCommGroup C] [Module R C] [AddCommGroup M]
  {Φ : Sys R Γ I A} {Ψ : Sys R Γ' J B} {Θ : Sys R Δ L C} {q : Γ → Γ'} {π : I → J} {g : ℕ} {c : List I → A → B}

theorem sub_get {s : List I} {n} (f : Fin n → _) : List.ofFn (s.get ∘ f) ⊆ s := by
  intro x m; obtain ⟨i, rfl⟩ := List.mem_ofFn.1 m; exact List.get_mem ..

theorem get_map {Z : Type} (F : ∀ n, (Fin n → J) → Z) (φ : I → J) (s : List I) : F _ (s.map φ).get = F _ (φ ∘ s.get) := by
  congr 1; simp; exact (Fin.heq_fun_iff (by simp)).2 (by simp)

theorem isCap_sum {ι : ℕ → Type} (z : ∀ n, ι n →₀ ℤ) (F : ∀ n, (Fin n → I) → ι n → A → B) (w : Ψ.Valid) (act : ∀ γ i, π (Φ.act γ i) = Ψ.act (q γ) (π i))
    (h : ∀ s, ∀ t ⊆ s, ∀ f, LinOn (Φ.sub s) (F _ t.get f) ∧ ∀ a ∈ Φ.sub s, (∀ γ, F _ (Φ.act γ ∘ t.get) f (Φ.ρ γ a) = Ψ.ρ (q γ) (F _ t.get f a)) ∧
      F _ t.get f a ∈ Ψ.sub (s.map π) ∧ (a ∈ Φ.null s → F _ t.get f a ∈ Ψ.null (s.map π))) :
    Φ.IsCap Ψ q π g fun t a => (z t.length).sum fun f n => n • F _ t.get f a := by
  have k (t) := h t t (List.Subset.refl _)
  refine ⟨act, fun t _ => ⟨fun a m b n => ?_, fun r a m => ?_⟩, fun γ t _ a m => ?_,
    fun s t l _ a m => sum_mem fun f _ => zsmul_mem ((h s t l f).2 a m).2.1 _, fun s t l _ a m n => sum_mem fun f _ => zsmul_mem (((h s t l f).2 a m).2.2 n) _⟩
  · simp only [(k t _).1.add a m b n, smul_add, Finsupp.sum_add]
  · simp only [(k t _).1.smul r a m, Finsupp.smul_sum, smul_comm r]
  · refine (get_map (fun n x => (z n).sum fun f k => k • F n x f (Φ.ρ γ a)) _ t).trans (.trans ?_ (map_finsuppSum (w.lin (q γ)).mk' _ _).symm)
    simp only [((k t _).2 a m).1, map_zsmul]; rfl

theorem face (h : Φ.IsCap Ψ q π g c) (v : Φ.Valid) {s t} (l : t ⊆ s) (e : t.length = g + 1) : LinOn (Φ.sub s) (c t) ∧ ∀ a ∈ Φ.sub s,
    (∀ γ, c (t.map (Φ.act γ)) (Φ.ρ γ a) = Ψ.ρ (q γ) (c t a)) ∧ c t a ∈ Ψ.sub (s.map π) ∧ (a ∈ Φ.null s → c t a ∈ Ψ.null (s.map π)) :=
  have k := v.sub_anti (List.ne_nil_of_length_eq_add_one e) l
  ⟨⟨fun a m b n => (h.lin t e).add a (k m) b (k n), fun r a m => (h.lin t e).smul r a (k m)⟩,
    fun a m => ⟨fun γ => h.eqv γ t e a (k m), h.sub s t l e a m, h.null s t l e a m⟩⟩

theorem cap_comm {Ψ₂ : Sys R Γ₂ J₂ B₂} {q' π' g' k q₂ π₂ k₂ q₃ π₃ c₂} (h : Φ.IsCocycle Ψ q π g c) (h' : Ψ.IsCocycle Θ q' π' g' k)
    (h₂ : Φ.IsCap Ψ₂ q₂ π₂ g' k₂) (h₃ : Ψ₂.IsCap Θ q₃ π₃ g c₂) (v : Φ.Valid) (w : Ψ.Valid) (w₂ : Ψ₂.Valid) (u : Θ.Valid) (ev : Even (g' * g)) (pos : g' + g ≠ 0)
    (hq : q₃ ∘ q₂ = q' ∘ q) (hπ : π₃ ∘ π₂ = π' ∘ π)
    (e : ∀ s, ∀ t ⊆ s, ∀ r ⊆ s, t.length = g' + 1 → r.length = g + 1 → ∀ a ∈ Φ.sub s, c₂ (r.map π₂) (k₂ t a) = k (t.map π) (c r a)) :
    Htpy R (-(g' + g : ℕ)) (Ψ.cap Θ π' g' k ∘ₗ Φ.cap Ψ π g c) (Ψ₂.cap Θ π₃ g c₂ ∘ₗ Φ.cap Ψ₂ π₂ g' k₂) := by
  obtain ⟨a, ea⟩ := h'.1.comp h.1 v w u
  obtain ⟨b, eb⟩ := h₃.comp h₂ v w₂ u
  obtain ⟨N, hN⟩ := Nat.exists_eq_add_one_of_ne_zero pos
  rw [ea, eb, hπ, add_comm g, hN]; rw [hq, hπ, add_comm g] at b; rw [hN] at a b
  obtain ⟨z, hz⟩ := exists_cupOne g' g
  refine (isCap_sum z (fun _ x f a => k ((List.ofFn (x ∘ f.1)).map π) (c (.ofFn (x ∘ f.2)) a)) u a.act fun s t l f => ?_).htpy a b v u fun s t l n a m => ?_
  · obtain ⟨l₁, p₁⟩ := face h.1 v (List.Subset.trans (sub_get f.2) l) List.length_ofFn
    obtain ⟨l₂, p₂⟩ := face h'.1 w (List.map_subset π (List.Subset.trans (sub_get f.1) l)) (by simp)
    refine ⟨⟨fun a m b n => by rw [l₁.add a m b n, l₂.add _ (p₁ a m).2.1 _ (p₁ b n).2.1], fun r a m => by rw [l₁.smul r a m, l₂.smul r _ (p₁ a m).2.1]⟩, fun a m => ?_⟩
    obtain ⟨x, y, z⟩ := p₁ a m
    obtain ⟨x', y', z'⟩ := p₂ _ y
    rw [List.map_map] at y' z'
    exact ⟨fun γ => by rw [comp_apply, ← x', ← x, ← h.1.list_act]; simp only [List.map_ofFn]; rfl, y', z' ∘ z⟩
  let P := (Θ.null ((s.map π).map π')).mkQ
  have := hz I _ (fun t r => P (k (t.map π) (c r a))) t (by omega) (fun x lx y ly ex ey => by
    rw [← map_cob, ← cob_map π (k · (c y a))]
    exact (Submodule.Quotient.mk_eq_zero _).2 (h'.closed _ _ (List.map_subset π (List.Subset.trans lx l)) (by simpa) _ (h.sub s y (List.Subset.trans ly l) ey a m))) fun x lx y ly ex ey => by
    obtain ⟨l₂, p₂⟩ := face h'.1 w (List.map_subset π (List.Subset.trans lx l)) (by simpa)
    have mem : ∀ r ⊆ y, r.length + 1 = y.length → c r a ∈ Ψ.sub (s.map π) := fun r lr _ => h.sub s r (List.Subset.trans lr (List.Subset.trans ly l)) (by omega) a m
    rw [← map_cob, ← l₂.apply_cob mem]
    exact (Submodule.Quotient.mk_eq_zero _).2 ((p₂ _ (cob_mem mem)).2.2 (h.closed s y (List.Subset.trans ly l) ey a m))
  rw [← List.map_map, ← Submodule.Quotient.eq]
  show P _ = P _
  simp only [map_sub, map_cob, map_finsuppSum, map_zsmul, cup]
  rw [e s _ (List.Subset.trans (List.drop_subset ..) l) _ (List.Subset.trans (List.take_subset ..) l) (by simp; omega) (by simp; omega) a m]
  rwa [ev.neg_one_pow, one_smul] at this

variable (Φ) in
def dbl : Sys R Γ (I × Bool) A := ⟨fun γ => Prod.map (Φ.act γ) id, Φ.ρ, fun s => Φ.sub (s.map Prod.fst), fun s => Φ.null (s.map Prod.fst)⟩

theorem cap_dbl {c} (h : (dbl Φ).IsCocycle Ψ q (π ∘ Prod.fst) g c) (v : Φ.Valid) (w : Ψ.Valid) :
    (∀ b, Φ.IsCocycle Ψ q π g fun s => c (s.map (·, b))) ∧ Htpy R (-g) (Φ.cap Ψ π g fun s => c (s.map (·, false))) (Φ.cap Ψ π g fun s => c (s.map (·, true))) := by
  have V : (dbl Φ).Valid := ⟨by simp [dbl, v.act_one], by simp [dbl, v.act_mul], fun γ i e => v.free γ _ (congrArg Prod.fst e), v.lin, v.ρ_one, v.ρ_mul,
    fun _ _ n l => v.sub_anti (by simpa) (List.map_subset _ l), fun _ _ n l => v.null_anti (by simpa) (List.map_subset _ l),
    fun γ s a m => by simpa [dbl, comp_def] using v.sub_act γ _ a m, fun γ s a m => by simpa [dbl, comp_def] using v.null_act γ _ a m⟩
  have m (b : Bool) : Φ.IsMap (dbl Φ) id (·, b) id :=
    ⟨fun _ _ => rfl, fun _ _ => ⟨by simp, by simp⟩, fun _ _ _ _ _ => rfl, by simp [dbl, comp_def], by simp [dbl, comp_def]⟩
  have k (b) := h.comp (m b).isCocycle v V w
  unfold cup at k
  simp only [Nat.sub_zero, List.take_length, cap_eq_map] at k
  have := ((m false).prism (m true) v V fun s n a k =>
    ⟨v.sub_anti (by simpa) (by simp [comp_def]) k, fun k => v.null_anti (by simpa) (by simp [comp_def]) k⟩).left (h.isHom V w)
  simp only [← LinearMap.coe_comp, (k _).2, zero_add] at this
  exact ⟨fun b => (k b).1, this⟩

def op (z : ∀ n, (Fin (g + 1) → Fin n) →₀ ℤ) (c : List I → M) (t : List I) : M := (z t.length).sum fun f n => n • c (.ofFn (t.get ∘ f))

theorem isCap_op (z : ∀ n, (Fin (g + 1) → Fin n) →₀ ℤ) (h : Φ.IsCap Ψ q π g c) (v : Φ.Valid) (w : Ψ.Valid) {N} : Φ.IsCap Ψ q π N fun t a => op z (c · a) t :=
  isCap_sum z (fun _ x f => c (.ofFn (x ∘ f))) w h.act fun s t l f => by
    have := face h v (List.Subset.trans (sub_get f) l) List.length_ofFn
    simp only [List.map_ofFn] at this; exact this

theorem exists_op (g : ℕ) : ∃ ν h : ∀ n, (Fin (g + 1 + 1) → Fin n) →₀ ℤ, ∀ (I M : Type) [AddCommGroup M] (c : List I → M), Normal (op ν c) ∧
    ∀ (S : AddSubgroup M) s, s.length = g + 2 → (∀ t ⊆ s, t.length = g + 3 → cob c t ∈ S) → c s - op ν c s - cob (op h c) s ∈ S := by
  obtain ⟨ν, h, k⟩ := exists_normal
  have cut (m n) (z : (Fin m → Fin n) →₀ ℤ) : ∃ y : (Fin (g + 1 + 1) → Fin n) →₀ ℤ, ∀ (I M : Type) [AddCommGroup M] (c : List I → M) (x : Fin n → I),
      (y.sum fun f n => n • c (.ofFn (x ∘ f))) = if m = g + 2 then z.sum fun f n => n • c (.ofFn (x ∘ f)) else 0 := by
    split_ifs with e
    · subst e; exact ⟨z, fun _ _ _ _ _ => rfl⟩
    · exact ⟨0, by simp⟩
  choose y hy using cut
  refine ⟨fun n => y _ _ (ν n), fun n => y _ _ (h n), fun I M _ c => ⟨fun s x t => ?_, fun S s l cl => ?_⟩⟩
  · rw [op, hy]; exact ite_eq_right_iff.2 fun _ => (k I M c).1 s x t
  rw [op, hy, if_pos l, (k I M c).2 s, cob_congr (c := op (fun n => y _ _ (h n)) c)
    (c' := fun s => (h s.length).sum fun f n => n • c (.ofFn (s.get ∘ f))) fun t _ e => (hy ..).trans (if_pos (e.trans l)), add_sub_cancel_left]
  exact sum_mem fun f _ => zsmul_mem (cl _ (sub_get f) (by simp [l])) _

section
variable {G 𝒜 Y W : Type} [Group G] [AddCommGroup W] [Module R W] {𝔉 : Fib G I} {D : ℕ} {α : G →* Equiv.Perm 𝒜} {good : Set 𝒜} {f : List 𝒜 → List I → ℤ}
  {Ψ : Sys R Γ J B} {Φ : Sys R (G × Γ) (I × J) (Y → W)} {mv : G × Γ → Y → Y} {k : B → Y → W} {ℓ : J → Y → 𝒜}

theorem cap_pull {Y' : Type} {Ψ' : Sys R Γ₂ J₂ B₂} {Φ' : Sys R (G × Γ₂) (I × J₂) (Y' → C)} {mv' k' ℓ'} (h : 𝔉.IsPull α good Ψ Φ mv k ℓ)
    (hf : 𝔉.IsFam D α good f) (h' : 𝔉.IsPull α good Ψ' Φ' mv' k' ℓ') {q q' π c} {T : List J → (Y → W) → Y' → C} (hc : Ψ.IsCocycle Ψ' q π g c)
    (hT : Φ.IsCocycle Φ' q' (Prod.map id π) g fun r => T (r.map Prod.snd)) (pos : g ≠ 0) (ev : Even (D * g))
    (e : ∀ s, ∀ b ∈ Ψ.sub s, ∀ u ⊆ s, ∀ v ⊆ s, v.length = g + 1 → ∀ t, T v (Pl.coef f ℓ (k b) u t) = Pl.coef f ℓ' (k' (c v b)) (u.map π) t) :
    Htpy R (D - g) (Φ.cap Φ' (Prod.map id π) g (fun r => T (r.map Prod.snd)) ∘ Ψ.desc fun s b => 𝔉.pull D f ℓ Φ.of s (k b))
      ((Ψ'.desc fun s b => 𝔉.pull D f ℓ' Φ'.of s (k' b)) ∘ Ψ.cap Ψ' π g c) := by
  obtain ⟨g, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero pos
  obtain ⟨ν, H, N⟩ := exists_op g
  have a := isCap_op (N := g + 1) ν hc.1 h.base h'.base
  have b := isCap_op (N := g + 1) ν hT.1 h.valid h'.valid
  have ha := (isCap_op H hc.1 h.base h'.base).htpy hc.1 a h.base h'.base fun s t l n x m =>
    (N _ _ (c · x)).2 (Ψ'.null _).toAddSubgroup t n fun u k e => hc.closed s u (List.Subset.trans k l) e x m
  have hb := (isCap_op H hT.1 h.valid h'.valid).htpy hT.1 b h.valid h'.valid fun s t l n x m =>
    (N _ _ fun r => T (r.map Prod.snd) x).2 (Φ'.null _).toAddSubgroup t n fun u k e => hT.closed s u (List.Subset.trans k l) e x m
  have mp (r : List (I × J)) (x) : op ν (fun r => T (r.map Prod.snd) x) r = op ν (T · x) (r.map Prod.snd) := by
    simp only [op, List.map_ofFn]
    exact (get_map (fun n y => (ν n).sum fun f k => k • T (.ofFn (y ∘ f)) x) _ r).symm
  simp only [mp] at b hb
  have key := h.cap_comp hf h' (C := fun t x => op ν (T · x) t) a b (fun x => (N _ _ _).1) fun s b m u lu v lv n t => by
    have li := h'.lin (s.map π) (by rintro e; simp_all)
    let x (φ : Fin (g + 1 + 1) → Fin v.length) : Ψ'.sub (s.map π) := ⟨_, hc.sub s _ (List.Subset.trans (sub_get φ) lv) List.length_ofFn b m⟩
    have : k' (op ν (c · b) v) = li.lm ((ν _).sum fun φ n => n • x φ) := congrArg k' (by simp only [op, Finsupp.sum, Submodule.coe_sum]; rfl)
    rw [this]; ext y
    simp only [op, fun φ : Fin (g + 1 + 1) → Fin v.length => e s b m u lu _ (List.Subset.trans (sub_get φ) lv) List.length_ofFn t]
    simp only [Finsupp.sum, map_sum, map_zsmul, Pl.coef, Finset.sum_apply, Pi.smul_apply, Finset.smul_sum]
    exact Finset.sum_congr rfl fun _ _ => smul_comm _ _ _
  rw [ev.neg_one_pow, one_smul] at key
  exact ((hb.right (h.isHom hf)).trans (.of_eq (LinearMap.congr_fun key))).trans ((ha.symm.left (h'.isHom hf)).cast (by ring))

end

variable (Φ) in
def within (V : Submodule R A) : Sys R Γ I A := { Φ with sub := fun s => Φ.sub s ⊓ V }

theorem valid_within {V : Submodule R A} (v : Φ.Valid) (st : ∀ γ, ∀ a ∈ V, Φ.ρ γ a ∈ V) : (within Φ V).Valid :=
  { v with sub_anti := fun _ _ n l => inf_le_inf_right _ (v.sub_anti n l), sub_act := fun γ s a m => ⟨v.sub_act γ s a m.1, st γ a m.2⟩ }

theorem cocycle_within (V : Submodule R A) (h : Φ.IsCocycle Ψ q π g c) : (within Φ V).IsCocycle Ψ q π g c :=
  ⟨⟨h.act, fun t e => ⟨fun a m b n => (h.lin t e).add a m.1 b n.1, fun r a m => (h.lin t e).smul r a m.1⟩, fun γ t e a m => h.eqv γ t e a m.1,
    fun s t l e a m => h.sub s t l e a m.1, fun s t l e a m => h.null s t l e a m.1⟩, fun s t l e a m => h.closed s t l e a m.1⟩

end ArtinAllFields.Ch.Swap
