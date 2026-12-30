import Gln.ArtinConjecture.AllFields.Chains.ScalarSystem
noncomputable section
open scoped Classical
namespace ArtinAllFields.Bd.LatticeCount₂
open Ch Sys
open Scal (Framed base mem_base pull_point finite_image)
variable {R G G' Γ I I' J 𝒜 𝒜' Y Y' A B : Type} [CommRing R] [Group G] [Group G'] [Group Γ] [Group Y] [TopologicalSpace Y] [IsTopologicalGroup Y] [Group Y']
  [TopologicalSpace Y'] [IsTopologicalGroup Y'] [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B]
  {α : G →* Equiv.Perm 𝒜} {good : Set 𝒜} {α' : G' →* Equiv.Perm 𝒜'} {good' : Set 𝒜'} (σ : Scal Γ Y α good) (σ' : Scal Γ Y' α' good')
  {𝔉 : Fib G I} {𝔉' : Fib G' I'} {Ψ : Sys R Γ J B} {Z : Set J} {g : J → Γ} {D D' e : ℕ} {f : List 𝒜 → List I → ℤ} {f' : List 𝒜' → List I' → ℤ}

def big : Scal Γ Y α good := { σ with V := ⊥, le := bot_le, comm := by simp }
variable (R 𝔉) in
abbrev bigSys := 𝔉.sys (fun γ => (σ.rep R).comp (.inl G Γ) γ) ((big σ).fns R)
theorem le_big : σ.fns R ≤ (big σ).fns R := fun _ h => ⟨h.1, h.2.1, by simp [big]⟩
theorem isMap_big : (σ.fibre R 𝔉).IsMap (bigSys R σ 𝔉) id id id :=
  ⟨fun _ _ => rfl, fun _ _ => ⟨by simp, by simp⟩, fun _ _ _ _ _ => rfl, fun s _ a m => by
    simp only [Fib.sys_sub, List.map_id] at m ⊢; split_ifs at m ⊢; exacts [le_big σ m, m], by simp⟩

theorem of_big (h : 𝔉.IsFund D α good f) {x : (σ.fibre R 𝔉).Ch} (deg : x ∈ DifferentialGrading.X D) (cl : d x = 0) {u : R}
    (k : ∃ y, Sys.map _ (bigSys R σ 𝔉) id id x = u • 𝔉.cls f (σ.ℓ 1) (bigSys R σ 𝔉).of (fun _ => 1) + d y) (δ) :
    ∃ y, x = u • 𝔉.cls f (σ.ℓ δ) (σ.fibre R 𝔉).of (fun _ => 1) + d y := by
  have so := σ.isSoft (R := R) 1
  have so' : IsSoft α good ((σ.rep R).comp (.inl G Γ)) _ ((big σ).fns R) (σ.ℓ 1) := (big σ).isSoft (R := R) 1
  have V : (σ.fibre R 𝔉).Valid := Fn.valid_sys h.valid so.stable
  have V' : (bigSys R σ 𝔉).Valid := Fn.valid_sys h.valid so'.stable
  have H := (isMap_big σ).isHom V V'
  have m {v} (s : IsSection α ((σ.rep R).comp (.inl G Γ)) (σ.fns R) (σ.ℓ 1) v) :
      Sys.map _ (bigSys R σ 𝔉) id id (𝔉.cls f (σ.ℓ 1) (σ.fibre R 𝔉).of v) = 𝔉.cls f (σ.ℓ 1) (bigSys R σ 𝔉).of v :=
    (h.toIsFam.desc_cls so s ((isMap_big σ).isCo (isCo_of _))).trans (by simp only [List.map_id, id])
  have one := σ.isSection 1 (1 : R)
  obtain ⟨a, c⟩ := h.toIsFam.d_cls so one
  obtain ⟨v, ⟨s, y, E⟩, -⟩ := h.top so (sub_mem deg (V.isDifferentialGraded₂.smul_mem u a)) (by rw [map_sub, d_smul, c, cl, smul_zero, sub_zero])
  obtain ⟨y', k⟩ := k
  have E' := congrArg (Sys.map (σ.fibre R 𝔉) (bigSys R σ 𝔉) id id) E
  rw [map_sub, map_add, map_smul, m s, m one, k, add_sub_cancel_left, ← H.comm] at E'
  have z (Φ : Sys R G I (Y → R)) : 𝔉.cls f (σ.ℓ 1) Φ.of (fun _ => 0) = 0 := by
    simp only [Fib.cls, smul_zero]; exact finsum_eq_zero_of_forall_eq_zero fun _ => of_zero
  obtain rfl : v = fun _ => 0 := (h.top so' (x := 0) (zero_mem _) (map_zero _)).unique
    ⟨⟨s.1, fun a => le_big σ (s.2 a), s.3⟩, _ - y', by rw [map_sub, ← add_sub_assoc]; exact (sub_eq_zero.2 E'.symm).symm⟩
    ⟨(big σ).isSection 1 0, 0, by rw [z, map_zero, add_zero]⟩
  obtain ⟨w, hw⟩ := (h.toIsFam.cls_congr (σ.isSoft δ) so (σ.isSection δ 1)).2
  exact ⟨u • w + y, by rw [eq_add_of_sub_eq' E, z, hw, map_add, d_smul, smul_add, zero_add, add_assoc]⟩

theorem exists_cap {Φ : Sys R (G' × Γ) (I' × J) A} {μ} (h : 𝔉.IsFund D α good f) (h' : 𝔉'.IsFund D' α' good' f') (hD : D = D' + e) (F : Framed Ψ Z g)
    {ℓ mv} (p : 𝔉.IsPull α good (base Ψ Z) (σ.sys 𝔉 Ψ) mv (fun a _ => a) ℓ)
    (P : IsPairing (σ'.sys 𝔉' Ψ) Ψ Φ μ) {q : G →* G'} {π C} (hc : (σ.sys 𝔉 Ψ).IsCocycle (σ'.sys 𝔉' Ψ) (Prod.map q id) (Prod.map π id) e C) (u : R)
    (cl : ∀ j ∈ Z, ∃ y, 𝔉.cls f (ℓ j) (cup e (fun t => (bigSys R σ' 𝔉').of (t.map π)) fun t => C (t.map (·, j))) (fun _ => 1) =
      u • 𝔉'.cls f' (σ'.ℓ 1) (bigSys R σ' 𝔉').of (fun _ => 1) + d y) :
    ∃ L : Ψ.Ch →ₗ[R] Φ.Ch, Htpy R D' L ⇑(u • pairing (σ'.sys 𝔉' Ψ) Ψ Φ μ (σ'.lift 𝔉' Ψ D' f' g · 1)) ∧
      ∀ (M : Type) [AddCommGroup M] [Module R M] (η : _ → _ → M), Φ.IsCo η → ∀ s, ∀ b ∈ Ψ.sub s, b ≠ 0 → Φ.desc η (L (Ψ.of s b)) =
        𝔉.pull D f ℓ (cup e (fun r ψ => η (r.map (Prod.map π id)) (μ b ψ)) C) s fun _ => 1 := by
  have hf := h.toIsFam
  have V := p.valid.res (.inl G Γ) fun _ _ => congrArg Prod.fst
  have V' := P.scalar.res (.inl G' Γ) fun _ _ => congrArg Prod.fst
  have c : (σ.sys 𝔉 Ψ).cover.IsCocycle (σ'.sys 𝔉' Ψ).cover q (Prod.map π id) e C :=
    { hc with act := fun γ => hc.act (γ, 1), eqv := fun γ => hc.eqv (γ, 1) }
  obtain ⟨k, H, ko⟩ : ∃ k : (σ.sys 𝔉 Ψ).cover.Ch →ₗ[R] (σ'.sys 𝔉' Ψ).cover.Ch, IsHom (-e) k ∧ ∀ {s a}, a ∈ (σ.sys 𝔉 Ψ).sub s →
      k (Sys.of _ s a) = Sys.of _ ((s.take (s.length - e)).map (Prod.map π id)) (C (s.drop (s.length - (e + 1))) a) :=
    ⟨_, c.isHom V V', c.toIsCap.cap_of V V'⟩
  have ov {r : List (I × J)} {s n} (l : r.map Prod.snd ⊆ s) : ∀ i ∈ (r.take n).map (Prod.map π id), i.2 ∈ s :=
    List.forall_mem_map.2 fun i m => l (List.mem_map_of_mem (f := Prod.snd) (List.mem_of_mem_take m))
  have lift (τ' : Representation R Γ _) (hτ' : ∀ γ, τ' γ = (σ'.sys 𝔉' Ψ).deck (MonoidHom.inl G' Γ) (1, γ)) :
      (base Ψ Z).IsLift τ' (σ'.sys 𝔉' Ψ).car D' fun s a => k (𝔉.pull D f ℓ (Sys.of _) s fun _ => a) := by
    obtain ⟨τ, hτ, -⟩ := σ.isCarrier h F
    have l := p.isLift hf τ hτ
    refine ⟨⟨by simp, fun s => ⟨fun a m b n => (congrArg k ((l.lin s).add a m b n)).trans (k.map_add _ _),
      fun r a m => (congrArg k ((l.lin s).smul r a m)).trans (k.map_smul _ _)⟩, fun s a m => ?_, fun s a m => ?_, fun γ s a m => ?_⟩, fun s a m => ?_⟩
    · convert H.deg (l.deg s a m) using 2; omega
    · refine p.pull_mem hf m (S := ((σ'.sys 𝔉' Ψ).car s).comap k) (fun _ => of_zero) fun r _ _ l x m => ?_
      rw [Submodule.mem_comap, ko m]; exact Submodule.subset_span ⟨_, _, ov l, rfl⟩
    · refine (congrArg k (l.eqv γ s a m)).trans (LinearMap.congr_fun (f := k ∘ₗ τ γ) (g := τ' γ ∘ₗ k) (hom_ext fun r _ x m => ?_) _)
      have n {G : Type} [Group G] : (MonoidHom.inl G Γ).range.Normal := ⟨by rintro _ ⟨g, rfl⟩ x; exact ⟨x.1 * g * x.1⁻¹, by ext <;> simp⟩⟩
      rw [LinearMap.comp_apply, LinearMap.comp_apply, hτ, hτ', ko m, p.valid.deck_of _ n, P.scalar.deck_of _ n, ko (p.valid.sub_act _ _ _ m), List.length_map,
        ← List.map_take, ← List.map_drop]
      obtain z | ⟨-, z⟩ := CapAux.faces e r
      · simp only [z, List.map_nil, of_nil]
      rw [hc.toIsCap.list_act, hc.eqv _ _ z _ (p.valid.sub_anti (List.ne_nil_of_length_eq_add_one z) (List.drop_subset _ _) m), Prod.map_apply, q.map_one]; rfl
    · rw [H.comm, l.closed s a m]; exact ArtinSoluble.Z.K.map_cob k.toAddMonoidHom _ _
  obtain ⟨τ, hτ, -⟩ := σ'.isCarrier h' F
  have l := lift τ hτ
  refine ⟨_, σ'.htpy h' F P lift u fun j m => ?_, fun M _ _ η hη s b hb z => ?_⟩
  · have o : (1 : R) ∈ (base Ψ Z).sub [j] := mem_base.2 (by simp [m])
    have M : (σ'.sys 𝔉' Ψ).cover.IsMap (σ'.fibre R 𝔉') id Prod.fst id := Fib.isMap_tot_fst
    have H' := M.isHom V' (Fn.valid_sys h'.valid (σ'.isSoft 1).stable)
    refine of_big σ' h' (by convert H'.deg (l.deg _ _ o) using 2; simp) (by rw [H'.comm, l.closed _ _ o]; simp [cob]) ((cl j m).imp fun y E => .trans ?_ E) _
    refine (p.map_pull hf o (Sys.map _ (bigSys R σ' 𝔉') id id ∘ₗ Sys.map _ (σ'.fibre R 𝔉') Prod.fst id ∘ₗ k) fun _ => of_zero).trans ?_
    rw [p.pull_congr hf o (η' := cup e (fun t => (bigSys R σ' 𝔉').of (t.map (π ·.1))) C) fun r _ _ x m => ?_, pull_point (by simp [cup])]
    · simp only [Fib.cls, cup, List.length_map, List.map_take, List.map_drop, List.map_map, Function.comp_def]
    simp only [LinearMap.comp_apply, ko m, cup]
    obtain z | ⟨n, z⟩ := CapAux.faces e r
    · simp only [z, List.map_nil, of_nil, map_zero]
    have := c.toIsCap.mem_take V' m n (List.Subset.refl _) z
    rw [M.map_of this, (isMap_big σ').map_of (M.sub _ (mt List.map_eq_nil_iff.1 n) _ this), List.map_id, List.map_map]; rfl
  have o := F.isOne.mem s b hb z
  rw [pairing, (P.isCo hτ F.isOne l.1).desc_of hb]
  refine (p.map_pull hf o (Φ.desc η ∘ₗ pairAt _ Φ μ s b ∘ₗ k) fun _ => of_zero).trans (p.pull_congr hf o fun r _ l x m => ?_)
  simp only [LinearMap.comp_apply, ko m, cup]
  obtain z | ⟨n, z⟩ := CapAux.faces e r
  · simp only [z, List.map_nil, of_nil, map_zero, hη.nil]
  have := hc.toIsCap.mem_take P.scalar m n (List.Subset.refl _) z
  rw [P.ev_of hb (ov l) this, hη.desc_of (P.sub hb (mt List.map_eq_nil_iff.1 n) (ov l) this)]

theorem isPull_of {ℓ : J → Y → 𝒜} (v : 𝔉.Valid) (F : Framed Ψ Z g) (gd : ∀ j y, ℓ j y ∈ good)
    (eqv : ∀ j y (γ : G × Γ), ℓ (Ψ.act γ.2 j) (σ.emb γ.1 * y * (σ.rt γ.2)⁻¹) = α γ.1 (ℓ j y))
    (fib : ∀ j y, IsOpen {x | ℓ j x = ℓ j y} ∧ IsCompact {x | ℓ j x = ℓ j y}) (inv : ∀ v ∈ σ.V, ∀ j y, ℓ j (y * v) = ℓ j y) :
    𝔉.IsPull α good (base Ψ Z) (σ.sys 𝔉 Ψ) (fun γ => σ.mv γ) (fun a _ => a) ℓ := by
  have sm (s : List J) : IsLocallyConstant fun y => s.map (ℓ · y) := by
    induction s with
    | nil => exact .const []
    | cons j s ih => exact (IsLocallyConstant.iff_isOpen_fiber_apply.2 fun y => (fib j y).1 : IsLocallyConstant (ℓ j)).comp₂ ih List.cons
  refine { σ.isPull v F with lat := fun j _ _ y _ => ⟨gd j y, eqv j y⟩, fin := fun s _ _ _ => ?_, sub := fun s b _ a r n ok l => ?_, null := ?_ }
  · obtain ⟨C, c, k⟩ := σ.cocompact
    refine ⟨(finite_image (sm s) c).toFinset, fun y _ => (k y).imp fun γ m => (Set.Finite.mem_toFinset _).2 ⟨_, m, List.map_congr_left fun j _ => ?_⟩⟩
    simpa [F.valid.act_one] using eqv j y (γ, 1)
  · refine σ.mem_sub.2 ⟨⟨(sm s).comp ({x | x = a}.indicator fun _ => b), ?_, fun v m x => by simp [Set.indicator_apply, inv v m]⟩, fun _ => ok⟩
    obtain z | ⟨y, rfl⟩ := {y | s.map (ℓ · y) = a}.eq_empty_or_nonempty
    · rw [z, Set.indicator_empty]; exact .zero
    exact .intro (fib (r.head n).2 y).2 fun x k => Set.indicator_of_notMem (s := {x | s.map (ℓ · x) = s.map (ℓ · y)}) (a := x)
      (fun (e : s.map (ℓ · x) = s.map (ℓ · y)) => k (List.map_inj_left.1 e _ (l (List.mem_map_of_mem (List.head_mem n))))) _
  · exact fun s b _ a r _ _ _ k => σ.mem_null.2 fun ne => k.resolve_right fun (z : b = 0) => ne (by rw [z]; exact Set.indicator_zero ..)

end ArtinAllFields.Bd.LatticeCount₂
