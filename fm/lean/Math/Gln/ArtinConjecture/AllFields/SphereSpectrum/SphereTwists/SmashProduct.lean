import Gln.ArtinConjecture.AllFields.SphereSpectrum.SphereTwists.RepresentationSphere
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Classical
open Function
namespace ArtinAllFields.SphereSpectrum.OrientedSphereDiagram
open Ch
open Module Shuffle
open ArtinSoluble.Z.K (cob_map cob_mul cob_sub cob_add cob_cob cob_mem prism prism_mem cob_prism)
variable {p n : ℕ} [Fact p.Prime] {Γ V W W' : Type} [Group Γ] [AddCommGroup W] [Module ℝ W] [FiniteDimensional ℝ W]
  [AddCommGroup W'] [Module ℝ W'] [FiniteDimensional ℝ W'] {K K' : Set (List V)} {θ η α β : List V → ZMod p}

variable (p K) in
structure Acyc : Prop where
  face : ∀ {c : List V → ZMod p}, Kills K c → Kills K (cob c)
  exact : ∀ c : List V → ZMod p, Kills K c → (∀ s, cob c s = 0) → ∃ b, Kills K b ∧ cob b = c

theorem Kills.split (h : Kills (K ∩ K') θ) : ∃ α β, Kills K α ∧ Kills K' β ∧ θ = fun s => (α s : ZMod p) + β s :=
  ⟨Kᶜ.indicator θ, K.indicator θ, fun s m => by simp [m], fun s m => Set.indicator_apply_eq_zero.2 fun k => h s ⟨k, m⟩, by simp⟩

theorem Bas.step (h : Bas (K ∩ K') fun s => α s + β s) (a : Kills K α) (b : Kills K' β) (k : Acyc p K) (k' : Acyc p K') : Bas (K ∪ K') (cob α) := by
  have cl (s) : cob α s + cob β s = 0 := by simpa [cob_add] using congrFun h.closed s
  refine ⟨fun s m => m.elim (k.face a s) fun m => by simpa [k'.face b s m] using cl s, funext fun _ => cob_cob, fun c kc z => ?_, fun w kw e => ?_⟩
  · obtain ⟨x, x1, x2⟩ := k.exact c (fun s m => kc s (.inl m)) (congrFun z)
    obtain ⟨y, y1, y2⟩ := k'.exact c (fun s m => kc s (.inr m)) (congrFun z)
    obtain ⟨m, u, u1, u2⟩ := h.gen (fun s => x s - y s) (fun s m => by simp [x1 s m.1, y1 s m.2]) (funext fun s => by simp [cob_sub, x2, y2])
    obtain ⟨u, v, ku, kv, rfl⟩ := u1.split
    refine ⟨m, fun s => x s - m * α s - cob u s, ?_, fun s => by simp only [cob_sub, cob_mul, cob_cob, x2]; ring⟩
    rintro s (m | m)
    · simp [x1 s m, a s m, k.face ku s m]
    · have := u2 s
      rw [cob_add, y1 s m, b s m, k'.face kv s m] at this; linear_combination this
  · obtain ⟨x, x1, x2⟩ := k.exact (fun s => α s - w s) (fun s m => by simp [a s m, kw s (.inl m)]) (by simp [cob_sub, e])
    obtain ⟨y, y1, y2⟩ := k'.exact (fun s => w s + β s) (fun s m => by simp [b s m, kw s (.inr m)]) (by simpa [cob_add, e])
    exact h.ne (fun s => x s + y s) (fun s m => by simp [x1 s m.1, y1 s m.2]) (funext fun s => by simp [cob_add, x2, y2]; ring)

def cp (α η : List V → ZMod p) : List V → ZMod p := AlexanderWhitney fun t u => α t * η u

theorem cupProduct_add_left (s) : cp (fun s => α s + β s) η s = cp α η s + cp β η s := eq_add_of_sub_eq (by simp [cp, ← AW_fun_sub, add_mul])

theorem cupProduct_eq_take_mul_drop (len : ∀ s, s.length ≠ n + 1 → α s = 0) (nil : η [] = 0) (s) : cp α η s = α (s.take (n + 1)) * η (s.drop n) := by
  induction s generalizing n α with
  | nil => simp [cp, AlexanderWhitney, nil]
  | cons x s ih =>
    rw [cp, AlexanderWhitney]
    cases n with
    | zero => exact add_eq_left.2 (AW_mem_addSubgroup (S := ⊥) fun t _ u _ ne _ => by simp [len (x :: t) (by simpa)])
    | succ n => rw [len [x] (by simp), zero_mul, zero_add]; exact ih (n := n) (α := fun t => α (x :: t)) fun s l => len _ (by simpa using l)

theorem coboundary_cupProduct (a : α [] = 0) (b : η [] = 0) (cl : cob η = 0) : cob (cp α η) = cp (cob α) η := funext fun s => by
  have e (r : ZMod p) (t) : cob (α · * r) t = cob α t * r := by simp only [mul_comm _ r, cob_mul]
  simpa [cob₂, cob_mul, e, a, b, cl, cp] using (AW_cob_eq_cob_AW_add_sub (fun t u => α t * η u) s).symm

theorem Bas.cp {π : V → W} {π' : V → W'} (g : W → V → V) (g1 : ∀ e v, π (g e v) = e) (g2 : ∀ e v, π' (g e v) = π' v)
    (h : Bas (List.map π ⁻¹' miss {0}) θ) (k : Bas (List.map π' ⁻¹' miss {0}) η) :
    Bas (List.map π ⁻¹' miss {0} ∪ List.map π' ⁻¹' miss {0}) (cp θ η) := by
  let F (B : Set W) := List.map π ⁻¹' miss B
  set K := List.map π' ⁻¹' miss {0}
  have nil : η [] = 0 := k.supp _ nil_mem_miss
  have su {B α} (a : Kills (F B) α) : Kills (F B ∪ K) (OrientedSphereDiagram.cp α η) := fun s m => AW_mem_addSubgroup (S := ⊥) fun t x u y _ _ =>
    mul_eq_zero.2 (m.imp (fun m => a t (miss_anti (List.map_subset _ x) m)) fun m => k.supp u (miss_anti (List.map_subset _ y) m))
  have cc {B α} (a : Kills (F B) α) := coboundary_cupProduct (a [] nil_mem_miss) nil k.closed
  have ac (B : Submodule ℝ W) (f : W →ₗ[ℝ] ℝ) {e} (me : e ∈ B) (lt : f e < 0) : Acyc p (F (half B f) ∪ K) := by
    refine ⟨fun a s m => AddSubgroup.mem_bot.1 (cob_mem fun t le _ => a t (m.imp (miss_anti (List.map_subset _ le)) (miss_anti (List.map_subset _ le)))),
      fun c kc cl => ⟨prism (g e) id c, fun s m => ?_, funext fun s => ?_⟩⟩
    · refine AddSubgroup.mem_bot.1 (prism_mem fun r hr _ => kc r (m.imp (fun m => miss_anti ?_ (cons_miss me lt m)) (miss_anti ?_)))
      all_goals
        refine List.forall_mem_map.2 fun v m => ?_
        obtain ⟨w, mw, e | e⟩ := hr v m <;> simp [-List.mem_map, e, g1, g2, List.mem_map_of_mem mw]
    · have : prism (g e) id (cob c) s = 0 := AddSubgroup.mem_bot.1 (prism_mem fun r _ _ => cl r)
      rw [cob_prism, this, kc (s.map (g e)) (.inl (miss_half (List.forall_mem_map.2 (List.forall_mem_map.2 fun _ _ => by rwa [g1]))))]; simp
  let b := finBasis ℝ W
  have key (l) (nd : List.Nodup l) : ∃ α, Kills (F (flat b l)) α ∧ cob α = 0 ∧ Bas (F (flat b l) ∪ K) (OrientedSphereDiagram.cp α η) := by
    induction l with
    | nil =>
      have this (s) (m : s ∈ F (flat b [])) : s = [] := List.eq_nil_iff_forall_not_mem.2 fun v k => m _ (subset_convexHull _ _ (List.mem_map_of_mem k)) trivial
      refine ⟨fun s => e1 s • 1, fun s m => by simp [this s m], funext fun _ => cob_e1 _, ?_⟩
      convert k
      · exact Set.union_eq_right.2 fun s m => this s m ▸ nil_mem_miss
      · ext s; rw [cupProduct_eq_take_mul_drop (n := 0) (by rintro (_ | ⟨_, _ | _⟩) <;> simp) nil]; cases s <;> simp [nil]
    | cons i l ih =>
      rw [List.nodup_cons] at nd
      obtain ⟨α, a1, a2, a3⟩ := ih nd.2
      have e1 : F (flat b l) = F (half (flat b l) (b.coord i)) ∩ F (half (flat b l) (-b.coord i)) := Set.ext fun s =>
        ⟨fun m => ⟨fun y a b => m y a b.1, fun y a b => m y a b.1⟩,
          fun m y a c => (le_total 0 (b.coord i y)).elim (m.1 y a ⟨c, ·⟩) fun l => m.2 y a ⟨c, neg_nonneg.2 l⟩⟩
      have e2 : F (flat b (i :: l)) = F (half (flat b l) (b.coord i)) ∪ F (half (flat b l) (-b.coord i)) := Set.ext fun s =>
        ⟨fun m => or_iff_not_imp_left.2 fun n y y1 y2 => n fun x x1 x2 => by
          obtain ⟨z, z1, z2⟩ := (((convex_convexHull ℝ _).inter (flat b l).convex).linear_image (b.coord i)).ordConnected.out
            ⟨y, ⟨y1, y2.1⟩, rfl⟩ ⟨x, ⟨x1, x2.1⟩, rfl⟩ ⟨neg_nonneg.1 y2.2, x2.2⟩
          exact m z z1.1 ⟨z1.2, z2⟩,
        fun m y a c => m.elim (· y a ⟨c.1, Eq.ge c.2⟩) (· y a ⟨c.1, neg_nonneg.2 (Eq.le c.2)⟩)⟩
      rw [e1] at a1 a3
      obtain ⟨α, β, ka, kb, rfl⟩ := a1.split
      rw [funext cupProduct_add_left, Set.inter_union_distrib_right] at a3
      have := a3.step (su ka) (su kb) (ac _ _ (neg_mem (basis_mem_flat b nd.1)) (by simp)) (ac _ _ (basis_mem_flat b nd.1) (by simp))
      rw [← Set.union_union_distrib_right, cc ka] at this
      have fc {B} {α : _ → ZMod p} (a : Kills (F B) α) : Kills (F B) (cob α) := fun s m =>
        AddSubgroup.mem_bot.1 (cob_mem fun t le _ => a t (miss_anti (List.map_subset _ le) m))
      rw [e2]
      exact ⟨_, fun s m => m.elim (fc ka s) fun m => by simpa [cob_add, fc kb s m] using congrFun a2 s, funext fun _ => cob_cob, this⟩
  obtain ⟨α, a1, a2, a3⟩ := key _ (List.nodup_finRange _)
  rw [flat_eq b (by simp)] at a1 a3
  obtain ⟨m, u, u1, u2⟩ := h.gen α a1 a2
  refine a3.change (su h.supp) (by rw [cc h.supp, h.closed]; exact funext fun _ => AW_mem_addSubgroup (S := ⊥) (by simp)) fun w kw e =>
    a3.ne (fun s => m * w s + OrientedSphereDiagram.cp u η s) (fun s m => by simp [kw s m, su u1 s m]) (funext fun s => ?_)
  rw [cob_add, cob_mul, e, cc u1, funext u2, cupProduct_add_left]
  exact congrArg (· + _) ((map_alexanderWhitney₂ (.mulLeft m) _ s).trans (congrArg (AlexanderWhitney · s) (by ext; simp; ring)))

variable [StableData p] [Stable p]

theorem linTw_prod (r : Representation ℝ Γ W) (r' : Representation ℝ Γ W') : linTw p (r.prod r') = linTw p r * linTw p r' := by
  obtain ⟨χ, θ, h⟩ := exists_lin p r
  obtain ⟨χ', θ', h'⟩ := exists_lin p r'
  obtain ⟨ψ, η, k⟩ := exists_lin p (r.prod r')
  let π : Γ × W × W' → Γ × W := Prod.map id Prod.fst
  let π' : Γ × W × W' → Γ × W' := Prod.map id Prod.snd
  have ba := Bas.cp (fun e v => (v.1, e, v.2.2)) (by intros; rfl) (by intros; rfl) (h.bas (π := π) (surjective_id.prodMap Prod.fst_surjective))
    (h'.bas (π := π') (surjective_id.prodMap Prod.snd_surjective))
  rw [funext (cupProduct_eq_take_mul_drop (n := finrank ℝ W) (α := fun s => θ (s.map π)) (η := fun s => θ' (s.map π')) (fun s l => h.len _ (by simpa)) (h'.len _ (by simp)))] at ba
  set K := List.map (Prod.snd ∘ π) ⁻¹' miss {0} ∪ List.map (Prod.snd ∘ π') ⁻¹' miss {0}
  let Φ : Sys (ZMod p) Γ _ (ZMod p) := { sphSys (ZMod p) (r.prod r') with null := fun s => ⨅ _ : s ∉ K, ⊥ }
  have nu (s a) : a ∈ Φ.null s ↔ s ∈ K ∨ a = 0 := (Submodule.mem_iInf _).trans or_iff_not_imp_left.symm
  have v : Φ.Valid := { k.sp.1.1 with
    null_anti := fun t s _ le a m => (nu _ _).2 (((nu _ _).1 m).imp_left (.imp (miss_anti (List.map_subset _ le)) (miss_anti (List.map_subset _ le))))
    null_act := fun γ s a m => (nu _ _).2 (((nu _ _).1 m).imp_left (.imp
      (fun m => by simpa [comp_def, Φ, π] using (map_miss_zero (r γ) (r.apply_bijective γ).1).2 m)
      fun m => by simpa [comp_def, Φ, π'] using (map_miss_zero (r' γ) (r'.apply_bijective γ).1).2 m)) }
  have me := means_of_line v (fun _ _ => trivial) nu
  obtain ⟨c, c1, c2⟩ := Fam.IsProd.exists_cup (F := me.fam) (F₁ := h.sp.1.fam) (F₂ := h'.sp.1.fam) (π₁ := π) (π₂ := π')
    (μ := fun _ => LinearMap.lsmul _ _) (U := .ofRep (line p (χ * χ')) (ActsByMeans.line _))
    ⟨fun _ _ => rfl, fun _ _ => rfl, fun _ _ _ => rfl, fun _ => .smul, fun _ s _ => .top (TensorProduct.lid _ _).bijective <| (em' (s ∈ K)).imp
      (fun n => eq_bot_iff.2 fun a m => ((nu s a).1 m).resolve_left n)
      (by refine .imp ?_ ?_ <;> exact fun m => eq_top_iff.2 fun a _ => mem_linSys.2 (.inl (by rwa [List.map_map])))⟩
    h.sp.3 h'.sp.3 (fun _ => LinearMap.lsmul _ _) (fun γ a b => mul_mul_mul_comm (χ γ) (χ' γ) a b) fun _ => .smul
  have tr := ba.tr (n := finrank ℝ W + finrank ℝ W') (Φ := Φ.res (MonoidHom.id Γ).ker.subtype) (fun _ _ => trivial) nu
    (fun s l => mul_eq_zero_of_right _ (h'.len _ (by simp; omega))) (v.res _ Subtype.val_injective) (.inl nil_mem_miss)
  have le (s) (m : s ∈ K) : s.map Prod.snd ∈ miss {0} := by
    rintro y a rfl
    obtain m | m := m
    exacts [(map_mem_miss (.fst ℝ W W') (B := {0})).1 (by rwa [List.map_map]) _ a rfl, (map_mem_miss (.snd ℝ W W') (B := {0})).1 (by rwa [List.map_map]) _ a rfl]
  refine (Sp.unique (q := .id Γ) (χ := χ * χ') (χ' := ψ) (c' := fun s a => a * η s) surjective_id
    (.cast ⟨me, ActsByMeans.line _, c1.congr fun j s l a _ => by simpa [mul_assoc] using c2 j s l a trivial 1 trivial⟩ (Pic.comap_id _).symm) tr
    ((k.sp.pull me (.id Γ) (π := id) (f := id) ⟨fun _ _ => rfl, fun _ _ => linOn_of_add (by simp), by intros; rfl, by simp,
      fun s _ a _ m => by simpa using ((nu s a).1 m).imp_left (le s)⟩ .id).congr (by simp)) (nz_of_ne (fun _ _ => trivial) nu k.len fun b kb e => ?_)).symm
  exact (k.thom 1).ne_prod (c := fun s => b (s.map (1, ·))) (fun s m => kb _ (.inl (by rwa [Set.mem_preimage, List.map_map])))
    (fun s m => kb _ (.inr (by rwa [Set.mem_preimage, List.map_map]))) (funext fun s => by simp [← cob_map, e])

end ArtinAllFields.SphereSpectrum.OrientedSphereDiagram
