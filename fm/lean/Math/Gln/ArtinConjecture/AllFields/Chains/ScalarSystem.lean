import Gln.ArtinConjecture.AllFields.Chains.ScalarPairing
noncomputable section
open scoped Classical
open Function
namespace ArtinAllFields.Ch
variable {R G G' Γ Γ' I J J' 𝒜 𝒜' Y Y' A B B' W M : Type} [CommRing R] [Group G] [Group G'] [Group Γ] [Group Γ'] [Group Y] [TopologicalSpace Y] [Group Y']
  [TopologicalSpace Y'] [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B] [AddCommGroup B'] [Module R B'] [AddCommGroup W] [AddCommGroup M]

variable (Γ Y) in
structure Scal (α : G →* Equiv.Perm 𝒜) (good : Set 𝒜) where
  emb : G →* Y
  rt : Γ →* Y
  U : Subgroup Y
  V : Subgroup Y
  lat : Y → 𝒜
  isOpen : IsOpen (U : Set Y)
  isCompact : IsCompact (U : Set Y)
  le : V ≤ U
  comm : ∀ γ, ∀ v ∈ V, Commute v (rt γ)
  lat_eq : ∀ x y, lat x = lat y ↔ x⁻¹ * y ∈ U
  lat_mul : ∀ γ x, lat (emb γ * x) = α γ (lat x)
  lat_good : ∀ x, lat x ∈ good
  cocompact : ∃ C, IsCompact C ∧ ∀ x, ∃ γ, emb γ * x ∈ C

def Sys.overBase (Φ : Sys R (G × Γ) (I × J) A) (𝔉 : Fib G I) (act : Γ' → J' → J') (q : Γ' → Γ) (π : J' → J) : Sys R (G × Γ') (I × J') A :=
  ⟨fun γ => Prod.map (𝔉.act γ.1) (act γ.2), fun γ => Φ.ρ (γ.1, q γ.2), fun r => Φ.sub (r.map (Prod.map id π)), fun r => Φ.null (r.map (Prod.map id π))⟩

namespace Scal
variable {α : G →* Equiv.Perm 𝒜} {good : Set 𝒜} (σ : Scal Γ Y α good) (𝔉 : Fib G I) (Ψ : Sys R Γ J B)

def comap (q : Γ' →* Γ) : Scal Γ' Y α good := { σ with rt := σ.rt.comp q, comm := fun _ => σ.comm _ }

def prod {α' : G' →* Equiv.Perm 𝒜'} {good'} (σ' : Scal Γ' Y' α' good') (β : G × G' →* Equiv.Perm (𝒜 × 𝒜')) (h : ∀ γ a, β γ a = (α γ.1 a.1, α' γ.2 a.2)) :
    Scal (Γ × Γ') (Y × Y') β (good ×ˢ good') :=
  ⟨σ.emb.prodMap σ'.emb, σ.rt.prodMap σ'.rt, σ.U.prod σ'.U, σ.V.prod σ'.V, Prod.map σ.lat σ'.lat, σ.isOpen.prod σ'.isOpen, σ.isCompact.prod σ'.isCompact,
    Subgroup.prod_mono σ.le σ'.le, fun _ _ m => Prod.ext (σ.comm _ _ m.1) (σ'.comm _ _ m.2), fun _ _ => Prod.ext_iff.trans ((σ.lat_eq _ _).and (σ'.lat_eq _ _)),
    fun _ _ => by rw [h]; exact Prod.ext (σ.lat_mul _ _) (σ'.lat_mul _ _), fun _ => ⟨σ.lat_good _, σ'.lat_good _⟩, by
      obtain ⟨C, c, k⟩ := σ.cocompact; obtain ⟨C', c', k'⟩ := σ'.cocompact
      exact ⟨_, c.prod c', fun x => ⟨(_, _), (k x.1).choose_spec, (k' x.2).choose_spec⟩⟩⟩

variable (R) in
def fns : Submodule R (Y → R) where
  carrier := {ψ | IsLocallyConstant ψ ∧ HasCompactSupport ψ ∧ ∀ v ∈ σ.V, ∀ x, ψ (x * v) = ψ x}
  zero_mem' := ⟨.const _, .zero, by simp⟩
  add_mem' a b := ⟨a.1.add b.1, a.2.1.add b.2.1, fun v m x => congrArg₂ (· + ·) (a.2.2 v m x) (b.2.2 v m x)⟩
  smul_mem' r _ a := ⟨a.1.comp (r • ·), a.2.1.comp_left (smul_zero r), fun v m x => congrArg (r • ·) (a.2.2 v m x)⟩

def mv : G × Γ →* Equiv.Perm Y := .mk' (fun γ => (Equiv.mulLeft (σ.emb γ.1)).trans (.mulRight (σ.rt γ.2)⁻¹)) fun _ _ => by ext; simp [mul_assoc]

variable (R) in
def rep : Representation R (G × Γ) (Y → R) :=
  ⟨⟨fun γ => .funLeft R R fun x => (σ.emb γ.1)⁻¹ * x * σ.rt γ.2, by ext; simp⟩, fun _ _ => by ext; simp [mul_assoc]⟩

theorem rep_apply (γ ψ x) : σ.rep R γ ψ x = ψ ((σ.emb γ.1)⁻¹ * x * σ.rt γ.2) := rfl

abbrev sys := 𝔉.tot Ψ.act (σ.rep R) (σ.fns R)

variable (R) in
abbrev fibre := 𝔉.sys (fun γ => (σ.rep R).comp (.inl G Γ) γ) (σ.fns R)

def base (Z : Set J) : Sys R Γ J R := ⟨Ψ.act, fun _ => id, fun s => if ∀ j ∈ s, j ∈ Z then ⊤ else ⊥, fun _ => ⊥⟩

structure Framed (Z : Set J) (g : J → Γ) : Prop where
  valid : Ψ.Valid
  act : ∀ γ, ∀ j ∈ Z, Ψ.act γ j ∈ Z ∧ g (Ψ.act γ j) = γ * g j
  mem : ∀ s, ∀ b ∈ Ψ.sub s, b ≠ 0 → ∀ j ∈ s, j ∈ Z

def ℓ (γ : Γ) (x : Y) : 𝒜 := σ.lat (x * σ.rt γ)

def lift (D : ℕ) (f : List 𝒜 → List I → ℤ) (g : J → Γ) (s : List J) (a : R) : (σ.sys 𝔉 Ψ).cover.Ch :=
  𝔉.pull D f (fun j => σ.ℓ (g j)) (Sys.of _) s fun _ => a

variable {𝔉 Ψ} {Z : Set J} {g : J → Γ} {D : ℕ} {f : List 𝒜 → List I → ℤ} {Φ : Sys R (G × Γ) (I × J) A} {μ : B → (Y → R) →ₗ[R] A}

theorem mem_base {s a} : a ∈ (base Ψ Z).sub s ↔ (a ≠ 0 → ∀ j ∈ s, j ∈ Z) := by
  dsimp only [base]; split_ifs with h; simpa using fun _ => h; simp [h]

theorem Framed.base (F : Framed Ψ Z g) : (base Ψ Z).Valid :=
  ⟨F.valid.act_one, F.valid.act_mul, F.valid.free, fun _ => LinearMap.id.isLinear, fun _ => rfl, fun _ _ _ => rfl,
    fun _ _ _ l _ m => mem_base.2 fun n j k => mem_base.1 m n j (l k), fun _ _ _ _ => le_rfl,
    fun γ _ _ m => mem_base.2 fun n => List.forall_mem_map.2 fun j k => (F.act γ j (mem_base.1 m n j k)).1, fun _ _ _ => id⟩

theorem Framed.isOne (F : Framed Ψ Z g) : Sys.IsOne (Scal.base Ψ Z) Ψ 1 := ⟨rfl, fun _ => rfl, fun s b m n => mem_base.2 fun _ => F.mem s b m n⟩

theorem mem_sub {r ψ} : ψ ∈ (σ.sys 𝔉 Ψ).sub r ↔ ψ ∈ σ.fns R ∧ (ψ ≠ 0 → 𝔉.ok (r.map Prod.fst)) := Fn.mem_sub (𝔉 := 𝔉) (ρ := 1)
theorem mem_null {r ψ} : ψ ∈ (σ.sys 𝔉 Ψ).null r ↔ (ψ ≠ 0 → 𝔉.bd (r.map Prod.fst)) := Fn.mem_null (𝔉 := 𝔉) (ρ := 1) (S := σ.fns R)

theorem eilenbergZilber_singleton_right {c : List (I × J) → M} (n : c [] = 0) (t j) : ez c t [j] = c (t.map (·, j)) := by
  obtain _ | ⟨x, t⟩ := t; simp [n]
  clear n
  induction t generalizing x c with
  | nil => simp [ez]
  | cons y t ih => rw [ez, ih]; simp

theorem pull_point {Y : Type} {η : List (I × J) → (Y → W) → M} (n : ∀ x, η [] x = 0) (ℓ : J → Y → 𝒜) (j x) :
    𝔉.pull D f ℓ η [j] x = 𝔉.cls f (ℓ j) (fun t => η (t.map (·, j))) x := by simp [Fib.pull, Fib.cls, eilenbergZilber_singleton_right, n]

theorem ℓ_mul (δ γ x) : σ.ℓ δ (σ.emb γ * x) = α γ (σ.ℓ δ x) := by rw [ℓ, mul_assoc, σ.lat_mul]; rfl

theorem ℓ_inv (δ x) {v} (m : v ∈ σ.V) : σ.ℓ δ (x * v) = σ.ℓ δ x := by
  rw [ℓ, (σ.comm δ v m).right_comm, eq_comm, ℓ, σ.lat_eq, inv_mul_cancel_left]; exact σ.le m

theorem _root_.ArtinAllFields.Ch.Sys.IsPairing.comap {σ : Scal Γ Y α good} (P : Sys.IsPairing (σ.sys 𝔉 Ψ) Ψ Φ μ) {Ψ' : Sys R Γ' J' B'} {q : Γ' →* Γ} {π φ}
    (m : Ψ'.IsMap Ψ q π φ) (w : Ψ'.Valid) (V : ((σ.comap q).sys 𝔉 Ψ').Valid) :
    (Sys.IsPairing ((σ.comap q).sys 𝔉 Ψ') Ψ' (Φ.overBase 𝔉 Ψ'.act q π) fun b => μ (φ b)) ∧
      (Φ.overBase 𝔉 Ψ'.act q π).IsMap Φ (Prod.map id q) (Prod.map id π) id := by
  have v := P.valid
  have e (γ i) : Prod.map id π ((Φ.overBase 𝔉 Ψ'.act q π).act γ i) = Φ.act (γ.1, q γ.2) (Prod.map id π i) := by
    rw [← P.same]; exact Prod.ext rfl (m.act _ _)
  have e' (γ) (r : List (I × J')) : (r.map ((Φ.overBase 𝔉 Ψ'.act q π).act γ)).map (Prod.map id π) = (r.map (Prod.map id π)).map (Φ.act (γ.1, q γ.2)) := by
    simp only [List.map_map, comp_def, e]
  have o {s : List J'} {r : List (I × J')} (o : ∀ i ∈ r, i.2 ∈ s) : ∀ i ∈ r.map (Prod.map id π), i.2 ∈ s.map π :=
    List.forall_mem_map.2 fun i k => List.mem_map_of_mem (o i k)
  have ne {s : List J'} {r : List (I × J')} (n : r ≠ []) (o : ∀ i ∈ r, i.2 ∈ s) := List.ne_nil_of_mem (o _ (List.head_mem n))
  exact ⟨⟨V, w, ⟨V.act_one, V.act_mul, V.free, fun _ => v.lin _, fun a => by simp only [Sys.overBase, Prod.snd_one, map_one]; exact v.ρ_one a,
      fun γ δ a => by simp [Sys.overBase, ← v.ρ_mul], fun _ _ n l => v.sub_anti (by simpa) (List.map_subset _ l),
      fun _ _ n l => v.null_anti (by simpa) (List.map_subset _ l), fun γ r a k => (congrArg Φ.sub (e' γ r)).ge (v.sub_act _ _ a k),
      fun γ r a k => (congrArg Φ.null (e' γ r)).ge (v.null_act _ _ a k)⟩, rfl, fun _ _ => rfl,
    fun s n => ⟨fun a i b j => by rw [(m.lin s n).add a i b j, (P.lin _ (by simpa)).add _ (m.sub s n a i) _ (m.sub s n b j)],
      fun r a i => by rw [(m.lin s n).smul r a i, (P.lin _ (by simpa)).smul r _ (m.sub s n a i)]⟩,
    fun γ s n b k r a l => by
      rw [m.eqv _ s n b k]; exact P.eqv (γ.1, q γ.2) _ (by simpa) _ (m.sub s n b k) (r.map (Prod.map id π)) a (by simpa [Fib.tot, comp_def] using! l),
    fun s b r a k n i l => P.sub (m.sub s (ne n i) b k) (by simpa) (o i) (by simpa [Fib.tot, comp_def] using! l),
    fun s b r a k n i l z => P.null (m.sub s (ne n i) b k) (by simpa) (o i) (by simpa [Fib.tot, comp_def] using! l)
      (z.imp (by simp [Fib.tot, comp_def]) (m.null s (ne n i) b k))⟩, e, fun _ _ => ⟨by simp, by simp⟩, fun _ _ _ _ _ => rfl, fun _ _ _ => id, fun _ _ _ _ => id⟩

theorem finite_image {Y V : Type} [TopologicalSpace Y] {f : Y → V} (l : IsLocallyConstant f) {C} (c : IsCompact C) : (f '' C).Finite := by
  let _ : TopologicalSpace V := ⊥
  have := discreteTopology_bot V
  exact (c.image l.continuous).finite_of_discrete

variable [IsTopologicalGroup Y]

theorem stable (γ ψ) (h : ψ ∈ σ.fns R) : σ.rep R γ ψ ∈ σ.fns R :=
  let e := (Homeomorph.mulLeft (σ.emb γ.1)⁻¹).trans (.mulRight (σ.rt γ.2))
  ⟨h.1.comp_continuous e.continuous, h.2.1.comp_homeomorph e, fun v m x => by rw [rep_apply, ← mul_assoc, (σ.comm _ v m).right_comm, h.2.2 v m]; rfl⟩

theorem valid (v : 𝔉.Valid) (w : Ψ.Valid) : (σ.sys 𝔉 Ψ).Valid := Fib.valid_tot v w σ.stable

theorem fibre_ℓ (δ a) : IsClopen {x | σ.ℓ δ x = a} ∧ IsCompact {x | σ.ℓ δ x = a} := by
  obtain e | ⟨y, rfl⟩ := {x | σ.ℓ δ x = a}.eq_empty_or_nonempty; simp [e, isClopen_empty]
  let e := (Homeomorph.mulRight (σ.rt δ)).trans (.mulLeft (y * σ.rt δ)⁻¹)
  rw [show {x | σ.ℓ δ x = σ.ℓ δ y} = e ⁻¹' σ.U from Set.ext fun _ => eq_comm.trans (σ.lat_eq _ _)]
  exact ⟨.preimage ⟨σ.U.isClosed_of_isOpen σ.isOpen, σ.isOpen⟩ e.continuous, e.isCompact_preimage.2 σ.isCompact⟩

theorem smooth_ℓ (δ) : IsLocallyConstant (σ.ℓ δ) := IsLocallyConstant.iff_isOpen_fiber.2 fun a => (σ.fibre_ℓ δ a).1.2

theorem smooth_map (g : J → Γ) : ∀ s : List J, IsLocallyConstant fun x => s.map fun j => σ.ℓ (g j) x
  | [] => .const _
  | j :: s => (σ.smooth_ℓ (g j)).comp₂ (smooth_map g s) _

theorem piece_mem (g : J → Γ) {s : List J} (n : s ≠ []) (a) (r : R) : {x | (s.map fun j => σ.ℓ (g j) x) = a}.indicator (fun _ => r) ∈ σ.fns R := by
  refine ⟨(σ.smooth_map g s).comp (Set.indicator {a} fun _ => r), ?_, fun v m x => by simp [Set.indicator, σ.ℓ_inv _ _ m]⟩
  obtain _ | ⟨j, s⟩ := s; contradiction
  have k := σ.fibre_ℓ (g j) (a.headD (σ.lat 1))
  exact .intro' k.2 k.1.1 fun x m => Set.indicator_of_notMem (by rintro rfl; exact m rfl) _

theorem isSoft (δ) : IsSoft α good ((σ.rep R).comp (.inl G Γ)) (σ.mv.comp (.inl G Γ)) (σ.fns R) (σ.ℓ δ) :=
  ⟨fun _ _ => ⟨.refl _ _, by simp [rep_apply, mv]⟩, fun _ => σ.stable _, fun _ _ _ _ => ⟨σ.lat_good _, by simp [mv, ℓ_mul]⟩,
    fun ψ h a => ⟨(σ.smooth_ℓ δ).comp₂ h.1 fun x r => Set.indicator {a} (fun _ => r) x, h.2.1.mono (by simp),
      fun v m x => by simp [Set.indicator, σ.ℓ_inv _ _ m, h.2.2 v m]⟩,
    fun _ h => (finite_image (σ.smooth_ℓ δ) h.2.1).subset (Set.image_mono subset_closure)⟩

theorem isSection (δ) (r : R) : IsSection α ((σ.rep R).comp (.inl G Γ)) (σ.fns R) (σ.ℓ δ) fun _ => r := by
  obtain ⟨C, c, k⟩ := σ.cocompact
  exact ⟨fun _ => rfl, fun a => by simpa using σ.piece_mem id (List.cons_ne_nil δ []) [a] r, (finite_image (σ.smooth_ℓ δ) c).toFinset,
    fun x _ => (k x).imp fun γ m => (Set.Finite.mem_toFinset _).2 ⟨_, m, σ.ℓ_mul ..⟩⟩

theorem isPull (v : 𝔉.Valid) (F : Framed Ψ Z g) : 𝔉.IsPull α good (base Ψ Z) (σ.sys 𝔉 Ψ) (fun γ => σ.mv γ) (fun a _ => a) fun j => σ.ℓ (g j) where
  base := F.base
  valid := σ.valid v F.valid
  act _ := rfl
  mv_one := by simp
  mv_mul := by simp only [map_mul]; simp
  ρ _ _ := ⟨.refl _ _, by simp [Fib.tot, rep_apply, mv, mul_assoc]⟩
  lin _ _ := ⟨fun _ _ _ _ => rfl, fun _ _ _ => rfl⟩
  eqv _ _ _ _ := rfl
  lat j b m y n := ⟨σ.lat_good _, fun γ => by simp [base, (F.act _ j (mem_base.1 m n j (by simp))).2, ℓ, mv, mul_assoc, σ.lat_mul]⟩
  fin s _ _ _ := σ.cocompact.elim fun C ⟨c, k⟩ => ⟨(finite_image (σ.smooth_map g s) c).toFinset,
    fun x _ => (k x).imp fun γ m => (Set.Finite.mem_toFinset _).2 ⟨_, m, by simp only [ℓ_mul]⟩⟩
  sub s b _ a r n o l := σ.mem_sub.2 ⟨σ.piece_mem g (by rintro rfl; simp [n] at l) a b, fun _ => o⟩
  null s b _ a r _ _ _ z := σ.mem_null.2 fun n => z.resolve_right (by rintro rfl; exact n (Set.indicator_zero _ _))

theorem isCarrier (h : 𝔉.IsFund D α good f) (F : Framed Ψ Z g) : ∃ τ : Representation R Γ (σ.sys 𝔉 Ψ).cover.Ch,
    (∀ γ, τ γ = (σ.sys 𝔉 Ψ).deck _ (1, γ)) ∧ (base Ψ Z).IsCarrier τ (σ.sys 𝔉 Ψ).car D :=
  h.isCarrier (σ.isSoft 1) F.base σ.stable fun s _ => by
    obtain e | e : (base Ψ Z).sub s = ⊤ ∨ (base Ψ Z).sub s = ⊥ := ite_eq_or_eq ..
    · rw [e]; exact .of_equiv Submodule.topEquiv.symm
    · rw [e]; infer_instance

theorem isLift (h : 𝔉.IsFam D α good f) (F : Framed Ψ Z g) {τ : Representation R Γ (σ.sys 𝔉 Ψ).cover.Ch} (hτ : ∀ γ, τ γ = (σ.sys 𝔉 Ψ).deck _ (1, γ)) :
    (base Ψ Z).IsLift τ (σ.sys 𝔉 Ψ).car D (σ.lift 𝔉 Ψ D f g) := (σ.isPull h.valid F).isLift h τ hτ

theorem map_lift (h : 𝔉.IsFam D α good f) (F : Framed Ψ Z g) {j} (m : j ∈ Z) (a : R) :
    Sys.map _ (σ.fibre R 𝔉) Prod.fst id (σ.lift 𝔉 Ψ D f g [j] a) = 𝔉.cls f (σ.ℓ (g j)) (Sys.of _) fun _ => a := by
  have P := σ.isPull h.valid F
  have ha : a ∈ (base Ψ Z).sub [j] := mem_base.2 (by simp [m])
  rw [lift, P.map_pull h ha _ fun _ => Sys.of_zero,
    P.pull_congr h ha (η' := fun r => (σ.fibre R 𝔉).of (r.map Prod.fst)) fun _ _ _ _ k => by exact Fib.isMap_tot_fst.map_of k, pull_point (by simp)]
  simp [comp_def]

theorem htpy (h : 𝔉.IsFund D α good f) (F : Framed Ψ Z g) (P : Sys.IsPairing (σ.sys 𝔉 Ψ) Ψ Φ μ) {L}
    (hL : ∀ τ : Representation R Γ (σ.sys 𝔉 Ψ).cover.Ch, (∀ γ, τ γ = (σ.sys 𝔉 Ψ).deck _ (1, γ)) → (base Ψ Z).IsLift τ (σ.sys 𝔉 Ψ).car D L) (u : R)
    (cl : ∀ j ∈ Z, ∃ y, Sys.map _ (σ.fibre R 𝔉) Prod.fst id (L [j] 1) = u • 𝔉.cls f (σ.ℓ (g j)) (Sys.of _) (fun _ => 1) + d y) :
    Htpy R D (Sys.pairing (σ.sys 𝔉 Ψ) Ψ Φ μ (L · 1)) ⇑(u • Sys.pairing (σ.sys 𝔉 Ψ) Ψ Φ μ (σ.lift 𝔉 Ψ D f g · 1)) := by
  obtain ⟨τ, hτ, c⟩ := σ.isCarrier h F
  have l := hL τ hτ; have l' := σ.isLift h.toIsFam F hτ
  refine P.htpy hτ F.isOne c l l' u fun j a m => Fib.bounds_car_of_bounds_fibre h.valid F.valid σ.stable (by simp)
    (sub_mem (l.mem _ a m) (Submodule.smul_mem _ u (l'.mem _ a m))) (by simpa using sub_mem (l.deg _ a m) (c.isDG.smul_mem u (l'.deg _ a m)))
    (by simp [l.closed _ a m, l'.closed _ a m, cob, l.nil, l'.nil]) ?_
  by_cases z : a = 0; exact ⟨0, by simp [z, (l.lin _).zero, (l'.lin _).zero]⟩
  have k := mem_base.1 m z
  obtain ⟨y, e⟩ := cl j (k j (by simp))
  rw [← σ.map_lift h.toIsFam F (k j (by simp))] at e
  rw [← mul_one a, ← smul_eq_mul, (l.lin _).smul a 1 (mem_base.2 fun _ => k), (l'.lin _).smul a 1 (mem_base.2 fun _ => k)]
  show ∃ y, d y = Sys.map _ (σ.fibre R 𝔉) Prod.fst id _
  exact ⟨a • y, by simp only [map_sub, map_smul, e, Sys.d_smul]; module⟩

theorem desc_pairing [Module R W] [Module R M] {Q : Type} {Φ : Sys R (G × Γ) (I × J) (Q → W)} {μ} (h : 𝔉.IsFund D α good f) (F : Framed Ψ Z g)
    (P : Sys.IsPairing (σ.sys 𝔉 Ψ) Ψ Φ μ) {e : Q → Y} {k : B → Q → W} {ℓ' : J → Q → 𝒜} (hμ : ∀ b ψ z, μ b ψ z = ψ (e z) • k b z) (k0 : k 0 = 0)
    (hℓ : ∀ b z j, k b z ≠ 0 → ℓ' j z = σ.ℓ (g j) (e z)) {η : _ → _ → M} (hη : Φ.IsCo η) {s b} (hb : b ∈ Ψ.sub s) :
    Φ.desc η (Sys.pairing (σ.sys 𝔉 Ψ) Ψ Φ μ (σ.lift 𝔉 Ψ D f g · 1) (Ψ.of s b)) = 𝔉.pull D f ℓ' η s (k b) := by
  by_cases z : b = 0
  · simp [z, k0, Fib.pull, ← Pi.zero_def, (hη.lin _).zero, Fib.sum]; simp [Pi.zero_def]
  obtain ⟨τ, hτ, -⟩ := σ.isCarrier h F
  have p := σ.isPull h.valid F; have hf := h.toIsFam; have o := F.isOne.mem s b hb z
  rw [Sys.pairing, (P.isCo hτ F.isOne (σ.isLift hf F hτ).1).desc_of hb, lift, P.ev_pull p hf o hb, p.map_pull hf o _ (by simp),
    p.pull_congr hf o fun r n l x m => hη.desc_of (P.sub hb n (fun i k => l (List.mem_map_of_mem k)) m)]
  have c (u : List J) (t) : (μ b fun y => f (u.map fun j => σ.ℓ (g j) y) t • (1 : R)) = fun z => f (u.map (ℓ' · z)) t • k b z := funext fun z => by
    by_cases n : k b z = 0 <;> simp [hμ, n, hℓ b z, Int.cast_smul_eq_zsmul]
  simp only [Fib.pull, c]

end ArtinAllFields.Ch.Scal
