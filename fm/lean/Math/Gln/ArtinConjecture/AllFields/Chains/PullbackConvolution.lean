import Gln.ArtinConjecture.AllFields.Chains.PullbackLatticeHomotopy
noncomputable section
open scoped Classical
open Function
set_option linter.unusedSectionVars false
namespace ArtinAllFields.Ch.Cv
open ArtinSoluble.Z.K
open ArtinAllFields.Ch.Pl
variable {R G Γ I J Q 𝒜 B M N W W' Y : Type} [CommRing R] [Group G] [Group Γ] [AddCommGroup B] [Module R B] [AddCommGroup M] [AddCommGroup N] [Fintype Q]
  [AddCommGroup W] [Module R W] [AddCommGroup W'] [Module R W'] {𝔉 : Fib G I} {D : ℕ} {α : G →* Equiv.Perm 𝒜} {good : Set 𝒜} {f : List 𝒜 → List I → ℤ}
  {Ψ : Sys R Γ J B} {Φ Φ' : Sys R (G × Γ) (I × J) (Y → W)} {mv : G × Γ → Y → Y} {k : B → Y → W} {ℓ ℓ' : J → Y → 𝒜}

theorem relat (h : 𝔉.IsPull α good Ψ Φ mv k ℓ) (hf : 𝔉.IsFam D α good f)
    (lat : ∀ j b y, k b y ≠ 0 → ℓ' j y ∈ good ∧ ∀ γ, ℓ' (Ψ.act γ.2 j) (mv γ y) = α γ.1 (ℓ' j y))
    (fin : ∀ j, ∀ b ∈ Ψ.sub [j], ∀ a, (ℓ' j '' {y | k b y ≠ 0 ∧ ℓ j y = a}).Finite)
    (sub : ∀ s, ∀ b ∈ Ψ.sub s, ∀ a a' r, r ≠ [] → 𝔉.ok (r.map Prod.fst) → r.map Prod.snd ⊆ s →
      let x := {y | s.map (ℓ · y) = a ∧ s.map (ℓ' · y) = a'}.indicator (k b)
      x ∈ Φ.sub r ∧ (𝔉.bd (r.map Prod.fst) ∨ b ∈ Ψ.null s → x ∈ Φ.null r)) : 𝔉.IsPull α good Ψ Φ mv k ℓ' := by
  have orb {s b} (hb : b ∈ Ψ.sub s) (n : s ≠ []) : ∃ T : Finset (List 𝒜), ∀ y, k b y ≠ 0 → ∃ γ, (s.map (ℓ · y) ++ s.map (ℓ' · y)).map (α γ) ∈ T := by
    obtain ⟨T, hT⟩ := h.fin s n b hb
    let Z := {y | k b y ≠ 0 ∧ s.map (ℓ · y) ∈ T}
    have F {j} (m : j ∈ s) : (ℓ j '' Z).Finite := fin_entry (T.finite_toSet.subset (Set.image_subset_iff.2 fun _ m => m.2)) m
    have : ∀ j ∈ s, (ℓ' j '' Z).Finite := fun j m => ((F m).biUnion fun a _ => fin j b (mem_one h hb m) a).subset (by
      rintro _ ⟨y, my, rfl⟩; exact Set.mem_biUnion (Set.mem_image_of_mem _ my) ⟨y, ⟨my.1, rfl⟩, rfl⟩)
    refine ⟨Finset.image₂ (· ++ ·) T (fin_map this).toFinset, fun y z => (hT y z).imp fun γ m => ?_⟩
    have E (j) (m : j ∈ s) : ℓ j (mv (γ, 1) y) = α γ (ℓ j y) := by simpa [h.base.act_one] using (h.lat j b (mem_one h hb m) y z).2 (γ, 1)
    have E' (j) : ℓ' j (mv (γ, 1) y) = α γ (ℓ' j y) := by simpa [h.base.act_one] using (lat j b y z).2 (γ, 1)
    refine Finset.mem_image₂.2 ⟨_, m, _, (Set.Finite.mem_toFinset _).2 ⟨mv (γ, 1) y, ⟨?_, by rwa [List.map_congr_left E]⟩, rfl⟩, by simp [E', comp_def]⟩
    obtain ⟨e, he⟩ := h.ρ (γ, 1) y
    have := he (k b)
    rw [h.eqv _ _ b (mem_one h hb (List.head_mem n)), h.base.ρ_one] at this
    simpa [this]
  have key s b (hb : b ∈ Ψ.sub s) (a : List 𝒜) (r : List (I × J)) (n : r ≠ []) (l : r.map Prod.snd ⊆ s) (S : Submodule R (Y → W))
      (m : ∀ a a', {y | s.map (ℓ · y) = a ∧ s.map (ℓ' · y) = a'}.indicator (k b) ∈ S) : {y | s.map (ℓ' · y) = a}.indicator (k b) ∈ S := by
    obtain ⟨j, mj⟩ : ∃ j, j ∈ s := (List.exists_mem_of_ne_nil (r.map Prod.snd) (by simpa)).imp fun _ m => l m
    obtain ⟨T, hT⟩ := orb hb (List.ne_nil_of_mem mj)
    let L (y) := (s.map (ℓ · y), s.map (ℓ' · y))
    obtain ⟨c, e⟩ := exists_piece L (fun y => if (L y).2 = a then 1 else 0) (k b) (fun y y' e => by simp only [e]) (by
      refine ((a.finite_toSet.biUnion fun x _ => fin_star hf.comm hf.good_act T x).image fun a => (a.take s.length, a.drop s.length)).subset ?_
      rintro _ ⟨y, ⟨z, e⟩, rfl⟩
      obtain rfl := (ite_ne_right_iff.1 e).1
      refine ⟨s.map (ℓ · y) ++ s.map (ℓ' · y), Set.mem_biUnion (List.mem_map_of_mem mj) ⟨?_, List.mem_append_right _ (List.mem_map.2 ⟨j, mj, rfl⟩), hT y z⟩, by simp [L]⟩
      simp only [List.forall_mem_append, List.forall_mem_map]
      exact ⟨fun j m => (h.lat j b (mem_one h hb m) y z).1, fun j _ => (lat j b y z).1⟩)
    convert piece_mem (L := L) (h := k b) (S := S) (fun ⟨a, a'⟩ => by simpa only [L, Prod.mk.injEq] using m a a') c using 1
    rw [e]; ext; simp [L, Set.indicator_apply]
  refine ⟨h.base, h.valid, h.act, h.mv_one, h.mv_mul, h.ρ, h.lin, h.eqv, fun j b _ => lat j b, fun s n b hb => ?_,
    fun s b hb a r n o l => key s b hb a r n l _ fun a a' => (sub s b hb a a' r n o l).1,
    fun s b hb a r n o l z => key s b hb a r n l _ fun a a' => (sub s b hb a a' r n o l).2 z⟩
  obtain ⟨T, hT⟩ := orb hb n
  exact ⟨T.image (List.drop s.length), fun y z => (hT y z).imp fun γ m => Finset.mem_image.2 ⟨_, m, by simp⟩⟩

theorem prism_congr {c c' : List (J ⊕ J) → M} {s : List J} (h : ∀ u, u.map fold ≠ [] → u.map fold ⊆ s → c u = c' u) :
    prism .inr .inl c s = prism .inr .inl c' s := by
  rw [← sub_eq_zero, ← prism_sub]
  refine prism_mem (S := (⊥ : AddSubgroup M)) fun t m l => sub_eq_zero.2 (h t (by simpa using List.ne_nil_of_length_eq_add_one l) (List.forall_mem_map.2 fun i k => ?_))
  obtain ⟨x, m, rfl | rfl⟩ := m i k <;> exact m

theorem prism_map (g : J → J) (c : List (J ⊕ J) → M) (s : List J) : prism .inr .inl c (s.map g) = prism .inr .inl (fun u => c (u.map (Sum.map g g))) s := by
  induction s generalizing c with
  | nil => rfl
  | cons x s ih => simp [prism, ih, comp_def]

theorem prism_isCo [Module R M] (v : Ψ.Valid) (v' : (cylinderSystem Ψ).Valid) {η : _ → _ → M} (h : (cylinderSystem Ψ).IsCo η) : Ψ.IsCo fun s b => prism .inr .inl (η · b) s := by
  refine ⟨fun _ => rfl, fun s => ⟨fun a x b y => ?_, fun r a x => ?_⟩, fun s a x z => ?_, fun γ s a x _ => ?_⟩
  · rw [← sub_eq_iff_eq_add, ← prism_sub]
    exact prism_congr fun u n l => sub_eq_of_eq_add ((h.lin u).add a (v.sub_anti n l x) b (v.sub_anti n l y))
  · exact (prism_congr fun u n l => (h.lin u).smul r a (v.sub_anti n l x)).trans (map_prism (LinearMap.lsmul R M r) _ _ _ _).symm
  · exact (prism_congr fun u n l => h.null u a (v.sub_anti n l x) (v.null_anti n l z)).trans (map_prism (0 : M →+ M) _ _ 0 _).symm
  · rw [prism_map]; exact prism_congr fun u n l => h.inv γ u a (v.sub_anti n l x) (v'.sub_act γ u a (v.sub_anti n l x))

variable (w : Q → R) (e : Q → Y → Y)

def tot : (Q × Y → W) →ₗ[R] Y → W := ∑ i, w i • LinearMap.funLeft R W (i, ·)

@[simp] theorem tot_apply (x : Q × Y → W) (y) : tot w x y = ∑ i, w i • x (i, y) := by simp [tot]

def op (x : Y → W) : Y → W := tot w fun z => x (e z.1 z.2)

variable (Φ) in
def cover : Sys R (G × Γ) (I × J) (Q × Y → W) :=
  ⟨Φ.act, fun γ x z => Φ.ρ γ (fun y => x (z.1, y)) z.2, fun r => (Φ.sub r).comap (tot w), fun r => (Φ.null r).comap (tot w)⟩

theorem tot_ρ (v : Φ.Valid) (γ x) : tot w ((cover Φ w).ρ γ x) = Φ.ρ γ (tot w x) := by
  change _ = (v.lin γ).mk' _ _
  simp only [tot, LinearMap.sum_apply, map_sum, LinearMap.smul_apply, map_smul]; rfl

theorem valid_over (v : Φ.Valid) : (cover Φ w).Valid :=
  ⟨v.act_one, v.act_mul, v.free, fun γ => ⟨fun _ _ => funext fun z => congrFun ((v.lin γ).1 _ _) z.2, fun _ _ => funext fun z => congrFun ((v.lin γ).2 _ _) z.2⟩,
    by simp [cover, v.ρ_one], fun _ _ _ => by simp only [cover, v.ρ_mul],
    fun _ _ n l => Submodule.comap_mono (v.sub_anti n l), fun _ _ n l => Submodule.comap_mono (v.null_anti n l), fun γ r x m => Submodule.mem_comap.2 (tot_ρ w v γ x ▸ v.sub_act γ r _ m),
    fun γ r x m => Submodule.mem_comap.2 (tot_ρ w v γ x ▸ v.null_act γ r _ m)⟩

variable (𝔉 D f ℓ ℓ') in
def hco (η : List (I × J) → (Y → W) → M) (s : List J) (x : Y → W) : M := prism .inr .inl (fun u =>
  𝔉.pull D f (Sum.elim (fun j (z : Q × Y) => ℓ j (e z.1 z.2)) fun j z => ℓ' j z.2) (fun r x => η (r.map (Prod.map id fold)) (tot w x)) u fun z => x (e z.1 z.2)) s

variable (𝔉 α good Ψ Φ Φ' mv k ℓ ℓ') in
structure Data (O : Set Y) : Prop where
  pull : 𝔉.IsPull α good Ψ Φ mv k ℓ
  valid : Φ'.Valid
  act : Φ'.act = Φ.act
  ρ : Φ'.ρ = Φ.ρ
  eqv : ∀ γ i x y, Φ.ρ γ (fun y => x (e i y)) y = Φ.ρ γ x (e i y)
  comm : ∀ γ i y, e i (mv γ y) = mv γ (e i y)
  dom : ∀ b i y, k b (e i y) ≠ 0 → y ∈ O
  lat : ∀ j, ∀ y ∈ O, ℓ' j y ∈ good ∧ ∀ γ, ℓ' (Ψ.act γ.2 j) (mv γ y) = α γ.1 (ℓ' j y)
  fin : ∀ j, ∀ b ∈ Ψ.sub [j], ∀ a i, (ℓ' j '' {y | k b (e i y) ≠ 0 ∧ ℓ j (e i y) = a}).Finite
  sub : ∀ r, ∀ x ∈ Φ.sub r, op w e x ∈ Φ'.sub r
  null : ∀ r, ∀ x ∈ Φ.null r, ∀ Z : Set Y, Z.indicator (op w e x) ∈ Φ'.null r
  cut : ∀ r, ∀ x ∈ Φ'.sub r, support x ⊆ O → ∀ j a, {y | ℓ' j y = a}.indicator x ∈ Φ'.sub r

namespace Data
variable {w e} {O : Set Y} (h : Data 𝔉 α good Ψ Φ Φ' mv k ℓ ℓ' w e O) (hf : 𝔉.IsFam D α good f)
include h hf

theorem cylinder : 𝔉.IsPull α good (cylinderSystem Ψ) (productCylinder 𝔉 Ψ (cover Φ' w)) (fun γ z => (z.1, mv γ z.2)) (fun b z => k b (e z.1 z.2))
    (Sum.elim (fun j (z : Q × Y) => ℓ j (e z.1 z.2)) fun j z => ℓ' j z.2) := by
  have p := h.pull
  have h₁ : 𝔉.IsPull α good Ψ (cover Φ' w) (fun γ z => (z.1, mv γ z.2)) (fun b z => k b (e z.1 z.2)) fun j z => ℓ j (e z.1 z.2) :=
    ⟨p.base, valid_over w h.valid, fun γ => (congrFun h.act γ).trans (p.act γ), by simp [p.mv_one], fun _ _ _ => by simp only [p.mv_mul],
      fun γ z => (p.ρ γ z.2).imp fun c k x => by simp [cover, h.ρ, k],
      fun s n => ⟨fun a x b y => by rw [(p.lin s n).add a x b y]; rfl, fun r a x => by rw [(p.lin s n).smul r a x]; rfl⟩,
      fun γ j b m => by simp only [cover, h.ρ, h.eqv, p.eqv γ j b m], fun j b m z n => by simpa only [h.comm] using p.lat j b m _ n,
      fun s n b m => (p.fin s n b m).imp fun _ k _ => k _, fun s b m a r n o l => h.sub r _ (p.sub s b m a r n o l),
      fun s b m a r n o l z => by have := h.null r _ (p.null s b m a r n o l z) .univ; rwa [Set.indicator_univ] at this⟩
  refine (fun fin sub => h₁.cylinder (relat (ℓ' := fun j z => ℓ' j z.2) h₁ hf (fun j b z n => h.lat j _ (h.dom b _ _ n)) fin sub) hf fin sub) (fun j b m a => ?_) ?_
  · refine (Set.finite_iUnion (h.fin j b m a)).subset ?_
    rintro _ ⟨z, m, rfl⟩; exact Set.mem_iUnion.2 ⟨z.1, z.2, m, rfl⟩
  intro s b m a a' r n o l x
  have : tot w x = {y | s.map (ℓ' · y) = a'}.indicator (op w e ({y | s.map (ℓ · y) = a}.indicator (k b))) := by
    ext y; by_cases q : s.map (ℓ' · y) = a' <;> simp [x, op, Set.indicator_apply, q]
  have cut x (m : x ∈ Φ'.sub r) (o : support x ⊆ O) (s : List J) a : {y | s.map (ℓ' · y) = a}.indicator x ∈ Φ'.sub r := by
    induction s generalizing a with
    | nil => cases a <;> simp [m, -Set.indicator_empty, Set.indicator_empty']
    | cons j s ih =>
      rcases a with _ | ⟨a, t⟩; simp [-Set.indicator_empty, Set.indicator_empty']
      have := h.cut r _ (ih t) (fun y n => o (Set.indicator_apply_ne_zero.1 n).2) j a
      rw [Set.indicator_indicator] at this; simp only [List.map_cons, List.cons.injEq]; exact this
  simp only [cover, Submodule.mem_comap, this]
  refine ⟨cut _ (h.sub r _ (p.sub s b m a r n o l)) (fun y n => ?_) _ _, fun z => h.null r _ (p.null s b m a r n o l z) _⟩
  rw [mem_support, op, tot_apply] at n
  obtain ⟨i, -, n⟩ := Finset.exists_ne_zero_of_sum_ne_zero n
  exact h.dom b i y (Set.indicator_apply_ne_zero.1 (right_ne_zero_of_smul n)).2

variable [Module R M] {η : List (I × J) → (Y → W) → M} (hη : Φ'.IsCo η)
include hη

omit hf in
theorem co : (productCylinder 𝔉 Ψ (cover Φ' w)).IsCo fun r x => η (r.map (Prod.map id fold)) (tot w x) :=
  Sys.IsMap.isCo (Φ := productCylinder 𝔉 Ψ (cover Φ' w)) (Ψ := Φ') (π := Prod.map id fold) (q := id) (f := tot w) ⟨by simp [h.act, h.pull.act], fun _ _ => ⟨by simp, by simp⟩, fun γ _ _ x _ => tot_ρ w h.valid γ x, fun _ _ _ m => m, fun _ _ _ _ m => m⟩ hη

theorem isCo : Ψ.IsCo fun s b => hco 𝔉 D f ℓ ℓ' w e η s (k b) := prism_isCo h.pull.base (h.cylinder hf).base ((h.cylinder hf).isCo_pull hf (h.co hη))

theorem isCo_op : Ψ.IsCo fun s b => 𝔉.pull D f ℓ' η s (op w e (k b)) := by
  have i : Ψ.IsMap (cylinderSystem Ψ) id .inr id := ⟨by simp, fun _ _ => ⟨by simp, by simp⟩, by simp, by simp, by simp⟩
  convert i.isCo ((h.cylinder hf).isCo_pull hf (h.co hη)) using 3
  symm; refine Fib.pull_eq_of_coef Sum.inr fun u _ t r _ => congrArg₂ η ?_ ?_
  · simp [comp_def, Prod.map]
  · ext; simp [Pl.coef, op, comp_def, Finset.smul_sum, smul_comm (w _)]

theorem homotopy [DifferentialGrading M] {n : ℤ} (hom : IsHom n (Φ'.desc η)) : let H := Ψ.desc fun s b => hco 𝔉 D f ℓ ℓ' w e η s (k b)
    Deg (D + n + 1) H ∧ ∀ s, ∀ b ∈ Ψ.sub s,
      𝔉.pull D f ℓ (fun r x => η r (op w e x)) s (k b) - 𝔉.pull D f ℓ' η s (op w e (k b)) = d (H (Ψ.of s b)) + H (d (Ψ.of s b)) := by
  have C := h.cylinder hf; have c := h.isCo hf hη; have v := h.pull.base
  have o r := ((h.co hη).lin r).zero
  refine ⟨fun i x => Sys.mem_of_deg _ fun s b m l => ?_, fun s b m => ?_⟩
  · rw [c.desc_of m]
    refine prism_mem fun u k l' => C.pull_mem hf (s := u) (v.sub_anti (by simpa using List.ne_nil_of_length_eq_add_one l') (List.forall_mem_map.2 fun i q => ?_) m) o fun r l'' _ _ x m => ?_
    · obtain ⟨x, m, rfl | rfl⟩ := k i q <;> exact m
    rw [← hη.desc_of m, show i + (D + n + 1) = i + D + 1 + n by ring]
    exact hom.deg (Sys.of_mem (by rw [List.length_map]; omega))
  rw [c.desc_of m, c.desc_d v m]; unfold hco
  rw [cob_prism, map_prism, add_sub, eq_sub_iff_add_eq']
  refine congrArg₂ (· + ·) (prism_congr fun u n l => ?_) (congrArg₂ (· - ·) (.symm ?_) (.symm ?_))
  · have m : b ∈ (cylinderSystem Ψ).sub u := v.sub_anti n l m
    rw [← C.pull_cob hf m ⟨(h.co hη).nil, (h.co hη).lin, (h.co hη).null, fun _ => (h.co hη).inv _⟩, C.map_pull hf m _ o]
    refine C.pull_congr hf m fun r _ _ x m => ?_
    rw [← hη.desc_of m, hom.comm, hη.desc_d h.valid m, cob_map]
  all_goals exact Fib.pull_eq_of_coef _ fun u _ t r _ => congrArg₂ η (by simp [comp_def, Prod.map]) (by ext; simp [Pl.coef, op, comp_def, Finset.smul_sum, smul_comm (w _)])

theorem natural {F : Type} [FunLike F M N] [AddMonoidHomClass F M N] (φ : F) (η' : List (I × J) → (Y → W') → N) {s b} (m : b ∈ Ψ.sub s) (x' : Y → W')
    (key : ∀ r (n : (J → 𝒜) → (J → 𝒜) → ℤ), let x := fun y => ∑ i, w i • n (ℓ · (e i y)) (ℓ' · y) • k b (e i y)
      x ∈ Φ'.sub r → φ (η r x) = η' r fun y => ∑ i, w i • n (ℓ · (e i y)) (ℓ' · y) • x' (e i y)) :
    φ (hco 𝔉 D f ℓ ℓ' w e η s (k b)) = hco 𝔉 D f ℓ ℓ' w e η' s x' := by
  refine (map_prism φ _ _ _ _).trans (prism_congr fun u n l => ?_)
  have m : b ∈ (cylinderSystem Ψ).sub u := h.pull.base.sub_anti n l m
  rw [(h.cylinder hf).map_pull hf m _ fun r => ((h.co hη).lin r).zero]
  conv_lhs => rw [← u.map_id]
  refine Fib.pull_eq_of_coef _ fun v l t r o => ?_
  have mem := Submodule.mem_comap.1 (coef_sub (h.cylinder hf) hf m l o).1
  have E {W : Type} [AddCommGroup W] [Module R W] (x : Y → W) :
      tot w (Pl.coef f (Sum.elim (fun j (z : Q × Y) => ℓ j (e z.1 z.2)) fun j z => ℓ' j z.2) (fun z => x (e z.1 z.2)) v t) =
        fun y => ∑ i, w i • f (v.map (Sum.elim (ℓ · (e i y)) (ℓ' · y))) t • x (e i y) := by
    ext y; rw [tot_apply]; refine Finset.sum_congr rfl fun i _ => ?_
    unfold Pl.coef; congr 4; ext (j | j) <;> rfl
  simp only [Prod.map_id, List.map_id, E] at mem ⊢
  exact key _ (fun a b => f (v.map (Sum.elim a b)) t) mem

end ArtinAllFields.Ch.Cv.Data
