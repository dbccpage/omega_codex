import Gln.ArtinConjecture.AllFields.Chains.PullbackConvolution
noncomputable section
open scoped Classical
open Function
namespace ArtinAllFields.Ch.EndomorphismConvolution
open ArtinSoluble.Z.K
open ArtinAllFields.Ch.Pl
open Cv (relat prism_congr prism_isCo)
variable {R G Γ I J Q 𝒜 B M N W W' Y : Type} [CommRing R] [Group G] [Group Γ] [AddCommGroup B] [Module R B] [AddCommGroup M] [AddCommGroup N] [Fintype Q]
  [AddCommGroup W] [Module R W] [AddCommGroup W'] [Module R W'] {𝔉 : Fib G I} {D : ℕ} {α : G →* Equiv.Perm 𝒜} {good : Set 𝒜} {f : List 𝒜 → List I → ℤ}
  {Ψ : Sys R Γ J B} {Φ Φ' : Sys R (G × Γ) (I × J) (Y → W)} {mv : G × Γ → Y → Y} {k : B → Y → W} {ℓ ℓ' : J → Y → 𝒜}

variable (w : Q → Module.End R W) (e : Q → Y → Y)

def tot : (Q × Y → W) →ₗ[R] Y → W := ∑ i, (w i).compLeft Y ∘ₗ LinearMap.funLeft R W (i, ·)

@[simp] theorem tot_apply (x : Q × Y → W) (y) : tot w x y = ∑ i, w i • x (i, y) := by simp [tot]

def op (x : Y → W) : Y → W := tot w fun z => x (e z.1 z.2)

variable (Φ) in
def cover : Sys R (G × Γ) (I × J) (Q × Y → W) :=
  ⟨Φ.act, fun γ x z => Φ.ρ γ (fun y => x (z.1, y)) z.2, fun r => (Φ.sub r).comap (tot w), fun r => (Φ.null r).comap (tot w)⟩

theorem tot_ρ (v : Φ.Valid) (hw : ∀ γ i x, Φ.ρ γ (w i ∘ x) = w i ∘ Φ.ρ γ x) (γ x) : tot w ((cover Φ w).ρ γ x) = Φ.ρ γ (tot w x) := by
  change _ = (v.lin γ).mk' _ _
  simp only [tot, LinearMap.sum_apply, map_sum]
  exact Finset.sum_congr rfl fun i _ => (hw γ i fun y => x (i, y)).symm

theorem valid_over (v : Φ.Valid) (hw : ∀ γ i x, Φ.ρ γ (w i ∘ x) = w i ∘ Φ.ρ γ x) : (cover Φ w).Valid :=
  ⟨v.act_one, v.act_mul, v.free, fun γ => ⟨fun _ _ => funext fun z => congrFun ((v.lin γ).1 _ _) z.2, fun _ _ => funext fun z => congrFun ((v.lin γ).2 _ _) z.2⟩,
    by simp [cover, v.ρ_one], fun _ _ _ => by simp only [cover, v.ρ_mul],
    fun _ _ n l => Submodule.comap_mono (v.sub_anti n l), fun _ _ n l => Submodule.comap_mono (v.null_anti n l), fun γ r x m => Submodule.mem_comap.2 (tot_ρ w v hw γ x ▸ v.sub_act γ r _ m),
    fun γ r x m => Submodule.mem_comap.2 (tot_ρ w v hw γ x ▸ v.null_act γ r _ m)⟩

variable (𝔉 D f ℓ ℓ') in
def hco (η : List (I × J) → (Y → W) → M) (s : List J) (x : Y → W) : M := prism .inr .inl (fun u =>
  𝔉.pull D f (Sum.elim (fun j (z : Q × Y) => ℓ j (e z.1 z.2)) fun j z => ℓ' j z.2) (fun r x => η (r.map (Prod.map id fold)) (tot w x)) u fun z => x (e z.1 z.2)) s

variable (𝔉 α good Ψ Φ Φ' mv k ℓ ℓ') in
structure Data (O : Set Y) : Prop where
  pull : 𝔉.IsPull α good Ψ Φ mv k ℓ
  valid : Φ'.Valid
  wt : ∀ γ i x, Φ'.ρ γ (w i ∘ x) = w i ∘ Φ'.ρ γ x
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
    ⟨p.base, valid_over w h.valid h.wt, fun γ => (congrFun h.act γ).trans (p.act γ), by simp [p.mv_one], fun _ _ _ => by simp only [p.mv_mul],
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
  Sys.IsMap.isCo (Φ := productCylinder 𝔉 Ψ (cover Φ' w)) (Ψ := Φ') (π := Prod.map id fold) (q := id) (f := tot w) ⟨by simp [h.act, h.pull.act], fun _ _ => ⟨by simp, by simp⟩, fun γ _ _ x _ => tot_ρ w h.valid h.wt γ x, fun _ _ _ m => m, fun _ _ _ _ m => m⟩ hη

theorem isCo : Ψ.IsCo fun s b => hco 𝔉 D f ℓ ℓ' w e η s (k b) := prism_isCo h.pull.base (h.cylinder hf).base ((h.cylinder hf).isCo_pull hf (h.co hη))

theorem isCo_op : Ψ.IsCo fun s b => 𝔉.pull D f ℓ' η s (op w e (k b)) := by
  have i : Ψ.IsMap (cylinderSystem Ψ) id .inr id := ⟨by simp, fun _ _ => ⟨by simp, by simp⟩, by simp, by simp, by simp⟩
  convert i.isCo ((h.cylinder hf).isCo_pull hf (h.co hη)) using 3
  symm; refine Fib.pull_eq_of_coef Sum.inr fun u _ t r _ => congrArg₂ η ?_ ?_
  · simp [comp_def, Prod.map]
  · ext; simp [Pl.coef, op, comp_def, Finset.smul_sum]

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
  all_goals exact Fib.pull_eq_of_coef _ fun u _ t r _ => congrArg₂ η (by simp [comp_def, Prod.map]) (by ext; simp [Pl.coef, op, comp_def, Finset.smul_sum])

theorem natural {F : Type} [FunLike F M N] [AddMonoidHomClass F M N] (φ : F) (η' : List (I × J) → (Y → W') → N) {s b} (m : b ∈ Ψ.sub s) (L : W →+ W')
    {w' : Q → Module.End R W'} (hw : ∀ i x, L (w i x) = w' i (L x)) (key : ∀ r, ∀ x ∈ Φ'.sub r, φ (η r x) = η' r (L ∘ x)) :
    φ (hco 𝔉 D f ℓ ℓ' w e η s (k b)) = hco 𝔉 D f ℓ ℓ' w' e η' s (L ∘ k b) := by
  refine (map_prism φ _ _ _ _).trans (prism_congr fun u n l => ?_)
  have m : b ∈ (cylinderSystem Ψ).sub u := h.pull.base.sub_anti n l m
  rw [(h.cylinder hf).map_pull hf m _ fun r => ((h.co hη).lin r).zero]
  conv_lhs => rw [← u.map_id]
  refine Fib.pull_eq_of_coef _ fun v l t r o => ?_
  simp only [Prod.map_id, List.map_id]
  rw [key _ _ (Submodule.mem_comap.1 (coef_sub (h.cylinder hf) hf m l o).1)]
  congr 1; ext; simp [Pl.coef, hw]

end ArtinAllFields.Ch.EndomorphismConvolution.Data
