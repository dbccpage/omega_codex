import Gln.ArtinConjecture.AllFields.Chains.PullbackCoefficients
import Gln.ArtinConjecture.AllFields.Chains.Index
noncomputable section
open scoped Classical
open Function
set_option linter.unusedSectionVars false
namespace ArtinAllFields.Ch.Fib
open ArtinSoluble.Z.K Pl
variable {R G Γ I J 𝒜 B M N W Y : Type} [CommRing R] [Group G] [Group Γ] [AddCommGroup B] [Module R B] [AddCommGroup M] [AddCommGroup N]
  [AddCommGroup W] [Module R W] {𝔉 : Fib G I} {D : ℕ} {α : G →* Equiv.Perm 𝒜} {good : Set 𝒜} {f : List 𝒜 → List I → ℤ}
  {Ψ : Sys R Γ J B} {Φ : Sys R (G × Γ) (I × J) (Y → W)} {mv : G × Γ → Y → Y} {k : B → Y → W} {ℓ : J → Y → 𝒜}

@[simp] theorem pull_nil (η : List (I × J) → (Y → W) → M) (x) : 𝔉.pull D f ℓ η [] x = 0 := by simp [pull]

@[simp] theorem pull_zero (s) (x : Y → W) : 𝔉.pull D f ℓ (fun _ _ => (0 : M)) s x = 0 := by simp [pull, sum]

theorem pull_eq_of_coef {J' Y' W' 𝒜' : Type} [AddCommGroup W'] (π : J' → J) {f' : List 𝒜' → List I → ℤ} {ℓ' : J' → Y' → 𝒜'}
    {η : List (I × J) → (Y → W) → M} {η' : List (I × J') → (Y' → W') → M} {s : List J'} {x x'}
    (e : ∀ u ⊆ s, ∀ t r, Pl.SimplexLiesOnProduct t s r → η (r.map (Prod.map id π)) (Pl.coef f ℓ x (u.map π) t) = η' r (Pl.coef f' ℓ' x' u t)) :
    𝔉.pull D f ℓ η (s.map π) x = 𝔉.pull D f' ℓ' η' s x' := by
  simp only [pull_eq, Pl.diag, Pl.term, ← List.map_take, ← List.map_drop, List.length_map]
  refine Finset.sum_congr rfl fun i _ => congrArg _ (congrArg _ (funext fun t => ?_))
  have := eilenbergZilber_list_map id π (η · (Pl.coef f ℓ x ((s.take (i + 1)).map π) t)) t (s.drop i)
  rw [List.map_id] at this
  exact this.trans (sh_congr fun r o => e _ (List.take_subset _ _) t r (o.mono (List.Subset.refl _) (List.drop_subset _ _)))

theorem pull_map {J' Y' W' : Type} [AddCommGroup W'] (π : J' → J) (e : Y' → Y) (w : Y' → W →+ W') (η : List (I × J) → (Y' → W') → M) (s h) :
    𝔉.pull D f ℓ (fun r h => η r fun y => w y (h (e y))) (List.map π s) h =
      𝔉.pull D f (fun j y => ℓ (π j) (e y)) (fun r => η (r.map (Prod.map id π))) s fun y => w y (h (e y)) :=
  pull_eq_of_coef π fun u _ t r _ => congrArg _ (funext fun y => by simp [Pl.coef, comp_def])

theorem pull_alexanderWhitney_projection_formula (g : ℕ) {m : List (I × J) → List J → (Y → W) → M} (nil : ∀ u x, m [] u x = 0) (n : ∀ r x, Normal (m r · x)) (s x) :
    𝔉.pull D f ℓ (fun r x => aw g (fun r u => m r (u.map Prod.snd) x) r) s x =
      (-1 : ℤ) ^ (D * g) • aw g (fun t u => 𝔉.pull D f ℓ (m · u) t x) s := by
  have e (x t v) := ez_aw_projection_formula g (m := (m · · x)) (funext (nil · x)) (n · x) t v
  simp only [pull, e]
  simp only [aw, Finset.smul_sum]
  symm
  refine Finset.sum_subset_zero_on_sdiff (by simp) (fun i l => ?_) fun i l => ?_
  · have : s.length - i - g = 0 := by simp at l; omega
    simp [this, sum]
  · have l : i < s.length - g := by simpa using l
    simp only [List.length_take, List.length_drop, List.take_take, List.drop_drop, List.drop_take]
    rw [smul_smul, ← pow_add, ← mul_add, show min (i + 1) (s.length - g) = i + 1 by omega, Nat.sub_right_comm _ g i,
      show i + (s.length - i - (g + 1)) = s.length - (g + 1) by omega]
    congr 3; omega

theorem IsPull.exists_sum (h : 𝔉.IsPull α good Ψ Φ mv k ℓ) (hf : 𝔉.IsFam D α good f) {s b} (hb : b ∈ Ψ.sub s) :
    ∃ z : List (I × J) × (List 𝒜 →₀ ℤ) →₀ ℤ,
      (∀ x ∈ z.support, x.1.length = D + s.length ∧ 𝔉.ok (x.1.map Prod.fst) ∧ x.1.map Prod.snd ⊆ s ∧
        (fun y => x.2 (s.map (ℓ · y)) • k b y) ∈ Φ.sub x.1) ∧
      ∀ (M : Type) [AddCommGroup M] (η : _ → _ → M), (∀ r, η r 0 = 0) →
        𝔉.pull D f ℓ η s (k b) = z.sum fun x n => n • η x.1 fun y => x.2 (s.map (ℓ · y)) • k b y := by
  have hu (i) := List.take_subset (i + 1) s
  choose c hc using fun i => coef_piece h hf hb (hu i)
  have F (i) : (support fun o : SimplexOrbits 𝔉 => Pl.coef f ℓ (k b) (s.take (i + 1)) o.out).Finite := coef_mem_fins h hf hb (hu i)
  refine ⟨∑ i ∈ Finset.range s.length, (-1 : ℤ) ^ (D * ((s.drop i).length + 1)) •
    ∑ o ∈ (F i).toFinset, ez (fun r => Finsupp.single (r, c i o.out) 1) o.out (s.drop i), ?_, fun M _ η z => ?_⟩
  · have sup {X : Type} (P : X → Prop) (z : X →₀ ℤ) (m : z ∈ Finsupp.supported ℤ ℤ {x | P x}) : ∀ x ∈ z.support, P x := fun x => @m x
    refine sup _ _ (Submodule.sum_mem _ fun i l => Submodule.smul_mem _ _ (Submodule.sum_mem _ fun o m =>
      Shuffle.ez_mem_of_forall_mem fun r ne len a₁ a₂ => Finsupp.single_mem_supported _ _ ?_))
    obtain ⟨y, a, n⟩ := coef_ne ((F i).mem_toFinset.1 m)
    obtain ⟨-, l', ok⟩ := coef_supp h hf hb (hu i) a n
    have q : Pl.SimplexLiesOnProduct o.out s r := ⟨ne, fun i => (a₁ i).1, fun j m => List.drop_subset _ _ ((a₂ j).1 m)⟩
    refine ⟨by simp at l l' len ⊢; omega, hf.valid.admissibleAnti₂ q.2.1 ok, q.2.2, ?_⟩
    simp only [hc]; exact (coef_sub h hf hb (hu i) q).1
  · rw [← Finsupp.linearCombination_apply, pull_eq]
    simp only [_root_.map_sum, map_zsmul, Shuffle.map_eilenbergZilber₂, Finsupp.linearCombination_single, one_smul, hc]
    refine Finset.sum_congr rfl fun i _ => congrArg _ (finsum_eq_sum_of_support_subset _ fun o m => (F i).mem_toFinset.2 fun e => m ?_)
    simp only at e; simp [e, z]

variable (𝔉 Φ f ℓ) in
def pullable (s : List J) : Submodule R (Y → W) :=
  ⨅ (u) (_ : u ⊆ s), (fins R (Y → W) 𝔉 ⊓ .pi .univ fun t => Pl.cell Φ t s).comap (σ₁₂ := .id R)
    ⟨⟨(Pl.coef f ℓ · u), fun _ _ => funext₂ fun _ _ => smul_add _ _ _⟩, fun r x => funext₂ fun _ y => smul_comm _ r (x y)⟩

theorem mem_pullable {s x} : x ∈ pullable 𝔉 f Φ ℓ s ↔ ∀ u ⊆ s, Pl.coef f ℓ x u ∈ fins R (Y → W) 𝔉 ∧ ∀ t, Pl.coef f ℓ x u t ∈ Pl.cell Φ t s := by
  simp [pullable]

theorem pull_lin [Module R M] {η : _ → _ → M} (hη : ∀ r, LinOn (Φ.sub r) (η r)) (s) : LinOn (pullable 𝔉 f Φ ℓ s) (𝔉.pull D f ℓ η s) := by
  have o (r) : η r 0 = 0 := (hη r).zero
  have F {z} (m : z ∈ fins R (Y → W) 𝔉) (v) := map_mem_fins m (fun t x => ez (η · x) t v) (by simp [o])
  refine ⟨fun x a x' a' => ?_, fun r x a => ?_⟩ <;> simp only [pull_eq, Pl.diag, ← Finset.sum_add_distrib, Finset.smul_sum, Pl.term] <;>
    refine Finset.sum_congr rfl fun i _ => ?_
  all_goals replace a := mem_pullable.1 a _ (List.take_subset (i + 1) s)
  · replace a' := mem_pullable.1 a' _ (List.take_subset (i + 1) s)
    rw [← smul_add, ← (sum_lin 𝔉).add _ (F a.1 _) _ (F a'.1 _)]; congr 2; ext t
    refine .trans ?_ ((cell_lin hη t (List.drop_subset i s)).add _ (a.2 t) _ (a'.2 t))
    exact sh_congr fun _ _ => congrArg _ (funext fun _ => smul_add _ _ _)
  · rw [smul_comm r, ← (sum_lin 𝔉).smul r _ (F a.1 _)]; congr 2; ext t
    refine .trans ?_ ((cell_lin hη t (List.drop_subset i s)).smul r _ (a.2 t))
    exact sh_congr fun _ _ => congrArg _ (funext fun y => smul_comm _ r (x y))

namespace IsPull
section
variable (h : 𝔉.IsPull α good Ψ Φ mv k ℓ) (hf : 𝔉.IsFam D α good f) {s : List J} {b : B} (hb : b ∈ Ψ.sub s) {η η' : List (I × J) → (Y → W) → M}
include h hf hb

theorem pullable : k b ∈ pullable 𝔉 f Φ ℓ s :=
  mem_pullable.2 fun _ hu => ⟨coef_mem_fins h hf hb hu, fun t => coef_cell h hf hb hu (List.Subset.refl t)⟩

theorem pull_congr (e : ∀ r, r ≠ [] → r.map Prod.snd ⊆ s → ∀ x ∈ Φ.sub r, η r x = η' r x) : 𝔉.pull D f ℓ η s (k b) = 𝔉.pull D f ℓ η' s (k b) := by
  nth_rw 1 [← s.map_id]
  exact pull_eq_of_coef id fun u hu t r o => by simpa using e r o.1 o.2.2 _ (coef_sub h hf hb hu o).1

theorem pull_null (n : b ∈ Ψ.null s) (e : ∀ r, ∀ x ∈ Φ.sub r, x ∈ Φ.null r → η r x = 0) : 𝔉.pull D f ℓ η s (k b) = 0 := by
  rw [← s.map_id, ← 𝔉.pull_zero (D := D) (f := f) (ℓ := ℓ) s (k b)]
  exact pull_eq_of_coef id fun u hu t r o => by simpa using e r _ (coef_sub h hf hb hu o).1 ((coef_sub h hf hb hu o).2 (.inr n))

theorem map_pull {F : Type} [FunLike F M N] [AddMonoidHomClass F M N] (φ : F) (o : ∀ r, η r 0 = 0) :
    φ (𝔉.pull D f ℓ η s (k b)) = 𝔉.pull D f ℓ (fun r x => φ (η r x)) s (k b) := by
  obtain ⟨z, -, e⟩ := h.exists_sum hf hb
  rw [e M η o, e N _ (by simp [o]), map_finsuppSum]; simp only [map_zsmul]

theorem pull_mem {σ : Type} [SetLike σ M] [AddSubgroupClass σ M] {S : σ} (o : ∀ r, η r 0 = 0)
    (m : ∀ r, r.length = D + s.length → 𝔉.ok (r.map Prod.fst) → r.map Prod.snd ⊆ s → ∀ x ∈ Φ.sub r, η r x ∈ S) : 𝔉.pull D f ℓ η s (k b) ∈ S := by
  obtain ⟨z, a, e⟩ := h.exists_sum hf hb
  rw [e M η o]
  exact _root_.sum_mem fun x l => zsmul_mem (m _ (a x l).1 (a x l).2.1 (a x l).2.2.1 _ (a x l).2.2.2) _

theorem pull_add (o : ∀ r, η r 0 = 0) (o' : ∀ r, η' r 0 = 0) :
    𝔉.pull D f ℓ (fun r x => η r x + η' r x) s (k b) = 𝔉.pull D f ℓ η s (k b) + 𝔉.pull D f ℓ η' s (k b) := by
  obtain ⟨z, -, e⟩ := h.exists_sum hf hb
  rw [e M η o, e M η' o', e M _ (by simp [o, o'])]; simp only [smul_add, Finsupp.sum_add]

theorem pull_sub (o : ∀ r, η r 0 = 0) (o' : ∀ r, η' r 0 = 0) :
    𝔉.pull D f ℓ (fun r x => η r x - η' r x) s (k b) = 𝔉.pull D f ℓ η s (k b) - 𝔉.pull D f ℓ η' s (k b) := by
  rw [eq_sub_iff_add_eq, ← h.pull_add hf hb (by simp [o, o']) o']; simp

theorem pull_sum {ι : Type} (T : Finset ι) {η : ι → List (I × J) → (Y → W) → M} (o : ∀ i ∈ T, ∀ r, η i r 0 = 0) :
    𝔉.pull D f ℓ (fun r x => ∑ i ∈ T, η i r x) s (k b) = ∑ i ∈ T, 𝔉.pull D f ℓ (η i) s (k b) := by
  obtain ⟨z, -, e⟩ := h.exists_sum hf hb
  rw [e M (fun r x => ∑ i ∈ T, η i r x) fun r => Finset.sum_eq_zero (o · · r), Finset.sum_congr rfl fun i m => e M _ (o i m)]
  simp only [Finset.smul_sum]; exact Finset.sum_comm

theorem pull_act (γ : Γ) : 𝔉.pull D f ℓ η (s.map (Ψ.act γ)) (k (Ψ.ρ γ b)) =
    𝔉.pull D f ℓ (fun r x => η (r.map (Φ.act (1, γ))) (Φ.ρ (1, γ) x)) s (k b) :=
  pull_eq_of_coef _ fun u hu t r _ => by
    rw [← coef_act h hf hb hu, h.act]; simp only [show 𝔉.act 1 = id from funext hf.valid.act_one, List.map_id]

theorem pull_cob [Module R M] (hη : (Φ.res (MonoidHom.inl G Γ)).IsCo η) :
    𝔉.pull D f ℓ (fun r x => cob (η · x) r) s (k b) = cob (𝔉.pull D f ℓ η · (k b)) s := by
  have o (r) : η r 0 = 0 := (hη.lin r).zero
  have z : Pl.coef f ℓ (k b) [] = 0 := by ext; simp [Pl.coef, hf.nil]
  simp only [pull_eq]
  refine .trans ?_ ((diag_cob (fun u v => (-1 : ℤ) ^ (D * (v.length + 1)) • Pl.term 𝔉 η (Pl.coef f ℓ (k b) u) v) s).trans ?_)
  · refine Finset.sum_congr rfl fun i _ => ?_
    have (c : List J → M) (v : List J) : cob (fun v => (-1 : ℤ) ^ (D * (v.length + 1)) • c v) v = (-1 : ℤ) ^ (D * v.length) • cob c v := by
      rw [← cob_smul]; exact cob_congr fun t _ e => by rw [e]
    beta_reduce
    rw [term_cob h hf hb (List.take_subset _ _) hη (List.drop_subset _ _), cob_smul, this]
    simp only [mul_add, pow_add, mul_one]
    rcases neg_one_pow_eq_or ℤ D with e | e <;> rw [e] <;> module
  · simp [z, Pl.term, o, sum]

end
variable [Module R M]

theorem pull_add_right {k'} (h : 𝔉.IsPull α good Ψ Φ mv k ℓ) (h' : 𝔉.IsPull α good Ψ Φ mv k' ℓ) (hf : 𝔉.IsFam D α good f) {s b} (hb : b ∈ Ψ.sub s)
    {η : _ → _ → M} (hη : ∀ r, LinOn (Φ.sub r) (η r)) : 𝔉.pull D f ℓ η s (k b + k' b) = 𝔉.pull D f ℓ η s (k b) + 𝔉.pull D f ℓ η s (k' b) :=
  (pull_lin hη s).add _ (h.pullable hf hb) _ (h'.pullable hf hb)

theorem pull_sum_right {ι : Type} {T : Finset ι} {k : ι → B → Y → W} (h : ∀ i ∈ T, 𝔉.IsPull α good Ψ Φ mv (k i) ℓ) (hf : 𝔉.IsFam D α good f) {s b}
    (hb : b ∈ Ψ.sub s) {η : _ → _ → M} (hη : ∀ r, LinOn (Φ.sub r) (η r)) : 𝔉.pull D f ℓ η s (∑ i ∈ T, k i b) = ∑ i ∈ T, 𝔉.pull D f ℓ η s (k i b) :=
  lin_sum (pull_lin hη s) fun i m => (h i m).pullable hf hb

theorem add {k'} (h : 𝔉.IsPull α good Ψ Φ mv k ℓ) (h' : 𝔉.IsPull α good Ψ Φ mv k' ℓ) : 𝔉.IsPull α good Ψ Φ mv (fun b => k b + k' b) ℓ := by
  have ne {b y} (n : (k b + k' b) y ≠ 0) : k b y ≠ 0 ∨ k' b y ≠ 0 := support_add (k b) (k' b) n
  refine ⟨h.base, h.valid, h.act, h.mv_one, h.mv_mul, h.ρ, fun s n => ⟨fun a ha b hb => ?_, fun r a ha => ?_⟩, fun γ j b hb => ?_,
    fun j b hb y n => (ne n).elim (h.lat j b hb y) (h'.lat j b hb y), fun s n b hb => ?_, fun s b hb a r n o l => ?_, fun s b hb a r n o l z => ?_⟩
  · rw [(h.lin s n).add a ha b hb, (h'.lin s n).add a ha b hb, add_add_add_comm]
  · rw [(h.lin s n).smul r a ha, (h'.lin s n).smul r a ha, smul_add]
  · rw [(h.valid.lin γ).map_add, h.eqv γ j b hb, h'.eqv γ j b hb]
  · obtain ⟨T, e⟩ := h.fin s n b hb
    obtain ⟨T', e'⟩ := h'.fin s n b hb
    exact ⟨T ∪ T', fun y n => by simpa [exists_or] using (ne n).imp (e y) (e' y)⟩
  · rw [Set.indicator_add']; exact add_mem (h.sub s b hb a r n o l) (h'.sub s b hb a r n o l)
  · rw [Set.indicator_add']; exact add_mem (h.null s b hb a r n o l z) (h'.null s b hb a r n o l z)

variable (h : 𝔉.IsPull α good Ψ Φ mv k ℓ) (hf : 𝔉.IsFam D α good f)
include h hf

theorem linOn {η : _ → _ → M} (hη : ∀ r, LinOn (Φ.sub r) (η r)) (s) : LinOn (Ψ.sub s) fun b => 𝔉.pull D f ℓ η s (k b) := by
  by_cases n : s = []; constructor <;> simp [n]
  refine ⟨fun a ha b hb => ?_, fun r a ha => ?_⟩
  · rw [(h.lin s n).add a ha b hb, (pull_lin hη s).add _ (h.pullable hf ha) _ (h.pullable hf hb)]
  · rw [(h.lin s n).smul r a ha, (pull_lin hη s).smul r _ (h.pullable hf ha)]

theorem isCo_pull {η : _ → _ → M} (hη : Φ.IsCo η) : Ψ.IsCo fun s b => 𝔉.pull D f ℓ η s (k b) :=
  ⟨fun _ => pull_nil _ _, h.linOn hf hη.lin, fun _ _ hb n => h.pull_null hf hb n hη.null, fun γ _ _ hb _ =>
    (h.pull_act hf hb γ).trans (h.pull_congr hf hb fun r _ _ x m => hη.inv _ r x m (h.valid.sub_act _ _ _ m))⟩

theorem desc_pull {η : _ → _ → M} (hη : Φ.IsCo η) {s b} (hb : b ∈ Ψ.sub s) : Φ.desc η (𝔉.pull D f ℓ Φ.of s (k b)) = 𝔉.pull D f ℓ η s (k b) := by
  rw [h.map_pull hf hb _ (by simp)]; exact h.pull_congr hf hb fun r _ _ x m => hη.desc_of m

theorem isCo {η : _ → _ → M} (hη : Φ.IsCo η) :
    (Ψ.IsCo fun s b => 𝔉.pull D f ℓ η s (k b)) ∧
      (Ψ.desc fun s b => 𝔉.pull D f ℓ η s (k b)) = Φ.desc η ∘ₗ Ψ.desc fun s b => 𝔉.pull D f ℓ Φ.of s (k b) :=
  ⟨h.isCo_pull hf hη, Sys.hom_ext fun s _ b hb => by
    rw [LinearMap.comp_apply, (h.isCo_pull hf hη).desc_of hb, (h.isCo_pull hf Φ.isCo_of).desc_of hb, h.desc_pull hf hη hb]⟩

theorem isHom : IsHom D (Ψ.desc fun s b => 𝔉.pull D f ℓ Φ.of s (k b)) := by
  have c := Φ.isCo_of
  refine (h.isCo_pull hf c).isHom h.base (fun s b hb => h.pull_mem hf hb (by simp) fun r l _ _ _ _ => Sys.of_mem (by omega)) fun s _ b hb => ?_
  rw [← h.pull_cob hf hb ⟨c.nil, c.lin, c.null, fun _ => c.inv _⟩, h.map_pull hf hb _ (by simp)]
  exact h.pull_congr hf hb fun r _ _ x m => h.valid.d_of m

theorem isLift (τ : Representation R Γ (Φ.res (MonoidHom.inl G Γ)).Ch) (hτ : ∀ γ, τ γ = Φ.deck _ (1, γ)) :
    Ψ.IsLift τ (fun s => Sys.chainsOnVertices _ {i | i.2 ∈ s}) D fun s b => 𝔉.pull D f ℓ (Sys.of _) s (k b) := by
  have c := (Φ.res (MonoidHom.inl G Γ)).isCo_of
  have v := h.valid
  refine ⟨⟨fun _ => pull_nil _ _, h.linOn hf c.lin, fun s b hb => h.pull_mem hf hb (by simp) fun r l _ _ _ _ => Sys.of_mem (by omega),
    fun s b hb => h.pull_mem hf hb (by simp) fun r _ _ l x _ => Submodule.subset_span ⟨r, x, fun i m => l (List.mem_map_of_mem m), rfl⟩,
    fun γ s b hb => ?_⟩, fun s b hb => ?_⟩
  · have : (Φ.res (MonoidHom.inl G Γ)).IsMap (Φ.res (MonoidHom.inl G Γ)) id (Φ.act (1, γ)) (Φ.ρ (1, γ)) :=
      ⟨by simp [← v.act_mul], fun _ _ => ⟨fun _ _ _ _ => (v.lin _).map_add _ _, fun _ _ _ => (v.lin _).map_smul _ _⟩, by simp [← v.ρ_mul],
        fun s _ => v.sub_act _ s, fun s _ a _ => v.null_act _ s a⟩
    rw [h.pull_act hf hb, h.map_pull hf hb _ (by simp), hτ]
    exact h.pull_congr hf hb fun r _ _ x m => (this.map_of m).symm
  · rw [← h.pull_cob hf hb c, h.map_pull hf hb _ (by simp)]
    exact h.pull_congr hf hb fun r _ _ x m => (v.res (MonoidHom.inl G Γ) (Prod.mk_left_injective 1)).d_of m

theorem cap_comp {Γ' J' B' Y' W' : Type} [Group Γ'] [AddCommGroup B'] [Module R B'] [AddCommGroup W'] [Module R W'] {Ψ' : Sys R Γ' J' B'}
    {Φ' : Sys R (G × Γ') (I × J') (Y' → W')} {mv' k' ℓ'} (h' : 𝔉.IsPull α good Ψ' Φ' mv' k' ℓ') {q q' π g c} {C : List J → (Y → W) → Y' → W'}
    (hc : Ψ.IsCap Ψ' q π g c) (hC : Φ.IsCap Φ' q' (Prod.map id π) g fun r => C (r.map Prod.snd)) (n : ∀ x, Normal (C · x))
    (e : ∀ s, ∀ b ∈ Ψ.sub s, ∀ u ⊆ s, ∀ v ⊆ s, v.length = g + 1 → ∀ t, C v (Pl.coef f ℓ (k b) u t) = Pl.coef f ℓ' (k' (c v b)) (u.map π) t) :
    Φ.cap Φ' (Prod.map id π) g (fun r => C (r.map Prod.snd)) ∘ₗ (Ψ.desc fun s b => 𝔉.pull D f ℓ Φ.of s (k b)) =
      (-1 : ℤ) ^ (D * g) • ((Ψ'.desc fun s b => 𝔉.pull D f ℓ' Φ'.of s (k' b)) ∘ₗ Ψ.cap Ψ' π g c) := by
  refine Sys.hom_ext fun s _ b hb => ?_
  simp only [LinearMap.smul_apply, LinearMap.comp_apply, Sys.cap]
  rw [(h.isCo_pull hf Φ.isCo_of).desc_of hb, h.desc_pull hf (hC.isCo h.valid h'.valid Φ'.isCo_of) hb, (hc.isCo h.base h'.base Ψ'.isCo_of).desc_of hb]
  refine (pull_alexanderWhitney_projection_formula g (m := fun r u x => Φ'.of (r.map (Prod.map id π)) (C u x)) (by simp)
    (fun r x s j t => (congrArg _ (n x s j t)).trans Sys.of_zero) s (k b)).trans (congrArg _ ?_)
  simp only [aw, cup]
  by_cases l : s.length - g = 0; simp [l]
  have l : (s.drop (s.length - (g + 1))).length = g + 1 := by simp; omega
  rw [(h'.isCo_pull hf Φ'.isCo_of).desc_of (h'.base.sub_anti (List.ne_nil_of_length_pos (by simp; omega))
    (List.map_subset π (List.take_subset (s.length - g) s)) (hc.sub s _ (List.drop_subset _ _) l b hb))]
  symm
  exact pull_eq_of_coef π fun u hu t r _ => by rw [e s b hb u (List.Subset.trans hu (List.take_subset _ _)) _ (List.drop_subset _ _) l]

end ArtinAllFields.Ch.Fib.IsPull
