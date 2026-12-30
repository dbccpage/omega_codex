import Gln.ArtinConjecture.AllFields.Chains.FundamentalChainDefs
import Gln.ArtinConjecture.AllFields.Chains.Basic
import Gln.ArtinConjecture.AllFields.Chains.ListFormulas
noncomputable section
open scoped Classical
open Function
set_option linter.unusedSectionVars false
namespace ArtinAllFields.Ch.Pl
open ArtinSoluble.Z.K
variable {R G I J X 𝒜 A M N W Y : Type} [CommRing R] [AddCommGroup A] [Module R A] [AddCommGroup M] [AddCommGroup N] [AddCommGroup W]

def SimplexLiesOnProduct (t : List I) (v : List J) (r : List (I × J)) : Prop := r ≠ [] ∧ r.map Prod.fst ⊆ t ∧ r.map Prod.snd ⊆ v

section
variable {t t' : List I} {v v' : List J} {c c' : List (I × J) → M}

theorem SimplexLiesOnProduct.mono {r} (h : SimplexLiesOnProduct t v r) (a : t ⊆ t') (b : v ⊆ v') : SimplexLiesOnProduct t' v' r := ⟨h.1, List.Subset.trans h.2.1 a, List.Subset.trans h.2.2 b⟩

theorem sh_nil : ez c [] v = 0 := by rw [ez]
theorem sh_nil' : ez c t [] = 0 := by cases t <;> rw [ez]

theorem sh_congr (h : ∀ r, SimplexLiesOnProduct t v r → c r = c' r) : ez c t v = ez c' t v := by
  obtain ⟨z, a, b⟩ := exists_finsupp_eilenbergZilber_eq_sum t v
  rw [b, b]
  exact Finsupp.sum_congr fun r m => by rw [h r ⟨(a r m).1, fun i => ((a r m).2.2.1 i).1, fun i => ((a r m).2.2.2 i).1⟩]

theorem sh_zero : ez (fun _ => (0 : M)) t v = 0 := by
  obtain ⟨z, -, b⟩ := exists_finsupp_eilenbergZilber_eq_sum t v
  rw [b]; simp

theorem sh_lin [Module R M] {S : Submodule R A} {η : List (I × J) → A → M} (h : ∀ r, SimplexLiesOnProduct t v r → LinOn S (η r)) :
    LinOn S fun x => ez (η · x) t v := by
  obtain ⟨z, -, e⟩ := exists_finsupp_eilenbergZilber_eq_sum t v
  refine ⟨fun a ha b hb => (sh_congr fun r o => (h r o).add a ha b hb).trans ?_, fun x a ha => (sh_congr fun r o => (h r o).smul x a ha).trans ?_⟩
  · simp only [e, smul_add, Finsupp.sum_add]
  · simp only [e, Finsupp.smul_sum, smul_comm x]

end

def diag (m : List J → List J → M) (s : List J) : M := ∑ k ∈ Finset.range s.length, m (s.take (k + 1)) (s.drop k)

theorem diag_cons (m : List J → List J → M) (x s) : diag m (x :: s) = diag (fun u => m (x :: u)) s + m [x] (x :: s) := by
  simp [diag, Finset.sum_range_succ']

theorem diag_cob (m : List J → List J → M) (s) : diag (fun u v => cob (m · v) u - (-1 : ℤ) ^ u.length • cob (m u) v) s =
    cob (diag m) s + m [] s - (-1 : ℤ) ^ s.length • m s [] := by
  induction s generalizing m with
  | nil => simp [diag]
  | cons x s ih =>
    have : diag (fun u v => cob (m · v) (x :: u) - (-1 : ℤ) ^ (x :: u).length • cob (m (x :: u)) v) s =
        diag m s - diag (fun u v => cob (fun u => m (x :: u) v) u - (-1 : ℤ) ^ u.length • cob (m (x :: u)) v) s := by
      simp only [diag]; rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun k _ => by simp only [cob_cons, List.length_cons]; module
    rw [diag_cons, this, ih fun u => m (x :: u)]
    simp only [cob_cons, diag_cons, cob_add, cob_nil, List.length_cons, List.length_nil]; module

section
variable [Module R M] {S : Submodule R A} {θ : A → M} (h : LinOn S θ)
include h

theorem lin_mono {T : Submodule R A} (l : T ≤ S) : LinOn T θ := ⟨fun a ha b hb => h.add a (l ha) b (l hb), fun r a ha => h.smul r a (l ha)⟩
theorem lin_sub {a b} (ha : a ∈ S) (hb : b ∈ S) : θ (a - b) = θ a - θ b := h.lm.map_sub ⟨a, ha⟩ ⟨b, hb⟩
theorem lin_zsmul (n : ℤ) {a} (ha : a ∈ S) : θ (n • a) = n • θ a := map_zsmul h.lm n ⟨a, ha⟩

theorem lin_sum {T : Finset X} {a : X → A} (m : ∀ i ∈ T, a i ∈ S) : θ (∑ i ∈ T, a i) = ∑ i ∈ T, θ (a i) := by
  rw [← T.sum_coe_sort, ← T.sum_coe_sort]
  have := map_sum h.lm (fun i : T => (⟨a i, m i i.2⟩ : S)) .univ
  refine Eq.trans ?_ this
  exact congrArg θ (by simp)

theorem lin_cob {u : List X} {a : List X → A} (m : ∀ t ⊆ u, a t ∈ S) : θ (cob a u) = cob (fun t => θ (a t)) u := by
  induction u generalizing a with
  | nil => exact h.zero
  | cons x u ih =>
    have k := fun t (l : t ⊆ u) => m _ (List.cons_subset_cons x l)
    rw [cob_cons, cob_cons, lin_sub h (m _ (by simp)) (cob_mem fun t l _ => k t l), ih k]

end

def faces (t : List I) : List I →₀ ℤ := cob (Finsupp.single · 1) t

theorem faces_apply (t r : List I) : faces t r = cob (fun u => if u = r then (1 : ℤ) else 0) t :=
  (map_cob (Finsupp.applyAddHom (M := ℤ) r) _ t).trans (by simp [Finsupp.single_apply])

theorem faces_zero {t r : List I} (h : ¬ r ⊆ t) : faces t r = 0 := by
  rw [faces_apply]; exact (cob_congr fun u l _ => if_neg (by rintro rfl; exact h l)).trans cob_zero

theorem cob_faces (c : List I → M) (t) : cob c t = ∑ᶠ r, faces t r • c r := by
  rw [finsum_eq_sum_of_support_subset (s := (faces t).support) _ fun r m => Finsupp.mem_support_iff.2 (left_ne_zero_of_smul m)]
  exact .trans (by simp) (map_cob (Finsupp.linearCombination ℤ c) (Finsupp.single · 1) t).symm

theorem bdry_faces {c : List I → M} {r} (T : Finset (List I)) (h : ∀ t, r ⊆ t → c t ≠ 0 → t ∈ T) : bdry c r = ∑ t ∈ T, faces t r • c t := by
  simp only [bdry, ← faces_apply]
  exact finsum_eq_sum_of_support_subset _ fun t m => h t (not_not.1 (mt faces_zero (left_ne_zero_of_smul m))) (right_ne_zero_of_smul m)

theorem fin_map {Z : Set Y} {g : J → Y → X} {s : List J} (h : ∀ j ∈ s, (g j '' Z).Finite) : ((fun y => s.map (g · y)) '' Z).Finite := by
  induction s with
  | nil => exact (Set.finite_singleton []).subset (by simp)
  | cons j s ih =>
    refine ((h j (by simp)).image2 List.cons (ih fun j m => h j (by simp [m]))).subset ?_
    rintro _ ⟨y, m, rfl⟩; exact ⟨_, ⟨y, m, rfl⟩, _, ⟨y, m, rfl⟩, rfl⟩

theorem exists_piece (L : Y → X) (n : Y → ℤ) (h : Y → W) (fac : FactorsThrough n L) (fin : (L '' {y | h y ≠ 0 ∧ n y ≠ 0}).Finite) :
    ∃ c : X →₀ ℤ, (fun y => c (L y) • h y) = fun y => n y • h y := by
  refine ⟨.ofSupportFinite _ (fin.subset (Set.support_indicator_subset (f := extend L n 0))), funext fun y => ?_⟩
  by_cases e : h y = 0; simp [e]
  rw [Finsupp.ofSupportFinite_coe, Set.indicator_apply, fac.extend_apply]
  by_cases z : n y = 0; simp [z]
  rw [if_pos ⟨y, ⟨e, z⟩, rfl⟩]

theorem piece_mem [Module R W] {L : Y → X} {h : Y → W} {S : Submodule R (Y → W)} (m : ∀ a, {y | L y = a}.indicator h ∈ S) (c : X →₀ ℤ) :
    (fun y => c (L y) • h y) ∈ S := by
  convert S.sum_mem (t := c.support) fun a _ => zsmul_mem (m a) (c a) using 1
  ext y; simp only [Finset.sum_apply, Pi.smul_apply]; simp +contextual [Set.indicator_apply]

abbrev SimplexOrbits (𝔉 : Fib G I) : Type := Quot fun s t : List I => ∃ γ, s.map (𝔉.act γ) = t

variable (R M) in
def fins [Module R M] (𝔉 : Fib G I) : Submodule R (List I → M) where
  carrier := {z | (support fun o : SimplexOrbits 𝔉 => z o.out).Finite}
  zero_mem' := by simp
  add_mem' a b := (Set.Finite.union a b).subset (support_add _ _)
  smul_mem' r _ a := Set.Finite.subset a fun _ m => right_ne_zero_of_smul (a := r) m

theorem sum_lin [Module R M] (𝔉 : Fib G I) : LinOn (fins R M 𝔉) 𝔉.sum :=
  ⟨fun _ a _ b => finsum_add_distrib a b, fun r _ a => (smul_finsum' r a).symm⟩

theorem map_mem_fins [Module R M] {𝔉 : Fib G I} {z} (h : z ∈ fins R A 𝔉) (θ : List I → A → M) (o : ∀ t, θ t 0 = 0) :
    (fun t => θ t (z t)) ∈ fins R M 𝔉 := Set.Finite.subset h fun _ m e => m ((congrArg _ e).trans (o _))

variable [Group G] {𝔉 : Fib G I}

theorem mv_one (v : 𝔉.Valid) (t : List I) : t.map (𝔉.act 1) = t := List.map_id'' v.act_one t
theorem mv_mv (v : 𝔉.Valid) (γ δ) (t : List I) : (t.map (𝔉.act δ)).map (𝔉.act γ) = t.map (𝔉.act (γ * δ)) := by simp [v.act_mul]
theorem mv_inv (v : 𝔉.Valid) (γ) : LeftInverse (List.map (𝔉.act γ⁻¹)) (List.map (𝔉.act γ)) := fun t => by rw [mv_mv v, inv_mul_cancel, mv_one v]

theorem act_inj (v : 𝔉.Valid) (i) : Injective (𝔉.act · i) := fun γ δ (e : 𝔉.act γ i = 𝔉.act δ i) =>
  inv_mul_eq_one.1 (v.free _ i (by rw [v.act_mul, ← e, ← v.act_mul, inv_mul_cancel, v.act_one]))

theorem exists_rep (v : 𝔉.Valid) (t : List I) : ∃ γ, t.map (𝔉.act γ) = (Quot.mk _ t : SimplexOrbits 𝔉).out := by
  have : Equivalence fun s t : List I => ∃ γ, s.map (𝔉.act γ) = t :=
    ⟨fun _ => ⟨1, mv_one v _⟩, by rintro s _ ⟨γ, rfl⟩; exact ⟨_, mv_inv v γ s⟩, by rintro s _ _ ⟨γ, rfl⟩ ⟨δ, rfl⟩; exact ⟨_, (mv_mv v _ _ _).symm⟩⟩
  exact this.eqvGen_iff.1 (Quot.eqvGen_exact (Quot.out_eq _).symm)

theorem transport (v : 𝔉.Valid) (w : List I → List I → M) (inv : ∀ γ t r, w (t.map (𝔉.act γ)) (r.map (𝔉.act γ)) = w t r)
    (n₁ : ∀ r, w [] r = 0) (n₂ : ∀ t, w t [] = 0) (fin : (support fun p : SimplexOrbits 𝔉 × List I => w p.1.out p.2).Finite) :
    (𝔉.sum fun t => ∑ᶠ r, w t r) = 𝔉.sum fun r => ∑ᶠ t, w t r := by
  choose g hg using exists_rep v
  let σ (p : SimplexOrbits 𝔉 × List I) : SimplexOrbits 𝔉 × List I := (Quot.mk _ p.2, p.1.out.map (𝔉.act (g p.2)))
  have a (p) : w (σ p).2 (σ p).1.out = w p.1.out p.2 := by simp only [σ, ← hg, inv]
  have b (p) : w (σ p).1.out (σ p).2 = w p.2 p.1.out := by simp only [σ, ← hg, inv]
  have c (p : SimplexOrbits 𝔉 × List I) (n : p.1.out ≠ []) : σ (σ p) = p := by
    have e : Quot.mk _ (σ p).2 = p.1 := ((Quot.out_eq p.1).symm.trans (Quot.sound ⟨g p.2, rfl⟩)).symm
    have := hg (σ p).2
    rw [e] at this
    obtain ⟨i, m⟩ := List.exists_mem_of_ne_nil _ n
    have := act_inj v i (List.map_inj_left.1 ((mv_mv v _ _ _).symm.trans (this.trans (mv_one v _).symm)) i m)
    refine Prod.ext e ?_
    change (Quot.mk _ p.2 : SimplexOrbits 𝔉).out.map (𝔉.act (g (σ p).2)) = _
    rw [← hg, mv_mv v, this, mv_one v]
  have bij : Set.BijOn σ (support fun p => w p.1.out p.2) (support fun p => w p.2 p.1.out) :=
    Set.InvOn.bijOn (f' := σ) ⟨fun p m => c p fun e => m (by simp only [e, n₁]), fun p m => c p fun e => m (by simp only [e, n₂])⟩
      (fun p m => (a p).trans_ne m) fun p m => (b p).trans_ne m
  have fin' := fin.image σ
  rw [bij.image_eq] at fin'
  refine (finsum_curry _ fin).symm.trans (.trans ?_ (finsum_curry _ fin'))
  rw [← finsum_mem_support, ← finsum_mem_support fun p : SimplexOrbits 𝔉 × List I => w p.2 p.1.out]
  exact finsum_mem_eq_of_bijOn σ bij fun p _ => (a p).symm

theorem stokes (v : 𝔉.Valid) (κ : List I → List I → M) (inv : ∀ γ t, ∀ r ⊆ t, κ (List.map (𝔉.act γ) t) (r.map (𝔉.act γ)) = κ t r)
    (nil : ∀ t, κ t [] = 0) (fin : (support fun o : SimplexOrbits 𝔉 => κ o.out).Finite) :
    (𝔉.sum fun t => cob (κ t) t) = 𝔉.sum fun r => bdry (κ · r) r := by
  simp only [bdry, ← faces_apply]; simp only [cob_faces]
  refine transport v _ (fun γ t r => ?_) (fun r => ?_) (by simp [nil]) ?_
  · have : faces (t.map (𝔉.act γ)) (r.map (𝔉.act γ)) = faces t r := by simp only [faces_apply, cob_map, (mv_inv v γ).injective.eq_iff]
    rw [this]
    by_cases l : r ⊆ t; rw [inv γ t r l]; simp [faces_zero l]
  · simp [faces]
  · refine (fin.biUnion fun o _ => (faces o.out).support.finite_toSet.image (Prod.mk o)).subset fun p m => ?_
    exact Set.mem_biUnion (x := p.1) (fun e => right_ne_zero_of_smul m (congrFun e p.2)) ⟨p.2, Finsupp.mem_support_iff.2 (left_ne_zero_of_smul m), rfl⟩

variable {α : G →* Equiv.Perm 𝒜}

theorem stab_iff {γ a} : γ ∈ stab α a ↔ ∀ x ∈ a, α γ x = x := by simp [stab, mem_fixingSubgroup_iff]

theorem fin_orbit {x a} (h : (stab α [a]).relIndex (stab α [x]) ≠ 0) (x') : ((α · a) '' {γ | α γ x = x'}).Finite := by
  obtain e | ⟨δ, (rfl : _ = _)⟩ := {γ | α γ x = x'}.eq_empty_or_nonempty; simp [e]
  have : ((stab α [a]).subgroupOf (stab α [x])).FiniteIndex := ⟨h⟩
  refine (Set.finite_range fun q : _ ⧸ (stab α [a]).subgroupOf (stab α [x]) => α (δ * q.out.1) a).subset ?_
  rintro _ ⟨γ, (m : _ = _), rfl⟩
  let g : stab α [x] := ⟨δ⁻¹ * γ, stab_iff.2 (by simp [m])⟩
  obtain ⟨u, e⟩ := QuotientGroup.mk_out_eq_mul ((stab α [a]).subgroupOf (stab α [x])) g
  have : α u.1.1 a = a := stab_iff.1 (Subgroup.mem_subgroupOf.1 u.2) a (by simp)
  exact ⟨g, by simp only [e]; simp [g, this]⟩

theorem fin_star {good : Set 𝒜} (comm : ∀ a ∈ good, ∀ b ∈ good, (stab α [a]).Commensurable (stab α [b])) (st : ∀ γ, ∀ a ∈ good, α γ a ∈ good)
    (T : Finset (List 𝒜)) (x) : {a : List 𝒜 | (∀ y ∈ a, y ∈ good) ∧ x ∈ a ∧ ∃ γ, a.map (α γ) ∈ T}.Finite := by
  refine ((T.finite_toSet.sep fun a => ∀ y ∈ a, y ∈ good).biUnion fun a m => a.finite_toSet.biUnion fun x₀ m₀ =>
    fin_map (s := a) fun y my => fin_orbit (comm y (m.2 y my) x₀ (m.2 x₀ m₀)).1.relIndex_ne_zero x).subset ?_
  rintro a ⟨g, m, γ, t⟩
  exact Set.mem_biUnion (x := a.map (α γ)) ⟨t, List.forall_mem_map.2 fun y m => st γ y (g y m)⟩
    (Set.mem_biUnion (List.mem_map_of_mem m) ⟨γ⁻¹, by simp, by simp [comp_def]⟩)

end ArtinAllFields.Ch.Pl
