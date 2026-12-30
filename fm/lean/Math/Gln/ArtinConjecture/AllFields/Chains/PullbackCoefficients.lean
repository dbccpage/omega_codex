import Gln.ArtinConjecture.AllFields.Chains.PullbackLemmas
noncomputable section
open scoped Classical
open Function
set_option linter.unusedSectionVars false
namespace ArtinAllFields.Ch.Pl
open ArtinSoluble.Z.K
variable {R G Γ I J 𝒜 B M N W Y : Type} [CommRing R] [Group G] [Group Γ] [AddCommGroup B] [Module R B] [AddCommGroup M] [AddCommGroup N]
  [AddCommGroup W] [Module R W] {𝔉 : Fib G I} {D : ℕ} {α : G →* Equiv.Perm 𝒜} {good : Set 𝒜} {f : List 𝒜 → List I → ℤ}
  {Ψ : Sys R Γ J B} {Φ : Sys R (G × Γ) (I × J) (Y → W)} {mv : G × Γ → Y → Y} {k : B → Y → W} {ℓ : J → Y → 𝒜}
  {s u v : List J} {b : B} {t : List I} {y : Y} {j : J}

def coef (f : List 𝒜 → List I → ℤ) (ℓ : J → Y → 𝒜) (h : Y → W) (u : List J) (t : List I) (y : Y) : W := f (u.map (ℓ · y)) t • h y

def term (𝔉 : Fib G I) (η : List (I × J) → (Y → W) → M) (z : List I → Y → W) (v : List J) : M := 𝔉.sum fun t => ez (η · (z t)) t v

theorem pull_eq (η : List (I × J) → (Y → W) → M) (s x) :
    𝔉.pull D f ℓ η s x = diag (fun u v => (-1 : ℤ) ^ (D * (v.length + 1)) • term 𝔉 η (coef f ℓ x u) v) s :=
  Finset.sum_congr rfl fun i m => by
    have : (s.drop i).length + 1 = s.length - (i + 1) + 2 := by simp at m ⊢; omega
    beta_reduce
    rw [this, mul_add, pow_add, pow_mul' _ D 2, neg_one_sq, one_pow, mul_one]; rfl

theorem coef_ne {x : Y → W} (n : coef f ℓ x u t ≠ 0) : ∃ y, x y ≠ 0 ∧ f (u.map (ℓ · y)) t ≠ 0 :=
  (Function.ne_iff.1 n).imp fun y m => ⟨fun e => m (by simp [coef, e]), fun e => m (by simp [coef, e])⟩

def cell (Φ : Sys R (G × Γ) (I × J) (Y → W)) (t : List I) (s : List J) : Submodule R (Y → W) := ⨅ (r) (_ : SimplexLiesOnProduct t s r), Φ.sub r

theorem mem_cell {x} : x ∈ cell Φ t s ↔ ∀ r, SimplexLiesOnProduct t s r → x ∈ Φ.sub r := by simp [cell]

theorem cell_lin [Module R M] {η : _ → _ → M} (hη : ∀ r, LinOn (Φ.sub r) (η r)) (t) (hv : v ⊆ s) : LinOn (cell Φ t s) fun x => ez (η · x) t v :=
  sh_lin fun r o => lin_mono (hη r) fun _ m => mem_cell.1 m r (o.mono (List.Subset.refl _) hv)

variable (h : 𝔉.IsPull α good Ψ Φ mv k ℓ) (hf : 𝔉.IsFam D α good f) (hb : b ∈ Ψ.sub s)
include h hb

theorem mem_one (m : j ∈ s) : b ∈ Ψ.sub [j] := h.base.sub_anti (by simp) (by simpa) hb

include hf

theorem fin_of (m : j ∈ s) {Z : Set Y} (z : ∀ y ∈ Z, k b y ≠ 0) (fin : (ℓ j '' Z).Finite) : ((fun y => s.map (ℓ · y)) '' Z).Finite := by
  obtain ⟨T, hT⟩ := h.fin s (List.ne_nil_of_mem m) b hb
  refine (fin.biUnion fun x _ => fin_star hf.comm hf.good_act T x).subset ?_
  rintro _ ⟨y, my, rfl⟩
  exact Set.mem_biUnion (Set.mem_image_of_mem _ my) ⟨List.forall_mem_map.2 fun j m => (h.lat j b (mem_one h hb m) y (z y my)).1,
    List.mem_map.2 ⟨j, m, rfl⟩, by simpa [comp_def] using hT y (z y my)⟩

variable (hu : u ⊆ s)
include hu

theorem coef_supp (a : k b y ≠ 0) (n : f (u.map (ℓ · y)) t ≠ 0) : u ≠ [] ∧ t.length = D + u.length ∧ 𝔉.ok t := by
  have := (hf.per (u.map (ℓ · y)) (List.forall_mem_map.2 fun j m => (h.lat j b (mem_one h hb (hu m)) y a).1)).supp t n
  exact ⟨fun e => n (by simp [e, hf.nil]), by simpa using this.1, this.2.1⟩

theorem fin_pair : ∃ (S : Finset (List 𝒜)) (T : Finset (List I)), ∀ y t, k b y ≠ 0 → f (u.map (ℓ · y)) t ≠ 0 →
    ∃ γ, u.map (fun j => α γ (ℓ j y)) ∈ S ∧ t.map (𝔉.act γ) ∈ T := by
  by_cases e : u = []; exact ⟨∅, ∅, by simp [e, hf.nil]⟩
  obtain ⟨S, hS⟩ := h.fin u e b (h.base.sub_anti e hu hb)
  choose! T hT using fun a g => (hf.per a g).fin
  refine ⟨S, S.biUnion T, fun y t a n => ?_⟩
  obtain ⟨γ, m⟩ := hS y a
  rw [← hf.eqv γ, List.map_map] at n
  obtain ⟨δ, st, m'⟩ := hT (u.map fun j => α γ (ℓ j y)) (List.forall_mem_map.2 fun j m => hf.good_act _ _ (h.lat j b (mem_one h hb (hu m)) y a).1) _ n
  rw [mv_mv hf.valid] at m'
  refine ⟨δ * γ, ?_, Finset.mem_biUnion.2 ⟨_, m, m'⟩⟩
  convert m using 1
  simpa using stab_iff.1 st

theorem coef_mem_fins : coef f ℓ (k b) u ∈ fins R (Y → W) 𝔉 := by
  obtain ⟨S, T, e⟩ := fin_pair h hf hb hu
  refine (T.finite_toSet.image (Quot.mk _)).subset fun o m => ?_
  obtain ⟨y, a, n⟩ := coef_ne m
  obtain ⟨γ, -, m⟩ := e y _ a n
  exact ⟨_, m, ((Quot.out_eq o).symm.trans (Quot.sound ⟨γ, rfl⟩)).symm⟩

theorem fin_vertex (i : I) : ∃ (S : Finset (List 𝒜)) (T : Finset (List I)), ∀ y t, k b y ≠ 0 → f (u.map (ℓ · y)) t ≠ 0 → i ∈ t →
    u.map (ℓ · y) ∈ S ∧ t ∈ T := by
  obtain ⟨S, T, e⟩ := fin_pair h hf hb hu
  let U := (T.biUnion List.toFinset).preimage _ (act_inj hf.valid i).injOn
  refine ⟨.image₂ (fun γ => List.map (α γ⁻¹)) U S, .image₂ (fun γ => List.map (𝔉.act γ⁻¹)) U T, fun y t a n m => ?_⟩
  obtain ⟨γ, m₁, m₂⟩ := e y t a n
  have : γ ∈ U := Finset.mem_preimage.2 (Finset.mem_biUnion.2 ⟨_, m₂, List.mem_toFinset.2 (List.mem_map_of_mem m)⟩)
  exact ⟨Finset.mem_image₂.2 ⟨γ, this, _, m₁, by simp⟩, Finset.mem_image₂.2 ⟨γ, this, _, m₂, mv_inv hf.valid γ t⟩⟩

theorem coef_piece (t) : ∃ c : List 𝒜 →₀ ℤ, (fun y => c (s.map (ℓ · y)) • k b y) = coef f ℓ (k b) u t := by
  refine exists_piece (fun y => s.map (ℓ · y)) (fun y => f (u.map (ℓ · y)) t) (k b)
    (fun y y' e => congrArg (f · t) (List.map_inj_left.2 fun j m => List.map_inj_left.1 e j (hu m))) ?_
  obtain e | ⟨y, a, n⟩ := {y | k b y ≠ 0 ∧ f (u.map (ℓ · y)) t ≠ 0}.eq_empty_or_nonempty; rw [e]; simp
  obtain ⟨ne, l, -⟩ := coef_supp h hf hb hu a n
  obtain ⟨j, mj⟩ := List.exists_mem_of_ne_nil _ ne
  obtain ⟨i, mi⟩ := List.exists_mem_of_length_pos (l := t) (by have := List.length_pos_of_mem mj; omega)
  obtain ⟨S, T, e⟩ := fin_vertex h hf hb hu i
  refine fin_of h hf hb (hu mj) (fun _ m => m.1) ((S.finite_toSet.biUnion fun a _ => a.finite_toSet).subset ?_)
  rintro _ ⟨y, m, rfl⟩
  exact Set.mem_biUnion (e y t m.1 m.2 mi).1 (List.mem_map.2 ⟨j, mj, rfl⟩)

theorem coef_sub {r} (o : SimplexLiesOnProduct t s r) :
    coef f ℓ (k b) u t ∈ Φ.sub r ∧ (𝔉.bd (r.map Prod.fst) ∨ b ∈ Ψ.null s → coef f ℓ (k b) u t ∈ Φ.null r) := by
  by_cases z : coef f ℓ (k b) u t = 0; simp [z]
  obtain ⟨y, a, n⟩ := coef_ne z
  have ok := hf.valid.admissibleAnti₂ o.2.1 (coef_supp h hf hb hu a n).2.2
  obtain ⟨c, e⟩ := coef_piece h hf hb hu t
  rw [← e]
  exact ⟨piece_mem (fun a => h.sub s b hb a r o.1 ok o.2.2) c, fun z => piece_mem (fun a => h.null s b hb a r o.1 ok o.2.2 z) c⟩

theorem coef_cell {t'} (l : t' ⊆ t) : coef f ℓ (k b) u t ∈ cell Φ t' s :=
  mem_cell.2 fun _ o => (coef_sub h hf hb hu (o.mono l (List.Subset.refl _))).1

theorem coef_act (γ : G × Γ) (t : List I) :
    coef f ℓ (k (Ψ.ρ γ.2 b)) (u.map (Ψ.act γ.2)) (t.map (𝔉.act γ.1)) = Φ.ρ γ (coef f ℓ (k b) u t) := by
  ext y
  obtain ⟨y, rfl⟩ : ∃ y', mv γ y' = y := ⟨mv γ⁻¹ y, by rw [← h.mv_mul, mul_inv_cancel, h.mv_one]⟩
  obtain ⟨e, he⟩ := h.ρ γ y
  rw [he]
  by_cases n : u = []; simp [coef, n, hf.nil]
  obtain ⟨j, mj⟩ := List.exists_mem_of_ne_nil _ n
  rw [← h.eqv γ j b (mem_one h hb (hu mj)), coef, coef, he, map_zsmul]
  by_cases z : k b y = 0; simp [z]
  rw [← hf.eqv γ.1 _ t]; congr 2
  simpa using fun j (m : j ∈ u) => (h.lat j b (mem_one h hb (hu m)) y z).2 γ

variable [Module R M] {η : List (I × J) → (Y → W) → M} (hη : (Φ.res (MonoidHom.inl G Γ)).IsCo η) (hv : v ⊆ s)
include hη hv

theorem coef_bdry (r) : bdry (fun t => ez (η · (coef f ℓ (k b) u t)) r v) r = cob (fun u => ez (η · (coef f ℓ (k b) u r)) r v) u := by
  by_cases n : r = []; simp only [n, sh_nil]; simp [bdry]
  by_cases bd : 𝔉.bd r
  · have z (u) (hu : u ⊆ s) (t) (l : r ⊆ t) : ez (η · (coef f ℓ (k b) u t)) r v = 0 := by
      refine (sh_congr fun x o => ?_).trans sh_zero
      have := coef_sub h hf hb hu (o.mono l hv)
      exact hη.null x _ this.1 (this.2 (.inl (hf.valid.bd_anti o.2.1 bd)))
    rw [bdry_faces ∅ fun t l n => (n (z u hu t l)).elim, cob_congr fun w l _ => z w (List.Subset.trans l hu) r (List.Subset.refl _)]
    simp
  obtain ⟨i, mi⟩ := List.exists_mem_of_ne_nil _ n
  obtain ⟨S, T, e⟩ := fin_vertex h hf hb hu i
  have L := cell_lin (Φ := Φ) hη.lin r hv
  have mem (t) (m : t ∈ T.filter (r ⊆ ·)) := coef_cell h hf hb hu (Finset.mem_filter.1 m).2
  have key : ∑ t ∈ T.filter (r ⊆ ·), faces t r • coef f ℓ (k b) u t = cob (coef f ℓ (k b) · r) u := by
    ext y
    simp only [Finset.sum_apply, Pi.smul_apply, cob_apply, coef]
    by_cases z : k b y = 0; simp [z]
    have := hf.closed (u.map (ℓ · y)) (List.forall_mem_map.2 fun j m => (h.lat j b (mem_one h hb (hu m)) y z).1) r n bd
    rw [bdry_faces (T.filter (r ⊆ ·)) fun t l n => Finset.mem_filter.2 ⟨(e y t z n (l mi)).2, l⟩, cob_map] at this
    have := congrArg (zmultiplesHom W (k b y)) this
    rw [map_sum, map_cob] at this
    simpa [mul_smul] using this
  rw [← lin_cob L fun w l => coef_cell h hf hb (List.Subset.trans l hu) (List.Subset.refl r), ← key,
    lin_sum L fun t m => zsmul_mem (mem t m) (faces t r), bdry_faces (T.filter (r ⊆ ·))]
  · exact Finset.sum_congr rfl fun t m => (lin_zsmul L _ (mem t m)).symm
  · intro t l n
    obtain ⟨y, a, n⟩ := coef_ne (show coef f ℓ (k b) u t ≠ 0 from fun z => n (by rw [z]; exact L.zero))
    exact Finset.mem_filter.2 ⟨(e y t a n (l mi)).2, l⟩

theorem term_cob : term 𝔉 (fun r x => cob (η · x) r) (coef f ℓ (k b) u) v =
    cob (fun u => term 𝔉 η (coef f ℓ (k b) u) v) u - (-1 : ℤ) ^ (D + u.length) • cob (term 𝔉 η (coef f ℓ (k b) u)) v := by
  have o (r) : η r 0 = 0 := (hη.lin r).zero
  have F := coef_mem_fins h hf hb hu
  have L := sum_lin (R := R) (M := M) 𝔉
  have F' (u) (hu : u ⊆ s) (v) := map_mem_fins (coef_mem_fins h hf hb hu) (fun t x => ez (η · x) t v) (by simp [o, sh_zero])
  have a : (fun t => ez (fun r => cob (η · (coef f ℓ (k b) u t)) r) t v) = (fun t => cob (ez (η · (coef f ℓ (k b) u t)) · v) t) -
      (-1 : ℤ) ^ (D + u.length) • cob (fun v t => ez (η · (coef f ℓ (k b) u t)) t v) v := by
    ext t
    rw [Pi.sub_apply, Pi.smul_apply, cob_apply]
    by_cases z : coef f ℓ (k b) u t = 0; simp [z, o, sh_zero]
    obtain ⟨y, a, n⟩ := coef_ne z
    rw [← (coef_supp h hf hb hu a n).2.1]; exact eilenbergZilber_coboundary₃ (hη.nil _) t v
  have m : cob (fun v t => ez (η · (coef f ℓ (k b) u t)) t v) v ∈ fins R M 𝔉 := cob_mem fun v _ _ => F' u hu v
  unfold term
  rw [a, lin_sub L (map_mem_fins F (fun t x => cob (ez (η · x) · v) t) (by simp [o, sh_zero])) (zsmul_mem m _), lin_zsmul L _ m,
    lin_cob L fun v _ => F' u hu v, sub_left_inj, ← lin_cob L fun w l => F' w (List.Subset.trans l hu) v, stokes hf.valid]
  · congr 1; ext r; rw [cob_apply]; exact coef_bdry h hf hb hu hη hv r
  · intro γ t r l
    have := coef_act h hf hb hu (γ, 1) t
    simp only [h.base.ρ_one, List.map_id'' h.base.act_one] at this
    rw [this]; nth_rw 1 [← List.map_id'' h.base.act_one v]; rw [eilenbergZilber_list_map]
    refine sh_congr fun x o => ?_
    have m := (coef_sub h hf hb hu (o.mono l hv)).1
    simpa [Sys.res, h.act] using hη.inv γ x _ m (h.valid.sub_act _ _ _ m)
  · exact fun _ => sh_nil
  · exact Set.Finite.subset F fun x m (z : coef f ℓ (k b) u x.out = 0) => m (funext fun _ => by simp [z, o, sh_zero])

end ArtinAllFields.Ch.Pl
