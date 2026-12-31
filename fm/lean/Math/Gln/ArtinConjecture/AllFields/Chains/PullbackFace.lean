import Gln.ArtinConjecture.AllFields.Chains.Pullback
import Gln.ArtinConjecture.AllFields.Chains.Cuts.PiecesAndFaces
noncomputable section
open scoped Classical
open Function
namespace ArtinAllFields.Ch.PullbackFace
open ArtinSoluble.Z.K ArtinAllFields.Ch.Pl Shuffle
variable {R G Γ I I' J 𝒜 A B M W Y : Type} [CommRing R] [Group G] [Group Γ] [AddCommGroup B] [Module R B] [AddCommGroup A] [Module R A] [AddCommGroup M]
  [AddCommGroup W] [Module R W] {𝔉 : Fib G I} {𝔊 : Fib G I'}

def swap (𝔉 : Fib G I) (w : 𝔊.Valid) (p : SimplexOrbits 𝔉 × List I') : SimplexOrbits 𝔊 × List I := (Quot.mk _ p.2, p.1.out.map (𝔉.act (exists_rep w p.2).choose))

theorem swap_swap (v : 𝔉.Valid) (w : 𝔊.Valid) (p : SimplexOrbits 𝔉 × List I') (n : p.1.out ≠ []) : swap 𝔊 v (swap 𝔉 w p) = p := by
  have e : Quot.mk _ (swap 𝔉 w p).2 = p.1 := ((Quot.out_eq p.1).symm.trans (Quot.sound ⟨_, rfl⟩)).symm
  have := Fn.mv_free v n ((mv_mv v _ _ _).symm.trans (((exists_rep v (swap 𝔉 w p).2).choose_spec.trans (congrArg Quot.out e)).trans (mv_one v _).symm))
  refine Prod.ext e ((congrArg (List.map _) (exists_rep w p.2).choose_spec.symm).trans ?_)
  rw [mv_mv w, this, mv_one w]

theorem transport₂ (v : 𝔉.Valid) (v' : 𝔊.Valid) (w : List I → List I' → M) (inv : ∀ γ t r, w (t.map (𝔉.act γ)) (r.map (𝔊.act γ)) = w t r)
    (n₁ : ∀ r, w [] r = 0) (n₂ : ∀ t, w t [] = 0) (fin : (support fun p : SimplexOrbits 𝔉 × List I' => w p.1.out p.2).Finite) :
    (𝔉.sum fun t => ∑ᶠ r, w t r) = 𝔊.sum fun r => ∑ᶠ t, w t r := by
  have a p : w (swap 𝔉 v' p).2 (swap 𝔉 v' p).1.out = w p.1.out p.2 := (congrArg (w _) (exists_rep v' p.2).choose_spec.symm).trans (inv ..)
  have b p : w (swap 𝔊 v p).1.out (swap 𝔊 v p).2 = w p.2 p.1.out := (congrArg (w · _) (exists_rep v p.2).choose_spec.symm).trans (inv ..)
  have bij : Set.BijOn (swap 𝔉 v') (support fun p => w p.1.out p.2) (support fun p => w p.2 p.1.out) :=
    Set.InvOn.bijOn (f' := swap 𝔊 v) ⟨fun p m => swap_swap v v' p fun e => m (by simp only [e, n₁]), fun p m => swap_swap v' v p fun e => m (by simp only [e, n₂])⟩
      (fun p m => (a p).trans_ne m) fun p m => (b p).trans_ne m
  have fin' := fin.image (swap 𝔉 v')
  rw [bij.image_eq] at fin'
  refine (finsum_curry _ fin).symm.trans (.trans ?_ (finsum_curry _ fin'))
  rw [← finsum_mem_support, ← finsum_mem_support fun p : SimplexOrbits 𝔊 × List I => w p.2 p.1.out]
  exact finsum_mem_eq_of_bijOn _ bij fun p _ => (a p).symm

theorem sum_iso (v : 𝔊.Valid) {ι : I → I'} (bij : Bijective ι) {q : G → G} (su : Surjective q) (act : ∀ γ i, ι (𝔉.act γ i) = 𝔊.act (q γ) (ι i))
    {F : List I' → M} (inv : ∀ γ t, F (List.map (𝔊.act γ) t) = F t) : 𝔊.sum F = 𝔉.sum fun t => F (t.map ι) := by
  let e : SimplexOrbits 𝔉 ≃ SimplexOrbits 𝔊 := Quot.congr (.ofBijective _ bij.list_map) fun s t =>
    (exists_congr fun γ => by rw [← bij.list_map.1.eq_iff]; simp [comp_def, act]).trans su.exists.symm
  refine (finsum_eq_of_bijective e e.bijective fun o => ?_).symm
  obtain ⟨γ, h⟩ := exists_rep v (o.out.map ι)
  beta_reduce
  rw [← inv γ, h]
  exact congrArg (fun o => F (e o).out) o.out_eq

variable (𝔉) in
@[simps] def tot (Ψ : Sys R Γ J B) (ρ : G × Γ → A → A) (S : Submodule R A) : Sys R (G × Γ) (I × J) A :=
  ⟨fun γ => Prod.map (𝔉.act γ.1) (Ψ.act γ.2), ρ, fun _ => S, fun r => if 𝔉.bd (r.map Prod.fst) then ⊤ else ⊥⟩

variable [Module R M] {D : ℕ} {α : G →* Equiv.Perm 𝒜} {good : Set 𝒜} {f : List 𝒜 → List I → ℤ} {Ψ : Sys R Γ J B} {mv : G × Γ → Y → Y} {k : B → Y → W}
  {ℓ : J → Y → 𝒜} {ρ : G × Γ → (Y → W) → Y → W} {S : Submodule R (Y → W)} {s u v : List J} {b : B} {θ θ' : List (I × J) → (Y → W) → M}

theorem mem_null {r x} : x ∈ (tot 𝔉 Ψ ρ S).null r ↔ 𝔉.bd (r.map Prod.fst) ∨ x = 0 := by rw [tot_null]; split_ifs with h <;> simp [h]

theorem eilenbergZilber_act_invariant (w : Ψ.Valid) (h : (tot 𝔉 Ψ ρ S).IsCo θ) {γ x} (m : x ∈ S) (m' : ρ (γ, 1) x ∈ S) (t : List I) :
    ez (θ · (ρ (γ, 1) x)) (t.map (𝔉.act γ)) v = ez (θ · x) t v := by
  conv_lhs => rw [← w.list_one v, eilenbergZilber_list_map]
  exact congrArg (ez · t v) (funext fun r => h.inv (γ, 1) r x m m')

variable (h : 𝔉.IsPull α good Ψ (tot 𝔉 Ψ ρ S) mv k ℓ)
include h

theorem coef_mem (hf : 𝔉.IsFam D α good f) (hb : b ∈ Ψ.sub s) (hu : u ⊆ s) (t) : coef f ℓ (k b) u t ∈ S ∧
    (coef f ℓ (k b) u t ≠ 0 → t.length = D + u.length ∧ 𝔉.ok t ∧ ¬ 𝔉.bd t) := by
  by_cases z : coef f ℓ (k b) u t = 0
  · simp [z]
  obtain ⟨y, a, n⟩ := coef_ne z
  obtain ⟨ne, l, o⟩ := coef_supp h hf hb hu a n
  obtain ⟨j, mj⟩ := List.exists_mem_of_ne_nil _ ne
  obtain ⟨i, mi⟩ := List.exists_mem_of_length_pos (l := t) (by have := List.length_pos_of_mem mj; omega)
  exact ⟨(coef_sub h hf hb hu (r := [(i, j)]) (by simp [SimplexLiesOnProduct, mi, hu mj])).1, fun _ => ⟨l, ((hf.per _ (List.forall_mem_map.2 fun j m =>
    (h.lat j b (mem_one h hb (hu m)) y a).1)).supp t n).2⟩⟩

theorem pull_interior (hf : 𝔉.IsFam D α good f) (hb : b ∈ Ψ.sub s) (o : ∀ r, θ r 0 = 0) :
    𝔉.pull D f ℓ (fun r x => if 𝔉.bd (r.map Prod.fst) then 0 else θ r x) s (k b) = 𝔉.pull D f ℓ θ s (k b) := by
  simp only [pull_eq, Pl.diag, term]
  refine Finset.sum_congr rfl fun n _ => congrArg _ (congrArg _ (funext fun t => eilenbergZilber_congr₂ fun r _ _ e _ => ?_))
  by_cases z : coef f ℓ (k b) (s.take (n + 1)) t = 0
  · simp [z, o]
  exact if_neg fun x => ((coef_mem h hf hb (List.take_subset ..) t).2 z).2.2 (hf.valid.bd_anti (fun i => (e i).2) x)

omit h in
variable (𝔉 𝔊 f) in
structure IsFace (A : List I → Prop) (π : I → I') (f' : List 𝒜 → List I' → ℤ) : Prop where
  valid : 𝔊.Valid
  act : ∀ γ i, π (𝔉.act γ i) = 𝔊.act γ (π i)
  inv : ∀ γ t, A (List.map (𝔉.act γ) t) ↔ A t
  congr : ∀ t t' : List I, (∀ i, i ∈ t ↔ i ∈ t') → (A t ↔ A t')
  bd : ∀ t, A t → 𝔉.bd t
  eq : ∀ a u, f' a u = if 𝔊.bd u then 0 else (-1) ^ (a.length + 1) * ∑ᶠ r, (if A r ∧ r.map π = u then 1 else 0) * bdry (f a) r

variable {A : List I → Prop} {π : I → I'} {f' : List 𝒜 → List I' → ℤ} (hf : 𝔉.IsFam (D + 1) α good f) (F : IsFace 𝔉 𝔊 f A π f')
  {θ₁ : List (I' × J) → (Y → W) → M} (h₁ : (tot 𝔊 Ψ ρ S).IsCo θ₁)
include hf F h₁

theorem sum_face (hb : b ∈ Ψ.sub s) (hu : u ⊆ s) : term 𝔊 θ₁ (coef f' ℓ (k b) u) v =
    𝔉.sum fun t => (-1 : ℤ) ^ (u.length + 1) • cob (fun r => if A r then ez (θ₁ · (coef f ℓ (k b) u t)) (r.map π) v else 0) t := by
  have zm t := (coef_mem h hf hb hu t).1
  have za γ t := coef_act h hf hb hu (γ, 1) t
  simp only [h.base.ρ_one, h.base.list_one] at za
  set z := coef f ℓ (k b) u
  let ω t x := ez (θ₁ · x) t v
  have lin t : LinOn S (ω t) := sh_lin fun r _ => h₁.lin r
  let T (t : List I) : List I' →₀ ℤ := (-1 : ℤ) ^ (u.length + 1) • cob (fun r => if A r then .single (r.map π) 1 else 0) t
  have Te t t' : T t t' = (-1) ^ (u.length + 1) * cob (fun r => if A r ∧ r.map π = t' then 1 else 0) t :=
    congrArg (HMul.hMul _) ((map_cob (Finsupp.applyAddHom (M := ℤ) t') _ t).trans (cob_congr fun r _ _ => by by_cases a : A r <;> simp [a, Finsupp.single_apply]))
  have cm γ (r : List I) : (r.map (𝔉.act γ)).map π = (r.map π).map (𝔊.act γ) := by simp [F.act]
  refine .trans (congrArg 𝔊.sum (funext fun t' => ?_)) ((transport₂ hf.valid F.valid (fun t t' => T t t' • ω t' (z t)) (fun γ t r => ?_) (by simp [Te])
    (by simp [ω]) ?_).symm.trans (congrArg _ (funext fun t => ?_)))
  · by_cases ne : t' = []
    · simp [ω, ne]
    by_cases bd : 𝔊.bd t'
    · have o t : ω t' (z t) = 0 := (eilenbergZilber_congr₂ fun r _ _ e _ => h₁.null r _ (zm t) (mem_null.2 (.inl (F.valid.bd_anti (fun i => (e i).1) bd)))).trans eilenbergZilber_zero
      rw [show coef f' ℓ (k b) u t' = 0 by ext; simp [Pl.coef, F.eq, bd]]
      simpa [o] using (lin t').zero
    obtain ⟨Q, hQ⟩ : ∃ Q : Finset (List I), ∀ y t, k b y ≠ 0 → f (u.map (ℓ · y)) t ≠ 0 → t' ⊆ t.map π → t ∈ Q := by
      obtain ⟨_, T, a⟩ := fin_pair h hf hb hu
      refine ⟨T.biUnion fun s => (Fn.finite_mv F.valid ne (s.map π)).toFinset.image fun γ => s.map (𝔉.act γ⁻¹), fun y t x e l => ?_⟩
      obtain ⟨γ, -, m⟩ := a y t x e
      exact Finset.mem_biUnion.2 ⟨_, m, Finset.mem_image.2 ⟨γ, (Set.Finite.mem_toFinset _).2 (by rw [cm]; exact List.map_subset _ l), Fn.inv_mv hf.valid _ _⟩⟩
    rw [finsum_eq_sum_of_support_subset (s := Q)]; swap
    · intro t n
      obtain ⟨y, x, e⟩ := coef_ne (show z t ≠ 0 from fun e => n (by simp [e, (lin t').zero]))
      refine hQ y t x e (by_contra fun l => left_ne_zero_of_smul n ?_)
      rw [Te, cob_congr fun r (a : r ⊆ t) _ => if_neg fun e : A r ∧ r.map π = t' => l (e.2 ▸ List.map_subset _ a)]; simp
    simp only [← lin_zsmul (lin t') _ (zm _)]
    rw [← lin_sum (lin t') fun t _ => zsmul_mem (zm t) _]
    refine congrArg (ω t') (funext fun y => ?_)
    simp only [Finset.sum_apply, Pi.smul_apply, z, Pl.coef, smul_smul, ← Finset.sum_smul, Te, F.eq, List.length_map, if_neg bd, mul_assoc, ← Finset.mul_sum]
    by_cases x : k b y = 0
    · simp [x]
    refine congrArg (fun n : ℤ => ((-1) ^ (u.length + 1) * n) • k b y) ?_
    simp only [cob_faces, finsum_mul]
    rw [sum_finsum_comm]; swap
    · exact fun t _ => (faces t).support.finite_toSet.subset fun r n => Finsupp.mem_support_iff.2 (left_ne_zero_of_smul (left_ne_zero_of_mul n))
    refine finsum_congr fun r => ?_
    split_ifs with e
    · simpa using bdry_faces Q fun t l n => hQ y t x n (e.2 ▸ List.map_subset _ l)
    · simp
  · simp only [Te, cob_map, F.inv, cm, (mv_inv F.valid γ).injective.eq_iff, za]
    exact congrArg _ (eilenbergZilber_act_invariant h.base h₁ (zm t) (h.valid.sub_act _ [] _ (zm t)) r)
  · refine (Set.Finite.biUnion (coef_mem_fins h hf hb hu) fun o _ => (T o.out).support.finite_toSet.image (o, ·)).subset fun p n => ?_
    exact Set.mem_biUnion (x := p.1) (fun e : z _ = 0 => n (by simp [e, (lin _).zero])) ⟨p.2, Finsupp.mem_support_iff.2 (left_ne_zero_of_smul n), rfl⟩
  · rw [finsum_eq_sum_of_support_subset (s := (T t).support) _ fun r n => Finsupp.mem_support_iff.2 (left_ne_zero_of_smul n)]
    refine (Finsupp.linearCombination_apply ℤ (v := (ω · (z t))) (T t)).symm.trans ?_
    simp only [T, map_zsmul, map_cob]
    exact congrArg _ (cob_congr fun r _ _ => by split_ifs <;> simp [ω])

theorem pull_face (hb : b ∈ Ψ.sub s) (o : ∀ r, θ r 0 = 0) (nil : ∀ x, θ [] x = 0)
    (e : ∀ r, r ≠ [] → 𝔉.ok (List.map Prod.fst r) → ∀ x ∈ S, θ r x = if A (r.map Prod.fst) then (-1 : ℤ) ^ (r.length + D) • θ₁ (r.map (Prod.map π id)) x else 0) :
    𝔉.pull (D + 1) f ℓ (fun r x => cob (θ · x) r) s (k b) = -𝔊.pull D f' ℓ θ₁ s (k b) := by
  simp only [pull_eq, Pl.diag, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun n _ => ?_
  have hu := List.take_subset (n + 1) s
  generalize s.take (n + 1) = u, s.drop n = v at *
  have sg (n : ℕ) (g : List I → M) : (-1 : ℤ) ^ n • 𝔉.sum g = 𝔉.sum fun t => (-1 : ℤ) ^ n • g t := by
    obtain e | e := neg_one_pow_eq_or ℤ n <;> simp [e, Fib.sum, finsum_neg_distrib]
  rw [sum_face h hf F h₁ hb hu, term, ← neg_smul, ← neg_one_mul (_ ^ _), ← pow_succ', sg, sg]
  refine congrArg _ (funext fun t => ?_)
  obtain ⟨m, c⟩ := coef_mem h hf hb hu t
  generalize coef f ℓ (k b) u t = x at *
  by_cases z : x = 0
  · simp [z, o, (h₁.lin _).zero]
  obtain ⟨l, ok, bd⟩ := c z
  have K r (le : r ⊆ t) (v : List J) : ez (θ · x) r v = (-1 : ℤ) ^ (r.length + v.length + 1 + D) • if A r then ez (θ₁ · x) (r.map π) (v.map id) else 0 := by
    rw [eilenbergZilber_congr₂ (c' := fun q => if A r then (-1 : ℤ) ^ (r.length + v.length + 1 + D) • θ₁ (q.map (Prod.map π id)) x else 0), eilenbergZilber_list_map]
    · split_ifs <;> simp only [ez_fun_smul, eilenbergZilber_zero, smul_zero]
    intro q ne l a _
    rw [e q ne (hf.valid.admissibleAnti₂ (fun i m => le ((a i).1 m)) ok) x m, ← l]
    simp [F.congr _ _ a, pow_add]
  rw [eilenbergZilber_coboundary₃ (nil x), show ez (θ · x) t = fun _ => 0 from funext fun v => by simp [K t (List.Subset.refl _), mt (F.bd t) bd]]
  simp only [cob_zero, smul_zero, sub_zero]
  simp only [← cob_smul]
  refine cob_congr fun r le l' => ?_
  rw [K r le, List.map_id, smul_smul, smul_smul, ← pow_add, ← pow_add, add_mul]
  congr 1
  exact neg_one_pow_congr (by simp only [Nat.even_iff]; omega)

omit h hf F h₁ in
theorem isCo_interior (v : 𝔉.Valid) (hθ : (tot (Cut.ab 𝔉) Ψ ρ S).IsCo θ) : (tot 𝔉 Ψ ρ S).IsCo fun r x => if 𝔉.bd (r.map Prod.fst) then 0 else θ r x := by
  refine ⟨by simp [hθ.nil], fun r => ?_, fun r x _ n => ?_, fun γ r x a b => if_congr ?_ rfl (hθ.inv γ r x a b)⟩
  · split_ifs; exacts [⟨by simp, by simp⟩, hθ.lin r]
  · obtain n | n := mem_null.1 n <;> simp [n, (hθ.lin r).zero]
  · rw [← Fn.bd_mv v (γ := γ.1) (t := r.map Prod.fst), List.map_map, List.map_map]; rfl

omit F h₁ in
theorem isCo_pull (hθ : (tot (Cut.ab 𝔉) Ψ ρ S).IsCo θ) : Ψ.IsCo fun s b => 𝔉.pull (D + 1) f ℓ θ s (k b) :=
  .of_comb h.base (by simp) fun s _ γ r a b x c => by
    have o r := (hθ.lin r).zero
    rw [← pull_interior h hf c.left o, ← pull_interior h hf c.right o, ← pull_interior h hf (c.mem h.base) o]
    exact (h.isCo_pull hf (isCo_interior hf.valid hθ)).comb h.base c (List.Subset.refl _)

theorem pull_cob (hθ : (tot (Cut.ab 𝔉) Ψ ρ S).IsCo θ) (hb : b ∈ Ψ.sub s)
    (e : ∀ r, r ≠ [] → 𝔉.ok (List.map Prod.fst r) → 𝔉.bd (r.map Prod.fst) → ∀ x ∈ S,
      θ r x = if A (r.map Prod.fst) then (-1 : ℤ) ^ (r.length + D) • θ₁ (r.map (Prod.map π id)) x else 0) :
    𝔉.pull (D + 1) f ℓ (fun r x => cob (θ · x) r) s (k b) = cob (𝔉.pull (D + 1) f ℓ θ · (k b)) s - 𝔊.pull D f' ℓ θ₁ s (k b) := by
  have o r := (hθ.lin r).zero
  have c := isCo_interior hf.valid hθ
  rw [cob_congr (c' := (𝔉.pull (D + 1) f ℓ (fun r x => if 𝔉.bd (r.map Prod.fst) then 0 else θ r x) · (k b))),
    ← h.pull_cob hf hb ⟨c.nil, c.lin, c.null, fun _ => c.inv _⟩, sub_eq_add_neg,
    ← pull_face h hf F h₁ hb (θ := fun r x => if 𝔉.bd (r.map Prod.fst) then θ r x else 0) (by simp [o]) (by simp [hθ.nil]),
    ← h.pull_add hf hb (by simp [o]) (by simp [o])]
  · refine h.pull_congr hf hb fun r _ _ x m => ?_
    rw [← cob_add]
    exact cob_congr fun _ _ _ => by split_ifs <;> simp
  · intro r ne ok x m
    by_cases bd : 𝔉.bd (r.map Prod.fst)
    · rw [if_pos bd, e r ne ok bd x m]
    · rw [if_neg bd, if_neg (mt (F.bd _) bd)]
  · intro t l _
    by_cases ne : t = []
    · simp [ne]
    · exact (pull_interior h hf (h.base.sub_anti ne l hb) o).symm

end ArtinAllFields.Ch.PullbackFace
