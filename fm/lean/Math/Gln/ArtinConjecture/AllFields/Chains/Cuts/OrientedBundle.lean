import Gln.ArtinConjecture.AllFields.Chains.Cuts.Corner
import Gln.ArtinConjecture.AllFields.Chains.KunnethModels
noncomputable section
open scoped Classical
open Function
open ArtinSoluble.Z.K hiding ExactAt
namespace ArtinAllFields.Ch.Cut
open Models Shuffle
open KunnethModels (ProductModel₂ Formula Chain)
variable {Γ Γ' U I J M N L X Y Z : Type} [Group Γ] [Group Γ'] [Group U] [AddCommGroup M] [AddCommGroup N] [AddCommGroup L]

structure Twist (𝔉 : Fib Γ' I) (𝔊 : Fib U J) (𝔓 : Fib Γ (I × J)) where
  ι : U →* Γ
  q : Γ →* Γ'
  mv : Γ → J → J
  base : 𝔉.Valid
  fib : 𝔊.Valid
  surj : Surjective q
  ex : ∀ γ, q γ = 1 ↔ ∃ u, ι u = γ
  mv_ι : ∀ u, mv (ι u) = 𝔊.act u
  mv_mul : ∀ γ δ j, mv (γ * δ) j = mv γ (mv δ j)
  admissibleMapIff : ∀ γ t, 𝔊.ok (List.map (mv γ) t) ↔ 𝔊.ok t
  mv_bd : ∀ γ t, 𝔊.bd t → 𝔊.bd (t.map (mv γ))
  act : ∀ γ, 𝔓.act γ = Prod.map (𝔉.act (q γ)) (mv γ)
  ok : ∀ r, 𝔓.ok r ↔ 𝔉.ok (r.map Prod.fst) ∧ 𝔊.ok (r.map Prod.snd)
  bd : ∀ r, 𝔓.bd r ↔ 𝔉.bd (r.map Prod.fst) ∨ 𝔊.bd (r.map Prod.snd)

namespace Twist
variable {𝔉 : Fib Γ' I} {𝔊 : Fib U J} {𝔓 : Fib Γ (I × J)} (W : Twist 𝔉 𝔊 𝔓) (ρ : Representation ℤ Γ M)

include W in
theorem valid : 𝔓.Valid where
  act_one i := by rw [W.act, map_one, ← W.ι.map_one, W.mv_ι]; exact Prod.ext (W.base.act_one _) (W.fib.act_one _)
  act_mul := by simp [W.act, W.mv_mul, W.base.act_mul]
  free γ i h := by
    rw [W.act] at h
    obtain ⟨u, rfl⟩ := (W.ex γ).1 (W.base.free _ _ (congrArg Prod.fst h))
    rw [W.mv_ι] at h; rw [W.fib.free _ _ (congrArg Prod.snd h), map_one]
  admissibleAnti₂ t s l := by rw [W.ok, W.ok]; exact .imp (W.base.admissibleAnti₂ (List.map_subset _ l)) (W.fib.admissibleAnti₂ (List.map_subset _ l))
  bd_anti t s l := by rw [W.bd, W.bd]; exact .imp (W.base.bd_anti (List.map_subset _ l)) (W.fib.bd_anti (List.map_subset _ l))
  admissibleAct γ s h := by simpa [W.ok, W.act, comp_def] using ((W.ok s).1 h).imp (W.base.admissibleAct (W.q γ) _) (W.admissibleMapIff γ _).2
  bd_act γ s h := by simpa [W.bd, W.act, comp_def] using ((W.bd s).1 h).imp (W.base.bd_act (W.q γ) _) (W.mv_bd γ _)

structure Deck (σ : Representation ℤ U M) (τ : Representation ℤ Γ' (C 𝔊 σ)) : Prop where
  res : ∀ u, σ u = ρ (W.ι u)
  act : ∀ γ t a, τ (W.q γ) (gen 𝔊 σ t a) = gen 𝔊 σ (t.map (W.mv γ)) (ρ γ a)

theorem q_ι (u) : W.q (W.ι u) = 1 := (W.ex _).2 ⟨u, rfl⟩

theorem exists_deck (σ : Representation ℤ U M) (res : ∀ u, σ u = ρ (W.ι u)) : ∃ τ, W.Deck ρ σ τ := by
  have k (γ δ) (e : W.q γ = W.q δ) (t a) : gen 𝔊 σ (List.map (W.mv γ) t) (ρ γ a) = gen 𝔊 σ (t.map (W.mv δ)) (ρ δ a) := by
    obtain ⟨u, h⟩ := (W.ex (δ * γ⁻¹)).1 (by simp [e])
    rw [← gen_act W.fib u, res, ← W.mv_ι, h]; simp [comp_def, ← W.mv_mul]
  have ex (g) : ∃ T : C 𝔊 σ →+ C 𝔊 σ, ∀ γ, W.q γ = g → ∀ t a, T (gen 𝔊 σ t a) = gen 𝔊 σ (t.map (W.mv γ)) (ρ γ a) := by
    obtain ⟨γ, rfl⟩ := W.surj g
    obtain ⟨T, h⟩ := IsInvariantCochain₄.exists (𝔉 := 𝔊) (ρ := σ) (η := fun t a => gen 𝔊 σ (t.map (W.mv γ)) (ρ γ a)) ⟨by simp, by simp,
      fun t _ b _ => gen_bd (W.mv_bd γ t b), fun t _ u a => by rw [← k (γ * W.ι u) γ (by simp [q_ι]) t, res, ← W.mv_ι]; simp [comp_def, ← W.mv_mul]⟩
    refine ⟨T, fun δ e t a => ?_⟩
    by_cases o : 𝔊.ok t
    · rw [h t o, k δ γ e]
    · rw [gen_not o, gen_not (mt (W.admissibleMapIff δ t).1 o), map_zero]
  choose T h using ex
  obtain ⟨τ, e⟩ := exists_rep T (C.ind (map_zero _) (fun t a _ _ _ => by rw [h 1 _ (W.q_ι 1), W.mv_ι, ← res, gen_act W.fib]) (by simp +contextual))
    (W.surj.forall₂.2 fun γ δ => C.ind (by simp) (fun t a _ _ _ => by rw [h _ _ (map_mul _ γ δ), h _ δ rfl, h _ γ rfl]; simp [comp_def, ← W.mv_mul])
      (by simp +contextual))
  exact ⟨τ, res, fun γ t a => by rw [e, h _ γ rfl]⟩

variable (S : ProductModel₂ I J X)

structure IsBi (β : X → M → N) : Prop where
  add : ∀ x a b, β x (a + b) = β x a + β x b
  null : ∀ x a, 𝔉.bd (S.p x) ∨ 𝔊.bd (S.q x) → β x a = 0
  inv : ∀ γ x a, β (S.map (𝔉.act (W.q γ)) (W.mv γ) x) (ρ γ a) = β x a

variable (𝔉 𝔊) in
def Given (g : X → M → N) (k : Y → M → L) (f : N →+ L) (T : X → FreeAbelianGroup Y) : Prop :=
  ∀ x, 𝔉.ok (S.p x) ∧ 𝔊.ok (S.q x) → ∀ a, f (g x a) = ev (k · a) (T x)

structure Univ (g : X → M → N) (δ : N →+ N) : Prop where
  bi : W.IsBi ρ S g
  ex : ∀ {L : Type} [AddCommGroup L] (β : X → M → L), W.IsBi ρ S β → ∃ f : N →+ L, ∀ x, 𝔉.ok (S.p x) ∧ 𝔊.ok (S.q x) → ∀ a, f (g x a) = β x a
  ind : ∀ P : AddSubgroup N, (∀ x, 𝔉.ok (S.p x) ∧ 𝔊.ok (S.q x) → ∀ a, g x a ∈ P) → ∀ n, n ∈ P
  d : Given 𝔉 𝔊 S g g δ S.bd

variable {W ρ S} {S' : ProductModel₂ I J Y} {T : X → FreeAbelianGroup Y} {g : X → M → N} {k : Y → M → L} {δ : N →+ N} {δ' : L →+ L}

theorem Given.comp (W : Twist 𝔉 𝔊 𝔓) {P : Type} [AddCommGroup P] {l : Z → M → P} {f f' T'} (h' : Given 𝔉 𝔊 S' k l f' T') (h : Given 𝔉 𝔊 S g k f T) (F : Formula S S' T) :
    Given 𝔉 𝔊 S g l (f'.comp f) fun x => ev T' (T x) := fun x o a => by
  rw [AddMonoidHom.comp_apply, h x o, map_ev, map_ev]
  exact ev_congr (F.into _ _ x ⟨List.Subset.refl _, List.Subset.refl _⟩) fun y l => h' y (o.imp (W.base.admissibleAnti₂ l.1) (W.fib.admissibleAnti₂ l.2)) a

theorem Univ.exists (u : W.Univ ρ S g δ) (u' : W.Univ ρ S' k δ') (F : Formula S S' T) : ∃ f, Given 𝔉 𝔊 S g k f T :=
  u.ex _ ⟨fun x a b => by simp only [u'.bi.add, ev_add], fun x a b => ev_mem (S := ⊥) (F.into _ _ x ⟨List.Subset.refl _, List.Subset.refl _⟩)
    fun y l => u'.bi.null y a (b.imp (W.base.bd_anti l.1) (W.fib.bd_anti l.2)), fun γ x a => by simp only [← F.nat _ _ x, map_ev, ev_of, u'.bi.inv]⟩

theorem Univ.comm (u : W.Univ ρ S g δ) (u' : W.Univ ρ S' k δ') (F : Chain S S' T) {f} (h : Given 𝔉 𝔊 S g k f T) : ∀ x, δ' (f x) = f (δ x) :=
  u.ind ((δ'.comp f).eqLocus (f.comp δ)) fun x o a =>
    (u'.d.comp W h F.toFormula x o a).trans ((congrArg _ (F.bd x)).trans (h.comp W u.d S.formula x o a).symm)

theorem Univ.htpy (u : W.Univ ρ S g δ) {T f} (h : Chain S S T) (hf : Given 𝔉 𝔊 S g g f T) (x) (cl : δ x = 0) : f x - x ∈ δ.range := by
  have F : Formula S S (hh S.toModel S.toModel S.hd fun x => T x - .of x) :=
    ⟨fun s t => hh_mem _ (S.bd_in s t) (fun x m => S.cone_in s t _ (m.1 (S.hd_mem x).1) (m.2 (S.hd_mem x).2))
      fun x m => sub_mem (h.into s t x m) (of_mem m),
    fun f g => natural_hh _ _ (S.bd_nat f g) (fun x => by rw [S.head_map₂]; apply S.cone_nat) fun x => by simp [h.nat f g x]⟩
  obtain ⟨H, hH⟩ := u.exists u F
  have : δ (H x) + H (δ x) = f x - x := u.ind ((δ.comp H + H.comp δ).eqLocus (f - AddMonoidHom.id N)) (fun x o a => by
    change δ.comp H _ + H.comp δ _ = f _ - g x a
    rw [u.d.comp W hH F x o, hH.comp W u.d S.formula x o, hf x o]; dsimp only
    rw [boundary_coneHomotopy _ (by simp [h.bd, ev_sub]) (by simp [h.ε])]; simp) x
  exact ⟨H x, by simpa [cl] using this⟩

theorem exists_simplex_list_eq {s : List I} (n : s ≠ []) : ∃ x : NonemptySimplex I, x.l = s := ⟨⟨_, _⟩, List.cons_head_tail n⟩

variable (W ρ) in
theorem univ_diag : W.Univ ρ (KunnethModels.diag I J) (fun x a => gen 𝔓 ρ x.l a) d where
  bi := ⟨by simp, fun x a b => gen_bd ((W.bd _).2 b), fun γ x a => by rw [← gen_act W.valid γ x.l, W.act]; rfl⟩
  ex β h := by
    obtain ⟨f, e⟩ := IsInvariantCochain₄.exists (𝔉 := 𝔓) (ρ := ρ) (η := fun r a => ev (β · a) (b₁ r)) ⟨by simp [b₁], by simp [h.add, ev_add],
      fun r _ b a => ev_mem (S := ⊥) (b₁_mem fun _ => id) (by rintro x rfl; exact h.null x a ((W.bd _).1 b)),
      fun r _ γ a => by simp only [← b₁_map, map_ev, ev_of, W.act]; exact congrArg (ev · _) (funext fun x => h.inv γ x a)⟩
    exact ⟨f, fun x o a => (e _ ((W.ok _).2 o) a).trans (ev_of _ _)⟩
  ind P h := C.ind (zero_mem _) (fun s a n o _ => by obtain ⟨x, rfl⟩ := exists_simplex_list_eq n; exact h x ((W.ok _).1 o) a) fun _ _ => add_mem
  d x o a := by simp [d_gen W.valid ((W.ok x.l).2 o), simplex, map_cob, ev_b₁ (gen 𝔓 ρ · a)]

variable {σ : Representation ℤ U M} {τ : Representation ℤ Γ' (C 𝔊 σ)} {r D : ℤ} {z : C 𝔊 triv}

theorem Deck.cx (K : W.Deck ρ σ τ) (h : Dual 𝔊 r z) : Cx τ r where
  comm := W.surj.forall.2 fun γ => C.ind (by simp) (fun t a _ o _ => by simp [K.act, d_gen W.fib, W.admissibleMapIff, o, map_cob, cob_map]) (by simp +contextual)
  st n := W.surj.forall.2 fun γ a => deg_ind (τ (W.q γ)).toAddMonoidHom fun t a _ l => by
    rw [LinearMap.toAddMonoidHom_coe, K.act]; exact gen_mem (by simpa)
  dd := dd W.fib
  deg := exists_deg W.fib
  exact := h.exact σ

theorem Deck.univ (K : W.Deck ρ σ τ) (c : Cx τ r) : W.Univ ρ (KunnethModels.pair I J) (fun x a => gen 𝔉 τ x.1.l (gen 𝔊 σ x.2.l a)) tot where
  bi := ⟨by simp, fun x a b => b.elim gen_bd fun b => by rw [gen_bd (s := x.2.l) b, map_zero],
    fun γ x a => by rw [← gen_act W.base (W.q γ) x.1.l, K.act]; rfl⟩
  ex β h := by
    have null (s t a) (b : 𝔉.bd s ∨ 𝔊.bd t) : ev (β · a) (b₂ s t) = 0 :=
      ev_mem (S := ⊥) (b₂_mem (by rintro x y rfl rfl; exact b)) fun x => h.null x a
    have inv (γ s t a) : ev (β · (ρ γ a)) (b₂ (List.map (𝔉.act (W.q γ)) s) (List.map (W.mv γ) t)) = ev (β · a) (b₂ s t) := by
      simp only [← b₂_map, map_ev, ev_of]; exact congrArg (ev · _) (funext fun x => h.inv γ x a)
    choose F e using fun s => IsInvariantCochain₄.exists (𝔉 := 𝔊) (ρ := σ) (η := fun t a => ev (β · a) (b₂ s t)) ⟨by simp, by simp [h.add, ev_add],
      fun t _ b a => null s t a (.inr b), fun t _ u a => by simpa [K.res, W.mv_ι, q_ι, funext W.base.act_one] using inv (W.ι u) s t a⟩
    obtain ⟨f, e'⟩ := IsInvariantCochain₄.exists (𝔉 := 𝔉) (ρ := τ) (η := fun s => F s)
      ⟨C.ind (by simp) (fun t a _ o _ => by simp [e _ t o]) (by simp +contextual), by simp,
      fun s _ b => C.ind (by simp) (fun t a _ o _ => by rw [e _ t o, null s t a (.inl b)]) (by simp +contextual),
      fun s _ => W.surj.forall.2 fun γ => C.ind (by simp) (fun t a _ o _ => by rw [K.act, e _ t o, e _ _ ((W.admissibleMapIff γ t).2 o), inv]) (by simp +contextual)⟩
    exact ⟨f, fun x o a => (e' _ o.1 _).trans ((e _ _ o.2 a).trans (ev_of _ _))⟩
  ind P h := C.ind (zero_mem _) (fun s a n o _ => C.ind (P := (· ∈ P.comap (gen 𝔉 τ s))) (zero_mem _) (fun t a n' o' _ => by
    obtain ⟨x, rfl⟩ := exists_simplex_list_eq n; obtain ⟨y, rfl⟩ := exists_simplex_list_eq n'; exact h (x, y) ⟨o, o'⟩ a) (fun _ _ => add_mem) a) fun _ _ => add_mem
  d x o a := by
    simp only [KunnethModels.pair_toModel, square, map_cob₂, ev_b₂ (fun s t => gen 𝔉 τ s (gen 𝔊 σ t a)) (by simp) (by simp)]
    rw [c.tot_eq (gen_mem (n := x.1.tl.length) rfl), c.comm.gen, d_gen (s := x.1.l) W.base o.1, d_gen (s := x.2.l) W.fib o.2, Int.coe_negOnePow_natCast]
    simp [cob₂, map_cob, NonemptySimplex.len, pow_succ]

theorem Deck.exists_eilenbergZilber_map (K : W.Deck ρ σ τ) (c : Cx τ r) : ∃ E : C 𝔉 τ →+ C 𝔓 ρ,
    (∀ s t a, 𝔉.ok s → 𝔊.ok t → E (gen 𝔉 τ s (gen 𝔊 σ t a)) = ez (gen 𝔓 ρ · a) s t) ∧ (∀ x, d (E x) = E (tot x)) ∧
    (∀ x y, tot x = 0 → d y = E x → ∃ u, tot u = x) ∧ ∀ n, ∀ x ∈ DifferentialGrading.X n, d x = 0 → ∃ u ∈ Fil 𝔉 τ n n, tot u = 0 ∧ ∃ y, d y = E u - x := by
  have u := K.univ c; have u' := univ_diag W ρ; have F := KunnethModels.chain_eilenbergZilber I J; have F' := KunnethModels.chain_alexanderWhitney I J
  obtain ⟨E, e⟩ := u.exists u' F.toFormula
  obtain ⟨A, e'⟩ := u'.exists u F'.toFormula
  refine ⟨E, fun s t a o o' => ?_, u.comm u' F e, fun x y cl h => ?_, fun n x m cl => ⟨A x, deg_ind A (fun s a o l => ?_) m,
    by rw [u'.comm u F' e', cl, map_zero], u'.htpy (F.comp F') (e.comp W e' F'.toFormula) x cl⟩⟩
  · by_cases n : s = []; simp [n]
    by_cases n' : t = []; simp [n']
    obtain ⟨x, rfl⟩ := exists_simplex_list_eq n; obtain ⟨y, rfl⟩ := exists_simplex_list_eq n'
    simpa [map_eilenbergZilber₂, ev_b₁ (gen 𝔓 ρ · a)] using e (x, y) ⟨o, o'⟩ a
  · obtain ⟨k, hk⟩ := u.htpy (F'.comp F) (e'.comp W e F.toFormula) x cl
    exact ⟨A y - k, by simp [u'.comm u F' e', h, hk]⟩
  · by_cases ne : s = []; simp [ne]
    obtain ⟨x, rfl⟩ := exists_simplex_list_eq ne
    rw [show A (gen 𝔓 ρ x.l a) = _ from e' x ((W.ok _).1 o) a]
    refine ev_mem (F'.rk x) fun y (h : y.1.tl.length + y.2.tl.length = x.tl.length) => gen_mem_gammaSpaceModel ⟨?_, gen_mem ?_⟩ <;>
      (simp only [NonemptySimplex.len] at l ⊢; omega)

theorem Deck.dual {τ₀ w} (K₀ : W.Deck triv triv τ₀) (R : Rep 𝔉 D w) (h : Dual 𝔊 r z) (ori : ∀ γ, τ₀ γ z - z ∈ Bd _) :
    ∃ (E : C 𝔉 τ₀ →+ C 𝔓 triv) (x : _), Dual 𝔓 (D + r) (E x) ∧ (Fix τ₀ z → x = tn 𝔉 τ₀ w z) ∧
      ∀ s t a, 𝔉.ok s → 𝔊.ok t → E (gen 𝔉 τ₀ s (gen 𝔊 triv t a)) = ez (gen 𝔓 triv · a) s t := by
  have v := W.base
  obtain ⟨x₀, cl₀, lead, strict⟩ := (K₀.cx h).exists_cycle R h.deg h.cl ori
  obtain ⟨E₀, e₀, c₀, -⟩ := K₀.exists_eilenbergZilber_map (K₀.cx h)
  have nat {M : Type} [AddCommGroup M] {ρ : Representation ℤ Γ M} {σ τ a} (K : W.Deck ρ σ τ) (ha : Fix ρ a) (E : C 𝔉 τ →+ C 𝔓 ρ)
      (e : ∀ s t a, 𝔉.ok s → 𝔊.ok t → E (gen 𝔉 τ s (gen 𝔊 σ t a)) = ez (gen 𝔓 ρ · a) s t) : Fix σ a ∧ (∀ γ, τ γ (tens 𝔊 σ a z) - tens 𝔊 σ a z ∈ Bd _) ∧
      ∃ x, tot x = 0 ∧ x - tn 𝔉 τ w (tens 𝔊 σ a z) ∈ Fil 𝔉 τ (D - 1) (D + r) ∧ E x = tens 𝔓 ρ a (E₀ x₀) := by
    have f : Fix σ a := fun u => K.res u ▸ ha _
    have q : Eqv τ₀ τ id (tens 𝔊 σ a) := W.surj.forall.2 fun γ =>
      C.ind (by simp) (fun t k _ _ _ => by simp [K.act, K₀.act, f.eqv.gen, ha γ]) (by simp +contextual)
    have t : ∀ x, tot (mp 𝔉 𝔉 τ₀ τ id (tens 𝔊 σ a) x) = mp 𝔉 𝔉 τ₀ τ id (tens 𝔊 σ a) (tot x) := C.ind (by simp) (fun s u _ _ _ => by
      simp only [tot, AddMonoidHom.add_apply, (Mor.refl 𝔉).comm q v v]
      simp [q.gen, (K.cx h).comm.gen, (K₀.cx h).comm.gen, sc_gen, f.d_tens W.fib]) (by simp +contextual)
    refine ⟨f, fun γ => ?_, _, (t x₀).trans (by rw [cl₀, map_zero]), by rw [← q.tn, ← map_sub]; exact map_mem_gammaSpaceModel lead q fun _ _ k => ⟨k.1, f.tens_mem k.2⟩, ?_⟩
    · obtain ⟨y, e⟩ := ori γ; exact ⟨tens 𝔊 σ a y, by rw [f.d_tens W.fib, e, map_sub, q γ]; rfl⟩
    refine C.ind (by simp) (fun s u _ o _ => ?_) (by simp +contextual) x₀
    exact C.ind (by simp) (fun t k _ o' _ => by simp only [q.gen, f.eqv.gen, e _ _ _ o o', e₀ _ _ _ o o', map_eilenbergZilber₂, ha.eqv.gen]) (by simp +contextual) u
  have ex {M : Type} [AddCommGroup M] (ρ : Representation ℤ Γ M) : ∃ σ τ, W.Deck ρ σ τ := ⟨_, W.exists_deck ρ (ρ.comp W.ι) fun _ => rfl⟩
  refine ⟨E₀, x₀, ⟨W.valid, ?_, by rw [c₀, cl₀, map_zero], fun {M _} ρ n l x m cl => ?_, fun {M _ ρ} x m cl => ?_, fun {M _ ρ a} ha y hy => ?_⟩, strict, e₀⟩
  · have m : x₀ ∈ ChainsWithCoefficientCondition 𝔉 τ₀ fun i a => a ∈ DifferentialGrading.X (D + r - i) := by
      rw [← sub_add_cancel x₀ (tn 𝔉 τ₀ w z)]; exact add_mem (gammaSpaceModel_mono lead fun _ _ => And.right) (R.mem (by simpa using h.deg))
    refine map_mem_addSubgroup_of_mem_Sp m _ _ fun s u _ o => deg_ind (E₀.comp (gen 𝔉 τ₀ s)) fun t a o' l => ?_
    rw [AddMonoidHom.comp_apply, e₀ _ _ _ o o']; exact ez_mem_of_forall_mem fun _ _ _ _ _ => gen_mem (by omega)
  all_goals obtain ⟨σ, τ, K⟩ := ex ρ; have c := K.cx h; obtain ⟨E, e, comm, inj, surj⟩ := K.exists_eilenbergZilber_map c
  · obtain ⟨u, mu, cu, y, hy⟩ := surj n x m cl
    obtain ⟨y₁, m₁⟩ := c.reduce R mu cu
    obtain ⟨y₂, -, e₂⟩ := c.low v m₁ (by simp [cu, c.tot_tot v]) l
    exact ⟨E (y₂ + y₁) - y, by simp [comm, e₂, hy]⟩
  · obtain ⟨u, mu, cu, y, hy⟩ := surj _ x m cl
    obtain ⟨y₁, m₁⟩ := c.reduce R mu cu
    obtain ⟨b, mb, cb, inv, -, y₂, m₂⟩ := c.step R m₁ (by simp [cu, c.tot_tot v]) le_rfl
    rw [add_sub_cancel_left] at mb
    obtain ⟨a, f, b, rfl⟩ := h.surj b mb cb
    have ha : Fix ρ a := fun γ => by
      have f' : Fix σ (ρ γ a) := fun u => by
        obtain ⟨u', e⟩ := (W.ex (γ⁻¹ * W.ι u * γ)).1 (by simp [q_ι])
        simpa [K.res, e] using congrArg (ρ γ) (f u')
      have k : ∀ z, τ (W.q γ) (tens 𝔊 σ a z) = tens 𝔊 σ (ρ γ a) (τ₀ (W.q γ) z) :=
        C.ind (by simp) (fun t k _ _ _ => by simp [K.act, K₀.act, f.eqv.gen, f'.eqv.gen]) (by simp +contextual)
      obtain ⟨p, hp⟩ := inv (W.q γ); obtain ⟨p', hp'⟩ := ori (W.q γ)
      refine sub_eq_zero.1 (h.inj (f'.sub f) (p - tens 𝔊 σ (ρ γ a) p' - τ (W.q γ) b + b) ?_)
      simp only [map_add, map_sub, hp, hp', f'.d_tens W.fib, k, c.comm _ _, f'.tens_sub f, id]; abel
    obtain ⟨-, -, x', c', m', e'⟩ := nat K ha E e
    obtain ⟨y₃, -, e₃⟩ := c.bounds (x := u - tot y₁ - tot y₂ - x') (p := D) v (R.mem (a := d b) ⟨rfl, (add_mem_cancel_left (f.tens_mem h.deg)).1 mb, b, rfl⟩)
      (by convert sub_mem m₂ m' using 1; rw [map_add]; abel) (by simp [cu, c', c.tot_tot v])
    exact ⟨a, ha, E (y₃ + y₂ + y₁) - y, by simp only [map_add, map_sub, comm, e₃, hy, e']; abel⟩
  · obtain ⟨f, inv, x', c', m', e'⟩ := nat K ha E e
    obtain ⟨u, rfl⟩ := inj x' y c' (hy.trans e'.symm)
    obtain ⟨y, hy⟩ := c.inj R inv m'
    exact h.inj f y hy

end ArtinAllFields.Ch.Cut.Twist
