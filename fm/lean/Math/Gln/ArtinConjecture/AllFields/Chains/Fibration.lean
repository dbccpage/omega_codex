import Gln.ArtinConjecture.AllFields.Chains.CapProduct
noncomputable section
open scoped Classical TensorProduct DirectSum
open Function
namespace ArtinAllFields.Ch
variable {R Γ Γ' Δ I J A B C M N P : Type} [CommRing R] [Group Γ] [Group Γ'] [Group Δ] [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B]
  [AddCommGroup C] [Module R C] [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N] [AddCommGroup P] [Module R P]
open ArtinSoluble.Z.K hiding ExactAt cob
attribute [-simp] Subgroup.coe_subtype
namespace Fibration
open Sys Shuffle

theorem map_cob₂ (f : M →ₗ[R] N) (m : List J → List I → M) (u t) : f (cob₂ m u t) = cob₂ (fun u t => f (m u t)) u t := by
  simp only [cob₂, map_sub, map_zsmul, map_cob]

theorem cob₂_eq {m n : List J → List I → M} {u t} (h : ∀ u' ⊆ u, ∀ t' ⊆ t, m u' t' = n u' t') : cob₂ m u t = cob₂ n u t :=
  congrArg₂ _ (cob_congr fun _ i _ => h _ i _ (by simp)) (congrArg _ (cob_congr fun _ i _ => h _ (by simp) _ i))

theorem alexanderWhitney_congr₂ {m n : List I → List I → M} {s} (h : ∀ u ⊆ s, ∀ t ⊆ s, m u t = n u t) : AlexanderWhitney m s = AlexanderWhitney n s := by
  rw [← sub_eq_zero, ← AW_fun_sub]; exact AW_mem_addSubgroup (S := ⊥) fun u i t j _ _ => sub_eq_zero.2 (h u i t j)

theorem AW_smul_add (r : R) (m n : List I → List I → M) (s) : AlexanderWhitney (fun t u => r • m t u + n t u) s = r • AlexanderWhitney m s + AlexanderWhitney n s := by
  induction s generalizing m n <;> simp only [AlexanderWhitney, *] <;> module

variable (R Γ Γ' I J A B) in
structure Data where
  Φ : Sys R Γ I A
  Ψ : Sys R Γ' J B
  q : Γ →* Γ'
  π : I → J
  g : ℕ
  c : List I → A → B
  h : Φ.IsCocycle Ψ q π g c
  v : Φ.Valid
  w : Ψ.Valid
  hq : Surjective q
  hπ : Surjective π
  fac : ∀ s t : List I, s.map π = t.map π → Φ.sub s = Φ.sub t ∧ Φ.null s = Φ.null t
  tr : ∀ s, s ≠ [] → ((Φ.res q.ker.subtype).const (Φ.sub s) (Φ.null s)).IsTrace g
    (fun t a => if t.length = g + 1 then (Ψ.null (s.map π)).mkQ (c t a) else 0) ((Ψ.sub (s.map π)).map (Ψ.null (s.map π)).mkQ)

namespace Data
variable (S : Data R Γ Γ' I J A B)

def Ok (u : List J) (t : List I) (a : A) : Prop := ∃ s, a ∈ S.Φ.sub s ∧ u ⊆ s.map S.π ∧ t ⊆ s

structure IsBicochain (η : List J → List I → A → M) : Prop where
  nil : ∀ t a, η [] t a = 0
  nil' : ∀ u a, η u [] a = 0
  comb : ∀ ⦃s γ r a b x⦄, S.Φ.Comb s γ r a b x → ∀ u ⊆ s.map S.π, ∀ t ⊆ s,
    η (u.map (S.Ψ.act (S.q γ))) (t.map (S.Φ.act γ)) x = r • η u t a + η u t b

inductive DoubleComplexRel : (List J × List I × A →₀ R) → Prop
  | zero (u t a) : u = [] ∨ t = [] ∨ ¬ S.Ok u t a → DoubleComplexRel (.single (u, t, a) 1)
  | comb (s γ r a b x) (u : List J) (t : List I) : S.Φ.Comb s γ r a b x → u ⊆ s.map S.π → t ⊆ s →
    DoubleComplexRel (.single (u.map (S.Ψ.act (S.q γ)), t.map (S.Φ.act γ), x) 1 - (r • .single (u, t, a) 1 + .single (u, t, b) 1))

def L : Type := _ ⧸ Submodule.span R {z | S.DoubleComplexRel z}
instance : AddCommGroup S.L := inferInstanceAs (AddCommGroup (_ ⧸ Submodule.span R {z | S.DoubleComplexRel z}))
instance : Module R S.L := inferInstanceAs (Module R (_ ⧸ Submodule.span R {z | S.DoubleComplexRel z}))
def e (u : List J) (t : List I) (a : A) : S.L := Submodule.Quotient.mk (.single (u, t, a) 1)

theorem e_zero {u t a} (h : u = [] ∨ t = [] ∨ ¬ S.Ok u t a) : S.e u t a = 0 :=
  (Submodule.Quotient.mk_eq_zero _).2 (Submodule.subset_span (DoubleComplexRel.zero u t a h))

theorem bi : S.IsBicochain S.e := ⟨fun _ _ => S.e_zero (by simp), fun _ _ => S.e_zero (by simp), fun s γ r a b x h u i t j =>
  (Submodule.Quotient.eq _).2 (Submodule.subset_span (DoubleComplexRel.comb s γ r a b x u t h i j))⟩

def sp (p : List J → List I → Prop) : Submodule R S.L := .span R {z | ∃ u t a, p u t ∧ S.e u t a = z}

variable {S} {η : List J → List I → A → M} {u : List J} {t p : List I} {a : A}

theorem e_mem {p : List J → List I → Prop} (h : p u t) : S.e u t a ∈ S.sp p := Submodule.subset_span ⟨u, t, a, h, rfl⟩

theorem map_mem_of_mem_generatorSpan {p z} (m : z ∈ S.sp p) (f : S.L →ₗ[R] M) (W : Submodule R M)
    (h : ∀ u t a, p u t → u ≠ [] → t ≠ [] → S.Ok u t a → f (S.e u t a) ∈ W) : f z ∈ W := by
  refine Submodule.span_le (p := W.comap f).2 ?_ m
  rintro _ ⟨u, t, a, k, rfl⟩
  by_cases! z : u = [] ∨ t = [] ∨ ¬ S.Ok u t a; simp [S.e_zero z]; exact h u t a k z.1 z.2.1 z.2.2

theorem mem_generatorSpan_true (z : S.L) : z ∈ S.sp fun _ _ => True := by
  obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective (Submodule.span R {z | S.DoubleComplexRel z}) z
  induction x using Finsupp.induction_linear with
  | zero => exact (S.sp _).zero_mem
  | add x y a b => exact (S.sp _).add_mem a b
  | single y r => rw [← Finsupp.smul_single_one]; exact (S.sp _).smul_mem r (e_mem (u := y.1) (t := y.2.1) (a := y.2.2) trivial)

theorem exists_mem_generatorSpan_of_eventually {ι : Type} [SemilatticeSup ι] [Nonempty ι] {p z} (m : z ∈ S.sp p) (p' : ι → List J → List I → Prop)
    (h : ∀ u t, p u t → ∃ i, ∀ j ≥ i, p' j u t) : ∃ i, z ∈ S.sp (p' i) := by
  refine Filter.Eventually.exists (f := .atTop) ?_
  induction m using Submodule.span_induction with
  | mem _ k => obtain ⟨u, t, a, k, rfl⟩ := k; exact (Filter.eventually_atTop.2 (h u t k)).mono fun _ => e_mem
  | zero => simp
  | add _ _ _ _ a b => exact (a.and b).mono fun _ k => add_mem k.1 k.2
  | smul r _ _ a => exact a.mono fun _ => Submodule.smul_mem _ r

theorem ext' (f g : S.L →ₗ[R] M) (h : ∀ u t a, t ≠ [] → S.Ok u t a → f (S.e u t a) = g (S.e u t a)) (z) : f z = g z :=
  sub_eq_zero.1 (map_mem_of_mem_generatorSpan (mem_generatorSpan_true z) (f - g) ⊥ fun u t a _ _ n o => sub_eq_zero.2 (h u t a n o))

theorem IsBicochain.ex (h : S.IsBicochain η) : ∃ f : S.L →ₗ[R] M, ∀ u t a, S.Ok u t a → f (S.e u t a) = η u t a := by
  let f := Finsupp.linearCombination R fun y : List J × List I × A => if S.Ok y.1 y.2.1 y.2.2 then η y.1 y.2.1 y.2.2 else 0
  have k (u t a) (o : S.Ok u t a) : f (.single (u, t, a) 1) = η u t a := by simp [f, o]
  refine ⟨(Submodule.span R {z | S.DoubleComplexRel z}).liftQ f (Submodule.span_le.2 ?_), k⟩
  rintro _ (⟨u, t, a, z⟩ | ⟨s, γ, r, a, b, x, u, t, z, i, j⟩)
  · rcases z with z | z | z <;> simp [f, z, h.nil, h.nil']
  · rw [SetLike.mem_coe, LinearMap.mem_ker, map_sub, map_add, map_smul, k u t a ⟨s, z.1, i, j⟩, k u t b ⟨s, z.2, i, j⟩,
      k _ _ _ ⟨_, z.mem S.v, by rw [S.h.1.list_act]; exact List.map_subset _ i, List.map_subset _ j⟩, h.comb z u i t j, sub_self]

def IsBicochain.lm (h : S.IsBicochain η) : S.L →ₗ[R] M := h.ex.choose
theorem IsBicochain.lm_e (h : S.IsBicochain η) (o : S.Ok u t a) : h.lm (S.e u t a) = η u t a := h.ex.choose_spec u t a o

theorem IsBicochain.bd (h : S.IsBicochain η) : S.IsBicochain fun u t a => cob₂ (η · · a) u t := by
  refine ⟨by simp [cob₂, h.nil], by simp [cob₂, h.nil'], fun s γ r a b x z u i t j => ?_⟩
  have := cob₂_eq fun u' i' t' j' => h.comb z u' (List.Subset.trans i' i) t' (List.Subset.trans j' j)
  simp only [cob₂, cob_map, List.length_map, cob_add, cob_smul] at this ⊢
  rw [this]; module

theorem Ok.mem (o : S.Ok u t a) (n : t ≠ []) : a ∈ S.Φ.sub t := let ⟨_, m, _, j⟩ := o; S.v.sub_anti n j m

variable (S)

theorem co_α : S.Φ.IsCo fun s a => AlexanderWhitney (fun u t => S.e (u.map S.π) t a) s := .of_comb S.v (fun _ => rfl) fun s _ γ r a b x z => by
  rw [AW_list_map, ← AW_smul_add]
  exact alexanderWhitney_congr₂ fun u i t j => by rw [S.h.1.list_act, S.bi.comb z _ (List.map_subset _ i) t j]

theorem bi_ε : S.IsBicochain fun u t a => if u.length = 1 then S.Φ.of t a else 0 := ⟨by simp, by simp, fun s γ r a b x z u _ t j => by
  rw [List.length_map]; split_ifs; exacts [S.Φ.isCo_of.comb S.v z j, by simp]⟩

theorem bi_β : S.IsBicochain fun u t a => if t.length = S.g + 1 then S.Ψ.of u (S.c t a) else 0 := ⟨by simp, by simp, fun s γ r a b x z u i t j => by
  rw [List.length_map]; split_ifs with l; exacts [S.Ψ.isCo_of.comb S.w (S.h.1.comb S.v z j l) i, by simp]⟩

def δ : S.L →ₗ[R] S.L := S.bi.bd.lm
def α : S.Φ.Ch →ₗ[R] S.L := S.Φ.desc fun s a => AlexanderWhitney (fun u t => S.e (u.map S.π) t a) s
def ε : S.L →ₗ[R] S.Φ.Ch := S.bi_ε.lm
def β : S.L →ₗ[R] S.Ψ.Ch := S.bi_β.lm

variable {S}

theorem δ_e (o : S.Ok u t a) : S.δ (S.e u t a) = cob₂ (S.e · · a) u t := S.bi.bd.lm_e o
theorem α_of (m : a ∈ S.Φ.sub t) : S.α (S.Φ.of t a) = AlexanderWhitney (fun u t => S.e (u.map S.π) t a) t := S.co_α.desc_of m

theorem IsBicochain.lm_δ (h : S.IsBicochain η) (o : S.Ok u t a) : h.lm (S.δ (S.e u t a)) = cob₂ (η · · a) u t := by
  rw [δ_e o, map_cob₂]
  exact cob₂_eq fun _ i _ j => h.lm_e (o.imp fun _ k => ⟨k.1, List.Subset.trans i k.2.1, List.Subset.trans j k.2.2⟩)

theorem IsBicochain.lm_α (h : S.IsBicochain η) (f : S.Φ.Ch →ₗ[R] M) (k : ∀ s, ∀ a ∈ S.Φ.sub s, AlexanderWhitney (fun u t => η (u.map S.π) t a) s = f (S.Φ.of s a)) :
    ∀ x, h.lm (S.α x) = f x := Ch.ind (fun s a m => by
  rw [α_of m, ← k s a m]
  exact (map_alexanderWhitney₂ h.lm.toAddMonoidHom _ _).trans (alexanderWhitney_congr₂ fun u i t j => h.lm_e ⟨s, m, List.map_subset _ i, j⟩)) fun x y a b => by simp [a, b]

theorem δδ : ∀ z, S.δ (S.δ z) = 0 := ext' (S.δ ∘ₗ S.δ) 0 fun u t a _ o => (S.bi.bd.lm_δ o).trans <| by
  simp only [cob₂, cob_sub, cob_sign, cob_smul]; rw [cob_comm (S.e · · a)]; simp

theorem δα : ∀ x, S.δ (S.α x) = S.α (d x) := S.bi.bd.lm_α (S.α ∘ₗ S.Φ.D) fun s a m => .trans
  (by simpa [S.bi.nil, S.bi.nil', cob₂, cob_map] using AW_cob_eq_cob_AW_add_sub (fun u t => S.e (u.map S.π) t a) s) (S.co_α.desc_d S.v m).symm

theorem εα : ∀ x, S.ε (S.α x) = x := S.bi_ε.lm_α .id fun s a _ => by
  cases s; simp [AlexanderWhitney]
  exact add_eq_left.2 (AW_mem_addSubgroup (S := ⊥) fun t _ u _ n _ => by simp [n])

theorem βα : ∀ x, S.β (S.α x) = S.Φ.cap S.Ψ S.π S.g S.c x := S.bi_β.lm_α _ fun s a m => by
  rw [S.h.1.cap_of S.v S.w m, CapAux.AW_ite_length_eq_take_drop _ (by simp)]

theorem εδ : ∀ z, S.ε (S.δ z) = d (S.ε z) := ext' (S.ε ∘ₗ S.δ) (S.Φ.D ∘ₗ S.ε) fun u t a n o => by
  simp only [LinearMap.comp_apply, ε, IsBicochain.lm_δ _ o, IsBicochain.lm_e _ o]
  rcases u with _ | ⟨_, _ | ⟨_, _ | _⟩⟩ <;> simp [cob₂, cob_cons, S.v.d_of (o.mem n)]

theorem βδ : ∀ z, S.β (S.δ z) = d (S.β z) := ext' (S.β ∘ₗ S.δ) (S.Ψ.D ∘ₗ S.β) fun u t a _ o => by
  simp only [LinearMap.comp_apply, β, IsBicochain.lm_δ _ o, IsBicochain.lm_e _ o, cob₂]
  by_cases n : u = []; simp [n]
  obtain ⟨s, m, i, j⟩ := o
  have me (r) (k : r ⊆ t) (l) := S.w.sub_anti n i (S.h.sub s r (List.Subset.trans k j) l a m)
  refine (sub_eq_self.2 (smul_eq_zero_of_right _ ?_)).trans ?_
  · by_cases l : t.length = S.g + 2
    · rw [cob_congr fun _ _ _ => if_pos (by omega), ← (S.Ψ.isCo_of.lin u).apply_cob fun r k _ => me r k (by omega)]
      exact S.w.of_null_le (S.h.closed s t j l a m) i
    · rw [cob_congr fun _ _ _ => if_neg (by omega), cob_zero]
  · split_ifs with l; exacts [(S.w.d_of (me t (by simp) l)).symm, by simp]

theorem α_surj (z : S.L) : S.δ z = 0 → ∃ x w, z = S.α x + S.δ w := by
  have le {s t u} (i : u ⊆ List.map S.π s) (j : t ⊆ s) : (t.take 1).map S.π ++ u ⊆ s.map S.π :=
    List.append_subset.2 ⟨List.map_subset _ (List.Subset.trans (List.take_subset _ _) j), i⟩
  have σ : S.IsBicochain fun u t a => if u = [] then 0 else S.e ((t.take 1).map S.π ++ u) t a := ⟨by simp, by simp [S.bi.nil'], fun s γ r a b x z u i t j => by
    simp only [List.map_eq_nil_iff]; split_ifs; simp
    rw [← List.map_take, S.h.1.list_act, ← List.map_append, S.bi.comb z _ (le i j) t j]⟩
  obtain ⟨n, m⟩ := exists_mem_generatorSpan_of_eventually (mem_generatorSpan_true z) (fun n _ t => t.length < n) fun _ t _ => ⟨t.length + 1, fun _ => id⟩
  induction n generalizing z with
  | zero => exact fun _ => ⟨0, 0, by simpa [sp] using m⟩
  | succ n ih =>
    intro cl
    set W := S.sp fun _ t => t.length < n
    obtain ⟨x, w, k⟩ := ih _ (map_mem_of_mem_generatorSpan m (.id - (S.α ∘ₗ S.ε + S.δ ∘ₗ σ.lm + σ.lm ∘ₗ S.δ)) W fun u t a l nu nt o => by
      rw [← W.ker_mkQ, LinearMap.mem_ker]
      have low (u r) (k : List.length r < t.length) : W.mkQ (S.e u r a) = 0 := (Submodule.Quotient.mk_eq_zero _).2 (e_mem (by omega))
      generalize W.mkQ = f at low
      have top (m : List J → List I → S.L) (u) (h : ∀ r, r.length < t.length → f (m u r) = 0) : f (cob₂ m u t) = cob (fun u => f (m u t)) u := by
        rw [map_cob₂, cob₂, cob_congr (s := t) fun r _ _ => h r (by omega)]; simp
      have fα : f (S.α (S.Φ.of t a)) = f (S.e ((t.take 1).map S.π) t a) := by
        rw [α_of (o.mem nt)]
        obtain ⟨i, t, rfl⟩ := List.exists_cons_of_ne_nil nt
        rw [AlexanderWhitney, map_add]
        exact add_eq_left.2 (AW_mem_addSubgroup (S := f.toAddMonoidHom.ker) fun r _ u _ n _ => low _ _ (by have := List.length_pos_iff.2 n; simp; omega))
      simp only [LinearMap.sub_apply, LinearMap.add_apply, LinearMap.comp_apply, LinearMap.id_apply, ε, IsBicochain.lm_e _ o, σ.lm_δ o, if_neg nu, map_sub, map_add]
      rw [δ_e (o.imp fun _ k => ⟨k.1, le k.2.1 k.2.2, k.2.2⟩), top _ _ (low _), top _ _ fun r k => by rw [if_neg nu, low _ r k]]
      obtain ⟨i, t, rfl⟩ := List.exists_cons_of_ne_nil nt
      obtain ⟨j, _ | _, rfl⟩ := List.exists_cons_of_ne_nil nu <;> simp [cob_cons, fα]) (by simp [cl, δδ, δα, ← εδ])
    exact ⟨x + S.ε z, w + σ.lm z, by rw [map_add, map_add, add_add_add_comm, ← k]; simp [cl]⟩

variable (S)

theorem le {s t : List I} (n : t ≠ []) (h : t.map S.π ⊆ s.map S.π) : S.Φ.sub s ≤ S.Φ.sub t ∧ S.Φ.null s ≤ S.Φ.null t := by
  have k (s) := S.fac s ((s.map S.π).map (surjInv S.hπ)) (by simp [surjInv_eq])
  rw [(k s).1, (k s).2, (k t).1, (k t).2]
  exact ⟨S.v.sub_anti (by simpa) (List.map_subset _ h), S.v.null_anti (by simpa) (List.map_subset _ h)⟩

def row (p : List I) : Sys R S.q.ker I A := ⟨fun γ => S.Φ.act γ, fun γ => S.Φ.ρ γ, fun t => S.Φ.sub (p ++ t), fun t => S.Φ.null (p ++ t)⟩

theorem fix (γ : S.q.ker) (u : List J) : u.map (S.Ψ.act (S.q γ)) = u := by rw [γ.2, S.w.list_one]

theorem mv (n : p ≠ []) {γ s} (h : u.map (S.Ψ.act (S.q γ)) = p.map S.π) (i : u ⊆ List.map S.π s) (j : t ⊆ s) :
    (∀ a ∈ S.Φ.sub s, S.Φ.ρ γ a ∈ (S.row p).sub (t.map (S.Φ.act γ))) ∧ ∀ a ∈ S.Φ.null s, S.Φ.ρ γ a ∈ (S.row p).null (t.map (S.Φ.act γ)) := by
  have := S.le (s := s.map (S.Φ.act γ)) (t := p ++ t.map (S.Φ.act γ)) (by simp [n]) (by
    rw [List.map_append, ← h, S.h.1.list_act, S.h.1.list_act]
    exact List.append_subset.2 ⟨List.map_subset _ i, List.map_subset _ (List.map_subset _ j)⟩)
  exact ⟨fun a m => this.1 (S.v.sub_act _ _ _ m), fun a m => this.2 (S.v.null_act _ _ _ m)⟩

theorem valid (n : p ≠ []) : (S.row p).Valid :=
  have v := S.v.res _ S.q.ker.subtype_injective
  have k (γ t) := S.mv n (S.fix γ _) (s := p ++ t) (t := t) (by simp) (by simp)
  ⟨v.1, v.2, v.3, v.4, v.5, v.6, fun _ _ _ i => S.v.sub_anti (by simp [n]) (by simp [i]), fun _ _ _ i => S.v.null_anti (by simp [n]) (by simp [i]),
    fun γ t => (k γ t).1, fun γ t => (k γ t).2⟩

theorem co (n : p ≠ []) : (S.row p).IsCo (S.e (p.map S.π)) := .of_comb (S.valid n) (S.bi.nil' _) fun t _ γ r a b x z => by
  have := S.bi.comb (s := p ++ t) (γ := γ) ⟨z.1, z.2, z.3⟩ (p.map S.π) (by simp) t (by simp)
  rwa [S.fix] at this

theorem ok (m : a ∈ (S.row p).sub t) : S.Ok (p.map S.π) t a := ⟨p ++ t, m, by simp, by simp⟩

def ι (p : List I) : (S.row p).Ch →ₗ[R] S.L := desc _ (S.e (p.map S.π))

theorem exists_coef (n : p ≠ []) : ∃ k : S.L →ₗ[R] (S.row p).Ch, (∀ x, k (S.ι p x) = x) ∧
    ∀ u t a, S.Ok u t a → (∀ γ, u.map (S.Ψ.act (S.q γ)) ≠ p.map S.π) → k (S.e u t a) = 0 := by
  let η (u : List J) (t : List I) (a : A) :=
    if h : ∃ γ, u.map (S.Ψ.act (S.q γ)) = p.map S.π then (S.row p).of (t.map (S.Φ.act h.choose)) (S.Φ.ρ h.choose a) else 0
  have off {u} (h : ∀ γ, u.map (S.Ψ.act (S.q γ)) ≠ p.map S.π) (t a) : η u t a = 0 := dif_neg (not_exists.2 h)
  have at' {u γ t a} (h : u.map (S.Ψ.act (S.q γ)) = p.map S.π) : S.Ok u t a → η u t a = (S.row p).of (t.map (S.Φ.act γ)) (S.Φ.ρ γ a) := by
    rintro ⟨s, m, i, j⟩
    have ex : ∃ γ, u.map (S.Ψ.act (S.q γ)) = p.map S.π := ⟨γ, h⟩
    have e := S.w.list_free (by rintro rfl; simp [n] at h) (ex.choose_spec.trans h.symm)
    refine (dif_pos ex).trans (((S.valid n).of_act ⟨γ * ex.choose⁻¹, by simp [e]⟩ ((S.mv n ex.choose_spec i j).1 a m)).symm.trans (congrArg₂ _ ?_ ?_))
    all_goals simp [row, ← S.v.act_mul, ← S.v.ρ_mul]
  have bi : S.IsBicochain η := ⟨off (by simp [n]), by simp [η], fun s γ r a b x k u i t j => by
    by_cases! h : ∃ δ, u.map (S.Ψ.act (S.q δ)) = p.map S.π
    · obtain ⟨δ, h⟩ := h
      obtain ⟨z, m, o, e⟩ := k.3
      obtain ⟨X, Y⟩ := S.mv n h i j
      rw [at' h ⟨s, k.1, i, j⟩, at' h ⟨s, k.2, i, j⟩, at' (γ := δ * γ⁻¹) (by rwa [S.w.list_mul, ← map_mul, inv_mul_cancel_right])
        ⟨_, k.mem S.v, by rw [S.h.1.list_act]; exact List.map_subset _ i, List.map_subset _ j⟩, e, ← S.v.ρ_mul, S.v.list_mul,
        ← (isCo_of _).comb (S.valid n) (γ := 1) ⟨X a k.1, X b k.2, _, X z m, Y z o, rfl⟩ (List.Subset.refl _), (S.valid n).list_one, (S.valid n).ρ_one]
      simp [(S.v.lin _).1, (S.v.lin _).2]
    · rw [off h, off h, off fun δ => by rw [S.w.list_mul, ← map_mul]; apply h]; simp⟩
  refine ⟨bi.lm, Ch.ind (fun t a m => ?_) fun x y a b => by simp [a, b], fun u t a o h => by rw [bi.lm_e o, off h]⟩
  rw [ι, (S.co n).desc_of m, bi.lm_e (S.ok m), at' (γ := 1) (S.fix 1 _) (S.ok m), S.v.list_one, S.v.ρ_one]

theorem loc (n : p ≠ []) : (∀ y, ∃ b ∈ S.Ψ.sub (p.map S.π), S.β (S.ι p y) = S.Ψ.of (p.map S.π) b ∧ (b ∈ S.Ψ.null (p.map S.π) → d y = 0 → ∃ x, d x = y)) ∧
    ∀ b ∈ S.Ψ.sub (p.map S.π), ∃ y, d y = 0 ∧ S.β (S.ι p y) = S.Ψ.of (p.map S.π) b := by
  have v := S.valid n
  have tr := S.tr p n
  set K := (S.Φ.res S.q.ker.subtype).const (S.Φ.sub p) (S.Φ.null p)
  have w : K.Valid := ⟨v.1, v.2, v.3, v.4, v.5, v.6, fun _ _ _ _ => le_rfl, fun _ _ _ _ => le_rfl, fun γ _ => by simpa [row, K] using v.sub_act γ [],
    fun γ _ => by simpa [row, K] using v.null_act γ []⟩
  obtain ⟨fr, hfr⟩ := v.exists_coord
  obtain ⟨o, mo⟩ := List.exists_mem_of_ne_nil p n
  let r i := S.Φ.act (fr i) o
  have hr (s : List I) : s.map (S.π ∘ r) ⊆ p.map S.π := List.forall_mem_map.2 fun i _ => List.mem_map.2 ⟨o, mo, by
    simp only [comp_apply, r]; rw [S.h.act, (fr i).2, S.w.act_one]⟩
  have x : (S.row p).IsMap K id id id := ⟨fun _ _ => rfl, fun _ _ => ⟨by simp, by simp⟩, fun _ _ _ _ _ => rfl,
    fun _ _ _ m => S.v.sub_anti n (List.subset_append_left _ _) m, fun _ _ _ _ m => S.v.null_anti n (List.subset_append_left _ _) m⟩
  have l1 (s : List I) := S.le (s := p) (t := p ++ s.map r) (by simp [n]) (by simp [hr])
  have l2 (s : List I) := S.le (s := p ++ s) (t := p ++ (s.map r ++ s)) (by simp [n]) (by simp [hr])
  have y : K.IsMap (S.row p) id r id := ⟨fun γ i => (congrArg ((S.row p).act · o) (hfr γ i)).trans (v.act_mul _ _ _), fun _ _ => ⟨by simp, by simp⟩,
    fun _ _ _ _ _ => rfl, fun s _ _ m => (l1 s).1 m, fun s _ _ _ m => (l1 s).2 m⟩
  have eq := x.isEquiv_of_inverse y v w (fun _ => rfl) (fun _ => rfl) (fun s _ a m => ⟨rfl, (l2 s).1 m, fun m => (l2 s).2 m⟩) fun _ _ _ m => ⟨rfl, m, id⟩
  set η := fun (t : List I) a => if t.length = S.g + 1 then (S.Ψ.null (p.map S.π)).mkQ (S.c t a) else 0
  have add := (S.Ψ.isCo_of.lin (p.map S.π)).add
  have key (y) : ∃ b ∈ S.Ψ.sub (p.map S.π), S.β (S.ι p y) = S.Ψ.of (p.map S.π) b ∧ K.desc η ((S.row p).map K id id y) = Submodule.mkQ _ b := by
    induction y using Ch.ind with
    | of t a m =>
      rw [ι, (S.co n).desc_of m, β, IsBicochain.lm_e _ (S.ok m), x.map_of m, id_eq a, tr.1.desc_of (S.v.sub_anti n (List.subset_append_left _ _) m)]
      by_cases l : t.length = S.g + 1
      · exact ⟨S.c t a, S.w.sub_anti (by simpa) (by simp) (S.h.sub (p ++ t) t (by simp) l a m), by simp [η, l]⟩
      · exact ⟨0, by simp [η, l]⟩
    | add _ _ a b =>
      obtain ⟨a, a1, a2, a3⟩ := a; obtain ⟨b, b1, b2, b3⟩ := b
      exact ⟨a + b, add_mem a1 b1, by simp only [map_add, a2, a3, b2, b3, add a a1 b b1, and_self]⟩
  refine ⟨fun y => (key y).imp fun b k => ⟨k.1, k.2.1, fun m c => ?_⟩, fun b m => ?_⟩
  · obtain ⟨z, e⟩ := tr.inj _ (by rw [eq.comm, c, map_zero]) (k.2.2.trans (by simpa))
    exact eq.qis.inj y z c e
  obtain ⟨z, c, e⟩ := tr.surj _ ⟨b, m, rfl⟩
  obtain ⟨y, z', c, e'⟩ := eq.qis.surj z c
  obtain ⟨a, a1, a2, a3⟩ := key y
  have : K.desc η (d z') = 0 := Ch.ind (fun s a m => (tr.1.desc_d w m).trans (tr.closed s a m)) (fun _ _ a b => by simp only [map_add, a, b, add_zero]) z'
  rw [e', map_add, this, add_zero, e] at a3
  exact ⟨y, c, by rw [a2, ← sub_add_cancel a b, add _ (sub_mem a1 m) _ m, of_null ((Submodule.Quotient.eq _).1 a3.symm), zero_add]⟩

def Good (U : List J → Prop) : Prop := ∀ z ∈ S.sp fun u _ => U u, S.δ z = 0 → S.β z = 0 → ∃ w, S.δ w = z ∧ S.β w = 0

theorem step {U} (h : S.Good U) (lo : ∀ r : List J, r.length < u.length → U r) (hi : ∀ r, U r → r.length ≤ u.length) : S.Good fun r => r = u ∨ U r := by
  intro z m₀ c k
  let W := S.sp fun u _ => U u
  by_cases! o : u = [] ∨ ∃ γ, U (u.map (S.Ψ.act γ))
  · refine h z (map_mem_of_mem_generatorSpan m₀ .id _ ?_) c k
    rintro r t a (rfl | e) n _ ⟨s, m, i, j⟩; swap; exact e_mem e
    obtain ⟨γ, e⟩ := S.hq.exists.1 (o.resolve_left n)
    have := S.bi.comb (γ := γ) (r := 0) ⟨m, m, 0, zero_mem _, zero_mem _, rfl⟩ r i t j
    simp only [zero_smul, zero_add] at this
    rw [← this]; exact e_mem e
  have sep (r) (m : U r) (γ) : r.map (S.Ψ.act γ) ≠ u := fun e => o.2 γ⁻¹ (by rwa [← e, S.w.list_inv])
  obtain ⟨p, rfl⟩ := S.hπ.list_map u
  have n : p ≠ [] := by simpa using o.1
  have δW {z} (m : z ∈ W) : S.δ z ∈ W := map_mem_of_mem_generatorSpan m _ _ fun r t a e _ _ o => by
    rw [δ_e o]; have := hi r e
    exact sub_mem (cob_mem fun _ _ _ => e_mem (lo _ (by omega))) (zsmul_mem (cob_mem fun _ _ _ => e_mem e) _)
  have δι (x) : S.δ (S.ι p x) + (-1 : ℤ) ^ p.length • S.ι p (d x) ∈ W := by
    induction x using Ch.ind with
    | of t a m =>
      rw [ι, (S.co n).desc_of m, (S.co n).desc_d (S.valid n) m, δ_e (S.ok m), cob₂, List.length_map, sub_add_cancel]
      exact cob_mem fun _ _ _ => e_mem (lo _ (by omega))
    | add x y a b => convert add_mem a b using 1; simp only [map_add]; module
  obtain ⟨_, ⟨x, rfl⟩, z, m, rfl⟩ := Submodule.mem_sup.1 <| show z ∈ LinearMap.range (S.ι p) ⊔ W from map_mem_of_mem_generatorSpan m₀ .id _ <| by
    rintro r t a (rfl | e) _ _ ⟨s, m, i, j⟩
    · exact Submodule.mem_sup_left ⟨_, (S.co n).desc_of ((S.le (by simp [n]) (by simp [i, List.map_subset _ j])).1 m)⟩
    · exact Submodule.mem_sup_right (e_mem e)
  obtain ⟨b, b1, b2, b3⟩ := (S.loc n).1 x
  obtain ⟨y, rfl⟩ := b3 (by
    obtain ⟨f, f1, f2⟩ := S.w.exists_coef o.1
    have : f (S.β z) = 0 := map_mem_of_mem_generatorSpan m (f ∘ₗ S.β) ⊥ fun r t a e _ _ o => by simp [β, IsBicochain.lm_e _ o, apply_ite f, f2 r _ (sep r e)]
    simpa [this, b2, f1 b b1] using congrArg f k) (by
    obtain ⟨f, f1, f2⟩ := S.exists_coef n
    have := map_mem_of_mem_generatorSpan (add_mem (δι x) (δW m)) f ⊥ fun r t a e _ _ o => f2 r t a o fun _ => sep r e _
    rw [add_right_comm, ← map_add, c, zero_add, map_zsmul, f1] at this
    exact (isUnit_neg_one.pow _).smul_eq_zero.1 this)
  obtain ⟨a, a1, a2, -⟩ := (S.loc n).1 y
  obtain ⟨y', c', e⟩ := (S.loc n).2 a a1
  obtain ⟨x, x1, x2⟩ : ∃ x, S.β x = 0 ∧ S.δ x + S.ι p (d y) ∈ W :=
    ⟨S.ι p ((-1 : ℤ) ^ p.length • (y - y')), by simp [a2, e], by simpa [c', smul_smul, ← mul_pow] using δι ((-1 : ℤ) ^ p.length • (y - y'))⟩
  obtain ⟨w, w1, w2⟩ := h _ (add_mem x2 m) (by rw [add_assoc, map_add, c, δδ, add_zero]) (by rw [add_assoc, map_add, k, βδ, x1]; simp)
  exact ⟨w - x, by rw [map_sub, w1]; abel, by simp [w2, x1]⟩

theorem good (n : ℕ) : S.Good fun u => u.length < n := by
  induction n with
  | zero => exact fun z m _ _ => ⟨0, by simpa [sp, eq_comm] using m⟩
  | succ n ih =>
    have k (T : Finset (List J)) : S.Good fun u => u.length < n ∨ u ∈ T ∧ u.length = n := by
      induction T using Finset.induction with
      | empty => simpa using ih
      | insert u T _ ih =>
        by_cases l : u.length = n
        · convert S.step (u := u) ih (by grind) (by grind) using 2; grind
        · convert ih using 2; grind
    intro z m
    obtain ⟨T, m⟩ := exists_mem_generatorSpan_of_eventually m (fun (T : Finset _) u _ => u.length < n ∨ u ∈ T ∧ u.length = n) fun u _ l => ⟨{u}, fun T h => by
      have := Finset.singleton_subset_iff.1 h; grind⟩
    exact k T z m

theorem qis : IsQuasiIsomorphism (S.Φ.cap S.Ψ S.π S.g S.c) := by
  have ker (z) : S.δ z = 0 → S.β z = 0 → ∃ w, S.δ w = z ∧ S.β w = 0 :=
    (exists_mem_generatorSpan_of_eventually (mem_generatorSpan_true z) (fun n u _ => u.length < n) fun u _ _ => ⟨u.length + 1, fun _ => id⟩).elim fun n => S.good n z
  have su : Surjective S.β := Ch.ind' (p := (· ∈ LinearMap.range S.β)) (zero_mem _)
    (S.hπ.list_map.forall.2 fun p n b m => ((S.loc (by simpa using n)).2 b m).elim fun _ k => ⟨_, k.2⟩) fun _ _ => add_mem
  refine ⟨fun x => su.forall.2 fun y c k => ?_, su.forall.2 fun z c => ?_⟩
  · obtain ⟨w, e, -⟩ := ker (S.α x - S.δ y) (by simp [δα, c, δδ]) (by simp [βα, βδ, k])
    exact ⟨S.ε (w + y), by simp [← εδ, e, εα]⟩
  · obtain ⟨w, e, k⟩ := ker (S.δ z) (δδ z) (by rwa [βδ])
    obtain ⟨x, y, u⟩ := α_surj (z - w) (by simp [e])
    have u := eq_sub_of_add_eq u.symm
    exact ⟨x, -S.β y, by rw [← εα (d x), ← δα, u]; simp [e, δδ], by simp [← βα, u, k, βδ, sub_eq_add_neg]⟩

end Fibration.Data

namespace Sys
variable {Φ : Sys R Γ I A} {Ψ : Sys R Γ' J B} {π π' : I → J} {g : ℕ} {c c' : List I → A → B}

theorem IsCocycle.qis {q : Γ →* Γ'} (h : Φ.IsCocycle Ψ q π g c) (v : Φ.Valid) (w : Ψ.Valid) (hq : Surjective q) (hπ : Surjective π)
    (fac : ∀ s t : List I, s.map π = t.map π → Φ.sub s = Φ.sub t ∧ Φ.null s = Φ.null t)
    (tr : ∀ s, s ≠ [] → ((Φ.res q.ker.subtype).const (Φ.sub s) (Φ.null s)).IsTrace g
      (fun t a => if t.length = g + 1 then (Ψ.null (s.map π)).mkQ (c t a) else 0) ((Ψ.sub (s.map π)).map (Ψ.null (s.map π)).mkQ)) :
    IsQuasiIsomorphism (Φ.cap Ψ π g c) := Fibration.Data.qis ⟨Φ, Ψ, q, π, g, c, h, v, w, hq, hπ, fac, tr⟩

end ArtinAllFields.Ch.Sys
