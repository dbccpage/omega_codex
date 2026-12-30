import Gln.ArtinConjecture.AllFields.Chains.Basic
import Gln.ArtinConjecture.AllFields.Chains.AcyclicModels
noncomputable section
namespace ArtinAllFields.Ch.KunnethModels
open ArtinSoluble.Z.K Shuffle Models
open FreeAbelianGroup (of)
variable {R Γ Γ' I J A B M N X Y Z : Type} [CommRing R] [Group Γ] [Group Γ'] [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B]
  [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]

structure ProductModel₂ (I J X : Type) extends Model (I × J) X where
  p : X → List I
  q : X → List J
  hd : X → I × J
  map : (I → I) → (J → J) → X → X
  hd_mem : ∀ x, (hd x).1 ∈ p x ∧ (hd x).2 ∈ q x
  head_map₂ : ∀ f g x, hd (map f g x) = Prod.map f g (hd x)
  bd_in : ∀ s t x, p x ⊆ s ∧ q x ⊆ t → bd x ∈ sp fun y => p y ⊆ s ∧ q y ⊆ t
  cone_in : ∀ (s : List I) (t : List J) (v : I × J), v.1 ∈ s → v.2 ∈ t → ∀ x, p x ⊆ s ∧ q x ⊆ t → cone v x ∈ sp fun y => p y ⊆ s ∧ q y ⊆ t
  bd_nat : ∀ f g, Natural (map f g) (map f g) bd bd
  cone_nat : ∀ f g v, Natural (map f g) (map f g) (cone v) (cone (Prod.map f g v))

structure Formula (S : ProductModel₂ I J X) (U : ProductModel₂ I J Y) (T : X → Fr Y) : Prop where
  into : ∀ s t x, S.p x ⊆ s ∧ S.q x ⊆ t → T x ∈ sp fun y => U.p y ⊆ s ∧ U.q y ⊆ t
  nat : ∀ f g, Natural (S.map f g) (U.map f g) T T

structure Chain (S : ProductModel₂ I J X) (U : ProductModel₂ I J Y) (T : X → Fr Y) : Prop extends Formula S U T where
  rk : ∀ x, T x ∈ sp fun y => U.rk y = S.rk x
  bd : ∀ x, ev U.bd (T x) = ev T (S.bd x)
  ε : ∀ x, ev U.ε (T x) = S.ε x

variable (Φ : Sys R Γ I A) (Ψ : Sys R Γ' J B) (S : ProductModel₂ I J X)

structure IsBi (β : X → A → B → M) : Prop where
  left : ∀ x, ∀ b ∈ Ψ.sub (S.q x), LinOn (Φ.sub (S.p x)) (β x · b)
  right : ∀ x, ∀ a ∈ Φ.sub (S.p x), LinOn (Ψ.sub (S.q x)) (β x a)
  null : ∀ x, ∀ a ∈ Φ.sub (S.p x), ∀ b ∈ Ψ.sub (S.q x), a ∈ Φ.null (S.p x) ∨ b ∈ Ψ.null (S.q x) → β x a b = 0
  inv : ∀ γ γ' x, ∀ a ∈ Φ.sub (S.p x), ∀ b ∈ Ψ.sub (S.q x), β (S.map (Φ.act γ) (Ψ.act γ') x) (Φ.ρ γ a) (Ψ.ρ γ' b) = β x a b

structure Univ [DifferentialGrading M] (g : X → A → B → M) : Prop where
  bi : IsBi Φ Ψ S g
  isDG : IsDifferentialGraded R M
  ex : ∀ (N : Type) [AddCommGroup N] [Module R N] (β : X → A → B → N), IsBi Φ Ψ S β →
    ∃ f : M →ₗ[R] N, ∀ x, ∀ a ∈ Φ.sub (S.p x), ∀ b ∈ Ψ.sub (S.q x), f (g x a b) = β x a b
  mem : ∀ x a b, g x a b ∈ DifferentialGrading.X (S.rk x)
  le : ∀ (n : ℤ) (P : AddSubgroup M), (∀ x, S.rk x = n → ∀ a ∈ Φ.sub (S.p x), ∀ b ∈ Ψ.sub (S.q x), g x a b ∈ P) → DifferentialGrading.X n ≤ P
  d_gen : ∀ x, ∀ a ∈ Φ.sub (S.p x), ∀ b ∈ Ψ.sub (S.q x), d (g x a b) = ev (g · a b) (S.bd x)

def Given (g : X → A → B → M) (k : Y → A → B → N) (f : M → N) (T : X → Fr Y) : Prop :=
  ∀ x, ∀ a ∈ Φ.sub (S.p x), ∀ b ∈ Ψ.sub (S.q x), f (g x a b) = ev (k · a b) (T x)

variable {Φ Ψ S} {U : ProductModel₂ I J Y} {T : X → Fr Y} {g : X → A → B → M} {k : Y → A → B → N}

theorem ProductModel₂.formula (S : ProductModel₂ I J X) : Formula S S S.bd := ⟨S.bd_in, S.bd_nat⟩

theorem Chain.comp {W : ProductModel₂ I J Z} {T'} (h' : Chain U W T') (h : Chain S U T) : Chain S W fun x => ev T' (T x) where
  into s t x m := ev_mem (h.into s t x m) (h'.into s t)
  nat f g x := by simp only [← h.nat f g x, map_ev, h'.nat f g _, ev_of]
  rk x := ev_mem (h.rk x) fun y e => by rw [← e]; exact h'.rk y
  bd x := by rw [map_ev, funext h'.bd, ← map_ev (ev T'), h.bd, map_ev]
  ε x := by rw [map_ev, funext h'.ε, h.ε]

section
variable (v : Φ.Valid) (w : Ψ.Valid)
include v w

theorem Formula.congr (h : Formula S U T) {x} {c c' : Y → M}
    (e : ∀ y, Φ.sub (S.p x) ≤ Φ.sub (U.p y) → Ψ.sub (S.q x) ≤ Ψ.sub (U.q y) →
      Φ.null (S.p x) ≤ Φ.null (U.p y) ∧ Ψ.null (S.q x) ≤ Ψ.null (U.q y) → c y = c' y) : ev c (T x) = ev c' (T x) :=
  ev_congr (h.into _ _ x ⟨List.Subset.refl _, List.Subset.refl _⟩) fun y m =>
    have a := List.ne_nil_of_mem (U.hd_mem y).1
    have b := List.ne_nil_of_mem (U.hd_mem y).2
    e y (v.sub_anti a m.1) (w.sub_anti b m.2) ⟨v.null_anti a m.1, w.null_anti b m.2⟩

theorem Formula.isBi (h : Formula S U T) (hk : IsBi Φ Ψ U k) : IsBi Φ Ψ S fun x a b => ev (k · a b) (T x) := by
  have sm (r : R) (c : Y → N) (z) : ev (fun y => r • c y) z = r • ev c z := (map_ev (DistribSMul.toAddMonoidHom N r) c z).symm
  refine ⟨fun x b hb => ⟨fun a ha c hc => ?_, fun r a ha => ?_⟩, fun x a ha => ⟨fun b hb c hc => ?_, fun r b hb => ?_⟩,
    fun x a ha b hb n => ?_, fun γ γ' x a ha b hb => ?_⟩
  · exact (h.congr v w fun y p q _ => (hk.left y b (q hb)).add a (p ha) c (p hc)).trans (ev_add _ _ _)
  · exact (h.congr v w fun y p q _ => (hk.left y b (q hb)).smul r a (p ha)).trans (sm _ _ _)
  · exact (h.congr v w fun y p q _ => (hk.right y a (p ha)).add b (q hb) c (q hc)).trans (ev_add _ _ _)
  · exact (h.congr v w fun y p q _ => (hk.right y a (p ha)).smul r b (q hb)).trans (sm _ _ _)
  · exact (h.congr v w fun y p q l => hk.null y a (p ha) b (q hb) (n.imp (l.1 ·) (l.2 ·))).trans (ev_zero _)
  · simp only [← h.nat _ _ x, map_ev, ev_of]
    exact h.congr v w fun y p q _ => hk.inv γ γ' y a (p ha) b (q hb)

theorem Formula.given (h : Formula S U T) {F : Type} [FunLike F N M] [AddMonoidHomClass F N M] (f : F) {g : Z → A → B → M} {T'}
    (hf : Given Φ Ψ U k g f T') {x a b} (ha : a ∈ Φ.sub (S.p x)) (hb : b ∈ Ψ.sub (S.q x)) :
    f (ev (k · a b) (T x)) = ev (g · a b) (ev T' (T x)) := by
  rw [map_ev, map_ev]
  exact h.congr v w fun y p q _ => hf y a (p ha) b (q hb)

variable [DifferentialGrading M] [DifferentialGrading N]

omit v w in
theorem Univ.ext (u : Univ Φ Ψ S g) (f f' : M →+ N) (h : ∀ x, ∀ a ∈ Φ.sub (S.p x), ∀ b ∈ Ψ.sub (S.q x), f (g x a b) = f' (g x a b)) (m) :
    f m = f' m := by
  obtain ⟨z, rfl⟩ := u.isDG.internal.2 m
  induction z using DirectSum.induction_on with
  | zero => simp
  | add x y a b => simp [a, b]
  | of n x => rw [DirectSum.coeAddMonoidHom_of]; exact u.le n (f.eqLocus f') (fun x _ => h x) x.2

theorem Formula.exists (h : Formula S U T) (u : Univ Φ Ψ S g) (u' : Univ Φ Ψ U k) (e : ℕ) (rk : ∀ x, T x ∈ sp fun y => U.rk y = S.rk x + e) :
    ∃ f : M →ₗ[R] N, Given Φ Ψ S g k f T ∧ Deg e f := by
  obtain ⟨f, hf⟩ := u.ex _ _ (h.isBi v w u'.bi)
  refine ⟨f, hf, fun n _ m => u.le n ((DifferentialGrading.X (n + e)).comap f.toAddMonoidHom) (fun x l a ha b hb => ?_) m⟩
  change f _ ∈ DifferentialGrading.X (n + e)
  rw [hf x a ha b hb]
  exact ev_mem (rk x) fun y r => by simpa [r, l] using u'.mem y a b

theorem Chain.exists (h : Chain S U T) (u : Univ Φ Ψ S g) (u' : Univ Φ Ψ U k) : ∃ f : M →ₗ[R] N, Given Φ Ψ S g k f T ∧ IsHom 0 f := by
  obtain ⟨f, hf, deg⟩ := h.toFormula.exists v w u u' 0 h.rk
  refine ⟨f, hf, deg, u.ext (d.comp f.toAddMonoidHom) (f.toAddMonoidHom.comp d) fun x a ha b hb => ?_⟩
  change d (f _) = f (d _)
  rw [hf x a ha b hb, u.d_gen x a ha b hb, h.given v w d u'.d_gen ha hb, S.formula.given v w f hf ha hb, h.bd]

theorem Chain.htpy {T} (h : Chain S S T) (u : Univ Φ Ψ S g) (f : M →ₗ[R] M) (hf : Given Φ Ψ S g g f T) : Htpy R 0 f id := by
  have F : Formula S S (hh S.toModel S.toModel S.hd fun x => T x - of x) :=
    ⟨fun s t => hh_mem _ (S.bd_in s t) (fun x m => S.cone_in s t _ (m.1 (S.hd_mem x).1) (m.2 (S.hd_mem x).2))
      fun x m => sub_mem (h.into s t x m) (of_mem m),
    fun f g => natural_hh _ _ (S.bd_nat f g) (fun x => by rw [S.head_map₂]; apply S.cone_nat) fun x => by simp [h.nat f g x]⟩
  obtain ⟨H, hH, deg⟩ := F.exists v w u u 1 (hh_mem_sp_rk_succ _ fun x => sub_mem (h.rk x) (of_mem rfl))
  refine ⟨H, deg, u.ext (f.toAddMonoidHom - .id M) (d.comp H.toAddMonoidHom + H.toAddMonoidHom.comp d) fun x a ha b hb => ?_⟩
  change f _ - g x a b = d (H _) + H (d _)
  rw [hf x a ha b hb, hH x a ha b hb, u.d_gen x a ha b hb, F.given v w d u.d_gen ha hb, S.formula.given v w H hH ha hb,
    boundary_coneHomotopy _ (by simp [h.bd, ev_sub]) (by simp [h.ε])]
  simp

theorem Chain.isEquiv {T'} (h : Chain S U T) (h' : Chain U S T') (u : Univ Φ Ψ S g) (u' : Univ Φ Ψ U k) :
    ∃ f : M →ₗ[R] N, IsEquiv R 0 f ∧ Given Φ Ψ S g k f T := by
  obtain ⟨f, hf, a⟩ := h.exists v w u u'
  obtain ⟨f', hf', b⟩ := h'.exists v w u' u
  refine ⟨f, ⟨a, f', b, (h'.comp h).htpy v w u (f' ∘ₗ f) fun x a ha b hb => ?_, (h.comp h').htpy v w u' (f ∘ₗ f') fun x a ha b hb => ?_⟩, hf⟩
  · rw [LinearMap.comp_apply, hf x a ha b hb, h.given v w f' hf' ha hb]
  · rw [LinearMap.comp_apply, hf' x a ha b hb, h'.given v w f hf ha hb]

end

variable (I J)

@[simps p q map] def diag : ProductModel₂ I J (NonemptySimplex (I × J)) where
  toModel := simplex _
  p x := x.l.map Prod.fst
  q x := x.l.map Prod.snd
  hd x := x.hd
  map f g := NonemptySimplex.map (Prod.map f g)
  hd_mem x := by simp [NonemptySimplex.l]
  head_map₂ _ _ _ := rfl
  bd_in s t x m := cob_mem fun r u _ => b₁_mem (by
    rintro y rfl
    exact m.imp (List.Subset.trans (List.map_subset _ u)) (List.Subset.trans (List.map_subset _ u)))
  cone_in s t v a b x m := of_mem ⟨List.cons_subset.2 ⟨a, m.1⟩, List.cons_subset.2 ⟨b, m.2⟩⟩
  bd_nat _ _ := simplex_bd _
  cone_nat _ _ := simplex_cone _

@[simps p q map] def pair : ProductModel₂ I J (NonemptySimplex I × NonemptySimplex J) where
  toModel := square I J
  p x := x.1.l
  q x := x.2.l
  hd x := (x.1.hd, x.2.hd)
  map f g := Prod.map (NonemptySimplex.map f) (NonemptySimplex.map g)
  hd_mem x := by simp [NonemptySimplex.l]
  head_map₂ _ _ _ := rfl
  bd_in _ _ _ m := sub_mem (cob_mem fun _ u _ => b₂_in (List.Subset.trans u m.1) m.2)
    (zsmul_mem (cob_mem fun _ u _ => b₂_in m.1 (List.Subset.trans u m.2)) _)
  cone_in _ _ _ := square_in
  bd_nat := square_bd
  cone_nat := square_cone

@[simp] theorem diag_toModel : (diag I J).toModel = simplex _ := rfl
@[simp] theorem pair_toModel : (pair I J).toModel = square I J := rfl

theorem chain_eilenbergZilber : Chain (pair I J) (diag I J) fun x => ez b₁ x.1.l x.2.l where
  into s t x m := ez_mem_of_forall_mem fun r _ _ a b => b₁_mem (by rintro y rfl; exact ⟨fun i h => m.1 ((a i).1 h), fun i h => m.2 ((b i).1 h)⟩)
  nat f g x := by simp [map_eilenbergZilber₂, b₁_map, ez_list_map_map]
  rk x := ez_mem_of_forall_mem fun r _ l _ _ => b₁_mem (by rintro y rfl; simp [NonemptySimplex.len, simplex, square] at l ⊢; omega)
  bd x := by
    simp only [diag_toModel, pair_toModel, map_eilenbergZilber₂, bd_b₁, square, map_cob₂, ev_b₂ (ez (b₁ (I := I × J))) (by simp) (by simp)]
    rw [ez_cob_eq_cob_sub_sign_smul_cob]
    simp [cob₂, b₁]
  ε x := by
    have k (s : List I) (t : List J) : ez (fun r => e0 r) s t = 0 := by simpa using ez_e0_smul_eq_zero (s := s) (t := t) (1 : ℤ)
    simp only [diag_toModel, map_eilenbergZilber₂, ε_b₁]
    simp [square, NonemptySimplex.l, eilenbergZilber_cons_cons₂, k]

theorem chain_alexanderWhitney : Chain (diag I J) (pair I J) fun x => AlexanderWhitney (fun t u => b₂ (t.map Prod.fst) (u.map Prod.snd)) x.l where
  into s t x m := AW_mem_addSubgroup fun _ a _ b _ _ => b₂_in (List.Subset.trans (List.map_subset _ a) m.1) (List.Subset.trans (List.map_subset _ b) m.2)
  nat f g x := by simp [map_alexanderWhitney₂, b₂_map, AW_list_map, Function.comp_def]
  rk x := AW_mem_addSubgroup fun t _ u _ _ l => by
    simpa [simplex] using b₂_rk (s := t.map Prod.fst) (t := u.map Prod.snd) (n := x.tl.length + 1) (by simpa [NonemptySimplex.len] using l)
  bd x := by
    have := AW_cob_eq_cob_AW_add_sub (fun t u => b₂ (t.map Prod.fst) (u.map Prod.snd)) x.l
    simpa [map_alexanderWhitney₂, bd_b₂, simplex, map_cob, ev_b₁, AlexanderWhitney, cob₂, cob_map] using this
  ε x := by
    have k : AlexanderWhitney (fun t u => e0 t * e1 u) x.tl = 0 := AW_mem_addSubgroup (S := ⊥) fun t => by cases t <;> simp
    simp only [pair_toModel, map_alexanderWhitney₂, ε_b₂, e1_map]
    simp [simplex, NonemptySimplex.l, AlexanderWhitney, k]

end ArtinAllFields.Ch.KunnethModels
