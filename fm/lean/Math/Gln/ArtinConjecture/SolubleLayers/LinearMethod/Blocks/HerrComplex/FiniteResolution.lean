import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Blocks.TateSen.BanachModules
open Filter Topology ContinuousLinearMap
noncomputable section
namespace ArtinSoluble.L.Blk.HerrComplex
open Tate
variable {R A B C X : Type} [NormedCommRing R] [NormedAddCommGroup A] [Module R A] [IsBoundedSMul R A]
  [NormedAddCommGroup B] [Module R B] [IsBoundedSMul R B] [NormedAddCommGroup C] [Module R C] [IsBoundedSMul R C]
  [NormedAddCommGroup X] [Module R X] [IsBoundedSMul R X] {a b c : ℕ}

def ExactC (f : A →L[R] B) (g : B →L[R] C) : Prop := ∀ (X : Type) [NormedAddCommGroup X] [Module R X] [IsBoundedSMul R X] (T : X →L[R] B),
  g ∘L T ∈ cpt R X C → ∃ h : X →L[R] A, T - f ∘L h ∈ cpt R X B

theorem fin_cpt (u : (Fin a → R) →L[R] B) (l : A →L[R] Fin a → R) : u ∘L l ∈ cpt R A B :=
  cpt_congr (finRk_le_cpt (comp_finRk u (sum_mem (t := .univ) fun (i : Fin a) _ =>
    AddSubgroup.subset_closure ⟨proj i ∘L l, Pi.single i 1, rfl⟩))) fun x => congrArg u (by ext; simp [Pi.single_apply])

theorem exists_of_finRk {f : A →L[R] B} (h : f ∈ finRk R A B) : ∃ (k : ℕ) (u : (Fin k → R) →L[R] B) (l : A →L[R] Fin k → R), u ∘L l = f := by
  obtain ⟨k, l, w, e⟩ : ∃ (k : ℕ) (l : Fin k → A →L[R] R) (w : Fin k → B), ∀ x, ∑ i, l i x • w i = f x := by
    induction h using AddSubgroup.closure_induction with
    | mem f h => obtain ⟨l, w, rfl⟩ := h; exact ⟨1, fun _ => l, fun _ => w, by simp⟩
    | zero => exact ⟨0, 0, 0, by simp⟩
    | neg _ _ h => obtain ⟨k, l, w, e⟩ := h; exact ⟨k, l, -w, by simp [e]⟩
    | add _ _ _ _ h h' =>
      obtain ⟨k, l, w, e⟩ := h; obtain ⟨k', l', w', e'⟩ := h'
      exact ⟨_, Fin.append l l', Fin.append w w', by simp [Fin.sum_univ_add, e, e']⟩
  exact ⟨k, ∑ i, (proj (R := R) (φ := fun _ => R) i).smulRight (w i), pi l, by ext; simp [e]⟩

structure Res (f : A →L[R] B) (g : B →L[R] C) (a b c : ℕ) where
  u₀ : (Fin a → R) →L[R] A × (Fin b → R)
  u₁ : (Fin b → R) →L[R] B × (Fin c → R)
  u₂ : (Fin c → R) →L[R] C
  l : A × (Fin b → R) →L[R] Fin a → R
  c₀ : (f.prod 0).coprod u₁ ∘L u₀ = 0
  c₁ : g.coprod u₂ ∘L u₁ = 0
  s₀ : ∃ s : B × (Fin c → R) →L[R] _, u₀ ∘L l + s ∘L (f.prod 0).coprod u₁ = .id _ _
  s₁ : ∃ (h : B × (Fin c → R) →L[R] A × (Fin b → R)) (s : C →L[R] _), (f.prod 0).coprod u₁ ∘L h + s ∘L g.coprod u₂ = .id _ _
  s₂ : ∃ t : C →L[R] B × (Fin c → R), g.coprod u₂ ∘L t = .id _ _

section
variable [IsTate R] {f : A →L[R] B} {g : B →L[R] C}

theorem ExactC.cone (h : ExactC f g) (u : (Fin c → R) →L[R] C) : ExactC (f.prod 0) (g.coprod u) := fun X _ _ _ T k =>
  (h X (fst _ _ _ ∘L T) (cpt_congr (sub_mem k (fin_cpt u (snd _ _ _ ∘L T))) (by simp))).imp fun h e =>
    cpt_congr (add_mem (comp_cpt (inl R B (Fin c → R)) e) (fin_cpt (inr _ _ _) (snd _ _ _ ∘L T))) fun x => by ext <;> simp

theorem ExactC.prod (h : ExactC f g) : ExactC f (g.prod (0 : B →L[R] X)) := fun Y _ _ _ T k => h Y T (comp_cpt (fst R C X) k)

theorem ExactC.step [CompleteSpace B] (h : ExactC f g) (z : ∀ x, g (f x) = 0) (s : C →L[R] B) (e : ∀ x, g (s (g x)) = g x) :
    ∃ (k : ℕ) (u : (Fin k → R) →L[R] B) (t : B →L[R] A × (Fin k → R)), g ∘L u = 0 ∧ f.coprod u ∘L t + s ∘L g = .id _ _ ∧
      ∀ x, f.coprod u (t (f.coprod u x)) = f.coprod u x := by
  obtain ⟨π, hπ⟩ : ∃ π : B →L[R] B, ∀ x, π x = x - s (g x) := ⟨.id _ _ - s ∘L g, fun _ => rfl⟩
  have gπ (x) : g (π x) = 0 := by simp [hπ, e]
  obtain ⟨h, k⟩ := h B π (cpt_congr (zero_mem _) fun x => (gπ x).symm)
  obtain ⟨_, F, b⟩ := k _ one_half_pos
  obtain ⟨k, u, l, rfl⟩ := exists_of_finRk F
  obtain ⟨G, hG, -⟩ := neumann (.id _ _ - (π - f ∘L h - u ∘L l)) one_half_lt_one fun x =>
    le_trans (by rw [sub_apply, id_apply, sub_sub_cancel_left, norm_neg]; rfl) (b x)
  have key (x) : f.coprod (π ∘L u) ((h.prod l ∘L G) x) = π x := by
    refine Eq.trans ?_ (congrArg π (hG x))
    simp [hπ (π _), hπ (f _), gπ, z]; abel
  refine ⟨k, π ∘L u, h.prod l ∘L G, ext fun _ => gπ _, ext fun x => eq_sub_iff_add_eq.1 ((key x).trans (hπ x)), fun x => ?_⟩
  rw [key, hπ]; simp [gπ, z]

theorem exists_res [CompleteSpace R] [CompleteSpace A] [CompleteSpace B] [CompleteSpace C] (z : ∀ x, g (f x) = 0)
    (h₀ : ExactC (0 : A →L[R] A) f) (h₁ : ExactC f g) (h₂ : ExactC g (0 : C →L[R] C)) : ∃ a b c, Nonempty (Res f g a b c) := by
  obtain ⟨c, u₂, t₂, -, s₂, e₂⟩ := h₂.step (fun _ => rfl) 0 fun _ => rfl
  obtain ⟨b, u₁, t₁, c₁, s₁, e₁⟩ := (h₁.cone u₂).step (by simp [z]) t₂ e₂
  obtain ⟨a, u₀, t₀, c₀, s₀, -⟩ := (h₀.prod.cone u₁).step (by simp) t₁ e₁
  exact ⟨a, b, c, ⟨u₀, u₁, u₂, snd _ _ _ ∘L t₀, c₀, c₁, ⟨t₁, Eq.trans (ext fun x => by simp) s₀⟩, ⟨_, _, s₁⟩, t₂, by simpa using s₂⟩⟩

variable (R X A) in
abbrev Q : Type := (X →L[R] A) ⧸ cpt R X A

variable (X) in
def qm : (A →L[R] B) →+ Q R A X →+ Q R B X :=
  .mk' (fun f => QuotientAddGroup.map _ _ (.mk' f.comp (comp_add f)) fun _ h => comp_cpt f h) fun _ _ => by ext; rfl

theorem quotientMap_comp_apply (g : B →L[R] C) (f : A →L[R] B) (x) : qm X (g ∘L f) x = qm X g (qm X f x) := QuotientAddGroup.induction_on x fun _ => rfl
theorem qm_id_apply (x) : qm X (.id R A) x = x := QuotientAddGroup.induction_on x fun _ => rfl
theorem qm_eq_zero_of_mem_cpt (h : f ∈ cpt R A B) (x) : qm X f x = 0 := QuotientAddGroup.induction_on x fun T => (QuotientAddGroup.eq_zero_iff _).2 (cpt_comp h T)
end

section
variable {A' B' A'' B'' : Type} [NormedAddCommGroup A'] [Module R A'] [IsBoundedSMul R A'] [NormedAddCommGroup B'] [Module R B'] [IsBoundedSMul R B']
  [NormedAddCommGroup A''] [Module R A''] [IsBoundedSMul R A''] [NormedAddCommGroup B''] [Module R B''] [IsBoundedSMul R B'']

variable (R A B) in
structure Sq where
  α : A →L[R] A
  β : B →L[R] B
  φ : A →L[R] B
  comm : β ∘L φ = φ ∘L α

def Sq.d₀ (S : Sq R A B) : A →L[R] A × B := S.α.prod S.φ
def Sq.d₁ (S : Sq R A B) : A × B →L[R] B := S.β ∘L snd _ _ _ - S.φ ∘L fst _ _ _
theorem Sq.d₀_apply (S : Sq R A B) (x) : S.d₀ x = (S.α x, S.φ x) := rfl
theorem Sq.d₁_apply (S : Sq R A B) (x) : S.d₁ x = S.β x.2 - S.φ x.1 := rfl
theorem Sq.d_d (S : Sq R A B) (x) : S.d₁ (S.d₀ x) = 0 := sub_eq_zero.2 congr($S.comm x)

structure Sq.SquareEquivalence (S : Sq R A B) (S' : Sq R A' B') (r : A →L[R] A') (t : B →L[R] B') : Prop where
  α : S'.α ∘L r = r ∘L S.α
  β : S'.β ∘L t = t ∘L S.β
  φ : S'.φ ∘L r = t ∘L S.φ
  inj : Function.Injective r
  sur : ∃ (u : B' →L[R] A') (v : B' →L[R] B), S'.φ ∘L u + t ∘L v = .id _ _
  mid : ∀ (u : A' × B →L[R] A') (v : A' × B →L[R] B), (∀ x, S'.φ (u x) = t (v x)) → ∃ w : A' × B →L[R] A, ∀ x, r (w x) = u x ∧ S.φ (w x) = v x

variable {S : Sq R A B} {S' : Sq R A' B'} {S'' : Sq R A'' B''} {r : A →L[R] A'} {t : B →L[R] B'} {r' : A' →L[R] A''} {t' : B' →L[R] B''}

theorem Sq.SquareEquivalence.split (h : S.SquareEquivalence S' r t) : ∃ (u : B' →L[R] A') (v : B' →L[R] B) (i : A' →L[R] A) (j : B →L[R] A),
    i ∘L r + j ∘L S.φ = .id _ _ ∧ r ∘L i = .id _ _ - u ∘L S'.φ ∧ r ∘L j = u ∘L t ∧ S.φ ∘L i = v ∘L S'.φ ∧ S.φ ∘L j = .id _ _ - v ∘L t := by
  obtain ⟨u, v, e⟩ := h.sur
  have e (x) : S'.φ (u x) = x - t (v x) := eq_sub_of_add_eq congr($e x)
  have c (x) : S'.φ (r x) = t (S.φ x) := congr($h.φ x)
  obtain ⟨w, k⟩ := h.mid ((.id _ _ - u ∘L S'.φ : A' →L[R] A').coprod (u ∘L t)) ((v ∘L S'.φ).coprod (.id _ _ - v ∘L t)) (by simp [e])
  refine ⟨u, v, w ∘L inl _ _ _, w ∘L inr _ _ _, ext fun x => h.inj ?_, ?_, ?_, ?_, ?_⟩ <;> simp [ContinuousLinearMap.ext_iff, k, c]

theorem Sq.SquareEquivalence.surjective (h : S.SquareEquivalence S' r t) (k : Function.Surjective S'.d₁) : Function.Surjective S.d₁ := fun x => by
  obtain ⟨⟨a, b⟩, e⟩ := k (t x)
  obtain ⟨a', b', rfl⟩ : ∃ a' b', S'.φ a' + t b' = b := h.sur.elim fun u ⟨v, e⟩ => ⟨u b, v b, congr($e b)⟩
  obtain ⟨u, v, i, j, -, -, -, e1, e2⟩ := h.split
  have c := h.β; have c' := S'.comm
  simp only [ContinuousLinearMap.ext_iff, comp_apply] at e1 e2 c c'
  refine ⟨(i (a - S'.α a') + j (S.β b' - x), b'), ?_⟩
  simp [d₁_apply, e1, e2, ← e, c, c']; abel

def Kills (α : A →L[R] A) (α' : A' →L[R] A') (r : A →L[R] A') : Prop :=
  (∃ h : A →L[R] A', ∃ k ∈ cpt R A A', α' ∘L h + k = r) ∧ ∃ h : A →L[R] A', ∃ k ∈ cpt R A A', h ∘L α + k = r

variable [IsTate R]

theorem quotientMap_congr {f g : A →L[R] B} (h : f = g) (x) : qm X f x = qm X g x := h ▸ rfl

theorem qm_comp_eq_of_comm_square {f : A →L[R] B} {g : B →L[R] C} {f' : A →L[R] B'} {g' : B' →L[R] C} (h : g ∘L f = g' ∘L f') (x) :
    qm X g (qm X f x) = qm X g' (qm X f' x) := by rw [← quotientMap_comp_apply, h, quotientMap_comp_apply]

theorem Kills.zero {α α'} (h : Kills α α' r) {x} (e : qm X α x = 0) : qm X r x = 0 := by
  obtain ⟨-, h, k, c, rfl⟩ := h; simp [quotientMap_comp_apply, e, qm_eq_zero_of_mem_cpt c]

theorem Kills.one {α α'} (h : Kills α α' r) (x) : ∃ y, qm X α' y = qm X r x := by
  obtain ⟨⟨h, k, c, rfl⟩, -⟩ := h; simp [quotientMap_comp_apply, qm_eq_zero_of_mem_cpt c]

theorem Sq.SquareEquivalence.eq_of_quotientMap_eq (h : S.SquareEquivalence S' r t) {x y} (a : qm X r x = qm X r y) (b : qm X S.φ x = qm X S.φ y) : x = y := by
  obtain ⟨u, v, i, j, e, -⟩ := h.split
  rw [← qm_id_apply x, ← qm_id_apply y, ← e]; simp [quotientMap_comp_apply, a, b]

theorem Sq.SquareEquivalence.exists_quot_eq_of_square (h : S.SquareEquivalence S' r t) {x y} (e : qm X S'.φ x = qm X t y) : ∃ z, qm X r z = x ∧ qm X S.φ z = y := by
  obtain ⟨u, v, i, j, -, e1, e2, e3, e4⟩ := h.split
  use qm X i x + qm X j y
  simp only [_root_.map_add, ← quotientMap_comp_apply, e1, e2, e3, e4]
  simp [quotientMap_comp_apply, qm_id_apply, e]

theorem Sq.SquareEquivalence.lift (h : S.SquareEquivalence S' r t) {x y} (e : qm X S.β y = qm X S.φ x) (k : ∃ z, qm X S'.α z = qm X r x ∧ qm X S'.φ z = qm X t y) :
    ∃ z, qm X S.α z = x ∧ qm X S.φ z = y := by
  obtain ⟨z, a, b⟩ := k
  obtain ⟨z, rfl, rfl⟩ := h.exists_quot_eq_of_square b
  exact ⟨z, h.eq_of_quotientMap_eq (by rw [← a, qm_comp_eq_of_comm_square h.α]) (by rw [← e, qm_comp_eq_of_comm_square S.comm]), rfl⟩

theorem Sq.exists_res [CompleteSpace R] [CompleteSpace A] [CompleteSpace B] (h : S.SquareEquivalence S' r t) (h' : S'.SquareEquivalence S'' r' t')
    (kr : Kills S.α S'.α r) (kt : Kills S.β S'.β t) (kt' : Kills S'.β S''.β t') : ∃ a b c, Nonempty (Res S.d₀ S.d₁ a b c) := by
  refine HerrComplex.exists_res S.d_d (fun X _ _ _ T c => ⟨0, ?_⟩) (fun X _ _ _ T c => ?_) fun X _ _ _ T _ => ?_
  · rw [zero_comp, sub_zero, ← QuotientAddGroup.eq_zero_iff]
    apply h.eq_of_quotientMap_eq <;> rw [_root_.map_zero]
    exacts [kr.zero ((QuotientAddGroup.eq_zero_iff _).2 (comp_cpt (fst R A B) c)), (QuotientAddGroup.eq_zero_iff _).2 (comp_cpt (snd R A B) c)]
  · have key (x y) (e : qm X S.β y = qm X S.φ x) : ∃ z, qm X S.α z = x ∧ qm X S.φ z = y := by
      have e' : qm X S'.β (qm X t y) = qm X S'.φ (qm X r x) := by rw [qm_comp_eq_of_comm_square h.β, qm_comp_eq_of_comm_square h.φ, e]
      obtain ⟨z, hz⟩ := kr.one x
      refine h.lift e (h'.lift e' ⟨qm X r' z, by rw [qm_comp_eq_of_comm_square h'.α, hz], ?_⟩)
      rw [qm_comp_eq_of_comm_square h'.φ, ← sub_eq_zero, ← _root_.map_sub]
      exact kt'.zero (by rw [_root_.map_sub, e', qm_comp_eq_of_comm_square S'.comm, hz, sub_self])
    obtain ⟨z, a, b⟩ := key (QuotientAddGroup.mk (fst R A B ∘L T)) (QuotientAddGroup.mk (snd R A B ∘L T)) (QuotientAddGroup.eq_iff_sub_mem.2 c)
    obtain ⟨z, rfl⟩ := QuotientAddGroup.mk_surjective z
    have a : fst R A B ∘L T - S.α ∘L z ∈ cpt R X A := QuotientAddGroup.eq_iff_sub_mem.1 a.symm
    have b : snd R A B ∘L T - S.φ ∘L z ∈ cpt R X B := QuotientAddGroup.eq_iff_sub_mem.1 b.symm
    exact ⟨z, cpt_congr (add_mem (comp_cpt (inl R A B) a) (comp_cpt (inr R A B) b)) fun x => by ext <;> simp [d₀]⟩
  · obtain ⟨y, e⟩ := kt.one (QuotientAddGroup.mk T)
    obtain ⟨a, b, rfl⟩ : ∃ a b, qm X S'.φ a + qm X t b = y := h.sur.elim fun u ⟨v, e⟩ => ⟨qm X u y, qm X v y, by simpa [quotientMap_comp_apply, qm_id_apply] using quotientMap_congr e y⟩
    rw [_root_.map_add, qm_comp_eq_of_comm_square S'.comm, qm_comp_eq_of_comm_square h.β, ← eq_sub_iff_add_eq, ← _root_.map_sub] at e
    obtain ⟨z, -, k⟩ := h.exists_quot_eq_of_square e
    obtain ⟨z, rfl⟩ := QuotientAddGroup.mk_surjective z
    obtain ⟨b, rfl⟩ := QuotientAddGroup.mk_surjective b
    have k : T - S.β ∘L b - S.φ ∘L z ∈ cpt R X B := QuotientAddGroup.eq_iff_sub_mem.1 k.symm
    exact ⟨(-z).prod b, cpt_congr k (by simp [d₁, sub_sub])⟩
end

variable {S A' B' C' : Type} [NormedCommRing S] {σ : R →+* S} [NormedAddCommGroup A'] [Module S A'] [NormedAddCommGroup B'] [Module S B']
  [NormedAddCommGroup C'] [Module S C'] {i : A →SL[σ] A'} {j : B →SL[σ] B'} {k : C →SL[σ] C'}

structure IsBC (i : A →SL[σ] A') : Prop where
  ex : ∀ {W : Type} [NormedAddCommGroup W] [Module S W] [IsBoundedSMul S W] [IsUltrametricDist W] [CompleteSpace W] (T : A →SL[σ] W),
    ∃ T' : A' →L[S] W, ∀ x, T' (i x) = T x
  uniq : ∀ {W : Type} [NormedAddCommGroup W] [Module S W] (T T' : A' →L[S] W), (∀ x, T (i x) = T' (i x)) → T = T'

variable (i j) in
def semilinearProdMap : A × B →SL[σ] A' × B' := ⟨⟨⟨Prod.map i j, by simp⟩, by simp [map_smulₛₗ]⟩, i.2.prodMap j.2⟩
@[simp] theorem semilinearProdMap_apply (x) : semilinearProdMap i j x = (i x.1, j x.2) := rfl

variable (i) in
def piS (n : Type) : (n → A) →SL[σ] n → A' :=
  ⟨⟨⟨(i ∘ ·), fun _ _ => funext fun _ => i.map_add _ _⟩, fun _ _ => funext fun _ => i.map_smulₛₗ _ _⟩, continuous_pi fun k => i.2.comp (continuous_apply k)⟩
theorem semilinearPiMap_apply {n : Type} (x k) : piS i n x k = i (x k) := rfl

theorem IsBC.prod (h : IsBC i) (h' : IsBC j) : IsBC (semilinearProdMap i j) where
  ex T := by
    obtain ⟨u, e⟩ := h.ex (T.comp (inl R A B)); obtain ⟨v, e'⟩ := h'.ex (T.comp (inr R A B))
    exact ⟨u.coprod v, by simp [e, e', ← T.map_add]⟩
  uniq T T' e := prod_ext (h.uniq _ _ fun x => by simpa using e (x, 0)) (h'.uniq _ _ fun x => by simpa using e (0, x))

theorem IsBC.pi (h : IsBC i) (n : Type) [Fintype n] [DecidableEq n] : IsBC (piS i n) where
  ex T := by
    choose u e using fun k => h.ex (T.comp (single R (fun _ : n => A) k))
    exact ⟨∑ k, u k ∘L proj k, fun x => by simp [semilinearPiMap_apply, e, ← _root_.map_sum, Finset.univ_sum_single]⟩
  uniq T T' e := coe_injective (LinearMap.pi_ext fun k => ContinuousLinearMap.ext_iff.1 <|
    h.uniq (T ∘L single S (fun _ : n => A') k) (T' ∘L single S (fun _ : n => A') k) fun x => by
      have : piS i n (Pi.single k x) = Pi.single k (i x) := by ext; simp [semilinearPiMap_apply, Pi.single_apply, apply_ite i]
      simpa [this] using e (Pi.single k x))

theorem IsBC.retract (h : IsBC i) (P : A →L[R] B) (P' : A' →L[S] B') (s : Function.Surjective P') (e : ∀ x, P' (i x) = j (P x))
    (u : B → A) (u' : B' →L[S] A') (pu : ∀ x, P (u x) = x) (c : ∀ x, u' (j x) = i (u x)) : IsBC j where
  ex T := (h.ex (T.comp P)).elim fun T' k => ⟨T' ∘L u', by simp [c, k, pu]⟩
  uniq T T' k := ext (s.forall.2 (ContinuousLinearMap.ext_iff.1 (h.uniq (T ∘L P') (T' ∘L P') (by simp [e, k]))))

theorem isBaseChange_toSemilinearMap (h : Continuous σ) : IsBC (⟨σ.toSemilinearMap, h⟩ : R →SL[σ] S) where
  ex T := ⟨toSpanSingleton S (T 1), fun x => (T.map_smulₛₗ x 1).symm.trans (by simp)⟩
  uniq T T' e := ext_ring (by rw [← σ.map_one]; exact e 1)

instance instIsUltrametricDistProd [IsUltrametricDist A] [IsUltrametricDist B] : IsUltrametricDist (A × B) :=
  ⟨fun x y z => (max_le_max (IsUltrametricDist.dist_triangle_max x.1 y.1 z.1) (IsUltrametricDist.dist_triangle_max x.2 y.2 z.2)).trans_eq (max_max_max_comm ..)⟩

variable [IsUltrametricDist S] [CompleteSpace S] [IsBoundedSMul S A'] [IsUltrametricDist A'] [CompleteSpace A'] [IsBoundedSMul S B'] [IsUltrametricDist B']
  [CompleteSpace B'] [IsBoundedSMul S C'] [IsUltrametricDist C'] [CompleteSpace C']

theorem Res.baseChange {f : A →L[R] B} {g : B →L[R] C} (P : Res f g a b c) (hσ : Continuous σ) (hi : IsBC i) (hj : IsBC j) (hk : IsBC k) {f' : A' →L[S] B'} {g' : B' →L[S] C'}
    (hf : ∀ x, f' (i x) = j (f x)) (hg : ∀ x, g' (j x) = k (g x)) : ∃ P' : Res f' g' a b c,
    (∀ x, P'.u₀ (σ ∘ x) = (i (P.u₀ x).1, σ ∘ (P.u₀ x).2)) ∧ (∀ x, P'.u₁ (σ ∘ x) = (j (P.u₁ x).1, σ ∘ (P.u₁ x).2)) ∧ ∀ x, P'.l (i x.1, σ ∘ x.2) = σ ∘ P.l x := by
  have fin (m : ℕ) := (isBaseChange_toSemilinearMap hσ).pi (Fin m)
  set τ : R →SL[σ] S := ⟨σ.toSemilinearMap, hσ⟩
  have hI := hi.prod (fin b); have hJ := hj.prod (fin c)
  set I := semilinearProdMap i (piS τ (Fin b)); set J := semilinearProdMap j (piS τ (Fin c))
  obtain ⟨s, e₀⟩ := P.s₀; obtain ⟨h, t, e₁⟩ := P.s₁
  obtain ⟨u₀, k₀⟩ := (fin a).ex (I.comp P.u₀)
  obtain ⟨u₁, k₁⟩ := (fin b).ex (J.comp P.u₁)
  obtain ⟨u₂, k₂⟩ := (fin c).ex (k.comp P.u₂)
  obtain ⟨l, kl⟩ := hI.ex ((piS τ (Fin a)).comp P.l)
  obtain ⟨s', ks⟩ := hJ.ex (I.comp s)
  obtain ⟨h', kh⟩ := hJ.ex (I.comp h)
  obtain ⟨t', kt⟩ := hk.ex (J.comp t)
  obtain ⟨v, e₂⟩ := P.s₂
  obtain ⟨v', kv⟩ := hk.ex (J.comp v)
  have F (x) : (f'.prod 0).coprod u₁ (I x) = J ((f.prod 0).coprod P.u₁ x) := by simp [I, J, k₁, hf]
  have G (x) : g'.coprod u₂ (J x) = k (g.coprod P.u₂ x) := by simp [J, k₂, hg]
  have c₀ := P.c₀; have c₁ := P.c₁
  simp only [ContinuousLinearMap.ext_iff, comp_apply, ContinuousLinearMap.add_apply, id_apply, ContinuousLinearMap.zero_apply] at c₀ c₁ e₀ e₁ e₂
  refine ⟨⟨u₀, u₁, u₂, l, (fin a).uniq _ _ ?_, (fin b).uniq _ _ ?_, ⟨s', hI.uniq _ _ ?_⟩, ⟨h', t', hJ.uniq _ _ ?_⟩, v', hk.uniq _ _ ?_⟩, k₀, k₁, kl⟩ <;> intro x <;>
    simp only [comp_apply, ContinuousLinearMap.add_apply, id_apply, ContinuousLinearMap.zero_apply, k₀, k₁, kl, ks, kh, kt, F, G, c₀, c₁, _root_.map_zero, ← I.map_add, ← J.map_add, e₀, e₁, e₂, kv]

end ArtinSoluble.L.Blk.HerrComplex
