import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Purity.PurityWithLines.Coordinates
namespace ArtinSoluble.L.Purity₂.PurityWithLines
open PreBlocks Matrix Lin GluingLines
set_option linter.unusedSectionVars false
variable {k Γ ι σ m n : Type} [Field k] [CharZero k] [IsAlgClosed k] [Group Γ] {N M A : Subgroup Γ} {B : Blocks k Γ} {Λ : Lines B} {T : Set B.S}
  [Fintype ι] [DecidableEq ι] [Fintype σ] [DecidableEq σ] [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
  {F : Subgroup Γ → (Γ → kˣ) → B.Pt → k} {x x₀ : B.Pt} {g : Γ}

section
variable {r : m → σ} {c : n → σ} {f : Matrix m n k → (ι → k) → k} {γ : Auto r c f} {S S' : Finset ι} {q : ι}

variable (k) in
def fixed (τ : Equiv.Perm ι) : Submodule k (ι → k) := LinearMap.eqLocus (LinearMap.funLeft k k τ) LinearMap.id

variable (γ S) in
def FreeAt : Prop := ∃ t ∈ fixed k γ.τ, ∃ (w : Bool → γ.fix) (P : Bool → Polynomial k),
  (∀ b (u : k), f (w b) (t + u • ind S) = (P b).eval u) ∧ IsCoprime (P true) (P false) ∧ S.card ≤ (P true).natDegree

theorem FreeAt.exists_cross_ne_of_freeAt (h : FreeAt γ S) (ma : ∀ w, IsMultiAffine₂ (f w)) (i : q ∈ S) :
    ∃ w w' t, Blk r c w ∧ Blk r c w' ∧ f w t * f w' (t + Pi.single q 1) ≠ f w' t * f w (t + Pi.single q 1) := by
  obtain ⟨t, -, w, P, hP, cop, deg⟩ := h
  have e : ∀ s : k, s • (ind {q} : ι → k) = Pi.single q s := fun s => by ext; simp [ind, Pi.single_apply]
  obtain ⟨I, le, h⟩ := moving (κ := Unit) (D := fun b y => f (w b) (t + y)) ((ma _).shift t) (Finset.singleton_subset_iff.2 i) ⟨q, i⟩ hP cop deg 1
    (fun b _ u s => f (w b) (t + u • ind S + Pi.single q s)) (by simp [e, add_assoc]) (fun b _ u s => by simpa using ma (w b) _ q s)
    fun b _ s => ((ma (w b)).lp (t + Pi.single q s) (ind S)).imp fun _ e u => by rw [← e, add_right_comm]
  obtain ⟨j, i⟩ := Finset.card_pos.1 le
  obtain ⟨u, h⟩ := h j i
  exact ⟨_, _, t + u • ind S, (w true).2.1, (w false).2.1, by simpa using h⟩

theorem FreeAt.splits (h : FreeAt γ S) (ma : ∀ w, IsMultiAffine₂ (f w)) (ne : f 0 0 ≠ 0) (sub : S' ⊆ S) (two : 1 < S'.card) (cyc : ∀ q' ∈ S', γ.τ.SameCycle q q')
    (fx : ind S ∈ fixed k γ.τ) (fx' : ind S' ∈ fixed k γ.τ) {κ : Type} [Fintype κ] (a : k) (E : κ → γ.fix → (ι → k) → k)
    (fac : ∀ w : γ.fix, ∀ t ∈ fixed k γ.τ, f w t = a * ∏ i, E i w t)
    (aff : ∀ i w, ∀ t ∈ fixed k γ.τ, ∀ u : k, E i w (t + u • ind S') = E i w t + u * (E i w (t + ind S') - E i w t))
    (po : ∀ i w w', ∀ t ∈ fixed k γ.τ, ∀ t' ∈ fixed k γ.τ, ∃ P : Polynomial k, ∀ u : k, E i (w + u • w') (t + u • t') = P.eval u) : γ.Splits q := by
  classical
  obtain ⟨t, ht, w, P, hP, cop, deg⟩ := h
  have mem : ∀ {t y}, t ∈ fixed k γ.τ → y ∈ fixed k γ.τ → ∀ u : k, t + u • y ∈ fixed k γ.τ := fun a b u => add_mem a (Submodule.smul_mem _ u b)
  have lp : ∀ i {t}, t ∈ fixed k γ.τ → IsPolynomialOnLines (E i · t) := fun i t h w w' => by simpa using po i w w' t h 0 (zero_mem _)
  have pt : ∀ i w (s : k), PolyOn (fixed k γ.τ) 0 fun t => E i w (t + s • ind S') := fun i w s t h t' h' => by
    simpa [add_right_comm t (s • ind S')] using po i w 0 _ (mem h fx' s) t' h'
  obtain ⟨I, le, h⟩ := moving (D := fun b y => f (w b) (t + y)) ((ma _).shift t) sub ((Finset.card_pos.1 (by omega)).mono sub) hP cop deg a
    (fun b i u s => E i (w b) (t + u • ind S + s • ind S')) (fun b u s => by rw [← add_assoc, fac _ _ (mem (mem ht fx u) fx' s)])
    (fun b i u s => by simpa using aff i (w b) _ (mem ht fx u) s) fun b i s => by simpa using pt i (w b) s t ht _ fx
  obtain ⟨t₁, h₁, gen⟩ := PolyOn.exists_ne (U := fixed k γ.τ) (x := 0) (u := fun o : Option I => o.elim (f 0) fun i t =>
      E i (w true) (t + (0 : k) • ind S') * E i (w false) (t + (1 : k) • ind S') - E i (w false) (t + (0 : k) • ind S') * E i (w true) (t + (1 : k) • ind S'))
    (by rintro (_ | i); exacts [fun _ _ _ _ => (ma 0).lp _ _, ((pt _ _ _).mul (pt _ _ _)).sub ((pt _ _ _).mul (pt _ _ _))])
    (by rintro (_ | i); exacts [⟨0, zero_mem _, by simpa⟩, (h i i.2).elim fun u h => ⟨_, mem ht fx u, by simpa [sub_eq_zero] using h⟩])
  obtain ⟨i, hi, j, hj, ij⟩ := Finset.one_lt_card.1 (two.trans_le le)
  let o : Bool → I := fun l => cond l ⟨i, hi⟩ ⟨j, hj⟩
  refine ⟨t₁, ind S', fun l w => E (o l) w t₁, fun l w => E (o l) w (t₁ + ind S') - E (o l) w t₁, h₁, fx', by simpa [ind] using cyc, by simpa using gen none,
    fun l => ⟨lp _ h₁, (lp _ (add_mem h₁ fx')).sub (lp _ h₁), w true, w false, fun e => gen (some (o l)) ?_⟩,
    fun u => ⟨fun w => a * (∏ l ∈ {i, j}ᶜ, (E l · (t₁ + u • ind S'))) w,
      (IsPolynomialOnLines.const a).mul (Finset.prod_induction _ IsPolynomialOnLines (fun _ _ => IsPolynomialOnLines.mul) (.const 1) fun l _ => lp l (mem h₁ fx' u)), fun w => ?_⟩⟩
  · simp only [Option.elim, zero_add, zero_smul, add_zero, one_smul]; linear_combination e
  · rw [fac _ _ (mem h₁ fx' u), ← Finset.prod_mul_prod_compl {i, j}, Finset.prod_pair ij, aff _ _ _ h₁, aff _ _ _ h₁]
    simp only [Finset.prod_apply, o, cond_true, cond_false]; ring
end

noncomputable def chart (f : B.Pt → k) (x₀ : B.Pt) (C : Coords B N 1 σ m n) (I : Index ι N Λ) (w : Matrix m n k) (t : ι → k) : k :=
  f (x₀ + C.pt w + I.sl t)

variable (Λ F T x₀) in
structure Frame (C : Coords B N 1 σ m n) : Prop where
  t : B.Tower N ⊤ 1 F
  st : Stab T
  sub : Λ.Q ⊆ T
  basis : C.IsBasis (T \ Λ.Q)
  inv : Inv (⊤ : Subgroup Γ) x₀
  ne : F N 1 x₀ ≠ 0

namespace Frame
variable {C : Coords B N 1 σ m n} (h : Frame Λ T F x₀ C) (I : Index ι N Λ)
include h

theorem stab_sdiff : Stab (T \ Λ.Q) := fun g s i => ⟨h.st g s i.1, Stab.compl Λ.smul_mem g s i.2⟩

theorem invN (w t) : Inv N (x₀ + C.pt w + I.sl t) := ((h.inv.mono le_top).add (C.inv_pt w)).add (I.inv t)

theorem ma (w) : IsMultiAffine₂ (chart (F N 1) x₀ C I w) := fun t q u => by
  rw [show (Pi.single q u : ι → k) = u • Pi.single q 1 by simp [← Pi.single_smul]]
  simp only [chart, map_add, map_smul, I.sl_single, ← add_assoc]
  exact unit_affine (I.mem q) (isForm_trivialCharacter h.t) (h.invN I w t) u

theorem exists_pt (i : Inv N x) : ∃ w, Blk C.r C.c w ∧ cut (T \ Λ.Q) x - C.pt w ∈ Null N B := by
  have := (isForm_trivialCharacter h.t).finite
  obtain ⟨d, m, z⟩ := exists_mem_dirs_sub_mem_null (χ := 1) .one (h.stab_sdiff.inv i) cut_on
  obtain ⟨w, b, rfl⟩ := h.basis.exists_pt m
  exact ⟨w, b, fun r _ => z r⟩

theorem eq_chart {w t} (i : Inv N x) (a : cut (T \ Λ.Q) x - C.pt w ∈ Null N B) (b : cut Λ.Q x - I.sl t ∈ Null N B) (w' t') :
    F N 1 (x₀ + cut T x + C.pt w' + I.sl t') = chart (F N 1) x₀ C I (w + w') (t + t') :=
  (isForm_trivialCharacter h.t).null _ _ ((((h.inv.mono le_top).add (h.st.inv i)).add (C.inv_pt _)).add (I.inv _)) (h.invN I _ _) fun r => by
    have : _ ∈ B.null N 1 r := add_mem a b r trivial
    convert this using 1
    rw [show cut (T \ Λ.Q) x = cut T x - cut Λ.Q x from Set.indicator_sdiff (Set.preimage_mono h.sub) x]
    simp only [C.pt_add, map_add, Pi.add_apply, Pi.sub_apply]; abel

theorem mergeable (ga : B.Gaussian N 1 (T \ Λ.Q) (F N 1)) (db : ∀ s ∈ T \ Λ.Q, ∀ s' ∈ T \ Λ.Q, Double N T (F N 1) x₀ s s') :
    Mergeable C.r C.c (chart (F N 1) x₀ C I) where
  ma w _ := h.ma I w
  ne := by simpa [chart] using h.ne
  gauss t ne := (ga _ (h.invN I 0 t) ne).elim fun G l => ⟨C.mat G, fun w b => by
    simpa [chart, add_right_comm x₀ (C.pt w)] using C.lifts h.basis.mem l b⟩
  double a a' _ := by
    have := (isForm_trivialCharacter h.t).finite
    obtain ⟨d, φ, φ', e, e', i, on, ok, ne, mx⟩ := db _ (h.basis.mem a) _ (h.basis.mem a')
    obtain ⟨w, b, hw⟩ := h.exists_pt i
    obtain ⟨t, ht⟩ := I.exists_sl (Stab.inv Λ.smul_mem i) cut_on
    have eq := fun w' => (h.eq_chart I i hw ht w' 0).symm
    simp only [map_zero, add_zero, show cut T d = d from Set.indicator_eq_self.2 (Function.support_subset_iff'.2 on)] at eq
    have e0 := eq 0
    simp only [C.pt_zero, add_zero] at e0
    choose u zu eu using fun l => h.basis.spanφ _ _ (ok l).1
    choose v zv ev using fun l => h.basis.span_e _ _ (ok l).2.1
    choose u' zu' eu' using fun l => h.basis.spanφ _ _ (ok l).2.2.1
    choose v' zv' ev' using fun l => h.basis.span_e _ _ (ok l).2.2.2
    refine ⟨w, t, u, u', v, v', b, fun l i => ⟨zu l i, zu' l i⟩, fun l i => ⟨zv l i, zv' l i⟩, e0 ▸ ne, fun i l => ?_⟩
    rw [← mx, mix, sub_ne_zero, add_assoc w, eq, eq, eq, e0]
    simp only [C.pt_add, C.pt_vecMulVec, ← eu, ← ev, ← eu', ← ev', add_assoc]

theorem exists_auto (g : Γ) : ∃ γ : Auto C.r C.c (chart (F N 1) x₀ C I), γ.τ = I.ρ g ∧ ∀ w : Matrix m n k, C.pt (γ.P * w * γ.Q) = tr g⁻¹ (C.pt w) := by
  have := normal h.t
  obtain ⟨P, Q, a, b, bl, e⟩ := exists_matrices h.basis h.stab_sdiff g⁻¹
  refine ⟨⟨P, Q, I.ρ g, ⟨_, Nat.pos_of_ne_zero (isForm_trivialCharacter h.t).finite.1, a, b⟩, bl, fun w t _ => ?_⟩, rfl, e⟩
  refine .trans ?_ (form_translate_of_invariant h.t g⁻¹ (h.invN I w t))
  conv_lhs => rw [chart, e, I.sl_tr, ← h.inv.tr_eq (g := g⁻¹) trivial]
  rfl

variable {I} {γ : Auto C.r C.c (chart (F N 1) x₀ C I)} (hτ : γ.τ = I.ρ g) (hγ : ∀ w : Matrix m n k, C.pt (γ.P * w * γ.Q) = tr g⁻¹ (C.pt w)) (hg : g ∈ A) {q : ι}
include hτ hγ hg

theorem freeAt (le : N ≤ M) (leA : M ≤ A) (fr : Freezes M T (F N 1) x₀) (free : Λ.Free N A (F N 1) (I.ℓ q)) : FreeAt γ (I.fib A q) := by
  have := normal h.t
  have fi := (isForm_trivialCharacter h.t).finite
  obtain ⟨x, P, i, on, hP, cop, deg⟩ := free
  have iA := fun b => (i b).sub (h.inv.mono le_top)
  have iN := fun b => (iA b).mono (le.trans leA)
  have : ∀ b, ∃ w : γ.fix, cut (T \ Λ.Q) (x b - x₀) - C.pt w ∈ Null N B := fun b => by
    obtain ⟨w, bl, z⟩ := h.exists_pt (iN b)
    obtain ⟨o, pos, p, q⟩ := γ.order
    let θ : Module.End k (Matrix m n k) := ⟨⟨fun w => γ.P * w * γ.Q, by simp [Matrix.mul_add, Matrix.add_mul]⟩, by simp⟩
    have : ∀ (o : ℕ) (w : Matrix m n k), (θ ^ o) w = γ.P ^ o * w * γ.Q ^ o := fun o w => by
      induction o with
      | zero => simp
      | succ o ih => rw [pow_succ', Module.End.mul_apply, ih, pow_succ', pow_succ]; simp [θ, Matrix.mul_assoc]
    obtain ⟨w, bl, fx, z⟩ := average (N := N) ⟨⟨C.pt, C.pt_add⟩, C.pt_smul⟩ θ pos.ne' (LinearMap.ext fun w => by simp [this, p, q]) hγ ((h.stab_sdiff.inv (iA b)).tr_eq (inv_mem hg))
      ⟨⟨⟨{w | Blk C.r C.c w}, Blk.add⟩, fun _ _ _ => rfl⟩, fun c _ b => Blk.smul b c⟩ γ.blk bl z
    exact ⟨⟨w, bl, fx⟩, z⟩
  choose w hw using this
  obtain ⟨t, z⟩ := I.exists_sl (Stab.inv Λ.smul_mem (iN true)) cut_on
  have pw : ∀ o : ℕ, LinearMap.funLeft k k (I.ρ g) ^ o = LinearMap.funLeft k k ⇑(I.ρ g ^ o) := fun o => by
    induction o with
    | zero => rfl
    | succ o ih => rw [pow_succ', ih, pow_succ]; rfl
  obtain ⟨t, -, fx, z⟩ := average I.sl (LinearMap.funLeft k k (I.ρ g)) (orderOf_pos (I.ρ g)).ne' (by rw [pw, pow_orderOf_eq_one]; rfl) (I.sl_tr g)
    ((Stab.inv Λ.smul_mem (iA true)).tr_eq (inv_mem hg)) ⊤ (fun _ _ => trivial) trivial z
  have ht : ∀ b, cut Λ.Q (x b - x₀) - I.sl t ∈ Null N B := Bool.forall_bool.2 ⟨by
    rwa [show cut Λ.Q (x true - x₀) = cut Λ.Q (x false - x₀) from Set.indicator_congr fun r m => congrArg (· - x₀ r) (sub_eq_zero.1 (on r (not_not.2 m)))] at z, z⟩
  choose R hR using fun b => (h.ma I (w b)).lp t (ind (I.fib A q))
  have : ∀ b, ∃ c, P b = .C c * R b := fun b => (fr _ ((i b).mono leA)).imp fun c e => Polynomial.funext fun u => by
    have co := (unit_col (L := A) (I.mem q)).smul u
    have := h.eq_chart I (iN b) (hw b) (ht b) 0 (u • ind (I.fib A q))
    rw [C.pt_zero, add_zero, add_zero, map_smul, I.sl_fib (le.trans leA), hR] at this
    rw [← hP, e _ (fun l m r => (co.eig l (leA m) r).trans (one_smul _ _)) (co.on.mono (h.st.orb (h.sub (I.mem q)))), this]; simp
  choose c e using this
  rw [e, e] at cop
  exact ⟨t, hτ ▸ fx, w, R, hR, cop.of_mul_left_right.of_mul_right_right, (I.card_fib q).trans (by rw [← deg, e]; exact Polynomial.natDegree_C_mul_le _ _)⟩

theorem splits (le : N ≤ A) (re : ∀ L, N ≤ L → L ≤ A → Reach ⊤ L) (free : FreeAt γ (I.fib A q)) (mv : I.ρ g q ≠ q) : γ.Splits q := by
  have := normal h.t
  obtain ⟨L, l, gL, ab, mi⟩ := exists_cyclic N g
  have lA := mi A le hg
  obtain ⟨κ, _, θ, li, c, fac⟩ := factor h.t l (re L l lA) ab
  have fL := fun i => form h.t l (re L l lA) (li.char i)
  have iL : ∀ {x : B.Pt}, Inv N x → tr g⁻¹ x = x → Inv L x := fun {x} i e _ m =>
    mi ⟨⟨⟨{l | ∀ r, x (l • r) = x r}, fun a b r => by rw [mul_smul, a, b]⟩, by simp⟩, fun {l} a r => by simpa using (a (l⁻¹ • r)).symm⟩
      (fun _ => i _) (fun r => by simpa [tr] using congrFun e r) m
  have iw : ∀ w : γ.fix, Inv L (C.pt w) := fun w => iL (C.inv_pt _) (by rw [← hγ, w.2.2])
  have it : ∀ t ∈ fixed k γ.τ, Inv L (I.sl t) := fun t m => iL (I.inv t) (by rw [← I.sl_tr, ← hτ]; exact congrArg _ m)
  have ix := fun w t m => ((h.inv.mono le_top).add (iw w)).add (it t m)
  refine free.splits (S' := I.fib L q) (h.ma I) (by simpa [chart] using h.ne) (fun _ m => I.mem_fib.2 ((I.mem_fib.1 m).imp fun _ => .imp_left (lA ·)))
    (Finset.one_lt_card.2 ⟨_, I.mem_fib.2 ⟨g, gL, rfl⟩, _, I.self_fib, mv⟩) (fun q' m => ?_) (hτ ▸ I.fib_fix hg q) (hτ ▸ I.fib_fix gL q) c
    (fun i w => chart (F L (θ i)) x₀ C I w) (fun w t m => fac _ (ix w t m)) (fun i w t m u => ?_) fun i w w' t m t' m' => ?_
  · obtain ⟨a, aL, rfl⟩ := I.mem_fib.1 m
    obtain ⟨z, e⟩ := mi ((Subgroup.zpowers (I.ρ g)).comap I.ρ) (fun a i => by simp [I.ρ_one i]) (Subgroup.mem_zpowers _) aL
    exact ⟨z, by rw [hτ, ← e]⟩
  · simp only [chart, map_add, map_smul, I.sl_fib l, ← add_assoc]
    exact unit_affine (I.mem q) (fL i) (ix w t m) u
  · refine ((fL i).polyOn (ix w t m) le_rfl 0 (zero_mem _) _ ((iw w').add (it t' m'))).imp fun P e u => .trans (congrArg (F L (θ i)) ?_) (e u)
    simp only [Submodule.coe_add, Submodule.coe_smul, C.pt_add, C.pt_smul, map_add, map_smul]; module

end Frame
end ArtinSoluble.L.Purity₂.PurityWithLines
