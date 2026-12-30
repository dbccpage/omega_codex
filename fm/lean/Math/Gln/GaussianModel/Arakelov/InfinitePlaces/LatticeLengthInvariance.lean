import Gln.GaussianModel.Arakelov.InfinitePlaces.AlgebraicBases
import Gln.GaussianModel.Arakelov.InfinitePlaces.ForgettingLegs

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Arakelov.Arch
open Matrix Filter Topology GaussianVarieties Setting Ground MulOpposite GaussianFoundations.Laurent
open QuaternionForms (VField v 𝒪 Len Rk mulϖ)
open Arakelov.Transfer (Spare)
open Arakelov.Current (Grid Lat)
open Fintype (card)
open scoped GaussianCohomology
variable [Ground] [Plain] [Current.Divisible τ] [Algebra Qbar ℂ] {E T J κ O I : Type} [VField E] [Fintype J] [Fintype κ] [DecidableEq κ] [Fintype O] [DecidableEq O] [Fintype I] {S : Blocks} [Nonempty S.ι]
  {𝔓 : Current.Infinite τ germs E} (𝕊 : PlaceSymmetryFamily 𝔓 J) (Q : Grid T S.locus τ) [Q.Fits] {X : RamanujanBound.Variety Qbar} [e : Embedded X S] {a d : ℚ} {ε : ℝ} {n : ℕ}

theorem PlaceSymmetryFamily.exists_bar [𝕊.Even] (j) : ∃ c : ℂ →+* ℂ, (c = .id ℂ ∨ c = starRingEnd ℂ) ∧ c.comp (algebraMap Qbar ℂ) = 𝕊.num j :=
  (NumberField.InfinitePlace.mk_eq_iff.1 (DFunLike.ext _ _ fun c => (PlaceSymmetryFamily.Even.norm (𝕊 := 𝕊) j c).symm)).elim (⟨_, .inl rfl, ·⟩) (⟨_, .inr rfl, ·⟩)

theorem star_mem {x} (h : x ∈ Hodge.locus S) : star x ∈ Hodge.locus S := ⟨fun i => by simpa using h.1 i, fun f m => by
  have := congrArg (starRingEnd ℂ) (h.2 _ ((map_ideal S (starRingEnd ℂ)).le (Ideal.mem_map_of_mem _ m)))
  rwa [MvPolynomial.map_eval, show (f.map (starRingEnd ℂ)).map (starRingEnd ℂ) = f by ext; simp [MvPolynomial.coeff_map], map_zero] at this⟩

theorem conjugate_mem {f} (m : f ∈ X.deg (deg X n)) (σ) : conjugate X σ f ∈ S.locus.deg fun _ => n := have ⟨p, i, e⟩ := (e.deg_eq _).le m
  ⟨_, Current.complexify_mem (f := p.map σ) (fun _ n => i fun z => n (by simp [MvPolynomial.coeff_map, z])), e ▸ (conjugate_reduce ..).symm⟩

theorem isBase_conjugate {σ : Qbar →+* Qbar} {c : ℂ →+* ℂ} (two : c = .id ℂ ∨ c = starRingEnd ℂ) (eq : c.comp (algebraMap Qbar ℂ) = (algebraMap Qbar ℂ).comp σ) {D} {g : I → X.A}
    (h : S.locus.IsBase D ε (Current.toComplex X <| g ·)) (m : ∀ k, g k ∈ X.deg (deg X n)) (fst : D.1 = fun _ => (n : ℚ)) : S.locus.IsBase (D.1, fun v => D.2 (c ∘ v)) ε (conjugate X σ <| g ·) := by
  have k (x) : c (c x) = x ∧ ‖c x‖ = ‖x‖ := by obtain rfl | rfl := two <;> simp
  have mem (v : S.locus.sphere) : c ∘ v.1 ∈ S.locus.sphere := ⟨by obtain rfl | rfl := two; exacts [v.2.1, star_mem v.2.1], by simpa [Locus.square, k] using v.2.2⟩
  have norm (v f) : ‖S.locus.ev v (conjugate X σ f)‖ = ‖S.locus.ev ⟨_, mem v⟩ (Current.toComplex X f)‖ := by
    obtain ⟨p, rfl⟩ := e.surjective f
    refine .trans (congrArg _ ?_) (k _).2
    simp only [conjugate_reduce, Current.toComplex_reduce, ev_complexify]
    induction p using MvPolynomial.induction_on <;> simp_all [RingHom.ext_iff]
  exact ⟨fun j => ⟨fst ▸ conjugate_mem (m j) σ, fun v => (norm ..).trans_le ((h.sec j).le _)⟩, fun v => by simpa only [norm] using h.large ⟨_, mem v⟩⟩

def power (f : (S.var ℂ).A) (t : R) (μ : ℚ≥0) : T → E := 𝔓.act Q.sample (root f μ) * fun _ => 𝔓.coef (op (germs.const t))

variable {𝕊 Q}

theorem root_add {A : Type} [CommRing A] (f : A) (μ ν) : (root f (μ + ν) : Germ (τ.𝒰 : Filter τ) A) = root f μ * root f ν := Germ.coe_eq.2 <| by
  filter_upwards [eventually_ceil μ, eventually_ceil ν, eventually_ceil (μ + ν)] with i x y z
  simp only [root, Pi.mul_apply, ← pow_add]; exact congrArg _ (Nat.cast_injective (z.trans (by simp [x, y, mul_add])))

theorem adm_root (f : X.A) (μ) : Admissible (root f μ) := (Digits.power f ((Short.times _).mono (Current.ceil_le · _))).admissible .refl
theorem tame_root (σ) (f : X.A) (μ) : ↑(root (conjugate X σ f) μ) ∈ S.locus.tame τ := by simpa [root] using! tame_conjugate (adm_root f μ) σ

theorem act_conjugate {f : τ → X.A} (p : 0 ≤ d) (h : Admissible f) (m : ∀ᶠ i in τ.𝒰, f i ∈ X.deg (deg X ⌈τ.N i * d⌉₊)) (σ) :
    ∀ w ∈ 𝔓.mark Q ⊤ fun _ => a, 𝔓.act Q.sample ↑(conjugate X σ <| f ·) * w ∈ 𝔓.mark Q ⊤ fun _ => a + d := by
  obtain ⟨g, c, le, eq⟩ := tame_conjugate h σ
  refine (𝔓.stable_mark (Q := Q) (J := ⊤)).mem (e := (fun _ => d, fun _ => c)) ⟨tame_conjugate h σ, _, fun ε q => ?_, rfl⟩ (fun _ => a, 0)
  filter_upwards [le, Germ.coe_eq.1 eq, m, eventually_ceil ⟨d, p⟩] with i le eq m k
  exact ⟨by convert conjugate_mem m σ; simpa using! k.symm, fun v => (eq ▸ le v).trans (by simp [mul_comm]; positivity)⟩

variable (𝕊 Q) (g : κ → X.A) (m : κ → ℕ) (t : κ → Multiplicative ℚ≥0 →* Rˣ)

def monomial (k : κ) (μ : ℚ≥0) (j : J) := power (𝔓 := 𝔓) Q (conjugate X (𝕊.gal j) (g k)) (t k (.ofAdd μ)) (𝕊.q j * μ)

@[simp] theorem monomial_zero (k) : monomial 𝕊 Q g t k 0 = 1 := by ext; simp [monomial, power, show ∀ f : (S.var ℂ).A, root f 0 = 1 by simp [funext_iff, root], Current.Infinite.act]
theorem monomial_add (k μ ν) : monomial 𝕊 Q g t k (μ + ν) = monomial 𝕊 Q g t k ν * monomial 𝕊 Q g t k μ := by
  ext j x; simp only [monomial, power, Pi.mul_apply]
  rw [Commute.mul_mul_mul_comm (b := 𝔓.coef _) (c := 𝔓.act ..) (𝔓.commute ..).symm, mul_add, add_comm (_ * μ), root_add, 𝔓.act_mul (tame_root ..) (tame_root ..)]; simp

inductive Gen (A : Set GaussianFoundations.Site) (B : Set ℚ≥0) : ℚ → (J → T → E) → Prop
  | coef {y} : Lies A y → Gen A B 0 fun j _ => 𝔓.coef (op (𝕊.act j y))
  | root (k) {μ} : μ ∈ B → Gen A B (μ * m k) (monomial 𝕊 Q g t k μ)
  | add {d u w} : Gen A B d u → Gen A B d w → Gen A B d (u + w)
  | mul {d d' u w} : Gen A B d u → Gen A B d' w → Gen A B (d' + d) (u * w)

variable (T E J O) in
structure Piece (G : ℚ → (J → T → E) → Prop) (M : Set (J → S.Mark)) (d : ℚ) where
  {I C : Type}
  [fintype : Fintype I] [fintype' : Fintype C]
  src : I → ℚ
  tgt : C → ℚ
  mark : C → M
  loose : C → Prop
  rel : I → C → J → T → E
  out : I → O → J → T → E
  gen (i) : (∀ c, rel i c = 0 ∨ G (tgt c - src i) (rel i c)) ∧ ∀ o, out i o = 0 ∨ G (d - src i) (out i o)

attribute [instance] Piece.fintype Piece.fintype'

def Piece.obj {G} {M : Set (J → S.Mark)} (p : Piece E T J O G M d) (j : J) (L : ℚ → Lat T E := fun a => sections 𝔓 Q (𝕊.q j * a) 0) :=
  (Submodule.pi .univ (fun i => ⨆ _ : 0 < p.src i, L (p.src i)) ⊓ (Submodule.pi .univ fun c => ⨆ _ : p.loose c, 𝔓.mark Q (Current.marked ((p.mark c).1 j)) fun _ => 𝕊.q j * p.tgt c).comap
    (combine (.mulLeft _ <| p.rel · · j))).map (combine (.mulLeft _ <| p.out · · j))

variable {𝕊 Q g m t} {G : ℚ → (J → T → E) → Prop} {M : Set (J → S.Mark)} {ν : Type} [Fintype ν] [DecidableEq ν] [Nonempty ν] {b : J → ℕ}

theorem Piece.mono (p : Piece E T J O G M d) {j L L'} (h : ∀ i, 0 < p.src i → mulϖ ε (L (p.src i)) ≤ L' (p.src i)) : mulϖ ε (p.obj 𝕊 Q j L) ≤ p.obj 𝕊 Q j L' := by
  rw [obj, ← QuaternionForms.map_mulϖ]
  exact Submodule.map_mono (le_inf (Submodule.span_le.2 fun _ ⟨_, c, _, m, e⟩ => e ▸ fun i t => iSup_mono (h i) ((QuaternionForms.mulϖ_iSup _).le (QuaternionForms.smul_mem_mulϖ c (m.1 i t)))) ((QuaternionForms.mulϖ_le ..).trans inf_le_right))

variable (Q G M) in
structure Scope (𝔉 : Fall 𝕊.emb ν fun j => Spare ⊕ Q.Λ → Fin (b j)) (top : Finset ℚ) where
  P (j) : ℚ → (T → E) →ₗ[(𝒪 E)ᵐᵒᵖ] Row E ν Q.Λ (b j)
  inj {j a} : 0 < a → a ∈ top → ∀ w ∈ 𝔓.mark Q ⊤ fun _ => 𝕊.q j * a, P j a w = 0 → w = 0
  op {d u} : G d u → 0 ≤ d ∧ ∃ x, 𝔉.Acts x ∧ ∀ j, ∀ a > 0, a + d ∈ top → ∀ w ∈ 𝔓.mark Q ⊤ fun _ => 𝕊.q j * a,
    (u j * w ∈ 𝔓.mark Q ⊤ fun _ => 𝕊.q j * (a + d)) ∧ P j (a + d) (u j * w) = x j (P j a w)
  marks : ∀ k ∈ M, ∀ a > 0, a ∈ top → 𝔉.Down fun j => ((𝔓.mark Q (Current.marked (k j)) fun _ => 𝕊.q j * a).map (P j a)).comap (.proj ())

namespace Scope
variable {𝔉 : Fall 𝕊.emb ν fun j => Spare ⊕ Q.Λ → Fin (b j)} {top : Finset ℚ} (𝔖 : Scope Q G M 𝔉 top)

def Has (a : ℚ) (L : J → Lat T E) : Prop := (∀ j, L j ≤ 𝔓.mark Q ⊤ fun _ => 𝕊.q j * a) ∧ 𝔉.Down fun j => ((L j).map (𝔖.P j a)).comap (.proj ())

theorem has_sum {L} {u : I → _} (h : 𝔖.Has a L) (p : 0 < a) (l : a + d ∈ top) (k : ∀ i, G d (u i)) : 𝔖.Has (a + d) fun j => ⨆ i, (L j).map (.mulLeft _ (u i j)) := by
  choose _ x acts eq using (𝔖.op <| k ·)
  replace eq (i j w) (m : w ∈ L j) := eq i j a p l w (h.1 j m)
  refine ⟨fun j => iSup_le fun i => Submodule.map_le_iff_le_comap.2 fun w m => (eq i j w m).1, (Fall.Down.iSup fun i => h.2.map (I' := Unit) fun _ _ => acts i).of_eq fun j => ?_⟩
  erw [Submodule.comap_equiv_eq_map_symm (.funUnique Unit _ _) (.map _ (⨆ _, _))]; simp only [Submodule.map_iSup]; congr! 2 with i; ext v
  refine ⟨?_, ?_⟩
  · rintro ⟨v, ⟨w, m, e⟩, rfl⟩; exact ⟨_, ⟨_, ⟨w, m, rfl⟩, (eq i j w m).2⟩, funext fun _ => by simp [e]⟩
  · rintro ⟨_, ⟨_, ⟨w, m, rfl⟩, rfl⟩, rfl⟩; exact ⟨fun _ => _, ⟨w, m, rfl⟩, funext fun _ => by simp [eq i j w m]⟩

theorem down (p : Piece E T J O G M d) {L : ℚ → _} (pos : 0 < d) (l : d ∈ top ∧ ∀ c, p.tgt c ∈ top) (h : ∀ i, 0 < p.src i → 𝔖.Has (p.src i) (L (p.src i))) :
    (∀ j, ∀ w ∈ p.obj 𝕊 Q j (L · j), ∀ o, w o ∈ 𝔓.mark Q ⊤ fun _ => 𝕊.q j * d) ∧ 𝔉.Down fun j => (p.obj 𝕊 Q j (L · j)).map ((𝔖.P j d).compLeft O) := by
  classical
  have op {i d u} (k : u = 0 ∨ G (d - p.src i) u) (l : d ∈ top) : ∃ x, 𝔉.Acts x ∧ ∀ j, ∀ w ∈ ⨆ _ : 0 < p.src i, L (p.src i) j,
      (u j * w ∈ ⨆ _ : 0 < d, 𝔓.mark Q ⊤ fun _ => 𝕊.q j * d) ∧ 𝔖.P j d (u j * w) = x j (𝔖.P j (p.src i) w) := by
    by_cases q : 0 < p.src i; swap; exact ⟨_, .zero, by simp [q]⟩
    obtain rfl | k := k; exact ⟨_, .zero, by simp⟩
    exact (𝔖.op k).2.imp fun x => .imp_right fun e j w m => by
      simpa [q.trans_le (sub_nonneg.1 (𝔖.op k).1)] using e j _ q (by simpa) w ((h i q).1 j (by simpa [q] using m))
  choose x ax ex using fun i c => op ((p.gen i).1 c) (l.2 c)
  choose y ay ey using fun i o => op ((p.gen i).2 o) l.1
  have some {a} {P : Prop} {L : J → _} (h : P → 𝔉.Down fun j => (Submodule.map (𝔖.P j a) (L j)).comap (.proj ())) : 𝔉.Down fun j => ((⨆ _ : P, L j).map (𝔖.P j a)).comap (.proj ()) := by
    by_cases q : P; simpa [q] using h q
    exact (Fall.Down.iSup (α := Empty) (X := ⊥) nofun).of_eq fun _ => by ext; simp [q, funext_iff (α := Unit), Unique.forall_iff]
  refine ⟨fun j _ ⟨w, m, e⟩ o => by rw [← e, combine_apply]; exact sum_mem fun i _ => iSup_const_le (α := Lat T E) (ey i o j _ (m.1 i trivial)).1,
    ((Fall.Down.iInf (α := p.I ⊕ p.C) (x := fun c i _ => c.elim (if · = i then 1 else 0) (x i)) (X := Sum.elim _ _)
      (Sum.forall.2 ⟨fun i => some (h i · |>.2), fun c => some fun q => some fun _ : p.loose c => 𝔖.marks _ (p.mark c).2 _ q (l.2 c)⟩) (Sum.forall.2 ⟨fun _ _ _ => by dsimp; split_ifs; exacts [.one, .zero], fun _ _ _ => ax ..⟩)).map ay).of_eq fun j => ?_⟩
  have rel {w : _ → _} (m : ∀ i, w i ∈ ⨆ _ : 0 < p.src i, L (p.src i) j) (c) : letI N := ⨆ _ : p.loose c, 𝔓.mark Q (Current.marked ((p.mark c).1 j)) fun _ => 𝕊.q j * p.tgt c
      ∑ i, x i c j (𝔖.P j (p.src i) (w i)) ∈ (⨆ _ : 0 < p.tgt c, N).map (𝔖.P j (p.tgt c)) ↔ ∑ i, p.rel i c j * w i ∈ N := by
    have k := Submodule.sum_mem _ (t := .univ) fun i _ => (ex i c j _ (m i)).1
    simp only [← (ex _ c j _ (m _)).2, ← map_sum]; generalize ∑ i, p.rel i c j * w i = z at k
    by_cases q : 0 < p.tgt c <;> simp only [q, iSup_true, iSup_false, Submodule.mem_bot] at k ⊢; swap; simp [k]
    exact ⟨fun ⟨u, m, e⟩ => sub_eq_zero.1 (𝔖.inj q (l.2 c) _ (sub_mem (𝔓.mark_mono le_top (iSup_const_le (α := Lat T E) m)) k) (by simp [e])) ▸ m, Submodule.mem_map_of_mem⟩
  have out {w : p.I → T → E} (m : ∀ i, w i ∈ ⨆ _ : 0 < p.src i, L (p.src i) j) : (𝔖.P j d).compLeft O (combine (E := E) (fun i o => LinearMap.mulLeft (𝒪 E)ᵐᵒᵖ (p.out i o j)) w) = combine (E := E) (y · · j) fun i => 𝔖.P j (p.src i) (w i) :=
    funext fun o => by simp [ey _ o j _ (m _)]
  refine le_antisymm (Submodule.map_le_iff_le_comap.2 fun v m => ?_) ?_
  · replace m := Sum.forall.1 ((Submodule.mem_iInf _).1 m)
    choose w n e using m.1
    obtain rfl : (fun i => 𝔖.P j (p.src i) (w i)) = v := funext (by simpa [ite_apply, DFunLike.ite_apply] using e)
    exact ⟨_, ⟨w, ⟨fun i _ => n i, fun c _ => by simpa using (rel n c).1 (by simpa using m.2 c)⟩, rfl⟩, out n⟩
  rintro _ ⟨_, ⟨w, m, rfl⟩, rfl⟩
  exact ⟨_, (Submodule.mem_iInf _).2 (Sum.forall.2 ⟨fun i => ⟨_, m.1 i trivial, by simp [ite_apply, DFunLike.ite_apply]⟩, fun c => by
    simpa using (rel (m.1 · trivial) c).2 (by simpa using m.2 c trivial)⟩), (out (m.1 · trivial)).symm⟩

theorem len_eq {α β : Type} [Fintype α] [Fintype β] {w : ℕ+} (width : ∀ j, b j = w * 𝕊.q j) (pos : 0 < d) (mem : d ∈ top)
    (coef : ∀ {y}, Lies (.range (Current.half 1)) y → 𝔉.Acts fun j => (LinearMap.mulRight _ (𝔓.real.coef (𝕊.act j y))).compLeft _) {c : ℝ} {X : α ⊕ β → J → Submodule _ (O → T → E)}
    (h : ∀ a, (∀ j, ∀ w ∈ X a j, ∀ o, w o ∈ 𝔓.mark Q ⊤ fun _ => 𝕊.q j * d) ∧ 𝔉.Down fun j => (X a j).map ((𝔖.P j d).compLeft O))
    (l : ∀ a j, ∀ w ∈ X a j, ∀ o, 𝔖.P j d (w o) ∈ ball .univ (-(𝕊.q j * c))) : letI U (j) := ⨆ a, X (.inl a) j; letI V (j) := ⨆ a, X (.inr a) j
    (∀ j, ∀ᶠ s in atTop, mulϖ s (U j) ≤ V j) → ∀ j k, 𝕊.q k ^ (card Q.Λ + 1) * Len (U j) (V j) = 𝕊.q j ^ (card Q.Λ + 1) * Len (U k) (V k) := by
  intro deep j k
  obtain ⟨⟨s, deep⟩, y, lies, within⟩ := And.intro (eventually_all.2 deep).exists (𝕊.scale (lt_add_one c) (Current.half 1))
  let f (j) := ((LinearMap.mulRight (𝒪 E)ᵐᵒᵖ (𝔓.real.coef (𝕊.act j y))).compLeft _ ∘ₗ 𝔖.P j d).compLeft O
  have down (a) : 𝔉.Down fun j => (X a j).map (f j) := ((h a).2.map (x := fun p q : O => if p = q then _ else 0) fun _ _ => by split_ifs; exacts [coef lies, .zero]).of_eq fun j => by
    rw [← Submodule.map_comp]; congr 1; refine LinearMap.ext fun _ => funext fun _ => by simp [f, ite_apply, DFunLike.ite_apply]
  have eq (j) : Len (⨆ a, (X (.inl a) j).map (f j)) (⨆ a, (X (.inr a) j).map (f j)) = Len (⨆ a, X (.inl a) j) (⨆ a, X (.inr a) j) := by
    have all {γ : Type} (e : γ → _) : ⨆ a, X (e a) j ≤ .pi .univ fun _ => 𝔓.mark Q ⊤ fun _ => 𝕊.q j * d := iSup_le fun _ w m o _ => (h _).1 j w m o
    rw [← Submodule.map_iSup, ← Submodule.map_iSup, Len.map_left]
    refine (Len.anti_right (Submodule.le_comap_map ..)).antisymm (le_trans (Len.anti_right (show (⨆ a, X (.inl a) j) ⊓ .comap (f j) ((⨆ a, X (.inr a) j).map (f j)) ≤ _ from fun x ⟨m, z, n, e⟩ => ?_)) (by simp [Len.inf_right]))
    refine Set.mem_of_eq_of_mem (funext fun o => ?_) n
    exact sub_eq_zero.1 (𝔖.inj pos mem _ (sub_mem (all _ m o trivial) (all _ n o trivial)) ((map_sub ..).trans
      (sub_eq_zero.2 (funext fun p => (isUnit_unop.1 (within j).unit).mul_right_cancel (congrFun₂ e.symm o p)))))
  rw [← eq, ← eq]
  refine Fall.Down.len_eq (t := s) width (.iSup fun _ => down _) (.iSup fun _ => down _) (fun j => ⟨fun x m o => ?_, by grw [← Submodule.map_iSup, ← Submodule.map_iSup, ← QuaternionForms.map_mulϖ, deep]⟩) j k
  refine (iSup_le fun a => ?_ : _ ≤ (ball .univ 0).comap (.proj o : (O → Row E ν Q.Λ (b j)) →ₗ[(𝒪 E)ᵐᵒᵖ] _)) m
  rintro _ ⟨w, m, rfl⟩ p t; exact le_v_times (within j).le (l _ j w m o p t)

end Scope
end Arakelov.Arch
