import Gln.GaussianModel.FormsAsCovers.HallTheorem.Angles.HallPencils.HallWildCoefficients
import Gln.GaussianModel.FormsAsCovers.HallTheorem.Angles.HallPencils.GenericCorankCuts

noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace FormsAsCovers.Hall.Angles

open CategoryTheory Limits RamanujanBound Finset
open GaussianFoundations (Site)
open GaussianFoundations.Laurent (OpField Lies exists_lies lin Op)

variable {F K : Type} [OpField F] [OpField K] [IsHard (lin K)] {ι κ α : Type} [Fintype ι] [Fintype κ] {S : Set Site} {ε c : ℝ}

section
variable {D : Type*} [Category D] [Abelian D] [SemiLength D] {X : D} (ρ : K →+* End X)

theorem hall_coefficients {f : α → End X} (central : ∀ i x, Commute (f i) (ρ x)) {φ : Bool → κ → End X} (m : ∀ v k, φ v k ∈ wilds ρ)
    (comm : ∀ v k i, Commute (f i) (φ v k)) {x y : κ → ι → K} (hom : ∀ k l, φ true k * ρ (y k l) = ρ (x k l) * φ false k) {a b : κ → End X}
    (ha : ∀ k, a k ∈ Subring.closure (.range ρ ∪ .range f)) (hb : ∀ k, b k ∈ Subring.closure (.range ρ ∪ .range f)) (pos : 0 < ε) :
    ∃ ψ ψ' : κ → K, (∀ k l, ‖ψ k * y k l - x k l * ψ' k‖ ≤ ε) ∧
      RamanujanBound.rank (∑ k, a k * φ true k * b k).asHom ≤ RamanujanBound.rank (∑ k, a k * ρ (ψ k) * b k).asHom + len X * ε := by
  obtain z | large := (len_nonneg X).eq_or_lt
  · exact ⟨0, 0, by simp [pos.le], (rank_le_src _).trans (by simp [← z])⟩
  let Φ := FreeRing.lift (Sum.elim (Sum.elim ρ f) (Function.uncurry φ))
  have : Small.{0} Φ.range := small_range Φ
  let e := Shrink.ringEquiv.{0} Φ.range
  obtain ⟨N, _, g, h⟩ : ∃ (N : GaussianFoundations.Lin) (_ : GaussianFoundations.Ranked N) (g : Φ.range →+* Op N), ∀ a, RamanujanBound.rank a.1.asHom = len X * ‖g a‖ := by
    obtain ⟨N, _, g, h⟩ := exists_lin_action (Φ.range.subtype.comp e.toRingHom) large
    exact ⟨N, ‹_›, g.comp e.symm.toRingHom, fun a => by simpa using h (e.symm a)⟩
  let ρ' := ρ.codRestrict Φ.range fun x => ⟨.of (.inl (.inl x)), FreeRing.lift_of ..⟩
  let f' (i) : Φ.range := ⟨f i, .of (.inl (.inr i)), FreeRing.lift_of ..⟩
  let φ' (v k) : Φ.range := ⟨φ v k, .of (.inr (v, k)), FreeRing.lift_of ..⟩
  have move {p q : Φ.range} (c : Commute p.1 q.1) : Commute (g p) (g q) := .map (x := p) (y := q) (Subtype.ext c) g
  have le : Subring.closure (.range ρ ∪ .range f) ≤ ((words (g.comp ρ') (.range fun i => g (f' i))).comap g).map Φ.range.subtype := Subring.closure_le.2 <| by
    rintro _ (⟨x, rfl⟩ | ⟨i, rfl⟩)
    exacts [⟨ρ' x, Subring.subset_closure (.inl ⟨x, rfl⟩), rfl⟩, ⟨f' i, Subring.subset_closure (.inr ⟨i, rfl⟩), rfl⟩]
  choose a' ma ea using fun k => le (ha k)
  choose b' mb eb using fun k => le (hb k)
  have mem (v k) : g (φ' v k) ∈ wilds (g.comp ρ') ⊓ .centralizer (.range fun i => g (f' i)) :=
    ⟨mem_wilds.2 ((mem_wilds.1 (m v k)).imp fun _ => .imp_right fun m => mem_wild.2 fun x o => move (mem_wild.1 m x o)),
      Set.forall_mem_range.2 fun i => move (comm v k i)⟩
  obtain ⟨ψ, ψ', near, big⟩ := hall_hom_words (ρ := g.comp ρ') (x := x) (y := y) (fun x => Set.forall_mem_range.2 fun i => move (p := f' i) (central i x)) (mem true) (mem false)
    (fun k l => by simpa using congrArg g (show φ' true k * ρ' (y k l) = ρ' (x k l) * φ' false k from Subtype.ext (hom k l))) ma mb pos
  refine ⟨ψ, ψ', near, ?_⟩
  have := mul_le_mul_of_nonneg_left big large.le
  simp only [RingHom.comp_apply, ← map_mul, ← map_sum, mul_add, ← h] at this
  simpa [← ea, ← eb, φ', ρ'] using this

theorem hall_pencil {f : Option (ι ⊕ κ) → End X} (central : ∀ i x, Commute (f i) (ρ x)) (l : ∀ i, f (some (.inl i)) * f none = f (some (.inl i)))
    (r : ∀ k, f (some (.inr k)) * f none = 0) {φ : κ → End X} (m : ∀ k, φ k ∈ wilds ρ) (comm : ∀ k i, Commute (f i) (φ k)) {x y w : ι → K}
    (hom : ∀ k l, φ k * ρ (y l) = ∑ i, ρ (x l * w i) * φ k * ρ (y i)) (e e' : K) (pos : 0 < ε) :
    ∃ ψ ψ' : κ → K, (∀ k l, ‖ψ k * y l - x l * ψ' k‖ ≤ ε) ∧ RamanujanBound.rank (∑ o, Sum.elim (ρ <| x ·) (ρ e' * φ · * ρ e) o * f o).asHom ≤
      RamanujanBound.rank (∑ o, ρ (Sum.elim x (e' * ψ · * e) o) * f o).asHom + len X * ε := by
  have mρ (x) : ρ x ∈ Subring.closure (.range ρ ∪ .range f) := Subring.subset_closure (by simp)
  have mf (i) : f i ∈ Subring.closure (.range ρ ∪ .range f) := Subring.subset_closure (by simp)
  obtain ⟨ψ, ψ', near, big⟩ := hall_coefficients ρ central (κ := Option κ) (φ := fun v k => k.elim 1 fun k => cond v (φ k) (∑ i, ρ (w i) * φ k * ρ (y i)))
    (fun | _, none => one_mem _ | true, some k => m k | false, some k => sum_mem fun _ _ => mul_mem (mul_mem (act_mem_wilds ..) (m k)) (act_mem_wilds ..))
    (fun | _, none, _ => .one_right _ | true, some k, i => comm k i
         | false, some k, i => .sum_right _ _ _ fun _ _ => ((central ..).mul_right (comm k i)).mul_right (central ..))
    (x := fun k => k.elim 0 fun _ => x) (y := fun k => k.elim 0 fun _ => y) 
    (fun | none, _ => by simp | some k, l => (hom k l).trans (by simp [-End.mul_def, mul_sum, mul_assoc]))
    (a := fun k => k.elim (∑ i, ρ (x i) * f (some (.inl i))) fun _ => ρ e') (b := fun k => k.elim (f none) fun k => ρ e * f (some (.inr k)))
    (fun | none => sum_mem fun _ _ => mul_mem (mρ _) (mf _) | some _ => mρ _) (fun | none => mf _ | some _ => mul_mem (mρ _) (mf _)) pos
  refine ⟨(ψ ·), (ψ' ·), fun k => near k, le_of_eq_of_le (by simp [-End.mul_def, -End.one_def, mul_assoc, sum_mul, l]) (big.trans (add_le_add (le_of_eq_of_le (congrArg _ ?_)
    (rank_comp_le_right (f none * (ρ (ψ none) - 1) + 1).asHom _)) le_rfl))⟩
  show (∑ k, _ : End X) = (∑ o, _) * (_ + 1)
  have l' (i z) := (mul_assoc ..).symm.trans congr($(l i) * z)
  have r' (k z) := (mul_assoc ..).symm.trans congr($(r k) * z)
  simp [-End.mul_def, -End.one_def, mul_add, add_mul, sum_mul, mul_assoc, ← (central none _).eq, l', r', mul_sub, l, r]; abel

end

section
variable {V D : Type*} [Category V] [Abelian V] [Category D] [Abelian D] [SemiLength D] {A : Pencil ι V} {B X : V}

def letters (s : κ → (B ⟶ A.tgt)) (o : Option (ι ⊕ κ)) : (A.src ⊞ B) ⊞ A.tgt ⟶ (A.src ⊞ B) ⊞ A.tgt :=
  o.elim (biprod.fst ≫ biprod.fst ≫ biprod.inl ≫ biprod.inl) (biprod.fst ≫ (A.join s).map · ≫ biprod.inr)

theorem rank_letters (G : V ⥤ D) [G.Additive] (s : κ → (B ⟶ A.tgt)) (ν : ι ⊕ κ → ∀ X, G.obj X ⟶ G.obj X) (n : ∀ o {X Y} (f : X ⟶ Y), G.map f ≫ ν o Y = ν o X ≫ G.map f) :
    RamanujanBound.rank (∑ o, G.map (letters s (some o)) ≫ ν o _) =
      RamanujanBound.rank (biprod.desc (∑ i, G.map (A.map i) ≫ ν (.inl i) _) (∑ k, G.map (s k) ≫ ν (.inr k) _)) := by
  have : Epi (biprod.lift (G.map (biprod.fst : A.src ⊞ B ⟶ _)) (G.map biprod.snd)) :=
    epi_of_epi_fac (f := biprod.desc (G.map biprod.inl) (G.map biprod.inr)) (h := 𝟙 _) (by ext <;> simp [← G.map_comp])
  rw [← rank_epi_comp (biprod.lift (G.map biprod.fst) (G.map biprod.snd)), ← rank_epi_comp (G.map (biprod.fst (Y := A.tgt))) (_ ≫ _),
    ← rank_comp_mono (_ ≫ _) (G.map (biprod.inr (X := A.src ⊞ B)))]
  congr 1; simp [letters, Preadditive.comp_sum, Preadditive.sum_comp, n _ biprod.inr]

theorem rank_conj {R : Type} [Ring R] {X : D} (σ : R →+* End X) {f : ι → (X ⟶ X)} (c : ∀ i x, act σ x ≫ f i = f i ≫ act σ x) (θ : Rˣ) {z z' : ι → R}
    (h : ∀ i, θ * z i = z' i * θ) : RamanujanBound.rank (∑ i, f i ≫ act σ (z i)) = RamanujanBound.rank (∑ i, f i ≫ act σ (z' i)) :=
  let e : X ≅ X := ⟨act σ θ, act σ ↑θ⁻¹, by simp, by simp⟩
  rank_congr e e (by simp [e, Preadditive.comp_sum, Preadditive.sum_comp, fun i => reassoc_of% c i θ, h])

end

theorem exists_conj_on [Countable α] (big : S.Infinite) (z : α → F) : ∃ (θ : Fˣ) (z' : α → F), ∀ i, Lies S (z' i) ∧ θ * z i = z' i * θ := by
  obtain ⟨x, all⟩ := Set.countable_iff_exists_subset_range.1 (Set.countable_range z)
  obtain ⟨U, c, l⟩ := exists_lies z
  obtain ⟨n, inj⟩ := Set.countable_iff_exists_injOn.1 c
  obtain ⟨g, e⟩ := Site.exists_extend c ((Subtype.val_injective.comp big.natEmbedding.injective).comp_injOn inj)
  obtain ⟨_, ⟨θ, rfl⟩, -, h⟩ := OpField.swaps g ∅ x (by simp) (by simp)
  exact ⟨θ, g • z, fun i => ⟨((l.apply i).image g).mono (Set.image_subset_iff.2 fun s m => by simp [e s m]), let ⟨n, e⟩ := all ⟨i, rfl⟩; by simpa [e] using h n⟩⟩

variable {V M : Type 1} [Category.{1} V] [Abelian V] [Category.{1} M] [Abelian M] [SemiLength M] {T : V ⥤ M} [T.Additive] [PreservesFiniteColimits T]

structure Action.Through (a : Action (ℕ → F) T) (π : (ℕ → F) →+* K) (S : Set Site) : Prop where
  onto : Function.Surjective π
  smul (g : GaussianFoundations.Laurent.Sym) (x) : π (g • x) = g • π x
  null {x} (X : V) : π x = 0 → RamanujanBound.rank (a.tens (𝟙 X) x) = 0
  spectators {X : V} {α : Type} [Finite α] (f : α → (X ⟶ X)) : ∃ σ : (ℕ → F) →+* End (T.obj X),
    (∀ i x, act σ x ≫ T.map (f i) = T.map (f i) ≫ act σ x) ∧ (∀ x, Lies S x → act σ x = act (a.ρ X) x) ∧
      ∀ x, Lies Sᶜ x → ∃ (Y : V) (p q : Y ⟶ X), Epi (T.map p) ∧ T.map p ≫ act σ x = T.map q

theorem Action.Through.exists_near {a : Action (ℕ → F) T} {π : (ℕ → F) →+* K} (t : a.Through π S) (cS : S.Countable) (big : S.Infinite) {e e' : ℕ → F}
    {y x w : ι → ℕ → F} (lies : Lies S (e, e', y, x, w)) (i : e * e = e) (l : ∀ i, e * y i = y i) (i' : e' * e' = e') (l' : ∀ i, e' * x i = x i)
    (inv : ∀ l, ∑ i, x l * w i * x i = x l) {A A' : Pencil ι V} {s : κ → A.Hom A'}
    (h : ∀ t : Pencil.Cut s 1, a.gain e' x t.B'.map (t.u' 0).tgt - a.gain e y t.B.map (t.u 0).tgt ≤ c) (pos : 0 < ε) :
    ∃ ψ ψ' : κ → ℕ → F, (∀ k l, ‖π (ψ k * y l - x l * ψ' k)‖ ≤ ε) ∧
      RamanujanBound.rank (a.tens (𝟙 A'.tgt) e') - RamanujanBound.rank (biprod.desc (a.mat x A'.map) (a.mat (e' * ψ · * e) (s · |>.tgt))) ≤ c + ε := by
  obtain ⟨E, τ, nat, hom, large⟩ := a.exists_wild i l i' l' h inv
  let X := (A'.src ⊞ A.tgt) ⊞ A'.tgt
  let f : _ → (X ⟶ X) := letters (s · |>.tgt)
  obtain ⟨σ, central, same, fraction⟩ := t.spectators f
  have ranks {β : Type} [Fintype β] (f : β → (X ⟶ X)) (c : ∀ i x, act σ x ≫ T.map (f i) = T.map (f i) ≫ act σ x) (z) :
      RamanujanBound.rank (∑ i, T.map (f i) ≫ act σ (z i)) = RamanujanBound.rank (a.mat z f) := by
    obtain ⟨θ, z', h⟩ := exists_conj_on big (Function.uncurry z)
    have k (i) : Units.map (Pi.constMonoidHom ℕ F) θ * z i = (fun n => z' (i, n)) * Units.map (Pi.constMonoidHom ℕ F) θ := funext fun n => (h (i, n)).2
    refine (rank_conj σ c _ k).trans (.trans ?_ (rank_conj (a.ρ X) (fun i => a.natural (f i)) _ k).symm)
    simp only [fun i => same (fun n => z' (i, n)) (GaussianFoundations.Laurent.lies_pi.2 fun _ => (h _).1)]
  obtain ⟨ρ, hρ⟩ : ∃ ρ : K →+* End (E.J.obj (T.obj X)), ∀ x, ρ (π x) = E.J.map (act σ x) :=
    ⟨π.liftOfSurjective t.onto ⟨mapAction σ E.J.toFunctor, fun x z => rank_eq_zero_iff.1 ((rank_map E.J.toFunctor (act σ x)).trans (by
      simpa [Action.mat, t.null X z] using ranks (fun _ : Unit => 𝟙 X) (by simp) fun _ => x))⟩, π.liftOfRightInverse_comp_apply _ _ _⟩
  have on {x} (l : Lies S x) : ρ (π x) = E.J.map (a.tens (𝟙 X) x) := by rw [hρ, same x l, a.tens_id]
  simp only [GaussianFoundations.Laurent.lies_prod] at lies
  obtain ⟨le, le', ly, lx, lw⟩ := lies
  obtain ⟨η, η0, small⟩ := exists_pos_mul_lt pos (len (E.J.obj (T.obj X)) + 1)
  have := mul_nonneg (len_nonneg (E.J.obj (T.obj X))) η0.le
  obtain ⟨ψ, ψ', near, le⟩ := hall_pencil ρ (f := fun o => E.J.map (T.map (f o))) (φ := fun k => τ k X) (x := (π <| x ·)) (y := (π <| y ·)) (w := (π <| w ·))
    (fun o => t.onto.forall.2 fun x => by simpa [commute_iff_eq, hρ] using E.J.congr_map (central o x)) (by simp [← Functor.map_comp, f, letters])
    (by simp [← Functor.map_comp, f, letters]) (fun k => mem_wilds.2 ⟨S, cS, mem_wild.2 <| t.onto.forall.2 fun x o => by
      obtain ⟨g, fix, o⟩ := o.exists_copy cS (GaussianFoundations.Laurent.Nominal.lies x)
      obtain ⟨Y, p, q, _, e⟩ := fraction _ o
      rw [← fix, ← t.smul, hρ]
      refine (cancel_epi (E.J.map (T.map p))).1 ?_
      rw [End.mul_def, End.mul_def, reassoc_of% nat k p, ← E.J.map_comp, ← E.J.map_comp_assoc, e, nat]⟩) (fun k o => (nat k _).symm)
    (fun k j => by
      simp only [map_mul, on (ly.apply _), on (lx.apply _), on (lw.apply _), End.mul_def, ← E.J.map_comp, a.tens_comp, Category.id_comp]; exact hom k X j)
    (π e) (π e') η0
  obtain ⟨ψ, rfl⟩ := t.onto.comp_left ψ
  obtain ⟨ψ', rfl⟩ := t.onto.comp_left ψ'
  refine ⟨ψ, ψ', fun k l => le_trans (by simpa using near k l) (show η ≤ ε by linarith), ?_⟩
  have n (z) {X Y : V} (f : X ⟶ Y) : E.J.map (T.map f) ≫ E.J.map (a.tens (𝟙 _) z) = E.J.map (a.tens (𝟙 _) z) ≫ E.J.map (T.map f) := by
    simp only [← E.J.map_comp, a.tens_id, a.natural]
  have h₁ := rank_letters (T ⋙ E.J.toFunctor) (s · |>.tgt)
    (Sum.elim (fun i X => E.J.map (a.tens (𝟙 X) (x i))) fun k X => E.J.map (a.tens (𝟙 X) e) ≫ τ k X ≫ E.J.map (a.tens (𝟙 X) e'))
    (by rintro (_ | k) _ _ f; exacts [n _ f, by simp [reassoc_of% n e f, reassoc_of% nat k f, n]])
  have h₂ := (ranks (f <| some ·) (fun _ => central _) (Sum.elim x (e' * ψ · * e))).trans
    (rank_letters T (s · |>.tgt) (fun o X => act (a.ρ X) (Sum.elim x (e' * ψ · * e) o)) fun _ _ _ f => (a.natural f _).symm)
  rw [← one_mul (RamanujanBound.rank _), ← rank_map E.J.toFunctor, Functor.map_sum] at h₂
  suffices RamanujanBound.rank (a.tens (𝟙 A'.tgt) e') - c ≤
    RamanujanBound.rank (biprod.desc (a.mat x A'.map) (a.mat (e' * ψ · * e) (s · |>.tgt))) + len (E.J.obj (T.obj X)) * η by linarith
  refine large.trans (le_of_eq_of_le (.trans ?_ (h₁.symm.trans ?_)) (le.trans_eq (congrArg (· + _) (.trans ?_ h₂))))
  · simp [Action.mat, a.tens_apply]
  · refine congrArg RamanujanBound.rank (sum_congr rfl fun o _ => ?_)
    cases o <;> simp [on (lx.apply _), on ‹Lies S e›, on le', f, X]
  · refine congrArg RamanujanBound.rank (sum_congr rfl fun o _ => ?_)
    rw [E.J.map_comp, ← hρ]; cases o <;> simp

end FormsAsCovers.Hall.Angles
