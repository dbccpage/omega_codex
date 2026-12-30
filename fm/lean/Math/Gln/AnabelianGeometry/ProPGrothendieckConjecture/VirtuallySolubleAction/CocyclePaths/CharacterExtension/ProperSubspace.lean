import Gln.AnabelianGeometry.ProPGrothendieckConjecture.VirtuallySolubleAction.Statements.GradedSimple
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.FrattiniDescent.CharacterExtension.CyclotomicIntegers

noncomputable section
namespace ProPGrothendieck.VirtuallySolubleAction
open Module
open scoped Classical
structure SubspaceFamilyData (C E X : Type) [Field C] [AddCommGroup E] [Module C E] [CommMonoid X] where
  Gd : Set X
  D : Submonoid X
  B : X → Submodule C E
  P : X → X → Submodule C (End C E)
  fd : ∀ χ, FiniteDimensional C (B χ)
  gd : ∀ {χ ζ}, χ ∈ Gd → ζ ∈ D → χ * ζ ∈ Gd
  tr : ∀ χ ω {ζ}, ζ ∈ D → P (χ * ζ) (ω * ζ) = P χ ω
  cp : ∀ {χ χ' ω A A'}, χ ∈ Gd → χ' ∈ Gd → ω ∈ Gd → A ∈ P χ' ω → A' ∈ P χ χ' → A * A' ∈ P χ ω
  pr : ∀ {χ ω A c}, χ ∈ Gd → ω ∈ Gd → A ∈ P χ ω → c ∈ B χ → A c ∈ B ω
namespace SubspaceFamilyData
variable {C E X G : Type} [Field C] [AddCommGroup E] [Module C E] [CommMonoid X] [Group G] (T : SubspaceFamilyData C E X)
def IsPathTransitive (B : X → Submodule C E) : Prop := ∀ χ ∈ T.Gd, ∀ ω ∈ T.Gd, ∀ c ∈ B χ, c ≠ 0 → ∀ c' ∈ B ω, ∃ A ∈ T.P χ ω, A c = c'
def IsStructurePreservingAction (γ : G →* Monoid.End X) (a : G →* AddMonoid.End E) : Prop := ∀ g, (∀ χ ∈ T.Gd, γ g χ ∈ T.Gd) ∧ (∀ ζ ∈ T.D, γ g ζ ∈ T.D) ∧ (∀ χ, ∀ c ∈ T.B χ, a g c ∈ T.B (γ g χ)) ∧
  ∀ χ ω, ∀ A ∈ T.P χ ω, ∃ A' ∈ T.P (γ g χ) (γ g ω), ∀ x, A' (a g x) = a g (A x)
def HaveSameAnnihilator (η χ : X) (c c' : E) : Prop := η ∈ T.D ∧ χ ∈ T.Gd ∧ c ∈ T.B χ ∧ c' ∈ T.B (χ * η) ∧ c ≠ 0 ∧ ∀ A ∈ T.P χ χ, A c = 0 ↔ A c' = 0
variable {T} {η η' χ ω : X} {c c' c'' : E} {A : End C E} {γ : G →* Monoid.End X} {a : G →* AddMonoid.End E} (ts : T.IsPathTransitive T.B)
theorem iv (g : G) (x : E) : a g⁻¹ (a g x) = x := by
  show (a g⁻¹ * a g) x = x
  rw [← map_mul, inv_mul_cancel, map_one]; rfl
theorem action_inv_apply_apply₃ (g : G) (x : X) : γ g⁻¹ (γ g x) = x := by
  show (γ g⁻¹ * γ g) x = x
  rw [← map_mul, inv_mul_cancel, map_one]; rfl
theorem az (g : G) {x : E} : a g x = 0 ↔ x = 0 := ⟨fun o => by rw [← iv (a := a) g x, o, map_zero], fun o => by rw [o, map_zero]⟩
theorem sy (s : T.IsStructurePreservingAction γ a) (g : G) (l : T.HaveSameAnnihilator η χ c c') : T.HaveSameAnnihilator (γ g η) (γ g χ) (a g c) (a g c') := by
  obtain ⟨h0, h1, h2, h3, h4, h5⟩ := l
  refine ⟨(s g).2.1 _ h0, (s g).1 _ h1, (s g).2.2.1 _ _ h2, map_mul (γ g) χ η ▸ (s g).2.2.1 _ _ h3, mt (az g).1 h4, fun A m => ?_⟩
  obtain ⟨A', m', e⟩ := (s g⁻¹).2.2.2 _ _ A m
  rw [action_inv_apply_apply₃] at m'
  rw [← az (a := a) g⁻¹, ← e, ← az (a := a) g⁻¹ (x := A _), ← e, iv, iv, h5 A' m']
theorem ml (l : T.HaveSameAnnihilator η χ c c') (l' : T.HaveSameAnnihilator η' (χ * η) c' c'') : T.HaveSameAnnihilator (η * η') χ c c'' :=
  ⟨mul_mem l.1 l'.1, l.2.1, l.2.2.1, mul_assoc χ η η' ▸ l'.2.2.2.1, l.2.2.2.2.1, fun A m => (l.2.2.2.2.2 A m).trans (l'.2.2.2.2.2 A ((T.tr _ _ l.1).ge m))⟩
include ts
theorem ne (l : T.HaveSameAnnihilator η χ c c') : c' ≠ 0 := fun o => by
  obtain ⟨h0, h1, h2, h3, h4, h5⟩ := l
  obtain ⟨A, m, e⟩ := ts _ h1 _ h1 c h2 h4 c h2
  exact h4 (e.symm.trans ((h5 A m).2 (by rw [o, map_zero])))
theorem al (l : T.HaveSameAnnihilator η χ c c') (w : ω ∈ T.Gd) (m : A ∈ T.P χ ω) : A c = 0 ↔ A c' = 0 := by
  have n := ne ts l
  obtain ⟨h0, h1, h2, h3, h4, h5⟩ := l
  refine ⟨fun o => by_contra fun u => ?_, fun o => by_contra fun u => ?_⟩
  · obtain ⟨F, f, e⟩ := ts _ (T.gd w h0) _ (T.gd h1 h0) _ (T.pr (T.gd h1 h0) (T.gd w h0) ((T.tr _ _ h0).ge m) h3) u c' h3
    exact n (e.symm.trans ((h5 _ (T.cp h1 w h1 ((T.tr _ _ h0).le f) m)).1 (by rw [End.mul_apply, o, map_zero])))
  · obtain ⟨F, f, e⟩ := ts _ w _ h1 _ (T.pr h1 w m h2) u c h2
    exact h4 (e.symm.trans ((h5 _ (T.cp h1 w h1 f m)).2 (by rw [End.mul_apply, o, map_zero])))
theorem mv (l : T.HaveSameAnnihilator η χ c c') (w : ω ∈ T.Gd) (m : A ∈ T.P χ ω) (n : A c ≠ 0) : T.HaveSameAnnihilator η ω (A c) (A c') :=
  ⟨l.1, w, T.pr l.2.1 w m l.2.2.1, T.pr (T.gd l.2.1 l.1) (T.gd w l.1) ((T.tr _ _ l.1).ge m) l.2.2.2.1, n, fun F f => al (A := F * A) ts l w (T.cp l.2.1 w w f m)⟩
theorem fx (l : T.HaveSameAnnihilator η χ c c') (m : A ∈ T.P χ χ) (e : A c = c) : A c' = c' := by
  obtain ⟨h0, h1, h2, h3, h4, h5⟩ := l
  have g := T.gd h1 h0
  have b := sub_mem (T.pr g g ((T.tr _ _ h0).ge m) h3) h3
  refine sub_eq_zero.1 (by_contra fun n => ?_)
  obtain ⟨F, f, o⟩ := ts _ g _ g _ b n _ b
  have f := (T.tr _ _ h0).le f
  exact n (o.symm.trans ((map_sub F _ _).trans ((h5 _ (sub_mem (T.cp h1 h1 h1 f m) f)).1 (by simp [e]))))
variable [IsAlgClosed C]
theorem uq (l : T.HaveSameAnnihilator η χ c c') (l' : T.HaveSameAnnihilator η χ c c'') : ∃ s : C, c'' = s • c' := by
  have g := T.gd l.2.1 l.1
  have k : T.HaveSameAnnihilator 1 (χ * η) c' c'' := ⟨one_mem _, g, l.2.2.2.1, (mul_one (χ * η)).symm ▸ l'.2.2.2.1, ne ts l, fun A m => (l.2.2.2.2.2 A ((T.tr _ _ l.1).le m)).symm.trans (l'.2.2.2.2.2 A ((T.tr _ _ l.1).le m))⟩
  have b := l'.2.2.2.1
  generalize χ * η = ω at g k b
  have := T.fd ω
  let ev (x : E) (m : x ∈ T.B ω) : T.P ω ω →ₗ[C] T.B ω := ((LinearMap.applyₗ x).comp (T.P ω ω).subtype).codRestrict _ fun A => T.pr g g A.2 m
  obtain ⟨r, e⟩ := (ev c' k.2.2.1).exists_rightInverse_of_surjective (LinearMap.range_eq_top.2 fun x => let ⟨A, m, e⟩ := ts _ g _ g _ k.2.2.1 k.2.2.2.2.1 x x.2; ⟨⟨A, m⟩, Subtype.ext e⟩)
  have : Nontrivial (T.B ω) := ⟨⟨⟨_, k.2.2.1⟩, 0, fun o => k.2.2.2.2.1 (congrArg Subtype.val o)⟩⟩
  obtain ⟨s, o⟩ := End.exists_eigenvalue ((ev c'' b).comp r)
  obtain ⟨x, o⟩ := o.exists_hasEigenvector
  have e1 : (r x).1 c' = x := congrArg Subtype.val (LinearMap.congr_fun e x)
  have e2 : (r x).1 c'' = s • x.1 := congrArg Subtype.val o.apply_eq_smul
  obtain ⟨F, f, u⟩ := ts _ g _ g x x.2 (fun z => o.2 (Subtype.ext z)) _ k.2.2.1
  exact ⟨s, by rw [← fx ts k (T.cp g g g f (r x).2) (by rw [End.mul_apply, e1, u]), End.mul_apply, e2, map_smul, u]⟩
theorem sc (s : T.IsStructurePreservingAction γ a) (σ : G → C → C) (hσ : ∀ g t x, a g (t • x) = σ g t • a g x) (l : T.HaveSameAnnihilator η χ c c') : ∃ μ : G → C, ∀ g, γ g η = η → μ g ≠ 0 ∧ (∀ h, γ h η = η → μ (g * h) = μ g * σ g (μ h)) ∧
    ∀ t t' : C, γ g χ = χ → a g c = t • c → a g c' = t' • c' → t' = μ g * t := by
  have w := fun g => (s g).1 _ l.2.1
  have n := fun g => mt (az (a := a) g).1 (ne ts l)
  have : ∀ g, γ g η = η → ∃ t : C, ∀ A ∈ T.P χ (γ g χ), A c = a g c → a g c' = t • A c' := fun g e => by
    have k := sy s g l
    rw [e] at k
    obtain ⟨A, m, o⟩ := ts _ l.2.1 _ (w g) c l.2.2.1 l.2.2.2.2.1 _ k.2.2.1
    obtain ⟨t, u⟩ := uq ts (mv ts l (w g) m (o ▸ k.2.2.2.2.1)) (o ▸ k)
    exact ⟨t, fun A' m' o' => by rw [u, sub_eq_zero.1 ((al ts l (w g) (sub_mem m m')).1 (by simp [o, o']))]⟩
  choose! μ hμ using this
  have ex := fun g => ts _ l.2.1 _ (w g) c l.2.2.1 l.2.2.2.2.1 _ ((s g).2.2.1 _ _ l.2.2.1)
  refine ⟨μ, fun g e => ?_⟩
  obtain ⟨A, m, o⟩ := ex g
  refine ⟨fun z => n g (by rw [hμ g e A m o, z, zero_smul]), fun h e' => ?_, fun t t' u v v' => ?_⟩
  · obtain ⟨F, f, u⟩ := ex h
    obtain ⟨F', f', v⟩ := (s g).2.2.2 _ _ F f
    have mγ : ∀ x, γ (g * h) x = γ g (γ h x) := fun x => by rw [map_mul]; rfl
    have ma : ∀ x, a (g * h) x = a g (a h x) := fun x => by rw [map_mul]; rfl
    have k := hμ (g * h) (by rw [mγ, e', e]) (F' * A) (T.cp l.2.1 (w g) (w _) (mγ χ ▸ f') m) (by rw [End.mul_apply, o, v, u, ma])
    have k' : a (g * h) c' = (μ g * σ g (μ h)) • (F' * A) c' := by rw [ma, hμ h e' F f u, hσ, ← v, hμ g e A m o, map_smul, smul_smul, mul_comm]; rfl
    exact smul_left_injective C (fun z => n (g * h) (by rw [k, z, smul_zero])) (k.symm.trans k')
  · obtain ⟨F, f, o⟩ := ts _ l.2.1 _ l.2.1 c l.2.2.1 l.2.2.2.2.1 c l.2.2.1
    have := hμ g e (t • F) (u.symm ▸ Submodule.smul_mem _ t f) (by rw [LinearMap.smul_apply, o, v])
    rw [v', LinearMap.smul_apply, fx ts l f o, smul_smul] at this
    exact smul_left_injective C (ne ts l) this
omit [IsAlgClosed C] in
theorem fi {p : ℕ} [Fact p.Prime] {Q : Type} [Group Q] (ι : Q →* G) (s : T.IsStructurePreservingAction γ a) [Finite T.D] (pw : ∀ ζ ∈ T.D, ζ ^ p = 1) (k : ∀ q, ∃ n, ∀ ζ, γ (ι (q ^ p ^ n)) ζ = ζ) (l : T.HaveSameAnnihilator η χ c c') (n : η ≠ 1) :
    ∃ η χ c c', T.HaveSameAnnihilator η χ c c' ∧ η ≠ 1 ∧ ∀ q, γ (ι q) η = η := by
  let S : Submonoid X :=
    { carrier := {η | ∃ χ c c', T.HaveSameAnnihilator η χ c c'}
      one_mem' := ⟨χ, c, c, one_mem _, l.2.1, l.2.2.1, (mul_one χ).symm ▸ l.2.2.1, l.2.2.2.2.1, fun _ _ => .rfl⟩
      mul_mem' := fun ⟨χ, c, c', l⟩ ⟨ω, d, d', l'⟩ => by
        obtain ⟨A, m, rfl⟩ := ts _ l'.2.1 _ (T.gd l.2.1 l.1) d l'.2.2.1 l'.2.2.2.2.1 c' l.2.2.2.1
        exact ⟨χ, c, _, ml l (mv ts l' (T.gd l.2.1 l.1) m (ne ts l))⟩ }
  have le : S ≤ T.D := fun _ ⟨_, _, _, l⟩ => l.1
  have : Finite S := .of_injective _ (Submonoid.inclusion_injective le)
  have ps : ∀ z : S, z ^ p = 1 := fun z => Subtype.ext (pw _ (le z.2))
  let _ : Group S := groupOfIsUnit fun z => .of_pow_eq_one (ps z) (Fact.out : p.Prime).ne_zero
  have : Nontrivial S := ⟨⟨⟨η, _, _, _, l⟩, 1, fun o => n (congrArg Subtype.val o)⟩⟩
  let _ : MulAction Q S :=
    { smul := fun q z => ⟨γ (ι q) z, let ⟨_, _, _, l⟩ := z.2; ⟨_, _, _, sy s _ l⟩⟩
      one_smul := fun z => Subtype.ext (show γ (ι 1) z = z by rw [map_one, map_one]; rfl)
      mul_smul := fun q r z => Subtype.ext (show γ (ι (q * r)) z = γ (ι q) (γ (ι r) z) by rw [map_mul, map_mul]; rfl) }
  obtain ⟨⟨z, χ, c, c', l⟩, n, o⟩ := IR.t2_fix (p := p) (Q := Q) (H := S) (fun z => ⟨1, (congrArg (z ^ ·) (pow_one p)).trans (ps z)⟩) (fun q => Subtype.ext (map_one (γ (ι q)))) fun q => (k q).imp fun n e z => Subtype.ext (e z)
  exact ⟨z, χ, c, c', l, fun e => n (Subtype.ext e), fun q => congrArg Subtype.val (o q)⟩
end SubspaceFamilyData
section
variable {C E U G : Type} [Field C] [AddCommGroup E] [Module C E] [Group U] [Group G] (t : U →* End C E)
def tbT (χ : U →* C) : U →* End C E := ⟨⟨fun u => χ u • t u, by simp⟩, fun u v => by simp only [map_mul, smul_mul_smul_comm]⟩
theorem tbT_mul_character (χ ζ : U →* C) (u) (x : E) : tbT t (χ * ζ) u x = ζ u • tbT t χ u x := by
  show (χ u * ζ u) • t u x = ζ u • χ u • t u x
  rw [smul_smul, mul_comm]
theorem tbT_mul_apply (χ : U →* C) (u v) (x : E) : tbT t χ (u * v) x = tbT t χ u (tbT t χ v x) := by rw [map_mul]; rfl
def invariantSubspaceOfFamily (T : SubspaceFamilyData C E (U →* C)) (χ : U →* C) : Submodule C E := T.B χ ⊓ ⨅ u, LinearMap.eqLocus (tbT t χ u) LinearMap.id
theorem mem_invariantSubspaceOfFamily_iff {T : SubspaceFamilyData C E (U →* C)} {χ c} : c ∈ invariantSubspaceOfFamily t T χ ↔ c ∈ T.B χ ∧ ∀ u, tbT t χ u c = c := by simp [invariantSubspaceOfFamily]
theorem sum_quotient_out_mul_left₂ (O : Subgroup U) [O.Normal] [Fintype (U ⧸ O)] (φ : U → E) (h : ∀ u, ∀ y ∈ O, φ (u * y) = φ u) (v : U) : ∑ x : U ⧸ O, φ (v * x.out) = ∑ x : U ⧸ O, φ x.out :=
  Fintype.sum_equiv (Equiv.mulLeft (v : U ⧸ O)) _ _ fun x => by
    obtain ⟨y, e⟩ := QuotientGroup.mk_out_eq_mul O (v * x.out)
    rw [← h _ y y.2, ← e, QuotientGroup.mk_mul, QuotientGroup.out_eq']; rfl
theorem exists_twisted_character_of_proper_subspace [IsAlgClosed C] [CharZero C] {p : ℕ} [Fact p.Prime] {Q : Type} [Group Q] (ι : Q →* G) (j : U → Q) (O : Subgroup U) [O.Normal] [Finite (U ⧸ O)] (T : SubspaceFamilyData C E (U →* C)) {γ : G →* Monoid.End (U →* C)} {a : G →* AddMonoid.End E}
    (s : T.IsStructurePreservingAction γ a) (σ : G → C → C) (hσ : ∀ g t x, a g (t • x) = σ g t • a g x) (hD : ∀ ζ, ζ ∈ T.D ↔ ∀ y ∈ O, ζ y = 1) (pw : ∀ u, u ^ p ∈ O) (sep : ∀ u ∉ O, ∃ ζ ∈ T.D, ζ u ≠ 1) (hH : ∀ χ, ∀ ζ ∈ T.D, T.B (χ * ζ) = T.B χ)
    (tj : ∀ u, (∀ x, a (ι (j u)) x = t u x) ∧ ∀ χ, γ (ι (j u)) χ = χ) (tO : ∀ χ, ∀ c ∈ T.B χ, ∀ y ∈ O, tbT t χ y c = c) (cj : ∀ g u, ∃ v, ∀ χ x, tbT t (γ g χ) u (a g x) = a g (tbT t χ v x))
    (k : ∀ q, ∃ n u, q ^ p ^ n = j u) (ts : T.IsPathTransitive (invariantSubspaceOfFamily t T)) {χ₀} (g₀ : χ₀ ∈ T.Gd) (W : Submodule C E) (w0 : W ≠ ⊥) (le : W ≤ T.B χ₀) (w1 : W ≠ T.B χ₀) (st : ∀ ζ ∈ T.D, ∀ A ∈ T.P χ₀ (χ₀ * ζ), ∀ c ∈ W, A c ∈ W) :
    ∃ η ∈ T.D, η ≠ 1 ∧ (∀ q, γ (ι q) η = η) ∧ ∃ μ : G → C, (∀ u, μ (ι (j u)) * η u = 1) ∧ ∀ g, γ g η = η → μ g ≠ 0 ∧ ∀ h, γ h η = η → μ (g * h) = μ g * σ g (μ h) := by
  have p0 := (Fact.out : p.Prime).ne_zero
  have := Fintype.ofFinite (U ⧸ O)
  have nz : ∀ (ζ : U →* C) u, ζ u ≠ 0 := fun ζ u => ((Group.isUnit u).map ζ).ne_zero
  have tH : ∀ χ ω u, ∀ c ∈ T.B χ, tbT t ω u c ∈ T.B χ := fun χ ω u c m => Submodule.smul_mem _ _ ((tj u).1 c ▸ (tj u).2 χ ▸ (s _).2.2.1 χ c m)
  have pD : ∀ ζ ∈ T.D, ζ ^ p = 1 := fun ζ m => MonoidHom.ext fun u => by rw [MonoidHom.pow_apply, ← map_pow]; exact (hD ζ).1 m _ (pw u)
  have fD : Finite T.D := Finite.of_injective (β := U ⧸ O → (Polynomial.nthRoots p (1 : C)).toFinset) (fun ζ x => ⟨ζ.1 x.out, by
      rw [Multiset.mem_toFinset, Polynomial.mem_nthRoots (Nat.pos_of_ne_zero p0), ← map_pow]; exact (hD _).1 ζ.2 _ (pw _)⟩) fun ζ ζ' e => Subtype.ext (MonoidHom.ext fun u => by
    obtain ⟨y, o⟩ := QuotientGroup.mk_out_eq_mul O u
    have : ζ.1 _ = ζ'.1 _ := congrArg Subtype.val (congrFun e u)
    rwa [o, map_mul, map_mul, (hD _).1 ζ.2 y y.2, (hD _).1 ζ'.2 y y.2, mul_one, mul_one] at this)
  let T' : SubspaceFamilyData C E (U →* C) :=
    { Gd := T.Gd
      D := T.D
      B := invariantSubspaceOfFamily t T
      P := fun χ ω => ⟨⟨⟨{A | A ∈ T.P χ ω ∧ ∀ u, ∀ c ∈ T.B χ, A (tbT t χ u c) = tbT t ω u (A c)}, fun x y => ⟨add_mem x.1 y.1, fun u c m => by simp [x.2 u c m, y.2 u c m]⟩⟩, zero_mem _, by simp⟩,
        fun r A x => ⟨Submodule.smul_mem _ r x.1, fun u c m => by simp [x.2 u c m]⟩⟩
      fd := fun χ => have := T.fd χ; Submodule.finiteDimensional_of_le (S₂ := T.B χ) inf_le_left
      gd := T.gd
      tr := fun χ ω ζ m => Submodule.ext fun A => and_congr (by rw [T.tr χ ω m]) (by simp only [hH χ ζ m, tbT_mul_character, map_smul, smul_right_inj (nz ζ _)])
      cp := fun x y z m m' => ⟨T.cp x y z m.1 m'.1, fun u c o => by rw [End.mul_apply, m'.2 u c o, m.2 u _ (T.pr x y m'.1 o)]; rfl⟩
      pr := fun x y m o => (mem_invariantSubspaceOfFamily_iff t).2 ⟨T.pr x y m.1 o.1, fun u => by rw [← m.2 u _ o.1, ((mem_invariantSubspaceOfFamily_iff t).1 o).2]⟩ }
  have fD' : Finite T'.D := fD
  have s' : T'.IsStructurePreservingAction γ a := fun g => ⟨(s g).1, (s g).2.1, fun χ c m => (mem_invariantSubspaceOfFamily_iff t).2 ⟨(s g).2.2.1 χ c m.1, fun u => let ⟨v, e⟩ := cj g u; by rw [e, ((mem_invariantSubspaceOfFamily_iff t).1 m).2]⟩, fun χ ω A m => by
    obtain ⟨A', m', e⟩ := (s g).2.2.2 χ ω A m.1
    refine ⟨A', ⟨m', fun u c o => ?_⟩, e⟩
    obtain ⟨v, f⟩ := cj g u
    have o' := (s g⁻¹).2.2.1 _ c o
    rw [SubspaceFamilyData.action_inv_apply_apply₃] at o'
    have := SubspaceFamilyData.iv (a := a) g⁻¹ c
    rw [inv_inv] at this
    rw [← this, f, e, e, f, m.2 v _ o']⟩
  have ts' : T'.IsPathTransitive T'.B := fun χ x ω y c m n c' m' => by
    obtain ⟨A, f, e⟩ := ts χ x ω y c m n c' m'
    refine ⟨(Fintype.card (U ⧸ O) : C)⁻¹ • ∑ z : U ⧸ O, tbT t ω z.out * A * tbT t χ z.out⁻¹, Submodule.smul_mem (T'.P χ ω) _ ⟨sum_mem fun z _ => ?_, fun v d o => ?_⟩, ?_⟩
    · obtain ⟨A', f', e'⟩ := (s (ι (j z.out))).2.2.2 χ ω A f
      simp only [(tj _).1, (tj _).2] at f' e'
      convert Submodule.smul_mem _ (ω z.out * χ z.out⁻¹) f' using 1
      ext x
      show ω _ • t _ (A (χ _ • t _ x)) = (ω _ * χ _) • A' x
      rw [← e', map_smul, map_smul, ← End.mul_apply (t _), ← map_mul, mul_inv_cancel, map_one, smul_smul]; rfl
    · simp only [LinearMap.sum_apply, End.mul_apply, map_sum]
      rw [← sum_quotient_out_mul_left₂ O (fun u => tbT t ω u (A (tbT t χ u⁻¹ (tbT t χ v d)))) (fun u z b => by
        have := tH _ χ u⁻¹ _ (tH _ χ v d o)
        simp only [mul_inv_rev, tbT_mul_apply]
        rw [tO _ _ this _ (inv_mem b), tO _ _ (T.pr x y f this) _ b]) v]
      exact Finset.sum_congr rfl fun z _ => by rw [← tbT_mul_apply t χ, mul_inv_rev, inv_mul_cancel_right, tbT_mul_apply]
    · simp only [LinearMap.smul_apply, LinearMap.sum_apply, End.mul_apply, ((mem_invariantSubspaceOfFamily_iff t).1 m).2, e, ((mem_invariantSubspaceOfFamily_iff t).1 m').2, Finset.sum_const, Finset.card_univ]
      rw [← Nat.cast_smul_eq_nsmul C, inv_smul_smul₀ (Nat.cast_ne_zero.2 Fintype.card_ne_zero)]
  obtain ⟨η, χ, c, c', l, n⟩ : ∃ η χ c c', T'.HaveSameAnnihilator η χ c c' ∧ η ≠ 1 := by
    let _ : Group T.D := groupOfIsUnit fun z => .of_pow_eq_one (Subtype.ext (pD _ z.2) : z ^ p = 1) p0
    have := Fintype.ofFinite T.D
    let π (ζ : T.D) : End C E := ∑ z : U ⧸ O, tbT t (χ₀ * ζ) z.out
    have πa : ∀ ζ x, π ζ x = ∑ z : U ⧸ O, tbT t (χ₀ * ζ) z.out x := fun ζ x => LinearMap.sum_apply _ _ _
    have π1 : ∀ ζ : T.D, ∀ c ∈ T.B χ₀, π ζ c ∈ T'.B (χ₀ * ζ) := fun ζ c m => (mem_invariantSubspaceOfFamily_iff t).2 ⟨by rw [πa, hH _ _ ζ.2]; exact sum_mem fun z _ => tH _ _ _ c m, fun v => by
      rw [πa, map_sum, ← sum_quotient_out_mul_left₂ O (fun u => tbT t (χ₀ * ζ) u c) (fun u y b => by rw [tbT_mul_apply, tO _ c ((hH _ _ ζ.2).ge m) y b]) v]
      simp only [tbT_mul_apply]⟩
    have π2 : ∀ c ∈ T.B χ₀, ∑ ζ, π ζ c = (Fintype.card T.D : C) • c := fun c m => by
      simp only [πa, tbT_mul_character]
      rw [Finset.sum_comm, Finset.sum_eq_single 1 (fun z _ o => ?_) (by simp)]
      · have o := (QuotientGroup.eq_one_iff _).1 (1 : U ⧸ O).out_eq'
        simp [fun ζ : T.D => (hD _).1 ζ.2 _ o, tO _ c m _ o, Nat.cast_smul_eq_nsmul]
      obtain ⟨ζ, b, e⟩ := sep z.out fun b => o (z.out_eq'.symm.trans ((QuotientGroup.eq_one_iff _).2 b))
      rw [← Finset.sum_smul, show ∑ ζ : T.D, ζ.1 z.out = 0 from sum_hom_units_eq_zero (G := T.D) ⟨⟨fun ζ => ζ.1 z.out, rfl⟩, fun _ _ => rfl⟩ fun o => e (DFunLike.congr_fun o ⟨ζ, b⟩), zero_smul]
    have π3 : ∀ ζ, ∀ A ∈ T'.P χ₀ χ₀, ∀ c ∈ T.B χ₀, π ζ (A c) = A (π ζ c) := fun ζ A f c m => by
      simp only [πa, map_sum, tbT_mul_character, map_smul, f.2 _ c m]
    have cn : (Fintype.card T.D : C) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
    obtain ⟨w, ⟨m, n⟩, mn⟩ := (measure fun w => (Finset.univ.filter fun ζ => π ζ w ≠ 0).card).wf.has_min {w | w ∈ W ∧ w ≠ 0} (Submodule.exists_mem_ne_zero_of_ne_bot w0)
    have key : ∀ ζ ζ', π ζ w ≠ 0 → ∀ A ∈ T'.P χ₀ χ₀, A (π ζ w) = 0 → A (π ζ' w) = 0 := fun ζ ζ' o A f e => by
      rw [← π3 _ A f w (le m), show A w = 0 from by_contra fun u => mn _ ⟨st 1 (one_mem _) A ((mul_one χ₀).symm ▸ f.1) w m, u⟩ (Finset.card_lt_card ((Finset.ssubset_iff_of_subset fun ξ => ?_).2 ⟨ζ, ?_, ?_⟩)), map_zero]
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and, π3 _ A f w (le m)]
        exact mt fun z => by rw [z, map_zero]
      · simpa using o
      · simpa [π3 _ A f w (le m)] using e
    obtain ⟨ζ, -, o⟩ := Finset.exists_ne_zero_of_sum_ne_zero ((π2 w (le m)).trans_ne (smul_ne_zero cn n))
    have dv : ∀ ξ : T.D, χ₀ * ξ = χ₀ * ζ * (ζ⁻¹ * ξ).1 := fun ξ => by rw [mul_assoc, ← Submonoid.coe_mul]; exact congrArg (fun z : T.D => χ₀ * z) (mul_inv_cancel_left ζ ξ).symm
    by_cases two : ∃ ξ ≠ ζ, π ξ w ≠ 0
    · obtain ⟨ξ, b, o'⟩ := two
      exact ⟨_, _, _, _, ⟨(ζ⁻¹ * ξ).2, T.gd g₀ ζ.2, π1 ζ w (le m), dv ξ ▸ π1 ξ w (le m), o, fun A f => ⟨key ζ ξ o A ((T'.tr _ _ ζ.2).le f), key ξ ζ o' A ((T'.tr _ _ ζ.2).le f)⟩⟩,
        fun e => b (inv_mul_eq_one.1 (Subtype.ext e)).symm⟩
    push Not at two
    have m' : π ζ w ∈ W := by rw [← Finset.sum_eq_single (s := Finset.univ) (f := fun ξ => π ξ w) ζ (fun ξ _ => two ξ) (by simp), π2 w (le m)]; exact W.smul_mem _ m
    refine (w1 (le.antisymm fun c b => (W.smul_mem_iff cn).1 (π2 c b ▸ sum_mem fun ξ _ => ?_))).elim
    obtain ⟨A, f, e⟩ := ts _ (T.gd g₀ ζ.2) _ (T.gd g₀ ξ.2) _ (π1 ζ w (le m)) o _ (π1 ξ c b)
    rw [dv ξ, mul_right_comm, T.tr _ _ ζ.2] at f
    exact e ▸ st _ (ζ⁻¹ * ξ).2 A f _ m'
  obtain ⟨η, χ, c, c', l, n, f⟩ := SubspaceFamilyData.fi ts' (p := p) ι s' pD (fun q => (k q).imp fun n ⟨u, e⟩ => e ▸ (tj u).2) l n
  obtain ⟨μ, h⟩ := SubspaceFamilyData.sc ts' s' σ hσ l
  refine ⟨η, l.1, n, f, μ, fun u => ?_, fun g e => ⟨(h g e).1, (h g e).2.1⟩⟩
  have ei : ∀ χ, ∀ c ∈ invariantSubspaceOfFamily t T χ, a (ι (j u)) c = (χ u)⁻¹ • c := fun χ c m => by rw [(tj u).1, eq_inv_smul_iff₀ (nz χ u)]; exact ((mem_invariantSubspaceOfFamily_iff t).1 m).2 u
  have := (h _ (f _)).2.2 _ _ ((tj u).2 χ) (ei _ _ l.2.2.1) (ei _ _ l.2.2.2.1)
  rw [MonoidHom.mul_apply, mul_inv_rev, mul_left_inj' (inv_ne_zero (nz χ u))] at this
  rw [← this, inv_mul_cancel₀ (nz η u)]
end
end ProPGrothendieck.VirtuallySolubleAction
