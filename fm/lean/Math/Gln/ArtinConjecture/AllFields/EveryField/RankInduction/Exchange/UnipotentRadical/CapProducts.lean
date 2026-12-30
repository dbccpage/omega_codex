import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Exchange.UnipotentRadical.ChartComplexTerms
import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Exchange.UnipotentRadical.Defs
noncomputable section
set_option linter.unusedSectionVars false
namespace ArtinAllFields.EF.RankInduction₂.UnipotentRadical₂
open CategoryTheory Sh CochainComplex HomComplex Topology
variable {R G : Type} [CommRing R] [Group G] [TopologicalSpace G] [IsTopologicalGroup G] {Φ : RepCochainComplex R G ⥤ ArtinAllFields.OperatorCalculus.Cx R} {U V W : RepCochainComplex R G}
  {X Y Z P : ArtinAllFields.OperatorCalculus.Cx R}

section
variable {n m k : ℤ} {x y z : Cochain X Y n}

theorem pre_pre (f : P ⟶ Z) (g : Z ⟶ X) : f ◃ g ◃ x = (f ≫ g) ◃ x := by ext : 1; simp
theorem pre_post (g : Z ⟶ X) (f : Y ⟶ P) : (g ◃ x) ▹ f = g ◃ (x ▹ f) := by ext : 1; simp

def CochainHomotopic (x y : Cochain X Y n) : Prop := ∃ h, δ (n - 1) n h = x - y

theorem CochainHomotopic.of {h : Cochain X Y m} (e : δ m n h = x - y) : CochainHomotopic x y := by
  obtain rfl | ne := eq_or_ne m (n - 1)
  · exact ⟨h, e⟩
  · exact ⟨0, by rw [← e, δ_zero, δ_shape _ _ (by omega)]⟩

theorem CochainHomotopic.refl (x : Cochain X Y n) : CochainHomotopic x x := ⟨0, by simp⟩
theorem CochainHomotopic.symm : CochainHomotopic x y → CochainHomotopic y x := fun ⟨h, e⟩ => ⟨-h, by simp [e]⟩
theorem CochainHomotopic.trans : CochainHomotopic x y → CochainHomotopic y z → CochainHomotopic x z := fun ⟨h, e⟩ ⟨k, f⟩ => ⟨h + k, by simp [e, f]⟩
theorem CochainHomotopic.smul (r : R) : CochainHomotopic x y → CochainHomotopic (r • x) (r • y) := fun ⟨h, e⟩ => ⟨r • h, by simp [e, smul_sub]⟩

theorem CochainHomotopic.left {c : Cochain Z X m} (cl : δ m (m + 1) c = 0) (d : m + n = k) : CochainHomotopic x y → CochainHomotopic (c.comp x d) (c.comp y d) := fun ⟨h, e⟩ =>
  ⟨c.comp h (by omega), by rw [δ_comp _ _ _ _ n k (by omega) rfl (by omega), cl, e]; simp⟩

theorem CochainHomotopic.right {c : Cochain Y Z m} (cl : δ m (m + 1) c = 0) (d : n + m = k) : CochainHomotopic x y → CochainHomotopic (x.comp c d) (y.comp c d) := fun ⟨h, e⟩ =>
  ⟨m.negOnePow • h.comp c (by omega), by rw [δ_units_smul, δ_comp _ _ _ n _ k (by omega) (by omega) rfl, cl, e]; simp [smul_smul]⟩

theorem CochainHomotopic.pre (f : Z ⟶ X) (h : CochainHomotopic x y) : CochainHomotopic (f ◃ x) (f ◃ y) := h.left (δ_ofHom f) _
theorem CochainHomotopic.post (f : Y ⟶ Z) (h : CochainHomotopic x y) : CochainHomotopic (x ▹ f) (y ▹ f) := h.right (δ_ofHom f) _

theorem extend {f : P ⟶ X} {g : X ⟶ Z} (c : ∀ i, Contr (f.f i).hom (g.f i).hom) (h : f ◃ x = 0) : ∃ y, x = g ◃ y := by
  choose s t e using c
  refine ⟨.mk fun i j k => ModuleCat.ofHom (t i) ≫ x.v i j k, ?_⟩
  ext i j k v
  have := congr(($(h).v i j k).hom (s i v))
  conv_lhs => rw [← e i v]
  simpa using this
end

theorem exists_seq {A : ℕ → Type} (Q : ∀ k, A k → Prop) {r : ∀ k, A k → A (k + 1) → Prop} {a} (zero : Q 0 a)
    (succ : ∀ k x, Q k x → ∃ y, Q _ y ∧ r k x y) : ∃ f : ∀ k, A k, f 0 = a ∧ ∀ k, r k (f k) (f (k + 1)) := by
  choose g q e using succ
  let f : ∀ k, Subtype (Q k) := fun k => Nat.rec ⟨a, zero⟩ (fun k x => ⟨_, q k x x.2⟩) k
  exact ⟨fun k => (f k).1, rfl, fun k => e k _ (f k).2⟩

theorem sm_stdC (W : RepCochainComplex R G) (k) : IsTermwiseSmooth (standardResolutionTerm W k) := fun a (c : stdSub (W.X a) k) => (IsStd.sm c.2).mono fun g e =>
  Subtype.ext <| funext fun s => (e (s.map (g⁻¹ * ·))).symm.trans (by simp)

theorem dC_comp_dC (W : RepCochainComplex R G) (k) : dC W k ≫ dC W (k + 1) = 0 := HomologicalComplex.hom_ext _ _ fun _ => dS_comp_dS_eq_zero _ _
theorem dC_naturality (f : V ⟶ W) (k) : dC V k ≫ (onComplexes (std _)).map f = (onComplexes (std k)).map f ≫ dC W k := (NatTrans.naturality _ f).symm

variable (Φ) in
structure Nice extends Dg R Φ where
  plain : ∀ n, Plain (Φ ⋙ HomologicalComplex.eval _ _ n)
  group : ∃ U : Subgroup G, IsOpen (U : Set G) ∧ IsCompact (U : Set G)

structure Lifts (a : Φ.obj V ⟶ Φ.obj W) (b : ∀ k, Φ.obj (standardResolutionTerm V k) ⟶ Φ.obj (standardResolutionTerm W k)) : Prop where
  zero : Φ.map (evC V) ≫ a = b 0 ≫ Φ.map (evC W)
  succ : ∀ k, Φ.map (dC V k) ≫ b (k + 1) = b k ≫ Φ.map (dC W k)

theorem Lifts.op (T : Φ ⟶ Φ) : Lifts (T.app V) fun k => T.app (standardResolutionTerm V k) := ⟨T.naturality _, fun _ => T.naturality _⟩

theorem Lifts.map (f : V ⟶ W) : Lifts (Φ.map f) fun k => Φ.map ((onComplexes (std k)).map f) :=
  ⟨by simp only [← Φ.map_comp]; rfl, fun _ => by simp only [← Φ.map_comp, dC_naturality]⟩

namespace Nice
variable (h : Nice Φ)
include h

theorem map_comp_cochain_eq_zero {f : U ⟶ V} {g : V ⟶ W} (e : f ≫ g = 0) {n} (x : Cochain (Φ.obj W) Z n) : Φ.map f ◃ Φ.map g ◃ x = 0 := by
  have := h.additive
  rw [pre_pre, ← Φ.map_comp, e]; simp

theorem contr (W k i) : Contr ((Φ.map (dC W k)).f i).hom ((Φ.map (dC W (k + 1))).f i).hom :=
  let ⟨_, o, c⟩ := h.group
  (h.plain i).contr _ _ (sm_stdC _ _) (sm_stdC _ _) (sm_stdC _ _) fun a => contr_std (W.X a) k o c

theorem exists_caps (W) : Nonempty (Caps Φ W) := by
  have := h.additive
  obtain ⟨_, o, c⟩ := h.group
  have start : ∀ V : Rep.{0} R G, Contr (0 : stdSub V 0 →ₗ[R] stdSub V 0) (cobMap V 0).toLinearMap := fun V => by
    obtain ⟨s, t, e⟩ := contr_std V 0 o c
    refine ⟨0, s, fun x => (zero_add _).trans (Subtype.ext (funext fun l => ?_))⟩
    obtain _ | ⟨g, l⟩ := l
    · have k := e (cobMap V 0 x)
      rw [show ((dS (0 + 1)).app V).hom.toLinearMap (cobMap V 0 x) = 0 from congr($(dS_comp_dS_eq_zero V 0).hom x), map_zero, add_zero] at k
      exact sub_left_injective (b := 0) congr($(k).1 [1])
    · exact (IsStd.len (s _).2 _ (by simp)).trans (IsStd.len x.2 _ (by simp)).symm
  obtain ⟨c₀, e₀⟩ := extend (f := Φ.map (0 : standardResolutionTerm W 0 ⟶ _)) (g := Φ.map (dC W 0)) (x := .ofHom (Φ.map (evC W)))
    (fun i => (h.plain i).contr _ _ (sm_stdC _ _) (sm_stdC _ _) (sm_stdC _ _) fun a => start (W.X a)) (by simp)
  obtain ⟨c, rfl, e⟩ := exists_seq (A := fun k => Cochain (Φ.obj (standardResolutionTerm W (k + 1))) (Φ.obj W) k) (fun k c => δ k (k + 1 : ℕ) (Φ.map (dC W k) ◃ c) = 0)
    (r := fun k c c' => δ k (k + 1 : ℕ) c = Φ.map (dC W (k + 1)) ◃ c') (a := c₀) ((congrArg (δ 0 1) e₀).symm.trans (δ_ofHom _)) fun k x e => by
      rw [δ_ofHom_comp] at e
      exact (extend (h.contr W k) e).imp fun y e => ⟨by rw [← e, δ_δ], e⟩
  exact ⟨c, e₀.symm, e⟩

omit h in
@[reducible] def lower (e : ℕ → ℤ) : ℕ → ℤ | 0 => e 0 - 1 | k + 1 => e k

theorem unique {e : ℕ → ℤ} (c : ∀ k, Cochain (Φ.obj (standardResolutionTerm W (k + 1))) Z (e k)) (zero : Φ.map (dC W 0) ◃ c 0 = 0)
    (succ : ∀ k, δ _ _ (c k) = Φ.map (dC W (k + 1)) ◃ c (k + 1)) : ∃ H : ∀ k, Cochain (Φ.obj (standardResolutionTerm W (k + 1))) Z (lower e k),
      H 0 = 0 ∧ ∀ k, c k = δ _ _ (H k) + Φ.map (dC W (k + 1)) ◃ H (k + 1) :=
  exists_seq (A := fun k => Cochain (Φ.obj (standardResolutionTerm W (k + 1))) Z (lower e k)) (fun k H => Φ.map (dC W k) ◃ (c k - δ _ _ H) = 0)
    (r := fun k H H' => c k = δ _ _ H + Φ.map (dC W (k + 1)) ◃ H') (by simpa using zero) fun k x q => (extend (h.contr W k) q).imp fun y e =>
      ⟨by dsimp only [lower]; rw [Cochain.comp_sub, ← δ_ofHom_comp, ← e, δ_sub, δ_δ, succ]; simp, sub_eq_iff_eq_add'.1 e⟩

theorem compare (C : Caps Φ V) (C' : Caps Φ W) {a b} (l : Lifts (Φ := Φ) (V := V) (W := W) a b) :
    ∃ H : ∀ k, Cochain (Φ.obj (standardResolutionTerm V (k + 1))) (Φ.obj W) (lower Nat.cast k),
      H 0 = 0 ∧ ∀ k, b (k + 1) ◃ C'.c k - C.c k ▹ a = δ _ _ (H k) + Φ.map (dC V (k + 1)) ◃ H (k + 1) := by
  refine h.unique (fun k => b (k + 1) ◃ C'.c k - C.c k ▹ a) ?_ fun k => ?_ <;> rw [Cochain.comp_sub, pre_pre, l.succ, ← pre_pre, ← pre_post]
  · rw [C.zero, C'.zero, sub_eq_zero]
    exact (Cochain.ofHom_comp _ _).symm.trans ((congrArg _ l.zero.symm).trans (Cochain.ofHom_comp _ _))
  · rw [δ_sub, δ_ofHom_comp, δ_comp_ofHom, C.succ, C'.succ]

theorem natural (C : Caps Φ V) (C' : Caps Φ W) {a b} (l : Lifts (Φ := Φ) (V := V) (W := W) a b) {n} {φ : U ⟶ standardResolutionTerm V (n + 1)} (cl : φ ≫ dC V _ = 0) :
    CochainHomotopic ((Φ.map φ ≫ b _) ◃ C'.c n) ((Φ.map φ ◃ C.c n) ▹ a) := by
  obtain ⟨H, -, e⟩ := h.compare C C' l
  exact .of (h := Φ.map φ ◃ H n) (by rw [← pre_pre, pre_post, ← Cochain.comp_sub, e, Cochain.comp_add, h.map_comp_cochain_eq_zero cl, δ_ofHom_comp, add_zero])

variable {n m : ℕ} {g : Cochain (Φ.obj U) (Φ.obj V) n} {g' : Cochain (Φ.obj V) (Φ.obj W) m}

theorem closed : IsCapped Φ n g → δ n (n + 1 : ℕ) g = 0 := fun ⟨C, φ, H, cl, e⟩ => by
  rw [← eq_sub_iff_add_eq.1 e, δ_add, δ_δ, δ_ofHom_comp, C.succ, h.map_comp_cochain_eq_zero cl, add_zero]

theorem inter (T : Φ ⟶ Φ) : IsCapped Φ n g → CochainHomotopic (T.app U ◃ g) (g ▹ T.app V) := fun ⟨C, φ, H, cl, e⟩ => by
  have := h.natural C C (.op T) cl
  rw [T.naturality, ← pre_pre] at this
  exact ((CochainHomotopic.of e).pre _).trans (this.trans ((CochainHomotopic.of e).post _).symm)

theorem mul (cup : ∀ ψ : V ⟶ standardResolutionTerm W (m + 1), ψ ≫ dC W _ = 0 → ∃ u : ∀ k, standardResolutionTerm V (k + 1) ⟶ standardResolutionTerm W (m + k + 1),
      dC V 0 ≫ u 0 = evC V ≫ ψ ∧ ∀ k, dC V (k + 1) ≫ u (k + 1) = u k ≫ dC W _)
    (a : IsCapped Φ n g) (b : IsCapped Φ m g') : IsCapped Φ (m + n) (g.comp g' (by omega)) := by
  have := h.additive
  have cg := h.closed a
  obtain ⟨C, φ, _, cl, e⟩ := a
  obtain ⟨C', ψ, _, cl', e'⟩ := b
  obtain ⟨u, u0, us⟩ := cup ψ cl'
  obtain ⟨z, hz⟩ : ∃ z, z = Φ.map ψ ◃ C'.c m := ⟨_, rfl⟩
  have cz : δ m (m + 1) z = 0 := h.closed ⟨C', ψ, 0, cl', by simp [hz]⟩
  obtain ⟨σ, hσ⟩ : ∃ σ : ℤ, σ = (m : ℤ).negOnePow := ⟨_, rfl⟩
  obtain ⟨H, -, eH⟩ := h.unique (e := fun k => (m + k : ℕ)) (fun k => σ ^ k • (C.c k).comp z (by omega) - Φ.map (u k) ◃ C'.c (m + k))
    (by
      rw [pow_zero, one_smul, Cochain.comp_sub, pre_pre, ← Φ.map_comp, u0, Φ.map_comp, ← pre_pre, ← Cochain.comp_assoc_of_first_is_zero_cochain, C.zero, hz]
      exact sub_self _) fun k => by
      rw [Cochain.comp_sub, pre_pre, ← Φ.map_comp, us, δ_sub, δ_ofHom_comp, show δ _ (m + (k + 1) : ℕ) (C'.c (m + k)) =
        Φ.map (dC W (m + k + 1)) ◃ C'.c (m + (k + 1)) from C'.succ _, pre_pre, ← Φ.map_comp, δ_smul,
        δ_comp _ _ _ (k + 1 : ℕ) _ _ (by omega) (by omega) rfl, cz, C.succ, Cochain.comp_zero, zero_add, Cochain.comp_smul,
        Cochain.comp_assoc_of_first_is_zero_cochain, pow_succ, mul_smul, hσ]
      rfl
  rw [← hz] at e'
  obtain ⟨H', eH'⟩ : CochainHomotopic (g.comp g' (by omega)) (Φ.map (σ ^ n • φ ≫ u n) ◃ C'.c (m + n)) := by
    refine ((CochainHomotopic.of e').left cg _).trans (((CochainHomotopic.of e).right cz _).trans (.of (h := σ ^ n • Φ.map φ ◃ H n) ?_))
    rw [δ_smul, δ_ofHom_comp, ← sub_eq_iff_eq_add.2 (eH n), Cochain.comp_sub, h.map_comp_cochain_eq_zero cl, sub_zero, Cochain.comp_sub, Cochain.comp_smul, smul_sub, smul_smul,
      ← mul_pow, show σ * σ = 1 by simp [hσ], one_pow, one_smul, Cochain.comp_assoc_of_first_is_zero_cochain, Φ.map_zsmul, ofHom_smul (R := ℤ),
      Cochain.smul_comp, Φ.map_comp, pre_pre]
  exact ⟨C', _, H', by rw [Preadditive.zsmul_comp, Category.assoc]; erw [← us, reassoc_of% cl]; simp, eH'⟩
end Nice
end ArtinAllFields.EF.RankInduction₂.UnipotentRadical₂
