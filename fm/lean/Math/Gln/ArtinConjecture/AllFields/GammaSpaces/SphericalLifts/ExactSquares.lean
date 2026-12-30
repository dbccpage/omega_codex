import Gln.ArtinConjecture.AllFields.GammaSpaces.SphericalLifts.FreeDiagrams
import Gln.ArtinConjecture.AllFields.SphereSpectrum.SphericalMaps.FreeResolutions
open CategoryTheory Limits AlgebraicTopology
noncomputable section
namespace ArtinAllFields.GammaSpaceModel
open Ch ArtinAllFields.SphereSpectrum

variable {p : ℕ} {I J : Type} [SmallCategory I] [SmallCategory J] {X Y Z : Cx p I}

namespace SphericalLifts
def sh (X : Cx p I) : Cx p I where
  M := X.M
  dg i := ⟨d, fun n => (X.dg i).X (n - 1)⟩
  isDG i := @IsDifferentialGraded.mk _ _ _ _ _ ⟨d, fun n => (X.dg i).X (n - 1)⟩ (X.isDG i).d_smul (fun r _ _ m => (X.isDG i).smul_mem r m) (X.isDG i).dd
    (fun m => (X.isDG i).d_mem m)
    (internal_of_part (X := fun n => (X.dg i).X (n - 1))
      (fun n => ⟨((X.isDG i).part (n - 1)).toAddMonoidHom, fun k x m => by simpa using (X.isDG i).part_apply (n - 1) m⟩)
      fun S h => (X.isDG i).induct (fun n x m => h (n + 1) (by simpa using m)) fun _ _ => add_mem)
    fun n l => (X.isDG i).neg (n - 1) (by omega)
  map := X.map
  isHom {i j} φ := @IsHom.mk _ _ _ (_) _ (_) _ _ (fun n x (m : x ∈ (X.dg i).X (n - 1)) =>
    show _ ∈ (X.dg j).X (n + 0 - 1) by simpa using (X.isHom φ).deg m) (X.isHom φ).comm
  map_id := X.map_id
  map_comp := X.map_comp

theorem isMap_up (X : Cx p I) : IsMap (𝟭 I) X (sh X) 1 fun _ x => x :=
  ⟨⟨fun _ _ _ => rfl, fun i n x m => show x ∈ (X.dg i).X (n + 1 - 1) by simpa using m, fun _ _ => rfl⟩, fun _ _ => rfl⟩

theorem isMap_dn (X : Cx p I) : IsMap (𝟭 I) (sh X) X (-1) fun _ x => x := ⟨⟨fun _ _ _ => rfl, fun _ _ _ m => m, fun _ _ => rfl⟩, fun _ _ => rfl⟩

def ofSh {f : ∀ i, X.M i → Y.M i} (h : IsMap (𝟭 I) X Y 1 f) : sh X ⟶ Y := ⟨f, (isMap_comp (n := 0) (isMap_dn X) h :)⟩

def shMap (f : X ⟶ Y) : sh X ⟶ sh Y := ofSh (Y := sh Y) (isMap_comp f.2 (isMap_up Y))

def shTerm (X : Cx p I) (n : ℤ) : ((cochain p I).obj (sh X)).X n ≅ ((cochain p I).obj X).X (n + 1) :=
  NatIso.ofComponents (fun i => (LinearEquiv.ofEq ((X.isDG i).piece (-n - 1)) ((X.isDG i).piece (-(n + 1))) (congrArg _ (by ring))).toModuleIso)
    fun _ => rfl

def shCo (X : Cx p I) : (cochain p I).obj (sh X) ≅ ((cochain p I).obj X)⟦(1 : ℤ)⟧ :=
  HomologicalComplex.Hom.isoOfComponents (fun n => n.negOnePow • shTerm X n) (by
    rintro n _ rfl
    have : (shTerm X n).hom ≫ ((cochain p I).obj X).d (n + 1) (n + 1 + 1) = ((cochain p I).obj (sh X)).d n (n + 1) ≫ (shTerm X (n + 1)).hom :=
      nat_ext fun i x => Subtype.ext ((value_cochain_d (X := X) rfl ((shTerm X n).hom.app i x)).trans (value_cochain_d (X := sh X) rfl x).symm)
    change (n.negOnePow • (shTerm X n).hom) ≫ (Int.negOnePow 1 • ((cochain p I).obj X).d (n + 1) (n + 1 + 1)) =
      ((cochain p I).obj (sh X)).d n (n + 1) ≫ ((n + 1).negOnePow • (shTerm X (n + 1)).hom)
    simp [Units.smul_def, this, Int.negOnePow_succ])

theorem shCo_nat (f : X ⟶ Y) : (cochain p I).map (shMap f) ≫ (shCo Y).hom = (shCo X).hom ≫ ((cochain p I).map f)⟦(1 : ℤ)⟧' :=
  HomologicalComplex.hom_ext _ _ fun n => nat_ext fun i x => Subtype.ext (map_zsmul (lm f.2.1 i) n.negOnePow x.1).symm

theorem shift_aux {C D : Type*} [Category* C] [Category* D] [HasShift C ℤ] [HasShift D ℤ] (Q : C ⥤ D) [Q.CommShift ℤ] {a b x y : C}
    (e : a ≅ x⟦(1 : ℤ)⟧) (e' : b ≅ y⟦(1 : ℤ)⟧) (f g) (h : f ≫ e'.hom = e.hom ≫ g⟦(1 : ℤ)⟧') :
    Q.map f ≫ (Q.mapIso e' ≪≫ (Q.commShiftIso (1 : ℤ)).app y).hom = (Q.mapIso e ≪≫ (Q.commShiftIso (1 : ℤ)).app x).hom ≫ (Q.map g)⟦(1 : ℤ)⟧' := by
  rw [Iso.trans_hom, Functor.mapIso_hom, ← Q.map_comp_assoc, h]
  simp

def shIso (X : Cx p I) : (cxD p I).obj (sh X) ≅ ((cxD p I).obj X)⟦(1 : ℤ)⟧ :=
  DerivedCategory.Q.mapIso (shCo X) ≪≫ (DerivedCategory.Q.commShiftIso (1 : ℤ)).app ((cochain p I).obj X)

@[reassoc] theorem shIso_nat (f : X ⟶ Y) : (cxD p I).map (shMap f) ≫ (shIso Y).hom = (shIso X).hom ≫ ((cxD p I).map f)⟦(1 : ℤ)⟧' :=
  shift_aux DerivedCategory.Q _ _ _ _ (shCo_nat f)

def sg (X : Cx p I) (i) : X.M i →ₗ[ZMod p] X.M i := ((X.isDG i).exists_glue (N := X.M i) fun n => n.negOnePow • (.id : X.M i →ₗ[ZMod p] X.M i)).choose

theorem gradingSign_eq_negOnePow_smul {i n} {x : X.M i} (m : x ∈ DifferentialGrading.X n) : sg X i x = n.negOnePow • x :=
  ((X.isDG i).exists_glue (N := X.M i) fun n => n.negOnePow • (.id : X.M i →ₗ[ZMod p] X.M i)).choose_spec n x m

theorem auxElement_mem {i n} {x : X.M i} (m : x ∈ DifferentialGrading.X n) : sg X i x ∈ DifferentialGrading.X n := gradingSign_eq_negOnePow_smul m ▸ zsmul_mem m _

@[elab_as_elim] theorem ind {i} {P : X.M i → Prop} (x) (of : ∀ n, ∀ x ∈ DifferentialGrading.X n, P x) (add : ∀ x y, P x → P y → P (x + y)) : P x :=
  (X.isDG i).induct of add x

theorem gradingSign_gradingSign {i} (x : X.M i) : sg X i (sg X i x) = x :=
  ind x (fun n x m => by rw [gradingSign_eq_negOnePow_smul (auxElement_mem m), gradingSign_eq_negOnePow_smul m, smul_smul, Int.units_mul_self, one_smul]) fun x y a b => by simp [a, b]

theorem d_gradingSign {i} (x : X.M i) : d (sg X i x) = -sg X i (d x) :=
  ind x (fun n x m => by simp [gradingSign_eq_negOnePow_smul m, gradingSign_eq_negOnePow_smul ((X.isDG i).d_mem m), Units.smul_def, Int.negOnePow_sub])
    fun x y a b => by simp [a, b, add_comm]

theorem gradingSign_map {i j} (φ : i ⟶ j) (x : X.M i) : sg X j (X.map φ x) = X.map φ (sg X i x) :=
  ind x (fun n x m => by simp [gradingSign_eq_negOnePow_smul m, gradingSign_eq_negOnePow_smul ((X.isHom φ).deg m), Units.smul_def]) fun x y a b => by simp [a, b]

section
variable {e : ℤ} {f l : ∀ i, X.M i → Y.M i}
theorem nat_add (h : IsNat (𝟭 I) X Y e f) (i x y) : f i (x + y) = f i x + f i y := h.add i x y
theorem nat_neg (h : IsNat (𝟭 I) X Y e f) (i x) : f i (-x) = -f i x := (lm h i).map_neg x
theorem nat_zero (h : IsNat (𝟭 I) X Y e f) (i) : f i 0 = 0 := (lm h i).map_zero
@[simp] theorem fn_add (f : X ⟶ Y) (i x y) : f.fn i (x + y) = f.fn i x + f.fn i y := f.2.add i x y
@[simp] theorem fn_sub (f : X ⟶ Y) (i x y) : f.fn i (x - y) = f.fn i x - f.fn i y := (lm f.2.1 i).map_sub x y
@[simp] theorem fn_zero (f : X ⟶ Y) (i) : f.fn i 0 = 0 := (lm f.2.1 i).map_zero
theorem d_fn (f : X ⟶ Y) (i x) : d (f.fn i x) = f.fn i (d x) := f.2.comm i x

theorem fills_of_null (h : Null (𝟭 I) X Y 0 f) : ∃ l, Fills X Y f l := by
  obtain ⟨h, k, e⟩ : ∃ h : ∀ i, X.M i → Y.M i, IsNat (𝟭 I) X Y 1 h ∧ ∀ i x, f i x = d (h i x) + h i (d x) := h
  refine ⟨fun i x => lm k i (sg X i x),
    nat_comp (Y := X) (f := fun i => sg X i) (e := 0) ⟨fun i => (sg X i).map_add, fun i n x m => (add_zero n).symm ▸ auxElement_mem m, gradingSign_map⟩ k, fun i n x m => ?_⟩
  rw [show f i x = d (lm k i x) + lm k i (d x) from e i x]
  simp [gradingSign_eq_negOnePow_smul m, gradingSign_eq_negOnePow_smul ((X.isDG i).d_mem m), Units.smul_def, Int.negOnePow_sub]

theorem fills_iff (f : X ⟶ Y) : Fills X Y f.fn l ↔ IsNat (𝟭 I) X Y 1 l ∧ ∀ i x, d (l i x) = l i (d x) + f.fn i (sg X i x) := by
  have k {i n} {x : X.M i} (m : x ∈ DifferentialGrading.X n) : f.fn i (sg X i x) = n.negOnePow • f.fn i x := by rw [gradingSign_eq_negOnePow_smul m]; exact map_zsmul (lm f.2.1 i) _ x
  refine ⟨fun h => ⟨h.1, fun i x => ind x (fun n x m => by rw [h.2 i n x m, k m]) fun x y a b => ?_⟩, fun h => ⟨h.1, fun i n x m => by rw [h.2, k m]⟩⟩
  simp only [nat_add h.1, map_add, fn_add, a, b]; abel

theorem fills_post (h : Fills X Y f l) (g : Y ⟶ Z) : Fills X Z (fun i x => g.fn i (f i x)) fun i x => g.fn i (l i x) :=
  ⟨nat_comp h.1 g.2.1, fun i n x m => by rw [d_fn, h.2 i n x m, fn_add]; exact congrArg _ (map_zsmul (lm g.2.1 i) _ _)⟩

theorem fills_pre (h : Fills X Y f l) (g : Z ⟶ X) : Fills Z Y (fun i x => f i (g.fn i x)) fun i x => l i (g.fn i x) :=
  ⟨nat_comp g.2.1 h.1, fun i n x m => by rw [h.2 i (n + 0) _ (g.2.deg i m), d_fn, add_zero]⟩

theorem fills_add {f' l' g : ∀ i, X.M i → Y.M i} (h : Fills X Y f l) (k : Fills X Y f' l') (e : ∀ i x, f i x + f' i x = g i x) :
    Fills X Y g fun i x => l i x + l' i x :=
  ⟨h.1.plus k.1, fun i n x m => by rw [map_add, h.2 i n x m, k.2 i n x m, ← e, smul_add]; abel⟩
end

def Exact (X : Cx p I) : Prop := ∀ i (y : X.M i), d y = 0 → ∃ z, d z = y

def zero (X Y : Cx p I) : X ⟶ Y := ⟨fun _ _ => 0, .zero⟩

theorem complexToDerived_map_zero (X Y : Cx p I) : (cxD p I).map (zero X Y) = 0 :=
  left_eq_add.1 (complexToDerived_map_add (f := zero X Y) (g := zero X Y) fun _ _ => (add_zero _).symm)

theorem Exact.isZero (h : Exact X) : IsZero ((cxD p I).obj X) :=
  have := (isIso_complexToDerived_map_iff (zero X X)).2 fun i => ⟨fun x _ c _ => h i x c, fun y c => let ⟨z, e⟩ := h i y c; ⟨0, -z, by simp [e]⟩⟩
  .of_mono_eq_zero _ (complexToDerived_map_zero X X)

end SphericalLifts

theorem exists_fills (h : X.Free) (k : ∀ i (y : Y.M i), d y = 0 → ∃ z, d z = y) {f} (hf : IsMap (𝟭 I) X Y 0 f) : ∃ l, Fills X Y f l :=
  SphericalLifts.fills_of_null ((null_of_complexToDerived_map_eq h (f := complexHomMk hf) (g := SphericalLifts.zero X Y) ((SphericalLifts.Exact.isZero k).eq_of_tgt _ _)).congr fun _ _ => sub_zero _)

theorem exists_free [Fact p.Prime] (X : Cx p I) : ∃ (P : Cx p I) (f : _), P.Free ∧ IsDiagramQuasiIso P X f :=
  let ⟨R⟩ := X.nonempty_res; ⟨R.P, R.ε, R.free, R.isMap, R.qis⟩

namespace SphericalLifts

theorem exists_res [Fact p.Prime] (X : Cx p I) : ∃ (P : Cx p I) (f : P ⟶ X), P.Free ∧ IsIso ((cxD p I).map f) :=
  let ⟨P, _, a, b⟩ := exists_free X; ⟨P, complexHomMk b.1, a, b.iso.isIso_hom⟩

structure ExactCornerSquare (A E : Cx p I) where
  L : Cx p I
  R : Cx p I
  toL : A ⟶ L
  toR : A ⟶ R
  ofL : L ⟶ E
  ofR : R ⟶ E
  comm : toL ≫ ofL = toR ≫ ofR
  exactL : Exact L
  exactR : Exact R

namespace ExactCornerSquare
variable {A E A' E' : Cx p I} (s : ExactCornerSquare A E)

theorem w (i x) : s.ofL.fn i (s.toL.fn i x) = s.ofR.fn i (s.toR.fn i x) := congrArg (·.fn i x) s.comm

theorem isMap {f : ∀ i, X.M i → A.M i} {l r} (a : Fills X s.L (fun i x => s.toL.fn i (f i x)) l) (b : Fills X s.R (fun i x => s.toR.fn i (f i x)) r) :
    IsMap (𝟭 I) X E 1 fun i x => s.ofL.fn i (l i x) - s.ofR.fn i (r i x) := by
  have a := fills_post a s.ofL
  have b := fills_post b s.ofR
  have k := a.1.sub b.1
  refine ⟨k, fun i x => show d (lm k i x) = lm k i (d x) from ind x (fun n x m => ?_) fun x y a b => by simp only [map_add, a, b]⟩
  change d (s.ofL.fn i (l i x) - s.ofR.fn i (r i x)) = s.ofL.fn i (l i (d x)) - s.ofR.fn i (r i (d x))
  rw [map_sub, a.2 i n x m, b.2 i n x m, s.w]; abel

def Br (f : X ⟶ A) (g : sh X ⟶ E) : Prop := ∃ l r, Fills X s.L (f ≫ s.toL).fn l ∧ Fills X s.R (f ≫ s.toR).fn r ∧
  ∀ i (x : X.M i), g.fn i x = s.ofL.fn i (l i x) - s.ofR.fn i (r i x)

theorem exists_isNullHomotopyDifference (h : X.Free) (f : X ⟶ A) : ∃ g, s.Br f g :=
  let ⟨l, a⟩ := exists_fills h s.exactL (f ≫ s.toL).2
  let ⟨r, b⟩ := exists_fills h s.exactR (f ≫ s.toR).2
  ⟨ofSh (s.isMap a b), l, r, a, b, fun _ _ => rfl⟩

variable {s}

theorem Br.pre {f : X ⟶ A} {g} (h : s.Br f g) (q : Y ⟶ X) : s.Br (q ≫ f) (shMap q ≫ g) :=
  let ⟨_, _, a, b, e⟩ := h; ⟨_, _, fills_pre a q, fills_pre b q, fun i _ => e i _⟩

theorem Br.htpy {f f' : X ⟶ A} {g} (h : s.Br f g) (k : Null (𝟭 I) X A 0 fun i x => f'.fn i x - f.fn i x) : s.Br f' g := by
  obtain ⟨l, r, a, b, e⟩ := h
  obtain ⟨H, k⟩ := fills_of_null k
  have t {Z : Cx p I} (t : A ⟶ Z) (i x) : t.fn i (f.fn i x) + t.fn i (f'.fn i x - f.fn i x) = t.fn i (f'.fn i x) := by simp
  exact ⟨_, _, fills_add a (fills_post k s.toL) (t _), fills_add b (fills_post k s.toR) (t _), fun i x => (e i x).trans (by simp [s.w])⟩

theorem Br.unique {f : X ⟶ A} {g g'} (h : s.Br f g) (k : s.Br f g') : (cxD p I).map g = (cxD p I).map g' := by
  obtain ⟨l, r, a, b, e⟩ := h
  obtain ⟨l', r', a', b', e'⟩ := k
  have key {L : Cx p I} (ex : Exact L) (t : A ⟶ L) (o : L ⟶ E) {l l'} (a : Fills X L (f ≫ t).fn l) (a' : Fills X L (f ≫ t).fn l') (g g' : sh X ⟶ E)
      (e : ∀ i (x : X.M i), g.fn i x = g'.fn i x + o.fn i (l i x - l' i x)) : (cxD p I).map g = (cxD p I).map g' := by
    let c : sh X ⟶ L := ofSh ((ExactCornerSquare.mk L L t t (𝟙 _) (𝟙 _) rfl ex ex).isMap a a')
    rw [complexToDerived_map_add (k := g) (f := g') (g := c ≫ o) e, Functor.map_comp, ex.isZero.eq_zero_of_src ((cxD p I).map o), comp_zero, add_zero]
  refine (key s.exactL _ s.ofL a a' g (ofSh (s.isMap a' b)) fun i x => (e i x).trans ?_).trans
    (key s.exactR _ s.ofR b b' g' _ fun i x => (e' i x).trans ?_).symm
  all_goals
    change _ = s.ofL.fn i (l' i x) - s.ofR.fn i (r i x) + _
    rw [fn_sub]; abel

variable [Fact p.Prime] (s)

theorem exists_δ : ∃ δ : ((cxD p I).obj A)⟦(1 : ℤ)⟧ ⟶ (cxD p I).obj E, ∀ {X : Cx p I} {f : X ⟶ A} {g}, s.Br f g →
    (cxD p I).map g = (shIso X).hom ≫ ((cxD p I).map f)⟦(1 : ℤ)⟧' ≫ δ := by
  obtain ⟨P, ε, hP, _⟩ := exists_res A
  obtain ⟨g₀, h₀⟩ := s.exists_isNullHomotopyDifference hP ε
  refine ⟨(inv ((cxD p I).map ε))⟦(1 : ℤ)⟧' ≫ (shIso P).inv ≫ (cxD p I).map g₀, fun {X f g} h => ?_⟩
  obtain ⟨Q, q, hQ, _⟩ := exists_res X
  obtain ⟨t, e⟩ := complexToDerived_map_surjective hQ ((cxD p I).map (q ≫ f) ≫ inv ((cxD p I).map ε))
  have k := (h.pre q).unique ((h₀.pre t).htpy (null_of_complexToDerived_map_eq hQ (by simp [e])))
  have m {Y} (f : Q ⟶ Y) := (Iso.eq_comp_inv _).2 (shIso_nat f)
  simpa only [Functor.map_comp, m, e, Category.assoc, cancel_epi, Iso.inv_comp_eq] using k

def δ : ((cxD p I).obj A)⟦(1 : ℤ)⟧ ⟶ (cxD p I).obj E := s.exists_δ.choose

variable {s} in
theorem Br.eq {f : X ⟶ A} {g} (h : s.Br f g) : (cxD p I).map g = (shIso X).hom ≫ ((cxD p I).map f)⟦(1 : ℤ)⟧' ≫ s.δ := s.exists_δ.choose_spec h

theorem δ_nat (t : ExactCornerSquare A' E') (α : A ⟶ A') (η : E ⟶ E') (u : s.L ⟶ t.L) (v : s.R ⟶ t.R) (h₁ : s.toL ≫ u = α ≫ t.toL) (h₂ : s.toR ≫ v = α ≫ t.toR)
    (h₃ : s.ofL ≫ η = u ≫ t.ofL) (h₄ : s.ofR ≫ η = v ≫ t.ofR) : s.δ ≫ (cxD p I).map η = ((cxD p I).map α)⟦(1 : ℤ)⟧' ≫ t.δ := by
  obtain ⟨P, ε, hP, _⟩ := exists_res A
  obtain ⟨g, h⟩ := s.exists_isNullHomotopyDifference hP ε
  have k : t.Br (ε ≫ α) (g ≫ η) := by
    obtain ⟨l, r, a, b, e⟩ := h
    rw [Br, Category.assoc, Category.assoc, ← h₁, ← h₂]
    exact ⟨_, _, fills_post a u, fills_post b v, fun i x => (congrArg (η.fn i) (e i x)).trans <| (fn_sub η _ _ _).trans <|
      congrArg₂ _ (congrArg (ComplexHom.fn · i (l i x)) h₃) (congrArg (ComplexHom.fn · i (r i x)) h₄)⟩
  simpa only [Functor.map_comp, h.eq, Category.assoc, cancel_epi] using k.eq

theorem isIso_δ (inj : ∀ i, Function.Injective (s.toL.fn i))
    (mid : ∀ i x y, s.ofL.fn i x = s.ofR.fn i y → ∃ a, s.toL.fn i a = x ∧ s.toR.fn i a = y)
    (sur : ∀ i z, ∃ x y, s.ofL.fn i x - s.ofR.fn i y = z) : IsIso s.δ := by
  obtain ⟨P, ε, hP, q⟩ := exists_res A
  obtain ⟨g, h⟩ := s.exists_isNullHomotopyDifference hP ε
  suffices k : IsIso ((cxD p I).map g) by simpa only [h.eq, isIso_comp_left_iff] using k
  obtain ⟨l, r, a, b, e⟩ := h
  refine (isIso_complexToDerived_map_iff g).2 fun i => ?_
  replace q := (isIso_complexToDerived_map_iff ε).1 q i
  have dl {x} (c : d x = 0) : d (l i x) = s.toL.fn i (ε.fn i (sg P i x)) := by rw [((fills_iff _).1 a).2, c, nat_zero a.1, zero_add]; rfl
  have dr {x} (c : d x = 0) : d (r i x) = s.toR.fn i (ε.fn i (sg P i x)) := by rw [((fills_iff _).1 b).2, c, nat_zero b.1, zero_add]; rfl
  suffices k : IsQuasiIsomorphism fun x : P.M i => s.ofL.fn i (l i x) - s.ofR.fn i (r i x) by
    rw [← funext (e i)] at k; exact ⟨k.1, k.2⟩
  refine ⟨fun x y c k => ?_, fun y c => ?_⟩ <;> obtain ⟨u, v, rfl⟩ := sur i y
  · rw [map_sub, d_fn, d_fn] at k
    obtain ⟨t, ht, -⟩ := mid i (l i x - d u) (r i x - d v) (by rw [fn_sub, fn_sub, sub_eq_sub_iff_sub_eq_sub, k])
    obtain ⟨z, hz⟩ := q.inj (sg P i x) t (by simp [d_gradingSign, c]) (inj i (by rw [← d_fn, ht, map_sub, dl c, (s.L.isDG i).dd, sub_zero]))
    exact ⟨-sg P i z, by simp [d_gradingSign, hz, gradingSign_gradingSign]⟩
  · rw [map_sub, d_fn, d_fn, sub_eq_zero] at c
    obtain ⟨t, hu, hv⟩ := mid i _ _ c
    obtain ⟨x, z, c, k⟩ := q.surj t (inj i (by rw [← d_fn, hu, (s.L.isDG i).dd, fn_zero]))
    have c' : d (sg P i x) = 0 := by simp [d_gradingSign, c]
    obtain ⟨u', eu⟩ := s.exactL i (l i (sg P i x) - u - s.toL.fn i z) (by simp [dl c', gradingSign_gradingSign, k, hu, d_fn])
    obtain ⟨v', ev⟩ := s.exactR i (r i (sg P i x) - v - s.toR.fn i z) (by simp [dr c', gradingSign_gradingSign, k, hv, d_fn])
    exact ⟨_, s.ofL.fn i u' - s.ofR.fn i v', c', by simp only [map_sub, d_fn, eu, ev, fn_sub, s.w]; abel⟩

end ExactCornerSquare
end SphericalLifts
end ArtinAllFields.GammaSpaceModel
