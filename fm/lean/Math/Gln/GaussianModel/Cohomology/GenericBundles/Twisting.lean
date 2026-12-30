import Gln.GaussianModel.Cohomology.GenericBundles.HeartRanksSieve
import Gln.GaussianModel.Cohomology.GenericBundles.LineBundleSum
import Gln.GaussianModel.Cohomology.GenericBundles.ThreeHearts

noncomputable section

namespace GaussianCohomology.Angles

open CategoryTheory Limits RamanujanBound Formula Preadditive
open FormsAsCovers.Hall
open FormsAsCovers.Hall.Angles.Free (Deg)

variable {V G : Type} [Fintype V] [DecidableEq V] [AddCommGroup G] [DecidableEq G] {ω : V → G} [GradedRing (Deg ω)]

section

variable {r : ℕ} (𝔸 : Axes (Deg ω) r) (R : Type) [Ring R] [BigLength R] (a : G)

instance : ((twists 𝔸 R).obj a).CommShift ℤ := inferInstanceAs ((FinPart.map (𝔸.twist R a)).CommShift ℤ)

instance : ((twists 𝔸 R).obj a).IsTriangulated := inferInstanceAs (FinPart.map (𝔸.twist R a)).IsTriangulated

instance : ((twists 𝔸 R).obj a).IsEquivalence :=
  { full := inferInstanceAs (FinPart.map (𝔸.twist R a)).Full, faithful := inferInstanceAs (FinPart.map (𝔸.twist R a)).Faithful,
    essSurj := ⟨fun X => ⟨((twists 𝔸 R).obj (-a)).obj X, ⟨ObjectProperty.isoMk _ ((𝔸.twistAdd R (-a) a 0 (by simp) ≪≫ 𝔸.twistZero R).app X.obj)⟩⟩⟩ }

end

variable {N A B p q ι : Type} [Fintype N] [DecidableEq N] [Ring A] [Ring B] [Fintype p] [Fintype q] [Fintype ι] {D : Type*} [Category* D] [Preadditive D] [HasZeroObject D]
  [HasShift D ℤ] [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D] {T : Twists ω D D} {f : N → G} {X Y E E' : D} {α : Operates A X} {β : Operates B Y}
  {emb : A →+* B} {i : Y ≅ (T.sum f).obj X} {t : System A}

theorem Operates.intertwine {J : Type} (α : Operates (FreeRing J) X) (β : Operates B Y) (emb : FreeRing J →+* B) (U : D ⥤ D) [U.Additive] (i : Y ⟶ U.obj X)
    (h : ∀ j, β.act (emb (.of j)) ≫ i = i ≫ U.map (α.act (.of j))) (w) : β.act (emb w) ≫ i = i ≫ U.map (α.act w) := by
  induction w using FreeRing.induction_on with
  | neg_one => simp
  | of j => exact h j
  | add _ _ a b => simp [a, b]
  | mul _ _ a b => simp [Operates.mul, reassoc_of% a, b]

theorem exists_components [∀ a, (T.obj a).IsEquivalence] (h : ∀ w, β.act (emb w) ≫ i.hom = i.hom ≫ (T.sum f).map (α.act w)) (Z : D) :
    ∃ (Z' : N → D) (η : ∀ {Y}, (Z ⟶ (T.sum f).obj Y) ≃+ ∀ a, Z' a ⟶ Y), (∀ {Y Y'} (g : Y ⟶ Y') z a, η (z ≫ (T.sum f).map g) a = η z a ≫ g) ∧
      ∀ (t : System A) z, Holds (β.on Z) (t.map emb) z ↔ ∀ a, Holds (α.on _) t (η (z ≫ i.hom) a) := by
  obtain ⟨Z', η, n⟩ : ∃ (Z' : N → D) (η : ∀ {Y}, (Z ⟶ (T.sum f).obj Y) ≃+ ∀ a, Z' a ⟶ Y), ∀ {Y Y'} (g : Y ⟶ Y') z a, η (z ≫ (T.sum f).map g) a = η z a ≫ g := by
    let e (a) := (T.obj (f a)).objObjPreimageIso Z
    exact ⟨_, ⟨⟨fun z a => (T.obj (f a)).preimage ((e a).hom ≫ z ≫ biproduct.π _ a), fun z => biproduct.lift fun a => (e a).inv ≫ (T.obj _).map (z a),
      fun _ => biproduct.hom_ext _ _ (by simp), fun _ => by simp⟩, fun _ _ => funext fun a => (T.obj (f a)).map_injective (by simp)⟩,
      fun _ _ a => (T.obj (f a)).map_injective (by simp)⟩
  refine ⟨Z', η, n, fun t z => ?_⟩
  have k (v : t.ι → (Z ⟶ Y)) (w : t.ι → A) (z) : ∑ l, v l ≫ β.act (emb (w l)) = z ↔ ∀ a, ∑ l, η (v l ≫ i.hom) a ≫ α.act (w l) = η (z ≫ i.hom) a := by
    rw [← cancel_mono i.hom, ← η.injective.eq_iff, funext_iff]
    simp only [sum_comp, map_sum, Finset.sum_apply, ← n, Category.assoc, h]
  refine ⟨fun ⟨v, x, y⟩ a => ⟨_, fun j => ((k ..).1 (x j) a).trans (by simp), (k ..).1 y a⟩, fun x => ?_⟩
  choose v x y using x
  exact ⟨fun l => η.symm (v · l) ≫ i.inv, fun j => (k ..).2 (by simpa using (x · j)), (k ..).2 (by simpa using y)⟩

theorem Generates.twist [∀ a, (T.obj a).IsEquivalence] {e : E ⟶ X} (g : Generates α t e) (h : ∀ w, β.act (emb w) ≫ i.hom = i.hom ≫ (T.sum f).map (α.act w)) :
    Generates β (t.map emb) ((T.sum f).map e ≫ i.inv) := fun Z z => by
  obtain ⟨_, η, n, k⟩ := exists_components h Z
  simp only [k, g _, Classical.skolem, η.surjective.exists, ← n, ← funext_iff, η.injective.eq_iff, ← Category.assoc, Iso.comp_inv_eq]

theorem Detects.twist [∀ a, (T.obj a).IsEquivalence] {u : X ⟶ E} (g : Detects α t u) (h : ∀ w, β.act (emb w) ≫ i.hom = i.hom ≫ (T.sum f).map (α.act w)) :
    Detects β (t.map emb) (i.hom ≫ (T.sum f).map u) := fun Z z => by
  obtain ⟨_, η, n, k⟩ := exists_components h Z
  rw [k, ← Category.assoc, ← η.map_eq_zero_iff, funext_iff]
  simp only [g _, n, Pi.zero_apply]

variable {R : Type} [Ring R] [Norm R] [Neumann R] {F F' : Angles.RankFn D} {c : ℝ} {φ : B →+* R} {x : R}

theorem rank_matrix_le {X Y X' Y' : D} (u : X' ⟶ X) (v : Y ⟶ Y') {m : p → q → (X ⟶ Y)} {n} (h : ∀ a b, u ≫ m a b ≫ v = n a b) :
    F.r (biproduct.matrix (f := fun _ => X') (g := fun _ => Y') n) ≤ F.r (biproduct.matrix m) :=
  F.le_of_eq_comp (biproduct.map fun _ => u) (biproduct.map fun _ => v) (by simp [biproduct.matrix_map, biproduct.map_matrix, h])

theorem Realises.norm (k : Realises β F c φ x) (b : B) : F.r (β.act b) = c * ‖φ b * x‖ := by
  refine .trans (le_antisymm (F.le_of_eq_comp (biproduct.ι (fun _ => Y) ()) (biproduct.π _ ()) ?_) (F.le_of_eq_comp (biproduct.π _ ()) (biproduct.ι (fun _ => Y) ()) ?_))
    ((k.rank (.of fun _ _ : Unit => b)).trans (by simp [mrank_unique]))
  · simp [Operates.mat]
  · ext; simp [Operates.mat]

theorem Twists.rank_single {C : Type*} [Category* C] [Preadditive C] (T : Twists ω C D) (a W) : F.r (T.mat f (.single a a 1) W) = F.dim ((T.obj (f a)).obj W) := by
  rw [T.mat_single, T.one]
  exact le_antisymm (F.le_of_eq_comp _ _ rfl) (F.le_of_eq_comp (biproduct.ι (fun a => (T.obj (f a)).obj W) a) (biproduct.π _ a))

theorem Realises.twist (k : Realises β F c φ x) (h : ∀ w, β.act (emb w) ≫ i.hom = i.hom ≫ (T.sum f).map (α.act w)) {a : N} {b : B}
    (e : β.act b ≫ i.hom = i.hom ≫ biproduct.π _ a ≫ biproduct.ι (fun a => (T.obj (f a)).obj X) a) (idem : φ b * φ b = φ b) (comm : ∀ w, Commute (φ (emb w)) (φ b))
    (same : ∀ {X Y} (g : X ⟶ Y), F'.r g = F.r ((T.obj (f a)).map g)) : Realises α F' c (φ.comp emb) (φ b * x) where
  idem := IsIdempotentElem.mul_of_commute (k.commute b) idem k.idem
  commute w := (comm w).mul_right (k.commute _)
  rank m := by
    refine .trans ?_ ((k.rank (m.map (emb · * b))).trans (by simp [Function.comp_def, mul_assoc]))
    rw [same, Operates.mat, map_matrix, F.iso_comp, F.comp_iso]
    simp only [← Iso.eq_comp_inv] at h e
    exact le_antisymm (rank_matrix_le (biproduct.ι _ a ≫ i.inv) (i.hom ≫ biproduct.π _ a) (by simp [β.mul, h, e]))
      (rank_matrix_le (i.hom ≫ biproduct.π _ a) (biproduct.ι (fun a => (T.obj (f a)).obj X) a ≫ i.inv) (by simp [β.mul, h, e]))

theorem Twists.entry (T : Twists ω D D) (i : Y ≅ (T.sum f).obj X) (e : E ⟶ X) (u : X ⟶ E') (a b : N) (n : ι → ℤ) (z : ι → _) {g : Y ⟶ Y}
    (h : g ≫ i.hom = i.hom ≫ T.mat f (.single a b (∑ k, n k • z k)) X) : biproduct.ι _ a ≫ (((T.sum f).map e ≫ i.inv) ≫ g ≫ i.hom ≫ (T.sum f).map u) ≫ biproduct.π _ b =
      (T.obj (f a)).map e ≫ (∑ k, n k • T.times _ _ X (z k)) ≫ (T.obj (f b)).map u := by
  simp [reassoc_of% h, T.mat_single, -zsmul_eq_mul]

theorem rank_core [∀ a, (T.obj a).CommShift ℤ] [∀ a, (T.obj a).IsTriangulated] {L H I P Q : D} {l : L ⟶ E} {e : E ⟶ X} {u : X ⟶ E'} {h : E' ⟶ H} {v : L ⟶ I} {w : I ⟶ H}
    {x : I ⟶ P} {y : Q ⟶ I} (sq : v ≫ w = l ≫ (e ≫ u) ≫ h) (s : IsTri v x) (t : IsTri y w) (φ : ι → Matrix p q ℤ) (z : ι → _) (a b : G) :
    F.r (biproduct.matrix fun s t => ∑ i, φ i s t • T.times a b I (z i)) ≤
      F.r (biproduct.matrix fun s t => (T.obj a).map e ≫ (∑ i, φ i s t • T.times a b X (z i)) ≫ (T.obj b).map u) +
        Fintype.card p * F.dim ((T.obj a).obj P) + Fintype.card q * F.dim ((T.obj b).obj Q) := by
  have k := rank_matrix_le (F := F) ((T.obj a).map l) ((T.obj b).map h) (m := fun s t => (T.obj a).map e ≫ (∑ i, φ i s t • T.times a b X (z i)) ≫ (T.obj b).map u)
    (n := fun s t => (T.obj a).map v ≫ (∑ i, φ i s t • T.times a b I (z i)) ≫ (T.obj b).map w)
    (by simp [sum_comp, comp_sum, reassoc_of% T.natural, ← Functor.map_comp, sq])
  have c := (Angles.RankFn.IsExact.map fun _ : p => F.isExact (s.map (T.obj a))).ghost (𝟙 _) (biproduct.matrix fun s t => ∑ i, φ i s t • T.times a b I (z i))
  have d := (Angles.RankFn.IsExact.map fun _ : q => F.isExact (t.map (T.obj b))).ghost
    (biproduct.matrix fun s t => (T.obj a).map v ≫ ∑ i, φ i s t • T.times a b I (z i)) (𝟙 _)
  simp only [Category.id_comp, Category.comp_id, F.r_map, biproduct.map_matrix, biproduct.matrix_map, Category.assoc, Finset.sum_const, nsmul_eq_mul, Finset.card_univ] at c d
  grw [F.le_tgt ((T.obj a).map x)] at c
  grw [F.le_src ((T.obj b).map y)] at d
  linarith

end GaussianCohomology.Angles
