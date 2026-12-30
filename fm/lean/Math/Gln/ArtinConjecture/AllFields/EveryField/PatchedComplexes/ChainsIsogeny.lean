import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.ExactFunctorDefs
noncomputable section
open scoped Classical
namespace ArtinAllFields.EF.Sh.ExactFreeChains
open CategoryTheory Limits Function CochainComplex
variable {R : Type} [CommRing R]

theorem null_of_filtration {Y : ArtinAllFields.OperatorCalculus.Cx R} [∀ n, Module.Projective R (Y.X n)] (F : ℕ → ∀ n, Submodule R (Y.X n)) (u : R)
    (top : ∀ n x, x ∈ F 0 n) (step : ∀ k n, ∀ x ∈ F k (n + 1), (Y.d _ (n + 1 + 1)).hom x ∈ F k _ → ∃ y ∈ F (k + 1) n, u • x - (Y.d n _).hom y ∈ F (k + 1) _) (k) :
    ∃ g : Y ⟶ Y, Nonempty (Homotopy (u ^ k • 𝟙 Y) g) ∧ ∀ n x, (g.f n).hom x ∈ F k n := by
  induction k with
  | zero => exact ⟨_, ⟨.refl _⟩, fun _ _ => top _ _⟩
  | succ k ih =>
  obtain ⟨g, ⟨t⟩, m⟩ := ih
  have lift (i j : ℤ) (r : (ComplexShape.up ℤ).Rel j i) : ∃ h : Y.X i ⟶ Y.X j, ∀ x, h.hom x ∈ F (k + 1) j ∧ u • (g.f i).hom x + (Y.d j i).hom (h.hom x) ∈ F (k + 1) i := by
    let P : Submodule R (Y.X i × Y.X j) := (F (k + 1) j).comap (LinearMap.snd R _ _) ⊓ (F (k + 1) i).comap ((u • (g.f i).hom).coprod (Y.d j i).hom)
    obtain ⟨s, e⟩ := Module.projective_lifting_property (LinearMap.fst R _ _ ∘ₗ P.subtype) .id fun x => by
      obtain rfl : j + 1 = i := r
      obtain ⟨y, a, b⟩ := step k j _ (m _ x) (by rw [← LinearMap.comp_apply, ← ModuleCat.hom_comp, g.comm]; exact m _ _)
      exact ⟨⟨(x, -y), by simpa [P, a, sub_eq_add_neg] using b⟩, rfl⟩
    refine ⟨ModuleCat.ofHom (LinearMap.snd R _ _ ∘ₗ P.subtype ∘ₗ s), fun x => ⟨(s x).2.1, ?_⟩⟩
    nth_rw 1 [show x = (s x).1.1 from congr($e.symm x)]
    exact (s x).2.2
  choose h e using lift
  refine ⟨u • g + Homotopy.nullHomotopicMap' h, ⟨.trans (.ofEq (by simp [pow_succ', mul_smul])) ((t.smul u).add (Homotopy.nullHomotopy' h).symm)⟩, fun n x => ?_⟩
  have r : (ComplexShape.up ℤ).Rel (n - 1) n := by simp
  rw [HomologicalComplex.add_f_apply, Homotopy.nullHomotopicMap'_f r (k₀ := n + 1) rfl, add_left_comm]
  exact add_mem (e _ _ _ _).1 (e _ _ r x).2

theorem isog_of_cone {Y Y' : ArtinAllFields.OperatorCalculus.Cx R} {f : Y ⟶ Y'} {c : R} (t : Homotopy (c • 𝟙 (mappingCone f)) 0) : Isog (c * c) f := by
  let Q := HomotopyCategory.quotient (ModuleCat.{0} R) (.up ℤ)
  have z : c • 𝟙 (Q.obj (mappingCone f)) = 0 := by simpa using HomotopyCategory.eq_of_homotopy _ _ t
  have key (T) (d : T ∈ distTriang HomotopyCategory (ModuleCat.{0} R) (.up ℤ)) (z : c • 𝟙 T.obj₃ = 0) :
      ∃ g, T.mor₁ ≫ g = (c * c) • 𝟙 _ ∧ g ≫ T.mor₁ = (c * c) • 𝟙 _ := by
    obtain ⟨g, a⟩ := T.coyoneda_exact₂ d (c • 𝟙 _) (by simpa using T.mor₂ ≫= z)
    obtain ⟨k, b⟩ := T.coyoneda_exact₁ d ((T.mor₁ ≫ g - c • 𝟙 _)⟦(1 : ℤ)⟧') (by rw [← Functor.map_comp]; simp [← a])
    have : c • (T.mor₁ ≫ g - c • 𝟙 _) = 0 := (CategoryTheory.shiftFunctor _ (1 : ℤ)).map_injective (by
      rw [Functor.map_smul, b]; simpa using k ≫= z =≫ T.mor₃)
    exact ⟨c • g, by simpa [smul_sub, sub_eq_zero, mul_smul] using this, by simp [← a, mul_smul]⟩
  obtain ⟨g, a, b⟩ : ∃ g, Q.map f ≫ g = (c * c) • 𝟙 (Q.obj Y) ∧ g ≫ Q.map f = (c * c) • 𝟙 (Q.obj Y') := key _ (HomotopyCategory.mappingCone_triangleh_distinguished f) z
  obtain ⟨g, rfl⟩ := Q.map_surjective g
  exact ⟨g, ⟨HomotopyCategory.homotopyOfEq _ _ (by simpa using a)⟩, ⟨HomotopyCategory.homotopyOfEq _ _ (by simpa using b)⟩⟩

section Double
variable (D : HomologicalComplex₂ (ModuleCat.{0} R) (.up ℤ) (.up ℤ)) {k j n k' n' : ℤ}

def inc (h : k + j = n) : (D.X k).X j →ₗ[R] (D.total (.up ℤ)).X n := (D.ιTotal (.up ℤ) k j n h).hom

def low (k n : ℤ) : Submodule R ((D.total (.up ℤ)).X n) := .span R {x | ∃ i < k, ∃ j, ∃ h : i + j = n, ∃ y, inc D h y = x}

theorem inc_mem (l : k < k') (h : k + j = n) (y) : inc D h y ∈ low D k' n := Submodule.subset_span ⟨k, l, j, h, y, rfl⟩

variable {D}
theorem low_ind {M : Type} [AddCommGroup M] [Module R M] {x} (m : x ∈ low D k n) (L : _ →ₗ[R] M) {P : Submodule R M}
    (h : ∀ i < k, ∀ j (h : i + j = n) y, L (inc D h y) ∈ P) : L x ∈ P :=
  (Submodule.span_le (p := P.comap L)).2 (by rintro _ ⟨i, l, j, e, y, rfl⟩; exact h i l j e y) m

theorem d_inc (h : k + j = n) (h' : k' + j = n') (e : k + 1 = k') (y) :
    ((D.total (.up ℤ)).d n n').hom (inc D h y) - inc D h' (((D.d k k').f j).hom y) ∈ low D k' n' := by
  have q : k + (j + 1) = n' := by omega
  have : D.ιTotal (.up ℤ) k j n h ≫ (D.total (.up ℤ)).d n n' = _ := (Preadditive.comp_add ..).trans (congrArg₂ (· + ·)
    ((D.ι_D₁ ..).trans (D.d₁_eq (.up ℤ) e j n' h')) ((D.ι_D₂ ..).trans (D.d₂_eq (.up ℤ) k (i₂' := j + 1) rfl n' q)))
  rw [show ComplexShape.ε₁ (.up ℤ) (.up ℤ) (.up ℤ) (k, j) = 1 from rfl, one_smul] at this
  convert zsmul_mem (inc_mem D (show k < k' by omega) q (((D.X k).d j _).hom y)) k.negOnePow using 1
  exact sub_eq_iff_eq_add'.2 congr($(this).hom y)

theorem map_inc {D'} (f : D ⟶ D') (h : k + j = n) (y) : ((HomologicalComplex₂.total.map f (.up ℤ)).f n).hom (inc D h y) = inc D' h (((f.f k).f j).hom y) :=
  congr($(HomologicalComplex₂.ιTotal_map D D' f (.up ℤ) k j n h).hom y)

def Lead (x : (D.total (.up ℤ)).X n) (y : (D.X k).X j) : Prop := ∃ h : k + j = n, x - inc D h y ∈ low D k n

variable {x x' : (D.total (.up ℤ)).X n} {y y' : (D.X k).X j}

theorem exists_lead (m : x ∈ low D k' n) (k j) (e : k + 1 = k') (h : k + j = n) : ∃ y : (D.X k).X j, Lead x y := by
  obtain ⟨_, ⟨y, rfl⟩, z, m, rfl⟩ := Submodule.mem_sup.1 <| show x ∈ LinearMap.range (inc D h) ⊔ low D k n from low_ind m .id fun i l j' h' y => by
    obtain ⟨rfl, rfl⟩ | l : i = k ∧ j' = j ∨ i < k := by omega
    exacts [Submodule.mem_sup_left ⟨y, rfl⟩, Submodule.mem_sup_right (inc_mem D l _ _)]
  exact ⟨y, h, by simpa⟩

theorem Lead.add : Lead x y → Lead x' y' → Lead (x + x') (y + y') := fun ⟨h, a⟩ ⟨_, b⟩ => ⟨h, by simpa [add_sub_add_comm] using add_mem a b⟩
theorem Lead.smul (l : Lead x y) (u : R) : Lead (u • x) (u • y) := ⟨l.1, by simpa [smul_sub] using Submodule.smul_mem _ u l.2⟩

theorem Lead.d (l : Lead x y) (n' k') (r : n + 1 = n') (e : k + 1 = k') : Lead (((D.total (.up ℤ)).d n n').hom x) (((D.d k k').f j).hom y) := by
  obtain ⟨h, m⟩ := l
  have := low_ind m ((D.total (.up ℤ)).d n n').hom (P := low D k' n') fun i l j h y =>
    (Submodule.sub_mem_iff_left _ (inc_mem D (by omega) _ _)).1 (low_ind (d_inc h (by omega) rfl y) .id fun _ _ _ => inc_mem D (by omega))
  exact ⟨by omega, by simpa only [map_sub, sub_add_sub_cancel] using add_mem this (d_inc h (by omega) e y)⟩

theorem Lead.map (l : Lead x y) {D'} (f : D ⟶ D') : Lead (((HomologicalComplex₂.total.map f (.up ℤ)).f n).hom x) (((f.f k).f j).hom y) :=
  ⟨l.1, by rw [← map_inc, ← map_sub]; exact low_ind l.2 _ fun i l j h y => map_inc f h y ▸ inc_mem D' l h _⟩

theorem Lead.iff (l : Lead x y) (e : k' = k) : x ∈ low D k' n ↔ y = 0 := by
  obtain ⟨h, l⟩ := l
  subst k'
  refine ⟨fun m => ?_, fun z => by simpa [z] using l⟩
  let g (a b) : (D.X a).X b ⟶ (D.X k).X j := if e : a = k ∧ b = j then eqToHom (by rw [e.1, e.2]) else 0
  obtain ⟨L, e⟩ : ∃ L : _ →ₗ[R] (D.X k).X j, ∀ a b (h : a + b = n) y, L (inc D h y) = (g a b).hom y :=
    ⟨_, fun a b h y => congr($(D.ι_totalDesc (c₁₂ := .up ℤ) (i₁₂ := n) (fun a b _ => g a b) a b h).hom y)⟩
  simpa [e, g] using low_ind ((Submodule.sub_mem_iff_right _ m).1 l) L (P := ⊥) fun i l j h y => by simp [e, g, l.ne]

theorem low_ends {b : ℕ} (z : ∀ i : ℤ, b < i.natAbs → ∀ j (y : (D.X i).X j), y = 0) : (b < k → x ∈ low D k n) ∧ (x ∈ low D k n → k ≤ -b → x = 0) := by
  refine ⟨fun l => ?_, fun m l => low_ind m .id (P := ⊥) fun i _ j h y => by simp [z i (by omega) j y]⟩
  have : (ModuleCat.ofHom (low D k n).mkQ : (D.total (.up ℤ)).X n ⟶ _) = 0 := HomologicalComplex₂.total.hom_ext _ fun i j h =>
    ModuleCat.hom_ext <| LinearMap.ext fun y => (Submodule.Quotient.mk_eq_zero _).2 <| by
      by_cases c : i < k
      exacts [inc_mem D c h y, by simp [z i (by omega) j y]]
  exact (Submodule.Quotient.mk_eq_zero _).1 congr($(this).hom x)

theorem exists_cone {Y Y' : ArtinAllFields.OperatorCalculus.Cx R} (f : Y ⟶ Y') : ∃ E : ∀ n, (mappingCone f).X n ≃ₗ[R] Y.X (n + 1) × Y'.X n, ∀ n z,
    E (n + 1) (((mappingCone f).d n _).hom z) = (-(Y.d _ _).hom (E n z).1, (f.f _).hom (E n z).1 + (Y'.d _ _).hom (E n z).2) := by
  refine ⟨fun n => .ofLinear (((mappingCone.fst f).1.v n _ rfl).hom.prod ((mappingCone.snd f).v n n (add_zero n)).hom)
    (((mappingCone.inl f).v (n + 1) n (by omega)).hom.coprod ((mappingCone.inr f).f n).hom) ?_ congr($(mappingCone.id_X f n _ rfl).hom),
    fun n z => Prod.ext congr($(mappingCone.d_fst_v f n _ _ rfl rfl).hom z) congr($(mappingCone.d_snd_v f n _ rfl).hom z)⟩
  simp only [LinearMap.prod_comp, LinearMap.comp_coprod, ← ModuleCat.hom_comp, mappingCone.inl_v_fst_v, mappingCone.inl_v_snd_v, mappingCone.inr_f_fst_v, mappingCone.inr_f_snd_v]
  ext <;> simp

variable (D) in
theorem projective_total [∀ i j, Projective ((D.X i).X j)] (n) : Module.Projective R ((D.total (.up ℤ)).X n) :=
  have : Projective ((D.total (.up ℤ)).X n) :=
    ⟨fun g e _ => ⟨D.totalDesc fun i j h => Projective.factorThru (D.ιTotal _ i j n h ≫ g) e, HomologicalComplex₂.total.hom_ext _ (by simp)⟩⟩
  inferInstance

theorem exists_of_lead (y : (D.X k).X j) (k' n) (l : k < k') (h : k + j = n) : ∃ x ∈ low D k' n, Lead x y := ⟨_, inc_mem D l h y, h, by simp⟩

set_option maxHeartbeats 400000 in
theorem isog_total {D'} (f : D ⟶ D') (u : R) {b : ℕ} [∀ i j, Projective ((D.X i).X j)] [∀ i j, Projective ((D'.X i).X j)]
    (z : ∀ i : ℤ, b < i.natAbs → ∀ j (y : (D.X i).X j), y = 0) (z' : ∀ i : ℤ, b < i.natAbs → ∀ j (y : (D'.X i).X j), y = 0)
    (row : ∀ i j (x : (D.X (i + 1)).X j) (y : (D'.X i).X j), ((D.d _ (i + 1 + 1)).f j).hom x = 0 → ((f.f _).f j).hom x = ((D'.d _ _).f j).hom y →
      ∃ a b, u • x = ((D.d i _).f j).hom a ∧ u • y = ((f.f _).f j).hom a + ((D'.d (i - 1) _).f j).hom b) :
    Isog (u ^ (4 * b + 4)) (HomologicalComplex₂.total.map f (.up ℤ)) := by
  obtain ⟨E, hE⟩ := exists_cone (HomologicalComplex₂.total.map f (.up ℤ))
  suffices t : Nonempty (Homotopy (u ^ (2 * b + 2) • 𝟙 (mappingCone (HomologicalComplex₂.total.map f (.up ℤ)))) 0) by
    rw [show 4 * b + 4 = 2 * b + 2 + (2 * b + 2) by ring, pow_add]; exact isog_of_cone t.some
  generalize mappingCone (HomologicalComplex₂.total.map f (.up ℤ)) = Y at E hE ⊢
  have := projective_total D
  have := projective_total D'
  have pr' (n) := Module.Projective.of_equiv (E n).symm
  obtain ⟨F, mem⟩ : ∃ F : ℤ → ∀ n, Submodule R (Y.X n), ∀ k n x, x ∈ F k n ↔ (E n x).1 ∈ low D (k + 1) _ ∧ (E n x).2 ∈ low D' k _ :=
    ⟨fun k n => ((low D (k + 1) (n + 1)).prod (low D' k n)).comap (E n).toLinearMap, fun _ _ _ => Iff.rfl⟩
  obtain ⟨g, ⟨t⟩, m⟩ := null_of_filtration (fun k => F (b + 1 - k)) u (fun n x => (mem _ _ _).2 ⟨(low_ends z).1 (by omega), (low_ends z').1 (by omega)⟩) (fun k n w m m' => by
    generalize hi : (b : ℤ) + 1 - (k + 1 : ℕ) = i
    simp only [mem, hE, neg_mem_iff] at m m'
    obtain ⟨x, lx⟩ := exists_lead m.1 (i + 1) (n + 1 - i) (by omega) (by omega)
    obtain ⟨y, ly⟩ := exists_lead m.2 i (n + 1 - i) (by omega) (by omega)
    obtain ⟨a, c, e, e'⟩ := row i _ x (-y) (((lx.d _ _ rfl rfl).iff (by omega)).1 m'.1)
      (by rw [map_neg]; exact eq_neg_of_add_eq_zero_left ((((lx.map f).add (ly.d _ _ rfl rfl)).iff (by omega)).1 m'.2))
    obtain ⟨A, mA, la⟩ := exists_of_lead a (i + 1) (n + 1) (by omega) (by omega)
    obtain ⟨C, mC, lc⟩ := exists_of_lead c i n (by omega) (by omega)
    refine ⟨-(E n).symm (A, C), by simp [mem, mA, mC], ?_⟩
    rw [map_neg, sub_neg_eq_add, mem, map_add, hE, map_smul, LinearEquiv.apply_symm_apply]
    exact ⟨by simpa using (((lx.smul u).add ((la.d _ _ rfl rfl).smul (-1))).iff rfl).2 (by simp [e]),
      (((ly.smul u).add ((la.map f).add (lc.d _ _ rfl (by omega)))).iff rfl).2 (by simp [← e'])⟩) (2 * b + 2)
  simp only [mem] at m
  obtain rfl : g = 0 := by
    ext n x
    exact (E n).map_eq_zero_iff.1 (Prod.ext ((low_ends z).2 (m n x).1 (by omega)) ((low_ends z').2 (m n x).2 (by omega)))
  exact ⟨t⟩
end Double

open _root_.ArtinAllFields.Cx
variable {M : ℕ} {K : Type} [Field K] [NumberField K] {T : Set (Pl K)}

theorem row_iff {𝒞 : Type*} [Category 𝒞] [Preadditive 𝒞] [HasBinaryBiproducts 𝒞] (Ψ : 𝒞 ⥤ ModuleCat.{0} R) [Ψ.Additive] {A B C A' B' C' : 𝒞}
    (p : A ⟶ B) (q : B ⟶ C) (p' : A' ⟶ B') (q' : B' ⟶ C') (f : A ⟶ B') (g : B ⟶ C') (u : R) :
    (∀ x y, (Ψ.map q).hom x = 0 → (Ψ.map g).hom x = (Ψ.map q').hom y → ∃ a b, u • x = (Ψ.map p).hom a ∧ u • y = (Ψ.map f).hom a + (Ψ.map p').hom b) ↔
      ∀ z, (Ψ.map (Biprod.ofComponents q g 0 (-q'))).hom z = 0 → ∃ w, u • z = (Ψ.map (Biprod.ofComponents p f 0 p')).hom w := by
  obtain ⟨E, e⟩ : ∃ E : ∀ A B, Ψ.obj (A ⊞ B) ≃ₗ[R] Ψ.obj A × Ψ.obj B, ∀ A B z, E A B z = ((Ψ.map biprod.fst).hom z, (Ψ.map biprod.snd).hom z) := by
    refine ⟨fun A B => .ofLinear ((Ψ.map biprod.fst).hom.prod (Ψ.map biprod.snd).hom) ((Ψ.map biprod.inl).hom.coprod (Ψ.map biprod.inr).hom) ?_ ?_, fun _ _ _ => rfl⟩ <;>
      simp only [LinearMap.prod_comp, LinearMap.comp_coprod, LinearMap.coprod_comp_prod, ← ModuleCat.hom_comp, ← Ψ.map_comp, ← ModuleCat.hom_add, ← Ψ.map_add] <;> ext <;> simp
  have k {A B A' B' : 𝒞} (p : A ⟶ B) (f : A ⟶ B') (p' : A' ⟶ B') (z) :
      E _ _ ((Ψ.map (Biprod.ofComponents p f 0 p')).hom z) = ((Ψ.map p).hom (E _ _ z).1, (Ψ.map f).hom (E _ _ z).1 + (Ψ.map p').hom (E _ _ z).2) := by
    simp only [e, ← LinearMap.comp_apply, ← ModuleCat.hom_comp, ← Ψ.map_comp]; simp
  simp only [(E B B').symm.surjective.forall, (E A A').symm.surjective.exists, ← (E B B').injective.eq_iff, ← (E C C').injective.eq_iff, k]
  simp [add_neg_eq_zero]

variable {A B C : Rep.{0} R (GA K M)} {Φ : Rep.{0} R (GA K M) ⥤ ArtinAllFields.OperatorCalculus.Cx R} [Φ.Additive]

theorem isAt_biprod (a : IsAt T A) (b : IsAt T B) : IsAt T (A ⊞ B) := by
  have t (z : (A ⊞ B : Rep.{0} R _)) : (biprod.inl : A ⟶ A ⊞ B).hom ((biprod.fst : A ⊞ B ⟶ A).hom z) + (biprod.inr : B ⟶ A ⊞ B).hom ((biprod.snd : A ⊞ B ⟶ B).hom z) = z :=
    congr($(biprod.total (X := A) (Y := B)).hom z)
  have t (z) : ∃ x y, (biprod.inl : A ⟶ A ⊞ B).hom x + (biprod.inr : B ⟶ A ⊞ B).hom y = z := ⟨_, _, t z⟩
  refine ⟨fun z => ?_, fun g => LinearMap.ext fun z => ?_⟩ <;> obtain ⟨x, y, rfl⟩ := t z <;> simp only [map_add, ← Rep.hom_comm_apply, a.2, b.2]
  filter_upwards [a.1 x, b.1 y] with g p q using by rw [p, q]

theorem exact_upto (h : IsEx T Φ) (a : IsAt T A) (b : IsAt T B) (c : IsAt T C) {α : A ⟶ B} {β : B ⟶ C} {u : R} (e : ∀ z, β.hom z = 0 → ∃ w, u • z = α.hom w)
    (j z) (hz : ((Φ.map β).f j).hom z = 0) : ∃ w, u • z = ((Φ.map α).f j).hom w := by
  obtain ⟨Z, ι, hZ, e₁⟩ : ∃ (Z : _) (ι : Z ⟶ B), IsAt T Z ∧ Exact ι.hom β.hom :=
    ⟨.of (B.ρ.subrepresentation (LinearMap.ker β.hom.toLinearMap) fun g x (m : β.hom x = 0) => show β.hom _ = 0 by rw [Rep.hom_comm_apply, m, map_zero]),
      Rep.ofHom (σ := B.ρ) ⟨Submodule.subtype _, fun _ => rfl⟩, ⟨fun x => (b.1 x.1).mono fun _ e => Subtype.ext e, fun g => LinearMap.ext fun x => Subtype.ext congr($(b.2 g) x.1)⟩,
      LinearMap.exact_subtype_ker_map β.hom.toLinearMap⟩
  obtain ⟨Q, π, hQ, e₂⟩ : ∃ (Q : _) (π : B ⟶ Q), IsAt T Q ∧ Exact α.hom π.hom :=
    ⟨.of (B.ρ.quotient (LinearMap.range α.hom.toLinearMap) fun g => by rintro _ ⟨x, rfl⟩; exact ⟨_, Rep.hom_comm_apply α g x⟩),
      Rep.ofHom (ρ := B.ρ) ⟨Submodule.mkQ _, fun _ => rfl⟩, ⟨by rintro ⟨x⟩; exact (b.1 x).mono fun _ e => congrArg (Submodule.mkQ _) e,
        fun g => LinearMap.ext (by rintro ⟨x⟩; exact congrArg (Submodule.mkQ _) congr($(b.2 g) x))⟩, LinearMap.exact_map_mkQ_range α.hom.toLinearMap⟩
  have zero : (u • ι) ≫ π = 0 := by
    ext x
    exact (e₂ _).2 ((e _ (e₁.apply_apply_eq_zero x)).imp fun _ => Eq.symm)
  have := h.linear
  have zero := congrArg Φ.map zero
  rw [Φ.map_comp, Φ.map_smul, Φ.map_zero] at zero
  obtain ⟨y, rfl⟩ := (h.exact ι β hZ b c e₁ j z).1 hz
  exact ((h.exact α π a b hQ e₂ j _).1 congr(($(zero).f j).hom y)).imp fun _ => Eq.symm

theorem isog (h : IsEx T Φ) {b} {V V' : RepCochainComplex R (GA K M)} (bd : Within b V) (bd' : Within b V')
    (md : ∀ i, IsMod T (V.X i) ∧ IsMod T (V'.X i)) {f : V ⟶ V'} {u : R} (q : IsIsogenyQuasiIsoUpToScalar u f) : Isog (u ^ (4 * b + 4)) ((tot Φ).map f) := by
  have pr {V} (m : IsMod T V) (j) : Projective ((Φ.obj V).X j) := by have := h.free V m j; infer_instance
  have (i j : ℤ) : Projective ((((onComplexes Φ).obj V).X i).X j) := pr (md i).1 j
  have (i j : ℤ) : Projective ((((onComplexes Φ).obj V').X i).X j) := pr (md i).2 j
  have z {V} (z : IsZero V) (j) (y : (Φ.obj V).X j) : y = 0 := congr(($((Φ.map_isZero z).eq_of_src (𝟙 _) 0).f j).hom y)
  have a (i j) : IsAt T (V.X i ⊞ V'.X j) := isAt_biprod ⟨(md i).1.1, (md i).1.3⟩ ⟨(md j).2.1, (md j).2.3⟩
  refine isog_total ((onComplexes Φ).map f) u (fun i l => z (bd i l)) (fun i l => z (bd' i l)) fun i j => ?_
  have r (Ψ : Rep.{0} R (GA K M) ⥤ ModuleCat.{0} R) [Ψ.Additive] := row_iff Ψ (V.d i (i + 1)) (V.d _ (i + 1 + 1)) (V'.d (i - 1) i) (V'.d i (i + 1)) (f.f _) (f.f _) u
  exact (r (Φ ⋙ HomologicalComplex.eval _ _ j)).2 (exact_upto h (a _ _) (a _ _) (a _ _) ((r (forget₂ _ _)).1 (q i)) j)
end ArtinAllFields.EF.Sh.ExactFreeChains
