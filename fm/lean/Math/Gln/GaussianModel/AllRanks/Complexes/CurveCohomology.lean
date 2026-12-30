import Gln.GaussianModel.AllRanks.Complexes.NullityRules
import Mathlib.Algebra.Homology.HomotopyCategory.HomologicalFunctor

noncomputable section
namespace Grand.GradedComplexes
open CategoryTheory Limits RamanujanBound RamanujanBound.Axes RamanujanBound.Axes.Large RamanujanBound.Pairing CochainComplex Function
open scoped ENNReal

attribute [local instance] HasDerivedCategory.standard

section
variable {C : Type*} [Category C] [Abelian C] (T : C ⥤ C) [T.Additive] (τ : ∀ X, X ⟶ T.obj X) {K L : CochainComplex C ℤ}

def IsHomotopy (K : CochainComplex C ℤ) (h : ∀ i j, j + 1 = i → (K.X i ⟶ T.obj (K.X j))) : Prop :=
  ∀ j, τ (K.X (j + 1)) = K.d (j + 1) _ ≫ h (j + 1 + 1) (j + 1) rfl + h _ j rfl ≫ T.map (K.d j _)

variable {T τ} (nat : ∀ {X Y} (f : X ⟶ Y), f ≫ τ Y = τ X ≫ T.map f)
include nat
open mappingCone

theorem IsHomotopy.cone {h k} (a : IsHomotopy T τ K h) (b : IsHomotopy T τ L k) (f : K ⟶ L) (c : ∀ i j e, f.f i ≫ k i j e = h i j e ≫ T.map (f.f j)) :
    ∃ h, IsHomotopy T τ (mappingCone f) h := by
  refine ⟨fun i j e => (snd f).v i i (add_zero i) ≫ k i j e ≫ T.map ((inr f).f j) - (fst f).1.v i _ rfl ≫ h _ i rfl ≫ T.map ((inl f).v i j (by omega)),
    fun j => ext_from f (j + 1 + 1) _ rfl ?_ ?_⟩
  · rw [nat, a]
    simp [inl_v_d_assoc f (j + 1 + 1) (j + 1) (j + 1 + 1 + 1) (by omega) (by omega), ← T.map_comp, -Functor.map_comp,
      inl_v_d f (j + 1) j (j + 1 + 1) (by omega) (by omega), reassoc_of% c]
    abel
  · rw [nat, b]; simp [← T.map_comp, -Functor.map_comp]

theorem exists_isHomotopy (f : K ⟶ L) (e : ∀ j, L.X j ⟶ T.obj (K.X j)) (a : ∀ j, f.f j ≫ e j = τ _) (b : ∀ j, e j ≫ T.map (f.f j) = τ _)
    (c : ∀ i j, L.d i j ≫ e j = e i ≫ T.map (K.d i j)) : ∃ h, IsHomotopy T τ (mappingCone f) h := by
  refine ⟨fun i j _ => (snd f).v i i (add_zero i) ≫ e i ≫ T.map ((inl f).v i j (by omega)), fun j => ext_from f (j + 1 + 1) _ rfl ?_ ?_⟩
  · simp [nat, inl_v_d_assoc f (j + 1 + 1) (j + 1) (j + 1 + 1 + 1) (by omega) (by omega), reassoc_of% a]
  · simp only [Category.assoc, ← T.map_comp, inl_v_d f (j + 1) j (j + 1 + 1) (by omega) (by omega)]
    simp [nat, reassoc_of% b, reassoc_of% c]

end

variable {G B S : Type} [AddCommGroup G] [DecidableEq G] [Ring B] [SetLike S B] [AddSubgroupClass S B] {𝒜 : G → S} [GradedRing 𝒜]
  {r : ℕ} {𝔸 : Axes 𝒜 r} {R : Type} [Ring R] {Z : Set (Form 𝒜)} {x y z w : Form 𝒜} {K : GradedComplex 𝒜 R} {a b : G}

def mulFormComplexMap (y : Form 𝒜) (K : GradedComplex 𝒜 R) : K ⟶ (twistComplex 𝒜 R y.g).obj K := ((toTwistF _ _ y.cen y.g).mapHomologicalComplex _).app K

abbrev coneComplex (y : Form 𝒜) (K : GradedComplex 𝒜 R) : GradedComplex 𝒜 R := mappingCone (mulFormComplexMap y K)

def IsNullHomotopicForm (z : Form 𝒜) (K : GradedComplex 𝒜 R) : Prop := ∃ h, IsHomotopy (GrMod.twistF 𝒜 _ z.g) (toTwistF 𝒜 _ z.cen z.g).app K h

theorem annihilates_coneComplex : IsNullHomotopicForm y (coneComplex y K) :=
  exists_isHomotopy (fun f => (toTwistF ..).naturality f) _ (fun _ => 𝟙 _) (fun _ => rfl) (fun _ => rfl) fun _ _ => rfl

theorem IsNullHomotopicForm.cone (h : IsNullHomotopicForm z K) : IsNullHomotopicForm z (coneComplex y K) := by
  obtain ⟨h, k⟩ := h
  have key {C : Type 1} [Category.{0} C] [Abelian C] (T U : C ⥤ C) [T.Additive] [U.Additive] (τ : ∀ X, X ⟶ T.obj X) (s : ∀ X, U.obj (T.obj X) ⟶ T.obj (U.obj X))
      (n : ∀ {X Y} (f : X ⟶ Y), U.map (T.map f) ≫ s Y = s X ≫ T.map (U.map f)) (e : ∀ X, U.map (τ X) ≫ s X = τ _) {K h} (k : IsHomotopy T τ K h) :
      IsHomotopy T τ ((U.mapHomologicalComplex _).obj K) fun i j e => U.map (h i j e) ≫ s _ := fun j =>
    show τ (U.obj _) = U.map _ ≫ U.map _ ≫ s _ + (U.map _ ≫ s _) ≫ T.map (U.map _) by rw [← e, k]; simp [n]
  let s : GrMod.twistF 𝒜 (ModuleCat R) z.g ⋙ GrMod.twistF 𝒜 _ y.g ≅ GrMod.twistF 𝒜 _ y.g ⋙ GrMod.twistF 𝒜 _ z.g :=
    NatIso.ofComponents (fun M => GrMod.isoMk (fun c => castIso M (add_right_comm c y.g z.g)) fun c d x =>
      (act_comp_one M (add_right_comm ..) x).trans (one_comp_act M (add_right_comm ..) x).symm) fun f => GrMod.hom_ext fun _ => (f.comm ..).symm
  refine k.cone (fun f => (toTwistF ..).naturality f) (key _ (GrMod.twistF 𝒜 _ y.g) _ s.hom.app (fun f => s.hom.naturality f)
    (fun M => GrMod.hom_ext fun _ => act_comp_one M (add_right_comm ..) _) k) _ fun i j e => ?_
  exact ((toTwistF 𝒜 _ y.cen y.g).naturality_assoc (h i j e) _).symm.trans (congrArg _ (GrMod.hom_ext fun _ => act_comp_one (K.X j) (add_right_comm ..) _))

theorem exists_homologyMap (y : Form 𝒜) (K : GradedComplex 𝒜 R) (j) : ∃ (e : K.homology j ≅ K.homology j) (e' : _ ≅ (K.homology j).twist y.g),
    (toTwistF 𝒜 _ y.cen y.g).app (K.homology j) = e.inv ≫ HomologicalComplex.homologyMap (mulFormComplexMap y K) j ≫ e'.hom :=
  ⟨(K.sc j).mapHomologyIso (𝟭 _), (K.sc j).mapHomologyIso (GrMod.twistF 𝒜 _ y.g), NatTrans.app_homology _ (K.sc j)⟩

theorem IsNullHomotopicForm.smul (h : IsNullHomotopicForm z K) {j} (t : Tot (K.homology j)) : z.x • t = 0 := by
  obtain ⟨h, k⟩ := h
  obtain ⟨_, _, e⟩ := exists_homologyMap z K j
  have : mulFormComplexMap z K = Homotopy.nullHomotopicMap' h := HomologicalComplex.hom_ext _ _ fun j => by
    obtain ⟨j, rfl⟩ := add_right_surjective 1 j
    exact (k j).trans (Homotopy.nullHomotopicMap'_f (C := K) (D := (twistComplex 𝒜 R z.g).obj K) rfl rfl h).symm
  rw [((Homotopy.ofEq this).trans (.nullHomotopy' _)).homologyMap_eq, HomologicalComplex.homologyMap_zero, zero_comp, comp_zero] at e
  induction t using Tot.induction with
  | add _ _ a b => rw [smul_add, a, b, add_zero]
  | of a m => rw [Tot.smul_of _ z.mem (add_comm ..), Tot.of_eq_zero]; exact congr(($e).app a m)

theorem smul_homology_eq_zero_of_annihilates (h : ∀ z ∈ Z, IsNullHomotopicForm z K) {c} (m : c ∈ Ideal.span (Form.x '' Z)) {j} (t : Tot (K.homology j)) : c • t = 0 :=
  Ideal.span_le (I := (LinearMap.toSpanSingleton B _ t).ker).2 (Set.forall_mem_image.2 fun z m => (h z m).smul t) m

theorem exists_exact (y : Form 𝒜) (K : GradedComplex 𝒜 R) (j) (e : y.g = a) : ∃ (p : (K.homology j).twist a ⟶ (coneComplex y K).homology j)
    (δ : (coneComplex y K).homology j ⟶ K.homology (j + 1)), ∀ c, Exact ((K.homology j).act c (c + a) y.x) (p.app c) ∧ Exact (p.app c) (δ.app c) := by
  subst e
  have t := HomotopyCategory.mappingCone_triangleh_distinguished (mulFormComplexMap y K)
  obtain ⟨p, δ, w, w', a, b⟩ : ∃ (p : _ ⟶ (coneComplex y K).homology j) (δ : _ ⟶ (K⟦(1 : ℤ)⟧).homology j) (w : _) (w' : _),
      (ShortComplex.mk (HomologicalComplex.homologyMap (mulFormComplexMap y K) j) p w).Exact ∧ (ShortComplex.mk p δ w').Exact :=
    have key {K L M : GradedComplex 𝒜 R} (f : K ⟶ L) {g : _ ⟶ (HomotopyCategory.quotient _ _).obj M} (t : IsTri ((HomotopyCategory.quotient _ _).map f) g) (g')
        (e : (HomotopyCategory.quotient _ _).map g' = g) : ∃ w, (ShortComplex.mk (HomologicalComplex.homologyMap f j) (HomologicalComplex.homologyMap g' j) w).Exact := by
      subst e
      let S := (Pretriangulated.shortComplexOfDistTriangle _ t.choose_spec).map (HomotopyCategory.homologyFunctor _ _ j)
      have i := HomotopyCategory.homologyFunctorFactors (GrMod 𝒜 (ModuleCat.{0} R)) (.up ℤ) j
      have k {X Y Z} (a : S.X₁ ≅ X) (b : S.X₂ ≅ Y) (c : S.X₃ ≅ Z) {f g} (p : a.inv ≫ S.f ≫ b.hom = f) (q : b.inv ≫ S.g ≫ c.hom = g) :
          ∃ w, (ShortComplex.mk f g w).Exact := by
        subst p q
        exact ⟨by simp, ShortComplex.exact_of_iso (S₁ := S) (ShortComplex.isoMk a b c) (Functor.map_distinguished_exact ..)⟩
      exact k (i.app K) (i.app L) (i.app M) (NatIso.naturality_1 i f) (NatIso.naturality_1 i g')
    have a := key (mulFormComplexMap y K) (isTri_of_mem t) (mappingCone.inr _) rfl
    have i := ((HomotopyCategory.quotient _ _).commShiftIso (1 : ℤ)).app K
    have b := key (M := K⟦(1 : ℤ)⟧) (mappingCone.inr (mulFormComplexMap y K))
      (@IsTri.comp_iso _ _ _ _ _ _ _ _ _ _ _ _ _ (isTri_of_mem (Pretriangulated.rot_of_distTriang _ t)) i.inv i.isIso_inv) _ (Functor.map_preimage ..)
    ⟨_, _, _, _, a.snd, b.snd⟩
  obtain ⟨e, e', h⟩ := exists_homologyMap y K j
  have i : (K⟦(1 : ℤ)⟧).homology j ≅ K.homology (j + 1) := ((HomologicalComplex.homologyFunctor _ (.up ℤ) 0).shiftIso 1 j _ (add_comm ..)).app K
  have ex {S : ShortComplex (GrMod 𝒜 (ModuleCat.{0} R))} (h : S.Exact) {X Y Z} (a : _ ≅ X) (b : _ ≅ Y) (c : _ ≅ Z) d :
      Exact ((a.inv ≫ S.f ≫ b.hom).app d) ((b.inv ≫ S.g ≫ c.hom).app d) :=
    (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).1 ((GrMod.exact_iff (.mk (a.inv ≫ S.f ≫ b.hom) (b.inv ≫ S.g ≫ c.hom) (by simp))).1
      (ShortComplex.exact_of_iso (ShortComplex.isoMk a b c) h) d)
  exact ⟨e'.inv ≫ p, δ ≫ i.hom, fun c => ⟨by have := ex a e e' (.refl _) c; rw [← h] at this; exact this, ex b e' (.refl _) i c⟩⟩

theorem saturated_cone (s : ∀ a, 𝔸.Saturated K a) (a) : 𝔸.Saturated (coneComplex y K) a :=
  (saturated_three (Serre.isTri_cone _)).2.2 (s _) (saturated_twist.2 (s _))

theorem annihilates_insert_coneComplex (h : ∀ z ∈ Z, IsNullHomotopicForm z K) : ∀ z ∈ insert y Z, IsNullHomotopicForm z (coneComplex y K) := Set.forall_mem_insert.2 ⟨annihilates_coneComplex, fun z m => (h z m).cone⟩

theorem inverts_homology (s : ∀ a, 𝔸.Saturated K a) (h : ∀ z ∈ Z, IsNullHomotopicForm z K) (n : 𝔸.NoZero (Form.x '' insert w Z)) (j) : Inverts w.g w.x (K.homology j) := by
  have tor j : 𝔸.torsion R ((coneComplex w K).homology j) := fun i => nilp_iff.2 fun t => (n i).imp fun _ m => smul_homology_eq_zero_of_annihilates (annihilates_insert_coneComplex h) m t
  have : QuasiIso (mulFormComplexMap w K) := (DerivedCategory.isIso_Q_map_iff_quasiIso ..).1 <| (Serre.isTri_cone _).isIso_left.2 <| Serre.isZero_Q_of_within fun j =>
    GrMod.isZero_iff.2 fun a => (𝔸.isZero_H_of_homology tor a j).of_iso
      (((Serre.homologyIso (GrMod.eval 𝒜 _ a) j).app _).symm ≪≫ @asIso _ _ _ _ _ (saturated_cone s a j))
  obtain ⟨e, e', h⟩ := exists_homologyMap w K j
  have := (quasiIsoAt_iff_isIso_homologyMap _ j).1 (this.quasiIsoAt j)
  rintro a _ rfl
  rw [add_comm]
  exact (congrArg (fun f => IsIso (f.app a)) h).mpr ((GrMod.eval 𝒜 _ a).map_isIso (e.inv ≫ HomologicalComplex.homologyMap (mulFormComplexMap w K) j ≫ e'.hom))

variable (𝔸 Z a b) in
def Divides : Prop := ∃ (x y w : Form 𝒜) (q : B), x.g = a ∧ y.g = a ∧ w.g = b ∧ q ∈ 𝒜 b ∧
  𝔸.NoZero (Form.x '' insert w (insert x Z)) ∧ 𝔸.NoZero (Form.x '' insert w (insert y Z)) ∧
  (∃ n, q * w.x ^ n ∈ Ideal.span (Form.x '' insert x Z)) ∧ ∃ n c, w.x ^ n - q * c ∈ Ideal.span (Form.x '' insert y Z)

variable [BigLength R]

theorem homologyLength_eq_of_saturated (s : ∀ a, 𝔸.Saturated K a) (a j) : ((𝔸.Q R).obj K).hl a j = elen ((K.homology j).obj a) :=
  (cohomologyLength_of_saturated₂ (s a) j).trans (objectLength_congr ((Serre.homologyIso (GrMod.eval 𝒜 _ a) j).app K))

variable (𝔸) in
theorem isExt_coneComplex (y : Form 𝒜) (K : GradedComplex 𝒜 R) : IsExt ((𝔸.Q R).obj K) ((𝔸.twist R y.g).obj ((𝔸.Q R).obj K)) ((𝔸.Q R).obj (coneComplex y K)) :=
  (𝔸.isTri_cone _).isExt.iso₂ ((𝔸.twistQ R y.g).app K).symm

theorem homologyLength_cone_le (a j) : ((𝔸.Q R).obj (coneComplex y K)).hl a j ≤ ((𝔸.Q R).obj K).hl (a + y.g) j + ((𝔸.Q R).obj K).hl a (j + 1) := by
  simpa only [cohomologyLength_twist₂, cohomologyLength_shift₂] using cohomologyLength_le_add (isExt_coneComplex 𝔸 y K).rot a j

theorem Divides.homologyLength_le_add (d : Divides 𝔸 Z a b) (s : ∀ a, 𝔸.Saturated K a) (h : ∀ z ∈ Z, IsNullHomotopicForm z K) (j) :
    ((𝔸.Q R).obj K).hl a j ≤ ((𝔸.Q R).obj K).hl 0 j + (((𝔸.Q R).obj K).hl b j + ((𝔸.Q R).obj K).hl 0 (j + 1)) := by
  obtain ⟨x, y, w, q, ex, ey, rfl, mq, nx, ny, ⟨m, vx⟩, n, c, vy⟩ := d
  obtain ⟨p, ε, hp⟩ := exists_exact x K j ex
  replace hp c := (hp c).1; clear ε
  obtain ⟨u, δ, hu⟩ := exists_exact y K j ey
  have ix := inverts_homology (saturated_cone s) (annihilates_insert_coneComplex h) nx j
  have iy := inverts_homology (saturated_cone s) (annihilates_insert_coneComplex h) ny j
  have kill e : ((coneComplex x K).homology j).act 0 w.g q e = 0 := by
    obtain ⟨t, k⟩ := (ix.bijective w.mem m).2 (Tot.of _ 0 e)
    exact smul_of_eq_zero.1 (by rw [← k, smul_smul]; exact smul_homology_eq_zero_of_annihilates (annihilates_insert_coneComplex h) vx t) _
  have onto : Surjective (((coneComplex y K).homology j).act 0 w.g q) := fun e => by
    obtain ⟨t, k⟩ := (iy.bijective w.mem n).2 (Tot.of _ _ e)
    have := smul_homology_eq_zero_of_annihilates (annihilates_insert_coneComplex h) vy t
    rw [sub_smul, sub_eq_zero, mul_smul] at this
    exact ⟨totPart _ 0 (c • t), by rw [← totPart_smul mq (add_zero _), this.symm.trans k, totPart_of]⟩
  rw [← zero_add a]
  simp only [homologyLength_eq_of_saturated s]
  generalize K.homology j = F, (coneComplex x K).homology j = Hx, (coneComplex y K).homology j = Hy at p hp u δ hu ix kill onto ⊢
  have comm {H} (p : F.twist a ⟶ H) q m : p.app w.g (F.act (0 + a) _ q m) = H.act 0 _ q (p.app 0 m) := congr($(p.comm 0 w.g q) m)
  let Q := (F.act (0 + a) (w.g + a) q).hom.range
  refine (moduleLength_le_of_ker_le_range (f := (F.act 0 (0 + a) x.x).hom) (g := Q.mkQ ∘ₗ (F.act _ _ w.x).hom) fun m z => (hp 0 m).1 ?_).trans (add_le_add le_rfl ?_)
  · obtain ⟨m', e⟩ := (Submodule.Quotient.mk_eq_zero Q).1 z
    exact ((ConcreteCategory.isIso_iff_bijective _).1 (ix 0 _ (add_zero _))).1 (by rw [← comm, map_zero, ← kill (p.app 0 m'), ← comm]; exact congrArg _ e.symm)
  refine (moduleLength_le_of_ker_le_range (f := Q.mkQ ∘ₗ (F.act w.g _ y.x).hom) (g := Q.mapQ _ _ (Q.le_comap_map (u.app w.g).hom)) ?_).trans (add_le_add le_rfl ?_)
  · rw [Submodule.ker_mapQ, Submodule.comap_map_eq, Submodule.map_sup, Q.mkQ_map_self, bot_sup_eq, LinearMap.range_comp]
    exact Submodule.map_mono fun m => ((hu _).1 m).1
  refine (moduleLength_le_of_surjective ((u.app 0).hom.range.mapQ _ (Hy.act 0 w.g q).hom ?_) ?_).trans (moduleLength_quotient_le_of_ker (δ.app 0).hom fun m => ((hu 0).2 m).1)
  · rintro _ ⟨m, rfl⟩; exact ⟨_, ⟨m, rfl⟩, comm ..⟩
  · rintro ⟨e⟩; obtain ⟨e, rfl⟩ := onto e; exact ⟨Submodule.Quotient.mk e, rfl⟩

theorem Divides.exists_isExt_hl_periodic (d : Divides 𝔸 Z a b) (s : ∀ a, 𝔸.Saturated K a) (h : ∀ z ∈ Z, IsNullHomotopicForm z K) :
    ∃ F, IsExt ((𝔸.Q R).obj K) ((𝔸.twist R a).obj ((𝔸.Q R).obj K)) F ∧ ∀ c, F.hl (c + b) = F.hl c := by
  obtain ⟨x, -, w, -, rfl, -, rfl, -, n, -⟩ := d
  refine ⟨_, isExt_coneComplex 𝔸 x K, fun c => funext fun j => ?_⟩
  simp only [homologyLength_eq_of_saturated (saturated_cone s)]
  exact (objectLength_congr (@asIso _ _ _ _ _ (inverts_homology (saturated_cone s) (annihilates_insert_coneComplex h) n j c _ (add_comm ..)))).symm

theorem abs_chi_sub_le {E : 𝔸.Large R} (f : isFin _ E) {c : ℤ → ℝ≥0∞} (p : ∀ j, E.hl a j ≤ E.hl b j + c j) (q : ∀ j, E.hl b j ≤ E.hl a j + c j) :
    .ofReal |E.chi a - E.chi b| ≤ ∑' j, c j := by
  obtain ⟨⟨m, u⟩, n, v⟩ := And.intro (exists_degrees f a) (exists_degrees f b)
  have e a (h : ∀ j : ℤ, m + n < |j| → E.hl a j = 0) : E.chi a = ∑ j ∈ Finset.Icc (-(m + n) : ℤ) (m + n), (-1) ^ j * (E.hl a j).toReal :=
    finsum_eq_sum_of_support_subset _ (support_subset_iff'.2 fun j l => by simp [h j (not_le.1 (mt (Finset.mem_Icc.2 ∘ abs_le.1) l))])
  grw [e a fun j _ => u j (by omega), e b fun j _ => v j (by omega), ← Finset.sum_sub_distrib, Finset.abs_sum_le_sum_abs,
    ENNReal.ofReal_sum_of_nonneg fun _ _ => abs_nonneg _]
  refine (Finset.sum_le_sum fun j _ => ?_).trans (ENNReal.sum_le_tsum _)
  rw [← mul_sub, abs_mul, abs_neg_one_zpow, one_mul, abs_eq_max_neg, neg_sub]
  simp [ENNReal.ofReal_sub, cohomologyLength_ne_top₂ f, add_comm (c j), p, q]

theorem IsClass.curve {P : G → ℝ} (h : IsClass 𝔸 Z P) (L : List G) (e : G) : ∃ C, ∀ g : List (Form 𝒜), g.map (·.g) = L →
    (∀ a b, Divides 𝔸 {y | y ∈ g} a b → Periodic (fwdDiff a (L.foldr fwdDiff P)) b) ∧ ∀ a b, Divides 𝔸 {y | y ∈ g} a (b + e) → Divides 𝔸 {y | y ∈ g} e b →
      Divides 𝔸 {y | y ∈ g} b (a + e) → Divides 𝔸 {y | y ∈ g} e a → |L.foldr fwdDiff P a - L.foldr fwdDiff P b| ≤ C := by
  obtain ⟨R, _, _, _, E, fin, -, rfl⟩ := h
  obtain ⟨K, s, ⟨i⟩⟩ := E.exists_saturated
  have chi {E F : 𝔸.Large R} {a} (t : IsExt E ((𝔸.twist R a).obj E) F) (f : isFin _ E) : F.chi = fwdDiff a E.chi := funext fun c =>
    eq_sub_of_add_eq' ((chi_add t f (t.fin₃ f (KeepsFin.fin f)) c).symm.trans (chi_twist c))
  have key (g : List (Form 𝒜)) : (∀ a, 𝔸.Saturated (g.foldr coneComplex K) a) ∧ (∀ z ∈ g, IsNullHomotopicForm z (g.foldr coneComplex K)) ∧ isFin _ ((𝔸.Q R).obj (g.foldr coneComplex K)) ∧
      ((𝔸.Q R).obj (g.foldr coneComplex K)).chi = (g.map (·.g)).foldr fwdDiff E.chi := by
    induction g with
    | nil => exact ⟨s, nofun, fin.of_iso i, chi_congr i.symm⟩
    | cons y g ih =>
      obtain ⟨s, d, f, e⟩ := ih
      have t := isExt_coneComplex 𝔸 y (g.foldr coneComplex K)
      exact ⟨saturated_cone s, List.forall_mem_cons.2 ⟨annihilates_coneComplex, fun z m => (d z m).cone⟩, t.fin₃ f (KeepsFin.fin f), (chi t f).trans (congrArg _ e)⟩
  have shift (f : ℤ → ℝ≥0∞) : ∑' j, f (j + 1) = ∑' j, f j := (Equiv.addRight 1).tsum_eq f
  have bound (a) : ∃ C : NNReal, ∀ g : List (Form 𝒜), g.map (·.g) = L → ∑' j, ((𝔸.Q R).obj (g.foldr coneComplex K)).hl a j ≤ C := by
    induction L generalizing a with
    | nil => exact ⟨(∑' j, ((𝔸.Q R).obj K).hl a j).toNNReal, fun | [], _ => (ENNReal.coe_toNNReal (tsum_le_finiteSupportSum.trans_lt (esum_cohomologyLength_lt_top (fin.of_iso i) a)).ne).ge⟩
    | cons b L ih =>
      obtain ⟨⟨C, p⟩, D, q⟩ := And.intro (ih (a + b)) (ih a)
      refine ⟨C + D, fun g e => ?_⟩
      obtain ⟨y, g, rfl, rfl, l⟩ := List.map_eq_cons_iff.1 e
      refine (ENNReal.tsum_le_tsum (homologyLength_cone_le a)).trans ?_
      grw [ENNReal.tsum_add, shift, p g l, q g l, ENNReal.coe_add]
  obtain ⟨⟨C, p⟩, D, q⟩ := And.intro (bound e) (bound 0)
  refine ⟨(C + (D + 2 * D) : NNReal), fun g l => ?_⟩
  obtain ⟨s, d, f, k⟩ := key g
  rw [← l, ← k]
  replace p := p g l; replace q := q g l
  generalize g.foldr coneComplex K = K at s d f p q
  refine ⟨fun a b h c => ?_, fun a b h₁ h₂ h₃ h₄ => ?_⟩
  · obtain ⟨F, t, e⟩ := h.exists_isExt_hl_periodic s d
    rw [← chi t f, Large.chi, e]; rfl
  have le {a b} (h : Divides 𝔸 {y | y ∈ g} a (b + e)) (k : Divides 𝔸 {y | y ∈ g} e b) j : ((𝔸.Q R).obj K).hl a j ≤ ((𝔸.Q R).obj K).hl b j +
      (((𝔸.Q R).obj K).hl e j + (((𝔸.Q R).obj K).hl 0 j + 2 * ((𝔸.Q R).obj K).hl 0 (j + 1))) := by
    obtain ⟨F, t, w⟩ := k.exists_isExt_hl_periodic s d
    grw [h.homologyLength_le_add s d, ← cohomologyLength_twist₂, cohomologyLength_le_add t, show F.hl b = _ by simpa using w 0, cohomologyLength_le_add t.rot, cohomologyLength_twist₂, cohomologyLength_shift₂, zero_add]
    exact le_of_eq (by ring)
  refine ENNReal.ofReal_le_coe.1 ((abs_chi_sub_le f (le h₁ h₂) (le h₃ h₄)).trans ?_)
  grw [ENNReal.tsum_add, ENNReal.tsum_add, ENNReal.tsum_mul_left, shift, p, q]; simp

end Grand.GradedComplexes
