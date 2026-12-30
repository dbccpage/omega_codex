import Gln.ArtinConjecture.AllFields.GammaSpaces.Duality.Quotients
import Gln.ArtinConjecture.AllFields.BaseChange.LefschetzCongruence.HomologyTheories.Defs
open CategoryTheory Limits Opposite MonoidalCategory CartesianMonoidalCategory
noncomputable section
namespace ArtinAllFields.GammaSpaceModel.Dual.LayeredBorel
variable {G : Type} [Group G] {P X : Action GSp G} {m n : SimplexCategoryᵒᵖ} {K L : FinPt}

variable (X) in
def bisimplicialBorel : SimplicialObject GSp where
  obj m := cst.obj ((Functor.const _).obj ((nerve (SingleObj G)).obj m)) ⊗ X.V
  map {m _} θ := mkHom _ _ (fun {n K} (x : (nerve (SingleObj G)).obj m × GammaElement X.V n K) => ((nerve (SingleObj G)).map θ x.1, edgeFromZero x.1 (θ.unop.toOrderHom 0) • x.2))
    (fun η x => Prod.ext rfl (simplicialOp_smul η _ x.2).symm) fun u x => Prod.ext rfl (gm_smul u _ x.2).symm
  map_id m := ap_ext fun n K (x : (nerve (SingleObj G)).obj m × GammaElement X.V n K) => Prod.ext rfl (show edgeFromZero x.1 0 • x.2 = x.2 by simp)
  map_comp {m _ _} θ η := ap_ext fun n K (x : (nerve (SingleObj G)).obj m × GammaElement X.V n K) =>
    Prod.ext rfl ((congrArg (· • x.2) (edgeFromZero_map_mul θ x.1 (η.unop.toOrderHom 0)).symm).trans (mul_smul _ _ _))

theorem isEqv_borelMap (Λ : Type) [CommRing Λ] (f : P ⟶ X) (h : IsEqv Λ f.hom) : IsEqv Λ (borelMap f) := by
  let F : bisimplicialBorel P ⟶ bisimplicialBorel X := { app _ := _ ◁ f.hom, naturality _ _ _ := ap_ext fun _ _ x => Prod.ext rfl (ap_smul f _ x.2) }
  let e (X : Action GSp G) : (diagonal _).obj (bisimplicialBorel X) ⟶ borel₂ X := mkHom _ _ (fun x => x) (fun θ x => Prod.ext rfl (simplicialOp_smul θ _ x.2)) fun _ _ => rfl
  have he X : IsIso (e X) := Inj.isIso (fun _ _ _ _ h => h) fun _ _ x => ⟨x, rfl⟩
  have := isEqv_diagonal Λ F fun _ => h.cst_tensor Λ _
  have w : borelMap f = inv (e P) ≫ (diagonal _).map F ≫ e X := (IsIso.eq_inv_comp _).2 rfl
  unfold IsEqv at this ⊢
  rw [w, Functor.map_comp, Functor.map_comp]; infer_instance

def vx (x : GammaElement (borel₂ X) n K) : Fin (n.unop.len + 1) → G := edgeFromZero x.1
def el (x : GammaElement (borel₂ X) n K) : GammaElement X.V n K := x.2

lemma borel_vx_fc (θ : m ⟶ n) (x : GammaElement (borel₂ X) m K) (i) : vx (fc θ x) i = vx x (θ.unop.toOrderHom i) * (vx x (θ.unop.toOrderHom 0))⁻¹ :=
  eq_mul_inv_of_mul_eq (edgeFromZero_map_mul θ x.1 i)
lemma borel_el_fc (θ : m ⟶ n) (x : GammaElement (borel₂ X) m K) : el (fc θ x) = vx x (θ.unop.toOrderHom 0) • fc θ (el x) := rfl
lemma borel_vx_gm (u : K ⟶ L) (x : GammaElement (borel₂ X) n K) : vx (gm u x) = vx x := rfl
lemma borel_el_gm (u : K ⟶ L) (x : GammaElement (borel₂ X) n K) : el (gm u x) = gm u (el x) := rfl
lemma borelVertex_zero (x : GammaElement (borel₂ X) n K) : vx x 0 = 1 := nerve_vertex_zero _

def nerveOfVertices (y : Fin (n.unop.len + 1) → G) : (nerve (SingleObj G)).obj n := SingleObj.differenceFunctor y
lemma vertex_nerveOfVertices (y : Fin (n.unop.len + 1) → G) (i) : edgeFromZero (nerveOfVertices y) i = y i * (y 0)⁻¹ := rfl

lemma nerveOfVertices_vertex (σ : (nerve (SingleObj G)).obj n) : nerveOfVertices (edgeFromZero σ) = σ :=
  CategoryTheory.Functor.hext (fun _ => rfl) fun i j f => heq_of_eq
    (mul_inv_eq_of_eq_mul (a := edgeFromZero σ j) (b := edgeFromZero σ i) (CategoryTheory.Functor.map_comp σ (homOfLE (Fin.zero_le i)) f))

lemma borel_ext {x y : GammaElement (borel₂ X) n K} (h : ∀ i, vx x i = vx y i) (e : el x = el y) : x = y :=
  Prod.ext ((nerveOfVertices_vertex _).symm.trans ((congrArg nerveOfVertices (funext h)).trans (nerveOfVertices_vertex _))) e

def tw (c : Fin (n.unop.len + 1) → G) (x : GammaElement (borel₂ X) n K) : GammaElement (borel₂ X) n K := (nerveOfVertices fun i => c i * vx x i, c 0 • el x)
lemma borel_vx_tw (c) (x : GammaElement (borel₂ X) n K) (i) : vx (tw c x) i = c i * vx x i * (c 0)⁻¹ := (vertex_nerveOfVertices _ i).trans (by rw [borelVertex_zero, mul_one])
lemma borel_el_tw (c) (x : GammaElement (borel₂ X) n K) : el (tw c x) = c 0 • el x := rfl

lemma borel_fc_tw (θ : m ⟶ n) (c) (x : GammaElement (borel₂ X) m K) : fc θ (tw c x) = tw (fun i => c (θ.unop.toOrderHom i)) (fc θ x) :=
  borel_ext (fun i => by simp only [borel_vx_fc, borel_vx_tw]; group) (by simp [borel_el_fc, borel_el_tw, borel_vx_tw, mul_smul])

variable (π : G →* G)

def Low {k : ℕ} (d : ℕ) (y : Fin k → G) : Prop := ∃ r : Fin k → ℕ, Monotone r ∧ (∀ i, r i ≤ d) ∧ ∀ i j, r i = r j → π (y i) = π (y j)

variable {π}
lemma Low.mono {k d d' : ℕ} {y : Fin k → G} (h : Low π d y) (e : d ≤ d') : Low π d' y := h.imp fun _ h => ⟨h.1, fun i => (h.2.1 i).trans e, h.2.2⟩

lemma Low.face {d : ℕ} (θ : m ⟶ n) {x : GammaElement (borel₂ X) m K} : Low π d (vx x) → Low π d (vx (fc θ x)) := fun ⟨r, a, b, c⟩ =>
  ⟨_, a.comp θ.unop.toOrderHom.monotone, fun _ => b _, fun i j h => by simp [borel_vx_fc, c _ _ h]⟩

lemma Low.mem {d : ℕ} {σ : (nerve (SingleObj G)).obj n} (h : Low π d (edgeFromZero σ)) : σ ∈ (((Tr.B G).skeleton (d + 1)).preimage (Tr.ClassifyingSpaceMap π)).obj n := by
  obtain ⟨r, a, b, c⟩ := h
  obtain ⟨y, hy⟩ := (Function.factorsThrough_iff (f := r) fun i => π (edgeFromZero σ i)).1 fun i j => c i j
  let θ : n.unop ⟶ .mk d := SimplexCategory.Hom.mk ⟨fun i => ⟨r i, Nat.lt_succ_of_le (b i)⟩, a⟩
  have e : (Tr.B G).map θ.op (nerveOfVertices (n := op (.mk d)) fun i => y i) = (Tr.ClassifyingSpaceMap π).app n σ :=
    (congrArg nerveOfVertices hy.symm).trans (nerveOfVertices_vertex ((Tr.ClassifyingSpaceMap π).app n σ))
  exact Set.mem_of_eq_of_mem (s := ((Tr.B G).skeleton (d + 1)).obj n) e.symm
    (((Tr.B G).skeleton (d + 1)).map θ.op ((Tr.B G).mem_skeleton _ d.lt_succ_self))

variable (π) in
def U (a : P ⟶ X) (d : ℕ) : Part (borel₂ X) where
  mem x := (∃ y, ap (borelMap a) y = x) ∨ Low π d (vx x)
  face_mem₂ θ _ := Or.imp (fun ⟨y, h⟩ => ⟨fc θ y, by simp [h]⟩) (Low.face θ)
  gm_mem u _ := Or.imp_left fun ⟨y, h⟩ => ⟨gm u y, by simp [h]⟩

variable {a : P ⟶ X} (ha : Layered π a)

lemma U_le {d d' : ℕ} (e : d ≤ d') (n K) (x : GammaElement (borel₂ X) n K) : (U π a d).mem x → (U π a d').mem (ap (𝟙 _) x) := Or.imp_right (Low.mono · e)

def Z (k : ℕ) : Part (borel₂ X) where
  mem x := ha.rk (el x) ≤ k
  face_mem₂ θ _ h := by rw [borel_el_fc, ha.rk_smul]; exact (ha.rank_face_le θ _).trans h
  gm_mem u _ h := by rwa [borel_el_gm, ha.rk_gm]

variable {p : ℕ} [Fact p.Prime] (S : StableTheory p) (j : ℤ)

lemma layer (k d : ℕ) (h) (x) :
    (S.H j).map (Part.map (B := (U π a d).comap (Z ha (k + 1)).ι) (B' := (Z ha k).sup (U π a (d + 1))) (Z ha (k + 1)).ι h) x = 0 := by
  obtain ⟨t, ht⟩ : ∃ t : G → G, ∀ g, π (t (π g)) = π g := ⟨Function.invFun π, fun g => Function.invFun_eq ⟨g, rfl⟩⟩
  let c {n K} (α : Fin (n.unop.len + 1) →o Fin 2) (x : GammaElement (borel₂ X) n K) i := if α i = 0 then 1 else (t (π (vx x i * ha.col (el x))))⁻¹
  have hc {n K} α (x : GammaElement (borel₂ X) n K) i : π (vx (tw (c α x) x) i) = (if α i = 0 then π (vx x i) else (π (ha.col (el x)))⁻¹) * π (c α x 0)⁻¹ := by
    rw [borel_vx_tw, map_mul, mul_left_inj, map_mul]
    simp only [c]
    split_ifs
    · simp
    · rw [map_inv, ht]; simp
  have hz {n K} c (x : GammaElement (borel₂ X) n K) (h : ha.rk (el x) ≤ k) : ((Z ha k).sup (U π a (d + 1))).mem (tw c x) := .inl ((ha.rk_smul _ _).trans_le h)
  refine null S j _ h (fun α x => tw (c α (ap (Part.ι _) x)) (ap (Part.ι _) x)) (fun n K α x => ?_) (fun m n K θ α x => ?_) (fun n K L u α x => ?_)
    (fun n K x => borel_ext (by simp [borel_vx_tw, c]) (by simp [borel_el_tw, c]))
    (fun n K x => .inr (.inr ⟨fun _ => 0, monotone_const, by simp, fun _ _ _ => by rw [hc, hc]; rfl⟩)) x
  · rintro (⟨y, e⟩ | ⟨r, r1, r2, r3⟩)
    · exact hz _ _ (e ▸ (ha.rk_ap (el y)).trans_le k.zero_le)
    · refine .inr (.inr ⟨fun i => if α i = 0 then r i else d + 1, fun i j e => ?_, fun i => ?_, fun i j => ?_⟩)
      · have := α.monotone e; have := r1 e; have := r2 i
        dsimp only; split_ifs <;> omega
      · have := r2 i
        dsimp only; split_ifs <;> omega
      · have := r2 i; have := r2 j
        rw [hc, hc, mul_left_inj]
        dsimp only; split_ifs
        exacts [r3 i j, by omega, by omega, fun _ => rfl]
  · have hx : ha.rk (el (ap (Z ha (k + 1)).ι x)) ≤ k + 1 := Part.mem_ι _ x
    rw [app_simplicialOp (Part.ι _), borel_fc_tw, Part.π_eq_π]
    generalize ap (Z ha (k + 1)).ι x = x at hx ⊢
    by_cases e : ha.rk (el (fc θ x)) ≤ k
    · exact .inr ⟨hz _ _ e, hz _ _ e⟩
    rw [borel_el_fc, ha.rk_smul] at e
    have := ha.rank_face_le θ (el x)
    have e i : π (vx (fc θ x) i * ha.col (el (fc θ x))) = π (vx x (θ.unop.toOrderHom i) * ha.col (el x)) := by
      rw [map_mul, borel_el_fc, ha.col_smul _ _ (by omega), ha.colour_face _ _ (by omega) (by omega), borel_vx_fc]; simp [mul_assoc]
    exact .inl (by simp only [c, e]; rfl)
  · exact borel_ext (fun _ => by simp only [borel_vx_tw, c, ap_gm, borel_vx_gm, borel_el_gm, ha.col_gm]) (by simp only [borel_el_tw, c, ap_gm, borel_vx_gm, borel_el_gm, ha.col_gm, gm_smul])

lemma layers (k d d' : ℕ) (e : d + k ≤ d') (x) :
    (S.H j).map ((Z ha k).incl (U π a d) ≫ Part.map (𝟙 _) (U_le (show d ≤ d' by omega))) x = 0 := by
  induction k generalizing d with
  | zero =>
    refine (congrArg _ ((S.acyclic j (acyclic_of_forall_nul_eq _ fun n K z => Part.inj_incl _ _ n K ?_)).elim x 0)).trans (map_zero _)
    obtain rfl | ⟨z, rfl⟩ := Part.cases _ z
    · rfl
    rw [ap_nul_comm, Part.incl, Part.map_π]
    obtain h | ⟨y, h⟩ := ha.rk_zero (el (ap (Part.ι _) z)) (Nat.le_zero.1 (Part.mem_ι _ z))
    · rw [← ap_nul_comm]; exact congrArg _ (borel_ext (fun _ => rfl) h)
    · rw [((U π a d).π_eq_base (ap (Part.ι _) z)).2 (.inl ⟨(z.1.1, y), Prod.ext rfl h⟩)]; rfl
  | succ k ih =>
    have hle n K (x : GammaElement _ n K) (h : ((U π a d).comap (Z ha (k + 1)).ι).mem x) : ((Z ha k).sup (U π a (d + 1))).mem (ap (Z ha (k + 1)).ι x) :=
      .inr (U_le d.le_succ n K _ h)
    obtain ⟨y, hy⟩ := exact S j (Part.inj_incl _ _).mono (Part.isPushout_incl (Z ha k) (U π a (d + 1)))
      ((S.H j).map (Part.incl _ _ ≫ Part.map (𝟙 _) (U_le (Nat.le_add_right d 1))) x) (by
        rw [map_map, ← layer ha S j k d hle x]
        exact congrArg ((S.H j).map · x) ((Part.isPushout _).hom_ext (by simp [Part.incl]) (by simp [Part.incl])))
    rw [← ih (d + 1) (by omega) y, ← map_map _ _ _ _ y, hy, map_map]
    exact congrArg ((S.H j).map · x) ((Part.isPushout _).hom_ext (by simp [Part.incl]) (by simp [Part.incl]))

lemma vanish (d d' : ℕ) (e : d + ha.top ≤ d') (x) : (S.H j).map (Part.map (𝟙 _) (U_le (π := π) (a := a) (show d ≤ d' by omega))) x = 0 := by
  obtain ⟨g, hg⟩ := (Z ha ha.top).exists_lift (𝟙 _) fun _ _ _ => ha.rk_le _
  rw [← layers ha S j _ d d' e ((S.H j).map (Part.map g fun n K x h => by rwa [Part.mem_comap, ← ap_comp, hg]) x), map_map]
  exact congrArg ((S.H j).map · x) ((Part.isPushout _).hom_ext (by simp [Part.incl, reassoc_of% hg]) (by simp [Part.incl]))

lemma exists_U (x) : ∃ y, (S.H j).map (U π a ha.top).ι y = x := exact S j inferInstance (Part.isPushout _) x <| by
  rw [← vanish ha S j 0 ha.top (by omega) ((S.H j).map (Part.π _) x), map_map, Part.π_map, Category.id_comp]

lemma ker_U (d : ℕ) (g : (U π a d).sub ⟶ (U π a (d + ha.top)).sub) (hg : g ≫ Part.ι _ = Part.ι _) (x) (h : (S.H j).map (Part.ι _) x = 0) :
    (S.H j).map g x = 0 := by
  obtain ⟨w, rfl⟩ := (S.exact₁ (Part.isPushout _) j x).1 ⟨h, unit_zero S j _⟩
  have := ConcreteCategory.congr_hom (S.δ_natural (U π a d).isPushout (U π a (d + ha.top)).isPushout g (𝟙 _) (𝟙 _)
    (Part.map (𝟙 _) (U_le (Nat.le_add_right _ _))) (by simp [hg]) (by simp) (by simp) (by simp) j) w
  rwa [ModuleCat.comp_apply, ModuleCat.comp_apply, vanish ha S _ d _ le_rfl, map_zero] at this

include ha in
lemma exists_ext {Q : GSp} (d : ℕ) (f : borel₂ P ⟶ Q) (o : 𝟙_ GSp ⟶ Q) (h : ∀ n K (y : GammaElement (borel₂ P) n K), Low π d (vx y) → ap f y = ap o star) :
    ∃ φ : (U π a d).sub ⟶ Q, ∀ n K (x : GammaElement _ n K), (∀ y, ap (borelMap a) y = ap (Part.ι _) x → ap φ x = ap f y) ∧
      (Low π d (vx (ap (Part.ι _) x)) → ap φ x = ap o star) := by
  have inj : Inj (borelMap a) := fun n K _ _ h => Prod.ext (congrArg Prod.fst h :) (ha.inj n K (congrArg el h))
  let F {n K} : GammaElement (borel₂ X) n K → GammaElement Q n K := Function.extend (ap (borelMap a)) (ap f) fun _ => ap o star
  have h1 {n K} (y : GammaElement _ n K) : F (ap (borelMap a) y) = ap f y := (inj n K).extend_apply _ _ _
  have h2 {n K} (x : GammaElement _ n K) (hx : Low π d (vx x)) : F x = ap o star := by
    by_cases e : ∃ y, ap (borelMap a) y = x
    · obtain ⟨y, rfl⟩ := e
      exact (h1 y).trans (h n K y hx)
    · exact Function.extend_apply' _ _ _ e
  refine ⟨mkHom _ _ (fun x => F (ap (Part.ι _) x)) (fun θ x => ?_) fun u x => ?_, fun n K x => ⟨fun y e => (congrArg F e.symm).trans (h1 y), h2 _⟩⟩
  · obtain ⟨y, e⟩ | e := Part.mem_ι _ x
    · rw [app_simplicialOp, ← e, ← app_simplicialOp, h1, h1, app_simplicialOp]
    · rw [app_simplicialOp, h2 _ e, h2 _ (e.face θ), ← app_simplicialOp]; rfl
  · obtain ⟨y, e⟩ | e := Part.mem_ι _ x
    · rw [ap_gm, ← e, ← ap_gm, h1, h1, ap_gm]
    · rw [ap_gm, h2 _ e, h2 (gm u (ap (Part.ι _) x)) e, ← ap_gm]; rfl

theorem agree {P' X' : Action GSp G} {a' : P' ⟶ X'} (ha' : Layered π a') (u : P ⟶ P') (v : X ⟶ X') (w : a ≫ v = u ≫ a') {Q : GSp} (o : 𝟙_ GSp ⟶ Q)
    (f : borel₂ X ⟶ Q) (f' : borel₂ P' ⟶ Q) (w' : borelMap a ≫ f = borelMap u ≫ f')
    (h : ∀ n K (y : GammaElement _ n K), Low π (ha.top + ha'.top) (vx y) → ap f y = ap o star)
    (h' : ∀ n K (y : GammaElement _ n K), Low π (ha.top + ha'.top) (vx y) → ap f' y = ap o star) (x y)
    (e : (S.H j).map (borelMap v) x = (S.H j).map (borelMap a') y) : (S.H j).map f x = (S.H j).map f' y := by
  have w {n K} (y : GammaElement _ n K) : ap (borelMap v) (ap (borelMap a) y) = ap (borelMap a') (ap (borelMap u) y) := ap_congr (congrArg borelMap w) y
  obtain ⟨x, rfl⟩ := exists_U ha S j x
  obtain ⟨φ, hφ⟩ := exists_ext ha' _ f' o h'
  obtain ⟨v₁, hv⟩ := (U π a' ha.top).exists_lift ((U π a ha.top).ι ≫ borelMap v) fun n K x =>
    (Part.mem_ι _ x).imp_left fun ⟨y, h⟩ => ⟨_, (w y).symm.trans (congrArg _ h)⟩
  obtain ⟨a₁, h₁⟩ := (U π a' ha.top).exists_lift (borelMap a') fun n K y => .inl ⟨y, rfl⟩
  obtain ⟨g, hg⟩ := (U π a' (ha.top + ha'.top)).exists_lift (U π a' ha.top).ι fun n K x => U_le (Nat.le_add_right _ _) n K _ (Part.mem_ι _ x)
  have := ker_U ha' S j _ g hg ((S.H j).map v₁ x - (S.H j).map a₁ y) (by rw [map_sub, map_map, map_map, hv, h₁, ← e, map_map, sub_self])
  rw [map_sub, sub_eq_zero] at this
  have e1 : a₁ ≫ g ≫ φ = f' := ap_ext fun n K y => (hφ n K (ap g (ap a₁ y))).1 y (by rw [← h₁, ← hg]; rfl)
  have e2 : v₁ ≫ g ≫ φ = Part.ι _ ≫ f := ap_ext fun n K x => by
    have s : ap (Part.ι _) (ap g (ap v₁ x)) = ap (borelMap v) (ap (Part.ι _) x) := (ap_congr hg _).trans (ap_congr hv x)
    simp only [ap_comp]
    obtain ⟨y, e⟩ | e := Part.mem_ι _ x
    · rw [(hφ n K _).1 (ap (borelMap u) y) (by rw [s, ← e, w]), ← e]; exact ap_congr w'.symm y
    · have e := e.mono (Nat.le_add_right _ ha'.top)
      rw [(hφ n K _).2 (by rw [s]; exact e), h n K _ e]
  rw [map_map, ← e1, ← e2]
  simp only [← map_map, this]

end ArtinAllFields.GammaSpaceModel.Dual.LayeredBorel
