import Gln.ArtinConjecture.AllFields.GammaSpaces.StableHomology.Properties
open CategoryTheory Limits Opposite AlgebraicTopology MonoidalCategory HomologicalComplex
noncomputable section
namespace ArtinAllFields.GammaSpaceModel.Moore
variable {R : Type} [CommRing R]

section complex
variable (K : ChainComplex (ModuleCat.{0} R) ℕ)

lemma iCycles_inj (i : ℕ) : Function.Injective (K.iCycles i) := (ModuleCat.mono_iff_injective _).1 inferInstance
lemma homologyπ_surj (i : ℕ) : Function.Surjective (K.homologyπ i) := (ModuleCat.epi_iff_surjective _).1 inferInstance
lemma d_iCycles (i j : ℕ) (z) : K.d i j (K.iCycles i z) = 0 := ConcreteCategory.congr_hom (K.iCycles_d i j) z

lemma exists_cycles {i : ℕ} (x : K.X i) (h : ∀ j, j + 1 = i → K.d i j x = 0) : ∃ z, K.iCycles i z = x := by
  refine (ShortComplex.moduleCat_exact_iff (.mk _ _ (K.iCycles_d i _))).1 (ShortComplex.exact_of_f_is_kernel _ (K.cyclesIsKernel i _ rfl)) x ?_
  by_cases e : (ComplexShape.down ℕ).next i + 1 = i
  · exact h _ e
  · exact ConcreteCategory.congr_hom (K.shape _ _ e) x

lemma homologyπ_eq_zero {i : ℕ} (z) : K.homologyπ i z = 0 ↔ ∃ y, K.d (i + 1) i y = K.iCycles i z := by
  refine ((ShortComplex.ShortExact.moduleCat_exact_iff_function_exact (.mk _ _ (K.toCycles_comp_homologyπ (i + 1) i))).1
    (ShortComplex.exact_of_g_is_cokernel _ (K.homologyIsCokernel (i + 1) i (by simp))) z).trans (exists_congr fun y => ?_)
  rw [← K.toCycles_i]; exact (iCycles_inj K i).eq_iff.symm

variable {K}
lemma map_homologyπ {L} (f : K ⟶ L) {i : ℕ} (z) : homologyMap f i (K.homologyπ i z) = L.homologyπ i (cyclesMap f i z) :=
  ConcreteCategory.congr_hom (homologyπ_naturality f i) z
lemma iCycles_map {L} (f : K ⟶ L) {i : ℕ} (z) : L.iCycles i (cyclesMap f i z) = f.f i (K.iCycles i z) :=
  ConcreteCategory.congr_hom (cyclesMap_i f i) z

lemma bijective_iff_total {J : Type} {L : J → ChainComplex (ModuleCat.{0} R) ℕ} (π : ∀ j, K ⟶ L j) :
    (∀ i, Function.Bijective fun x j => homologyMap (π j) i x) ↔
    (∀ x : ∀ n, K.X n, (∀ n, K.d (n + 1) n (x _) = 0) → (∀ j n, ∃ y, (L j).d (n + 1) n y = (π j).f n (x n)) → ∀ n, ∃ y, K.d (n + 1) n y = x n) ∧
    ∀ y : ∀ j n, (L j).X n, (∀ j n, (L j).d (n + 1) n (y j _) = 0) → ∃ x : ∀ n, K.X n, (∀ n, K.d (n + 1) n (x _) = 0) ∧
      ∀ j n, ∃ z, (L j).d (n + 1) n z = y j n - (π j).f n (x n) := by
  have inj i : (Function.Injective fun x j => homologyMap (π j) i x) ↔ _ := injective_iff_map_eq_zero (LinearMap.pi fun j => (homologyMap (π j) i).hom)
  have eq j i x y : homologyMap (π j) i (K.homologyπ i x) = (L j).homologyπ i y ↔
      ∃ z, (L j).d (i + 1) i z = (L j).iCycles i y - (π j).f i (K.iCycles i x) := by
    rw [eq_comm, ← sub_eq_zero, map_homologyπ, ← map_sub, homologyπ_eq_zero, map_sub, iCycles_map]
  refine forall_and.trans (and_congr ((forall_congr' fun i => (inj i).trans (homologyπ_surj K i).forall).trans ?_) ⟨?_, ?_⟩)
  · simp only [funext_iff, LinearMap.pi_apply, Pi.zero_apply, map_homologyπ, homologyπ_eq_zero, iCycles_map]
    refine ⟨fun h x hx hy n => ?_, fun h i z hz => ?_⟩
    · obtain ⟨z, hz⟩ := exists_cycles K (x n) (by rintro j rfl; exact hx j)
      exact hz ▸ h n z fun j => hz ▸ hy j n
    · simpa using h (fun n => K.iCycles n (Pi.single (M := fun n => K.cycles n) i z n)) (fun n => d_iCycles _ _ _ _) (fun j n => by
        obtain rfl | e := eq_or_ne n i
        · simpa using hz j
        · exact ⟨0, by simp [e]⟩) i
  · intro h y hy
    choose z hz using fun j n => exists_cycles (L j) (y j n) (by rintro n rfl; exact hy j n)
    choose x hx using fun n => (h n).comp (homologyπ_surj K n) fun j => (L j).homologyπ n (z j n)
    exact ⟨fun n => K.iCycles n (x n), fun n => d_iCycles _ _ _ _, fun j n => hz j n ▸ (eq _ _ _ _).1 (congrFun (hx n) j)⟩
  · intro h i y
    choose z hz using fun j n => homologyπ_surj (L j) n (Pi.single (M := fun n => (L j).homology n) i (y j) n)
    obtain ⟨x, hx, e⟩ := h (fun j n => (L j).iCycles n (z j n)) fun _ _ => d_iCycles _ _ _ _
    obtain ⟨w, hw⟩ := exists_cycles K (x i) (by rintro j rfl; exact hx j)
    exact ⟨K.homologyπ i w, funext fun j => ((eq j i w _).2 (hw ▸ e j i)).trans (by simp [hz])⟩

variable (K) in
def totalDifferential : (∀ n, K.X n) →+ ∀ n, K.X n := .mk' (fun x n => K.d (n + 1) n (x _)) fun _ _ => funext fun _ => map_add _ _ _
def totMap {L} (f : K ⟶ L) : (∀ n, K.X n) →+ ∀ n, L.X n := .mk' (fun x n => f.f n (x _)) fun _ _ => funext fun _ => map_add _ _ _

lemma bijective_iff_totalDifferential {J : Type} {L : J → ChainComplex (ModuleCat.{0} R) ℕ} (π : ∀ j, K ⟶ L j) :
    (∀ i, Function.Bijective fun x j => homologyMap (π j) i x) ↔ ∀ x (y : ∀ j n, (L j).X n), totalDifferential K x = 0 →
      (∀ j, totMap (π j) x = totalDifferential _ (y j)) → ∃ x', totalDifferential K x' = x ∧ ∀ j, ∃ y', y j = totMap (π j) x' + totalDifferential _ y' := by
  have b (K : ChainComplex (ModuleCat.{0} R) ℕ) (x : ∀ n, K.X n) : (∀ n, ∃ y, K.d (n + 1) n y = x n) ↔ ∃ y, totalDifferential K y = x :=
    ⟨fun h => by choose y hy using h; exact ⟨fun n => Nat.casesOn (motive := fun n => K.X n) n 0 y, funext hy⟩, fun ⟨y, h⟩ n => ⟨_, congrFun h n⟩⟩
  have c j x : totalDifferential _ (totMap (π j) x) = totMap (π j) (totalDifferential _ x) := funext fun n => ConcreteCategory.congr_hom ((π j).comm _ _) _
  rw [bijective_iff_total]
  refine ⟨fun h x y hx hy => ?_, fun h => ⟨fun x hx hy => ?_, fun y hy => ?_⟩⟩
  · obtain ⟨x, rfl⟩ := (b _ _).1 (h.1 x (congrFun hx) fun j n => ⟨_, congrFun (hy j).symm n⟩)
    obtain ⟨z, hz, e⟩ := h.2 (fun j => y j - totMap (π j) x) fun j => congrFun (show totalDifferential _ (y j - totMap (π j) x) = 0 by simp [c, hy])
    refine ⟨x + z, by simp [show totalDifferential K z = 0 from funext hz], fun j => ?_⟩
    obtain ⟨w, hw⟩ := (b _ (y j - totMap (π j) x - totMap (π j) z)).1 (e j)
    exact ⟨w, by rw [hw, map_add]; abel⟩
  · choose y hy using fun j => (b _ _).1 (hy j)
    exact (b _ _).2 ((h x y (funext hx) fun j => (hy j).symm).imp fun _ => And.left)
  · obtain ⟨x, hx, e⟩ := h 0 y (map_zero _) fun j => (map_zero _).trans (funext (hy j)).symm
    exact ⟨x, congrFun hx, fun j => (b _ (y j - totMap (π j) x)).2 ((e j).imp fun _ h => eq_sub_of_add_eq' h.symm)⟩

lemma module_pushout {A B C E : ModuleCat.{0} R} {f : A ⟶ B} {g : A ⟶ C} {u : B ⟶ E} {v : C ⟶ E} (s : IsPushout f g u v) :
    (∀ x, ∃ b c, x = u b + v c) ∧ ∀ b c, u b = v c → ∃ a, f a = b ∧ g a = c := by
  refine ⟨fun x => ?_, fun b c h => ?_⟩
  · have := s.hom_ext (k := ModuleCat.ofHom (u.hom.range ⊔ v.hom.range).mkQ) (l := 0)
      (by ext b; simpa using Submodule.mem_sup_left (u.hom.mem_range_self b))
      (by ext b; simpa using Submodule.mem_sup_right (v.hom.mem_range_self b))
    obtain ⟨_, ⟨b, rfl⟩, _, ⟨c, rfl⟩, h⟩ := Submodule.mem_sup.1 ((Submodule.Quotient.mk_eq_zero _).1 (ConcreteCategory.congr_hom this x))
    exact ⟨b, c, h.symm⟩
  · let q := (f.hom.prod (-g.hom)).range.mkQ
    obtain ⟨w, h1, h2⟩ := s.exists_desc (ModuleCat.ofHom (q ∘ₗ .inl _ _ _)) (ModuleCat.ofHom (q ∘ₗ .inr _ _ _))
      (by ext a; exact (Submodule.Quotient.eq _).2 ⟨a, Prod.ext (sub_zero _).symm (zero_sub _).symm⟩)
    have : q (b, 0) = q (0, c) := (ConcreteCategory.congr_hom h1 b).symm.trans ((congrArg w h).trans (ConcreteCategory.congr_hom h2 c))
    simpa using (Submodule.Quotient.eq _).1 this
end complex

variable (R) in
def Tot (X : GSp) : Type := ∀ n, ((ch R).obj X).X n
variable {X Y Z : GSp}
instance : AddCommGroup (Tot R X) := Pi.addCommGroup
def td : Tot R X →+ Tot R X := totalDifferential ((ch R).obj X)
def tm (f : X ⟶ Y) : Tot R X →+ Tot R Y := totMap ((ch R).map f)
def rm (f o : X ⟶ Y) : Tot R X →+ Tot R Y := tm f - tm o

@[simp] lemma td_td_eq_zero (x : Tot R X) : td (td x) = 0 := funext fun n => ConcreteCategory.congr_hom (((ch R).obj X).d_comp_d _ (n + 1) n) (x (n + 2))
@[simp] lemma td_tm_comm (f : X ⟶ Y) (x : Tot R X) : td (tm f x) = tm f (td x) := funext fun n => ConcreteCategory.congr_hom (((ch R).map f).comm (n + 1) n) (x _)
lemma totalMap_totalMap (f : X ⟶ Y) (g : Y ⟶ Z) (x : Tot R X) : tm g (tm f x) = tm (f ≫ g) x := by unfold tm; rw [Functor.map_comp]; rfl
lemma reducedTotalMap_apply (f o : X ⟶ Y) (x : Tot R X) : rm f o x = tm f x - tm o x := rfl
@[simp] lemma td_rm_comm (f o : X ⟶ Y) (x : Tot R X) : td (rm f o x) = rm f o (td x) := by simp [reducedTotalMap_apply]
lemma totalMap_injective (f : X ⟶ Y) [Mono f] : Function.Injective (tm (R := R) f) := fun _ _ h => funext fun n => 
  (ModuleCat.mono_iff_injective (((stableSimplicialChains R).map f).app (op (.mk n)))).1 inferInstance (congrFun h n)

lemma bijective_iff_totalChains_lift {J : Type} {Y : J → GSp} (π : ∀ j, X ⟶ Y j) : (∀ i, Function.Bijective fun x j => (H R i).map (π j) x) ↔
    ∀ (x : Tot R X) (y : ∀ j, Tot R (Y j)), td x = 0 → (∀ j, tm (π j) x = td (y j)) → ∃ x', td x' = x ∧ ∀ j, ∃ y', y j = tm (π j) x' + td y' :=
  bijective_iff_totalDifferential fun j => (ch R).map (π j)

lemma isEqv_iff_bijective (f : X ⟶ Y) : IsEqv R f ↔ ∀ i, Function.Bijective ((H R i).map f) :=
  (quasiIso_iff _).trans (forall_congr' fun _ => (quasiIsoAt_iff_isIso_homologyMap _ _).trans (ConcreteCategory.isIso_iff_bijective _))

lemma isEqv_iff_totalChains_lift (f : X ⟶ Y) : IsEqv R f ↔ ∀ (x : Tot R X) y, td x = 0 → tm f x = td y → ∃ x', td x' = x ∧ ∃ y', y = tm f x' + td y' := by
  rw [isEqv_iff_bijective]
  refine ((forall_congr' fun i => ((Equiv.funUnique Unit _).symm.comp_bijective ((H R i).map f)).symm).trans (bijective_iff_totalChains_lift fun _ : Unit => f)).trans ?_
  simp only [Unique.forall_iff]
  exact ⟨fun h x y => h x fun _ => y, fun h x y => h x _⟩

lemma exists_boundary_of_acyclic (h : Acyclic R X) (x : Tot R X) (hx : td x = 0) : ∃ y, td y = x :=
  ((bijective_iff_totalChains_lift fun _ : Empty => 𝟙 X).1 (fun i => have := ModuleCat.subsingleton_of_isZero (h i)
    ⟨fun _ _ _ => this.elim _ _, fun _ => ⟨0, funext (·.elim)⟩⟩) x 0 hx (·.elim)).imp fun _ => And.left

lemma tot_pushout {A B C E : GSp} {f : A ⟶ B} {g : A ⟶ C} {u : B ⟶ E} {v : C ⟶ E} (s : IsPushout f g u v) :
    (∀ x : Tot R E, ∃ b c, x = tm u b + tm v c) ∧ ∀ (b : Tot R B) c, tm u b = tm v c → ∃ a, tm f a = b ∧ tm g a = c := by
  have h n := module_pushout ((s.map (stableSimplicialChains R)).map ((evaluation _ _).obj (op (.mk n))))
  refine ⟨fun x => ?_, fun b c e => ?_⟩
  · choose b c h using fun n => (h n).1 (x n)
    exact ⟨b, c, funext h⟩
  · choose a h h' using fun n => (h n).2 (b n) (c n) (congrFun e n)
    exact ⟨a, funext h, funext h'⟩

attribute [local irreducible] td tm rm

variable (R) in
def Tri (f : X ⟶ Y) (g o : Y ⟶ Z) : Prop :=
  ∀ (a : Tot R X) b c, td b = tm f a → rm g o b = td c → ∃ a' b' c', b = tm f a' + td b' ∧ c = rm g o b' + td c'

lemma isEqv_iff_tri {P Q : GSp} {f : X ⟶ Y} (t : Y ⟶ P) {l : Y ⟶ Q} {r : P ⟶ Q} (s : IsPushout f (f ≫ t) l r) (hP : Acyclic R P) (u : Q ⟶ Z) :
    IsEqv R u ↔ Tri R f (l ≫ u) (t ≫ r ≫ u) := by
  have h0 (b : Tot R Y) : rm (l ≫ u) (t ≫ r ≫ u) b = tm u (rm l (t ≫ r) b) := by simp [reducedTotalMap_apply, totalMap_totalMap]
  have h1 (x : Tot R Q) : ∃ b p, x = rm l (t ≫ r) b + tm r p := by
    obtain ⟨b, p, rfl⟩ := (tot_pushout s).1 x
    exact ⟨b, p + tm t b, by simp [reducedTotalMap_apply, totalMap_totalMap]⟩
  have h2 (b : Tot R Y) p (h : rm l (t ≫ r) b + tm r p = 0) : (∃ a, b = tm f a) ∧ p = 0 := by
    obtain ⟨a, rfl, e⟩ := (tot_pushout s).2 b (tm t b - p) (by rwa [map_sub, totalMap_totalMap, ← sub_eq_zero, ← sub_add, ← reducedTotalMap_apply])
    exact ⟨⟨a, rfl⟩, by simpa [totalMap_totalMap] using e.symm⟩
  simp only [isEqv_iff_totalChains_lift, Tri, h0]
  refine ⟨fun h a b c hb hc => ?_, fun h x c hx hc => ?_⟩
  · obtain ⟨x, hx, c', rfl⟩ := h _ c (by simp [hb, reducedTotalMap_apply, totalMap_totalMap, s.w]) hc
    obtain ⟨b', p, rfl⟩ := h1 x
    obtain ⟨⟨a', ha⟩, hp⟩ := h2 (td b' - b) (td p) (by simp [← hx])
    obtain ⟨p, rfl⟩ := exists_boundary_of_acyclic hP p hp
    exact ⟨-a', b', tm u (tm r p) + c', by simp [← ha], by simp [add_assoc]⟩
  · obtain ⟨b, p, rfl⟩ := h1 x
    obtain ⟨⟨a, ha⟩, hp⟩ := h2 (td b) (td p) (by simpa using hx)
    obtain ⟨p, rfl⟩ := exists_boundary_of_acyclic hP p hp
    obtain ⟨a', b', c', rfl, e⟩ := h a b (c - tm u (tm r p)) ha (by simp [← hc])
    have : rm l (t ≫ r) (tm f a') = 0 := by simp [reducedTotalMap_apply, totalMap_totalMap, s.w]
    exact ⟨rm l (t ≫ r) b' + tm r p, by simp [this], c', by rw [sub_eq_iff_eq_add.1 e, map_add]; abel⟩

lemma exists_rel {f : X ⟶ Y} [Mono f] (h : IsEqv R f) (a : Tot R X) (b) (e : td b = tm f a) : ∃ a' b', b = tm f a' + td b' :=
  ((isEqv_iff_totalChains_lift f).1 h a b (totalMap_injective f (by rw [← td_tm_comm, ← e, td_td_eq_zero, map_zero])) e.symm).imp fun _ => And.right

lemma tri_step {S : Type*} [Category* S] {F E C : S ⥤ GSp} (f : F ⟶ E) (_ : ∀ B, Mono (f.app B)) (g o : E ⟶ C) (hT : ∀ B, Tri R (f.app B) (g.app B) (o.app B))
    (hE : ∀ B, Acyclic R (E.obj B)) {B₀ B₁ B₂ B₃ B₄ : S} {i : B₀ ⟶ B₁} {j : B₀ ⟶ B₂} {u : B₁ ⟶ B₃} {v : B₂ ⟶ B₃} (k : B₃ ⟶ B₄)
    (sq : i ≫ u = j ≫ v) (s : IsPushout (F.map i) (F.map j) (F.map u) (F.map v)) (_ : Mono (F.map k)) (_ : Mono (F.map (v ≫ k)))
    (_ : Mono (E.map (v ≫ k))) (qF : IsEqv R (F.map (v ≫ k))) (qE : IsEqv R (E.map (v ≫ k))) (e z : C.obj B₁ ⟶ Z) (e' z' : E.obj B₄ ⟶ Z)
    (h1 : E.map (v ≫ k) ≫ e' = E.map (v ≫ k) ≫ z') (h2 : E.map (u ≫ k) ≫ e' = g.app _ ≫ e) (h3 : E.map (u ≫ k) ≫ z' = g.app _ ≫ z)
    (h4 : o.app _ ≫ e = o.app _ ≫ z) (h5 : ∀ B, f.app B ≫ g.app B = f.app B ≫ o.app B) (_ : Mono (C.map i)) (_ : Mono (F.map i))
    (h6 : C.map i ≫ e = C.map i ≫ z) (h : Tri R (C.map i) e z) : Tri R (F.map k) (f.app _ ≫ e') (f.app _ ≫ z') := by
  have nf {A B : S} (w : A ⟶ B) (x : Tot R _) : tm (f.app B) (tm (F.map w) x) = tm (E.map w) (tm (f.app A) x) := by simp [totalMap_totalMap]
  have ng (x : Tot R _) : rm (g.app _) (o.app _) (tm (E.map i) x) = tm (C.map i) (rm (g.app _) (o.app _) x) := by simp [reducedTotalMap_apply, totalMap_totalMap]
  have gf B (x : Tot R _) : rm (g.app B) (o.app B) (tm (f.app B) x) = 0 := by simp [reducedTotalMap_apply, totalMap_totalMap, h5]
  have ns (G : S ⥤ GSp) (x : Tot R _) : tm (G.map u) (tm (G.map i) x) = tm (G.map v) (tm (G.map j) x) := by simp only [totalMap_totalMap, ← G.map_comp, sq]
  have mk (G : S ⥤ GSp) {B} (w : B ⟶ B₃) (x : Tot R _) : tm (G.map (w ≫ k)) x = tm (G.map k) (tm (G.map w) x) := by simp [totalMap_totalMap]
  have e1 (x : Tot R _) : rm e' z' (tm (E.map k) (tm (E.map v) x)) = 0 := by rw [← mk]; simp only [reducedTotalMap_apply, totalMap_totalMap, h1, sub_self]
  have e2 (x : Tot R _) : rm e' z' (tm (E.map k) (tm (E.map u) x)) = rm e z (rm (g.app _) (o.app _) x) := by
    rw [← mk]; simp only [reducedTotalMap_apply, map_sub, totalMap_totalMap, h2, h3, h4]; abel
  have e3 (x : Tot R _) : rm (f.app _ ≫ e') (f.app _ ≫ z') x = rm e' z' (tm (f.app _) x) := by simp [reducedTotalMap_apply, totalMap_totalMap]
  have e4 (x : Tot R _) : rm e z (tm (C.map i) x) = 0 := by simp [reducedTotalMap_apply, totalMap_totalMap, h6]
  intro a b c hb hc
  simp only [e3] at hc ⊢
  have ha : td a = 0 := totalMap_injective (F.map k) (by rw [← td_tm_comm, ← hb, td_td_eq_zero, map_zero])
  obtain ⟨w, l, rfl⟩ := (tot_pushout s).1 a
  obtain ⟨t, hw, hl⟩ := (tot_pushout s).2 (td w) (-td l) (by simpa [eq_neg_iff_add_eq_zero] using ha)
  have ht : td t = 0 := totalMap_injective (F.map i) (by rw [← td_tm_comm, hw, td_td_eq_zero, map_zero])
  obtain ⟨r, hr⟩ := exists_boundary_of_acyclic (hE _) (tm (f.app _) t) (by simp [ht])
  obtain ⟨p, hp⟩ := exists_boundary_of_acyclic (hE _) (tm (f.app _) w - tm (E.map i) r) (by simp [← hw, hr, nf])
  obtain ⟨m, x, hx⟩ := exists_rel qE (tm (f.app _) l + tm (E.map j) r) (tm (f.app _) b - tm (E.map k) (tm (E.map u) p)) (by
    simp only [mk, map_add, map_sub, td_tm_comm, hb, hp, nf, ns]; abel)
  rw [mk, sub_eq_iff_eq_add] at hx
  have hg : td (rm (g.app _) (o.app _) p) = tm (C.map i) (-rm (g.app _) (o.app _) r) := by simp [hp, gf, ng]
  obtain ⟨y₀, y, c₁, hy, hc₁⟩ := h _ _ (c - rm e' z' x) hg (by simp [← hc, hx, e1, e2])
  have hy₀ : td y₀ = -rm (g.app _) (o.app _) r := totalMap_injective (C.map i) (by rw [← hg, hy]; simp)
  obtain ⟨t', r', y₁, rfl, hy₁⟩ := hT _ t r (-y₀) hr (by simp [hy₀])
  have hp' : td (p + tm (E.map i) r') = tm (f.app _) (w - tm (F.map i) t') := by simp only [map_add, map_sub, hp, td_tm_comm, nf]; abel
  obtain ⟨w', p', y₂, hw', hy₂⟩ := hT _ _ _ (y - tm (C.map i) y₁) hp' (by
    simp only [map_add, map_sub, map_neg, hy, td_tm_comm, ng, neg_eq_iff_eq_neg.1 hy₁]; abel)
  have dw : td w' = w - tm (F.map i) t' := totalMap_injective (f.app _) (by rw [← hp', hw']; simp)
  obtain ⟨l', b', hb'⟩ := exists_rel qF (l + tm (F.map j) t') (b - tm (F.map k) (tm (F.map u) w')) (by
    simp only [mk, map_add, map_sub, td_tm_comm, hb, dw, ns]; abel)
  obtain ⟨m', x', hx'⟩ := exists_rel qE (tm (E.map j) r' + tm (f.app _) l' - m) (x - (tm (f.app _) b' - tm (E.map k) (tm (E.map u) p'))) (by
    simp only [mk, map_add, map_sub, td_tm_comm, eq_sub_of_add_eq' hb'.symm, eq_sub_of_add_eq' hw'.symm, hx, nf, ns]; abel)
  rw [sub_eq_iff_eq_add] at hb' hx' hc₁ hy₂
  refine ⟨tm (F.map u) w' + tm (F.map v) l', b', c₁ + rm e z y₂ + rm e' z' x', by simp only [hb', mk, map_add]; abel, ?_⟩
  simp only [hc₁, hx', hy₂, mk, map_add, map_sub, td_rm_comm, e1, e2, e4]; abel

end ArtinAllFields.GammaSpaceModel.Moore
