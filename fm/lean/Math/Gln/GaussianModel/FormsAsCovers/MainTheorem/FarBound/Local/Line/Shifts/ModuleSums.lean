import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Local.Line.Value.FreeModule
import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Local.Line.Value.TestValue

set_option backward.isDefEq.respectTransparency false

noncomputable section
namespace FormsAsCovers.Summit.Far.Line
open CategoryTheory Limits RamanujanBound RamanujanBound.Axes Transport Filter Topology Finset GenericFibreTheory.Rational Robustness.Ranks

attribute [local instance] Abelian.hasFiniteBiproducts

theorem map_biproduct {C J : Type*} [Category C] [Abelian C] [Fintype J] {μ : C → ℝ} (iso : ∀ {M N}, (M ≅ N) → μ M = μ N) (sum : ∀ M N, μ (M ⊞ N) = μ M + μ N) :
    ∀ F : J → C, μ (⨁ F) = ∑ j, μ (F j) := by
  classical
  refine Fintype.induction_empty_option (P := fun J _ => ∀ F : J → C, μ (⨁ F) = ∑ j, μ (F j)) (fun α β _ e h F => ?_) (fun F => ?_) (fun α _ h F => ?_) J
  · let _ := Fintype.ofEquiv β e.symm; exact (iso (biproduct.whiskerEquiv (f := (F <| e ·)) e fun _ => .refl _)).symm.trans ((h _).trans (e.sum_comp (μ <| F ·)))
  · simpa [sum] using iso (isoBiprodZero (X := ⨁ F) (Y := ⨁ F) ((IsZero.iff_id_eq_zero _).2 (biproduct.hom_ext _ _ nofun)))
  · rw [Fintype.sum_option, ← h, ← sum]
    exact iso ⟨biprod.lift (biproduct.π ..) (biproduct.lift fun _ => biproduct.π ..), biprod.desc (biproduct.ι ..) (biproduct.desc fun _ => biproduct.ι ..),
      biproduct.hom_ext' _ _ (by
        rintro (_ | j)
        · simp [show biproduct.ι F none ≫ biproduct.lift (fun j => biproduct.π F (some j)) = 0 by ext; simp, ← Category.assoc]
        · simp [show biproduct.ι F j ≫ biproduct.lift (fun j => biproduct.π F (some j)) = biproduct.ι (F <| some ·) j by ext; simp [biproduct.ι_π], ← Category.assoc]),
      by ext <;> simp [biproduct.ι_π]⟩

section
variable {G B S : Type} [AddCommGroup G] [DecidableEq G] [Ring B] [SetLike S B] [AddSubgroupClass S B] {𝒜 : G → S} [GradedRing 𝒜] {r : ℕ} {𝔸 : Axes 𝒜 r}
  {R : Type} [Ring R] [BigLength R] {M N O : GrMod 𝒜 (Spaces R)} {c : G} {η : ℝ}

theorem exists_cut (M : GrMod 𝒜 (Spaces R)) {Δ : Set G} (down : ∀ {a b x}, x ∈ 𝒜 (b - a) → b ∈ Δ → a ∉ Δ → x = 0) :
    ∃ (N : _) (π : M ⟶ N), (∀ a ∈ Δ, IsIso (π.app a)) ∧ ∀ a ∉ Δ, IsZero (N.obj a) := by
  classical
  let E : Corner M := ⟨fun a => if a ∈ Δ then 0 else 𝟙 _, fun m => by split_ifs with p q <;> first | (simp; done) | simp [down m ‹_› ‹_›]⟩
  have e a : rank (E.incl.app a) = rank (E.e a) := by rw [← E.proj_incl, rank_epi_comp]
  have k a := (rank_of_epi ((cokernel.π E.incl).app a)).symm.trans (rank_cokernel E.incl a)
  refine ⟨_, cokernel.π E.incl, fun a m => ?_, fun a m => isZero_of_len (by rw [k, e]; simp [E, m])⟩
  have : Mono ((cokernel.π E.incl).app a) := Preadditive.mono_of_isZero_kernel _ (isZero_of_len (by rw [len_kernel, rank_cokernel, e]; simp [E, m]))
  exact isIso_of_mono_of_epi _

open Transport.Frame in
theorem exists_graph {Δ : Set G} (φ : ∀ a, M.obj a ⟶ N.obj a) (comm : ∀ a ∈ Δ, ∀ b ∈ Δ, ∀ x ∈ 𝒜 (b - a), M.act a b x ≫ φ b = φ a ≫ N.act a b x) :
    ∃ (Z : _) (u : Z ⟶ M) (v : Z ⟶ N), ∀ a ∈ Δ, IsIso (u.app a) ∧ u.app a ≫ φ a = v.app a := by
  let U := (isFinite R).ι ⋙ points R
  let A := (rowModuleFunctor R 𝒜).obj (M ⊞ N)
  let δ a := (biprod.fst : M ⊞ N ⟶ M).app a ≫ φ a - (biprod.snd : M ⊞ N ⟶ N).app a
  let K a : Submodule R (A.obj a) := ⨅ b ∈ Δ, ⨅ x ∈ 𝒜 (b - a), (U.map ((M ⊞ N).act a b x ≫ δ b)).hom.ker
  have mem {a v} : v ∈ K a ↔ ∀ b ∈ Δ, ∀ x ∈ 𝒜 (b - a), (U.map ((M ⊞ N).act a b x ≫ δ b)).hom v = 0 := by simp only [K, Submodule.mem_iInf]; rfl
  have keeps {a b x} (m : x ∈ 𝒜 (b - a)) (v) (k : v ∈ K a) : (A.act a b x).hom v ∈ K b := mem.2 fun c o y n => by
    have := mem.1 k c o (y * x) (by simpa using SetLike.mul_mem_graded n m)
    rwa [← GrMod.act_comp_assoc _ m, U.map_comp] at this
  let L : GrMod 𝒜 (ModuleCat R) := .mk' (fun a => .of R (K a)) (fun a b x m => ModuleCat.ofHom ((A.act a b x).hom.restrict (keeps m)))
    (fun _ _ _ _ _ _ => by ext : 3; simp) (fun _ _ => by ext : 3; simp) fun _ _ c _ y m _ _ => by ext : 3; simp [← A.act_comp m c y]
  let i : L ⟶ A := GrMod.homMk (fun a => ModuleCat.ofHom (K a).subtype) fun _ _ x m => by rw [GrMod.mk'_act m]; rfl
  have this a : Mono (i.app a) := (ModuleCat.mono_iff_injective _).2 Subtype.val_injective
  let Z := Rate.Fast.toSpaces.obj ⟨L, fun a => ne_top_of_le_ne_top (length_gradedPoints_obj (M ⊞ N) a ▸ ENNReal.ofReal_ne_top) (objectLength_le_of_mono (i.app a))⟩
  let back : A.map (toQuot R) ⟶ (M ⊞ N).map (isFinite R).ι := ⟨fun _ => (pointsIso R).inv.app _, fun _ _ _ => (pointsIso R).inv.naturality _⟩
  let j : Z ⟶ M ⊞ N := ⟨fun a => ObjectProperty.homMk ((toQuot R).map (i.app a) ≫ back.app a),
    fun a b x => ObjectProperty.hom_ext _ (((GrMod.mapCoefficientsFunctor 𝒜 (toQuot R)).map i ≫ back).comm a b x)⟩
  refine ⟨Z, j ≫ biprod.fst, j ≫ biprod.snd, fun a m => ?_⟩
  have zero : j.app a ≫ δ a = 0 := ObjectProperty.hom_ext _ <| by
    have e : i.app a ≫ U.map (δ a) = 0 := by ext v : 2; simpa only [GrMod.act_one, Category.id_comp] using! mem.1 v.2 a m 1 (sub_self a ▸ SetLike.one_mem_graded 𝒜)
    refine (Category.assoc ..).trans ((_ ≫= ((pointsIso R).inv.naturality (δ a).hom).symm).trans (((toQuot R).map_comp_assoc (i.app a) (U.map (δ a)) _).symm.trans ?_))
    rw [e, Functor.map_zero, zero_comp]; rfl
  have graph : (j ≫ biprod.fst).app a ≫ φ a = (j ≫ biprod.snd).app a := by simpa [δ, sub_eq_zero] using zero
  let s := (biprod.inl : M ⟶ M ⊞ N).app a + φ a ≫ (biprod.inr : N ⟶ M ⊞ N).app a
  have first : s ≫ (biprod.fst : M ⊞ N ⟶ M).app a = 𝟙 _ := by simp only [s, Preadditive.add_comp, Category.assoc, ← GrMod.comp_app]; simp
  have second : s ≫ (biprod.snd : M ⊞ N ⟶ N).app a = φ a := by simp only [s, Preadditive.add_comp, Category.assoc, ← GrMod.comp_app]; simp
  let t : U.obj (M.obj a) ⟶ L.obj a := ModuleCat.ofHom ((U.map s).hom.codRestrict _ fun v => mem.2 fun b o x n => by
    have : s ≫ (M ⊞ N).act a b x ≫ δ b = 0 := by simp [δ, GrMod.Hom.comm, reassoc_of% GrMod.Hom.comm, reassoc_of% first, reassoc_of% second, comm a m b o x n]
    simpa only [U.map_comp s, U.map_zero] using! congr((U.map $this).hom v))
  obtain ⟨t, e⟩ : ∃ t, t ≫ j.app a = s := ⟨ObjectProperty.homMk ((pointsIso R).hom.app _ ≫ (toQuot R).map t), ObjectProperty.hom_ext _ <|
    (Category.assoc ..).trans ((_ ≫= ((toQuot R).map_comp_assoc t (i.app a) _).symm).trans (NatIso.naturality_2 (pointsIso R) s.hom))⟩
  have : Mono (j.app a) := (isFinite R).ι.mono_of_mono_map (mono_comp ((toQuot R).map (i.app a)) ((pointsIso R).inv.app _))
  refine ⟨⟨t, (cancel_mono (j.app a)).1 ?_, by simp [reassoc_of% e, first]⟩, graph⟩
  rw [Category.assoc, e, Preadditive.comp_add, reassoc_of% graph]
  simpa [-biprod.total] using j.app a ≫= GrMod.congr_app (biprod.total (X := M) (Y := N)) a

theorem flaw_le_add_of_inexact_le (f : M ⟶ N) (g : N ⟶ O) (z : f ≫ g = 0) (l : ∀ k < r + 2, inexact (f.app (c + k • 𝔸.h)) (g.app (c + k • 𝔸.h)) ≤ η) :
    koszulHomologyLength₃ 𝔸 O c ≤ koszulHomologyLength₃ 𝔸 N c + koszulHomologyLength₃ 𝔸 M c + 2 * weight r * η := by
  have a := (koszulHomologyLength_shortExact_le (𝔸 := 𝔸) (c := c) (T := .mk _ _ (cokernel.condition (image.ι f))) { exact := ShortComplex.exact_cokernel _ }).2.1
  have zero a : rank (f.app a) + rank (g.app a) ≤ len (N.obj a) := by simpa [← GrMod.comp_app, z] using rank_sylvester (f.app a) (g.app a)
  have b := (defect_le_add_of_isoError_le (𝔸 := 𝔸) (c := c) (factorThruImage f) fun k m => le_trans (by
    rw [isoError_eq_sub, rank_of_epi, len_image_obj, inexact]; linarith [zero (c + k • 𝔸.h), rank_le_tgt (g.app (c + k • 𝔸.h))]) (l k m)).2
  have e := (defect_le_add_of_isoError_le (𝔸 := 𝔸) (c := c) (cokernel.desc (image.ι f) g (image_ι_comp_eq_zero z)) fun k m => le_trans (by
    rw [isoError_eq_sub, ← rank_epi_comp ((cokernel.π (image.ι f)).app _), ← GrMod.comp_app, cokernel.π_desc, ← rank_of_epi ((cokernel.π (image.ι f)).app _),
      rank_cokernel, rank_of_mono, len_image_obj, inexact]; linarith [rank_le_src (f.app (c + k • 𝔸.h))]) (l k m)).2
  linarith

end

variable {r N : ℕ} {l : Stage r} {C : l.Mod} {η : ℝ} {J : Type} [Fintype J] {t : l.Cx → ℝ} {σ : l.Mod → ℝ}

theorem IsNearlyRegularModule.of_cover {F : J → l.Mod} {δ} (h : ∀ j, IsNearlyRegularModule l N (F j) δ) (φ : ∀ j, F j ⟶ C) (cover : ∀ {a V} (q : C.obj a ⟶ V), rank q ≤ ∑ j, rank ((φ j).app a ≫ q))
    (small : ∀ n ∈ Icc 1 N, Robustness.Ranks.koszulHomologyLength₃ l.ample.axes C (n • l.h) ≤ η) : IsNearlyRegularModule l N C η := by
  refine ⟨fun y m n o => rank_eq_zero_iff.1 (le_antisymm ((cover _).trans (by simp [← GrMod.Hom.comm, (h _).kill y m n o])) (rank_nonneg _)), fun ε p => ?_, ?_, small⟩
  · obtain ⟨e, z, lt⟩ := exists_pos_mul_lt p (Fintype.card J)
    filter_upwards [eventually_all.2 fun j => (h j).thick e z] with θ k s u m c x y
    rw [← sub_le_iff_le_add', ← len_cokernel, ← rank_of_epi (cokernel.π _)]
    refine (cover _).trans ((sum_le_card_nsmul _ _ e fun j _ => ?_).trans (by simpa using lt.le))
    have := rank_sylvester ((F j).act c _ s) ((φ j).app _ ≫ cokernel.π (C.act c (c + θ • l.h) s))
    rw [reassoc_of% (φ j).comm, cokernel.condition, comp_zero, rank_zero] at this
    linarith [k j s u m c x y]
  · choose m k using fun j => (h j).bounded
    exact ⟨∑ j, m j, fun c o => (rank_id _).ge.trans ((cover _).trans (sum_le_sum fun j _ => (rank_le_src _).trans (k j c o)))⟩

theorem sum_app (F : J → l.Mod) (a) : ∑ j, (biproduct.π F j).app a ≫ (biproduct.ι F j).app a = 𝟙 _ :=
  ((GrMod.eval _ _ a).map_sum (fun j => biproduct.π F j ≫ biproduct.ι F j) _).symm.trans (GrMod.congr_app biproduct.total a)

variable (l N σ) in
structure Has (M : l.Mod) (v η : ℝ) : Prop where
  flaw : ∀ n ∈ Icc 1 N, koszulHomologyLength₃ l.ample.axes M (n • l.h) ≤ η
  value : |σ M - v| ≤ η

theorem IsTestValue.biproduct (w : IsTestValue l N 1 t σ) {K : ℕ} (le : N ≤ K) {F : J → l.Mod} {x δ} (h : ∀ j, Has K l σ (F j) x δ) (o : ∀ j, IsNearlyRegularModule l N (F j) δ)
    (small : Fintype.card J * δ ≤ η) : Has K l σ (⨁ F) (Fintype.card J * x) η ∧ IsNearlyRegularModule l N (⨁ F) η := by
  have k : Has K l σ (⨁ F) (Fintype.card J * x) η := ⟨fun n m => (map_biproduct (μ := fun M : l.Mod => koszulHomologyLength₃ l.ample.axes M (n • l.h)) koszulHomologyLength_eq_of_iso (fun _ _ => defect_biprod) F).trans_le
      ((sum_le_card_nsmul _ _ _ fun j _ => (h j).flaw n m).trans (by simpa using small)), by
    rw [map_biproduct (fun e => by simpa [sub_eq_zero] using w.near (η := 0) e.hom fun _ _ => (isoError_of_isIso _).le) w.sum]
    exact le_trans (by simpa using (abs_sum_le_sum_abs _ univ).trans (sum_le_card_nsmul _ _ _ fun j _ => (h j).value)) small⟩
  exact ⟨k, .of_cover o (Limits.biproduct.ι F) (fun {a _} q => le_trans (by simp only [← Category.assoc, ← Preadditive.sum_comp, sum_app, Category.id_comp, le_refl])
    ((rank_sum_le univ _).trans (sum_le_sum fun j _ => rank_comp_le_right ((Limits.biproduct.π F j).app a) _))) fun n m => k.flaw n (Icc_subset_Icc_right le m)⟩

end FormsAsCovers.Summit.Far.Line
