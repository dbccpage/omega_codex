import Gln.GaussianModel.ArthurParameters.Tower.AcyclicFamily
import Gln.GaussianModel.ArthurParameters.Tower.Pushforward
import Gln.GaussianModel.Ramanujan.Module.Large.OrdinaryCohomology

namespace ArthurParameters.Tower

open CategoryTheory Limits RamanujanBound Variety Spectator Function Axes Pairing Descent

noncomputable section

set_option linter.unusedSectionVars false

variable {k : Type} [Field k] {q : ℕ} {X : Variety k} {R : Type} [Ring R]

theorem exists_lift {A B C : Type} [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B] [AddCommGroup C] [Module R C] {f : B →ₗ[R] C} (i : Injective f)
    (g : A →ₗ[R] C) (h : ∀ m, ∃ x, f x = g m) : ∃ u : A →ₗ[R] B, ∀ m, f (u m) = g m := by
  choose u e using h
  exact ⟨⟨⟨u, fun _ _ => i (by simp [e])⟩, fun _ _ => i (by simp [e])⟩, e⟩

section

variable {G B σ : Type} [AddCommGroup G] [DecidableEq G] [Ring B] [SetLike σ B] [AddSubgroupClass σ B] {𝒜 : G → σ} [GradedRing 𝒜] {r : ℕ} {𝔸 : Axes 𝒜 r}
  {N : GrMod 𝒜 (ModuleCat.{0} R)}

theorem good_away {φ : 𝔸.Affine X} {d M} (E : φ.Elements d N M) (s : X.Form) (y : Axes.Form 𝒜) (hg : φ.deg s.deg = y.g) (hx : φ.ring s.val = y.x) {g : X.G}
    (inj : ∀ n : ℕ, ∀ m ∈ M.deg (n • s.deg + g), X.toH M m = 0 → ∃ l : ℕ, s.val ^ l • m = 0)
    (surj : ∀ n : ℕ, ∀ c ∈ (M.H 0).deg (n • s.deg + g), ∃ (l : ℕ) (m : _), X.toH M m = s.val ^ l • c)
    (higher : ∀ n i : ℕ, ∀ c ∈ (M.H (i + 1)).deg (n • s.deg + g), ∃ l : ℕ, s.val ^ l • c = 0) : 𝔸.Good ((y.away R).obj N) (d g) := by
  obtain ⟨L, ⟨E'⟩⟩ := E.other ((y.away R).obj N)
  obtain ⟨u, hu⟩ := E.exists_map E' (y.toAway N)
  have bij (n : ℕ) : Bijective fun m : L => s.val ^ n • m := by simpa only [smul_iterate] using (E'.bijective s (hg ▸ hx ▸ y.inverts_away N)).iterate n
  have pow (n : ℕ) a : s.val ^ n ∈ X.deg (n • s.deg + a - a) := by simpa using X.pow_mem s.mem n
  have deg (n : ℕ) a : n • y.g + d a = d (n • s.deg + a) := eq_sub_iff_add_eq.1 (by rw [← E.sub, add_sub_cancel_right, map_nsmul, hg])
  have ker m (z : u m = 0) : ∃ a ∈ Submonoid.powers s.val, a • m = 0 := by
    obtain ⟨a, z⟩ := E.ker_le u (S := Submodule.torsion' X.A M (Submonoid.powers s.val)) (fun a m z => by
      obtain ⟨n, z⟩ := (y.toAway_eq_zero (m := Tot.of N _ m)).1 (by simpa [hu] using z)
      exact ⟨⟨_, n, rfl⟩, (E.of_act (pow n a) m).symm.trans (E.of_eq_zero.2 (by rw [map_pow, hx]; exact smul_of_eq_zero.1 z _))⟩) z
    exact ⟨a, a.2, z⟩
  have onto (t : L) : ∃ a ∈ Submonoid.powers s.val, ∃ m, u m = a • t := by
    refine E'.induction (fun a t => ?_) (fun _ _ ⟨a, ha, m, e⟩ ⟨b, hb, n, e'⟩ => ⟨a * b, mul_mem ha hb, b • m + a • n, by simp [e, e', mul_smul, smul_comm b]⟩) t
    obtain ⟨n, m, e⟩ := y.away_surj (Tot.of _ _ t)
    refine ⟨_, ⟨n, rfl⟩, E.of (n • s.deg + a) (totPart N _ m), ?_⟩
    rw [hu, ← totPart_map, ← e, totPart_smul_of, ← E'.of_act (pow n a), φ.ring.map_pow, hx]
  have lift {A A' : X.Mod} (v : A ⟶ A') {t} (m : t ∈ A'.deg g) (h : ∃ a ∈ Submonoid.powers s.val, ∃ m, v m = a • t) :
      ∃ n : ℕ, ∃ m ∈ A.deg (n • s.deg + g), v m = s.val ^ n • t := by
    obtain ⟨_, ⟨n, rfl⟩, h⟩ := h
    exact ⟨n, Mod.exists_preimage v (A'.smul_mem (X.pow_mem s.mem n) m) h⟩
  have loc := mapH_local _ ker onto
  refine (E'.good_iff g).2 (.of (fun t m z => ?_) (fun c m => ?_) fun i => eq_bot_iff.2 fun c m => ?_)
  · obtain ⟨n, x, m, e⟩ := lift u m (onto t)
    obtain ⟨_, ⟨l, rfl⟩, z⟩ := (loc 0).1 (X.toH M x) (by rw [mapH_toH, e, map_smul, toH_eq_zero.2 z, smul_zero])
    obtain ⟨j, z⟩ := inj (l + n) _ (M.smul_mem' (X.pow_mem s.mem l) m (by module)) ((map_smul ..).trans z)
    exact (bij (j + (l + n))).1 (by simpa [pow_add, mul_smul, e] using congrArg u.hom z)
  · obtain ⟨n, x, m, e : X.mapH 0 u.hom x = _⟩ := lift (Mod.mapH u 0) m ((loc 0).2 c)
    obtain ⟨l, m, w⟩ := surj n x m
    obtain ⟨t, ht : _ • t = _⟩ := (bij (l + n)).2 (u m)
    exact ⟨t, (smul_bijective_H (bij (l + n)) 0).1 (by dsimp only; rw [← map_smul, ht, ← mapH_toH, w, map_smul, e, pow_add, mul_smul])⟩
  · obtain ⟨n, x, m, e : X.mapH _ u.hom x = _⟩ := lift (Mod.mapH u _) m ((loc _).2 c)
    obtain ⟨l, z⟩ := higher n i x m
    exact (smul_bijective_H (bij (l + n)) _).1 (by dsimp only; rw [pow_add, mul_smul, ← e, ← map_smul, z]; simp)

variable [BigLength R]

theorem off_shift {x} {E : 𝔸.Large R} (h : Off x E) (n : ℤ) : Off x (E⟦n⟧) := by
  obtain ⟨K, rfl⟩ := E.exists_Q
  exact (off_Q (K := K⟦n⟧) fun i j => ObjectProperty.prop_of_iso _ (((HomologicalComplex.homologyFunctor _ (.up ℤ) 0).shiftIso n j _ rfl).app K).symm
    (h K (.refl _) i _)).of_iso (((𝔸.Q R).commShiftIso n).app K)

attribute [local instance] HasDerivedCategory.standard in
theorem exists_off_cone {M : GrMod 𝒜 (ModuleCat.{0} R)} (f : M ⟶ N) {x : Subring.center B} (h : (faint 𝒜 R x.1).isoModSerre f) :
    ∃ (Q : _) (p : _ ⟶ Q), IsTri ((𝔸.of R).map f) p ∧ Off x Q := by
  refine ⟨_, _, 𝔸.isTri_cone ((HomologicalComplex.single _ (.up ℤ) 0).map f), off_Q fun i j =>
    (center_commute x (𝔸.x i)).eq ▸ faint_mul ((Serre.isoMod_iff_cone _).1 (Serre.isoMod_of_terms fun n => ?_) j) _⟩
  obtain rfl | ne := eq_or_ne n 0
  · rw [HomologicalComplex.single_map_f_self]; exact MorphismProperty.RespectsIso.precomp _ _ _ (MorphismProperty.RespectsIso.postcomp _ _ _ h)
  · exact ObjectProperty.isomorphisms_le_isoModSerre _ _ ((HomologicalComplex.isZero_single_obj_X _ _ _ _ ne).isIso (HomologicalComplex.isZero_single_obj_X _ _ _ _ ne) _)

end

variable {𝔏 𝔅 : (base k q).Alg} {𝒜 : X.Alg} {C D : Type*} [Category C] [Preadditive C] [Category D] [Preadditive D]

theorem Balanced.exists_of {N : GrMod 𝔅.deg (GrMod 𝒜.deg C)} (n : Balanced N) (U : C ⥤ ModuleCat.{0} R) [U.Additive] (j : ℤ) :
    ∃ f : (plain (N.obj j)).mod U →ₛₗ[(X.fst (base k q)).ring] (plain n.nest).mod U,
      (∀ g, Set.BijOn f (((plain (N.obj j)).mod U).deg g) (((plain n.nest).mod U).deg (g, j))) ∧ ∀ g m, f ((plain (N.obj j)).of U g m) = (plain n.nest).of U (g, j) m := by
  refine Exists.imp (p := fun f : _ →ₛₗ[_] _ => ∀ g m, f ((plain (N.obj j)).of U g m) = (plain n.nest).of U (g, j) m)
    (fun f h => ⟨fun g => ⟨fun _ m => ?_, fun _ m _ m' e => ?_, fun _ m => ?_⟩, h⟩) ?_
  · obtain ⟨x, rfl⟩ := (GrMod.mem_deg ..).1 m
    exact h g x ▸ GrMod.of_mem ..
  · obtain ⟨⟨x, rfl⟩, y, rfl⟩ := And.intro ((GrMod.mem_deg ..).1 m) ((GrMod.mem_deg ..).1 m')
    exact congrArg _ ((plain n.nest).of_injective U (g, j) ((h g x).symm.trans (e.trans (h g y))))
  · obtain ⟨x, rfl⟩ := (GrMod.mem_deg ..).1 m
    exact ⟨_, GrMod.of_mem .., h g x⟩
  let := Module.compHom ((plain n.nest).mod U) (X.fst (base k q)).ring
  let f := (plain (N.obj j)).descLin U (fun g => (plain n.nest).of U (g, j)) fun a b x h m =>
    .trans (congrArg (fun u => (plain n.nest).of U (b, j) (U.map u m)) ((congrArg (n.act (a, j) (b, j)) (algebraMap_fst x)).trans (n.act_inl a b j _)).symm)
      ((plain n.nest).smul_of U (a := (a, j)) (b := (b, j)) ((X.fst _).map_mem h) (Prod.ext (sub_add_cancel b a) (zero_add _)) m).symm
  exact ⟨⟨f.toAddHom, f.map_smul⟩, fun _ m => (plain (N.obj j)).desc_of U (fun g => (plain n.nest).of U (g, j)) m⟩

variable (𝔏 𝒜 C) in
structure Values where
  Φ : Spectator.Sheaf 𝔏 ⥤ GrMod 𝒜.deg C
  [additive : Φ.Additive]
  scalar (N) (c : k) (g) : (Φ.map (c • 𝟙 N)).app g = (Φ.obj N).act g g (algebraMap k _ c)

attribute [instance] Values.additive

namespace Values

variable (V : Values 𝔏 𝒜 C) {N : Spectator.Sheaf 𝔏} (α : N.Second 𝔅)

abbrev map (U : C ⥤ D) [U.Additive] : Values 𝔏 𝒜 D := ⟨V.Φ ⋙ GrMod.mapCoefficientsFunctor _ U, fun N c g => U.congr_map (V.scalar N c g)⟩

theorem balanced : Balanced (α.family.map V.Φ) := fun c j g => by
  refine (congrArg (fun u => (V.Φ.map u).app g) ?_).trans (V.scalar _ c g)
  obtain j | j := j
  · exact (α.family_act j j (Mod.mem_of_eq 𝔅.mod (SetLike.algebraMap_mem_graded 𝔅.deg c) (sub_self (j : ℤ)).symm)).trans (Sheaf.hom_ext fun m =>
      (congrArg (α.ρ · m) (IsScalarTower.algebraMap_apply k (base k q).A _ c)).trans ((α.ρ_algebraMap _ m).trans (algebraMap_smul (base k q).A c m)))
  · exact (Sheaf.isZero_twists (Int.negSucc_lt_zero j)).eq_of_src ..

abbrev total : GrMod (box 𝒜 𝔅).deg C := (V.balanced α).nest

def totalMap (U : C ⥤ D) [U.Additive] : (V.total α).map U ≅ (V.map U).total α := (V.balanced α).mapIso U

theorem act_inr (g) (a b : ℕ) {y} (h : y ∈ 𝔅.deg (b - a : ℤ)) : (V.total α).act (g, (a : ℤ)) (g, (b : ℤ)) (inr 𝒜 𝔅 y) = (V.Φ.map (α.hom a b h)).app g :=
  ((V.balanced α).act_inr g (a : ℤ) (b : ℤ) y).trans (congrArg (fun u => (V.Φ.map u).app g) (α.family_act a b h))

variable (U : C ⥤ ModuleCat.{0} R) [U.Additive]

abbrev el : Spectator.Sheaf 𝔏 ⥤ X.Mod where
  obj N := (plain (V.Φ.obj N)).mod U
  map f := GrMod.modMap U (plainMap (V.Φ.map f))
  map_id N := by rw [V.Φ.map_id]; exact GrMod.modMap_id U
  map_comp f g := by rw [V.Φ.map_comp]; exact GrMod.modMap_comp U (plainMap (V.Φ.map f)) (plainMap (V.Φ.map g))

instance : (V.el U).Additive := ⟨fun {_ _ f g} => Mod.hom_injective (by
  dsimp only; rw [V.Φ.map_add]; exact GrMod.modMap_add U (plainMap (V.Φ.map f)) (plainMap (V.Φ.map g)))⟩

theorem nonempty_slices : Nonempty (Slices (V.el U) N ((plain (V.total α)).mod U)) := by
  choose f bij h using fun j : ℕ => (V.balanced α).exists_of U j
  replace h (j : ℕ) g m : f j ((plain (V.Φ.obj (N.twist j))).of U g m) = (plain (V.total α)).of U (g, (j : ℤ)) m := h j g m
  refine ⟨f, bij, fun a b y hy => GrMod.mod_induction (fun g m => ?_) fun _ _ a b => ?_⟩
  · rw [GrMod.modMap_of, h, h]
    exact .trans (congrArg (fun u => (plain (V.total α)).of U (g, (b : ℤ)) (U.map u m))
      ((congrArg _ (algebraMap_snd y)).trans ((V.act_inr α g a b (𝔅.algebraMap_mem hy)).trans
        (congrArg (fun u => (V.Φ.map u).app g) (Sheaf.hom_ext (g := N.self.hom a b hy) (α.ρ_algebraMap y))))).symm)
      ((plain (V.total α)).smul_of U (a := (g, (a : ℤ))) (b := (g, (b : ℤ))) ((X.snd _).map_mem hy) (Prod.ext (zero_add _) (sub_add_cancel (b : ℤ) a)) m).symm
  · simp only [map_add, smul_add] at a b ⊢; rw [a, b]

variable [BigLength R] (c : Segre q X)

def resIso : ((c.fibred 𝒜).res R).obj ((V.total N.self).map U) ≅ (V.Φ.obj (N.twist 0)).map U :=
  Hom.isoMk' (fun _ => .refl _) fun a b x m => (Category.comp_id _).trans <| (GrMod.restrict_act _ _ (c.fibred 𝒜).mem ((V.total N.self).map U) m).trans <|
    (U.congr_map ((V.balanced N.self).act_inl a b 0 x)).trans (Category.id_comp _).symm

abbrev elements : (c.coords.affine (box 𝒜 𝔅)).Elements id ((V.total α).map U) ((plain (V.total α)).mod U) :=
  ⟨fun _ _ => rfl, (plain (V.total α)).of U, (plain (V.total α)).of_injective U, (plain (V.total α)).mem_deg U, (plain (V.total α)).of_act U⟩

variable {V U}

theorem good (h : Splits (V.el U) 1) {j : ℕ} {g} (good : ((V.el U).obj (N.twist j)).Good g) : (c.big 𝒜 𝔅).Good ((V.total α).map U) (g, (j : ℤ)) :=
  ((V.elements α U c).good_iff _).2 ((V.nonempty_slices α U).some.good h good)

theorem image_iso (h : Splits (V.el U) 1) (good : ∀ n : ℕ, ((V.el U).obj (N.twist 0)).Good (n • c.S.deg)) :
    Nonempty (((c.fibred 𝒜).image R).obj ((Axes.of _ R).obj ((V.total N.self).map U)) ≅ (Axes.of _ R).obj ((V.Φ.obj (N.twist 0)).map U)) :=
  have := (c.fibred 𝒜).isIso_of_good fun n => Values.good N.self c h (good n)
  ⟨(asIso (((c.fibred 𝒜).ofImage R).app ((V.total N.self).map U))).symm ≪≫ (Axes.of _ R).mapIso (V.resIso U c)⟩

set_option maxHeartbeats 600000 in
theorem off_ofImage {σ : X.Form} (h : Splits (V.el U) σ) (irr : σ.val ∈ X.irr) {Q} {p : _ ⟶ Q}
    (t : IsTri (((c.fibred 𝒜).ofImage R).app ((V.total N.self).map U)) p) : Off (central 𝒜 σ.val) Q := by
  let y : Axes.Form (box 𝒜 (selfAlg (base k q))).deg := .of ((c.fibred 𝒜).cen (central 𝒜 σ.val)) (inl_mem (𝒜.algebraMap_mem σ.mem))
  obtain ⟨S⟩ := V.nonempty_slices N.self U
  choose e key using exists_leray 𝔏 σ
  replace key i := key i h S 0
  have deg (n : ℕ) (g : X.G) : n • ((X.fst (base k q)).form σ).deg + (X.fst _).deg g = (n • σ.deg + g, ((0 : ℕ) : ℤ)) := 
    Prod.ext rfl (show n • (0 : ℤ) + 0 = 0 by simp)
  have good g := good_away (V.elements N.self U c) ((X.fst _).form σ) y rfl (algebraMap_fst σ.val) (g := (X.fst _).deg g) (fun n m d z => by
    obtain ⟨x, -, rfl⟩ := (S.bij 0 _).surjOn (deg n g ▸ d)
    obtain ⟨l, z⟩ := toH_eq_zero.1 ((map_smul ..).trans ((key 0).1 (X.toH _ x) ((Map.mapH_toH ..).trans z))) _ irr
    rw [smul_smul, ← pow_add] at z
    exact ⟨l + e 0, by simpa using! congrArg (S.of 0) z⟩) (fun n c d => by
    obtain ⟨x, -, w⟩ := (key 0).2 _ c (deg n g ▸ d)
    obtain ⟨l, m, hm⟩ := exists_toH_eq_pow_smul (Ideal.le_radical irr) x
    exact ⟨l + e 0, S.of 0 m, by rw [← Map.mapH_toH, hm, LinearMap.map_smulₛₗ, w, smul_smul, ← map_mul, ← pow_add, map_pow]; rfl⟩) fun n i c d => by
    obtain ⟨x, -, w⟩ := (key _).2 _ c (deg n g ▸ d)
    obtain ⟨l, z⟩ := X.null_H _ i x _ irr
    refine ⟨l + e (i + 1), .trans ?_ ((congrArg ((X.fst _).mapH _ (S.of 0)) z).trans (map_zero _))⟩
    rw [LinearMap.map_smulₛₗ, w, smul_smul, ← map_mul, ← pow_add, map_pow]; rfl
  let M := (V.total N.self).map U
  have iso : (faint _ R y.x).isoModSerre (y.toAway M) := (y.isoModSerre_toAway M).imp (Faint.of_torsion <| nilp_iff.1 ·) (Faint.of_torsion <| nilp_iff.1 ·)
  obtain ⟨Q₁, _, t₁, off₁⟩ := exists_off_cone (𝔸 := c.big 𝒜 _) (x := y.cen) _ iso
  obtain ⟨Q₂, _, t₂, off₂⟩ := exists_off_cone (𝔸 := c.axes 𝒜) (x := central 𝒜 σ.val) (((c.fibred 𝒜).res R).map (y.toAway M))
    ⟨(faint 𝒜.deg R (central 𝒜 σ.val).1).prop_of_iso (PreservesKernel.iso ((c.fibred 𝒜).res R) (y.toAway M))
      ((c.fibred 𝒜).faint_res (x := central 𝒜 σ.val) (𝒜.algebraMap_mem σ.mem) _ iso.1),
      (faint 𝒜.deg R (central 𝒜 σ.val).1).prop_of_iso (PreservesCokernel.iso ((c.fibred 𝒜).res R) (y.toAway M))
      ((c.fibred 𝒜).faint_res (x := central 𝒜 σ.val) (𝒜.algebraMap_mem σ.mem) _ iso.2)⟩
  have := (c.fibred 𝒜).isIso_of_good fun _ => good _
  let i := asIso (((c.fibred 𝒜).ofImage R).app ((y.away R).obj M))
  obtain ⟨_, _, t, -⟩ := t.exists_octahedron (t₁.map ((c.fibred 𝒜).image R)) (t₂.of_iso (g' := i.inv ≫ _) (.refl _) i (.refl _)
    ((((c.fibred 𝒜).ofImage R).naturality _).trans (Category.id_comp _).symm) ((Category.comp_id _).trans (i.hom_inv_id_assoc _).symm))
  exact .ext t.isExt.inv (off_shift ((c.fibred 𝒜).off_image (x := central 𝒜 σ.val) (𝒜.algebraMap_mem σ.mem) off₁) _) off₂

end Values

end

end ArthurParameters.Tower
