import Gln.GaussianModel.ArthurParameters.Tower.Matching.Matrices
import Gln.GaussianModel.ArthurParameters.Tower.Matching.CornerFunctor
import Gln.GaussianModel.ArthurParameters.Tower.Matching.Links

namespace ArthurParameters.Tower.Match

open RamanujanBound CategoryTheory Limits Variety Average GrMod Spectator Descent Covering

attribute [local instance] Abelian.hasFiniteBiproducts

noncomputable section

variable {k K : Type} [Field k] [Field K] {P X : Variety k} [X.Projective] {𝒜 : P.Alg} {f : Variety.Map X P} {D : LenCat K}

@[reducible] def modules {A : Type*} [Category A] (Ψ : A ⥤ X.Sheaf D) (α : ∀ N, 𝒜.Action f (Ψ.obj N)) (h : ∀ {M N} u, Respects (α M) (α N) (Ψ.map u)) :
    A ⥤ GrMod (𝒜.comap f).deg D where
  obj N := (α N).comap.module
  map u := moduleMap (h u)
  map_id N := GrMod.hom_ext (GrMod.congr_app (Ψ.map_id N) :)
  map_comp u v := GrMod.hom_ext (GrMod.congr_app (Ψ.map_comp u v) :)

theorem Acts.nonempty_iso {r} {ℜ : (base k r).Alg} {A : Type*} [Category A] [Preadditive A] {M : GrMod ℜ.deg (X.Sheaf D)} (β : Acts 𝒜 f M) (N : GrMod ℜ.deg A)
    (Ψ : A ⥤ X.Sheaf D) (α : ∀ N, 𝒜.Action f (Ψ.obj N)) (h : ∀ {M N} u, Respects (α M) (α N) (Ψ.map u)) [(modules Ψ α h).Additive]
    (e : ∀ j, M.obj j ≅ Ψ.obj (N.obj j)) (resp : ∀ j, Respects (β.on j) (α _) (e j).hom) (comm : ∀ a b x, M.act a b x ≫ (e b).hom = (e a).hom ≫ Ψ.map (N.act a b x)) :
    Nonempty (β.module ≅ N.map (modules Ψ α h)) :=
  let u : β.module ⟶ N.map (modules Ψ α h) := ⟨fun j => moduleMap (resp j), fun a b x => GrMod.hom_ext (GrMod.congr_app (comm a b x) :)⟩
  have : IsIso u := (isIso_iff _).2 fun j => (isIso_iff _).2 fun g => (inferInstance : IsIso ((e j).hom.app g))
  ⟨asIso u⟩

theorem respects_id {M : X.Sheaf D} (α : 𝒜.Action f M) : Respects α α (𝟙 _) := by simp [Respects]

namespace IsSum

variable {ι : Type} [Fintype ι] {M : X.Sheaf D} {N : ι → X.Sheaf D} {p : ∀ i, M ⟶ N i} (h : IsSum p)
include h

omit [X.Projective] in
theorem bijective : Function.Bijective (Mod.piLift fun i => (p i).el).hom := by
  obtain ⟨s, a, b, c⟩ := h
  exact bijective_sum ⟨M, p, s, fun i j => by obtain rfl | n := eq_or_ne i j; exacts [by simp [b], by simp [n, c]]⟩ a

theorem saturated {T} (s : ∀ i, X.SaturatedOn T (N i).el) : X.SaturatedOn T M.el := (Stage.saturated_pi s).of_equiv (.ofBijective _ h.bijective)

theorem rooted {l} {q : Polynomial K} (s : ∀ i, Rooted l q (N i)) : Rooted l q M :=
  ⟨h.saturated (s · |>.1), fun a b => (h.map (eval _ _ b)).ext fun i => by simpa [Preadditive.sum_comp, Preadditive.comp_sum] using (p i).app a ≫= (s i).kills a b⟩

omit [X.Projective] in
theorem respects {L} {α : 𝒜.Action f L} {β} {γ : ∀ i, 𝒜.Action f (N i)} (a : ∀ i, Respects β (γ i) (p i)) {u} (b : ∀ i, Respects α (γ i) (u ≫ p i)) : Respects α β u :=
  fun x m => h.bijective.1 (funext fun i => (a i).of_comp rfl (b i) x m)

end IsSum

variable [Algebra k K] {r s m : ℕ} {𝔏 ℜ : (base k r).Alg} {Γ Ω G : Type} [Fintype G] [Group Γ] [MeasurableSpace Ω] [MulAction Γ Ω] {π : P.Covering Γ}
  {𝒞 : Colours Ω} [𝒞.Invariant Γ] {Q : π.Patch}

variable (X 𝒞 D) in
@[reducible] def plain : X.Sheaf (Coloured 𝒞 D) ⥤ X.Sheaf D := mapCoefficientsFunctor _ (Coloured.forget 𝒞 D)

instance : (plain X D 𝒞).Linear K := ⟨fun _ _ => rfl⟩

variable (m) in
@[reducible] def charts (c : G → π.ColChart 𝒞 f D) (h : ∀ g, (c g).P = Q) : π.ColChart 𝒞 f D where
  P := Q
  S := copies m (c · |>.S)
  saturated := ((isSum_proj₂ m (c · |>.S)).map (plain X D 𝒞)).saturated fun i => (c i.1).saturated
  kills a b x j := ((isSum_proj₂ m (c · |>.S)).map (plain X D 𝒞 ⋙ eval _ _ b)).ext fun i =>
    (((plain X D 𝒞).map _).comm ..).trans ((_ ≫= (c i.1).kills a b x (h _ ▸ j)).trans (comp_zero.trans zero_comp.symm))
  scalar b x := ((isSum_proj₂ m (c · |>.S)).map (plain X D 𝒞 ⋙ eval _ _ b)).ext fun i =>
    (((plain X D 𝒞).map _).comm ..).trans ((_ ≫= (c i.1).scalar b x).trans (by simp))

theorem scalar_chart [f.Linear] (c : π.ColChart 𝒞 f D) : Scalar K c.M := fun b x => .trans (by rw [Map.Linear.commutes]; rfl) (c.scalar b x)

theorem isHom_chart {c c' : π.ColChart 𝒞 f D} (e : c.P = c'.P) (u : c.S ⟶ c'.S) : c.atlas.IsHom c'.atlas ((plain X D 𝒞).map u) := fun _ =>
  (congrArg _ ((Category.id_comp ((plain X D 𝒞).map u)).trans (Category.comp_id _).symm)).mp
    (.comp (.chart (𝔄 := c.atlas) ()) (show c.IsMap c' _ from ⟨1, by rw [e, one_smul], by rw [e], fun b => Coloured.Hom.isMap (u.app b)⟩))

variable (f D s 𝒞 Q) in
structure Parts (J : G → Spectator.Sheaf 𝔏) where
  Φ : Average.Corner s → Spectator.Sheaf 𝔏 ⥤ X.Sheaf D
  [additive (c) : (Φ c).Additive]
  smul (c N) (a : k) : (Φ c).map (a • 𝟙 N) = algebraMap k K a • 𝟙 _
  scalar (c N) : Scalar K ((Φ c).obj N)
  exact (c) {L M N} {u : L ⟶ M} {v : M ⟶ N} : Sheaf.LeftExact .univ u v → Mono ((Φ c).map u) ∧ Lift.Exact ((Φ c).map u) ((Φ c).map v)
  saturated (c N) : X.SaturatedOn .univ ((Φ c).obj N).el
  atlas (c N) : π.Atlas 𝒞 f ((Φ c).obj N)
  isHom (c) {M N} (u : M ⟶ N) : (atlas c M).IsHom (atlas c N) ((Φ c).map u)
  T : Average.Corner s → G → π.ColChart 𝒞 f D
  V : Arrow s → G → π.ColChart 𝒞 f D
  T_patch (c g) : (T c g).P = Q
  V_patch (e g) : (V e g).P = Q
  τ (c g) : (Φ c).obj (J g) ⟶ (T c g).M
  knows (c g) : (atlas c _).Knows (T c g) (τ c g)
  src (e g) : (V e g).S ⟶ (T e.src g).S
  tgt (e g) : (V e g).S ⟶ (T e.tgt g).S

attribute [instance] Parts.additive

@[reducible] def jetSheaf {N : BimoduleSheaf 𝔏 ℜ} {b l w} (W : Network N b l m w) (g : W.G) : Spectator.Sheaf 𝔏 := (W.J g).twist 0

namespace Parts

variable {N : BimoduleSheaf 𝔏 ℜ} {b l : ℕ} {w : ℝ} {W : Network N b l m w} (E : Parts f D s 𝒞 Q (jetSheaf W)) (nonneg : ∀ j < (0 : ℤ), ℜ.deg j = ⊥)

def jet (j : ℕ) (c) (μ : Fin m) (g) : (E.Φ c).obj (N.twist j) ⟶ (E.T c g).M := (E.Φ c).map (Y := jetSheaf W g) ((W.jet j μ g).twist j 0) ≫ E.τ c g

def Near (j : ℕ) (d : X.G) (i : Fin s) (η : ℝ) : Prop := (∀ e g T (w : T ⟶ _), w ≫ ((E.src e g).app d).f = 0 → w ≫ ((E.tgt e g).app d).f = 0 → w = 0) ∧
  Close (fun c => ((E.Φ c).obj (N.twist j)).obj d) (fun e _ x y => ∀ g μ, ∃ w,
    w ≫ ((E.src e g).app d).f = x ≫ (E.jet j _ μ g).app d ∧
    w ≫ ((E.tgt e g).app d).f = y ≫ (E.jet j _ μ g).app d) i η

@[reducible] def frame (jet : ∀ c, (N.toRight nonneg).family.map (E.Φ c) ⟶ (mat K (E.T c · |>.S) W.ρ).map (plain X D 𝒞)) : Frame s (GrMod ℜ.deg (X.Sheaf D)) :=
  ⟨_, _, _, jet, fun e => (mapCoefficientsFunctor _ (plain X D 𝒞)).map (matMap K W.ρ (E.src e)), fun e => (mapCoefficientsFunctor _ (plain X D 𝒞)).map (matMap K W.ρ (E.tgt e))⟩

theorem isoError_le {jet Y} (faces : (E.frame nonneg jet).Faces Y) {j d i η} (h : E.Near j d i η)
    (eq : ∀ c g μ, (jet c).app (j : ℤ) ≫ (plain X D 𝒞).map (pr (E.T c · |>.S) g μ) = (E.Φ c).map ((W.jet j μ g).twist j 0) ≫ E.τ c g)
    {u v} (a : u ⟶ v) (step : Cube.Step i u v) : isoError (((Y.map a).app (j : ℤ)).app d) ≤ η := by
  have sum (S : W.G → _) := (isSum_proj₂ m S).map (plain X D 𝒞 ⋙ eval _ _ d)
  have key {S S' : W.G → X.Sheaf (Coloured 𝒞 D)} (u : ∀ g, S g ⟶ S' g) {T} (w : T ⟶ ((copies m S).obj d).obj) (y) :
      w ≫ ((tuple fun g (μ : Fin m) => pr S g μ ≫ u g).app d).f = y ↔ ∀ g μ, (w ≫ ((pr S g μ).app d).f) ≫ ((u g).app d).f = y ≫ ((pr S' g μ).app d).f := by
    have this (g μ) := w ≫= congr(($(tuple_proj₂ (fun g (μ : Fin m) => pr S g μ ≫ u g) g μ).app d).f)
    simp only [comp_app, Coloured.comp_f, ← Category.assoc] at this
    simp only [← this]
    exact ⟨fun e _ _ => e ▸ rfl, fun e => (sum S').ext fun i => e i.1 i.2⟩
  replace eq {c T} (x : T ⟶ ((E.Φ c).obj (N.twist j)).obj d) (g μ) := (Category.assoc ..).trans (x ≫= GrMod.congr_app (eq c g μ) d)
  refine h.2 (faces.map (eval _ _ (j : ℤ) ⋙ eval _ _ d)) (fun e T w p q => ?_)
    (fun e T x y => ⟨fun ⟨w, p, q⟩ g μ => ?_, fun h => ?_⟩) a step
  · exact (sum (E.V e · |>.S)).ext (f := w) (g := 0) fun i =>
      (h.1 e i.1 T _ (((key (E.src e) w _).1 p i.1 i.2).trans zero_comp) (((key (E.tgt e) w _).1 q i.1 i.2).trans zero_comp)).trans zero_comp.symm
  · exact ⟨w ≫ ((pr (E.V e · |>.S) g μ).app d).f, ((key (E.src e) w _).1 p g μ).trans (eq x g μ), ((key (E.tgt e) w _).1 q g μ).trans (eq y g μ)⟩
  choose w p q using h
  obtain ⟨z, h⟩ := (sum (E.V e · |>.S)).lift fun i => w i.1 i.2
  exact ⟨z, (key ..).2 fun g μ => (h (g, μ) =≫ _).trans ((p g μ).trans (eq x g μ).symm), (key ..).2 fun g μ => (h (g, μ) =≫ _).trans ((q g μ).trans (eq y g μ).symm)⟩

theorem saturated_face {jet Y} (faces : (E.frame nonneg jet).Faces Y) (v j) : X.SaturatedOn .univ ((Y.obj v).obj j).el :=
  ((faces.universal v).map (eval _ _ j)).saturated (fun _ => E.saturated ..) (fun c => (charts m _ (E.T_patch c)).saturated)
    fun e => (charts m _ (E.V_patch e)).saturated

theorem rooted_face {jet Y} (faces : (E.frame nonneg jet).Faces Y) {l i} {q : Bool → Polynomial K} (onΦ : ∀ c N, OnRoots l (q (c i)) ((E.Φ c).obj N))
    (onT : ∀ c g, OnRoots l (q (c i)) (E.T c g).M) (onV : ∀ (e : Arrow s) g, i ≠ e.dir → OnRoots l (q (e.src i)) (E.V e g).M) {v : Cube s} {σ}
    (e : v.side i = some σ) (j) : Average.Rooted l (q σ) ((Y.obj v).obj j) := by
  refine ((faces.universal v).map (eval _ _ j)).rooted (fun c => ?_) (fun c => ?_) fun l => ?_
  · rw [← c.2.eq e]; exact (onΦ c _).rooted (E.saturated ..)
  · rw [← c.2.eq e]; exact ((isSum_proj₂ m (E.T c · |>.S)).map (plain X D 𝒞)).rooted fun g => (onT c g.1).rooted (E.T c g.1).saturated
  · rw [← l.2.1.eq e]
    exact ((isSum_proj₂ m (E.V l · |>.S)).map (plain X D 𝒞)).rooted fun g => (onV l g.1 fun q => by simpa [← q, e] using l.side).rooted (E.V l g.1).saturated

variable [P.Projective] [f.Linear] {D' : LenCat K} (Θ : X.Sheaf D ⥤ X.Sheaf D') [Θ.Additive] [Θ.Linear K] [PreservesFiniteLimits Θ]

theorem full_face (scalar : ∀ {M}, Scalar K M → Scalar K (Θ.obj M)) {jet Y} (faces : (E.frame nonneg jet).Faces Y) (v) : Full ((Y.obj v).map Θ) :=
  have full (c : W.G → π.ColChart 𝒞 f D) (h : ∀ g, (c g).P = Q) : Full (((mat K (c · |>.S) W.ρ).map (plain X D 𝒞)).map Θ) :=
    (((whole_mat K W.ρ W.ρ_coord).map _).map Θ).full fun _ => scalar (scalar_chart (charts m c h))
  .face ((faces.universal v).map (mapCoefficientsFunctor _ Θ)) (fun c => ((whole_family K nonneg _ (E.smul c) (E.exact c)).map Θ).full fun _ => scalar (E.scalar _ _))
    (fun c => full _ (E.T_patch c)) fun e => full _ (E.V_patch e)

variable (α : ∀ {M}, π.Atlas 𝒞 f M → 𝒜.Action f (Θ.obj M)) (resp : ∀ {M N 𝔄 𝔅} {u : M ⟶ N}, Atlas.IsHom 𝔄 𝔅 u → Respects (α 𝔄) (α 𝔅) (Θ.map u))

variable (W) in
@[reducible] def matActs (c : W.G → π.ColChart 𝒞 f D) (h : ∀ g, (c g).P = Q) : Acts 𝒜 f (((mat K (c · |>.S) W.ρ).map (plain X D 𝒞)).map Θ) :=
  ⟨fun _ => α (charts m c h).atlas, fun a b x => resp (isHom_chart (c := charts m c h) rfl ((mat K (c · |>.S) W.ρ).act a b x))⟩

theorem isHom_mat {c c' : W.G → π.ColChart 𝒞 f D} (h : ∀ g, (c g).P = Q) (h' : ∀ g, (c' g).P = Q) (u : ∀ g, (c g).S ⟶ (c' g).S) :
    (matActs W Θ α resp c h).IsHom (matActs W Θ α resp c' h') ((mapCoefficientsFunctor _ Θ).map ((mapCoefficientsFunctor _ (plain X D 𝒞)).map (matMap K W.ρ u))) := fun j =>
  resp (isHom_chart (c := charts m c h) (c' := charts m c' h') rfl ((matMap K W.ρ u).app j))

@[reducible] def acts (M : GrMod ℜ.deg (Spectator.Sheaf 𝔏)) (c) : Acts 𝒜 f ((M.map (E.Φ c)).map Θ) := ⟨fun j => α (E.atlas c (M.obj j)), fun _ _ _ => resp (E.isHom c _)⟩

theorem isHom_jet {M : GrMod ℜ.deg (Spectator.Sheaf 𝔏)} {c} {jet : M.map (E.Φ c) ⟶ (mat K (E.T c · |>.S) W.ρ).map (plain X D 𝒞)}
    (eq : ∀ j g μ, ∃ u, jet.app j ≫ (plain X D 𝒞).map (pr (E.T c · |>.S) g μ) = (E.Φ c).map u ≫ E.τ c g) :
    (E.acts Θ α resp M c).IsHom (matActs W Θ α resp _ (E.T_patch c)) ((mapCoefficientsFunctor _ Θ).map jet) := fun j => by
  refine (((isSum_proj₂ m (E.T c · |>.S)).map (plain X D 𝒞)).map Θ).respects (γ := fun i => α (E.T c i.1).atlas)
    (fun i => resp (isHom_chart (c := charts m _ (E.T_patch c)) (E.T_patch ..).symm _)) fun i => ?_
  obtain ⟨u, eq⟩ := eq j i.1 i.2
  refine (congrArg _ ((Θ.map_comp ..).symm.trans ((Θ.congr_map eq).trans (Θ.map_comp ..)))).mpr ?_
  exact respects_comp (resp (E.isHom c _)) (resp fun _ => (congrArg _ (Category.comp_id _)).mpr (E.knows c i.1))

variable [(modules (E.Φ (fun _ => true) ⋙ Θ) (α <| E.atlas _ ·) (resp <| E.isHom _ ·)).Additive]

theorem acts_iso (M : GrMod ℜ.deg (Spectator.Sheaf 𝔏)) :
    Nonempty ((E.acts Θ α resp M fun _ => true).module ≅ M.map (modules (E.Φ (fun _ => true) ⋙ Θ) (α <| E.atlas _ ·) (resp <| E.isHom _ ·))) :=
  Acts.nonempty_iso _ _ _ _ _ (fun _ => .refl _) (fun _ => respects_id _) fun _ _ _ => (Category.comp_id _).trans (Category.id_comp _).symm

theorem exists_cube (scalar : ∀ {M}, Scalar K M → Scalar K (Θ.obj M)) (saturated : ∀ {M : X.Sheaf D}, X.SaturatedOn .univ M.el → X.SaturatedOn .univ (Θ.obj M).el)
    (rooted : ∀ {M l} {q : Polynomial K}, Average.Rooted l q M → Average.Rooted l q (Θ.obj M)) {L : Fin s → X.System (Fin 2)} {S : Finset X.G} {c} {η : ℕ → ℝ}
    {ρ : ℕ → ℕ} {T : Fin s → Bool → Finset K} {j₀ : ℕ} (size : ∀ j ≤ j₀, ∀ d ∈ S, len ((Θ.obj ((E.Φ fun _ => true).obj (N.twist j))).obj d) ≤ c)
    (disjoint : ∀ i, Disjoint (T i true) (T i false)) (card : ∀ (j : Fin s) (i : ℕ), j < i → (T j true).card + (T j false).card ≤ ρ i)
    (onΦ : ∀ c i N, OnRoots (L i) (∏ t ∈ T i (c i), (.X - .C t)) ((E.Φ c).obj N)) (onT : ∀ c i g, OnRoots (L i) (∏ t ∈ T i (c i), (.X - .C t)) (E.T c g).M)
    (onV : ∀ (e : Arrow s) g, ∀ i ≠ e.dir, OnRoots (L i) (∏ t ∈ T i (e.src i), (.X - .C t)) (E.V e g).M)
    (near : ∀ j ≤ j₀, ∀ d ∈ S, ∀ (i : Fin s) {M N : X.Sheaf D} (u : M ⟶ N), (∀ d θ, E.Near j d i θ → isoError (u.app d) ≤ θ) → isoError ((Θ.map u).app d) ≤ η (ρ i))
    (generic : ∀ {M N}, (M ≅ (E.Φ fun _ => true).obj N) → ∀ q : (spaces k (Prod.fst : Fin s × Fin 2 → _)).Form, q.val ≠ 0 → ∀ a b,
      letI x := MvPolynomial.aeval (fun p : Fin s × Fin 2 => (L p.1).val p.2) q.val; x ∈ X.deg (b - a) → IsIso ((Θ.obj M).act a b x)) :
    ∃ Y, IsCube L S j₀ c η ρ T Y ∧
      Nonempty (Y.obj .corner ≅ (N.toRight nonneg).family.map (modules (E.Φ (fun _ => true) ⋙ Θ) (α <| E.atlas _ ·) (resp <| E.isHom _ ·))) := by
  choose jet u eq hu using fun c => exists_jet K nonneg (E.Φ c) (E.smul c) W (plain X D 𝒞) (S := (E.T c · |>.S)) (E.τ c)
  obtain ⟨Y, ⟨faces⟩⟩ := (E.frame nonneg jet).exists_faces
  suffices roofs : ∀ j : ℤ, IsRoofCube L (if 0 ≤ j ∧ j ≤ j₀ then S else ∅) c η ρ T ((Y ⋙ mapCoefficientsFunctor _ Θ) ⋙ eval _ _ j) by
    obtain ⟨Z, cube, ⟨e⟩⟩ := exists_modules (faces.map (mapCoefficientsFunctor _ Θ)) (E.acts Θ α resp _) (fun c => matActs W Θ α resp _ (E.T_patch c))
      (fun e => matActs W Θ α resp _ (E.V_patch e)) (fun c => E.isHom_jet Θ α resp fun j g μ => ⟨_, eq c j g μ⟩) (fun e => isHom_mat Θ α resp _ _ (E.src e))
      (fun e => isHom_mat Θ α resp _ _ (E.tgt e)) (E.full_face nonneg Θ scalar faces) roofs
    exact ⟨Z, cube, ⟨e ≪≫ (E.acts_iso Θ α resp (N.toRight nonneg).family).some⟩⟩
  intro j
  have range {d} (h : d ∈ if 0 ≤ j ∧ j ≤ j₀ then S else ∅) : d ∈ S ∧ ∃ i ≤ j₀, i = j := by
    split_ifs at h
    exacts [⟨h, j.toNat, by omega, by omega⟩, by simp at h]
  have top : (Y.obj .corner).obj j ≅ (E.Φ fun _ => true).obj (N.twists j) := asIso (faces.top.app j)
  have sat (v) := saturated (E.saturated_face nonneg faces v j)
  have roots (v : Cube s) (i σ) (e : v.side i = some σ) :=
    (rooted (E.rooted_face nonneg faces (i := i) (q := fun σ => ∏ t ∈ T i σ, (Polynomial.X - Polynomial.C t))
      (onΦ · i) (onT · i) (onV · · i) e j)).onRoots
  have gen := generic top
  refine ⟨sat, fun d i => ?_, disjoint, card, roots, fun i u v a step d m => ?_, gen⟩
  · obtain ⟨mem, j, le, rfl⟩ := range i
    exact (len_le_of_mono ((Θ.map top.hom).app d)).trans (size j le d mem)
  obtain ⟨mem, j, le, rfl⟩ := range m
  exact near j le d mem i _ fun d θ n => E.isoError_le nonneg faces n (fun c g μ => (eq c (j : ℤ) g μ).trans (by rw [hu])) a step

end Parts

end

end ArthurParameters.Tower.Match
