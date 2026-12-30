import Gln.ArtinConjecture.AllFields.SphereSpectrum.PatchedLimit.IwasawaAction
import Gln.ArtinConjecture.AllFields.SphereSpectrum.Patching.SummandQuotientDefs
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace ArtinAllFields.SphereSpectrum.Lim
open CategoryTheory ArtinSoluble Iwasawa IsLocalRing Ch
open ArtinAllFields.SphereSpectrum.Pat (DGModule LinearComplexDiagram Patched mono)
open ArtinAllFields.Pat (StageIndex₂ StageUltrafilter₃ OO Qt StageRing pw ultraLimitHom)
open ArtinAllFields.OperatorCalculus.CoefficientChange (one)
variable {p j : ℕ} {Γ J : Type} [CommGroup Γ] [TopologicalSpace Γ] [SmallCategory J] (G : Grid Γ J)

section
variable {R R' A A' : Type} [CommRing R] [CommRing R'] [CommRing A] [CommRing A']

structure Near {Q : J → Type} (pr : ∀ c, G.Q c → Q c) (Y : OperatorCalculus.Cx R) (X : LinearComplexDiagram A J) where
  ρ : ∀ c, R →+* Module.End A (Q c → A)
  b : ∀ c n, Y.X n →+ (Q c → A) →ₗ[A] X.obj c
  is : ∀ c, IsTens (ρ c) Y (X.obj c) (b c)
  nat : ∀ {c c'} (u : c ⟶ c'), ∃ m : Q c' → Q c, (∀ x, pr c (G.map u x) = m (pr c' x)) ∧ ∀ n y f, X.map u (b c n y f) = b c' n y (f ∘ m)

variable {G} {φ : R →+* Iwasawa A Γ} {Y Y' : OperatorCalculus.Cx R} {X X' : LinearComplexDiagram A J}

abbrev Tens.near (t : Tens G φ Y X) : Near G (fun _ x => x) Y X := ⟨_, t.b, t.is, fun u => ⟨_, fun _ => rfl, t.nat u⟩⟩

theorem Tens.exists_map (s : Tens G φ Y X) (t : Tens G φ Y' X') (η : Y ⟶ Y') : ∃ F : ∀ c, X.obj c →ₗ[A] X'.obj c, (∀ c, IsHom 0 (F c)) ∧
    (∀ c c' (u : c ⟶ c') x, F c' (X.map u x) = X'.map u (F c x)) ∧ ∀ c n y f, F c (s.b c n y f) = t.b c n ((η.f n).hom y) f := by
  choose F h e using fun c => (s.is c).exists_map (t.is c) η .id fun _ _ => rfl
  exact ⟨F, h, fun c _ _ => (s.is c).ind (by simp [s.nat, t.nat, e]) (by simp +contextual), e⟩

theorem isMap_lin {B : Type} [CommGroup B] [Algebra (ZMod p) A] (β : B →* A) (F : ∀ c, X.obj c →ₗ[A] X'.obj c) (h : ∀ c, IsHom 0 (F c))
    (nat : ∀ c c' (u : c ⟶ c') x, F c' (X.map u x) = X'.map u (F c x)) : IsMap (𝟭 _) (X.cx p β) (X'.cx p β) 0 fun c => F c.1 :=
  ⟨⟨fun c => (F c.1).map_add, fun c => (h c.1).deg, fun u x => ((F _).map_smul _ _).trans (congrArg (β u.2 • ·) (nat _ _ u.1 x))⟩, fun c => (h c.1).comm⟩

variable (p j A) in
theorem p_pow [Algebra (ZMod (p ^ j)) A] : (p : A) ^ j = 0 := by
  rw [← Nat.cast_pow, ← map_natCast (algebraMap (ZMod (p ^ j)) A), ZMod.natCast_self, map_zero]

variable (p A) in
theorem pComplete [Algebra (ZMod p) A] : PComplete p A :=
  .of_isNilpotent ⟨1, by rw [pow_one, ← map_natCast (algebraMap (ZMod p) A), ZMod.natCast_self, map_zero]⟩

theorem IsThick.isUnit {B : Type} [CommGroup B] [Algebra (ZMod (p ^ j)) A'] {π : A' →+* A} {β' : B →* A'} {β} (h : IsThick p j π β' β) {a}
    (u : IsUnit (π a)) : IsUnit a := by
  obtain ⟨b, e⟩ := h.surj.exists.1 u.exists_right_inv
  obtain ⟨c, k⟩ := (h.ker (a * b - 1)).1 (by simp [e])
  have : IsNilpotent (a * b - 1) := ⟨j, by rw [k, mul_pow, p_pow, zero_mul]⟩
  exact isUnit_of_mul_isUnit_left (sub_add_cancel (a * b) 1 ▸ this.isUnit_add_one)

variable [IsFiniteZpModule p Γ]

include p in
theorem Tens.exists_red {φ' : R →+* Iwasawa A' Γ} {C : LinearComplexDiagram A' J} (s : Tens G φ' Y C) (t : Tens G φ Y X) {π : A' →+* A}
    (e : φ = (mapCoeff Γ π).comp φ') (c) : ∃ r : C.obj c →ₛₗ[π] X.obj c, IsHom 0 r ∧ ∀ n y f, r (s.b c n y f) = t.b c n y (π ∘ f) :=
  (s.is c).exists_map (t.is c) (𝟙 _) (π := π) ⟨⟨(π ∘ ·), fun _ _ => by ext; simp⟩, fun _ _ => by ext; simp⟩ fun _ _ => by subst e; exact G.act_coeff c π _ _

theorem Tens.base [PComplete p A] (t : Tens G φ Y X) (x : R →+* R') (ψ : R' →+* Iwasawa A Γ) (e : φ = ψ.comp x) :
    ∃ s : Tens G ψ ((OperatorCalculus.tens x).cx.obj Y) X, ∀ c n (r : R') y f, s.b c n (r • one x (Y.X n) y) f = t.b c n y (G.act A c (ψ r) f) := by
  subst e
  choose b h e using fun c => (t.is c).base (x := x) (ρ := (G.act A c).comp ψ)
  have k (c n) (r : R') (y f) : b c n (r • one x (Y.X n) y) f = t.b c n y (G.act A c (ψ r) f) := ((h c).bal ..).trans (e ..)
  exact ⟨⟨b, h, fun u n y f => tens_ind (fun r y => by rw [k, k, t.nat, G.act_map]) (fun _ _ a b => by simp only [map_add, LinearMap.add_apply, a, b]) y⟩, k⟩

variable (G j) in
structure Model [StableData p] [Stable p] [Pat.ChainData p] {O B K α : Type} [CommRing O] [PComplete p O] [CommGroup B] [SmallCategory K]
    [Algebra (ZMod p) A] [Algebra (ZMod (p ^ j)) A'] {Y : OperatorCalculus.Cx (Iwasawa O Γ)} (Z : α → End Y) (v : J ⥤ K) (π : A' →+* A) (β' : B →* A')
    (x : Pt O Γ A') {β : B →* A} (L : Pat.Layer p β K α) where
  C : LinearComplexDiagram A' J
  up : Tens G x.taylor Y C
  dn : Tens G (x.map π).taylor Y (L.X.comap v)
  r : ∀ c, C.obj c →ₛₗ[π] L.X.obj (v.obj c)
  r_b : ∀ c n y f, r c (up.b c n y f) = dn.b c n y (π ∘ f)
  op : ∀ a, ∃ (D : Type) (_ : Fintype D) (μ : D → Iwasawa O Γ) (Z' : D → (Y ⟶ Y)),
    (Z a).asHom - ∑ d, μ d • Z' d ∈ RingHom.ker (x.map π) • (⊤ : Submodule (Iwasawa O Γ) (Y ⟶ Y)) ∧
    ∀ c n y f, L.z a (v.obj c) (dn.b c n y f) = ∑ d, π (x (μ d)) • dn.b c n (((Z' d).f n).hom y) f
  integral : Pat.Integral (L.X.lift.comap (Pat.ix B v)) (C.cx (p ^ j) β') ((L.X.comap v).cx p β) (fun c => (r c.1).toAddMonoidHom) fun _ x => x
end

variable {G} {ι I κ κ' Λ : Type} {σ : ι → I} {R : I → Type} {A A' : ι → Type} [∀ a, CommRing (R a)] [∀ i, CommRing (A i)] [∀ i, CommRing (A' i)]
  [CommRing κ] [CommRing κ'] [CommRing Λ] {ξ : (∀ i, A i) →+* κ} {ξ' : (∀ i, A' i) →+* κ'} {π : ∀ i, A' i →+* A i} {ϖ : κ' →+* κ}
  {Y : ∀ a, OperatorCalculus.Cx (R a)} {X : ∀ i, LinearComplexDiagram (A i) J} {C : ∀ i, LinearComplexDiagram (A' i) J} {Q : ι → J → Type} {pr : ∀ i c, G.Q c → Q i c} {x : (∀ a, R a) →+* Λ}
  {φ : Λ →+* Iwasawa κ Γ}

theorem isUltraMap {B : ι → Type} {H : Type} [∀ i, CommGroup (B i)] [CommGroup H] [∀ i, Algebra (ZMod (p ^ j)) (A' i)] [Algebra (ZMod (p ^ j)) κ']
    {β : ∀ i, B i →* A i} {β' : ∀ i, B i →* A' i} {γ : H →* κ} {γ'} (th : IsThick p j ϖ γ' γ) (red : ∀ a, ϖ (ξ' a) = ξ fun i => π i (a i))
    (mon : ∀ (b : ∀ i, B i) c, ξ (fun i => β i (b i)) = γ c → ξ' (fun i => β' i (b i)) = γ' c) {E : LinearComplexDiagram κ' J}
    (F : ∀ c, (LinearComplexDiagram.pat ξ' C).obj c →ₗ[κ'] E.obj c) (h : ∀ c, IsHom 0 (F c)) (nat : ∀ c c' (u : c ⟶ c') x, F c' ((LinearComplexDiagram.pat ξ' C).map u x) = E.map u (F c x)) :
    Pat.IsUltraMap β γ ξ (fun i => (C i).cx (p ^ j) (β' i)) (E.cx (p ^ j) γ')
      fun c n => ((F c).comp (Pat.pat.mk ξ' (fun i => (C i).obj c) n)).toAddMonoidHom where
  deg c n x _ := by have := (h c).deg (Pat.pat.mk_mem n x); rwa [add_zero] at this
  comm c n x m := ((h c).comm _).trans (congrArg (F c) (by have := Pat.pat.d_mk (ξ := ξ') (M := fun i => (C i).obj c) m; rwa [add_sub_cancel_right] at this))
  nat {c c'} u b a e n x m := by
    show γ' a • E.map u (F c _) = _
    rw [← nat, ← map_smul, ← mon b a e]
    dsimp only
    rw [Pat.pat.map_mk _ _ m, ← LinearMap.map_smulₛₗ, add_zero]; rfl
  ultra c n (x : ∀ i, (C i).obj c) U e _ z := by
    classical
    let u (i) : A' i := if i ∈ U then 1 else 0
    have k : IsUnit (ξ' u) := th.isUnit (by simp [red, u, e])
    refine k.smul_eq_zero.1 ((((F c).comp (Pat.pat.mk ξ' (fun i => (C i).obj c) n)).map_smulₛₗ u x).symm.trans ?_)
    rw [show u • x = 0 by ext i; simpa [u] using z i, map_zero]

structure Tens.IsTensorPatch (t : Tens G φ (ArtinAllFields.Pat.pat x Y) (LinearComplexDiagram.pat ξ X)) (s : ∀ i, Near G (pr i) (Y (σ i)) (X i)) : Prop where
  eq : ∀ c n (y : ∀ a, (Y a).X n) (v : ∀ i, Q i c → A i), (Pat.pat.mk ξ (fun i => (X i).obj c) (-n) fun i => (s i).b c n (y (σ i)) (v i)) =
    t.b c n (one x ((OperatorCalculus.pi Y).X n) y) fun q => ξ fun i => v i (pr i c q)
  gen : ∀ c (N : Submodule κ ((LinearComplexDiagram.pat ξ X).obj c)), (∀ n (y : ∀ a, (Y a).X n) (v : ∀ i, Q i c → A i),
    (Pat.pat.mk ξ (fun i => (X i).obj c) (-n) fun i => (s i).b c n (y (σ i)) (v i)) ∈ N) → ∀ z, z ∈ N

theorem Tens.IsTensorPatch.op {t : Tens G φ (ArtinAllFields.Pat.pat x Y) (LinearComplexDiagram.pat ξ X)} {s : ∀ i, Near G (pr i) (Y (σ i)) (X i)} (h : t.IsTensorPatch s) (c)
    (w : ∀ i, Module.End (A i) ((X i).obj c)) {D : Type} [Fintype D] (sc : D → ∀ i, A i) (z : D → ∀ a, Y a ⟶ Y a)
    (e : ∀ i n y f, w i ((s i).b c n y f) = ∑ d, sc d i • (s i).b c n (((z d _).f n).hom y) f) (n y f) :
    Pat.pat.map ξ 0 w (t.b c n y f) = ∑ d, ξ (sc d) • t.b c n (((ArtinAllFields.Pat.patchedMap x (z d)).f n).hom y) f := by
  choose F _ _ k using fun d => t.exists_map t (ArtinAllFields.Pat.patchedMap x (z d))
  refine Eq.trans (h.gen c ((Pat.pat.map ξ 0 w).eqLocus (∑ d, ξ (sc d) • F d c)) (fun n y v => ?_) _)
    (by simp only [LinearMap.sum_apply, LinearMap.smul_apply, k])
  rw [LinearMap.mem_eqLocus, Pat.pat.map_mk _ _ fun i => ((s i).is c).deg .., h.eq, add_zero]
  simp only [e, LinearMap.sum_apply, LinearMap.smul_apply, k]
  rw [← Finset.sum_fn, map_sum]
  exact Finset.sum_congr rfl fun d _ => ((Pat.pat.mk ξ (fun i => (X i).obj c) (-n)).map_smulₛₗ (sc d) _).trans
    (congrArg _ (h.eq c n (fun a => ((z d a).f n).hom (y a)) v))

variable [IsFiniteZpModule p Γ]

include p in
theorem Tens.IsTensorPatch.red {φ'} {t' : Tens G φ' (ArtinAllFields.Pat.pat x Y) (LinearComplexDiagram.pat ξ' C)} {s' : ∀ i, Near G (pr i) (Y (σ i)) (C i)} (h' : t'.IsTensorPatch s')
    {t : Tens G φ (ArtinAllFields.Pat.pat x Y) (LinearComplexDiagram.pat ξ X)} {s : ∀ i, Near G (pr i) (Y (σ i)) (X i)} (h : t.IsTensorPatch s) (eφ : φ = (mapCoeff Γ ϖ).comp φ')
    (red : ∀ a, ϖ (ξ' a) = ξ fun i => π i (a i)) (c) (r : ∀ i, (C i).obj c →ₛₗ[π i] (X i).obj c)
    (e : ∀ i n y f, r i ((s' i).b c n y f) = (s i).b c n y (π i ∘ f)) : ∃ F : (LinearComplexDiagram.pat ξ' C).obj c →ₛₗ[ϖ] (LinearComplexDiagram.pat ξ X).obj c,
    (∀ n y f, F (t'.b c n y f) = t.b c n y (ϖ ∘ f)) ∧ ∀ n (z : ∀ i, (C i).obj c), (∀ i, z i ∈ DifferentialGrading.X n) →
      F (Pat.pat.mk ξ' _ n z) = Pat.pat.mk ξ (fun i => (X i).obj c) n fun i => r i (z i) := by
  obtain ⟨F, k⟩ : ∃ F : (LinearComplexDiagram.pat ξ' C).obj c →ₛₗ[ϖ] (LinearComplexDiagram.pat ξ X).obj c, ∀ n (z : ∀ i, (C i).obj c), (∀ i, z i ∈ DifferentialGrading.X n) →
      F (Pat.pat.mk ξ' _ n z) = Pat.pat.mk ξ (fun i => (X i).obj c) n fun i => r i (z i) := by
    let _ : Module κ' (Patched ξ fun i => (X i).obj c) := .compHom _ ϖ
    obtain ⟨F, k⟩ := Pat.pat.exists_lift (ξ := ξ') (M := fun i => (C i).obj c) (V := Patched ξ fun i => (X i).obj c) fun n =>
      ⟨⟨fun z => Pat.pat.mk ξ (fun i => (X i).obj c) n fun i => r i (z i), fun _ _ => by rw [← map_add]; congr 1; ext; simp⟩,
        fun a z => show Pat.pat.mk ξ (fun i => (X i).obj c) n _ = ϖ (ξ' a) • Pat.pat.mk ξ (fun i => (X i).obj c) n _ by
          rw [red, ← LinearMap.map_smulₛₗ]; congr 1; ext; simp⟩
    exact ⟨⟨F.toAddHom, F.map_smul⟩, k⟩
  obtain ⟨F', -, k'⟩ := t'.exists_red t eφ c
  refine ⟨F, fun n y f => Eq.trans (h'.gen c (F.eqLocus F') (fun n y v => ?_) _) (k' ..), k⟩
  rw [LinearMap.mem_eqLocus, k _ _ fun i => ((s' i).is c).deg .., h'.eq, k']
  simp only [e, h.eq, Function.comp_def, red]

variable (ξ x φ Y) in
theorem exists_patched_tensor [PComplete p κ] (inj : Function.Injective σ) (s : ∀ i, Near G (pr i) (Y (σ i)) (X i))
    (fp : ∀ c, ∃ (α β : Type) (_ : Fintype α) (_ : Fintype β) (U : Set ι), Large ξ U ∧ ∀ i ∈ U, Function.Bijective (pr i c) ∧ HasPresentation α β ((s i).ρ c))
    (act : ∀ c r (v : ∀ i, Q i c → A i) q, G.act κ c (φ (x r)) (fun q => ξ fun i => v i (pr i c q)) q =
      ξ fun i => (s i).ρ c (r (σ i)) (v i) (pr i c q)) : ∃ t : Tens G φ (ArtinAllFields.Pat.pat x Y) (LinearComplexDiagram.pat ξ X), t.IsTensorPatch s := by
  choose α β _ _ U hU fp using fp
  choose b₀ h₀ sp e₀ using fun c => isTens_pi inj (fun i => (s i).is c) (π := fun i => .funLeft (A i) (A i) (pr i c)) (hU c)
    (fun i m => (fp c i m).1.comp_right) (fun i m => (fp c i m).2) (ρ' := ((G.act κ c).comp φ).comp x) fun r v => funext (act c r v)
  choose b h e using fun c => (h₀ c).base
  have eq (c n) (y : ∀ a, (Y a).X n) (v) := ((e c n y _).trans (e₀ c n y v)).symm
  have gen (c) (N : Submodule κ ((LinearComplexDiagram.pat ξ X).obj c)) (k : ∀ n (y : ∀ a, (Y a).X n) (v : ∀ i, Q i c → A i),
      (Pat.pat.mk ξ (fun i => (X i).obj c) (-n) fun i => (s i).b c n (y (σ i)) (v i)) ∈ N) : ∀ z, z ∈ N :=
    (h₀ c).ind (fun n y v => (sp c).ge.trans ((Submodule.span_le (p := N.comap (b₀ c n y))).2
      (Set.range_subset_iff.2 fun v => show _ ∈ N from e₀ c n y v ▸ k n y v)) trivial) fun _ _ => N.add_mem
  refine ⟨⟨b, h, fun {c c'} u n y f => ?_⟩, eq, gen⟩
  obtain ⟨F, -, k⟩ := (h c).exists_map (h c') (𝟙 _) (.funLeft κ κ (G.map u)) fun _ _ => G.act_map ..
  choose m hm nat using fun i => (s i).nat u
  refine Eq.trans (gen c ((Pat.pat.map ξ 0 fun i => (X i).map u).eqLocus F) (fun n y v => ?_) _) (k ..)
  rw [LinearMap.mem_eqLocus, Pat.pat.map_mk _ _ fun i => ((s i).is c).deg .., eq, k, add_zero]
  simp only [nat, eq]
  exact congrArg _ (funext fun q => congrArg ξ (funext fun i => congrArg (v i) (hm i q).symm))

end ArtinAllFields.SphereSpectrum.Lim
