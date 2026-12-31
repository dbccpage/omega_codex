import Gln.ArtinConjecture.SolubleLayers.FittingIdeals.Complexes.Defs
noncomputable section
namespace ArtinSoluble.R
variable {A : Type} [CommRing A] {G : Type} [Group G] {ι : Type} [Preorder ι]

structure Dir (ι : Type) [Preorder ι] where
  set : Set ι
  nonempty : set.Nonempty
  directed : ∀ {L L'}, L ∈ set → L' ∈ set → ∃ L'' ∈ set, L ≤ L'' ∧ L' ≤ L''

instance (T : Dir ι) : Nonempty T.set := T.nonempty.to_subtype
instance (T : Dir ι) : IsDirectedOrder T.set := ⟨fun a b => let ⟨c, h, r⟩ := T.directed a.2 b.2; ⟨⟨c, h⟩, r⟩⟩

namespace Sys
open Classical
variable (M : Sys A G ι) (T : Dir ι) {N P : Sys A G ι} {L L' : ι} {W : Type} [AddCommGroup W] [Module A W]

theorem exists_lim : ∃ (V : ModuleCat.{0} A) (of : ∀ L, M.obj L →ₗ[A] V), (∀ v, ∃ L ∈ T.set, ∃ x, of L x = v) ∧
    (∀ {L L'}, L ∈ T.set → L' ∈ T.set → ∀ (h : L ≤ L') x, of L' (M.res h x) = of L x) ∧
    (∀ {L}, L ∈ T.set → ∀ x, of L x = 0 → ∃ L' ∈ T.set, ∃ h : L ≤ L', M.res h x = 0) ∧
    ∀ (W : Type) [AddCommGroup W] [Module A W] (f : ∀ L, M.obj L →ₗ[A] W),
      (∀ {L L'}, L ∈ T.set → L' ∈ T.set → ∀ (h : L ≤ L') x, f L' (M.res h x) = f L x) →
      ∃ φ : V →ₗ[A] W, ∀ L ∈ T.set, ∀ x, φ (of L x) = f L x := by
  let r : ∀ L L' : T.set, L ≤ L' → M.obj L →ₗ[A] M.obj L' := fun _ _ h => M.res h
  have : DirectedSystem (fun L : T.set => M.obj L) (r · · ·) := ⟨fun _ => M.res_refl, fun _ _ _ h h' => M.res_res h h'⟩
  refine ⟨.of A (Module.DirectLimit (fun L : T.set => M.obj L) r),
    fun L => if h : L ∈ T.set then Module.DirectLimit.of A T.set (fun L => M.obj L) r ⟨L, h⟩ else 0, fun v => ?_,
    fun {L L'} hL hL' h x => ?_, fun hL x hx => ?_, fun W _ _ f hf => ?_⟩
  · obtain ⟨L, x, rfl⟩ := Module.DirectLimit.exists_of v
    exact ⟨L, L.2, x, by simp⟩
  · simp only [hL, hL', dite_true]
    exact Module.DirectLimit.of_f (f := r) (i := ⟨L, hL⟩) (j := ⟨L', hL'⟩) (hij := h)
  · simp only [hL, dite_true] at hx
    obtain ⟨L', h, e⟩ := Module.DirectLimit.of.zero_exact hx
    exact ⟨L', L'.2, h, e⟩
  · exact ⟨Module.DirectLimit.lift A T.set _ r (fun L => f L) fun L L' h => hf L.2 L'.2 h, fun L hL x => by simp [hL]⟩

def lim : Type := (M.exists_lim T).choose
instance : AddCommGroup (M.lim T) := (M.exists_lim T).choose.isAddCommGroup
instance : Module A (M.lim T) := (M.exists_lim T).choose.isModule
def of : ∀ L, M.obj L →ₗ[A] M.lim T := (M.exists_lim T).choose_spec.choose

variable {T}
theorem exists_of (v : M.lim T) : ∃ L ∈ T.set, ∃ x, M.of T L x = v := (M.exists_lim T).choose_spec.choose_spec.1 v
theorem of_res (hL : L ∈ T.set) (hL' : L' ∈ T.set) (h : L ≤ L') (x) : M.of T L' (M.res h x) = M.of T L x :=
  (M.exists_lim T).choose_spec.choose_spec.2.1 hL hL' h x
theorem of_eq_zero (hL : L ∈ T.set) {x} : M.of T L x = 0 ↔ ∃ L' ∈ T.set, ∃ h : L ≤ L', M.res h x = 0 :=
  ⟨(M.exists_lim T).choose_spec.choose_spec.2.2.1 hL x, fun ⟨_, hL', h, e⟩ => by rw [← M.of_res hL hL' h, e, map_zero]⟩
theorem exists_desc (f : ∀ L, M.obj L →ₗ[A] W)
    (hf : ∀ {L L'}, L ∈ T.set → L' ∈ T.set → ∀ (h : L ≤ L') x, f L' (M.res h x) = f L x) :
    ∃ φ : M.lim T →ₗ[A] W, ∀ L ∈ T.set, ∀ x, φ (M.of T L x) = f L x :=
  (M.exists_lim T).choose_spec.choose_spec.2.2.2 W f hf

theorem of_eq_of (hL : L ∈ T.set) {x y} : M.of T L x = M.of T L y ↔ ∃ L' ∈ T.set, ∃ h : L ≤ L', M.res h x = M.res h y := by
  simpa [sub_eq_zero] using M.of_eq_zero hL (x := x - y)
theorem exists_of_ge (hL : L ∈ T.set) (v : M.lim T) : ∃ L' ∈ T.set, L ≤ L' ∧ ∃ x, M.of T L' x = v := by
  obtain ⟨L', hL', x, rfl⟩ := M.exists_of v
  obtain ⟨L'', h, a, b⟩ := T.directed hL hL'
  exact ⟨L'', h, a, _, M.of_res hL' h b x⟩
theorem exists_of_finset (s : Finset (M.lim T)) : ∃ L ∈ T.set, ∀ v ∈ s, ∃ x, M.of T L x = v := by
  induction s using Finset.induction_on with
  | empty => exact T.nonempty.imp fun _ h => ⟨h, by simp⟩
  | insert v s _ ih =>
    obtain ⟨L, hL, ih⟩ := ih
    obtain ⟨L', hL', h, hv⟩ := M.exists_of_ge hL v
    exact ⟨L', hL', (Finset.forall_mem_insert _ _ _).2 ⟨hv, fun w hw =>
      let ⟨x, e⟩ := ih w hw; ⟨_, (M.of_res hL hL' h x).trans e⟩⟩⟩
@[elab_as_elim] theorem lim_induction {M : Sys A G ι} {motive : M.lim T → Prop} (v : M.lim T)
    (of : ∀ L ∈ T.set, ∀ x, motive (M.of T L x)) : motive v := by
  obtain ⟨L, hL, x, rfl⟩ := M.exists_of v
  exact of L hL x

variable (T) in
theorem exists_limρ : ∃ ρ : Representation A G (M.lim T), ∀ g, ∀ L ∈ T.set, ∀ x, ρ g (M.of T L x) = M.of T L (M.ρ L g x) := by
  choose ρ hρ using fun g => M.exists_desc (T := T) (fun L => M.of T L ∘ₗ M.ρ L g)
    fun hL hL' h x => by simp [← M.res_ρ, M.of_res hL hL']
  exact ⟨⟨⟨ρ, LinearMap.ext fun v => lim_induction v fun L hL x => by simp [hρ _ L hL]⟩,
    fun a b => LinearMap.ext fun v => lim_induction v fun L hL x => by simp [hρ _ L hL]⟩, hρ⟩

variable (T) in
def limρ : Representation A G (M.lim T) := (M.exists_limρ T).choose
theorem limρ_of (hL : L ∈ T.set) (g x) : M.limρ T g (M.of T L x) = M.of T L (M.ρ L g x) :=
  (M.exists_limρ T).choose_spec g L hL x

theorem exists_subtowerLimitMap {T' : Dir ι} (h : T.set ⊆ T'.set) :
    ∃ φ : M.lim T →ₗ[A] M.lim T', ∀ L ∈ T.set, ∀ x, φ (M.of T L x) = M.of T' L x :=
  M.exists_desc _ fun hL hL' => M.of_res (h hL) (h hL')
def subtowerLimitMap {T' : Dir ι} (h : T.set ⊆ T'.set) : M.lim T →ₗ[A] M.lim T' := (M.exists_subtowerLimitMap h).choose
theorem subtowerLimitMap_of {T' : Dir ι} (h : T.set ⊆ T'.set) (hL : L ∈ T.set) (x) : M.subtowerLimitMap h (M.of T L x) = M.of T' L x :=
  (M.exists_subtowerLimitMap h).choose_spec L hL x
theorem subtowerLimitMap_action {T' : Dir ι} (h : T.set ⊆ T'.set) (g v) : M.subtowerLimitMap h (M.limρ T g v) = M.limρ T' g (M.subtowerLimitMap h v) :=
  lim_induction v fun L hL x => by simp [limρ_of, subtowerLimitMap_of, hL, h hL]

namespace Hom
variable {M} (f : M.Hom N)

variable (T) in
theorem exists_lim : ∃ φ : M.lim T →ₗ[A] N.lim T, ∀ L ∈ T.set, ∀ x, φ (M.of T L x) = N.of T L (f.app L x) :=
  M.exists_desc (fun L => N.of T L ∘ₗ f.app L) fun hL hL' h x => by simp [f.app_res, N.of_res hL hL']
variable (T) in
def lim : M.lim T →ₗ[A] N.lim T := (f.exists_lim T).choose
theorem lim_of (hL : L ∈ T.set) (x) : f.lim T (M.of T L x) = N.of T L (f.app L x) := (f.exists_lim T).choose_spec L hL x
theorem lim_ρ (g v) : f.lim T (M.limρ T g v) = N.limρ T g (f.lim T v) :=
  lim_induction v fun L hL x => by simp [limρ_of, lim_of, hL, f.app_ρ]
theorem lim_subtowerLimitMap {T' : Dir ι} (h : T.set ⊆ T'.set) (v) : f.lim T' (M.subtowerLimitMap h v) = N.subtowerLimitMap h (f.lim T v) :=
  lim_induction v fun L hL x => by simp [lim_of, subtowerLimitMap_of, hL, h hL]

theorem lim_surjective (hf : ∀ L, Function.Surjective (f.app L)) : Function.Surjective (f.lim T) := fun v =>
  lim_induction v fun L hL x => let ⟨y, e⟩ := hf L x; ⟨M.of T L y, by rw [f.lim_of hL, e]⟩
theorem exists_of_lim_eq_zero {v} (hv : f.lim T v = 0) : ∃ L ∈ T.set, ∃ x, f.app L x = 0 ∧ M.of T L x = v := by
  obtain ⟨L, hL, x, rfl⟩ := M.exists_of v
  rw [f.lim_of hL, N.of_eq_zero hL] at hv
  obtain ⟨L', hL', h, e⟩ := hv
  exact ⟨L', hL', M.res h x, by rw [f.app_res, e], M.of_res hL hL' h x⟩
theorem lim_injective (hf : ∀ L, Function.Injective (f.app L)) : Function.Injective (f.lim T) := by
  refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
  obtain ⟨L, hL, x, e, rfl⟩ := f.exists_of_lim_eq_zero hv
  rw [(injective_iff_map_eq_zero _).1 (hf L) x e, map_zero]
theorem lim_exact (f' : N.Hom P) (hf : ∀ L, Function.Exact (f.app L) (f'.app L)) : Function.Exact (f.lim T) (f'.lim T) := by
  refine fun v => ⟨fun hv => ?_, ?_⟩
  · obtain ⟨L, hL, x, e, rfl⟩ := f'.exists_of_lim_eq_zero hv
    obtain ⟨y, rfl⟩ := (hf L x).1 e
    exact ⟨_, f.lim_of hL y⟩
  · rintro ⟨w, rfl⟩
    exact lim_induction w fun L hL x => by simp [lim_of, hL, (hf L).apply_apply_eq_zero]

def kerι : f.ker.Hom M := ⟨fun _ => Submodule.subtype _, fun _ _ => rfl, fun _ _ => rfl⟩
theorem kerι_of (hL : L ∈ T.set) (x) : f.kerι.lim T (f.ker.of T L x) = M.of T L x.1 := f.kerι.lim_of hL x
theorem kerι_injective : Function.Injective (f.kerι.lim T) := f.kerι.lim_injective fun _ => Subtype.val_injective
theorem kerι_exact : Function.Exact (f.kerι.lim T) (f.lim T) := f.kerι.lim_exact f fun _ => LinearMap.exact_subtype_ker_map _
end Hom
end Sys

namespace Cplx
variable (X : Cplx A G ι) (T : Dir ι)

abbrev V : Type := X.d0.ker.lim T
abbrev ρV : Representation A G (X.V T) := X.d0.ker.limρ T

def Acyclic : Prop := ∀ L ∈ T.set, ∀ x, X.d1.app L x = 0 → ∃ L' ∈ T.set, ∃ (h : L ≤ L') (y : _), X.d0.app L' y = X.C1.res h x

theorem acyclic_iff : X.Acyclic T ↔ Function.Exact (X.d0.lim T) (X.d1.lim T) := by
  refine ⟨fun hX v => ⟨fun hv => ?_, ?_⟩, fun hX L hL x hx => ?_⟩
  · obtain ⟨L, hL, x, e, rfl⟩ := X.d1.exists_of_lim_eq_zero hv
    obtain ⟨L', hL', h, y, e⟩ := hX L hL x e
    exact ⟨X.C0.of T L' y, by rw [X.d0.lim_of hL', e, X.C1.of_res hL hL']⟩
  · rintro ⟨w, rfl⟩
    exact Sys.lim_induction w fun L hL x => by simp [Sys.Hom.lim_of, hL, X.dd]
  · obtain ⟨w, hw⟩ := (hX (X.C1.of T L x)).1 (by simp [Sys.Hom.lim_of, hL, hx])
    obtain ⟨L', hL', h, y, rfl⟩ := X.C0.exists_of_ge hL w
    rw [X.d0.lim_of hL', ← X.C1.of_res hL hL' h, X.C1.of_eq_of hL'] at hw
    obtain ⟨L'', hL'', h', e⟩ := hw
    exact ⟨L'', hL'', h.trans h', X.C0.res h' y, by rw [X.d0.app_res, e, X.C1.res_res]⟩

def Infl {F : Frame G} (X : Cplx A G F.ι) (T : Dir F.ι) (B : F.ι) (h : G → X.V T) (z : X.d1.ker.obj B) : Prop :=
  ∃ L ∈ T.set, F.Bot B L ∧ ∃ (l : B ≤ L) (a : X.C0.obj L), X.d0.app L a = X.C1.res l z.1 ∧
    ∀ g ∈ F.grp B, X.d0.kerι.lim T (h g) = X.C0.of T L (X.C0.ρ L g a - a)

end Cplx
end ArtinSoluble.R
