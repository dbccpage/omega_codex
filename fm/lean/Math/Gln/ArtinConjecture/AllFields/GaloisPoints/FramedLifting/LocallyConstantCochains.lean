import Gln.ArtinConjecture.SolubleLayers.SelmerGroups.Duality.LimitFields
import Gln.ArtinConjecture.SolubleLayers.SelmerGroups.Representations.Basic
noncomputable section
namespace ArtinAllFields.Gal.Framed
open ArtinSoluble DiscreteCohomology Dual Filter Topology
variable {p : ℕ} {K : LimitField p} {S T : Set (Place p)} {α β γ : Type}

def IsLocallyConstantOfLevel (T : Set (Place p)) (k : K.toSubgroup → α) : Prop := ∃ U : OpenNormalSubgroup (𝔾 p),
  ∀ u : K.toSubgroup, (u : 𝔾 p) ∈ U ∨ u ∈ inertiaOff K.toSubgroup T → ∀ a, k (a * u) = k a

structure Sm₂ (T : Set (Place p)) (f : K.toSubgroup → K.toSubgroup → α) : Prop where
  left : IsLocallyConstantOfLevel T f
  right : IsLocallyConstantOfLevel T fun b a => f a b

variable {k : K.toSubgroup → α} {k' : K.toSubgroup → β} {f : K.toSubgroup → K.toSubgroup → α}
  {f' : K.toSubgroup → K.toSubgroup → β}

theorem IsLocallyConstantOfLevel.const (a : α) : IsLocallyConstantOfLevel T fun _ : K.toSubgroup => a := ⟨default, fun _ _ _ => rfl⟩

theorem IsLocallyConstantOfLevel.comp (h : IsLocallyConstantOfLevel T k) (φ : α → β) : IsLocallyConstantOfLevel T fun a => φ (k a) := h.imp fun _ h u hu a => congrArg φ (h u hu a)

theorem IsLocallyConstantOfLevel.comp₂ (h : IsLocallyConstantOfLevel T k) (h' : IsLocallyConstantOfLevel T k') (φ : α → β → γ) : IsLocallyConstantOfLevel T fun a => φ (k a) (k' a) :=
  let ⟨U, h⟩ := h; let ⟨V, h'⟩ := h'
  ⟨U ⊓ V, fun u hu a => congrArg₂ φ (h u (hu.imp_left (·.1)) a) (h' u (hu.imp_left (·.2)) a)⟩

theorem IsLocallyConstantOfLevel.congr {k' : K.toSubgroup → α} (h : IsLocallyConstantOfLevel T k) (e : ∀ a, k' a = k a) : IsLocallyConstantOfLevel T k' := funext e ▸ h

theorem IsLocallyConstantOfLevel.mono (h : IsLocallyConstantOfLevel S k) (l : S ⊆ T) : IsLocallyConstantOfLevel T k := h.imp fun _ h u hu => h u (hu.imp_right (inertiaOff_anti l ·))

theorem Sm₂.comp₂ (h : Sm₂ T f) (h' : Sm₂ T f') (φ : α → β → γ) : Sm₂ T fun a b => φ (f a b) (f' a b) :=
  ⟨h.1.comp₂ h'.1 fun s t b => φ (s b) (t b), h.2.comp₂ h'.2 fun s t b => φ (s b) (t b)⟩

theorem Sm₂.comp (h : Sm₂ T f) (φ : α → β) : Sm₂ T fun a b => φ (f a b) := h.comp₂ h fun a _ => φ a

theorem IsLocallyConstantOfLevel.fst (h : IsLocallyConstantOfLevel T k) : Sm₂ T fun a _ => k a := ⟨h.comp fun s _ => s, .const _⟩
theorem IsLocallyConstantOfLevel.snd (h : IsLocallyConstantOfLevel T k) : Sm₂ T fun _ b => k b := ⟨.const _, h.comp fun s _ => s⟩

theorem IsLocallyConstantOfLevel.mul (h : IsLocallyConstantOfLevel T k) (hT : IsStable K T) : Sm₂ T fun a b => k (a * b) := by
  obtain ⟨U, h⟩ := h
  refine ⟨⟨U, fun u hu a => funext fun b => ?_⟩, ⟨U, fun u hu b => funext fun a => ?_⟩⟩
  · refine (congrArg k (by group)).trans (h (b⁻¹ * u * b⁻¹⁻¹) (hu.imp (fun h => U.isNormal'.conj_mem _ h _) ?_) (a * b))
    exact fun ⟨w, hw, hu⟩ => ⟨(b⁻¹ : K.toSubgroup).1 • w, mt (hT.smul_mem_iff b⁻¹.2).1 hw, Place.conj_mem_I_smul.2 hu⟩
  · exact (congrArg k (mul_assoc ..).symm).trans (h u hu _)

theorem IsLocallyConstantOfLevel.unr (h : IsLocallyConstantOfLevel T k) {u} (hu : u ∈ inertiaOff K.toSubgroup T) (a) : k (a * u) = k a :=
  h.elim fun _ h => h u (.inr hu) a

theorem IsLocallyConstantOfLevel.smoothOn (h : IsLocallyConstantOfLevel T k) (H : Subgroup (𝔾 p)) : SmoothOn H k := h.imp fun _ h a u _ _ hu => h u (.inl hu) a

theorem Sm₂.smoothOn (h : Sm₂ T f) (H : Subgroup (𝔾 p)) : SmoothOn₂ H f :=
  let ⟨⟨U, h⟩, ⟨V, h'⟩⟩ := h
  ⟨U ⊓ V, fun a b u v _ _ _ _ hu hv => (congrFun (h u (.inl hu.1) a) _).trans (congrFun (h' v (.inl hv.2) b) a)⟩

theorem Sm₂.unram (h : Sm₂ T f) (H : Subgroup (𝔾 p)) {w} (hw : w ∉ T) : Unram2 H w f :=
  fun a b _ _ _ hj => ⟨congrFun (h.1.unr ⟨w, hw, hj⟩ a) b, congrFun (h.2.unr ⟨w, hw, hj⟩ b) a⟩

theorem IsLocallyConstantOfLevel.of (h : SmoothOn ⊤ k) (l : ∀ w ∉ T, ∀ a j : K.toSubgroup, (j : 𝔾 p) ∈ w.I → k (a * j) = k a) : IsLocallyConstantOfLevel T k :=
  h.imp fun _ h u hu a => hu.elim (h a u trivial trivial) fun ⟨w, hw, hu⟩ => l w hw a u hu

theorem IsLocallyConstantOfLevel.isLocallyConstant (h : IsLocallyConstantOfLevel T k) : IsLocallyConstant k := by
  obtain ⟨U, h⟩ := h
  refine (IsLocallyConstant.iff_exists_open _).2 fun a => ⟨{b | ((a⁻¹ * b : K.toSubgroup) : 𝔾 p) ∈ U},
    U.isOpen'.preimage (by fun_prop), by simp, fun b hb => by simpa using h _ (.inl hb) a⟩

theorem IsLocallyConstantOfLevel.eventually (h : IsLocallyConstantOfLevel T k) {l : Filter β} (P : α → β → Prop) (e : ∀ a, ∀ᶠ d in l, P (k a) d) :
    ∀ᶠ d in l, ∀ a, P (k a) d :=
  ((h.isLocallyConstant.range_finite.eventually_all (p := P)).2 (Set.forall_mem_range.2 e)).mono
    fun _ => Set.forall_mem_range.1

theorem smooth_of_trivial_on_inertiaOff {M : Type} [Monoid M] (ρ : K.toSubgroup →* M) (h : ∀ᶠ g in 𝓝 1, ρ g = 1)
    (l : ∀ g ∈ inertiaOff K.toSubgroup T, ρ g = 1) : IsLocallyConstantOfLevel T ρ := by
  obtain ⟨V, hV, s⟩ := (mem_nhds_subtype _ _ _).1 h
  obtain ⟨U, hU⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one isOpen_interior
    (mem_interior_iff_mem_nhds.2 hV)
  refine ⟨U, fun u hu a => ?_⟩
  rw [map_mul, show ρ u = 1 from hu.elim (fun hu => s (interior_subset (s := V) (hU hu))) (l u), mul_one]

theorem IsLocallyConstantOfLevel.eq_one {M : Type} [Monoid M] {ρ : K.toSubgroup →* M} (h : IsLocallyConstantOfLevel T ρ) {u} (hu : u ∈ inertiaOff K.toSubgroup T) :
    ρ u = 1 := by simpa using h.unr hu 1

variable {R M : Type} [Ring R] [AddCommGroup M] [Module R M] {ρ : Representation R K.toSubgroup M}

theorem IsLocallyConstantOfLevel.trivialOn (h : IsLocallyConstantOfLevel T ρ) {w} (hw : w ∉ T) : TrivialOn ρ w.I := fun _ hg _ => by rw [h.eq_one ⟨w, hw, hg⟩]; rfl

theorem IsLocallyConstantOfLevel.smooth (h : IsLocallyConstantOfLevel T ρ) : Smooth ρ := fun m => h.imp fun _ h g hg => by
  simpa using LinearMap.congr_fun (h g (.inl hg) 1) m

theorem sm_of_mem_Z1S {y} (h : y ∈ Z1S ρ T) : IsLocallyConstantOfLevel T y :=
  .of h.1.1 fun w hw a j hj => by rw [h.1.2 a j trivial trivial, h.2 w hw j hj, map_zero, add_zero]

end ArtinAllFields.Gal.Framed
