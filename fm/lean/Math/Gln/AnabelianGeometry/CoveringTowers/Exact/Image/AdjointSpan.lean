import Gln.AnabelianGeometry.CoveringTowers.Exact.Image.Denominators
import Gln.AnabelianGeometry.CoveringTowers.Exact.Image.Razmyslov
import Gln.AnabelianGeometry.CoveringTowers.Exact.Image.TraceRing

set_option autoImplicit false

noncomputable section

namespace MainClauses.AnabelianReciprocity.Tower.Exact.Image

open First

variable {p g : ℕ} [Fact p.Prime] {G : ProfiniteGrp.{0}} {ρ : FullRepresentation p g G}
  {Φ : Extension (SurfaceGroup p g) G}

local notation "Λ" => Iwasawa p (Layer (Extension.kernel Φ))
local notation "𝔞" => Iwasawa.augmentationIdeal p (Layer (Extension.kernel Φ))

variable {M : Model Φ} (B : M.Pairing ρ) (C : Subgroup Φ.group)

local notation "𝓔" => Module.End Λ (Crowell.module (Model.complex M))

namespace AdjointSpan

def closedSpan : AddSubgroup (𝓔 → 𝓔) where
  carrier := {f | ∀ n : ℕ, ∃ ψ ∈ AddSubgroup.closure ((fun e => ⇑(M.conj e)) '' C), ∀ x,
    f (lieProjection B x) - ψ (lieProjection B x) ∈ (Ideal.span {(p : Λ)} ⊔ 𝔞 ^ n) • (⊤ : Submodule Λ 𝓔)}
  zero_mem' _ := ⟨0, zero_mem _, by simp⟩
  add_mem' hf hf' n := by
    obtain ⟨ψ, hψ, e⟩ := hf n
    obtain ⟨ψ', hψ', e'⟩ := hf' n
    exact ⟨_, add_mem hψ hψ', fun x => by simpa only [Pi.add_apply, add_sub_add_comm] using add_mem (e x) (e' x)⟩
  neg_mem' hf n := by
    obtain ⟨ψ, hψ, e⟩ := hf n
    exact ⟨_, neg_mem hψ, fun x => by simpa only [Pi.neg_apply, neg_sub'] using neg_mem (e x)⟩

def conductor : Submodule Λ (𝓔 → 𝓔) where
  carrier := {f | ∀ a : Λ, (fun x => lieProjection B (a • f x)) ∈ closedSpan B C}
  zero_mem' _ := by simp [← Pi.zero_def]
  add_mem' hf hf' a := by simpa [Pi.add_def] using add_mem (hf a) (hf' a)
  smul_mem' c _ hf a := by simpa [mul_smul] using hf (a * c)

theorem nsmul_mem (n : ℕ) (x : 𝓔) : p • x ∈ (Ideal.span {(p : Λ)} ⊔ 𝔞 ^ n) • (⊤ : Submodule Λ 𝓔) := by
  rw [← Nat.cast_smul_eq_nsmul Λ]
  exact Submodule.smul_mem_smul (Ideal.mem_sup_left (Ideal.mem_span_singleton_self _)) trivial

theorem conj_mem (e : Φ.group) {n : ℕ} {x : 𝓔} (hx : x ∈ (Ideal.span {(p : Λ)} ⊔ 𝔞 ^ n) • (⊤ : Submodule Λ 𝓔)) :
    M.conj e x ∈ (Ideal.span {(p : Λ)} ⊔ 𝔞 ^ n) • (⊤ : Submodule Λ 𝓔) := by
  have : (Ideal.span {(p : Λ)} ⊔ 𝔞 ^ n).map (Iwasawa.map p (layerAction Φ e)) ≤ Ideal.span {(p : Λ)} ⊔ 𝔞 ^ n := by
    rw [Ideal.map_sup, Ideal.map_pow, Ideal.map_span, Set.image_singleton, map_natCast]
    refine sup_le_sup_left (Ideal.pow_right_mono (Ideal.map_le_iff_le_comap.2 fun a ha => ?_) n) _
    exact (Iwasawa.augmentation_map _ a).trans ha
  refine Submodule.smul_induction_on hx (fun a ha y _ => ?_) fun _ _ hy hz => by simpa using add_mem hy hz
  rw [M.conj_smul]
  exact Submodule.smul_mem_smul (this (Ideal.mem_map_of_mem _ ha)) trivial

variable {B C}

theorem mem_conductor_of_dvd {f : 𝓔 → 𝓔} (hf : ∀ x, ∃ y : 𝓔, f (lieProjection B x) = p • y) :
    f ∈ conductor B C := fun a n => ⟨0, zero_mem _, fun x => by
  obtain ⟨y, hy⟩ := hf x
  simpa only [hy, smul_comm a p, map_nsmul, Pi.zero_apply, sub_zero] using nsmul_mem n _⟩

variable (h : Setting ρ Φ)
include h

theorem conj_mem_conductor [C.Normal] (e : Φ.group) {f : 𝓔 → 𝓔} (hf : f ∈ conductor B C) :
    M.conj e ∘ f ∘ M.conj e⁻¹ ∈ conductor B C := fun a n => by
  obtain ⟨ψ, hψ, hx⟩ := hf (Iwasawa.map p (layerAction Φ e⁻¹) a) n
  let u : (𝓔 → 𝓔) →+ 𝓔 → 𝓔 := .mk' (M.conj e ∘ · ∘ M.conj e⁻¹) fun _ _ => funext fun _ => map_add (M.conj e) _ _
  refine ⟨u ψ, AddSubgroup.mem_comap.1 ((AddSubgroup.closure_le _).2 ?_ hψ), fun x => ?_⟩
  · rintro _ ⟨c, hc, rfl⟩
    exact AddSubgroup.subset_closure ⟨_, ‹C.Normal›.conj_mem c hc e, funext fun x => by
      simp [u, M.conj_conj, mul_assoc]⟩
  · simpa [u, conj_lieProjection B _ h, M.conj_smul, Iwasawa.map_map, ← layerAction_mul]
      using conj_mem e (hx (M.conj e⁻¹ x))

variable (B) {L : Type} [Field L] [Algebra (Reduced p (Layer Φ.kernel)) L]
  [IsFractionRing (Reduced p (Layer Φ.kernel)) L] (F : M.complex.Fibre (genericPoint p (Layer Φ.kernel) L))

def lieMatrix (x : 𝓔) : traceless (Fin (M.complex.rank - 2)) L :=
  ⟨F.matrix (lieProjection B x), by simp [F.trace_matrix, trace_lieProjection B _ h]⟩

def values : (𝓔 → 𝓔) →ₛₗ[genericPoint p (Layer Φ.kernel) L]
    𝓔 → Matrix (Fin (M.complex.rank - 2)) (Fin (M.complex.rank - 2)) L where
  toFun f x := F.matrix (f (lieProjection B x))
  map_add' _ _ := funext fun _ => map_add F.matrix _ _
  map_smul' _ _ := funext fun _ => F.matrix_smul _ _

omit [IsFractionRing (Reduced p (Layer Φ.kernel)) L] in
theorem exists_lift (hT : C ≤ torelli Φ) {w : Module.End L (traceless (Fin (M.complex.rank - 2)) L)}
    (hw : w ∈ AddSubgroup.closure
      (Set.range (adjoint (F.matrix.toMonoidHom.comp (M.magnus.comp (Subgroup.inclusion hT)))))) :
    ∃ ψ ∈ AddSubgroup.closure ((fun e => ⇑(M.conj e)) '' C), (∀ x, ψ (lieProjection B x) = lieProjection B (ψ x)) ∧
      ∀ x, F.matrix (ψ (lieProjection B x)) = w (lieMatrix B h F x) := by
  induction hw using AddSubgroup.closure_induction with
  | mem w hw =>
    obtain ⟨c, rfl⟩ := hw
    refine ⟨M.conj (Subgroup.inclusion hT c), AddSubgroup.subset_closure ⟨c, c.2, rfl⟩,
      fun x => conj_lieProjection B x h _, fun x => ?_⟩
    rw [M.conj_torelli, map_mul, map_mul]
    rfl
  | zero => exact ⟨0, zero_mem _, by simp, by simp⟩
  | add w w' _ _ hw hw' =>
    obtain ⟨ψ, hψ, c, e⟩ := hw
    obtain ⟨ψ', hψ', c', e'⟩ := hw'
    exact ⟨_, add_mem hψ hψ', by simp [c, c'], by simp [e, e']⟩
  | neg w _ hw =>
    obtain ⟨ψ, hψ, c, e⟩ := hw
    exact ⟨_, neg_mem hψ, by simp [c], by simp [e]⟩

variable (M L) in
theorem finrank_ne_zero : (Module.finrank L (traceless (Fin (M.complex.rank - 2)) L) : L) ≠ 0 := by
  have hr := finrank_traceless (card_fibre_ne_zero M h L)
  have := M.complex.four_le
  generalize Module.finrank L (traceless (Fin (M.complex.rank - 2)) L) = d at hr ⊢
  obtain ⟨n, hn⟩ : ∃ n, M.complex.rank - 2 = n + 1 := ⟨M.complex.rank - 3, by omega⟩
  rw [Fintype.card_fin, hn] at hr
  rw [show d = n * (n + 2) by linarith, Nat.cast_mul]
  refine mul_ne_zero ?_ ?_ <;> exact natCast_ne_zero_of_le_rank M h L (by omega) (by omega)

variable [C.Normal] (hC : (C : Set Φ.group) ∈ large p Φ.group) (hle : C ≤ derived (torelli Φ) 1)
include hC hle

theorem mem_span_values (w : Module.End L (traceless (Fin (M.complex.rank - 2)) L)) :
    (fun x => (w (lieMatrix B h F x)).1) ∈ Submodule.span L (values B F '' conductor B C) := by
  have hT := hle.trans (derived_le (isClosed_torelli Φ) 1)
  have hw := (span_traceConductor_eq_top (finrank_ne_zero M h L)
    (span_adjoint_generic h B hC hT (fun _ => genericPoint_eq_zero.1) F)).ge (Submodule.mem_top (x := w))
  induction hw using Submodule.span_induction with
  | zero => exact zero_mem _
  | add _ _ _ _ hw hw' => exact add_mem hw hw'
  | smul c _ _ hw => exact Submodule.smul_mem _ c hw
  | mem w hw =>
  obtain ⟨s, hs, hS⟩ := exists_mem_traceRing h B hC hle
  obtain ⟨ψ, -, hψ, e⟩ := exists_lift B h F hT (hw 1 (one_mem _))
  have h2 : genericPoint p _ L (2 * s) ≠ 0 := by
    rw [map_mul, map_ofNat]
    exact mul_ne_zero (natCast_ne_zero_of_le_rank M h L (n := 2) two_pos (.trans (by decide) M.complex.four_le))
      (mt genericPoint_eq_zero.1 hs)
  refine (Submodule.smul_mem_iff _ h2).1 (Submodule.subset_span
    ⟨(2 * s) • ψ, fun a n => ?_, funext fun x => by simp [values, e]⟩)
  obtain ⟨c, hc, hn⟩ := hS a n
  obtain ⟨ψ', hψ', -, e'⟩ := exists_lift B h F hT <| hw (genericPoint p _ L c) <|
    Subring.mem_comap.1 <| Subring.closure_le.2 (by
      rintro _ ⟨c, hc, rfl⟩
      refine Subring.subset_closure ⟨⟨c, hc⟩, (trace_adjoint (card_fibre_ne_zero M h L) _ _).trans ?_⟩
      simp only [adjointCharacter, map_sub, map_mul, map_one, ← F.trace_matrix]
      rfl) hc
  refine ⟨ψ', hψ', fun x => ?_⟩
  obtain ⟨y, hy⟩ := exists_eq_nsmul F (f := c • ψ (lieProjection B x) - ψ' (lieProjection B x))
    (by simp [F.matrix_smul, e, e'])
  convert add_mem (Submodule.smul_mem_smul hn (Submodule.mem_top (x := ψ (lieProjection B x))))
    (nsmul_mem n y) using 1
  simp only [Pi.smul_apply, smul_smul]
  rw [← hy, hψ, show a * (2 * s) = 2 * (s * a) by ring, lieProjection_two_mul_smul B _ h]
  module

omit h [C.Normal] hC hle in
theorem exists_extension (φ : Module.End Λ 𝓔) (hφ : ∀ x, (F.matrix (φ x)).trace = 0) :
    ∃ w : Matrix (Fin (M.complex.rank - 2)) (Fin (M.complex.rank - 2)) L →ₗ[L]
      traceless (Fin (M.complex.rank - 2)) L, ∀ x, (w (F.matrix x)).1 = F.matrix (φ x) := by
  have : CharP L p := IsFractionRing.charP_of_isFractionRing (Reduced p (Layer Φ.kernel)) p
  obtain ⟨m, hm⟩ : ∃ m : 𝓔 →ₛₗ[genericPoint p (Layer Φ.kernel) L]
      Matrix (Fin (M.complex.rank - 2)) (Fin (M.complex.rank - 2)) L, ⇑F.matrix = m :=
    ⟨⟨⟨F.matrix, F.matrix.map_add⟩, F.matrix_smul⟩, rfl⟩
  rw [hm] at hφ ⊢
  obtain ⟨w, hw⟩ := exists_linearMap_comp m ((m.comp φ).codRestrict (traceless _ L) hφ) fun x hx => by
    obtain ⟨y, rfl⟩ := exists_eq_nsmul F ((congrFun hm x).trans hx)
    rw [map_nsmul, ← Nat.cast_smul_eq_nsmul L, CharP.cast_eq_zero, zero_smul]
  exact ⟨w, fun x => congrArg Subtype.val (hw x)⟩

theorem exists_smul_mem_of_traceless (φ : Module.End Λ 𝓔) (hφ : ∀ x, (F.matrix (φ x)).trace = 0) :
    ∃ d : Λ, genericPoint p _ L d ≠ 0 ∧ d • ⇑φ ∈ conductor B C := by
  obtain ⟨w, hw⟩ := exists_extension F φ hφ
  obtain ⟨d, hd, f, hf, e⟩ := exists_eq_smul_of_mem_span (values B F) (P := conductor B C)
    (mem_span_values B h F hC hle (w ∘ₗ Submodule.subtype _))
  refine ⟨d, hd, (Submodule.sub_mem_iff_left _ hf).1 (mem_conductor_of_dvd fun x => exists_eq_nsmul F ?_)⟩
  rw [Pi.sub_apply, map_sub, sub_eq_zero, Pi.smul_apply, F.matrix_smul, ← hw]
  exact (congrFun e x).symm

include F in
theorem exists_smul_mem_conductor (φ : Module.End Λ 𝓔) : ∃ d : Λ, ¬(p : Λ) ∣ d ∧ d • ⇑φ ∈ conductor B C := by
  obtain ⟨r, hr⟩ : ∃ r : Λ, genericPoint p _ L r = Fintype.card (Fin (M.complex.rank - 2)) := ⟨_, map_natCast _ _⟩
  obtain ⟨φ₀, h₀⟩ : ∃ φ₀ : Module.End Λ 𝓔, ∀ x, φ₀ x = r • φ x - M.complex.trace (φ x) • 1 :=
    ⟨r • φ - (M.complex.trace ∘ₗ φ).smulRight 1, fun _ => rfl⟩
  obtain ⟨d, hd, hφ⟩ := exists_smul_mem_of_traceless B h F hC hle φ₀ fun x => by
    rw [h₀, map_sub, F.matrix_smul, F.matrix_smul, map_one]
    simp [F.trace_matrix, hr, mul_comm]
  refine ⟨d * r, mt (genericPoint_eq_zero (L := L)).2 ?_, fun a => ?_⟩
  · rw [map_mul, hr]
    exact mul_ne_zero hd (card_fibre_ne_zero M h L)
  · simpa only [Pi.smul_apply, h₀, smul_sub, smul_smul, map_sub, lieProjection_smul_one B h, sub_zero] using hφ a

end AdjointSpan

open AdjointSpan in
theorem exists_conj_approximation (h : Setting ρ Φ) (B : M.Pairing ρ) {C : Subgroup Φ.group}
    [C.Normal] (hC : (C : Set Φ.group) ∈ large p Φ.group) (hle : C ≤ derived (torelli Φ) 1) :
    ∃ j : ℕ, ∀ a ∈ 𝔞 ^ j, ∀ (φ : Module.End Λ 𝓔) (n : ℕ),
      ∃ ψ ∈ AddSubgroup.closure ((fun e => ⇑(M.conj e)) '' C), ∀ x,
        lieProjection B (a • φ (lieProjection B x)) - ψ (lieProjection B x) ∈
          (Ideal.span {(p : Λ)} ⊔ 𝔞 ^ n) • (⊤ : Submodule Λ 𝓔) := by
  obtain ⟨F⟩ := M.nonempty_genericFibre (FractionRing (Reduced p (Layer Φ.kernel)))
  obtain ⟨d, hd, hφ⟩ := exists_forall_smul_mem ((conductor B C).comap (LinearMap.ltoFun Λ 𝓔 𝓔 Λ))
    (exists_smul_mem_conductor B h F hC hle)
  let I : Ideal Λ := (conductor B C).colon (Set.range fun φ : Module.End Λ 𝓔 => ⇑φ)
  have hI {a : Λ} : a ∈ I ↔ ∀ φ : Module.End Λ 𝓔, a • ⇑φ ∈ conductor B C :=
    Submodule.mem_colon.trans Set.forall_mem_range
  obtain ⟨j, hj⟩ := exists_maximalIdeal_pow_le_of_map_mem h.liesOver ⊤ (I := I)
    (hI.2 fun φ => mem_conductor_of_dvd fun x => ⟨φ _, Nat.cast_smul_eq_nsmul Λ p _⟩) hd fun e _ => hI.2 fun φ => by
      let φ' : Module.End Λ 𝓔 := ⟨⟨fun x => M.conj e⁻¹ (φ (M.conj e x)), by simp⟩,
        by simp [M.conj_smul, Iwasawa.map_map, ← layerAction_mul]⟩
      convert conj_mem_conductor h e (f := d • ⇑φ') (hφ φ') using 1
      funext x
      simp [φ', M.conj_smul, M.conj_conj]
  refine ⟨j, fun a ha φ n => ?_⟩
  simpa only [one_smul, Pi.smul_apply] using
    hI.1 (hj (Ideal.pow_right_mono (IsLocalRing.le_maximalIdeal (RingHom.ker_ne_top _)) j ha)) φ 1 n

end MainClauses.AnabelianReciprocity.Tower.Exact.Image
