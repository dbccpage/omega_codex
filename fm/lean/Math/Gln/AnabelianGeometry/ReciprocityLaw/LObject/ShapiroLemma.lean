import Gln.AnabelianGeometry.ReciprocityLaw.LObject.Statements

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.LObject.Induced
open Function Set Topology

variable {K : Type} [Field K] {X : Extension K} (ℓ : ℕ) [Fact ℓ.Prime] (Y : X.Level)

def conj (g : X.E) : Y.proj.ker →* X.Δ :=
  (MulAut.conjNormal g).toMonoidHom.comp
    (.mk' (fun x => ⟨x.1.1, (Y.mem_ker_proj _).1 x.2⟩) fun _ _ => rfl)

theorem coe_conj (g : X.E) (x : Y.proj.ker) : (conj Y g x).1 = g * x.1.1 * g⁻¹ := rfl

theorem conj_injective (g : X.E) : Injective (conj Y g) := fun _ _ h =>
  Subtype.ext (Subtype.ext (mul_left_cancel (mul_right_cancel (congrArg Subtype.val h))))

theorem isInducing_conj (g : X.E) : IsInducing (conj Y g) :=
  have h : IsInducing fun x : Y.proj.ker => x.1.1 := IsInducing.subtypeVal.comp .subtypeVal
  IsInducing.subtypeVal.of_comp_iff.1
    (((Homeomorph.mulLeft g).trans (Homeomorph.mulRight g⁻¹)).isInducing.comp h)

theorem conj_smul (g : X.E) (x : Y.proj.ker) :
    (conj Y g x).1 • (g : X.E ⧸ Y.R.toSubgroup) = g := by
  rw [coe_conj, MulAction.Quotient.smul_mk, smul_eq_mul, inv_mul_cancel_right]
  exact QuotientGroup.mk_mul_of_mem _ x.1.2

theorem exists_conj {g : X.E} {d : X.Δ} (h : d.1 • (g : X.E ⧸ Y.R.toSubgroup) = g) :
    ∃ x, conj Y g x = d := by
  refine ⟨⟨⟨g⁻¹ * (d * g), QuotientGroup.eq.1 h.symm⟩, (Y.mem_ker_proj _).2 ?_⟩, Subtype.ext ?_⟩
  · simp [MonoidHom.mem_ker.1 d.2]
  · simp [coe_conj]

def invariants : Submodule ℚ_[ℓ] (X.E ⧸ Y.R.toSubgroup → ℚ_[ℓ]) where
  carrier := {f | ∀ d ∈ X.Δ, ∀ s, f (d • s) = f s}
  zero_mem' _ _ _ := rfl
  add_mem' hf hg d hd s := congrArg₂ (· + ·) (hf d hd s) (hg d hd s)
  smul_mem' c _ hf d hd s := congrArg (c • ·) (hf d hd s)

def cocycleSpace : Submodule ℚ_[ℓ] (X.Δ → X.E ⧸ Y.R.toSubgroup → ℚ_[ℓ]) where
  carrier := cocycles ℓ Y
  zero_mem' := ⟨continuous_const, by simp⟩
  add_mem' hf hg := ⟨hf.1.add hg.1, fun x y s => by simp [hf.2, hg.2, add_add_add_comm]⟩
  smul_mem' c _ hf := ⟨hf.1.const_smul c, fun x y s => by simp [hf.2, mul_add]⟩

theorem continuous_comp_smul {T : Type} [TopologicalSpace T] (f : X.E ⧸ Y.R.toSubgroup → T)
    (s : X.E ⧸ Y.R.toSubgroup) : Continuous fun x : X.Δ => f (x.1 • s) :=
  have := QuotientGroup.discreteTopology Y.R.isOpen
  (continuous_of_discreteTopology (f := f)).comp (continuous_subtype_val.smul continuous_const)

def coboundary : (X.E ⧸ Y.R.toSubgroup → ℚ_[ℓ]) →ₗ[ℚ_[ℓ]] X.Δ → X.E ⧸ Y.R.toSubgroup → ℚ_[ℓ] where
  toFun f x s := f (x.1 • s) - f s
  map_add' _ _ := funext₂ fun _ _ => add_sub_add_comm ..
  map_smul' _ _ := funext₂ fun _ _ => (mul_sub ..).symm

theorem coboundary_mem (f) : coboundary ℓ Y f ∈ cocycles ℓ Y :=
  ⟨continuous_pi fun s => (continuous_comp_smul Y f s).sub continuous_const,
    fun x y s => by simp [coboundary, mul_smul]⟩

theorem coboundary_eq_zero (f) : coboundary ℓ Y f = 0 ↔ f ∈ invariants ℓ Y :=
  ⟨fun h d hd s => sub_eq_zero.1 (congrFun₂ h ⟨d, hd⟩ s),
    fun h => funext₂ fun d s => sub_eq_zero.2 (h d d.2 s)⟩

def restriction (g : X.E) : (X.Δ → X.E ⧸ Y.R.toSubgroup → ℚ_[ℓ]) →ₗ[ℚ_[ℓ]] Y.proj.ker → ℚ_[ℓ] where
  toFun f x := f (conj Y g x) g
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem restriction_mul_left {f} (hf : f ∈ cocycles ℓ Y) (d : X.Δ) (g : X.E) :
    restriction ℓ Y (d * g) f = restriction ℓ Y g f := by
  ext x
  have h : conj Y (d * g) x * d = d * conj Y g x := by ext; simp [coe_conj, mul_assoc]
  have h' := congrArg (f · g) h
  simp only [hf.2, conj_smul] at h'
  exact add_right_cancel (h'.trans (add_comm ..))

theorem restriction_mul_right (f) (g : X.E) (r : Y.R) :
    restriction ℓ Y (g * r) f = fun x => restriction ℓ Y g f (MulAut.conjNormal r x) :=
  funext fun x => congrArg₂ f (by ext; simp [coe_conj, mul_assoc])
    (QuotientGroup.mk_mul_of_mem _ r.2)

theorem restriction_conjNormal (f : X.Δ → X.E ⧸ Y.R.toSubgroup → ℚ_[ℓ]) (e g : X.E) :
    restriction ℓ Y g (fun x s => f (MulAut.conjNormal e x) (e • s)) = restriction ℓ Y (e * g) f :=
  funext fun x => congrArg₂ f (by ext; simp [coe_conj, mul_assoc]) rfl

structure Transversal {J : Type} (g : J → X.E) where
  orbit : X.E ⧸ Y.R.toSubgroup → J
  path : X.E ⧸ Y.R.toSubgroup → X.Δ
  orbit_mk : ∀ j, orbit (g j) = j
  orbit_smul : ∀ (d : X.Δ) s, orbit (d.1 • s) = orbit s
  path_smul : ∀ s, (path s).1 • (g (orbit s) : X.E ⧸ Y.R.toSubgroup) = s

variable {Y} {J : Type} {g : J → X.E}

theorem nonempty_transversal
    (h : Bijective fun j => (X.proj (g j) : GaloisGroup K ⧸ Y.R.toSubgroup.map X.proj)) :
    Nonempty (Transversal Y g) := by
  have h₁ (s : X.E ⧸ Y.R.toSubgroup) : ∃ (j : J) (d : X.Δ), d.1 • (g j : X.E ⧸ Y.R.toSubgroup) = s := by
    obtain ⟨s, rfl⟩ := QuotientGroup.mk_surjective s
    obtain ⟨j, hj⟩ := h.2 (X.proj s)
    obtain ⟨r, hr, hs⟩ := QuotientGroup.eq.1 hj.symm
    refine ⟨j, ⟨s * r * (g j)⁻¹, by simp [hs]⟩, ?_⟩
    rw [MulAction.Quotient.smul_mk, smul_eq_mul, inv_mul_cancel_right]
    exact QuotientGroup.mk_mul_of_mem _ hr
  choose orbit path hp using h₁
  have h₂ (d : X.Δ) (j : J) : orbit (d.1 • (g j : X.E ⧸ Y.R.toSubgroup)) = j := by
    have h₃ (d : X.Δ) : X.proj d = 1 := d.2
    exact h.1 (QuotientGroup.eq.2
      ⟨_, QuotientGroup.eq.1 (hp (d.1 • (g j : X.E ⧸ Y.R.toSubgroup))), by simp [h₃]⟩)
  refine ⟨orbit, path, fun j => by simpa using h₂ 1 j, fun d s => ?_, hp⟩
  simpa only [Subgroup.coe_mul, mul_smul, hp] using h₂ (d * path s) (orbit s)

namespace Transversal
variable (T : Transversal Y g)
include T

theorem bijOn_invariants :
    BijOn (fun (f : X.E ⧸ Y.R.toSubgroup → ℚ_[ℓ]) j => f (g j)) (invariants ℓ Y) univ := by
  refine ⟨mapsTo_univ _ _, fun f hf f' hf' h => funext fun s => ?_, fun h _ => ⟨h ∘ T.orbit,
    fun d hd s => congrArg h (T.orbit_smul ⟨d, hd⟩ s), funext fun j => congrArg h (T.orbit_mk j)⟩⟩
  rw [← T.path_smul s, hf _ (T.path s).2, hf' _ (T.path s).2]
  exact congrFun h _

theorem exists_loop (x : X.Δ) (s : X.E ⧸ Y.R.toSubgroup) :
    ∃ y, conj Y (g (T.orbit s)) y = (T.path (x.1 • s))⁻¹ * (x * T.path s) := by
  refine exists_conj Y ?_
  simp only [Subgroup.coe_mul, Subgroup.coe_inv, mul_smul, T.path_smul, inv_smul_eq_iff]
  rw [← T.orbit_smul x s, T.path_smul]

theorem ker_restriction :
    {f | f ∈ cocycleSpace ℓ Y ∧ LinearMap.pi (fun j => restriction ℓ Y (g j)) f = 0} =
      range (coboundary ℓ Y) := by
  refine Subset.antisymm (fun f ⟨hf, h⟩ => ⟨fun s => f (T.path s) (g (T.orbit s)), ?_⟩) ?_
  · ext x s
    obtain ⟨y, hy⟩ := T.exists_loop x s
    have h₀ : f (conj Y (g (T.orbit s)) y) (g (T.orbit s)) = 0 := congrFun₂ h (T.orbit s) y
    have h₁ := congrArg (f · (g (T.orbit s))) (eq_inv_mul_iff_mul_eq.1 hy)
    simp only [hf.2, conj_smul, h₀, T.path_smul, add_zero] at h₁
    exact sub_eq_iff_eq_add.2 (by simpa only [T.orbit_smul] using h₁)
  · rintro _ ⟨f, rfl⟩
    exact ⟨coboundary_mem ℓ Y f, funext₂ fun j x => sub_eq_zero.2 (congrArg f (conj_smul Y (g j) x))⟩

theorem image_restriction : LinearMap.pi (fun j => restriction ℓ Y (g j)) '' cocycleSpace ℓ Y =
    {h | ∀ j, Continuous (h j) ∧ ∀ x y, h j (x * y) = h j x + h j y} := by
  refine Subset.antisymm ?_ fun h hh => ?_
  · rintro _ ⟨f, hf, rfl⟩ j
    refine ⟨(continuous_apply _).comp (hf.1.comp (isInducing_conj Y (g j)).continuous), fun x y => ?_⟩
    change f _ _ = f _ _ + f _ _
    rw [map_mul, hf.2, conj_smul]
  choose loop hl using T.exists_loop
  have h₁ (s) : Continuous (loop · s) := by
    simp only [(isInducing_conj Y (g (T.orbit s))).continuous_iff, comp_def, hl]
    exact (continuous_comp_smul Y T.path s).inv.mul (continuous_id.mul continuous_const)
  have h₂ (x y : X.Δ) (s) : loop (x * y) s = loop x (y.1 • s) * loop y s := by
    apply conj_injective Y (g (T.orbit s))
    rw [map_mul, hl, hl, ← T.orbit_smul y s, hl]
    simp [mul_smul, mul_assoc]
  refine ⟨fun x s => h (T.orbit s) (loop x s), ⟨continuous_pi fun s => (hh _).1.comp (h₁ s),
    fun x y s => by simp only [h₂, (hh _).2, T.orbit_smul]⟩, ?_⟩
  ext j x
  obtain ⟨c, hc⟩ := exists_conj Y (T.path_smul (g j) |>.trans (by rw [T.orbit_mk]))
  have h₃ : c * loop (conj Y (g j) x) (g j) = x * c := by
    apply conj_injective Y (g (T.orbit (g j)))
    rw [map_mul, map_mul, hl, hc, conj_smul, T.orbit_mk, mul_inv_cancel_left]
  have h₄ := congrArg (h j) h₃
  rw [(hh j).2, (hh j).2, add_comm, add_left_inj] at h₄
  exact (congrArg (h · _) (T.orbit_mk j)).trans h₄

end Transversal
end MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.LObject.Induced
