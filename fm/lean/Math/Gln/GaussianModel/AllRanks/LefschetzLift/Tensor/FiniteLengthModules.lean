import Gln.GaussianModel.AllRanks.LefschetzLift.Tensor.DeFinettiSubspaces
import Gln.GaussianModel.Ramanujan.LengthCategory.LargeCoefficients.Main
import Gln.GaussianModel.Ramanujan.Field.Spaces.Basic

noncomputable section
namespace Grand.Lift
open GaussianFoundations RamanujanBound RamanujanBound.DeFinettiTheory Submodule CategoryTheory
open GaussianFoundations.Laurent (Op OpField)

section
variable {R M N : Type} [Ring R] [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]

def Induces (f : Module.End R M) (A B C D : Submodule R M) : Prop := A ⊓ B.comap f = C ∧ A.map f ⊔ B = D

def Stable (s : Set (Module.End R M)) (X : Submodule R M) : Prop := ∀ f ∈ s, ∀ x ∈ X, f x ∈ X

namespace Stable
variable {s t : Set (Module.End R M)} {X Y : Submodule R M} {f : Module.End R M}

theorem top : Stable s ⊤ := fun _ _ _ _ => trivial
theorem bot : Stable s ⊥ := by simp [Stable]
theorem mono (h : Stable t X) (l : s ⊆ t) : Stable s X := fun f m => h f (l m)
theorem inf (a : Stable s X) (b : Stable s Y) : Stable s (X ⊓ Y) := fun f m x h => ⟨a f m x h.1, b f m x h.2⟩

theorem sup (a : Stable s X) (b : Stable s Y) : Stable s (X ⊔ Y) := fun f m x h => by
  obtain ⟨y, p, z, q, rfl⟩ := mem_sup.1 h
  rw [map_add]; exact add_mem_sup (a f m y p) (b f m z q)

theorem map (a : Stable s X) (c : ∀ g ∈ s, g * f = f * g) : Stable s (X.map f) := by
  rintro g m _ ⟨x, h, rfl⟩; exact ⟨_, a g m x h, congr($(c g m) x).symm⟩

theorem comap (a : Stable s X) (c : ∀ g ∈ s, g * f = f * g) : Stable s (X.comap f) := fun g m x h =>
  mem_comap.2 (congr($(c g m) x ∈ X).mp (a g m _ h))

end Stable

variable [BigLength R]

theorem moduleLength_comap_subtype (X Y : Submodule R M) : moduleLength R (Y.comap X.subtype) = moduleLength R ↥(X ⊓ Y) := by
  rw [← map_comap_subtype]; exact moduleLength_congr (equivMapOfInjective _ X.injective_subtype _)

theorem moduleLength_ker_add_map (f : M →ₗ[R] N) (X : Submodule R M) : moduleLength R ↥(X ⊓ f.ker) + moduleLength R (X.map f) = moduleLength R X := by
  rw [moduleLength_eq_ker_add_range (f ∘ₗ X.subtype), LinearMap.range_comp, range_subtype, LinearMap.ker_comp, moduleLength_comap_subtype]

theorem moduleLength_sup_add_inf (X Y : Submodule R M) : moduleLength R ↥(X ⊔ Y) + moduleLength R ↥(X ⊓ Y) = moduleLength R X + moduleLength R Y := by
  rw [← moduleLength_ker_add_map Y.mkQ X, ← moduleLength_ker_add_map Y.mkQ (X ⊔ Y), ker_mkQ, Submodule.map_sup, mkQ_map_self, sup_bot_eq,
    inf_of_le_right (le_sup_right : Y ≤ X ⊔ Y)]
  ring

end

structure Values where
  R : Type
  V : Type
  [ring : Ring R]
  [algebra : Algebra ℚ R]
  [big : BigLength R]
  [group : AddCommGroup V]
  [module : Module R V]
  pos : 0 < (moduleLength R V).toReal

namespace Values
attribute [instance] ring algebra big group module
variable (W : Values)

abbrev End : Type := Module.End W.R W.V
abbrev Sub : Type := Submodule W.R W.V

def rel (X : W.Sub) : ℝ := (moduleLength W.R X).toReal / (moduleLength W.R W.V).toReal

@[aesop safe apply (rule_sets := [finiteness])] theorem fin : moduleLength W.R W.V ≠ ⊤ := (ENNReal.toReal_pos_iff.1 W.pos).2.ne

@[aesop safe apply (rule_sets := [finiteness])] theorem fin_sub (X : W.Sub) : moduleLength W.R X ≠ ⊤ := ne_top_of_le_ne_top W.fin (moduleLength_submodule_le X)

@[simp] theorem rel_top : W.rel ⊤ = 1 := by simp [rel, W.pos.ne']

theorem rel_sup_add_inf (X Y) : W.rel (X ⊔ Y) + W.rel (X ⊓ Y) = W.rel X + W.rel Y := by
  simp only [rel, ← add_div, ← ENNReal.toReal_add (W.fin_sub _) (W.fin_sub _), moduleLength_sup_add_inf]

theorem exists_lin : ∃ (N : Lin) (_ : Ranked N) (ψ : W.End →+* Op N) (σ : BoundedLatticeHom W.Sub (N.Sub Unit)),
    (∀ X, rk (σ X) = W.rel X) ∧ (∀ f X, σ (X.map f) = img (ψ f) (σ X)) ∧ ∀ f X, σ (X.comap f) = pre (ψ f) (σ X) := by
  have fin {ι : Type} [Finite ι] (X : Submodule W.R (ι → W.V)) : moduleLength W.R X ≠ ⊤ := by
    have := Fintype.ofFinite ι
    exact ne_top_of_le_ne_top (by rw [tsum_fintype]; simp [ENNReal.mul_eq_top, W.fin]) ((moduleLength_submodule_le X).trans (moduleLength_pi_le _))
  let u := LinearEquiv.funUnique Unit W.R W.V
  let r : Prerank (.ofModule W.R W.V) := {
    rank X := (moduleLength W.R (Lin.Sub.ofModule.symm X)).toReal / (moduleLength W.R W.V).toReal
    top := by rw [OrderIso.map_top, moduleLength_top, moduleLength_congr u, div_self W.pos.ne']
    exact f X := by
      rw [← add_div, ← ENNReal.toReal_add (fin _) (fin _), ← moduleLength_ker_add_map (f.linearMap W.R) (Lin.Sub.ofModule.symm X),
        show Lin.Sub.ofModule.symm (X ⊓ .ker f) = Lin.Sub.ofModule.symm X ⊓ (f.linearMap W.R).ker by ext; simp,
        show Lin.Sub.ofModule.symm (X.map f) = (Lin.Sub.ofModule.symm X).map (f.linearMap W.R) by ext; simp]
    mono l := div_le_div_of_nonneg_right (ENNReal.toReal_mono (fin _) (moduleLength_mono (OrderIso.monotone _ l))) W.pos.le }
  let op (f : W.End) : Op (.ofModule W.R W.V) := ⟨f.toAddMonoidHom,
    Lin.Sub.ofModule (LinearMap.ker (f ∘ₗ .proj (.inl ()) - .proj (.inr ()))), fun v w =>
      Iff.trans (b := f (v ()) = w ()) (by simp [Lin.Sub.Rel, sub_eq_zero]) ⟨fun h => funext fun _ => h, (congrFun · ())⟩⟩
  obtain ⟨ψ, e⟩ : ∃ ψ : W.End →+* Op (.ofModule W.R W.V), ∀ f x, ψ f x = f x := ⟨.mk' ⟨⟨op, rfl⟩, fun _ _ => rfl⟩ fun _ _ => rfl, fun _ _ => rfl⟩
  let σ := (orderIsoMapComap u).symm.trans Lin.Sub.ofModule
  have m (X v) : v ∈ σ X ↔ v () ∈ X := Iff.rfl
  refine ⟨r.Quot, inferInstance, (Op.mapHom r.proj).comp ψ, ⟨⟨⟨fun X => r.proj (σ X), by simp⟩, by simp⟩, by simp, by simp⟩,
    fun X => (r.rk_proj _).trans ?_, fun f X => .trans (congrArg (r.proj ·) ?_) (map_img ..), fun f X => .trans (congrArg (r.proj ·) ?_) (map_pre ..)⟩
  · exact congr(ENNReal.toReal $(moduleLength_congr (u.ofSubmodule' X)) / _)
  · ext; simp [mem_img, m, e]
  · ext; simp [m, e]

end Values

theorem exists_values (K : Type) [OpField K] [Algebra ℚ K] : ∃ (W : Values) (φ : K →+* W.End), ∀ x, W.rel (LinearMap.range (φ x)) = ‖x‖ := by
  obtain ⟨E⟩ := nonempty_enlargement (Space ℚ K)
  have : moduleLength E.R (E.F.obj (Space.W ℚ K)) = 1 := (E.elen_obj _).trans (by simp)
  refine ⟨{ R := E.R, V := E.F.obj (Space.W ℚ K), pos := by simp [this] }, .mk' ⟨⟨fun x => (E.F.map (Space.op ℚ x)).hom, ?_⟩, fun x y => ?_⟩ fun x y => ?_, fun x => ?_⟩
  · simp; rfl
  · simp; rfl
  · exact congrArg ModuleCat.Hom.hom ((E.F.congr_map (map_add (Space.op ℚ) x y)).trans E.F.map_add)
  · refine (congrArg₂ (fun a b : ENNReal => a.toReal / b.toReal) (E.erank_map (Space.op ℚ x)) this).trans ?_; simp

end Grand.Lift
