import Gln.GaussianModel.Arakelov.MatrixModules.MatrixEntries

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Arakelov.Forms
open Filter Legs RamanujanBound Finset
open Maass (Scale)
variable {τ : Scale} {A G σ : Type} [CommRing A] [AddCommGroup G] [LinearOrder σ] [Fintype σ] {r : ℕ} (C : Forms τ A G)

variable (r) in
protected structure Axes where
  cone : AddSubmonoid G
  unit : G
  unit_mem : unit ∈ cone
  val : Fin (r + 1) → τ → A
  mem (j) : C.deg unit (val j)

variable {C} in
abbrev Axes.graded (x : C.Axes r) : C.graded.Axes r :=
  ⟨x.cone, x.unit, x.unit_mem, fun j => const (x.val j), fun j => const_mem (x.mem j), fun _ => commute_const _⟩

def Solves (y : σ → τ → A) (d : Finset σ → G) : Prop := ∀ (V : τ → Type) [∀ i, Fintype (V i)] (c : ∀ i, V i → Finset σ → A),
  (∀ U, Each (C.deg (d U)) (c · · U)) → (∀ᶠ i in τ.𝒰, ∀ v, Koszul.d (y · i) (c i v) = 0) →
    ∃ b : ∀ i, V i → Finset σ → A, (∀ U, Each (C.deg (d U)) (b · · U)) ∧ ∀ᶠ i in τ.𝒰, ∀ v, Koszul.d (y · i) (b i v) = c i v

variable {C} {y : σ → τ → A} {d : Finset σ → G}

theorem Solves.solves_of_eventually_koszul_solution (s : τ → (Finset σ → A) → Finset σ → A) (h : ∀ c : τ → Finset σ → A, (∀ U, C.deg (d U) (c · U)) → (∀ᶠ i in τ.𝒰, Koszul.d (y · i) (c i) = 0) →
    (∀ U, C.deg (d U) fun i => s i (c i) U) ∧ ∀ᶠ i in τ.𝒰, Koszul.d (y · i) (s i (c i)) = c i) : C.Solves y d := fun V _ c m z => by
  replace h (e : τ → _) (k : ∀ᶠ i in τ.𝒰, ∃ v, c i v = e i) := h e (fun U => m U _ (k.mono fun _ => .imp fun _ => (congrFun · U))) ((k.and z).mono fun _ ⟨⟨v, e⟩, z⟩ => e ▸ z v)
  refine ⟨fun i v => s i (c i v), fun U x k => ?_, eventually_forall (a := c) (p := fun i c => Koszul.d (y · i) (s i c) = c) fun e k => (h e k).2⟩
  obtain ⟨e, k⟩ := (skolem (P := fun i e => (∃ v, c i v = e) ∧ s i e U = x i)).1 (k.mono (by simp))
  exact SumClosed.congr ((h e (k.mono fun _ => And.left)).1 U) (k.mono fun _ => And.right)

theorem Solves.koszulExact (h : C.Solves y d) (mem : ∀ U, ∀ j ∈ U, C.deg (d U - d (U.erase j)) (y j)) {S} :
    (C.graded S).self.KoszulExact (fun j => const (y j)) d := fun m z => by
  obtain ⟨n, l, f, s, e⟩ := exists_legs (P := (C.deg <| d ·)) fun U => (m U).2
  have val (m : ∀ U, (C.graded S).self (d U)) (f : Finset σ → _) (e : ∀ U, ofMatrix l (f U) = (m U).1) (U) :
      ((C.graded S).self.koszul (fun j => const (y j)) d m U).1 = ofMatrix l fun i => .of fun p q => Koszul.d (y · i) (f · i p q) U := by
    trans ofMatrix l (∑ j ∈ U, Koszul.sign j U • fun i => y j i • f (U.erase j) i)
    · rw [Graded.Mod.koszul_apply, map_sum, AddSubgroup.val_finsetSum]
      refine sum_congr rfl fun j k => ?_
      have : const (y j) ∈ (C.graded S).deg _ := const_mem (mem U j k)
      rw [map_zsmul, ofMatrix_smul, e, commute_const]; simp [this]
    · congr 1; ext i p q; simp [Koszul.d_apply, Matrix.sum_apply, -zsmul_eq_mul]
  obtain ⟨b, p, k⟩ := h _ (fun i (p : _ × _) U => f U i p.1 p.2) (fun U => Entries.iff_each.1 (e U).1) <|
    (eventually_all.2 fun U => (ofMatrix_eq l (g := 0)).1 ((val m f (e · |>.2) U).symm.trans (by rw [z, map_zero]; rfl))).mono fun i h v => funext fun U => congr($(h U) v.1 v.2)
  refine ⟨fun U => ⟨ofMatrix l fun i => .of fun p q => b i (p, q) U, ofMatrix_mem l (Entries.iff_each.2 (p U)) s⟩, funext fun U => Subtype.ext ?_⟩
  rw [val _ _ fun _ => rfl, ← (e U).2, ofMatrix_eq]
  exact k.mono fun _ k => Matrix.ext fun p q => congrFun (k (p, q)) U

theorem Axes.maps (x : C.Axes r) (a) (U : Finset _) (j) (h : j ∈ U) : C.deg (x.graded.from a U - x.graded.from a (U.erase j)) (x.val j) := by
  simpa [Graded.Axes.from, ← card_erase_add_one h, -card_erase_of_mem, add_smul] using x.mem j

theorem Axes.isRegular (x : C.Axes r) (h : ∀ a, a - x.unit ∈ x.cone → C.Solves x.val (x.graded.from a)) : x.graded.IsRegular :=
  fun a m => (h a m).koszulExact (x.maps a)

end Arakelov.Forms
