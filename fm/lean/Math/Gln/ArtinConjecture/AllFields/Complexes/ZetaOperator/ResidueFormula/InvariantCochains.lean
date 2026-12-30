import Gln.ArtinConjecture.SolubleLayers.ZetaCocycles.KroneckerCocycle.Coboundary
noncomputable section
set_option linter.unusedSectionVars false
namespace ArtinAllFields.Zeta.ResidueFormula
open ArtinSoluble.Z.K (cob cob_cons cob_mul cob_nil cob_zero cob_cob cob_map cob_sub cob_neg cob_sum)
variable {G Y Y' R : Type} [CommRing R]

def one : List G → R | [_] => 1 | _ => 0
def cupZeroCochain (h : G → R) (θ : List G → R) : List G → R | v :: s => h v * θ (v :: s) | _ => 0
def cupOneCochain₂ (e : G → G → R) (θ : List G → R) : List G → R | u :: v :: s => e u v * θ (v :: s) | _ => 0
def cupTwoCochain (c : G → G → G → R) (θ : List G → R) : List G → R | u :: v :: w :: s => c u v w * θ (w :: s) | _ => 0

def mulCoboundary : (G → R) →ₗ[R] Module.End R (List G → R) := by
  refine LinearMap.mk₂ R (fun P => cupOneCochain₂ fun u v => P v - P u) ?_ ?_ ?_ ?_ <;> intros <;> ext (_ | ⟨u, _ | ⟨v, s⟩⟩) <;> simp [cupOneCochain₂] <;> ring

theorem muld_eq_mul1_sub (P : G → R) (θ) : mulCoboundary P θ = cupOneCochain₂ (fun u v => P v - P u) θ := rfl

theorem muld_congr_of_sub_eq {P Q : G → R} (h : ∀ u v, P v - P u = Q v - Q u) (θ) : mulCoboundary P θ = mulCoboundary Q θ := by simp only [muld_eq_mul1_sub, h]

theorem cob_cupZeroCochain (h : G → R) {θ : List G → R} (c : cob θ = 0) : cob (cupZeroCochain h θ) = mulCoboundary h θ := by
  ext (_ | ⟨u, _ | ⟨v, s⟩⟩)
  · rfl
  · simp [cob_cons, cupZeroCochain, muld_eq_mul1_sub, cupOneCochain₂]
  · have := congrFun c (u :: v :: s)
    rw [cob_cons] at this ⊢
    simp only [cupZeroCochain, cob_mul, muld_eq_mul1_sub, cupOneCochain₂, Pi.zero_apply] at this ⊢
    linear_combination h u * this

theorem cob_cupOneCochain (e : G → G → R) {θ : List G → R} (n : θ [] = 0) :
    cob (cupOneCochain₂ e θ) = cupTwoCochain (fun u v w => e v w - e u w + e u v) θ - cupOneCochain₂ e (cob θ) := by
  ext (_ | ⟨u, _ | ⟨v, _ | ⟨w, s⟩⟩⟩) <;> simp [cob_cons, cupOneCochain₂, cupTwoCochain, n, cob_mul]
  ring

theorem cob_muld_eq_neg_muld_cob (P : G → R) {θ : List G → R} (n : θ [] = 0) : cob (mulCoboundary P θ) = -mulCoboundary P (cob θ) := by
  rw [muld_eq_mul1_sub, cob_cupOneCochain _ n, muld_eq_mul1_sub, sub_eq_neg_self]
  ext (_ | ⟨u, _ | ⟨v, _ | ⟨w, s⟩⟩⟩) <;> simp [cupTwoCochain]

theorem muld_muld_eq_mul2 (P Q : G → R) (θ) : mulCoboundary P (mulCoboundary Q θ) = cupTwoCochain (fun u v w => (P v - P u) * (Q w - Q v)) θ := by
  ext (_ | ⟨u, _ | ⟨v, _ | ⟨w, s⟩⟩⟩) <;> simp [muld_eq_mul1_sub, cupOneCochain₂, cupTwoCochain, mul_assoc]

variable [AddCommGroup G] [AddCommGroup Y] [AddCommGroup Y'] (κ : G →+ Y)

structure IsC (f : Y → List G → R) : Prop where
  nil : ∀ y, f y [] = 0
  inv : ∀ g y s, f (κ g + y) (s.map (g + ·)) = f y s

structure IsInvariantCocycle (f : Y → List G → R) : Prop extends IsC κ f where
  closed : ∀ y, cob (f y) = 0

def IsInvariantCoboundary₂ (f : Y → List G → R) : Prop := ∃ h, IsC κ h ∧ ∀ y, cob (h y) = f y

theorem isInvariantCocycle_one : IsInvariantCocycle κ fun _ => (one : List G → R) := by
  refine ⟨⟨fun _ => rfl, ?_⟩, fun _ => ?_⟩
  · rintro g y (_ | ⟨u, _ | ⟨v, s⟩⟩) <;> rfl
  · ext (_ | ⟨u, _ | ⟨v, _ | ⟨w, s⟩⟩⟩) <;> simp [cob_cons, one]

variable {κ} {f f' : Y → List G → R}

theorem IsInvariantCocycle.const {θ : List G → R} (h : IsInvariantCocycle κ fun _ => θ) (κ' : G →+ Y') : IsInvariantCocycle κ' fun _ => θ :=
  ⟨⟨fun _ => h.nil 0, fun g _ => h.inv g 0⟩, fun _ => h.closed 0⟩

theorem IsInvariantCoboundary₂.isZ : IsInvariantCoboundary₂ κ f → IsInvariantCocycle κ f := by
  rintro ⟨h, c, e⟩
  obtain rfl := funext e
  exact ⟨⟨fun _ => cob_nil, fun g y s => by simp only [cob_map, c.inv]⟩, fun _ => funext fun _ => cob_cob⟩

theorem IsInvariantCoboundary₂.sub : IsInvariantCoboundary₂ κ f → IsInvariantCoboundary₂ κ f' → IsInvariantCoboundary₂ κ (f - f') := by
  rintro ⟨h, c, e⟩ ⟨h', c', e'⟩
  exact ⟨fun y s => h y s - h' y s, ⟨by simp [c.nil, c'.nil], by simp [c.inv, c'.inv]⟩, fun y => funext fun s => by simp [cob_sub, e, e']⟩

theorem IsC.isInvariantCochain_cupZeroCochain (h : IsC κ f) (w : Y → R) : IsC κ fun y => cupZeroCochain (fun v => w (y - κ v)) (f y) := by
  refine ⟨fun _ => rfl, ?_⟩
  rintro g y (_ | ⟨v, s⟩)
  · rfl
  · exact congrArg₂ (· * ·) (by simp) (h.inv g y (v :: s))

theorem IsC.isInvariantCochain_cupOneCochain (h : IsC κ f) (e : Y → G → G → R) (he : ∀ g y u v, e (κ g + y) (g + u) (g + v) = e y u v) :
    IsC κ fun y => cupOneCochain₂ (e y) (f y) := by
  refine ⟨fun _ => rfl, ?_⟩
  rintro g y (_ | ⟨u, _ | ⟨v, s⟩⟩)
  exacts [rfl, rfl, congrArg₂ (· * ·) (he g y u v) (h.inv g y (v :: s))]

theorem IsInvariantCocycle.mulCoboundary_isInvariantCocycle (h : IsInvariantCocycle κ f) (P : Y → G → R) (he : ∀ g y u v, P (κ g + y) (g + v) - P (κ g + y) (g + u) = P y v - P y u) :
    IsInvariantCocycle κ fun y => mulCoboundary (P y) (f y) :=
  ⟨h.toIsC.isInvariantCochain_cupOneCochain (fun y u v => P y v - P y u) he, fun y => by simp [cob_muld_eq_neg_muld_cob _ (h.nil y), h.closed]⟩

theorem IsInvariantCocycle.hom (h : IsInvariantCocycle κ f) (e : G →+ R) : IsInvariantCocycle κ fun y => ResidueFormula.mulCoboundary e (f y) := h.mulCoboundary_isInvariantCocycle (fun _ => e) (by simp)

theorem IsInvariantCoboundary₂.hom (e : G →+ R) : IsInvariantCoboundary₂ κ f → IsInvariantCoboundary₂ κ fun y => mulCoboundary e (f y) := by
  rintro ⟨h, c, k⟩
  refine ⟨fun y => mulCoboundary (-⇑e) (h y), c.isInvariantCochain_cupOneCochain (fun _ u v => -e v - -e u) (by simp), fun y => ?_⟩
  rw [cob_muld_eq_neg_muld_cob _ (c.nil y), k]; simp

theorem IsInvariantCocycle.isInvariantCoboundary_mulCoboundary (h : IsInvariantCocycle κ f) (w : Y → R) : IsInvariantCoboundary₂ κ fun y => ResidueFormula.mulCoboundary (fun v => w (y - κ v)) (f y) :=
  ⟨_, h.toIsC.isInvariantCochain_cupZeroCochain w, fun y => cob_cupZeroCochain _ (h.closed y)⟩

theorem IsInvariantCocycle.isInvariantCoboundary_cupTwoCochain (h : IsInvariantCocycle κ f) (c : G → G → G → R) (e : Y → G → G → R) (he : ∀ g y u v, e (κ g + y) (g + u) (g + v) = e y u v)
    (hc : ∀ y u v w, e y v w - e y u w + e y u v = c u v w) : IsInvariantCoboundary₂ κ fun y => cupTwoCochain c (f y) := by
  refine ⟨_, h.toIsC.isInvariantCochain_cupOneCochain e he, fun y => ?_⟩
  simp only [cob_cupOneCochain _ (h.nil y), hc, h.closed, sub_eq_self]
  ext (_ | ⟨u, _ | ⟨v, s⟩⟩) <;> simp [ResidueFormula.cupOneCochain₂]

def wedge : List (G →+ R) → List G → R
  | [] => one
  | e :: l => mulCoboundary e (wedge l)

variable (κ)

theorem isInvariantCocycle_wedge (l : List (G →+ R)) : IsInvariantCocycle κ fun _ => wedge l := by
  induction l with
  | nil => exact isInvariantCocycle_one κ
  | cons e l ih => exact ih.hom e

theorem isInvariantCoboundary_wedge_of_not_nodup (two : IsUnit (2 : R)) (l : List (G →+ R)) (h : ¬l.Nodup) : IsInvariantCoboundary₂ κ fun _ => wedge l := by
  obtain ⟨i, hi⟩ := two.exists_left_inv
  have key (e) (l : List (G →+ R)) (h : e ∈ l) : IsInvariantCoboundary₂ κ fun _ => wedge (e :: l) := by
    induction h with
    | head l =>
      simp only [wedge, muld_muld_eq_mul2]
      exact (isInvariantCocycle_wedge κ l).isInvariantCoboundary_cupTwoCochain _ (fun _ u v => -i * (e v - e u) ^ 2) (by simp) fun _ u v w => by
        linear_combination (e v - e u) * (e w - e v) * hi
    | @tail b l _ ih =>
      convert ((isInvariantCocycle_wedge κ l).isInvariantCoboundary_cupTwoCochain _ (fun _ u v => -(e v - e u) * (b v - b u)) (by simp) fun _ _ _ _ => rfl).sub (ih.hom b) using 1
      simp only [wedge, muld_muld_eq_mul2]
      ext y (_ | ⟨u, _ | ⟨v, _ | ⟨w, s⟩⟩⟩) <;> simp [cupTwoCochain]
      ring
  induction l with
  | nil => simp at h
  | cons e l ih =>
    by_cases k : e ∈ l
    exacts [key e l k, (ih (by simpa [k] using h)).hom e]

theorem exists_alternating (two : IsUnit (2 : R)) (A : (Y → List G → R) →ₗ[R] R) (hA : ∀ f, IsInvariantCoboundary₂ κ f → A f = 0) (r : ℕ) :
    ∃ F : (G →+ R) [⋀^Fin r]→ₗ[R] R, ∀ v, F v = A fun _ => wedge (.ofFn v) := by
  let m : (G →+ R) →ₗ[R] Module.End R (List G → R) := mulCoboundary ∘ₗ ⟨⟨fun e => ⇑e, fun _ _ => rfl⟩, fun _ _ => rfl⟩
  let F := (A ∘ₗ LinearMap.pi (fun _ => LinearMap.applyₗ one)).compMultilinearMap
    ((MultilinearMap.mkPiAlgebraFin R r (Module.End R (List G → R))).compLinearMap fun _ => m)
  have hw (l : List (G →+ R)) : (l.map m).prod one = wedge l := by
    induction l with
    | nil => rfl
    | cons e l ih => exact congrArg (mulCoboundary e) ih
  have hF v : F v = A fun _ => wedge (.ofFn v) := by rw [← hw, List.map_ofFn]; rfl
  exact ⟨⟨F, fun v i j e n => (hF v).trans (hA _ (isInvariantCoboundary_wedge_of_not_nodup κ two _ fun h => n (List.nodup_ofFn.1 h e)))⟩, hF⟩

end ArtinAllFields.Zeta.ResidueFormula
