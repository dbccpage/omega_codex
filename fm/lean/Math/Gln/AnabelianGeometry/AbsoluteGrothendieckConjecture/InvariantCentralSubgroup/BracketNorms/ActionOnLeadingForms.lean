import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.InvariantCentralSubgroup.BracketNorms.InvariantFormSubgroup

namespace AbsoluteGrothendieck.ProLSurfaceCentralSubgroup
noncomputable section
variable (l : ℕ) [Fact l.Prime] {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {Y : Type} {wt : Y → ℕ} {K : ℕ → Subgroup G} {ld : ℕ → G → T l Y}

theorem exists_submodule_of_leadingForms (hL : Lead l wt K ld) {d : ℕ} (hd : 1 ≤ d) (H : Subgroup G) (hH : H ≤ K d) :
    ∃ X : Submodule (ZMod l) (T l Y), ∀ e : T l Y, e ∈ X ↔ ∃ g ∈ H, ld d g = e := by
  let S : AddSubgroup (T l Y) :=
    { carrier := {e : T l Y | ∃ g ∈ H, ld d g = e}
      zero_mem' := ⟨1, one_mem _, map_one_eq_zero_of_additiveOn_subgroup (hL.add d hd)⟩
      add_mem' := by
        rintro _ _ ⟨g, hg, rfl⟩ ⟨h, hh, rfl⟩
        exact ⟨g * h, mul_mem hg hh, hL.add d hd g (hH hg) h (hH hh)⟩
      neg_mem' := by
        rintro _ ⟨g, hg, rfl⟩
        exact ⟨g⁻¹, inv_mem hg, map_inv_eq_neg_of_additiveOn_subgroup (hL.add d hd) (hH hg)⟩ }
  exact ⟨AddSubgroup.toZModSubmodule l S, fun _ => Iff.rfl⟩

theorem leadingForm_map_eq_of_leadingForm_eq (hL : Lead l wt K ld) {d : ℕ} (hd : 1 ≤ d) (φ : G →* G) (hφ : Continuous φ)
    {g h : G} (hg : g ∈ K d) (hh : h ∈ K d) (e : ld d g = ld d h) : ld d (φ g) = ld d (φ h) := by
  have h1 : g * h⁻¹ ∈ K d := mul_mem hg (inv_mem hh)
  have h2 : g * h⁻¹ ∈ K (d + 1) := by
    rw [← hL.ker d hd _ h1, hL.add d hd g hg _ (inv_mem hh), map_inv_eq_neg_of_additiveOn_subgroup (hL.add d hd) hh, e,
      add_neg_cancel]
  have h3 := (hL.ker d hd _ (hL.char φ hφ d hd _ h1)).2 (hL.char φ hφ (d + 1) (by omega) _ h2)
  have hg' := hL.char φ hφ d hd g hg
  have hh' := hL.char φ hφ d hd h hh
  rw [map_mul, map_inv, hL.add d hd _ hg' _ (inv_mem hh'), map_inv_eq_neg_of_additiveOn_subgroup (hL.add d hd) hh',
    ← sub_eq_add_neg, sub_eq_zero] at h3
  exact h3

variable {Φ : Type} [Group Φ] {act : Φ →* MulAut G} {N : Subgroup Φ}

theorem leadingForm_act_eq_of_quotient_eq (hL : Lead l wt K ld) (hN : ∀ π ∈ N, Tr l (act π).toMonoidHom)
    (hc : ∀ π : Φ, Continuous (act π)) {d : ℕ} (hd : 1 ≤ d) {π σ : Φ}
    (e : (π : Φ ⧸ N) = (σ : Φ ⧸ N)) {g : G} (hg : g ∈ K d) :
    ld d (act π g) = ld d (act σ g) := by
  have h1 : π⁻¹ * σ ∈ N := QuotientGroup.eq.1 e
  have h2 : ld d (act (π⁻¹ * σ) g) = ld d g :=
    hL.triv (act (π⁻¹ * σ)).toMonoidHom (hc _) (hN _ h1) d hd g hg
  have h3 : act (π⁻¹ * σ) g ∈ K d := hL.char (act (π⁻¹ * σ)).toMonoidHom (hc _) d hd g hg
  have h4 : ld d (act π (act (π⁻¹ * σ) g)) = ld d (act π g) :=
    leadingForm_map_eq_of_leadingForm_eq l hL hd (act π).toMonoidHom (hc π) h3 hg h2
  rw [← MulAut.mul_apply, ← map_mul, mul_inv_cancel_left] at h4
  exact h4.symm

theorem exists_representation_on_leadingForms (hL : Lead l wt K ld) [N.Normal] (hN : ∀ π ∈ N, Tr l (act π).toMonoidHom)
    (hc : ∀ π : Φ, Continuous (act π)) {d : ℕ} (hd : 1 ≤ d) (E : Submodule (ZMod l) (T l Y))
    (hE : ∀ e : T l Y, e ∈ E ↔ ∃ g ∈ K d, ld d g = e) :
    ∃ ρ : Representation (ZMod l) (Φ ⧸ N) E, ∀ (π : Φ ⧸ N) (e : E), ∀ g ∈ K d, ld d g = e →
      (ρ π e : T l Y) = ld d (act π.out g) := by
  choose r hr1 hr2 using fun e : E => (hE e).1 e.2
  have hK : ∀ π : Φ, ∀ g ∈ K d, act π g ∈ K d := fun π g hg =>
    hL.char (act π).toMonoidHom (hc π) d hd g hg
  let u : Φ → E → E := fun π e => ⟨ld d (act π (r e)), (hE _).2 ⟨_, hK π _ (hr1 e), rfl⟩⟩
  have hu : ∀ (π : Φ) (e : E), ∀ g ∈ K d, ld d g = e → (u π e : T l Y) = ld d (act π g) :=
    fun π e g hg h => leadingForm_map_eq_of_leadingForm_eq l hL hd (act π).toMonoidHom (hc π) (hr1 e) hg ((hr2 e).trans h.symm)
  have hadd : ∀ (π : Φ) (e e' : E), u π (e + e') = u π e + u π e' := by
    intro π e e'
    apply Subtype.ext
    rw [hu π (e + e') (r e * r e') (mul_mem (hr1 e) (hr1 e'))
      (by rw [hL.add d hd _ (hr1 e) _ (hr1 e'), hr2, hr2]; rfl), map_mul,
      hL.add d hd _ (hK π _ (hr1 e)) _ (hK π _ (hr1 e'))]
    rfl
  let v : Φ ⧸ N → (E →ₗ[ZMod l] E) := fun π =>
    (AddMonoidHom.mk' (u π.out) (hadd π.out)).toZModLinearMap l
  have hv : ∀ (π : Φ ⧸ N) (e : E), v π e = u π.out e := fun _ _ => rfl
  refine ⟨{ toFun := v, map_one' := ?_, map_mul' := ?_ }, fun π e g hg h => hu π.out e g hg h⟩
  · refine LinearMap.ext fun e => Subtype.ext ?_
    rw [hv, hu _ e _ (hr1 e) (hr2 e), leadingForm_act_eq_of_quotient_eq l hL hN hc hd (σ := 1) (by simp) (hr1 e), map_one,
      MulAut.one_apply, hr2, Module.End.one_apply]
  · intro π σ
    refine LinearMap.ext fun e => Subtype.ext ?_
    rw [Module.End.mul_apply, hv, hv, hv, hu _ e _ (hr1 e) (hr2 e),
      hu π.out (u σ.out e) _ (hK σ.out _ (hr1 e)) rfl,
      leadingForm_act_eq_of_quotient_eq l hL hN hc hd (σ := π.out * σ.out) (by simp) (hr1 e), map_mul, MulAut.mul_apply]

def iteratedLeftCommutator {H : Type} [Group H] (a : H) (j : ℕ) (h : H) : H :=
  (fun x : H => a * x * a⁻¹ * x⁻¹)^[j] h

theorem iteratedLeftCommutator_succ {H : Type} [Group H] (a : H) (j : ℕ) (h : H) :
    iteratedLeftCommutator a (j + 1) h = a * iteratedLeftCommutator a j h * a⁻¹ * (iteratedLeftCommutator a j h)⁻¹ :=
  Function.iterate_succ_apply' _ _ _

theorem iteratedLeftCommutator_mem {H : Type} [Group H] {B : Subgroup H} {a h : H} (ha : a ∈ B) (hh : h ∈ B)
    (j : ℕ) : iteratedLeftCommutator a j h ∈ B := by
  induction j with
  | zero => exact hh
  | succ j ih => rw [iteratedLeftCommutator_succ]; exact mul_mem (mul_mem (mul_mem ha ih) (inv_mem ha)) (inv_mem ih)

theorem map_iteratedLeftCommutator {H : Type} [Group H] (φ : MulAut H) (a h : H) (j : ℕ) :
    φ (iteratedLeftCommutator a j h) = iteratedLeftCommutator (φ a) j (φ h) := by
  induction j with
  | zero => rfl
  | succ j ih => rw [iteratedLeftCommutator_succ, iteratedLeftCommutator_succ, map_mul, map_mul, map_mul, map_inv, map_inv, ih]

theorem leadingForm_iteratedLeftCommutator (hL : Lead l wt K ld) {d : ℕ} (hd : 1 ≤ d) {a h : G} (ha : a ∈ K d)
    (hh : h ∈ K d) (j : ℕ) : iteratedLeftCommutator a j h ∈ K (d * (j + 1)) ∧
      ld (d * (j + 1)) (iteratedLeftCommutator a j h) = (br (ld d a))^[j] (ld d h) := by
  induction j with
  | zero => rw [zero_add, mul_one]; exact ⟨hh, rfl⟩
  | succ j ih =>
    have e : d * (j + 1 + 1) = d + d * (j + 1) := by ring
    have h1 := hL.comm d (d * (j + 1)) hd (Nat.mul_pos hd (Nat.succ_pos j)) a ha _ ih.1
    rw [e, iteratedLeftCommutator_succ, Function.iterate_succ_apply', ← ih.2]
    exact h1

end
end AbsoluteGrothendieck.ProLSurfaceCentralSubgroup
