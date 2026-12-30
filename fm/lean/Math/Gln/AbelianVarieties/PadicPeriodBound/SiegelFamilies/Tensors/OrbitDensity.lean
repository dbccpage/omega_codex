import Gln.AbelianVarieties.PadicPeriodBound.SiegelFamilies.Tensors.BihomogeneousForms

open Matrix
noncomputable section
namespace MumfordTateTateForms.LG.LevelRing.R
variable {L G : Type} [Field L] [Group G] (m : G →* M2 L) {p q : V L} {a b : ℕ} {F : V L → V L → L}

theorem det_ne (u : G) : (m u).det ≠ 0 := ((isUnit_iff_isUnit_det _).1 ((Group.isUnit u).map m)).ne_zero
theorem back (u : G) (x : V L) : m u⁻¹ *ᵥ m u *ᵥ x = x := by rw [mulVec_mulVec, ← map_mul, inv_mul_cancel, map_one, one_mulVec]
theorem mv_ne (u : G) {x : V L} (h : x ≠ 0) : m u *ᵥ x ≠ 0 := fun k => h (by rw [← back m u x, k, mulVec_zero])
theorem areaForm_mulVec_mulVec (M : M2 L) (x y : V L) : dt (M *ᵥ x) (M *ᵥ y) = M.det * dt x y := by
  simp only [dt, det_fin_two, mulVec, dotProduct, Fin.sum_univ_two]; ring
theorem ex_form {x : V L} (h : x ≠ 0) : ∃ φ : V L, φ ⬝ᵥ x ≠ 0 := by
  obtain ⟨i, hi⟩ := Function.ne_iff.1 h
  exact ⟨Pi.single i 1, by simpa using hi⟩
theorem line_eq {x y : V L} (hx : x ≠ 0) (hy : y ≠ 0) (h : dt x y = 0) : Submodule.span L {y} = Submodule.span L {x} := by
  obtain ⟨φ, k⟩ := ex_form hx
  have e : (φ ⬝ᵥ x) • y = (φ ⬝ᵥ y) • x := funext fun i => by simpa [h] using key φ (Pi.single i 1) x y
  have k' : φ ⬝ᵥ y ≠ 0 := fun c => by
    rw [c, zero_smul, smul_eq_zero] at e
    exact e.elim k hy
  rw [← Submodule.span_singleton_smul_eq (IsUnit.mk0 _ k) y, e, Submodule.span_singleton_smul_eq (IsUnit.mk0 _ k')]

def Van (p q : V L) (F : V L → V L → L) : Prop := ((fun u => Submodule.span L {m u *ᵥ p}) '' {u | F (m u *ᵥ p) (m u *ᵥ q) ≠ 0}).Finite
def FormNonvanishing (F : V L → V L → L) : Prop := ∃ x ≠ 0, ∃ y, F x y ≠ 0
variable {m}

theorem Van.comp (h : Van m p q F) (v : G) : Van m p q fun x y => F (m v *ᵥ x) (m v *ᵥ y) := by
  refine (h.image (Submodule.map (toLin' (m v⁻¹)))).subset ?_
  rintro _ ⟨u, hu, rfl⟩
  refine ⟨_, ⟨v * u, by simpa only [Set.mem_setOf_eq, map_mul, mulVec_mulVec] using hu, rfl⟩, ?_⟩
  simp only [Submodule.map_span, Set.image_singleton, toLin'_apply, map_mul, ← mulVec_mulVec, back]

theorem low2 (hd : dt p q ≠ 0) (h : IsBihomogeneousForm₂ a b F) (h0 : ∀ x, F x x = 0) (n : FormNonvanishing F) (v : Van m p q F) :
    ∃ b' < b, ∃ a' H, IsBihomogeneousForm₂ a' b' H ∧ Van m p q H ∧ FormNonvanishing H := by
  obtain ⟨x, x0, y, n⟩ := n
  obtain ⟨φ, k⟩ := ex_form x0
  obtain ⟨H, z, d, e⟩ := h.div2 φ
  simp only [h0, mul_zero, zero_add] at e
  have n' : H x y ≠ 0 := right_ne_zero_of_mul (e x y ▸ mul_ne_zero (pow_ne_zero _ k) n)
  rcases b with _ | b
  · exact (n' (z rfl _ _)).elim
  refine ⟨b, by omega, _, H, d b rfl, v.subset (Set.image_mono fun u hu => ?_), x, x0, y, n'⟩
  exact right_ne_zero_of_mul ((e _ _).trans_ne (mul_ne_zero (areaForm_mulVec_mulVec _ p q ▸ mul_ne_zero (det_ne m u) hd) hu))

theorem low1 (hp : p ≠ 0) (h : IsBihomogeneousForm₂ a b F) {w} (w0 : w ≠ 0) (h0 : ∀ y, F w y = 0) (n : FormNonvanishing F) (v : Van m p q F) :
    ∃ a' < a, ∃ H, IsBihomogeneousForm₂ a' b H ∧ Van m p q H ∧ FormNonvanishing H := by
  obtain ⟨x, x0, y, n⟩ := n
  obtain ⟨φ, k⟩ := ex_form w0
  obtain ⟨H, z, d, e⟩ := h.div1 φ w
  simp only [h0, mul_zero, zero_add] at e
  have n' : H x y ≠ 0 := right_ne_zero_of_mul (e x y ▸ mul_ne_zero (pow_ne_zero _ k) n)
  rcases a with _ | a
  · exact (n' (z rfl _ _)).elim
  refine ⟨a, by omega, H, d a rfl, (v.insert (Submodule.span L {w})).subset ?_, x, x0, y, n'⟩
  rintro _ ⟨u, hu, rfl⟩
  by_cases c : dt w (m u *ᵥ p) = 0
  · exact .inl (line_eq w0 (mv_ne m u hp) c)
  · exact .inr ⟨u, right_ne_zero_of_mul ((e _ _).trans_ne (mul_ne_zero c hu)), rfl⟩

theorem dense' [IsAlgClosed L] (hE : ¬Elm m) (hd : dt p q ≠ 0) (b : ℕ) : ∀ a F, IsBihomogeneousForm₂ a b F → Van m p q F → ¬FormNonvanishing F := by
  have hp : p ≠ 0 := fun c => hd (by simp [dt, c])
  induction b using Nat.strong_induction_on with | _ b ib =>
  have k2 : ∀ a F, IsBihomogeneousForm₂ a b F → Van m p q F → FormNonvanishing F → ∃ x, F x x ≠ 0 := fun a F h v n => by
    by_contra! c
    obtain ⟨b', l, a', H, h', v', n'⟩ := low2 hd h c n v
    exact ib b' l a' H h' v' n'
  intro a
  induction a using Nat.strong_induction_on with | _ a ia =>
  intro F h v n
  obtain ⟨z, hz⟩ := k2 a F h v n
  rcases (a + b).eq_zero_or_pos with c | c
  · obtain ⟨rfl, rfl⟩ : a = 0 ∧ b = 0 := by omega
    have e : ∀ x y, F 0 0 = F x y := fun x y => by simpa using h.hom 0 0 x y
    refine hE ⟨p, hp, v.subset ?_⟩
    rintro _ ⟨u, rfl⟩
    exact ⟨u, fun k => hz ((e _ _).symm.trans ((e _ _).trans k)), rfl⟩
  obtain ⟨w, w0, hw⟩ := h.root c
  obtain ⟨y, hy⟩ : ∃ y, F w y ≠ 0 := by
    by_contra! c
    obtain ⟨a', l, H, h', v', n'⟩ := low1 hp h w0 c n v
    exact ia a' l H h' v' n'
  refine hE ⟨w, w0, (h.fin hz).subset ?_⟩
  rintro _ ⟨u, rfl⟩
  refine ⟨_, ⟨mv_ne m u w0, ?_⟩, rfl⟩
  by_contra c
  have hQ := h.comp (m u)
  obtain ⟨x, hx⟩ := k2 _ _ (((h.diag.mul hQ).add ((hQ.diag.mul h).smul (-1))).of (fun _ _ => rfl) rfl (zero_add b))
    ((v.union (v.comp u)).subset (by
      rw [← Set.image_union]
      refine Set.image_mono fun s hs => ?_
      by_contra k
      simp only [Set.mem_union, Set.mem_setOf_eq, not_or, not_not] at k
      exact hs (by simp only [k.1, k.2, mul_zero, add_zero]))) ⟨w, w0, y, by
      simp only [hw, zero_mul, zero_add]; exact mul_ne_zero (by simp) (mul_ne_zero c hy)⟩
  exact hx (by ring)

theorem dense [IsAlgClosed L] (hE : ¬Elm m) (hd : dt p q ≠ 0) (h : IsBihomogeneousForm₂ a b F) (v : ∀ u, F (m u *ᵥ p) (m u *ᵥ q) = 0) (x y) : F x y = 0 := by
  have k := dense' hE hd b a F h (Set.finite_empty.subset fun _ ⟨u, hu, _⟩ => hu (v u))
  simp only [FormNonvanishing, not_exists, not_and, not_not] at k
  by_cases c : x = 0
  · simpa [c, k ![0, 1] (by simp) y] using h.hom 0 1 ![0, 1] y
  · exact k x c y

theorem comm_of_fix {A B : M2 L} {v : V L} (v0 : v ≠ 0) (hA : A *ᵥ v = v) (dA : A.det = 1) (hB : B *ᵥ v = v) (dB : B.det = 1) : A * B = B * A := by
  obtain ⟨φ, k⟩ := ex_form v0
  have e : ∀ A : M2 L, A *ᵥ v = v → A.det = 1 → ∀ x, ∃ c : L, (A - 1) *ᵥ x = c • v := fun A h d x => by
    have : dt v ((A - 1) *ᵥ x) = 0 := by
      have := areaForm_mulVec_mulVec A v x
      rw [h, d] at this
      simp only [sub_mulVec, one_mulVec, dt, Pi.sub_apply] at this ⊢
      linear_combination this
    refine ⟨(φ ⬝ᵥ v)⁻¹ * (φ ⬝ᵥ ((A - 1) *ᵥ x)), funext fun i => ?_⟩
    have r := key φ (Pi.single i 1) v ((A - 1) *ᵥ x)
    simp only [this, single_dotProduct, one_mul, zero_mul, add_zero] at r
    rw [Pi.smul_apply, smul_eq_mul, mul_assoc, ← r, inv_mul_cancel_left₀ k]
  have z : ∀ A B : M2 L, A *ᵥ v = v → B *ᵥ v = v → B.det = 1 → (A - 1) * (B - 1) = 0 := fun A B hA hB dB => by
    refine toLin'.injective (LinearMap.ext fun x => ?_)
    obtain ⟨c, hc⟩ := e B hB dB x
    rw [toLin'_apply, ← mulVec_mulVec, hc, mulVec_smul, sub_mulVec, hA, one_mulVec]
    simp
  have := (z A B hA hB dB).trans (z B A hB hA dA).symm
  simp only [sub_mul, mul_sub, mul_one, one_mul] at this
  linear_combination (norm := abel1) this

theorem solv (hi : Function.Injective m) {v : V L} (v0 : v ≠ 0) (h : ∀ u, ∃ c : L, c • v = m u *ᵥ v) : Group.IsSolvable G := by
  choose c hc using h
  let χ : G →* L :=
    { toFun := c
      map_one' := smul_left_injective L v0 (by simp [hc])
      map_mul' := fun s t => smul_left_injective L v0 (by
        simp only [hc, map_mul, ← mulVec_mulVec]
        rw [← hc t, mulVec_smul, ← hc s, smul_smul, mul_comm]) }
  let f := (χ.prod (detMonoidHom.comp m)).toHomUnits
  have k : ∀ s : f.ker, m s *ᵥ v = v ∧ (m s).det = 1 := fun s => by
    have := Prod.ext_iff.1 (congrArg Units.val (MonoidHom.mem_ker.1 s.2))
    exact ⟨by rw [← hc, show c s = 1 from this.1, one_smul], this.2⟩
  haveI : Group.IsSolvable f.ker := Group.isSolvable_of_comm fun s t => Subtype.ext (hi (by
    simpa only [Subgroup.coe_mul, map_mul] using comm_of_fix v0 (k s).1 (k s).2 (k t).1 (k t).2))
  exact Group.isSolvable_of_ker_le_range f.ker.subtype f (by simp)

theorem not_elm (hi : Function.Injective m) (hN : NS G) : ¬Elm m := by
  rintro ⟨v, v0, hf⟩
  letI : MulAction G (Submodule L (V L)) :=
    { smul := fun u W => W.map (toLin' (m u))
      one_smul := fun W => by change W.map _ = W; simp
      mul_smul := fun s t W => by change W.map _ = (W.map _).map _; rw [map_mul, toLin'_mul, Submodule.map_comp] }
  have e : ∀ u : G, u • Submodule.span L {v} = Submodule.span L {m u *ᵥ v} := fun u => by
    change Submodule.map _ _ = _
    simp only [Submodule.map_span, Set.image_singleton, toLin'_apply]
  haveI : Finite (MulAction.orbit G (Submodule.span L {v})) := by simpa only [MulAction.orbit, e] using hf.to_subtype
  haveI := Finite.of_equiv _ (MulAction.orbitEquivQuotientStabilizer G (Submodule.span L {v}))
  refine hN (MulAction.stabilizer G (Submodule.span L {v})) Subgroup.finiteIndex_of_finite_quotient
    (solv (m := m.comp (Subgroup.subtype _)) (hi.comp Subtype.val_injective) v0 fun u => Submodule.mem_span_singleton.1 ?_)
  have := (e u).symm.trans u.2
  exact this.le (Submodule.mem_span_singleton_self _)
end MumfordTateTateForms.LG.LevelRing.R
