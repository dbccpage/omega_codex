import Gln.AnabelianGeometry.TeichmullerForms.LGroup.Stability.Annulus

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.Forms.HyperbolicCurveLGroup.Stability
open Function SurfaceGroup

open Push (Letter gen block proPush)

variable {g n : ℕ} {x y : Letter g n} {ξ ζ : ProSurface g (n + 1 + 1)} {w w' : Aut (ProSurface g (n + 1 + 1))}

variable (x ξ w) in
structure IsPush : Prop where
  spin_eq : spin x ξ = ξ
  proj_eq : proj ξ = 1
  proj_apply : ∀ z, proj (w z) = loop x * proj z * (loop x)⁻¹
  apply_cusp : w (incl cusp) = ξ * incl (loop x) * incl cusp * ξ⁻¹ * (incl (loop x))⁻¹
  apply_loop : ∀ y, w (incl (loop y)) =
    rim (leaving x y) (incl (loop x)) ξ * incl (loop y) * (rim (entering x y) (incl (loop x)) ξ)⁻¹

theorem stability_lemma1 (h : Commute (outer w) (outer w')) : ∃ k, ∀ z, w (w' z) = k * w' (w z) * k⁻¹ :=
  (outer_eq_outer.1 (show outer (w * w') = outer (w' * w) from h)).imp fun _ => DFunLike.congr_fun

variable (hyp : 2 < 2 * g + n)
include hyp

theorem cusp_ne_one : cusp (g := g) (n := n) ≠ 1 := fun e => by
  have := power_c_injective (g := g) (by omega) (.last n) (a₁ := η (.ofAdd 1)) (a₂ := 1) (by simpa [cusp, Push.τ] using e)
  simpa using congr(power (.ofAdd 1 : Parity) $this)

theorem exists_power_of_conj {k : ProSurface g (n + 1)} {l} (hl : power cusp l ≠ (1 : ProSurface g (n + 1)))
    (h : k * power cusp l * k⁻¹ = power cusp l) : ∃ m, power cusp m = k :=
  mem_cusp.1 (inertia_malnormal (by omega) hl (mem_cusp.2 ⟨l, rfl⟩) (mem_cusp.2 ⟨l, h.symm⟩)).2

theorem exists_power_of_conj_cusp {k : ProSurface g (n + 1)} (h : k * cusp * k⁻¹ = cusp) : ∃ m, power cusp m = k :=
  exists_power_of_conj hyp (l := η (.ofAdd 1)) (by simpa using cusp_ne_one hyp) (by simpa)

section one
variable (hp : ∀ z, proj (w z) = loop x * proj z * (loop x)⁻¹)
include hp

theorem spin_apply_of_commute (hc : w cusp = cusp) (h : Commute (outer (spin x)) (outer w)) (z) :
    spin x (w z) = w (spin x z) := by
  obtain ⟨k, hk⟩ := stability_lemma1 h
  obtain ⟨l, rfl⟩ := exists_power_of_conj_cusp (k := k) (by omega) (by simpa [hc] using (hk cusp).symm)
  suffices power cusp l = (1 : ProSurface g (n + 1 + 1)) by simp [hk, this]
  have e := hk (incl (loop x))
  rw [widen_incl, proPush_self] at e
  rw [(mem_annulus hyp).1 (mem_annulus_of_conj hyp e), eq_mul_inv_iff_mul_eq] at e
  by_contra hl
  obtain ⟨m, hm⟩ := exists_power_of_conj (by omega) hl (mul_inv_eq_of_eq_mul e)
  have : power 1 m = loop x := by simpa [hp] using congr(proj $hm)
  exact (loop_ne_one hyp x).1 (by simpa [this] using power_pow_eq_one (pow_one (1 : ProSurface g (n + 1))) m)

variable (hs : ∀ z, spin x (w z) = w (spin x z))
include hs

theorem stability_lemma2 {i : Fin 3} (hi : i ≠ 2) (z R) (hR : proPush (loop x) R = R) (hz : proPush (loop x) z ≠ z)
    (h : incl (proPush (loop x) z) = frame x i * incl z * (incl R)⁻¹) : IsConj (frame x i) (w (frame x i)) := by
  obtain ⟨Z, hZ⟩ := (mem_annulus hyp).2 ((hs (frame x i)).trans (congrArg w (congrFun spin_frame i)))
  obtain ⟨Z', hZ'⟩ := (mem_annulus hyp).2 ((hs (incl R)).trans (by simp [hR]))
  obtain ⟨k, hk, hK⟩ := exists_keepsOrder (x := x) (z := w (incl z)) (Z := Z) (Z' := Z') hyp
    (fun e => hz (by simpa [hs, hp] using congr(proj $e))) (by simp [hs, h, hZ, hZ']) i
  have old : incl (proj (frame x i)) = frame x i := by fin_cases i <;> simp [frame] at hi ⊢
  have low := congr(incl (proj $hZ))
  simp only [hp, map_mul, map_inv, old] at low
  obtain ⟨γ, m, rfl⟩ := hK.exists_conj_power (by omega) hk <| by
    have : eval ![basis 0, basis 1, 1] Z = basis 0 * basis i * (basis 0)⁻¹ :=
      frame_injective (x := x) hyp (by simpa [frame] using low)
    have := congr(eval (Pi.mulSingle i (.ofAdd 1) : Fin 3 → Parity) $this)
    rw [map_eval, show _ ∘ _ = (Pi.mulSingle i (.ofAdd 1) : Fin 3 → Parity) from
      funext fun j => by fin_cases j <;> simp [hi]] at this
    simp [this]
  simp only [map_mul, map_inv, map_power, eval_basis, old] at hZ low
  exact ((isConj_iff.2 ⟨_, rfl⟩).trans (isConj_iff.2 ⟨_, low⟩).symm).trans (isConj_iff.2 ⟨_, hZ⟩)

omit hyp in
theorem exists_conjugator {v} (hv : v ≠ 1) (hx : proPush (loop x) v = v) (h : IsConj (incl v) (w (incl v))) :
    ∃ k, spin x k = k ∧ proj k = loop x ∧ w (incl v) = k * incl v * k⁻¹ := by
  obtain ⟨k, hk, e⟩ : ∃ k, proj k = loop x ∧ w (incl v) = k * incl v * k⁻¹ := by
    obtain ⟨k, e⟩ := isConj_iff.1 h
    refine ⟨k * incl ((proj k)⁻¹ * loop x), by simp, e.symm.trans ?_⟩
    simpa [hp, mul_assoc] using congr(k * incl ((proj k)⁻¹ * (proj $e) * proj k) * k⁻¹)
  exact ⟨k, eq_of_conj_eq hv (by simpa [hx, e] using hs (incl v)) (by simp [hk]), hk, e⟩

theorem exists_isPush (hc : ∀ j, IsConj (incl (loop (.inr (.inr j)))) (w (incl (loop (.inr (.inr j)))))) :
    ∃ ξ w', outer w' = outer w ∧ IsPush x ξ w' := by
  obtain ⟨k, sk, pk, hk⟩ := exists_conjugator hp hs (loop_ne_one hyp x).1 (by simp) <| by
    rcases x with i | i | i
    · exact stability_lemma2 hyp hp hs (i := 0) (by decide) (loop (.inr (.inl i))) (cusp * loop (.inl i)) (by simp)
        (spin_loop_ne hyp (by simp)) (by simp [proPush_loop, leaving, entering, rim, frame])
    · exact stability_lemma2 hyp hp hs (i := 0) (by decide) (loop (.inl i))⁻¹ (loop (.inr (.inl i)) * cusp) (by simp)
        (by simpa using spin_loop_ne hyp Sum.inl_ne_inr) (by simp [proPush_loop, leaving, entering, rim, frame, mul_assoc])
    · exact hc i
  obtain ⟨l, sl, pl, hl⟩ := exists_conjugator hp hs (loop_ne_one hyp x).2 (by simp) <| by
    obtain ⟨y, hy⟩ := Push.exists_block hyp x
    have ne := spin_loop_ne hyp (mt (congrArg block) hy)
    rw [map_mul incl]
    obtain h | h := hy.lt_or_gt
    · exact stability_lemma2 hyp hp hs (i := 1) (by decide) _ (loop x * cusp) (by simp) ne (by simp [proPush_earlier h, frame])
    · exact stability_lemma2 hyp hp hs (i := 1) (by decide) (cusp⁻¹ * loop y) (cusp * loop x) (by simp) (by simpa)
        (by simp [stability_lemma3 h, frame, mul_assoc])
  rw [map_mul, map_mul, hk, ← eq_inv_mul_iff_mul_eq] at hl
  have rims (i) : w (incl (rim i (loop x) cusp)) =
      inn (k * (incl (loop x))⁻¹ * rim i (incl (loop x)) (k⁻¹ * l)) (incl (rim i (loop x) cusp)) := by
    fin_cases i <;> simp [rim, hk, hl, mul_assoc]
  refine ⟨k⁻¹ * l, inn (incl (loop x) * k⁻¹) * w, by simp, by simp [sk, sl], by simp [pk, pl],
    by simp [pk, hp, mul_assoc], by simp [hl, mul_assoc], fun y => ?_⟩
  obtain ⟨d, hd⟩ := mem_range_incl (x := x) (i := entering x y) hyp
    (z := (rim (leaving x y) (incl (loop x)) (k⁻¹ * l) * incl (loop y))⁻¹ *
      ((inn (incl (loop x) * k⁻¹) * w) (incl (loop y)) * rim (entering x y) (incl (loop x)) (k⁻¹ * l))) <| by
    have := hs (incl (loop y))
    simp only [innerAut_apply] at rims
    simp only [widen_incl, proPush_loop, map_mul, map_inv, rims] at this
    simp [this, sk, sl, proPush_loop x y, mul_assoc]
  obtain rfl : d = 1 := by simpa [pk, pl, hp, mul_assoc] using congr(proj $hd)
  exact eq_mul_inv_of_mul_eq (inv_mul_eq_one.1 (hd.symm.trans (map_one _))).symm

end one

theorem apply_comm (h : Commute (outer w) (outer w')) (hp : ∀ z, proj (w (w' z)) = proj (w' (w z))) {e} (he : e ≠ 1)
    (hw : w (incl e) = incl e) (hw' : w' (incl e) = incl e) (z) : w (w' z) = w' (w z) := by
  obtain ⟨k, hk⟩ := stability_lemma1 h
  obtain rfl : 1 = k := eq_of_conj_eq he (by simpa [hw, hw'] using hk (incl e)) <|
    innerAut_injective (by omega) <| Aut.ext fun z => by simpa [hk] using (hp (w⁻¹ (w'⁻¹ (incl z)))).symm
  simp [hk]

omit hyp in
theorem conjugator_fixed (h : ∀ z, w (w' z) = w' (w z)) {v} (hv : v ≠ 1) (a) (hw : w (incl v) = incl v)
    (hw' : w' (incl v) = a * incl v * a⁻¹) (hp : proj (w a) = proj a) : w a = a :=
  eq_of_conj_eq hv (by simpa [hw, hw'] using h (incl v)) hp

omit hyp in
theorem inv_apply_eq {a b} : w⁻¹ a = b ↔ a = w b := ⟨fun h => by simp [← h], fun h => by simp [h]⟩

theorem exists_block_lt : ∃ x y : Letter g n, block y < block x := by
  obtain ⟨x⟩ : Nonempty (Letter g n) := Fintype.card_pos_iff.1 (by simp; omega)
  obtain ⟨y, h⟩ := Push.exists_block hyp x
  exact h.lt_or_gt.elim (⟨x, y, ·⟩) (⟨y, x, ·⟩)

variable (h : block y < block x)
include h

theorem pants_ne_one : loop x * cusp * loop y ≠ 1 := fun e => by
  have : basis 0 * basis 2 * basis 1 = 1 :=
    free_injective hyp (mt (congrArg block) h.ne) (by simpa using congr(incl $e))
  simpa using congr(eval ![(.ofAdd 1 : Parity), 1, 1, 1] $this)

variable (hx : IsPush x ξ w) (hy : IsPush y ζ w')
include hx hy

theorem first_relation (hc : Commute (outer ((spin x)⁻¹ * (w * widen (inn cusp)))) (outer w')) :
    w' ξ = ζ * incl (loop y) * ξ * ζ⁻¹ * (incl (loop y))⁻¹ ∧ w (widen (inn cusp) ζ) = ξ * spin x ζ * ξ⁻¹ := by
  obtain ⟨s, hs⟩ : ∃ s, s = (spin x)⁻¹ * inn ξ⁻¹ * w * widen (inn cusp) := ⟨_, rfl⟩
  obtain ⟨v, hv⟩ : ∃ v, v = inn (ζ * incl (loop y))⁻¹ * w' := ⟨_, rfl⟩
  have eq (a b) : s a = b ↔ ξ⁻¹ * w (widen (inn cusp) a) * ξ = spin x b := by
    simp only [hs, Aut.mul_apply, inv_apply_eq, innerAut_apply, inv_inv]
  have wy := hx.apply_loop y
  have wx := hy.apply_loop x
  simp only [leaving, entering, h, h.not_gt, ↓reduceIte] at wy wx
  have sy : s (incl (loop y)) = incl (loop y) :=
    (eq ..).2 (by simp [wy, hx.apply_cusp, proPush_earlier h, rim, mul_assoc])
  have vx : v (incl (loop x)) = incl (loop x) := by simp [hv, wx, rim, mul_assoc]
  have pv (z) : proj (v z) = proj z := by simp [hv, hy.proj_eq, hy.proj_apply, mul_assoc]
  have comm := apply_comm (w := s) (w' := v) hyp (by simpa [hs, hv, mul_assoc] using hc)
    (by simp [hs, pv, hx.proj_apply]) (pants_ne_one hyp h)
    ((eq ..).2 (by simp [wy, hx.apply_loop x, hx.apply_cusp, proPush_earlier h, rim, mul_assoc]))
    (by simp [hv, wx, hy.apply_loop y, hy.apply_cusp, rim, mul_assoc])
  constructor
  · have := conjugator_fixed (fun z => (comm z).symm) (loop_ne_one hyp x).1 (incl (loop x) * incl cusp * ξ⁻¹) vx
      ((eq ..).2 (by simp [hx.apply_loop x, hx.apply_cusp, hx.spin_eq, rim, mul_assoc])) (pv _)
    have := congr(ζ * incl (loop y) * $this⁻¹ * incl (loop x * cusp) * ζ⁻¹ * (incl (loop y))⁻¹)
    simpa [hv, wx, hy.apply_cusp, rim, mul_assoc] using this
  · have ps : proj (s ζ) = 1 := by simp [hs, hx.proj_apply, hy.proj_eq]
    have := conjugator_fixed comm (loop_ne_one hyp y).1 (ζ * incl (loop y))⁻¹ sy
      (by simp [hv, hy.apply_loop y, rim, mul_assoc]) (by simp [sy, ps, hy.proj_eq])
    rw [← (eq ζ ζ).1 (by simpa [sy] using this)]
    group

theorem second_relation (hc : Commute (outer ((spin y)⁻¹ * (widen (inn cusp) * w'))) (outer w)) :
    widen (inn cusp) (ζ⁻¹ * w' ξ * ζ) = spin y ξ := by
  obtain ⟨s, hs⟩ : ∃ s, s = (spin y)⁻¹ * widen (inn cusp) * inn ζ⁻¹ * w' := ⟨_, rfl⟩
  obtain ⟨v, hv⟩ : ∃ v, v = inn (incl (loop x) * ξ)⁻¹ * w := ⟨_, rfl⟩
  have eq (a b) : s a = b ↔ widen (inn cusp) (ζ⁻¹ * w' a * ζ) = spin y b := by
    simp only [hs, Aut.mul_apply, inv_apply_eq, innerAut_apply, inv_inv]
  have wy := hx.apply_loop y
  have wx := hy.apply_loop x
  simp only [leaving, entering, h, h.not_gt, ↓reduceIte] at wy wx
  have sx : s (incl (loop x)) = incl (loop x) := (eq ..).2 (by simp [wx, stability_lemma3 h, rim, mul_assoc])
  have pv (z) : proj (v z) = proj z := by simp [hv, hx.proj_eq, hx.proj_apply, mul_assoc]
  have comm := apply_comm (w := s) (w' := v) hyp (by simpa [hs, hv, mul_assoc] using hc)
    (by simp [hs, pv, hy.proj_apply]) (pants_ne_one hyp h)
    ((eq ..).2 (by simp [wx, hy.apply_loop y, hy.apply_cusp, stability_lemma3 h, rim, mul_assoc]))
    (by simp [hv, wy, hx.apply_loop x, hx.apply_cusp, rim, mul_assoc])
  refine (eq ..).1 ?_
  simpa using conjugator_fixed comm (loop_ne_one hyp x).1 ξ⁻¹ sx (by simp [hv, hx.apply_loop x, rim, mul_assoc])
    (by simp [hs, hy.proj_apply, hx.proj_eq, hy.proj_eq])

theorem IsPush.agree (h₁ : Commute (outer ((spin x)⁻¹ * (w * widen (inn cusp)))) (outer w'))
    (h₂ : Commute (outer ((spin y)⁻¹ * (widen (inn cusp) * w'))) (outer w)) :
    ξ = ζ ∧ w ζ = ζ ∧ w' ζ = ζ ∧ ∃ A, eval ![1, incl cusp, cusp] A = ζ := by
  obtain ⟨r₁, r₂⟩ := first_relation hyp h hx hy h₁
  have r₃ := second_relation hyp h hx hy h₂
  obtain ⟨A, hA⟩ := (mem_annulus hyp).2 hx.spin_eq
  obtain ⟨B, hB⟩ := (mem_annulus hyp).2 hy.spin_eq
  let W (C : Free 3) (u : Free 4) := eval ![u, u * basis 2, basis 3] C
  have key : basis 1 * W A (basis 0) * (W B (basis 1))⁻¹ * (basis 1)⁻¹ * W B (basis 1) =
      W A (basis 1 * basis 0 * (basis 1)⁻¹) := by
    refine free_injective hyp (mt (congrArg block) h.ne) (EquivLike.injective (widen (inn cusp)) ?_)
    rw [r₁, ← hA, ← hB] at r₃
    simpa [W, frame, stability_lemma3 h, mul_assoc] using r₃
  have low : eval ![1, cusp (g := g) (n := n), 1] A = 1 := by
    have : eval ![basis 0, basis 1, 1] A = 1 :=
      frame_injective (x := x) hyp (by simpa [← hA, frame] using congr(incl $hx.proj_eq))
    simpa using congr(eval ![1, cusp (g := g) (n := n), 1] $this)
  simp only [frame] at hA hB
  have solve (l) {a b} (hp : proj a = proj b) (e : incl (loop l) * a * b⁻¹ * (incl (loop l))⁻¹ * b = a) :
      a = (b : ProSurface g (n + 1 + 1)) :=
    inv_injective (eq_of_conj_eq (loop_ne_one hyp l).1
      (by simpa [mul_assoc] using congr(a⁻¹ * $e * b⁻¹ * incl (loop l) * b)) (by simp [hp]))
  have hζ : eval ![1, incl cusp, cusp] A = ζ := solve y (by simp [low, hy.proj_eq])
    (by simpa [W, hB] using congr(eval ![1, incl (loop y), incl cusp, cusp] $key))
  have hB' : eval ![incl (loop x), incl (loop x) * incl cusp, cusp] B = ζ := by
    have : W B (basis 1) = W A 1 := free_injective hyp (mt (congrArg block) h.ne) (by simp [W, hB, hζ])
    simpa [W, hζ] using congr(eval ![1, incl (loop x), incl cusp, cusp] $this)
  have e : ξ = ζ := solve x (by rw [hx.proj_eq, hy.proj_eq])
    (by simpa [W, hA, hB'] using congr(eval ![incl (loop x), incl (loop x), incl cusp, cusp] $key))
  exact ⟨e, by simpa [e, ← hζ] using r₂, by simpa [e] using r₁, A, hζ⟩

omit h hx hy in
theorem exists_pushed_word (P : ProSurface g (n + 1) →* Aut (ProSurface g (n + 1 + 1)))
    (hc : ∀ p, P p cusp = cusp) (hp : ∀ p z, proj (P p z) = p * proj z * p⁻¹)
    (hj : ∀ p j, IsConj (incl (loop (.inr (.inr j)))) (P p (incl (loop (.inr (.inr j))))))
    (hs : ∀ x p, outer (spin x) * outer (P p) = outer (P (proPush (loop x) p)) * outer (spin x))
    (ht : outer (P cusp) = outer (widen (inn cusp))) :
    ∃ ξ, proj ξ = 1 ∧ (∃ A, eval ![1, incl cusp, cusp] A = ξ) ∧ ∀ x, ∃ w, outer w = outer (P (loop x)) ∧
      ∀ z, w (adjoin incl ξ z) = adjoin incl ξ (proPush (incl (loop x)) z) := by
  choose ξ w ho hw using fun x => exists_isPush hyp (hp (loop x))
    (spin_apply_of_commute hyp (hp _) (hc _) ((hs x _).trans (by rw [proPush_self]))) (hj _)
  have comm {S M Y : Out (ProSurface g (n + 1 + 1))} (e : S * Y = M * Y * M⁻¹ * S) : Commute (S⁻¹ * M) Y := by
    simpa [commute_iff_eq, mul_assoc] using congr(S⁻¹ * $e.symm * S⁻¹ * M)
  have pair {x y} (h : block y < block x) := (hw x).agree hyp h (hw y)
    (by rw [map_mul, map_inv]; exact comm (by simp [ho, hs, proPush_earlier h, ht]))
    (by rw [map_mul, map_inv]; exact comm (by simp [ho, hs, stability_lemma3 h, ht]))
  obtain ⟨x, y, h⟩ := exists_block_lt hyp
  obtain ⟨e, -, -, hA⟩ := pair h
  refine ⟨ξ y, (hw y).proj_eq, hA, fun l => ⟨w l, ho l, ?_⟩⟩
  have : ξ l = ξ y ∧ w l (ξ y) = ξ y := by
    obtain hl | hl : block y < block l ∨ block l < block x := by omega
    · exact ⟨(pair hl).1, (pair hl).2.1⟩
    · rw [← e, (pair hl).1]
      exact ⟨rfl, (pair hl).2.2.1⟩
  exact ext_incl (by simp [(hw l).apply_loop, proPush_incl_loop, this]) (by simp [this])

end MainClauses.AnabelianReciprocity.Forms.HyperbolicCurveLGroup.Stability
