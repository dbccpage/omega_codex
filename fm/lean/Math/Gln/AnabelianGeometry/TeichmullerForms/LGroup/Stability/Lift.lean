import Gln.AnabelianGeometry.TeichmullerForms.LGroup.Stability.PointPushes
import Gln.AnabelianGeometry.TeichmullerForms.LGroup.TripodMap

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.Forms.HyperbolicCurveLGroup.Stability
open Function SurfaceGroup

open Push (Letter block proPush)

variable {g n : ℕ} {β : Aut (ProSurface g (n + 1))} {w : Aut (ProSurface g (n + 1 + 1))}

theorem proPush_mem (p) : proPush p ∈ pushes g n :=
  denseRange_η.induction_on (p := (proPush · ∈ pushes g n)) p (isClosed_closure.preimage (map_continuous proPush))
    fun p => subset_closure ⟨_, ⟨Push.pushHom_mem p, _, Push.map_pushHom fillLast Push.fill_τ p⟩, (Push.proPush_η p).symm⟩

theorem isConj_of_mem_pushes (h : β ∈ pushes g n) (i) : IsConj (η (c i)) (β (η (c i))) := by
  refine isConj_iff.2 (closure_minimal (t := (fun β : Aut (ProSurface g (n + 1)) => β (η (c i))) ⁻¹'
    Set.range fun γ => γ * η (c i) * γ⁻¹) ?_
    ((isCompact_range (by fun_prop)).isClosed.preimage (Aut.continuous_apply _)) h)
  rintro _ ⟨f, hf, rfl⟩
  simpa using η.map_isConj (hf.1 i)

theorem incl_castSucc_cusp (j : Fin n) : incl (η (c (g := g) j.castSucc)) = η (c j.castSucc.castSucc) := by simp [incl]

theorem tripod_y : tripod (g := g) (n := n) (η (c 1)) = cusp := TripodMap.tripod_y

theorem widen_innerAut_mem_pushes (m) : widen (inn (power cusp m)) ∈ pushes g (n + 1) := by
  have h (z) : TripodMap.twist g n m (incl z) = incl z := TripodMap.twist_splitLast m z
  have h' := TripodMap.twist_tripod (g := g) (n := n) m (η (c 1))
  rw [tripod_y, show TripodMap.lastCuspsLoop g n = incl cusp from TripodMap.separatingCurve_eq_splitLast] at h'
  rw [← mul_mem_cancel_right (TripodMap.twist_mem_pushes m),
    show widen _ * _ = inn (incl (power cusp m)) from Aut.ext (ext_incl (by simp [h]) (by simp [h', power_commute]))]
  exact innerAut_mem_braids _ _

theorem image_inertia (h : β cusp = cusp) : β '' inertia g (.last n) = inertia g (.last n) :=
  Set.EqOn.image_eq_self fun z hz => by obtain ⟨m, rfl⟩ := mem_cusp.1 hz; simp [h]

structure Normalises (β : Aut (ProSurface g (n + 1))) : Prop where
  keepsCusps : KeepsCusps β
  inertia_iff : ∀ z, β z ∈ inertia g (.last n) ↔ z ∈ inertia g (.last n)
  pushes_iff : ∀ p, β * p * β⁻¹ ∈ pushes g n ↔ p ∈ pushes g n

theorem Normalises.inv (h : Normalises β) : Normalises β⁻¹ :=
  ⟨fun i => MapsCusp.inv (h.keepsCusps i), fun z => by rw [← h.inertia_iff, Aut.apply_inv_self],
    fun p => by rw [← h.pushes_iff]; simp [mul_assoc]⟩

theorem Normalises.exists_power (h : Normalises β) : ∃ m, power cusp m = β cusp :=
  mem_cusp.1 ((h.inertia_iff _).2 cusp_mem)

structure Intertwines (β : Aut (ProSurface g (n + 1))) (γ : ProSurface g (n + 1 + 1) →ₜ* ProSurface g (n + 1 + 1)) :
    Prop where
  apply_incl : ∀ z, γ (incl z) = incl (β z)
  proj_apply : ∀ z, proj (γ z) = β (proj z)
  push : ∀ p, ∃ k, ∀ z, γ (proPush (incl p) z) = k * proPush (incl (β p)) (γ z) * k⁻¹

variable (hyp : 2 < 2 * g + n)
include hyp

theorem outer_eq_push (hw : w ∈ pushes g (n + 1)) (hc : w cusp = cusp) {p}
    (hp : ∀ z, proj (w z) = p * proj z * p⁻¹) : outer w = outer (proPush (incl p)) := by
  have hm := mul_mem hw (proPush_mem (incl p⁻¹))
  obtain ⟨k, -, e⟩ := eq_innerAut_of_fillLast_eq (by omega) (fun q hq => mul_mem (mul_mem hm hq) (inv_mem hm))
    (image_inertia (by simp [hc, -map_inv])) fun z => show proj _ = proj z by simp [hp, mul_assoc, -map_inv]
  exact outer_eq_outer.2 ⟨k, by simp [← e]⟩

theorem mem_pushes_iff : w ∈ pushes g (n + 1) ↔ ∃ p, outer w = outer (proPush (incl p)) := by
  refine ⟨fun h => ?_, fun ⟨p, h⟩ => ?_⟩
  · obtain ⟨k, hk⟩ := isConj_iff.1 (isConj_of_mem_pushes h (.last _)).symm
    have hm := mul_mem (innerAut_mem_braids _ k) h
    obtain ⟨p, hp⟩ := fill_of_mem_braids hm
    exact ⟨p, by simpa using outer_eq_push hyp hm hk hp⟩
  · obtain ⟨k, rfl⟩ := outer_eq_outer.1 h
    exact mul_mem (innerAut_mem_braids _ k) (proPush_mem _)

theorem widen_push (h : β ∈ pushes g n) (hc : β cusp = cusp) (p) :
    outer (widen β * proPush (incl p) * (widen β)⁻¹) = outer (proPush (incl (β p))) := by
  refine outer_eq_push hyp ?_ (by simp) (by simp)
  obtain ⟨γ, φ, hγ, hφ, hi : ∀ z, γ (incl z) = incl (β z), ht⟩ :=
    (extends_of_mem_braids h).exists_glued (by omega) (image_inertia hc)
  obtain ⟨k, rfl⟩ := outer_eq_outer.1 hφ
  replace ht (z) : γ (tripod z) = tripod k * tripod z * (tripod k)⁻¹ := by simp [ht]
  have seam := ht (η (c 0) * η (c 1))
  rw [← TripodMap.separatingCurve_eq_tripod, show TripodMap.lastCuspsLoop g n = incl cusp from TripodMap.separatingCurve_eq_splitLast, hi, hc] at seam
  obtain ⟨l, hl⟩ := mem_range_of_commute (cusp_ne_one hyp) (eq_mul_inv_iff_mul_eq.1 seam)
  obtain ⟨m, rfl⟩ := exists_power_of_conj_cusp hyp (k := l) (by simpa [← hl] using congr(proj $seam.symm))
  specialize ht (η (c 1))
  rw [tripod_y, ← hl] at ht
  obtain ⟨q, hq, e⟩ : ∃ q ∈ pushes g (n + 1), widen β = q * γ :=
    ⟨_, mul_mem (widen_innerAut_mem_pushes m) (innerAut_mem_braids _ (incl (power cusp m))⁻¹),
      Aut.ext (ext_incl (by simp [hi, mul_assoc, power_commute]) (by simp [ht, mul_assoc])
        (hm' := map_mul _))⟩
  simpa [e, mul_assoc] using mul_mem (mul_mem hq ((hγ.normalises _).2 (proPush_mem (incl p)))) (inv_mem hq)

theorem Normalises.exists_intertwines (h : Normalises β) :
    ∃ γ, Intertwines β γ ∧ ∃ A, eval ![1, incl (β cusp), cusp] A = γ cusp := by
  obtain ⟨ξ, hξ, ⟨A, hA⟩, H⟩ := exists_pushed_word hyp
    (.mk' (fun p => (widen β)⁻¹ * proPush (incl (β p)) * widen β) (by simp [mul_assoc])) (by simp) (by simp)
    (fun p j => by
      obtain ⟨k, m, e : β (loop (.inr (.inr j))) = _⟩ := (mapsCusp_iff (by omega)).1 (h.keepsCusps j.castSucc)
      obtain ⟨l, hl⟩ := isConj_iff.1 (isConj_of_mem_pushes (proPush_mem (incl (β p))) j.castSucc.castSucc)
      refine isConj_iff.2 ⟨(widen β)⁻¹ (proPush (incl (β p)) (incl k) * l * (incl k)⁻¹), EquivLike.injective (widen β) ?_⟩
      have := map_power (inn l) (η (c j.castSucc.castSucc)) m
      rw [innerAut_apply, innerAut_apply, hl] at this
      simp [e, incl_castSucc_cusp, ← this, mul_assoc])
    (fun x p => by
      obtain ⟨m, hm⟩ := h.inv.exists_power
      have := widen_push hyp ((h.pushes_iff _).2 (proPush_mem (loop x)))
        (by rw [Aut.mul_apply, Aut.mul_apply, ← hm, map_power, proPush_cusp, hm, Aut.apply_inv_self]) (β p)
      simp only [Aut.mul_apply, Aut.inv_apply_self] at this
      simp [← this, mul_assoc])
    (by
      obtain ⟨m, hm⟩ := h.exists_power
      have := outer_eq_push (p := β cusp) hyp (hm ▸ widen_innerAut_mem_pushes m :) (by simp) (by simp)
      simp [← this, ← conj_innerAut, mul_assoc])
  obtain ⟨γ, hγ⟩ : ∃ γ : _ →ₜ* _, ∀ z, γ z = widen β (adjoin incl ξ z) := ⟨(widen β).hom.comp (adjoin incl ξ), fun _ => rfl⟩
  refine ⟨γ, ⟨by simp [hγ], ext_incl (by simp [hγ]) (by simp [hγ, hξ]), ?_⟩, A, by simp [hγ, ← hA]⟩
  refine mem_of_loop
    { carrier := {p | ∃ k, ∀ z, γ (proPush (incl p) z) = k * proPush (incl (β p)) (γ z) * k⁻¹}
      one_mem' := ⟨1, by simp⟩
      mul_mem' := fun {p q} ⟨k, hk⟩ ⟨l, hl⟩ => ⟨k * proPush (incl (β p)) l, by simp [hk, hl, mul_assoc]⟩
      inv_mem' := fun {p} ⟨k, hk⟩ => ⟨(proPush (incl (β p)))⁻¹ k⁻¹,
        (EquivLike.surjective (proPush (incl p))).forall.2 (by simp [hk, mul_assoc])⟩ } ?_ fun x => ?_
  · convert continuous_fst.isClosedMap _ (isClosed_iInter fun z => isClosed_eq
      (f := fun p : ProSurface g (n + 1) × ProSurface g (n + 1 + 1) => γ (proPush (incl p.1) z))
      (g := fun p => p.2 * proPush (incl (β p.1)) (γ z) * p.2⁻¹) (by fun_prop) (by fun_prop))
    ext
    simp
  · obtain ⟨w, e, hw⟩ := H x
    obtain ⟨k, rfl⟩ := outer_eq_outer.1 e
    exact ⟨widen β k, by simp [hγ, ← hw]⟩

theorem Intertwines.surjective {γ γ'} (h : Intertwines β γ) (h' : Intertwines β⁻¹ γ') : Surjective γ := by
  refine LeftInverse.surjective (g := γ') (ext_incl (by simp [h.apply_incl, h'.apply_incl]) ?_)
  obtain ⟨x, y, hxy⟩ := exists_block_lt hyp
  obtain ⟨k, hk⟩ : ∃ k, ∀ z, γ (γ' (proPush (incl (loop x)) (incl z))) = k * proPush (incl (loop x)) (incl z) * k⁻¹ := by
    obtain ⟨⟨k, hk⟩, l, hl⟩ := And.intro (h.push (β⁻¹ (loop x))) (h'.push (loop x))
    exact ⟨γ l * k, by simp [hk, hl, h.apply_incl, h'.apply_incl, mul_assoc]⟩
  obtain rfl : 1 = k := eq_of_conj_eq (loop_ne_one hyp x).1
    (by simpa [proPush_incl_loop, rim, h.apply_incl, h'.apply_incl] using hk (loop x)) <|
    innerAut_injective (by omega) <| Aut.ext fun z => by
      simpa [h.proj_apply, h'.proj_apply, mul_assoc] using congr(proj $(hk ((loop x)⁻¹ * z * loop x)))
  exact mul_left_cancel (a := incl (loop x)) (eq_of_conj_eq (loop_ne_one hyp y).1
    (by simpa [proPush_incl_loop, leaving, entering, hxy, rim, h.apply_incl, h'.apply_incl] using hk (loop y))
    (by simp [h.proj_apply, h'.proj_apply]))

theorem exists_conj_power {z Z} (hZ : eval ![η (c (Fin.last n).castSucc), cusp] Z = z)
    (h : ∀ p ∈ pushes g (n + 1), IsConj z (p z)) (odd : adjoin 1 (.ofAdd 1 : Parity) z ≠ 1) :
    ∃ i, (i = (Fin.last n).castSucc ∨ i = .last _) ∧ ∃ k m, z = k * power (η (c i)) m * k⁻¹ := by
  subst hZ
  have first := eq_mul_inv_of_mul_eq (incl_cusp (g := g) (n := n)).symm
  obtain ⟨i, hi⟩ : ∃ i, eval (Pi.mulSingle i (.ofAdd 1) : Fin 2 → Parity) Z ≠ 1 := by
    contrapose! odd
    rw [map_eval, ext_basis (eval _) (eval (Pi.mulSingle 0 (.ofAdd 1)) * eval (Pi.mulSingle 1 (.ofAdd 1)))
      (by simp [first]; rfl)]
    simp [odd]
  suffices KeepsOrder i Z 1 by
    obtain ⟨k, m, rfl⟩ := this.exists_conj_power le_rfl one_ne_zero hi
    simp only [map_mul, map_inv, map_power, eval_basis]
    fin_cases i
    exacts [⟨_, .inl rfl, _, m, rfl⟩, ⟨_, .inr rfl, _, m, rfl⟩]
  intro Q _ _ _ _ v m k hv
  have key (m : Q) : eval ![m * v 0 * m⁻¹, v 1] Z ^ k = 1 := by
    obtain ⟨x, -⟩ := exists_block_lt hyp
    obtain ⟨_, _, _, _, _, f, ι, hι, hf, -⟩ := exists_extension x hyp (1 : Q →* Unit) (fun _ => ⟨1, rfl⟩) 1
      ![(v 1)⁻¹ * m, (v 1)⁻¹ * m * (v 0 * v 1), v 1] fun _ => rfl
    obtain ⟨h₀, h₁, h₂⟩ : f (incl (loop x)) = _ ∧ f (incl (loop x) * incl cusp) = _ ∧ f cusp = _ :=
      ⟨congrFun hf 0, congrFun hf 1, congrFun hf 2⟩
    replace h₁ : f (η (c (Fin.last n).castSucc)) = ι (v 0) := by simpa [incl_cusp, h₀, h₂] using h₁
    have : ι (eval ![v 0, v 1] Z ^ k) = 1 := by rw [show ![v 0, v 1] = v from FinVec.etaExpand_eq v, hv, map_one]
    simp only [map_pow, map_eval, comp_cons, comp_nil] at this
    obtain ⟨l, hl⟩ := isConj_iff.1 (h _ (proPush_mem (incl (loop x))))
    exact hι (by simpa [proPush_incl_cusp, h₀, h₁, h₂, this] using congr(f $hl.symm ^ k))
  obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
  · rw [show update v 0 _ = ![m * v 0 * m⁻¹, v 1] by simp [funext_iff], mul_one, key]
  · rw [show update v 1 _ = inn m ∘ ![m⁻¹ * v 0 * m⁻¹⁻¹, v 1] by simp [funext_iff, mul_assoc], mul_one,
      ← map_eval, ← map_pow, key, map_one]

theorem Normalises.exists_isStep (h : Normalises β) : ∃ γ, IsStep β γ := by
  obtain ⟨γ, hγ, A, hA⟩ := h.exists_intertwines hyp
  have onto := hγ.surjective hyp (h.inv.exists_intertwines hyp).choose_spec.1
  obtain ⟨γ, rfl⟩ : ∃ δ : Aut _, δ.hom = γ := ⟨.ofBijective γ ⟨Completion.injective_of_surjective γ onto, onto⟩, rfl⟩
  obtain ⟨hi, hp, hpush⟩ := hγ
  simp only [Aut.coe_hom] at hi hp hpush hA
  have normal (w) : γ * w * γ⁻¹ ∈ pushes g (n + 1) ↔ w ∈ pushes g (n + 1) := by
    have e (p) : outer (γ * proPush (incl p) * γ⁻¹) = outer (proPush (incl (β p))) :=
      outer_eq_outer.2 ((hpush p).imp fun k hk => Aut.ext (by simp [hk]))
    rw [mem_pushes_iff hyp, mem_pushes_iff hyp, (EquivLike.surjective β).exists]
    simp [← e]
  have conj (i w) (hw : w ∈ pushes g (n + 1)) : IsConj (γ (η (c i))) (w (γ (η (c i)))) := by
    obtain ⟨k, hk⟩ := isConj_iff.1 (isConj_of_mem_pushes ((normal (γ⁻¹ * w * γ)).1 (by simpa [mul_assoc])) i)
    exact isConj_iff.2 ⟨γ k, by simpa using congr(γ $hk)⟩
  have odd : adjoin 1 (.ofAdd 1 : Parity) (γ cusp) ≠ 1 := fun e => by
    have : ∀ z, adjoin 1 (.ofAdd 1 : Parity) (γ z) = 1 := ext_incl (by simp [hi]) e
    simpa using this (γ⁻¹ cusp)
  obtain ⟨m, hm⟩ := h.exists_power
  obtain ⟨Z, hZ⟩ : ∃ Z, eval ![η (c (Fin.last n).castSucc), cusp] Z = γ cusp :=
    ⟨eval ![1, power (basis 0 * basis 1) m, basis 1] A, by simp [← hA, ← hm, incl_cusp]⟩
  have first : γ (η (c (Fin.last n).castSucc)) = incl (β cusp) * (γ cusp)⁻¹ := by simp [← hi, incl_cusp]
  have hyp' : 2 < 2 * g + (n + 1 + 1) := by omega
  have old : MapsCusp γ (Fin.last n).castSucc (Fin.last n).castSucc := by
    obtain ⟨_, rfl | rfl, k, l, e⟩ := exists_conj_power hyp (Z := power (basis 0 * basis 1) m * Z⁻¹)
      (by simp [first, hZ, ← hm, incl_cusp]) (conj (Fin.last n).castSucc) (by simpa [first] using odd)
    · exact (mapsCusp_iff hyp').2 ⟨k, l, e⟩
    · refine absurd ?_ (cusp_ne_one hyp)
      have one : proj (power (η (c (g := g) (.last (n + 1)))) l) = 1 := Push.fill_of_mem_lastInertia (mem_inertia.2 ⟨l, rfl⟩)
      simpa [first, hp, one, -map_power] using congr(proj $e)
  have keeps : KeepsCusps γ := by
    refine Fin.lastCases ?_ (Fin.lastCases old fun j => (mapsCusp_iff hyp').2 ?_)
    · obtain ⟨_, rfl | rfl, e⟩ := exists_conj_power hyp hZ (conj (.last _)) odd
      · exact absurd (old.inv.unique hyp' ((mapsCusp_iff (i := .last _) hyp').2 e).inv) (by simp)
      · exact (mapsCusp_iff hyp').2 e
    · obtain ⟨k, l, e⟩ := (mapsCusp_iff (by omega)).1 (h.keepsCusps j.castSucc)
      exact ⟨incl k, l, by simp [← incl_castSucc_cusp, hi, e]⟩
  exact ⟨γ, hp, ⟨1, keeps⟩, keeps _, normal⟩

end MainClauses.AnabelianReciprocity.Forms.HyperbolicCurveLGroup.Stability
