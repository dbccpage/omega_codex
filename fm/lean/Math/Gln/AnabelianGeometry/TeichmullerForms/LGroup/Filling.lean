import Gln.AnabelianGeometry.TeichmullerForms.LGroup.Tower

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.Forms.HyperbolicCurveLGroup
open Function SurfaceGroup

variable {g n N : ℕ}

def fillAlong (e : Fin n ↪o Fin N) : SurfaceGroup g N →* SurfaceGroup g n :=
  lift a b (Function.extend e c 1) (by
    rw [← Cusps.surfaceWord_comp _ _ _ e fun i hi => extend_apply' _ _ i hi]
    simpa only [e.injective.extend_apply] using relation)

theorem Cusps.isFilling_fillAlong (e : Fin n ↪o Fin N) : Cusps.IsFilling (g := g) e (fillAlong e) :=
  ⟨fun _ => lift_a .., fun _ => lift_b .., fun _ => (lift_c ..).trans (e.injective.extend_apply ..),
    fun i hi => (lift_c ..).trans (extend_apply' _ _ i hi)⟩

namespace Cusps.IsFilling

section
variable {e : Fin n ↪o Fin N} {f : SurfaceGroup g N →* SurfaceGroup g n} (hf : IsFilling e f)
  {α : Aut (ProSurface g n)} {β : Aut (ProSurface g N)}
include hf

theorem mem_range_iff (hyp : 2 < 2 * g + n) (hα : Semiconj (hat f) β α) {i j} (h : MapsCusp β i j) :
    j ∈ Set.range e ↔ i ∈ Set.range e := by
  have key {α : Aut (ProSurface g n)} {β : Aut _} (hα : Semiconj (hat f) β α) {i j} (h : MapsCusp β i j) :
      i ∈ Set.range e → j ∈ Set.range e := by
    rintro ⟨i, rfl⟩
    refine by_contra fun hj => c_ne_one hyp i ?_
    simpa [hα.eq, hf.map_c] using map_eq_one_of_mapsCusp h (hat f) (by simp [hf.map_eq_one j hj])
  exact ⟨key (hα.inverses_right β.apply_inv_self α.inv_apply_self) h.inv, key hα h⟩

theorem permutesCusps (hyp : 2 < 2 * g + n) (hα : Semiconj (hat f) β α) (h : PermutesCusps β) :
    PermutesCusps α := by
  obtain ⟨σ, hσ⟩ := h
  choose τ hτ using fun i => (hf.mem_range_iff hyp hα (hσ (e i))).2 ⟨i, rfl⟩
  have : Injective τ := fun i j h => by simpa [hτ] using congrArg e h
  exact ⟨.ofBijective τ this.bijective_of_finite, fun i => hf.mapsCusp (j := τ i) (hτ i ▸ hσ _) hα⟩

theorem exists_pureAut {p} (hp : p ∈ PureAut g N) : ∃ q ∈ PureAut g n, ∀ x, q (f x) = f (p x) := by
  have key {p} (hp : p ∈ PureAut g N) : ∃ q : SurfaceGroup g n →* SurfaceGroup g n, ∀ x, q (f x) = f (p x) :=
    hf.exists_factor (f.comp p.toMonoidHom) fun i hi =>
      isConj_one_right.1 (hf.map_eq_one i hi ▸ f.map_isConj (hp i))
  obtain ⟨q, hq⟩ := key hp
  obtain ⟨q', hq'⟩ := key (inv_mem hp)
  refine ⟨q.toMulEquiv q' (MonoidHom.ext (hf.surjective.forall.2 (by simp [hq, hq'])))
    (MonoidHom.ext (hf.surjective.forall.2 (by simp [hq, hq']))), fun i => ?_, hq⟩
  simpa [← hq, hf.map_c] using f.map_isConj (hp (e i))

end

variable {e : Fin (n + 1) ↪o Fin (N + 1)} {f : SurfaceGroup g (N + 1) →* SurfaceGroup g (n + 1)}
  (hf : IsFilling e f) (he : e (.last n) = .last N)
include hf he

theorem map_last : f (c (.last N)) = c (.last n) := he ▸ hf.map_c _

theorem exists_below : ∃ f₀ : SurfaceGroup g N →* SurfaceGroup g n, ∀ x, f₀ (fillLast x) = fillLast (f x) :=
  (isFilling_fill _).exists_factor (fillLast.comp f) fun i hi => by
    obtain rfl := Fin.last_le_iff.1 ((notMem_range_castLE _ i).1 hi)
    simp [hf.map_last he]

theorem exists_push_below {p} (hp : p ∈ pushes g N) : ∃ q ∈ pushes g n, Semiconj (hat f) p q := by
  refine exists_semiconj (hat f) (Subgroup.isClosed_topologicalClosure _) (fun p ⟨hp, γ, hγ⟩ => ?_) hp
  obtain ⟨q, hq, h⟩ := hf.exists_pureAut hp
  obtain ⟨f₀, h₀⟩ := hf.exists_below he
  exact ⟨_, subset_closure ⟨q, ⟨hq, f₀ γ, hf.surjective.forall.2 (by simp [h, ← h₀, hγ])⟩, rfl⟩, by simp [h]⟩

theorem exists_push_above (hyp : 2 < 2 * g + n) {q} (hq : q ∈ pushes g n) :
    ∃ p ∈ pushes g N, Semiconj (hat f) p q := by
  have surj := hat_surjective hf.surjective
  obtain ⟨f₀, h₀⟩ := hf.exists_below he
  replace h₀ : ∀ x, hat fillLast (hat f x) = hat f₀ (hat fillLast x) := Completion.ext (by simp [h₀])
  obtain ⟨d, hd⟩ := isConj_iff.1 (exists_conj_of_mem_pushes hq).symm
  have hq' := mul_mem (innerAut_mem_braids _ d) hq
  obtain ⟨γ, hγ⟩ := fill_of_mem_braids hq'
  obtain ⟨γ, rfl⟩ := (hat_surjective (fill_surjective (n.le_add_right 1))).comp surj γ
  obtain ⟨p, hp, hc, hpγ⟩ := exists_mem_pushes (hat fillLast γ)⁻¹
  obtain ⟨r, hr, hpr⟩ := hf.exists_push_below he hp
  have hrc : r (η (c (.last n))) = η (c (.last n)) := by
    simpa [hc, hf.map_last he] using (hpr (η (c (.last N)))).symm
  obtain ⟨δ, -, hδ⟩ := eq_innerAut_of_fillLast_eq hyp (β := inn d * q * r)
    (fun _ h => mul_mem (mul_mem (mul_mem hq' hr) h) (inv_mem (mul_mem hq' hr)))
    (by rw [image_inertia]; ext; simp [hrc, hd, mem_inertia])
    (surj.forall.2 fun x => by
      rw [Aut.mul_apply, hγ, ← hpr, h₀, hpγ, comp_apply, h₀, h₀]
      simp [mul_assoc])
  obtain ⟨ε, hε⟩ := surj (d⁻¹ * δ)
  refine ⟨inn ε * p⁻¹, mul_mem (innerAut_mem_braids _ ε) (inv_mem hp), (EquivLike.surjective p).forall.2 fun x => ?_⟩
  simpa [hε, hpr.eq, mul_assoc] using congr(d⁻¹ * $hδ.symm (hat f x) * d)

theorem exists_isStep (hyp : 2 < 2 * g + n) {α' : Aut (ProSurface g N)} {β'} {β : Aut _} (h : IsStep α' β')
    (hβ : Semiconj (hat f) β' β) : ∃ α : Aut (ProSurface g n), IsStep α β := by
  have last : MapsCusp β (.last n) (.last n) := hf.mapsCusp (he ▸ h.last) hβ
  obtain ⟨α, hα⟩ := exists_fill (n.le_add_right 1) β fun i hi => Fin.last_le_iff.1 hi ▸ last
  have key {α' β'} {β : Aut _} (h : IsStep α' β') (hβ : Semiconj (hat f) β' β) {q} (hq : q ∈ pushes g n) :
      β * q * β⁻¹ ∈ pushes g n := by
    obtain ⟨p, hp, hpq⟩ := hf.exists_push_above he hyp hq
    obtain ⟨r, hr, hpr⟩ := hf.exists_push_below he ((h.normalises p).2 hp)
    rwa [mul_inv_eq_iff_eq_mul.2 (Aut.ext ((hat_surjective hf.surjective).forall.2 fun x =>
      show (β * q) _ = (r * β) _ by simpa [hβ.eq, hpq.eq] using hpr (β' x)))]
  exact ⟨α, hα, hf.permutesCusps (by omega) hβ h.permutes, last, fun q => ⟨fun hq => by
    simpa [mul_assoc] using key h.inv (hβ.inverses_right β'.apply_inv_self β.inv_apply_self) hq, key h hβ⟩⟩

end Cusps.IsFilling

namespace Cusps

def addLast (e : Fin n ↪o Fin N) : Fin (n + 1) ↪o Fin (N + 1) :=
  .ofStrictMono (Fin.lastCases (.last N) fun i => (e i).castSucc) fun i j => by
    induction i using Fin.lastCases <;> induction j using Fin.lastCases <;> simp [(Fin.le_last _).not_gt]

variable {e : Fin n ↪o Fin N} {f : SurfaceGroup g N →* SurfaceGroup g n}
  {α : Aut (ProSurface g n)} {β : Aut (ProSurface g N)}

@[simp] theorem addLast_last : addLast e (.last n) = .last N :=
  Fin.lastCases_last (motive := fun _ => Fin (N + 1))

@[simp] theorem addLast_castSucc (i : Fin n) : addLast e i.castSucc = (e i).castSucc :=
  Fin.lastCases_castSucc (motive := fun _ => Fin (N + 1)) i

theorem castSucc_mem_range (i : Fin N) : i.castSucc ∈ Set.range (addLast e) ↔ i ∈ Set.range e := by
  simp [Fin.exists_fin_succ', i.castSucc_ne_last.symm]

theorem IsFilling.step (hf : IsFilling e f) (hyp : 2 < 2 * g + n) (hα : Semiconj (hat f) β α) {β'}
    (h : IsStep β β') : ∃ α' : Aut _, Semiconj (hat (fillAlong (addLast e))) β' α' ∧ IsStep α α' := by
  have hf' := isFilling_fillAlong (g := g) (addLast e)
  have := Fin.le_of_injective e e.injective
  obtain ⟨σ, hσ⟩ := h.permutes
  have hl : σ (.last N) = .last N := (hσ _).unique (by omega) h.last
  obtain ⟨α', hα'⟩ := hf'.exists_aut β' σ (Fin.lastCases (by rw [hl]) fun i => by
    obtain ⟨j, hj⟩ := Fin.exists_castSucc_eq.2 ((σ.injective.ne i.castSucc_ne_last).trans_eq hl)
    have : MapsCusp β' i.castSucc j.castSucc := hj ▸ hσ _
    rw [← hj, castSucc_mem_range, castSucc_mem_range]
    exact hf.mem_range_iff hyp hα (.of_fill _ this h.fill_apply)) fun i _ => hσ i
  obtain ⟨_, h'⟩ := hf'.exists_isStep addLast_last hyp h hα'
  have comm : fillLast.comp (fillAlong (addLast e)) = f.comp fillLast := by
    refine hom_ext (by simp [hf.map_a, hf'.map_a]) (by simp [hf.map_b, hf'.map_b])
      (Fin.lastCases (by simp [hf'.map_last addLast_last]) fun i => ?_)
    obtain ⟨i, rfl⟩ | hi := em (i ∈ Set.range e)
    · simpa [hf.map_c] using congr(fillLast $(hf'.map_c i.castSucc))
    · simp [hf.map_eq_one i hi, hf'.map_eq_one _ (mt (castSucc_mem_range i).1 hi)]
  refine ⟨α', hα', { h' with fill_apply := (hat_surjective hf'.surjective).forall.2 fun x => ?_ }⟩
  rw [← hα', hat_hat, hat_hat, comm, ← hat_hat, ← hat_hat, h.fill_apply, hα]

theorem IsFilling.extends (hf : IsFilling e f) (hyp : 2 < 2 * g + n) (hα : Semiconj (hat f) β α) {φ}
    (h : Extends β φ) : Extends α φ := by
  obtain ⟨B, hB, rfl, hφ⟩ := h
  obtain ⟨A, hA, rfl, h⟩ := exists_tower (α := α) (fun m α => ∃ M, M + n = m + N ∧ ∃ (e : Fin m ↪o Fin M) (f : _),
      IsFilling e f ∧ (∀ i : Fin m, n ≤ i.1 → (e i).1 + n = i.1 + N) ∧ Semiconj (hat f) (B M) α)
    ⟨N, add_comm .., e, f, hf, fun i => by omega, hα⟩ (by
      rintro m hm α ⟨M, hM, e, f, hf, he, hα⟩
      obtain ⟨α', h, h'⟩ := hf.step (by omega) hα (hB M (by omega))
      exact ⟨α', ⟨M + 1, by omega, _, _, isFilling_fillAlong _,
        Fin.lastCases (by simp [hM]) (by simpa using he), h⟩, h'⟩)
  obtain ⟨M, hM, e, f, hf, he, h⟩ := h (n + 2) (by omega)
  obtain rfl : M = N + 2 := by omega
  have hc {i : Fin (n + 2)} {j : Fin (N + 2)} (hi : n ≤ i.1) (hj : j.1 + n = i.1 + N) : f (c j) = c i := by
    rw [← hf.map_c, show j = e i by have := he i hi; omega]
  have ht w : hat f (tripod w) = tripod w := by
    simp only [tripod, map_word, hat_η]
    rw [hc (i := (Fin.last n).castSucc), hc (i := .last _)] <;> simp <;> omega
  exact ⟨A, hA, rfl, fun w => by rw [← ht, ← h, hφ, ht]⟩

end Cusps

theorem exists_fillAlong (e : Fin n ↪o Fin N) (β : Aut (ProSurface g N))
    (hβ : ∀ i ∉ Set.range e, MapsCusp β i i) :
    ∃ α : Aut (ProSurface g n), ∀ x, hat (fillAlong e) (β x) = α (hat (fillAlong e) x) :=
  (Cusps.isFilling_fillAlong e).exists_aut β 1 (fun _ => .rfl) hβ

theorem IsStep.exists_of_fillAlong (hyp : 2 < 2 * g + n) (e : Fin (n + 1) ↪o Fin (N + 1))
    (he : e (.last n) = .last N) {α' : Aut (ProSurface g N)} {β'} {β : Aut (ProSurface g (n + 1))}
    (h : IsStep α' β') (hβ : ∀ x, hat (HyperbolicCurveLGroup.fillAlong e) (β' x) = β (hat (HyperbolicCurveLGroup.fillAlong e) x)) :
    ∃ α : Aut (ProSurface g n), IsStep α β :=
  (Cusps.isFilling_fillAlong e).exists_isStep he hyp h hβ

theorem Extends.fill (hyp : 2 < 2 * g + n) (h : n ≤ N) {α : Aut (ProSurface g n)}
    {β : Aut (ProSurface g N)} {φ} (hβ : Extends β φ)
    (hα : ∀ x, hat (SurfaceGroup.fill h) (β x) = α (hat (SurfaceGroup.fill h) x)) : Extends α φ :=
  (Cusps.isFilling_fill h).extends hyp hα hβ

end MainClauses.AnabelianReciprocity.Forms.HyperbolicCurveLGroup
