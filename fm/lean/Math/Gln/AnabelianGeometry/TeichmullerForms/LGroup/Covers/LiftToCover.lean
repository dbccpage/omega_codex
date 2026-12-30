import Gln.AnabelianGeometry.TeichmullerForms.LGroup.Covers.FramedPointPushes

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.Forms.HyperbolicCurveLGroup.Covers
open Function SurfaceGroup

variable {h s g n : ℕ} {R : Subgroup (SurfaceGroup h (s + 1) × SurfaceGroup g (n + 1))}
  {β : Aut (ProSurface h s)} {β' : Aut (ProSurface h (s + 1))} {α : Aut (ProSurface g n)}
  {α' : Aut (ProSurface g (n + 1))}

theorem fill_mem_completed {x y} (hx : (x, y) ∈ completed R) :
    (hat fillLast x, hat fillLast y) ∈ completed (base R) :=
  completed_induction (p := fun x y => (hat fillLast x, hat fillLast y) ∈ completed (base R)) hx
    isClosed_completed fun _ _ hx => by simpa using mem_completed (fill_mem_base hx)

theorem Induces.exists_hatAut {f} (hR : IsGraph R) (H : Induces R (hatAut f) α') :
    ∃ f', hatAut f' = α' ∧ ∀ x y, (x, y) ∈ R → (f x, f' y) ∈ R := by
  have key {f α} (H : Induces R (hatAut f) α) {x y} (hx : (x, y) ∈ R) : ∃ z, (f x, z) ∈ R ∧ η z = α (η y) :=
    hR.exists_η (by simpa using (H _ _).2 (mem_completed hx))
  choose x hx using hR.surjective
  choose u _ hu using fun y => key H (hx y)
  choose v _ hv using fun y => key (f := f⁻¹) (α := α'⁻¹) (by simpa using H.inv) (hx y)
  refine ⟨⟨⟨u, v, fun _ => η_injective (by simp [hu, hv]), fun _ => η_injective (by simp [hu, hv])⟩,
    fun _ _ => η_injective (by simp [hu])⟩, Aut.ext (Completion.ext fun y => (hatAut_η ..).trans (hu y)),
    fun x y hx => ?_⟩
  obtain ⟨z, hz, e⟩ := key H hx
  rwa [η_injective (e.trans (hu y).symm)] at hz

theorem mem_of_fill_eq_one {V : Subgroup (SurfaceGroup g (n + 1))} (hV : ∀ t, t * c (.last n) * t⁻¹ ∈ V) {x}
    (hx : fillLast x = 1) : x ∈ V := by
  refine (Subgroup.closure_le _).2 (fun z hz => ?_) ((ker_fill _).le hx)
  obtain ⟨_, ⟨i, hi, rfl⟩, e⟩ := Group.mem_conjugatesOfSet_iff.1 hz
  obtain ⟨t, rfl⟩ := isConj_iff.1 e
  exact Fin.last_le_iff.1 hi ▸ hV t

namespace IsPointedCover
variable (hR : IsPointedCover R)
include hR

theorem exists_of_fill_eq_one {x} (hx : fillLast x = 1) : ∃ y, (x, y) ∈ R ∧ fillLast y = 1 := by
  refine (mem_dom (R := R ⊓ fillLast.ker.comap (.snd _ _))).1 (mem_of_fill_eq_one (fun t => ?_) hx)
  by_cases ht : t ∈ dom R
  · exact (mem_dom.1 ht).elim fun _ hy => mem_dom.2 ⟨_, conj_mem hy hR.last, by simp⟩
  · exact mem_dom.2 ⟨_, hR.off t ht, by simp⟩

theorem exists_of_base {x y} (hx : (fillLast x, y) ∈ base R) : ∃ z, (x, z) ∈ R ∧ fillLast z = y := by
  obtain ⟨⟨u, v⟩, hu, e⟩ := hx
  obtain ⟨e : fillLast u = _, rfl : fillLast v = y⟩ := Prod.ext_iff.1 e
  obtain ⟨z, hz, e'⟩ := hR.exists_of_fill_eq_one (x := x * u⁻¹) (by simp [e])
  exact ⟨z * v, by simpa using mul_mem hz hu, by simp [e']⟩

theorem exists_kernel {x} (hx : (fillLast x, 1) ∈ base R) : ∃ x', (x', 1) ∈ R ∧ fillLast x' = fillLast x := by
  obtain ⟨y, hy, e⟩ := hR.exists_of_base hx
  obtain ⟨⟨u, v⟩, ⟨hu, e' : fillLast u = 1⟩, rfl⟩ := mem_of_fill_eq_one
    (V := (R ⊓ fillLast.ker.comap (.fst _ _)).map (.snd _ _))
    (fun t => (hR.surjective t).elim fun _ h => ⟨_, ⟨conj_mem h hR.last, by simp⟩, rfl⟩) e
  exact ⟨x * u⁻¹, by simpa using mul_mem hy (R.inv_mem hu), by simp [e']⟩

theorem fill_mem_dom {x} : fillLast x ∈ dom (base R) ↔ x ∈ dom R := by
  simp only [mem_dom]
  exact ⟨fun ⟨_, h⟩ => (hR.exists_of_base h).imp fun _ => And.left, fun ⟨_, h⟩ => ⟨_, fill_mem_base h⟩⟩

theorem index_base : (dom (base R)).index = (dom R).index :=
  (Subgroup.index_comap_of_surjective _ (fill_surjective _)).symm.trans
    (congrArg _ (Subgroup.ext fun _ => hR.fill_mem_dom))

theorem isGraph_base : IsGraph (base R) where
  finiteIndex := ⟨hR.index_base ▸ hR.finiteIndex.1⟩
  eq_one y hy := by
    obtain ⟨z, hz, rfl⟩ := hR.exists_of_base (x := 1) (y := y) (by simpa)
    simp [hR.eq_one z hz]
  surjective := (fill_surjective _).forall.2 fun y => (hR.surjective y).elim fun _ h => ⟨_, fill_mem_base h⟩

theorem mem_dom_completed (x) : x ∈ dom (completed R) ↔ hat fillLast x ∈ dom (completed (base R)) :=
  SetLike.ext_iff.1 (dom_completed_eq (V := (dom (completed (base R))).comap (hat fillLast).1)
    (hR.isGraph_base.isOpen_dom.preimage (hat fillLast).2)
    (Subgroup.ext fun x => show hat fillLast (η x) ∈ dom _ ↔ _ by
      rw [hat_η, hR.isGraph_base.η_mem_dom, hR.fill_mem_dom])) x

theorem off_completed (t) : t ∉ dom (completed R) → (t * η (c (.last s)) * t⁻¹, 1) ∈ completed R :=
  denseRange_η.induction_on t
    (isClosed_imp (Subgroup.isClosed_of_isOpen _ hR.isOpen_dom).isOpen_compl isClosed_completed)
    fun t ht => by simpa using mem_completed (hR.off t (mt hR.η_mem_dom.2 ht))

theorem inCastSuccCuspInertia_of_mem_completed {x y} (hy : (x, y) ∈ completed R) (hx : InCastSuccCuspInertia x) : InCastSuccCuspInertia y :=
  mem_closure_isOld.1 <| closure_mono (Set.image_mono (s := image R {x | IsOld x}) fun _ ⟨_, hx, hy⟩ => hR.old _ _ hy hx)
    ((hR.image_closure {x | IsOld x}).le ⟨x, mem_closure_isOld.2 hx, hy⟩)

variable (hs : 2 < 2 * h + s) (hn : 2 < 2 * g + n)
include hs hn

theorem exists_induces_lift (H : Induces (base R) β α) (hβ : IsStep β β') (hl : KeepsLast β') :
    ∃ α', Induces R β' α' := by
  have hd (x) : β' x ∈ dom (completed R) ↔ x ∈ dom (completed R) := by
    simp only [hR.mem_dom_completed, hβ.fill_apply, H.mem_dom]
  refine hR.exists_induces hd hR.ker ?_
  rintro x (⟨ho, hx⟩ | ⟨t, ht, rfl⟩)
  · obtain ⟨y, hy⟩ := mem_dom.1 ((hd _).2 (mem_dom.2 ⟨_, mem_completed hx⟩))
    have := H.apply_eq hR.isGraph_base (fill_mem_completed (mem_completed hx))
      (hβ.fill_apply _ ▸ fill_mem_completed hy)
    rwa [(hR.inCastSuccCuspInertia_of_mem_completed hy (ho.inOldInertia.map hs hβ)).eq_one hn (by simp [← this])] at hy
  · obtain ⟨m, hm⟩ := mem_inertia.1 hl
    simpa [conj_power, hm] using power_mem (hR.off_completed (β' (η t)) (by rwa [hd, hR.η_mem_dom])) m

theorem exists_pushes {γ δ} (hγ : (γ, δ) ∈ completed (base R)) : ∃ P p, IsPush γ P ∧ IsPush δ p ∧ Induces R P p := by
  refine completed_induction (p := fun γ δ => ∃ P p, IsPush γ P ∧ IsPush δ p ∧ Induces R P p) hγ
    (isClosed_exists (isClosed_exists (.and isClosed_isPush (.and isClosed_isPush isClosed_induces))))
    fun γ δ hγ => ?_
  obtain ⟨f, hf, hc, e⟩ := exists_push γ
  have hP := isPush_hatAut hf hc e
  obtain ⟨p, H⟩ := hR.exists_induces_lift hs hn (induces_innerAut (mem_completed hγ))
    (isStep_of_mem hP.mem hP.fill_apply) hP.keepsLast
  obtain ⟨f', rfl, hf'⟩ := H.exists_hatAut hR.toIsGraph
  have hc' : f' (c (.last n)) = c (.last n) := hR.unique (hf' _ _ hR.last) (hc.symm ▸ hR.last)
  have e' (y) : fillLast (f' y) = δ * fillLast y * δ⁻¹ := (hR.surjective y).elim fun x hx =>
    hR.isGraph_base.unique (fill_mem_base (hf' x y hx)) (e x ▸ conj_mem hγ (fill_mem_base hx))
  refine ⟨_, _, hP, isPush_hatAut (Fin.lastCases (by rw [hc']) fun j => ?_) hc' e', H⟩
  obtain ⟨x, ho, hx⟩ := hR.cusp j
  refine (hR.old _ _ (hf' _ _ hx) (ho.imp (by simp) ?_)).isConj (δ := δ) hn (by simp [e'])
  rintro ⟨i, t, k, rfl⟩
  obtain ⟨u, hu⟩ := isConj_iff.1 (hf i.castSucc)
  exact ⟨i, f t * u, k, by simp only [map_mul, map_zpow, map_inv, ← hu, conj_zpow]; group⟩

theorem conj_mem_pushes (H : Induces (base R) β α) (hβ : IsStep β β') (hl : KeepsLast β')
    (H' : Induces R β' α') {p} (hp : p ∈ pushes g n) : α' * p * α'⁻¹ ∈ pushes g n := by
  obtain ⟨t, δ, p, hδ, rfl⟩ := exists_isPush hp
  obtain ⟨γ, hγ⟩ := hR.isGraph_base.completion.surjective δ
  obtain ⟨P, q, hP, hq, HP⟩ := hR.exists_pushes hs hn hγ
  obtain ⟨P', q', hP', hq', HP'⟩ := hR.exists_pushes hs hn ((H _ _).2 hγ)
  obtain ⟨k, rfl⟩ := hq.unique hn hδ
  obtain ⟨m, hm⟩ := hP'.unique hs (hP.conj hs hβ hl)
  have := ((H'.mul HP).mul H'.inv).unique hR.toIsGraph
    (hm ▸ (induces_innerAut (power_mem (mem_completed hR.last) m)).mul HP')
  rw [← conj_mul, ← conj_mul, conj_innerAut, conj_innerAut, this]
  exact mul_mem (innerAut_mem_braids _ _) (mul_mem (innerAut_mem_braids _ _) (mul_mem (innerAut_mem_braids _ _) hq'.mem))

theorem exists_isStep (H : Induces (base R) β α) (hβ : IsStep β β') (hl : KeepsLast β') :
    ∃ α', Induces R β' α' ∧ IsStep α α' := by
  obtain ⟨α', H'⟩ := hR.exists_induces_lift hs hn H hβ hl
  have hτ := mem_completed hR.last
  have last := KeepsLast.mapsCusp (β := α') hn <| mem_inertia.2 <| (mem_inertia.1 hl).imp fun m hm =>
    (H'.apply_eq hR.toIsGraph hτ (hm ▸ power_mem hτ m)).symm
  have : ∀ j, ∃ k, MapsCusp α' j k := by
    refine Fin.lastCases ⟨_, last⟩ fun j => ?_
    obtain ⟨x, ho, hx⟩ := hR.cusp j
    obtain e | ⟨k, e⟩ := hR.inCastSuccCuspInertia_of_mem_completed ((H' _ _).2 (mem_completed hx)) (ho.inOldInertia.map hs hβ)
    · exact (Cusps.c_ne_one (g := g) (by omega) j.castSucc (by simpa using e)).elim
    · exact ⟨_, (mapsCusp_iff (by omega)).2 e⟩
  choose e he using this
  have inj : Injective e := fun i j h => (he i).inv.unique (by omega) (h ▸ (he j).inv)
  refine ⟨α', H', fun y => ?_, ⟨.ofBijective e inj.bijective_of_finite, he⟩, last,
    fun p => ⟨fun hp => ?_, hR.conj_mem_pushes hs hn H hβ hl H'⟩⟩
  · obtain ⟨x, hx⟩ := hR.completion.surjective y
    exact (H.apply_eq hR.isGraph_base (fill_mem_completed hx)
      (hβ.fill_apply x ▸ fill_mem_completed ((H' _ _).2 hx))).symm
  · simpa [mul_assoc] using hR.conj_mem_pushes hs hn H.inv hβ.inv (hl.inv hs) H'.inv hp

end IsPointedCover

end MainClauses.AnabelianReciprocity.Forms.HyperbolicCurveLGroup.Covers
