import Gln.AnabelianGeometry.TeichmullerForms.LGroup.TripodMap.Gluing

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.Forms.HyperbolicCurveLGroup.TripodMap
open Function SurfaceGroup

variable {g n m N : ℕ} {G : Type} [Group G]

variable (g) in
def disc (h : n + m = N) : SurfaceGroup 0 (m + 1) →* SurfaceGroup g N :=
  lift ![] ![] (Fin.cons (AnabelianReciprocityLaw.surfaceWord a b fun i : Fin n => c ⟨i, by omega⟩) fun i => c ⟨n + i, by omega⟩) (by
    subst h
    simpa [AnabelianReciprocityLaw.surfaceWord, List.ofFn_add, mul_assoc, Fin.castLE, Fin.natAdd] using relation (g := g) (n := n + m))

theorem disc_zero (h : n + m = N) : disc g h (c 0) = AnabelianReciprocityLaw.surfaceWord a b fun i : Fin n => c ⟨i, by omega⟩ := by
  simp [disc]

theorem disc_succ (h : n + m = N) (i : Fin m) : disc g h (c i.succ) = c ⟨n + i, by omega⟩ := by simp [disc]

@[simp] theorem disc_last (h : n + (m + 1) = N + 1) : disc g h (c (.last _)) = c (.last N) :=
  (disc_succ h (.last m)).trans (congrArg c (Fin.ext (by simp; omega)))

@[simp] theorem disc_castSucc_last (h : n + (m + 2) = N + 2) :
    disc g h (c (Fin.last _).castSucc) = c (Fin.last N).castSucc :=
  (disc_succ h (Fin.last m).castSucc).trans (congrArg c (Fin.ext (by simp; omega)))

@[simp] theorem disc_tripod (h : n + (m + 2) = N + 2) (w) : hat (disc g h) (tripod w) = tripod w := by
  simp [tripod]

theorem map_c_zero (f : SurfaceGroup 0 (m + 1) →* G) : f (c 0) = (List.ofFn (f <| c ·.succ)).prod⁻¹ :=
  eq_inv_of_mul_eq_one_left (by simpa [AnabelianReciprocityLaw.surfaceWord, map_list_prod, comp_def] using congrArg f relation)

theorem ext_succ {f f' : SurfaceGroup 0 (m + 1) →* G} (h : ∀ i : Fin m, f (c i.succ) = f' (c i.succ)) : f = f' :=
  hom_ext (by simp) (by simp) (Fin.cases (by simp only [map_c_zero, h]) h)

theorem fill_comp_disc (h : n + m = N) (h' : n + (m + 1) = N + 1) :
    fillLast.comp (disc g h') = (disc g h).comp fillLast :=
  ext_succ <| Fin.lastCases (by simp) fun i => by
    have : disc g h (c ⟨i + 1, by omega⟩) = _ := disc_succ h i
    simp [disc_succ, show n + i < N by omega, this]

theorem splitLast_comp_disc (h : n + (m + 1) = N + 1) (h' : n + (m + 2) = N + 2) :
    splitLast.comp (disc g h) = (disc g h').comp splitLast :=
  ext_succ <| Fin.lastCases (by simp) fun i => by
    rw [MonoidHom.comp_apply, MonoidHom.comp_apply, disc_succ, Fin.succ_castSucc, splitLast_castSucc]
    exact (splitLast_castSucc ⟨n + i, by omega⟩).trans (disc_succ h' i.castSucc.castSucc).symm

theorem cusp_cases (h : n + m = N) (i : Fin N) : i.1 < n ∨ ∃ j, disc g h (c j) = c i :=
  (lt_or_ge i.1 n).imp_right fun _ =>
    ⟨_, (disc_succ h ⟨i - n, by omega⟩).trans (congrArg c (Fin.ext (by simp; omega)))⟩

theorem ext_disc (h : n + m = N) {f f' : SurfaceGroup g N →* G} (ha : ∀ i, f (a i) = f' (a i))
    (hb : ∀ i, f (b i) = f' (b i)) (hc : ∀ i, i.1 < n → f (c i) = f' (c i))
    (hd : ∀ z, f (disc g h z) = f' (disc g h z)) : f = f' :=
  hom_ext ha hb fun i => (cusp_cases h i).elim (hc i) fun ⟨_, e⟩ => e ▸ hd _

theorem exists_extension (h : n + m = N) (f : SurfaceGroup 0 (m + 1) →* G) (u v : Fin g → G) (w : Fin n → G)
    (hw : f (c 0) = AnabelianReciprocityLaw.surfaceWord u v w) : ∃ F : SurfaceGroup g N →* G, (∀ z, F (disc g h z) = f z) ∧
      (∀ i, F (a i) = u i) ∧ (∀ i, F (b i) = v i) ∧ ∀ i (hi : i.1 < n), F (c i) = w ⟨i, hi⟩ := by
  subst h
  have rel : AnabelianReciprocityLaw.surfaceWord u v (Fin.append w (f <| c ·.succ)) = 1 := by
    rw [AnabelianReciprocityLaw.surfaceWord, List.ofFn_fin_append, List.prod_append, ← mul_assoc, ← AnabelianReciprocityLaw.surfaceWord, ← hw,
      map_c_zero, inv_mul_cancel]
  have : (lift _ _ _ rel).comp (disc g rfl) = f := ext_succ fun i => by
    rw [MonoidHom.comp_apply, disc_succ, lift_c]
    exact Fin.append_right _ _ i
  exact ⟨lift _ _ _ rel, DFunLike.congr_fun this, by simp, by simp,
    fun i hi => (lift_c ..).trans (Fin.append_left _ _ ⟨i, hi⟩)⟩

theorem exists_retraction (g : ℕ) (hn : 0 < n) (h : n + m = N) :
    ∃ R : ProSurface g N →ₜ* ProSurface 0 (m + 1), ∀ z, R (hat (disc g h) z) = z := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_one.2 hn
  obtain ⟨R, hR, -⟩ := exists_extension (g := g) h (.id _) 1 1 (Fin.cons (c 0) 1) (by simp [AnabelianReciprocityLaw.surfaceWord])
  exact ⟨hat R, Completion.ext (by simp [hR])⟩

theorem disc_injective (g : ℕ) (hn : 0 < n) (h : n + m = N) : Injective (hat (disc g h)) :=
  (exists_retraction g hn h).elim fun _ => LeftInverse.injective

theorem keepsCusps_disc (hn : 0 < n) (hm : 2 ≤ m) (h : n + m = N) {α : Aut _} {ψ : Aut _} (hα : KeepsCusps α)
    (hψ : ∀ z, α (hat (disc g h) z) = hat (disc g h) (ψ z)) (h₀ : MapsCusp ψ 0 0) : KeepsCusps ψ := by
  refine Fin.cases h₀ fun i => ?_
  obtain ⟨R, hR⟩ := exists_retraction g hn h
  obtain ⟨γ, k, e⟩ := (mapsCusp_iff (by omega)).1 (hα ⟨n + i, by omega⟩)
  rw [← disc_succ h, ← hat_η, hψ] at e
  exact (mapsCusp_iff (by omega)).2 ⟨R γ, k, by simpa [hR, -hat_η] using congrArg R e⟩

section pushes
variable (h : n + m = N) (h' : n + (m + 1) = N + 1)

theorem fill_disc (z) : hat fillLast (hat (disc g h') z) = hat (disc g h) (hat fillLast z) := by
  simp [fill_comp_disc h h']

variable (g) in
def discPushes : Subgroup (Aut (ProSurface 0 (m + 1 + 1)) × Aut (ProSurface g (N + 1))) where
  carrier := {p | p.2 ∈ pushes g N ∧ (∀ z, p.2 (hat (disc g h') z) = hat (disc g h') (p.1 z)) ∧
    ∃ γ, ∀ z, hat fillLast (p.2 z) = hat (disc g h) γ * hat fillLast z * (hat (disc g h) γ)⁻¹}
  one_mem' := ⟨one_mem _, by simp, 1, by simp⟩
  mul_mem' := fun ⟨hp, hd, γ, hγ⟩ ⟨hp', hd', δ, hδ⟩ =>
    ⟨mul_mem hp hp', by simp [hd, hd'], γ * δ, by simp [hγ, hδ, mul_assoc]⟩
  inv_mem' {p} := fun ⟨hp, hd, γ, hγ⟩ => ⟨inv_mem hp, fun z => EquivLike.injective p.2 (by simp [hd]), γ⁻¹,
    (EquivLike.surjective p.2).forall.2 (by simp [hγ, mul_assoc])⟩

theorem innerAut_mem_discPushes (γ) : (inn γ, inn (hat (disc g h') γ)) ∈ discPushes g h h' :=
  ⟨innerAut_mem_braids _ _, by simp, hat fillLast γ, by simp [fill_comp_disc h h']⟩

theorem isClosed_discPushes : IsClosed (SetLike.coe (discPushes g h h')) := by
  refine ((Tower.isClosed_braids _).preimage continuous_snd).and
    (.and (Tower.isClosed_forall fun _ => ?_) (Tower.isClosed_exists (Tower.isClosed_forall fun _ => ?_)))
  all_goals exact isClosed_eq (by fun_prop) (by fun_prop)

theorem pushes_le_discPushes (hm : 2 ≤ m) : pushes 0 (m + 1) ≤ (discPushes g h h').map (.fst _ _) := by
  refine Subgroup.topologicalClosure_minimal _ ?_ ((isClosed_discPushes h h').isCompact.image continuous_fst).isClosed
  rintro _ ⟨f, ⟨pure, γ, hγ⟩, rfl⟩
  obtain ⟨d, h₀, hf⟩ : ∃ d : SurfaceGroup 0 (m + 1 + 1), (MulAut.conj d * f) (c 0) = c 0 ∧
      ∀ z, fillLast ((MulAut.conj d * f) z) = fillLast z := by
    obtain ⟨d, hd⟩ := isConj_iff.1 (pure 0).symm
    obtain ⟨k, hk⟩ := mem_zpowers_of_mem_inertia (x := fillLast d * γ) (i := 0) (by omega) <| mem_of_conj_mem (by omega) <|
      Set.mem_of_eq_of_mem (by simpa [hγ, mul_assoc] using congr(η (fillLast $hd))) (c_mem _)
    refine ⟨(c 0 ^ k)⁻¹ * d, ?_, fun z => ?_⟩
    · rw [map_mul, mul_assoc, MulAut.mul_apply, MulAut.mul_apply, MulAut.conj_apply d, hd, MulAut.conj_apply]
      group
    · rw [MulAut.mul_apply, MulAut.conj_apply]
      simp [hγ, show c 0 ^ k = _ from hk, mul_assoc]
  replace pure : MulAut.conj d * f ∈ PureAut _ _ := mul_mem (fun _ => isConj_iff.2 ⟨d, rfl⟩) pure
  rw [← Subgroup.mul_mem_cancel_left _ (Subgroup.mem_map_of_mem _ (innerAut_mem_discPushes h h' (η d))),
    MonoidHom.coe_fst, ← hatAut_conj, ← map_mul]
  generalize MulAut.conj d * f = f at pure h₀ hf
  have ext (f : MulAut _) (h₀ : f (c 0) = c 0) := exists_extension h' ((disc g h').comp f.toMonoidHom) _ _ _
    ((congrArg (disc g h') h₀).trans (disc_zero h'))
  obtain ⟨F, hd, ha, hb, hc⟩ := ext f h₀
  obtain ⟨F', hd', ha', hb', hc'⟩ := ext f.symm (f.symm_apply_eq.2 h₀.symm)
  obtain ⟨E, hE⟩ : ∃ E : MulAut _, ⇑E = F := by
    refine ⟨F.toMulEquiv F' ?_ ?_, rfl⟩ <;> apply ext_disc h' <;> simp +contextual [ha, hb, hc, hd, ha', hb', hc', hd']
  have fill : fillLast.comp F = fillLast := by
    have : ∀ z, fillLast (disc g h' z) = disc g h (fillLast z) := DFunLike.congr_fun (fill_comp_disc h h')
    apply ext_disc h' <;> simp +contextual [ha, hb, hc, hd, this, hf]
  replace fill : ∀ z, fillLast (F z) = fillLast z := DFunLike.congr_fun fill
  refine ⟨(hatAut f, hatAut E), ⟨Subgroup.le_topologicalClosure _ ⟨E, ⟨fun i => ?_, 1, by simp [hE, fill]⟩, rfl⟩,
    Completion.ext (by simp [hE, hd]), 1, Completion.ext (by simp [hE, fill])⟩, rfl⟩
  obtain hi | ⟨j, e⟩ := cusp_cases (g := g) h' i
  · rw [hE, hc i hi]
  · rw [hE, ← e, hd]
    exact (disc g h').map_isConj (pure j)

theorem mem_pushes_of_discPushes (hn : 0 < n) (hm : 2 ≤ m) {p P} (hp : (p, P) ∈ discPushes g h h') :
    p ∈ pushes 0 (m + 1) := by
  have last : hat (disc g h') (η (c (.last _))) = η (c (.last N)) := by simp
  wlog hc : p (η (c (.last _))) = η (c (.last _)) generalizing p P
  · obtain ⟨R, hR⟩ := exists_retraction g hn h'
    obtain ⟨d, hd⟩ := isConj_iff.1 (exists_conj_of_mem_pushes hp.1).symm
    rw [← last, hp.2.1] at hd
    replace hp := mul_mem (innerAut_mem_discPushes h h' (R d)) hp
    rw [Prod.mk_mul_mk] at hp
    exact (mul_mem_cancel_left (innerAut_mem_braids _ (R d))).1 (this hp (by simpa [hR, -hat_η] using congrArg R hd))
  obtain ⟨hP, hd, γ, hγ⟩ := hp
  obtain ⟨p', hp', hc', hf⟩ := exists_mem_pushes γ
  obtain ⟨⟨p', P'⟩, ⟨hP', hd', γ', hγ'⟩, rfl⟩ := pushes_le_discPushes (g := g) h h' hm hp'
  dsimp only [MonoidHom.coe_fst] at *
  obtain rfl : γ = γ' := innerAut_injective (by omega) <| Aut.ext <|
    (hat_surjective (fill_surjective ((m + 1).le_add_right 1))).forall.2 fun z => disc_injective g hn h <| by
      simpa [hd', fill_disc h h', hf, -hat_hat] using hγ' (hat (disc g h') z)
  obtain ⟨δ, hδ, e⟩ := conj_push (by omega) isStep_one (by simp) hP hP' (by rw [← last, hd, hc])
    (by rw [← last, hd', hc']) (by simp [hγ, hγ'])
  obtain ⟨δ, -, rfl⟩ := (image_inertia last).ge hδ
  rw [show p = inn δ * p' from Aut.ext fun z => disc_injective g hn h' (by
    simpa [hd, hd'] using congr($e (hat (disc g h') z)))]
  exact mul_mem (innerAut_mem_braids _ _) hp'

theorem isStep_disc (hn : 0 < n) (hm : 2 ≤ m) {α β} {ψ : Aut _} {χ : Aut _} (step : IsStep α β) (hc : KeepsCusps χ)
    (hψ : ∀ z, α (hat (disc g h) z) = hat (disc g h) (ψ z))
    (hχ : ∀ z, β (hat (disc g h') z) = hat (disc g h') (χ z)) : IsStep ψ χ := by
  refine ⟨fun z => disc_injective g hn h ?_, ⟨1, hc⟩, hc _, fun p => ⟨fun hp => ?_, fun hp => ?_⟩⟩
  · rw [← fill_disc h h', ← hχ, step.fill_apply, fill_disc h h', hψ]
  all_goals
    obtain ⟨⟨q, P⟩, ⟨hP, hd, γ, hγ⟩, e⟩ := pushes_le_discPushes (g := g) h h' hm hp
    dsimp only [MonoidHom.coe_fst] at hP hd hγ e
  · refine mem_pushes_of_discPushes h h' hn hm (P := β⁻¹ * P * β) ⟨(step.normalises _).1 (by simpa [mul_assoc]),
      fun z => EquivLike.injective β (by simp [hχ, hd, e]), ψ⁻¹ γ, fun z => EquivLike.injective α ?_⟩
    simp [← step.fill_apply, hγ, hψ]
  · refine mem_pushes_of_discPushes h h' hn hm (P := β * P * β⁻¹) ⟨(step.normalises _).2 hP,
      (EquivLike.surjective χ).forall.2 (by simp [← hχ, hd, e]), ψ γ, (EquivLike.surjective β).forall.2 ?_⟩
    simp [step.fill_apply, hγ, hψ]

end pushes

theorem IsGlued.exists_restrict (hn : 0 < n) (h : n + (m + 1) = N + 1) (h' : n + (m + 2) = N + 2) {α φ β}
    {ψ : Aut _} (hβ : IsGlued α φ β) (hψ : ∀ z, α (hat (disc g h) z) = hat (disc g h) (ψ z))
    (h₀ : MapsCusp ψ 0 0) : ∃ χ : Aut _, MapsCusp χ 0 0 ∧ ∀ z, β (hat (disc g h') z) = hat (disc g h') (χ z) := by
  have split (z) : hat (disc g h') (hat splitLast z) = hat splitLast (hat (disc g h) z) := by
    simp [splitLast_comp_disc h h']
  have main (z) : β (hat (disc g h') (hat splitLast z)) = hat (disc g h') (hat splitLast (ψ z)) := by
    rw [split, split, hβ.main, hψ]
  have key (β : Aut _) := mem_of_pieces ((hat (disc g h')).1.range.comap (β.hom.comp (hat (disc g h'))).1)
    ((isCompact_range (hat (disc g h')).2).isClosed.preimage (β.hom.comp (hat (disc g h'))).2)
  obtain ⟨χ, hχ⟩ := TripodMap.exists_restrict (disc_injective g hn h') β
    (key β (fun z => ⟨_, (main z).symm⟩) fun w => ⟨HyperbolicCurveLGroup.tripod (φ w), by simp [hβ.tripod]⟩)
    (key β⁻¹ (fun z => ⟨hat splitLast (ψ⁻¹ z), EquivLike.injective β (by simp [main, -hat_hat])⟩)
      fun w => ⟨HyperbolicCurveLGroup.tripod (φ⁻¹ w), EquivLike.injective β (by simp [hβ.tripod])⟩)
  exact ⟨χ, mapsCusp_of_semiconj (fun z => disc_injective g hn h' ((hχ _).symm.trans (main z)))
    (splitLast_castSucc 0) h₀, hχ⟩

end MainClauses.AnabelianReciprocity.Forms.HyperbolicCurveLGroup.TripodMap
