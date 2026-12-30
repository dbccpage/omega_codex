import Gln.AnabelianGeometry.TeichmullerForms.LGroup.Birman

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.Forms.HyperbolicCurveLGroup
open Function SurfaceGroup

variable {g n N : ℕ} {α α' : Aut (ProSurface g n)} {β β' : Aut (ProSurface g (n + 1))} {φ φ' : Aut Tripod}

theorem Tower.isClosed_exists {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] [CompactSpace Y]
    {R : X → Y → Prop} (h : IsClosed {p : X × Y | R p.1 p.2}) : IsClosed {x | ∃ y, R x y} := by
  convert isClosedMap_fst_of_compactSpace _ h
  ext; simp

open Tower

theorem Tower.isClosed_forall {X : Type} {ι : Sort*} [TopologicalSpace X] {R : X → ι → Prop}
    (h : ∀ i, IsClosed {x | R x i}) : IsClosed {x | ∀ i, R x i} := by
  convert isClosed_iInter h
  ext; simp

theorem Tower.normalises_iff {G : Type} [Group G] {S : Subgroup G} {x : G} :
    (∀ p, x * p * x⁻¹ ∈ S ↔ p ∈ S) ↔ ∀ p ∈ S, x * p * x⁻¹ ∈ S ∧ x⁻¹ * p * x ∈ S :=
  ⟨fun h p hp => ⟨(h p).2 hp, (h _).1 (by simpa [mul_assoc])⟩,
    fun h p => ⟨fun hp => by simpa [mul_assoc] using (h _ hp).2, fun hp => (h p hp).1⟩⟩

theorem Tower.normalises_mul {G : Type} [Group G] {S : Subgroup G} {x y : G}
    (hx : ∀ p, x * p * x⁻¹ ∈ S ↔ p ∈ S) (hy : ∀ p, y * p * y⁻¹ ∈ S ↔ p ∈ S) (p : G) :
    x * y * p * (x * y)⁻¹ ∈ S ↔ p ∈ S := by
  simpa [mul_assoc] using (hx _).trans (hy p)

theorem Tower.normalises_inv {G : Type} [Group G] {S : Subgroup G} {x : G}
    (hx : ∀ p, x * p * x⁻¹ ∈ S ↔ p ∈ S) (p : G) : x⁻¹ * p * x⁻¹⁻¹ ∈ S ↔ p ∈ S := by
  simpa [mul_assoc] using (hx (x⁻¹ * p * x)).symm

theorem Tower.isClosed_braids (h : n ≤ N) : IsClosed (braids g h : Set (Aut (ProSurface g N))) :=
  Subgroup.isClosed_topologicalClosure _

theorem Tower.hatAut_mem {h : n ≤ N} {f} (hf : f ∈ BraidGroup g h) : hatAut f ∈ braids g h :=
  Subgroup.le_topologicalClosure _ ⟨f, hf, rfl⟩

theorem Tower.braids_induction {h : n ≤ N} {R : Aut (ProSurface g N) → Prop} (hR : IsClosed {p | R p})
    (H : ∀ f ∈ BraidGroup g h, R (hatAut f)) : ∀ p ∈ braids g h, R p := fun _ hp =>
  closure_minimal (by rintro _ ⟨f, hf, rfl⟩; exact H f hf) hR hp

theorem Tower.isClosed_isStep {X : Type} [TopologicalSpace X] {A : X → Aut (ProSurface g n)}
    {B : X → Aut (ProSurface g (n + 1))} (hA : Continuous A) (hB : Continuous B) :
    IsClosed {s | IsStep (A s) (B s)} := by
  have h₁ : IsClosed {s | ∀ x, hat fillLast (B s x) = A s (hat fillLast x)} :=
    isClosed_forall fun x => isClosed_eq (by fun_prop) (by fun_prop)
  have h₂ : IsClosed (⋃ e : Equiv.Perm (Fin (n + 1)), {s | ∀ i, MapsCusp (B s) i (e i)}) :=
    isClosed_iUnion_of_finite fun e => isClosed_forall fun i => (isClosed_mapsCusp _ _).preimage hB
  have h₃ : IsClosed {s | ∀ p ∈ pushes g n, B s * p * (B s)⁻¹ ∈ pushes g n ∧ (B s)⁻¹ * p * B s ∈ pushes g n} :=
    isClosed_forall fun p => isClosed_forall fun _ =>
      ((isClosed_braids _).preimage (f := fun s => B s * p * (B s)⁻¹) (by fun_prop)).inter
        ((isClosed_braids _).preimage (f := fun s => (B s)⁻¹ * p * B s) (by fun_prop))
  convert h₁.inter (h₂.inter (((isClosed_mapsCusp (.last n) (.last n)).preimage hB).inter h₃)) using 1
  exact Set.ext fun s => ⟨fun h => ⟨h.1, Set.mem_iUnion.2 h.2, h.3, normalises_iff.1 h.4⟩,
    fun h => ⟨h.1, Set.mem_iUnion.1 h.2.1, h.2.2.1, normalises_iff.2 h.2.2.2⟩⟩

theorem Tower.semiconj_inv {P Q : Type} [Group P] [TopologicalSpace P] [Group Q] [TopologicalSpace Q]
    {q : P → Q} {β : Aut P} {α : Aut Q} (h : ∀ x, q (β x) = α (q x)) (x : P) : q (β⁻¹ x) = α⁻¹ (q x) :=
  EquivLike.injective α (by simp [← h])

theorem Tower.exists_perm_castSucc {e : Equiv.Perm (Fin (n + 1))} (he : e (.last n) = .last n) :
    ∃ e₀ : Equiv.Perm (Fin n), ∀ i, (e₀ i).castSucc = e i.castSucc := by
  choose f hf using fun i : Fin n => Fin.exists_castSucc_eq.2 (he ▸ e.injective.ne i.castSucc_ne_last)
  exact ⟨.ofBijective f (Finite.injective_iff_bijective.1 fun i j h => by
    simpa [hf] using congrArg Fin.castSucc h), hf⟩

theorem Tower.exists_perm_succ (e₀ : Equiv.Perm (Fin n)) :
    ∃ e : Equiv.Perm (Fin (n + 1)), e (.last n) = .last n ∧ ∀ i, e i.castSucc = (e₀ i).castSucc :=
  ⟨finSuccEquivLast.symm.permCongr e₀.optionCongr, by simp, by simp⟩

theorem IsStep.mul (h : IsStep α β) (h' : IsStep α' β') : IsStep (α * α') (β * β') := by
  obtain ⟨e, he⟩ := h.permutes
  obtain ⟨e', he'⟩ := h'.permutes
  exact ⟨by simp [h.fill_apply, h'.fill_apply], ⟨e * e', fun i => (he _).mul (he' i)⟩, h.last.mul h'.last,
    normalises_mul h.normalises h'.normalises⟩

theorem IsStep.inv (h : IsStep α β) : IsStep α⁻¹ β⁻¹ := by
  obtain ⟨e, he⟩ := h.permutes
  exact ⟨semiconj_inv h.fill_apply, ⟨e⁻¹, fun i => by simpa using (he (e⁻¹ i)).inv⟩, h.last.inv,
    normalises_inv h.normalises⟩

theorem Tower.exists_perm_of_isStep (h : IsStep α β) :
    ∃ e : Equiv.Perm (Fin n), ∀ i, MapsCusp α i (e i) ∧ MapsCusp β i.castSucc (e i).castSucc := by
  obtain ⟨e, he⟩ := h.permutes
  obtain ⟨e₀, h₀⟩ := exists_perm_castSucc (e := .swap (.last n) (e (.last n)) * e) (by simp)
  have key (i : Fin n) : MapsCusp β i.castSucc (e₀ i).castSucc := by
    by_cases hi : e i.castSucc = .last n
    · simpa [h₀, hi] using ((he _).mul h.last.inv).mul (hi ▸ he i.castSucc)
    · simpa [h₀, Equiv.swap_apply_def, hi] using he _
  exact ⟨e₀, fun i => ⟨.of_fill (n.le_add_right 1) (key i) h.fill_apply, key i⟩⟩

theorem IsStep.keepsCusps_iff (hyp : 2 < 2 * g + n) (h : IsStep α β) : KeepsCusps β ↔ KeepsCusps α := by
  obtain ⟨e, he⟩ := exists_perm_of_isStep h
  refine ⟨fun hβ i => MapsCusp.of_fill (n.le_add_right 1) (hβ _) h.fill_apply,
    fun hα => Fin.lastCases h.last fun i => ?_⟩
  have := (he i).2
  rwa [(he i).1.unique hyp (hα i)] at this

theorem Tower.isStep_innerAut_fillLast (γ : ProSurface g (n + 1)) : IsStep (inn (hat fillLast γ)) (inn γ) :=
  ⟨by simp, ⟨1, mapsCusp_innerAut γ⟩, mapsCusp_innerAut γ _, fun p => by
    rw [mul_mem_cancel_right (inv_mem (innerAut_mem_braids _ γ)), mul_mem_cancel_left (innerAut_mem_braids _ γ)]⟩

def Tower.Permutes (f : MulAut (SurfaceGroup g n)) (e : Equiv.Perm (Fin n)) : Prop :=
  ∀ i, IsConj (c (e i)) (f (c i))

theorem Tower.Permutes.mul {f f' : MulAut (SurfaceGroup g n)} {e e'} (h : Permutes f e) (h' : Permutes f' e') :
    Permutes (f * f') (e * e') := fun i => (h _).trans (f.toMonoidHom.map_isConj (h' i))

theorem Tower.Permutes.inv {f : MulAut (SurfaceGroup g n)} {e} (h : Permutes f e) : Permutes f⁻¹ e⁻¹ :=
  fun i => by simpa using f⁻¹.toMonoidHom.map_isConj (h (e⁻¹ i)).symm

theorem Tower.permutes_one {f : MulAut (SurfaceGroup g n)} : Permutes f 1 ↔ f ∈ PureAut g n := .rfl

theorem Tower.conj_mem (h : n ≤ N) (γ : SurfaceGroup g N) : MulAut.conj γ ∈ BraidGroup g h :=
  ⟨fun _ => isConj_iff.2 ⟨γ, rfl⟩, fill h γ, by simp⟩

theorem Tower.Permutes.exists_fixing {f : MulAut (SurfaceGroup g n)} {e} (h : Permutes f e) {i} (hi : e i = i) :
    ∃ γ f', Permutes f' e ∧ f' (c i) = c i ∧ f = MulAut.conj γ * f' := by
  obtain ⟨γ, hγ⟩ := isConj_iff.1 (h i)
  exact ⟨γ, MulAut.conj γ⁻¹ * f, (permutes_one.2 (conj_mem le_rfl _).1).mul h,
    by simp [← hγ, hi, mul_assoc], by simp⟩

theorem Tower.Permutes.of_fill {f : MulAut (SurfaceGroup g (n + 1))} {f₀ : MulAut (SurfaceGroup g n)} {e}
    {e₀ : Equiv.Perm (Fin n)} (h : Permutes f e) (he : ∀ i, e i.castSucc = (e₀ i).castSucc)
    (hf : ∀ x, fillLast (f x) = f₀ (fillLast x)) : Permutes f₀ e₀ := fun i => by
  simpa [hf, he] using fillLast.map_isConj (h i.castSucc)

theorem Tower.Permutes.exists_fill {f : MulAut (SurfaceGroup g (n + 1))} {e} (hf : Permutes f e)
    (he : e (.last n) = .last n) : ∃ f₀ : MulAut (SurfaceGroup g n), ∀ x, fillLast (f x) = f₀ (fillLast x) := by
  have key {f : MulAut (SurfaceGroup g (n + 1))} {e} (hf : Permutes f e) (he : e (.last n) = .last n) :
      ∃ f₀ : SurfaceGroup g n →* SurfaceGroup g n, ∀ x, f₀ (fillLast x) = fillLast (f x) := by
    refine ⟨_, MonoidHom.liftOfRightInverse_comp_apply _ _ (rightInverse_surjInv (fill_surjective _))
      ⟨fillLast.comp f.toMonoidHom, (ker_fill _).le.trans (Subgroup.normalClosure_le_normal ?_)⟩⟩
    rintro _ ⟨i, hi, rfl⟩
    obtain rfl : i = .last n := Fin.last_le_iff.1 hi
    show fillLast (f _) = 1
    simpa [he] using fillLast.map_isConj (hf (.last n)).symm
  obtain ⟨u, hu⟩ := key hf he
  obtain ⟨v, hv⟩ := key hf.inv (Equiv.Perm.inv_eq_iff_eq.2 he.symm)
  have hs := fill_surjective (g := g) (n.le_add_right 1)
  exact ⟨⟨⟨u, v, hs.forall.2 (by simp [hu, hv]), hs.forall.2 (by simp [hu, hv])⟩, map_mul u⟩,
    fun x => (hu x).symm⟩

theorem Tower.Permutes.isStep {f : MulAut (SurfaceGroup g (n + 1))} {f₀ : MulAut (SurfaceGroup g n)} {e}
    (hf : Permutes f e) (he : e (.last n) = .last n) (h₀ : ∀ x, fillLast (f x) = f₀ (fillLast x)) :
    IsStep (hatAut f₀) (hatAut f) := by
  have key {f : MulAut (SurfaceGroup g (n + 1))} {e} (hf : Permutes f e) (he : e (.last n) = .last n) :
      ∀ p ∈ pushes g n, hatAut f * p * (hatAut f)⁻¹ ∈ pushes g n := by
    obtain ⟨f₀, h₀⟩ := hf.exists_fill he
    refine braids_induction ((isClosed_braids _).preimage (IsTopologicalGroup.continuous_conj _)) ?_
    rintro p ⟨hp, γ, hγ⟩
    rw [← map_inv, ← map_mul, ← map_mul]
    exact hatAut_mem ⟨permutes_one.1 (by simpa using (hf.mul (permutes_one.2 hp)).mul hf.inv), f₀ γ,
      f.surjective.forall.2 (by simp [h₀, hγ])⟩
  exact ⟨Completion.ext (by simp [h₀]), ⟨e, fun i => mapsCusp_hatAut (hf i)⟩,
    mapsCusp_hatAut (by simpa only [he] using hf (.last n)), normalises_iff.2 fun p hp =>
      ⟨key hf he p hp, by simpa using key hf.inv (Equiv.Perm.inv_eq_iff_eq.2 he.symm) p hp⟩⟩

theorem exists_isStep_hatAut (f : MulAut (SurfaceGroup g (n + 1))) (e : Equiv.Perm (Fin (n + 1)))
    (he : e (.last n) = .last n) (hf : ∀ i, IsConj (c (e i)) (f (c i))) :
    ∃ f₀ : MulAut (SurfaceGroup g n), (∀ x, fillLast (f x) = f₀ (fillLast x)) ∧ IsStep (hatAut f₀) (hatAut f) :=
  (Permutes.exists_fill hf he).imp fun _ h => ⟨h, Permutes.isStep hf he h⟩

theorem Tower.prod_adjacent {G : Type} [Group G] (i : Fin n) (w w' : Fin (n + 1) → G)
    (h : w i.castSucc * w i.succ = w' i.castSucc * w' i.succ)
    (h' : ∀ j, j ≠ i.castSucc → j ≠ i.succ → w j = w' j) : (List.ofFn w).prod = (List.ofFn w').prod := by
  induction n with
  | zero => exact i.elim0
  | succ n ih =>
    cases i using Fin.cases with
    | zero =>
      have (j : Fin n) := h' j.succ.succ (Fin.succ_ne_zero _) ((Fin.succ_injective _).ne j.succ_ne_zero)
      simpa [this, ← mul_assoc] using h
    | succ i =>
      rw [List.ofFn_succ, List.ofFn_succ (f := w'), List.prod_cons, List.prod_cons,
        h' 0 (Fin.succ_ne_zero i.castSucc).symm (Fin.succ_ne_zero _).symm,
        ih i _ (fun j => w' j.succ) h fun j h₁ h₂ =>
          h' _ ((Fin.succ_injective _).ne h₁) ((Fin.succ_injective _).ne h₂)]

theorem Tower.exists_halfTwist (i : Fin n) :
    ∃ f : MulAut (SurfaceGroup g (n + 1)), Permutes f (.swap i.castSucc i.succ) := by
  have ne : i.succ ≠ i.castSucc := Fin.castSucc_lt_succ.ne'
  let T (u v : SurfaceGroup g (n + 1)) (h : u * v = c i.castSucc * c i.succ) :
      SurfaceGroup g (n + 1) →* SurfaceGroup g (n + 1) :=
    lift a b (fun j => if j = i.castSucc then u else if j = i.succ then v else c j)
      (by rw [AnabelianReciprocityLaw.surfaceWord, prod_adjacent i _ c (by simp [ne, h]) (by simp +contextual)]; exact relation)
  refine ⟨(T (c i.castSucc * c i.succ * (c i.castSucc)⁻¹) (c i.castSucc) (by group)).toMulEquiv
    (T (c i.succ) ((c i.succ)⁻¹ * c i.castSucc * c i.succ) (by group))
    (hom_ext (by simp [T]) (by simp [T]) fun j => ?_) (hom_ext (by simp [T]) (by simp [T]) fun j => ?_),
    fun j => ?_⟩
  iterate 2 by_cases h₁ : j = i.castSucc <;> by_cases h₂ : j = i.succ <;> simp_all [T, mul_assoc]
  simp only [MonoidHom.toMulEquiv_apply, T, lift_c, Equiv.swap_apply_def]
  split_ifs
  exacts [isConj_iff.2 ⟨_, rfl⟩, .refl _, .refl _]

theorem exists_perm_cusps (e : Equiv.Perm (Fin n)) :
    ∃ f : MulAut (SurfaceGroup g n), ∀ i, IsConj (c (e i)) (f (c i)) := by
  obtain _ | n := n
  · exact ⟨1, finZeroElim⟩
  induction e using Submonoid.dense_induction _ (Equiv.Perm.mclosure_swap_castSucc_succ n) with
  | mem _ h => obtain ⟨i, rfl⟩ := h; exact exists_halfTwist i
  | one => exact ⟨1, fun _ => .refl _⟩
  | mul _ _ h h' => exact ⟨_, Permutes.mul h.choose_spec h'.choose_spec⟩

theorem Tower.hom_ext_split {G : Type} [Group G] {f f' : SurfaceGroup g (n + 2) →* G}
    (h : ∀ x, f (splitLast x) = f' (splitLast x)) (hc : f (c (.last _)) = f' (c (.last _))) : f = f' :=
  hom_ext (fun i => by simpa [splitLast] using h (a i)) (fun i => by simpa [splitLast] using h (b i)) <|
    Fin.lastCases hc <| Fin.lastCases (by simpa [splitLast, hc] using h (c (.last n)))
      fun i => by simpa [splitLast] using h (c i.castSucc)

theorem Tower.fill_split (x : SurfaceGroup g (n + 1)) : fillLast (splitLast x) = x := by
  refine congr($(hom_ext (f := fillLast.comp splitLast) (f' := .id _) ?_ ?_ (Fin.lastCases ?_ fun i => ?_)) x) <;>
    simp [splitLast] <;> rfl

theorem Tower.exists_glue {f : MulAut (SurfaceGroup g (n + 1))} {e} (hf : Permutes f e)
    (he : e (.last n) = .last n) (hc : f (c (.last n)) = c (.last n)) :
    ∃ f' : MulAut (SurfaceGroup g (n + 2)), (∀ x, fillLast (f' x) = f (fillLast x)) ∧
      f' (c (Fin.last n).castSucc) = c (Fin.last n).castSucc ∧ f' (c (.last _)) = c (.last _) ∧
      ∀ i, IsConj (c (e i).castSucc) (f' (c i.castSucc)) := by
  have last : splitLast (c (g := g) (.last n)) = c (Fin.last n).castSucc * c (.last _) := by simp [splitLast]
  have old (i : Fin n) : splitLast (c (g := g) i.castSucc) = c i.castSucc.castSucc := by simp [splitLast]
  have key (f : MulAut (SurfaceGroup g (n + 1))) (hc : f (c (.last n)) = c (.last n)) :
      ∃ u : SurfaceGroup g (n + 2) →* SurfaceGroup g (n + 2),
        (∀ x, u (splitLast x) = splitLast (f x)) ∧ u (c (.last _)) = c (.last _) := by
    let s := splitLast.comp f.toMonoidHom
    have hs : s (c (.last n)) = _ := (congrArg splitLast hc).trans last
    have rel := (map_surfaceWord s ..).symm.trans ((congrArg s relation).trans s.map_one)
    let u : SurfaceGroup g (n + 2) →* _ := lift (s <| a ·) (s <| b ·)
      (Fin.snoc (Fin.snoc (fun i => s (c i.castSucc)) (c (Fin.last n).castSucc)) (c (.last _)))
      (by simpa [surfaceWord_succ, hs, mul_assoc] using rel)
    refine ⟨u, DFunLike.congr_fun (hom_ext (f := u.comp splitLast) (f' := s) ?_ ?_ (Fin.lastCases ?_ ?_)), ?_⟩ <;>
      simp [u, splitLast, hs]
  obtain ⟨u, hu, hu'⟩ := key f hc
  obtain ⟨v, hv, hv'⟩ := key f⁻¹ (f.symm_apply_eq.2 hc.symm)
  obtain ⟨e₀, h₀⟩ := exists_perm_castSucc he
  have fix : u (c (Fin.last n).castSucc) = c (Fin.last n).castSucc := by
    simpa [hc, last, hu'] using hu (c (.last n))
  refine ⟨u.toMulEquiv v (hom_ext_split (by simp [hu, hv]) (by simp [hu', hv']))
    (hom_ext_split (by simp [hu, hv]) (by simp [hu', hv'])),
    DFunLike.congr_fun (hom_ext_split (f := fillLast.comp u) (f' := f.toMonoidHom.comp fillLast)
      (by simp [hu, fill_split]) (by simp [hu'])), fix, hu', Fin.lastCases ?_ fun i => ?_⟩
  · rw [he, MonoidHom.toMulEquiv_apply, fix]
  · simpa only [← h₀, ← hu, old, MonoidHom.toMulEquiv_apply] using splitLast.map_isConj (hf i.castSucc)

theorem Tower.permutes_succ {f : MulAut (SurfaceGroup g (n + 1))} {e₀ : Equiv.Perm (Fin n)}
    (hc : f (c (.last n)) = c (.last n)) (hf : ∀ i, IsConj (c (e₀ i).castSucc) (f (c i.castSucc))) :
    ∃ e, Permutes f e ∧ e (.last n) = .last n := by
  obtain ⟨e, he, he'⟩ := exists_perm_succ e₀
  exact ⟨e, Fin.lastCases (by rw [he, hc]) fun i => he' i ▸ hf i, he⟩

theorem Tower.exists_lift_pure {f} (hf : f ∈ PureAut g (n + 1)) : ∃ f' ∈ PureAut g (n + 2),
    f' (c (.last _)) = c (.last _) ∧ ∀ x, fillLast (f' x) = f (fillLast x) := by
  obtain ⟨γ, t, ht, hc, rfl⟩ := (permutes_one.2 hf).exists_fixing (i := .last n) rfl
  obtain ⟨p, hp, hpc, hpγ⟩ := exists_push γ
  obtain ⟨f', h₁, -, h₂, h₃⟩ := exists_glue ht rfl hc
  exact ⟨p * f', mul_mem hp (Fin.lastCases (by rw [h₂]) h₃), by simp [h₂, hpc], by simp [hpγ, h₁]⟩

theorem exists_lift_mappingClass (f : MulAut (SurfaceGroup g (n + 1))) (e : Equiv.Perm (Fin (n + 1)))
    (hf : ∀ i, IsConj (c (e i)) (f (c i))) : ∃ f' : MulAut (SurfaceGroup g (n + 2)),
    (∀ x, fillLast (f' x) = f (fillLast x)) ∧ f' (c (.last _)) = c (.last _) ∧
      ∀ i, IsConj (c (e i).castSucc) (f' (c i.castSucc)) := by
  obtain ⟨e', hl, he'⟩ := exists_perm_succ e
  obtain ⟨-, t, ht, htc, -⟩ := Permutes.exists_fixing (exists_perm_cusps (g := g) e').choose_spec hl
  obtain ⟨t₀, h₀⟩ := ht.exists_fill hl
  obtain ⟨p, hp, hpc, hpf⟩ := exists_lift_pure (f := f * t₀⁻¹)
    (permutes_one.1 (by simpa using Permutes.mul hf (ht.of_fill he' h₀).inv))
  exact ⟨p * t, by simp [hpf, h₀], by simp [htc, hpc], fun i => he' i ▸ (permutes_one.2 hp).mul ht i.castSucc⟩

theorem Tower.braidGroup_self {f} (hf : f ∈ BraidGroup g (le_refl n)) : ∃ γ, MulAut.conj γ = f :=
  hf.2.imp fun γ h => MulEquiv.ext fun x => by simpa using (h x).symm

theorem Tower.exists_lift_braid {h : n ≤ N} {f} (hf : f ∈ BraidGroup g h) :
    ∃ f' ∈ BraidGroup g (h.trans (N.le_add_right 1)),
      f' (c (.last N)) = c (.last N) ∧ ∀ x, fillLast (f' x) = f (fillLast x) := by
  obtain ⟨f', hf', hc, H⟩ : ∃ f' ∈ PureAut g (N + 1), f' (c (.last N)) = c (.last N) ∧
      ∀ x, fillLast (f' x) = f (fillLast x) := by
    obtain _ | N := N
    · obtain rfl := Nat.le_zero.1 h
      obtain ⟨γ, rfl⟩ := braidGroup_self hf
      exact exists_push γ
    · exact exists_lift_pure hf.1
  exact ⟨f', ⟨hf', hf.2.imp fun γ hγ x => by simpa [← H] using hγ (fillLast x)⟩, hc, H⟩

theorem Tower.exists_fill_braid (h : n ≤ N) {f'} (hf : f' ∈ BraidGroup g (h.trans (N.le_add_right 1))) :
    ∃ f ∈ BraidGroup g h, ∀ x, fillLast (f' x) = f (fillLast x) := by
  obtain ⟨f, H⟩ := (permutes_one.2 hf.1).exists_fill rfl
  exact ⟨f, ⟨(permutes_one.2 hf.1).of_fill (e₀ := 1) (fun _ => rfl) H, hf.2.imp fun γ hγ =>
    (fill_surjective (N.le_add_right 1)).forall.2 fun x => by simpa [← H] using hγ x⟩, H⟩

theorem exists_tower (C : ∀ N, Aut (ProSurface g N) → Prop) (hα : C n α)
    (h : ∀ N, n ≤ N → ∀ α, C N α → ∃ β, C (N + 1) β ∧ IsStep α β) :
    ∃ β, IsTower n β ∧ β n = α ∧ ∀ N, n ≤ N → C N (β N) := by
  choose! next hC hS using h
  let B (N : ℕ) : Aut (ProSurface g N) :=
    if h : n ≤ N then Nat.leRecOn (C := fun N => Aut (ProSurface g N)) h (next _) α else 1
  have h₀ : B n = α := by simp [B, Nat.leRecOn_self]
  have h₁ (N) (h : n ≤ N) : B (N + 1) = next N (B N) := by
    simp [B, h, h.trans (N.le_add_right 1), Nat.leRecOn_succ h]
  have H : ∀ N, n ≤ N → C N (B N) := Nat.le_induction (h₀ ▸ hα) fun N h ih => h₁ N h ▸ hC N h _ ih
  exact ⟨B, fun N h => h₁ N h ▸ hS N h _ (H N h), h₀, H⟩

theorem Tower.isTower_update {B : ∀ N, Aut (ProSurface g N)} (hB : IsTower (n + 1) B)
    (h : IsStep α (B (n + 1))) : IsTower n (update B n α) := fun N hN => by
  obtain rfl | hN := hN.eq_or_lt
  · simpa using h
  · simpa [hN.ne', show N + 1 ≠ n by omega] using hB N hN

theorem Tower.extends_of_steps {B : ∀ N, Aut (ProSurface g N)} (hB : IsTower (n + 2) B) (h₁ : IsStep α β)
    (h₂ : IsStep β (B (n + 2))) (h : ∀ w, B (n + 2) (tripod w) = tripod (φ w)) : Extends α φ :=
  ⟨_, isTower_update (α := α) (isTower_update hB h₂) (by simpa using h₁), by simp, by simpa using h⟩

theorem Extends.mul (h : Extends α φ) (h' : Extends α' φ') : Extends (α * α') (φ * φ') := by
  obtain ⟨B, hB, rfl, h⟩ := h
  obtain ⟨B', hB', rfl, h'⟩ := h'
  exact ⟨B * B', fun N hN => (hB N hN).mul (hB' N hN), rfl, by simp [h, h']⟩

theorem Extends.inv (h : Extends α φ) : Extends α⁻¹ φ⁻¹ := by
  obtain ⟨B, hB, rfl, h⟩ := h
  exact ⟨B⁻¹, fun N hN => (hB N hN).inv, rfl, fun w => (semiconj_inv (fun w => (h w).symm) w).symm⟩

theorem isClosed_extends : IsClosed {p : Aut (ProSurface g n) × Aut Tripod | Extends p.1 p.2} :=
  isClosed_exists <| .and
    (isClosed_forall fun _ => isClosed_forall fun _ => isClosed_isStep (by fun_prop) (by fun_prop)) <|
    .and (isClosed_eq (by fun_prop) (by fun_prop)) (isClosed_forall fun _ => isClosed_eq (by fun_prop) (by fun_prop))

theorem Tower.isClosed_extends_one : IsClosed {α : Aut (ProSurface g n) | Extends α 1} :=
  isClosed_extends.preimage (Continuous.prodMk_left 1)

theorem Tower.Permutes.extends {f : MulAut (SurfaceGroup g (n + 1))} {f₀ : MulAut (SurfaceGroup g n)} {e}
    (hf : Permutes f e) (he : e (.last n) = .last n) (hc : f (c (.last n)) = c (.last n))
    (h₀ : ∀ x, fillLast (f x) = f₀ (fillLast x)) : Extends (hatAut f₀) 1 := by
  obtain ⟨f', h₁, hx, hy, h⟩ := exists_glue hf he hc
  obtain ⟨e', hf', he'⟩ := permutes_succ hy h
  obtain ⟨B, hB, h₂, -⟩ := exists_tower (fun N α => ∃ f e, Permutes (g := g) (n := N) f e ∧ hatAut f = α)
    ⟨f', e', hf', rfl⟩ <| by
      rintro (_ | N) hN _ ⟨f, e, hf, rfl⟩
      · omega
      obtain ⟨f', h₁, hy, h⟩ := exists_lift_mappingClass f e hf
      obtain ⟨e', hf', he'⟩ := permutes_succ hy h
      exact ⟨_, ⟨f', e', hf', rfl⟩, hf'.isStep he' h₁⟩
  exact extends_of_steps hB (hf.isStep he h₀) (h₂ ▸ hf'.isStep he' h₁) (by simp [h₂, tripod, hx, hy])

theorem extends_hatAut (f : MulAut (SurfaceGroup g (n + 1))) (e : Equiv.Perm (Fin (n + 1)))
    (hf : ∀ i, IsConj (c (e i)) (f (c i))) : Extends (hatAut f) 1 := by
  obtain ⟨f', h₁, hy, h⟩ := exists_lift_mappingClass f e hf
  obtain ⟨e', hf', he'⟩ := permutes_succ hy h
  exact hf'.extends he' hy h₁

theorem extends_of_mem_braids {h : n ≤ N} {p} (hp : p ∈ braids g h) : Extends p 1 := by
  refine braids_induction isClosed_extends_one (fun f hf => ?_) p hp
  obtain ⟨f', hf', hc, H⟩ := exists_lift_braid hf
  exact (permutes_one.2 hf'.1).extends rfl hc H

theorem Tower.extends_innerAut (γ : ProSurface g n) (w : Tripod) : Extends (inn γ) (inn w) := by
  obtain ⟨B, hB, h, -⟩ := extends_of_mem_braids (innerAut_mem_braids le_rfl (tripod (g := g) (n := n) w))
  obtain ⟨δ, hδ⟩ : ∃ δ : ProSurface g n, Extends (inn δ) (inn w) :=
    ⟨_, extends_of_steps hB (isStep_innerAut_fillLast _) (h ▸ isStep_innerAut_fillLast (tripod w)) (by simp [h])⟩
  simpa using (extends_of_mem_braids (innerAut_mem_braids le_rfl (γ * δ⁻¹))).mul hδ

theorem Extends.congr (h : Extends α φ) (hα : outer α' = outer α) (hφ : outer φ' = outer φ) :
    Extends α' φ' := by
  obtain ⟨γ, rfl⟩ := outer_eq_outer.1 hα
  obtain ⟨w, rfl⟩ := outer_eq_outer.1 hφ
  exact (extends_innerAut γ w).mul h

theorem Tower.braids_self (α p : Aut (ProSurface g n)) :
    α * p * α⁻¹ ∈ braids g (le_refl n) ↔ p ∈ braids g (le_refl n) := by
  refine normalises_iff.2 (fun p hp => ?_) p
  obtain ⟨γ, hγ⟩ := fill_of_mem_braids hp
  obtain rfl : p = inn γ := Aut.ext (by simpa using hγ)
  exact ⟨conj_innerAut α γ ▸ innerAut_mem_braids _ _,
    by simpa only [← conj_innerAut, inv_inv] using innerAut_mem_braids le_rfl (α⁻¹ γ)⟩

theorem Tower.exists_step_above (h : n ≤ N) :
    ∀ p ∈ braids g h, ∃ q ∈ braids g (h.trans (N.le_add_right 1)), IsStep p q := by
  refine braids_induction (isClosed_exists (((isClosed_braids _).preimage continuous_snd).inter
    (isClosed_isStep continuous_fst continuous_snd))) fun f hf => ?_
  obtain ⟨f', hf', -, H⟩ := exists_lift_braid hf
  exact ⟨_, hatAut_mem hf', (permutes_one.2 hf'.1).isStep rfl H⟩

theorem Tower.exists_step_below (h : n ≤ N) :
    ∀ q ∈ braids g (h.trans (N.le_add_right 1)), ∃ p ∈ braids g h, IsStep p q := by
  refine braids_induction (isClosed_exists (((isClosed_braids _).preimage continuous_snd).inter
    (isClosed_isStep continuous_snd continuous_fst))) fun f' hf' => ?_
  obtain ⟨f, hf, H⟩ := exists_fill_braid h hf'
  exact ⟨_, hatAut_mem hf, (permutes_one.2 hf'.1).isStep rfl H⟩

theorem Tower.braids_mono {M : ℕ} (h : n ≤ N) (h' : N ≤ M) : braids g h' ≤ braids g (h.trans h') :=
  Subgroup.topologicalClosure_mono <| Subgroup.map_mono fun _ ⟨hf, γ, hγ⟩ =>
    ⟨hf, fill h γ, fun x => by simpa using congrArg (fill h) (hγ x)⟩

theorem Tower.mem_braids_of_isStep (hyp : 2 < 2 * g + n) {h : n ≤ N} {p q} (hp : p ∈ braids g h)
    (hq : IsStep p q) : q ∈ braids g (h.trans (N.le_add_right 1)) := by
  obtain ⟨r, hr, H⟩ := exists_step_above h p hp
  exact (mul_mem_cancel_right (inv_mem hr)).1 <| braids_mono h _ <|
    IsStep.mem_pushes (γ := 1) (by omega) (by simpa using hq.mul H.inv)

theorem Tower.normalises_step (hyp : 2 < 2 * g + n) {h : n ≤ N} {α β} (hβ : IsStep α β)
    (hα : ∀ p, α * p * α⁻¹ ∈ braids g h ↔ p ∈ braids g h) :
    ∀ q, β * q * β⁻¹ ∈ braids g (h.trans (N.le_add_right 1)) ↔ q ∈ braids g (h.trans (N.le_add_right 1)) := by
  refine normalises_iff.2 fun q hq => ?_
  obtain ⟨p, hp, H⟩ := exists_step_below h q hq
  exact (normalises_iff.1 hα p hp).imp (mem_braids_of_isStep hyp · ((hβ.mul H).mul hβ.inv))
    (mem_braids_of_isStep hyp · ((hβ.inv.mul H).mul hβ))

theorem Tower.exists_step_of_normalises (hyp : 2 < 2 * g + n) (h : n ≤ N) {β : Aut (ProSurface g (N + 1))}
    (hc : KeepsCusps β) (hβ : ∀ q, β * q * β⁻¹ ∈ braids g (h.trans (N.le_add_right 1)) ↔
      q ∈ braids g (h.trans (N.le_add_right 1))) :
    ∃ α, IsStep α β ∧ ∀ p, α * p * α⁻¹ ∈ braids g h ↔ p ∈ braids g h := by
  obtain ⟨α, hα⟩ := exists_fill (N.le_add_right 1) β fun i _ => hc i
  have hα' := semiconj_inv hα
  have key {q} (hq : q ∈ braids g (h.trans (N.le_add_right 1))) (p : Aut (ProSurface g N))
      (H : ∀ x, hat fillLast (q x) = p (hat fillLast x)) : p ∈ braids g h ∧ IsStep p q := by
    obtain ⟨r, hr⟩ := exists_step_below h q hq
    rwa [Aut.ext ((hat_surjective (fill_surjective _)).forall.2 fun x => (H x).symm.trans (hr.2.fill_apply x))]
  refine ⟨α, ⟨hα, ⟨1, hc⟩, hc _, normalises_iff.2 fun q hq => ?_⟩, normalises_iff.2 fun p hp => ?_⟩
  · obtain ⟨γ, hγ⟩ := fill_of_mem_braids hq
    obtain ⟨h₁, h₂⟩ := normalises_iff.1 hβ q (braids_mono h _ hq)
    exact ⟨(key h₁ (inn (α γ)) (by simp [hα, hα', hγ])).2.mem_pushes (by omega),
      (key h₂ (inn (α⁻¹ γ)) (by simp [hα, hα', hγ])).2.mem_pushes (by omega)⟩
  · obtain ⟨q, hq, H⟩ := exists_step_above h p hp
    obtain ⟨h₁, h₂⟩ := normalises_iff.1 hβ q hq
    exact ⟨(key h₁ _ (by simp [hα, hα', H.fill_apply])).1, (key h₂ _ (by simp [hα, hα', H.fill_apply])).1⟩

theorem mem_braids_of_normalises (hyp : 2 < 2 * g + n) (h : n ≤ N) {β : Aut (ProSurface g N)}
    (hc : KeepsCusps β) (hβ : ∀ p, β * p * β⁻¹ ∈ braids g h ↔ p ∈ braids g h) (γ)
    (hγ : ∀ x, hat (fill h) (β x) = γ * hat (fill h) x * γ⁻¹) : β ∈ braids g h := by
  induction N, h using Nat.le_induction with
  | base => exact (Aut.ext (by simpa using hγ) : β = inn γ) ▸ innerAut_mem_braids _ _
  | succ N h ih =>
    obtain ⟨α, H, hα⟩ := exists_step_of_normalises hyp h hc hβ
    exact mem_braids_of_isStep hyp (ih ((H.keepsCusps_iff (by omega)).1 hc) hα
      ((hat_surjective (fill_surjective (N.le_add_right 1))).forall.2 fun x => by
        simpa [← H.fill_apply] using hγ x)) H

end MainClauses.AnabelianReciprocity.Forms.HyperbolicCurveLGroup
