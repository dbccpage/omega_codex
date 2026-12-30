import Gln.ArtinConjecture.SolubleLayers.LinearMethod.BoundaryRing.Algebra
open Filter Topology IsLocalRing
set_option linter.unusedSectionVars false
noncomputable section
namespace ArtinSoluble.L.Edge
open Iwasawa
variable {p : ℕ} [Fact p.Prime] {α G H Λ Λ' : Type} [CommGroup G] [TopologicalSpace G] [IsFiniteZpModule p G]
  [CommGroup H] [TopologicalSpace H] [IsFiniteZpModule p H] [CommRing Λ] [IsLocalRing Λ] [IsNoetherianRing Λ] [PComplete p Λ]
  [CommRing Λ'] [IsLocalRing Λ'] [IsNoetherianRing Λ'] [PComplete p Λ'] (E : Edge p G) {E' : Edge p H} {φ : G →ₜ* H}

variable (Λ) in
theorem of_sub_one_mem_sup {d : G} (hd : d ∈ E.D) : Iwasawa.of Λ d - 1 ∈ Ideal.span {E.T Λ} ⊔ E.I Λ := by
  have h1 : augIdeal Λ (insert E.γ {d | d ∈ E.D ∧ E.ℓ d = 1}) ≤ Ideal.span {E.T Λ} ⊔ E.I Λ := by
    refine augIdeal_le.2 ?_
    rintro g (rfl | hg)
    exacts [Ideal.mem_sup_left (Ideal.mem_span_singleton_self _), Ideal.mem_sup_right (E.of_sub_one_mem_I Λ hg.1 hg.2)]
  rw [← augIdeal_topologicalClosure (p := p)] at h1
  exact h1 (of_sub_one_mem_augIdeal (E.mem_of_norm_le E.γ_mem hd (E.norm_le d hd) (Subgroup.isClosed_topologicalClosure _)
    (Subgroup.le_topologicalClosure _ (Subgroup.subset_closure (.inl rfl)))
    fun x a b => Subgroup.le_topologicalClosure _ (Subgroup.subset_closure (.inr ⟨a, b⟩))))

variable (f : Λ →+* Λ') [IsLocalHom f]

section
variable {E} (h : E.IsHom E' φ) {x : E.𝔸 Λ}

theorem extends_map : Bdry.Extends (map h f) ((push Λ' φ).toRingHom.comp (mapCoeff G f)) := ⟨map_algebraMap h f, h.I_le f⟩

theorem map_map {K Λ'' : Type} [CommGroup K] [TopologicalSpace K] [IsFiniteZpModule p K] [CommRing Λ''] [IsLocalRing Λ'']
    [IsNoetherianRing Λ''] [PComplete p Λ''] {E'' : Edge p K} {ψ : H →ₜ* K} (h' : E'.IsHom E'' ψ) (f' : Λ' →+* Λ'')
    [IsLocalHom f'] (k : E.IsHom E'' (ψ.comp φ)) (x : E.𝔸 Λ) : map h' f' (map h f x) = map k (f'.comp f) x :=
  DFunLike.congr_fun (Bdry.hom_ext (E''.𝕀 Λ'') (F' := (map h' f').comp (map h f))
    (fun _ ha => (extends_map (f'.comp f) k).mem (Ideal.mem_map_of_mem _ ha))
    fun a => by simp [← push_mapCoeff, push_push, mapCoeff_mapCoeff]).symm x

theorem spec_map (x : E.𝔸 Λ) : E'.spec f (map h (.id Λ) x) = map h (.id Λ') (E.spec f x) :=
  (map_map _ h E'.isHom_id f h x).trans (map_map f E.isHom_id h (.id Λ') h x).symm

theorem primitive_of_map (k : (map h f x).Primitive) : x.Primitive := (extends_map f h).primitive k
theorem orderZero_map (k : x.OrderZero) : (map h f x).OrderZero := (extends_map f h).orderZero k
theorem over_map : ∃ n : ℕ, ∀ c m (x : E.𝔸 Λ), x.Over c m → (map h f x).Over (n * (c + 1)) (n * m) :=
  (extends_map f h).exists_over
theorem isOver_map (k : x.IsOver) : (map h f x).IsOver := by
  obtain ⟨c, m, k⟩ := k; exact ((over_map f h).choose_spec c m x k).isOver

theorem small_map (c : ℕ) : ∃ c' e : ℕ, ∀ j (x : E.𝔸 Λ), Bdry.Over c 0 (Bdry.inv _ _ ^ (e * j) * x) →
    Bdry.Over c' 0 (Bdry.inv _ _ ^ j * map h f x) :=
  (extends_map f h).small (Ideal.le_radical (by simpa [T] using E'.of_sub_one_mem_sup Λ' (h.mem _ E.γ_mem))) c

theorem tends_map {c : ℕ} {l : Filter α} {y : α → E.𝔸 Λ} (k : Bdry.Tends c y l x) :
    ∃ c', Bdry.Tends c' (fun i => map h f (y i)) l (map h f x) := by
  obtain ⟨c', e, H⟩ := small_map f h c
  exact ⟨c', fun j => (k (e * j)).mono fun i hi => by simpa only [map_sub] using H j _ hi⟩

theorem null_map {c : ℕ} {y : α → E.𝔸 Λ} (k : Bdry.Null c y) : ∃ c', Bdry.Null c' fun i => map h f (y i) := by
  obtain ⟨c', e, H⟩ := small_map f h c
  obtain ⟨n, hn⟩ := over_map f h
  obtain ⟨m, hm⟩ := k.bdd
  exact ⟨max c' (n * (c + 1)), ⟨_, fun i => (hn _ _ _ (hm i)).mono (le_max_right _ _) le_rfl⟩,
    fun j => (k.null (e * j)).mono fun i hi => (H j _ hi).mono (le_max_left _ _) le_rfl⟩
end

variable {E} (Λ) in
theorem map_id_injective {E' : Edge p G} (h : E.IsHom E' (.id G)) : Function.Injective (map h (.id Λ)) := by
  refine (injective_iff_map_eq_zero _).2 fun x hx => ?_
  have hF := extends_map (.id Λ) h
  let P := (E'.I Λ).map (algebraMap _ (E.𝔸 Λ))
  have h1 : E.𝕀 Λ ≤ P := Ideal.map_mono fun a ha => by simpa using hF.le ha
  have h2 n : x ∈ P ^ n := by
    obtain ⟨a, i, ha⟩ := Bdry.approx x n
    have := hF.mem_pow ha
    rw [map_sub, hx, zero_sub, neg_mem_iff, map_mul, Ideal.mul_unit_mem_iff_mem _ ((Bdry.isUnit_inv.pow i).map _),
      map_algebraMap, Bdry.algebraMap_mem_iff, push_id, mapCoeff_id] at this
    refine (Submodule.sub_mem_iff_left _ (Ideal.mul_mem_right _ _ ?_)).1 (Ideal.pow_right_mono h1 n ha)
    rw [← Ideal.map_pow]; exact Ideal.mem_map_of_mem _ this
  obtain ⟨⟨r, hr⟩, e⟩ := (P.mem_iInf_smul_pow_eq_bot_iff x).1 (by simpa using h2)
  have h3 : P ≤ (E'.𝕀 Λ).comap (map h (.id Λ)) :=
    Ideal.map_le_iff_le_comap.2 fun a ha => by simpa [Bdry.algebraMap_mem_ideal] using ha
  have h4 : Bdry.Primitive (1 - r) := hF.primitive (E'.primitive_of_isUnit (Bdry.isUnit_of_sub_mem isUnit_one (by simpa using h3 hr)))
  exact (E.mem_nonZeroDivisors h4).1 x (by rw [sub_mul, one_mul, sub_eq_zero]; exact e.symm)

theorem extends_spec : Bdry.Extends (E.spec f) (mapCoeff G f) :=
  ⟨by simp, fun a ha => by simpa using E.isHom_id.I_le f ha⟩

@[simp] theorem mapCoeff_T : mapCoeff G f (E.T Λ) = E.T Λ' := by simp [T]

theorem spec_term (a : Iwasawa Λ G) (i : ℕ) :
    E.spec f (algebraMap _ _ a * Bdry.inv _ _ ^ i) = algebraMap _ _ (mapCoeff G f a) * Bdry.inv _ _ ^ i :=
  (E.extends_spec f).term (E.mapCoeff_T f) a i

theorem spec_id (x : E.𝔸 Λ) : E.spec (.id Λ) x = x :=
  DFunLike.congr_fun (Bdry.hom_ext (E.𝕀 Λ) (F := .id _) (F' := E.spec (.id Λ)) (fun _ ha => Ideal.mem_map_of_mem _ ha) (by simp)).symm x

theorem red_mapCoeff (a : Iwasawa Λ G) : E.red Λ' (mapCoeff G f a) = mapCoeff _ (ResidueField.map f) (E.red Λ a) := by
  simp [red, ← push_mapCoeff, mapCoeff_mapCoeff, ResidueField.map_comp_residue]

theorem spec_mem_iff {x : E.𝔸 Λ} : E.spec f x ∈ E.𝕀 Λ' ↔ x ∈ E.𝕀 Λ := by
  obtain ⟨a, i, ha⟩ := Bdry.approx_one x
  have := (E.extends_spec f).mem ha
  rw [map_sub, spec_term] at this
  rw [Bdry.mem_iff_of_approx ha, Bdry.mem_iff_of_approx this, ← red_eq_zero, ← red_eq_zero, red_mapCoeff,
    map_eq_zero_iff _ (mapCoeff_injective (RingHom.injective _))]

theorem primitive_spec {x : E.𝔸 Λ} : (E.spec f x).Primitive ↔ x.Primitive :=
  not_congr (exists_congr fun n => by rw [← map_pow]; exact E.spec_mem_iff f)

theorem orderZero_spec {x : E.𝔸 Λ} : (E.spec f x).OrderZero ↔ x.OrderZero := by
  refine ⟨fun h => ?_, orderZero_map f _⟩
  suffices ∃ b : Iwasawa Λ G, x - algebraMap _ _ b ∈ E.𝕀 Λ by
    obtain ⟨b, hb⟩ := this
    have : IsUnit (mapCoeff G f b) := E.isUnit_of_orderZero (h.of_sub_mem (by simpa using neg_mem ((E.extends_spec f).mem hb)))
    exact ⟨(this.of_map _ _).unit, hb⟩
  obtain ⟨u, hu⟩ := h
  obtain ⟨a, i, ha⟩ := Bdry.approx_one x
  have key {Λ : Type} [CommRing Λ] [IsLocalRing Λ] [IsNoetherianRing Λ] [PComplete p Λ] {x : E.𝔸 Λ} {a : Iwasawa Λ G}
      (h : x - algebraMap _ _ a * Bdry.inv _ _ ^ i ∈ E.𝕀 Λ) (b : Iwasawa Λ G) :
      x - algebraMap _ _ b ∈ E.𝕀 Λ ↔ E.red Λ a = E.red Λ (E.T Λ ^ i) * E.red Λ b := by
    rw [← map_mul, ← sub_eq_zero, ← map_sub, red_eq_zero]
    refine Bdry.mem_iff_of_approx (i := i) ?_
    rwa [map_sub, sub_mul, map_mul, mul_right_comm, map_pow, Bdry.pow_mul_inv_pow, one_mul, sub_sub_sub_cancel_right]
  have := (E.extends_spec f).mem ha
  rw [map_sub, spec_term] at this
  have e := (key this _).1 hu
  rw [← E.mapCoeff_T f, ← map_pow, red_mapCoeff, red_mapCoeff] at e
  let _ := (ResidueField.map f).toAlgebra
  obtain ⟨l, hl⟩ := Module.Projective.exists_dual_eq_one (ResidueField Λ) (one_ne_zero (α := ResidueField Λ'))
  have hm := mapAdd_mapCoeff_mul (G := G ⧸ E.D₀) (ResidueField.map f) l.toAddMonoidHom l.map_smul
  obtain ⟨b, hb⟩ := E.red_surjective Λ (mapAdd _ l.toAddMonoidHom (E.red Λ' u))
  refine ⟨b, (key ha b).2 ?_⟩
  have := hm (E.red Λ a) (algebraMap (ResidueField Λ') _ 1)
  rw [mapAdd_algebraMap] at this
  rw [hb, ← hm, ← e]
  simpa [hl] using this.symm

theorem map_I (h : Function.Surjective f) : (E.I Λ).map (mapCoeff G f) = E.I Λ' := by
  refine le_antisymm (Ideal.map_le_iff_le_comap.2 (E.extends_spec f).le) (E.I_le (fun a ha => ?_) fun d hd e => ?_)
  · obtain ⟨a, rfl⟩ := h a
    simpa using Ideal.mem_map_of_mem (mapCoeff G f) (E.algebraMap_mem_I (a := a) fun k => ha (k.map f))
  · simpa using Ideal.mem_map_of_mem (mapCoeff G f) (E.of_sub_one_mem_I Λ hd e)

theorem map_𝕀 (h : Function.Surjective f) : (E.𝕀 Λ).map (E.spec f) = E.𝕀 Λ' := by
  refine Eq.trans ?_ (congrArg (Ideal.map (algebraMap _ (E.𝔸 Λ'))) (E.map_I f h))
  rw [𝕀, Bdry.ideal, Ideal.map_map, Ideal.map_map]; congr 1; exact RingHom.ext (E.extends_spec f).eq

theorem spec_surjective (h : Function.Surjective f) : Function.Surjective (E.spec f) := by
  have : IsHausdorff ((E.𝕀 Λ).map (E.spec f)) (E.𝔸 Λ') := by rw [E.map_𝕀 f h]; infer_instance
  refine surjective_of_mk_map_comp_surjective (I := E.𝕀 Λ) _ fun x => ?_
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
  obtain ⟨a, i, ha⟩ := Bdry.approx_one x
  obtain ⟨a, rfl⟩ := mapCoeff_surjective (p := p) h a
  exact ⟨algebraMap _ _ a * Bdry.inv _ _ ^ i, (Ideal.Quotient.eq.2 (by rwa [E.map_𝕀 f h, spec_term])).symm⟩

theorem spec_algebraMap (a : Λ) : E.spec f (algebraMap Λ _ a) = algebraMap Λ' _ (f a) := by
  rw [IsScalarTower.algebraMap_apply Λ (Iwasawa Λ G), (E.extends_spec f).eq, mapCoeff_algebraMap, ← IsScalarTower.algebraMap_apply]

theorem ker_spec_of_surjective (h : Function.Surjective f) : RingHom.ker (E.spec f) = (RingHom.ker f).map (algebraMap Λ _) := by
  refine le_antisymm (fun x hx => ?_) (Ideal.map_le_iff_le_comap.2 fun a ha => by simp [spec_algebraMap, RingHom.mem_ker.1 ha])
  have := CA.isAdicComplete_of_finite (M := E.𝔸 Λ ⧸ (RingHom.ker f).map (algebraMap Λ (E.𝔸 Λ))) (E.𝕀 Λ)
  refine Ideal.Quotient.eq_zero_iff_mem.1 (this.haus _ fun k => ?_)
  rw [SModEq.zero, Ideal.smul_top_eq_map, Submodule.restrictScalars_mem, Ideal.Quotient.algebraMap_eq, Ideal.mem_quotient_iff_mem_sup]
  obtain ⟨a, i, ha⟩ := Bdry.approx x k
  have h1 := (E.extends_spec f).mem_pow ha
  rw [map_sub, RingHom.mem_ker.1 hx, zero_sub, neg_mem_iff, spec_term, Bdry.term_mem_iff, ← E.map_I f h, ← Ideal.map_pow,
    ← Ideal.mem_comap, Ideal.comap_map_of_surjective' _ (mapCoeff_surjective (p := p) h),
    ker_mapCoeff (p := p) _ (Ideal.fg_of_isNoetherianRing _)] at h1
  have h2 := Ideal.mem_map_of_mem (algebraMap _ (E.𝔸 Λ)) h1
  rw [Ideal.map_sup, Ideal.map_pow, Ideal.map_map, ← IsScalarTower.algebraMap_eq] at h2
  exact (Submodule.sub_mem_iff_left _ (Ideal.mul_mem_right _ _ h2)).1 (Ideal.mem_sup_left ha)

variable [IsAdicComplete (maximalIdeal Λ) Λ] (η : G →* Λˣ) (hη : ∀ g, (η g : Λ) - 1 ∈ maximalIdeal Λ)

abbrev twist₀ : Iwasawa Λ G →+* Iwasawa Λ G :=
  (Iwasawa.twist _ (PComplete.mem_maximalIdeal p Λ) η (.of_sub_one_mem (PComplete.mem_maximalIdeal p Λ) hη)).toRingHom

theorem twist₀_sub_mem (a : Iwasawa Λ G) : twist₀ η hη a - a ∈ E.I Λ := by
  have := charP_residueField Λ (Fact.out : p.Prime)
  have e g : residue Λ (η g) = 1 := by simpa [sub_eq_zero] using (residue_eq_zero_iff _).2 (hη g)
  have := ringHom_ext' (p := p) (pIdeal p (ResidueField Λ) G) (F := mapCoeff G (residue Λ))
    (F' := (mapCoeff G (residue Λ)).comp (twist₀ η hη)) natCast_mem_pIdeal
    (fun g => by rw [mapCoeff_of]; exact of_sub_one_mem_adicIdeal _ g) (by simp) (by simp [e])
  rw [← red_eq_zero, map_sub, sub_eq_zero]
  exact congrArg (push _ _) (DFunLike.congr_fun this a).symm

theorem extends_twist : Bdry.Extends (E.twist η hη) (twist₀ η hη) :=
  ⟨E.twist_algebraMap η hη, fun a ha => (Submodule.sub_mem_iff_left _ ha).1 (E.twist₀_sub_mem η hη a)⟩

theorem twist_sub_mem (x : E.𝔸 Λ) : E.twist η hη x - x ∈ E.𝕀 Λ := by
  refine Ideal.Quotient.eq.1 (DFunLike.congr_fun (Bdry.hom_ext ⊥ (F := Ideal.Quotient.mk (E.𝕀 Λ))
    (F' := (Ideal.Quotient.mk (E.𝕀 Λ)).comp (E.twist η hη))
    (fun a ha => Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_map_of_mem _ ha)) fun a => (Ideal.Quotient.eq.2 ?_).symm).symm x)
  rw [(E.extends_twist η hη).eq, ← map_sub]
  exact Ideal.mem_map_of_mem _ (E.twist₀_sub_mem η hη a)

theorem isOver_twist {x : E.𝔸 Λ} (h : x.IsOver) : (E.twist η hη x).IsOver := by
  obtain ⟨c, m, k⟩ := h; exact ((E.extends_twist η hη).exists_over.choose_spec c m x k).isOver

end ArtinSoluble.L.Edge
