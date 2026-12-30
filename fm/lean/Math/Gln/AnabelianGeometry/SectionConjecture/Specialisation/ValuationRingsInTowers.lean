import Gln.AnabelianGeometry.SectionConjecture.Statement.ConstantReduction

set_option autoImplicit false

noncomputable section
namespace SectionsAndComplements.FunctionField₂.ValuationRingExtensionInTowers

theorem exists_comap {F L : Type} [Field F] [Field L] (i : F →+* L) (v : ValuationSubring F) :
    ∃ w : ValuationSubring L, w.comap i = v := by
  obtain ⟨A, h, hl⟩ := IsLocalRing.exists_factor_valuationRing (i.comp v.subtype)
  refine ⟨A, le_antisymm (fun x hx => ?_) fun x hx => h ⟨x, hx⟩⟩
  rcases v.mem_or_inv_mem x with h1 | h1
  · exact h1
  by_cases h0 : x = 0
  · exact h0 ▸ v.zero_mem
  have hu : IsUnit (((i.comp v.subtype).codRestrict A.toSubring h) ⟨x⁻¹, h1⟩) :=
    IsUnit.of_mul_eq_one ⟨i x, hx⟩ (Subtype.ext (by simp [h0]))
  obtain ⟨b, hb⟩ := (hl.1 _ hu).exists_right_inv
  have hb' : x⁻¹ * b.1 = 1 := congrArg Subtype.val hb
  have : x = b.1 := by field_simp at hb'; exact hb'.symm
  exact this ▸ b.2

theorem mem_nonunits_comap {F L : Type} [Field F] [Field L] (i : F →+* L) (w : ValuationSubring L) (x : F) :
    x ∈ (w.comap i).nonunits ↔ i x ∈ w.nonunits := by
  simp [ValuationSubring.mem_nonunits_iff_or]

theorem sends_unique {L L' : Type} [Field L] [Field L'] {T : Red L L'} {x : L} {y z : L'} (h : T.Sends x y) (h' : T.Sends x z) :
    y = z := h.2.symm.trans h'.2

theorem exists_sends {L L' : Type} [Field L] [Field L'] {T : Red L L'} (h : Function.Surjective T.r) (y : L') :
    ∃ x, T.Sends x y := by
  obtain ⟨x, hx⟩ := h y
  exact ⟨x.1, x.2, hx⟩

theorem exists_over {M M' L L' : Type} [Field M] [Field M'] [Field L] [Field L'] (S : Red M M') (T : Red L L') (i : M →+* L)
    (hS : Function.Surjective S.r) (h : T.W.comap i = S.W) : ∃ j : M' →+* L', T.Over S i j := by
  have hm : ∀ x : S.W, i x ∈ T.W := fun x => (h.ge x.2 :)
  let g : S.W →+* L' := T.r.comp ((i.comp S.W.subtype).codRestrict T.W hm)
  have hg : RingHom.ker S.r ≤ RingHom.ker g := fun x hx => by
    have h1 := (S.ker x).1 hx
    have h2 : x.1 ∈ (T.W.comap i).nonunits := by rw [h]; exact h1
    exact (T.ker ⟨i x, hm x⟩).2 ((mem_nonunits_comap _ _ _).1 h2)
  refine ⟨S.r.liftOfSurjective hS ⟨g, hg⟩, h, ?_⟩
  rintro a b ⟨ha, rfl⟩
  exact ⟨hm ⟨a, ha⟩, (S.r.liftOfSurjective_comp_apply hS ⟨g, hg⟩ ⟨a, ha⟩).symm⟩

def resRed {L : Type} [Field L] (W : ValuationSubring L) : Red L (IsLocalRing.ResidueField W) where
  W := W
  r := IsLocalRing.residue W
  ker x := by rw [IsLocalRing.residue_eq_zero_iff, ValuationSubring.coe_mem_nonunits_iff]

theorem exists_act {F F' L L' : Type} [Field F] [Field F'] [Field L] [Field L'] [Algebra F L] [Algebra F' L']
    (R : Red F F') (T : Red L L') (hR : Function.Surjective R.r) (hT : Function.Surjective T.r)
    (hab : T.Over R (algebraMap F L) (algebraMap F' L'))
    (hu : ∀ W : ValuationSubring L, W.comap (algebraMap F L) = R.W → W = T.W) :
    ∃ e : (L ≃ₐ[F] L) →* (L' ≃ₐ[F'] L'), ∀ σ x y, T.Sends x y → T.Sends (σ x) (e σ y) := by
  have h1 : ∀ σ : L ≃ₐ[F] L, ∃ j : L' →+* L', T.Over T (σ : L →+* L) j := fun σ =>
    exists_over T T _ hT (hu _ (by
      rw [← hab.1]; ext a; simp))
  choose j hj using h1
  have hj' : ∀ (σ : L ≃ₐ[F] L) x y, T.Sends x y → T.Sends (σ x) (j σ y) := fun σ => (hj σ).2
  have hone : ∀ y, j 1 y = y := fun y => by
    obtain ⟨x, hx⟩ := exists_sends hT y
    exact sends_unique (hj' 1 x y hx) hx
  have hmul : ∀ σ τ y, j (σ * τ) y = j σ (j τ y) := fun σ τ y => by
    obtain ⟨x, hx⟩ := exists_sends hT y
    exact sends_unique (hj' (σ * τ) x y hx) (hj' σ _ _ (hj' τ x y hx))
  have hcom : ∀ σ b, j σ (algebraMap F' L' b) = algebraMap F' L' b := fun σ b => by
    obtain ⟨a, ha⟩ := exists_sends hR b
    have h2 := hj' σ _ _ (hab.2 a b ha)
    rw [σ.commutes] at h2
    exact sends_unique h2 (hab.2 a b ha)
  let e₀ : (L ≃ₐ[F] L) → (L' ≃ₐ[F'] L') := fun σ =>
    { toFun := j σ
      invFun := j σ⁻¹
      left_inv := fun y => by rw [← hmul, inv_mul_cancel, hone]
      right_inv := fun y => by rw [← hmul, mul_inv_cancel, hone]
      map_mul' := map_mul _
      map_add' := map_add _
      commutes' := hcom σ }
  exact ⟨MonoidHom.mk' e₀ fun σ τ => AlgEquiv.ext fun y => hmul σ τ y, hj'⟩

def Conj : Prop := ∀ (F L : Type) [Field F] [Field L] [Algebra F L] [Normal F L] (w w' : ValuationSubring L),
  w.comap (algebraMap F L) = w'.comap (algebraMap F L) → ∃ σ : L ≃ₐ[F] L, ∀ x, σ x ∈ w' ↔ x ∈ w

theorem mem_stab {F L : Type} [Field F] [Field L] [Algebra F L] {w : ValuationSubring L} {σ : L ≃ₐ[F] L} :
    σ ∈ stab F w ↔ ∀ x, σ x ∈ w ↔ x ∈ w := Iff.rfl

section tower
variable {F M L : Type} [Field F] [Field M] [Field L] [Algebra F M] [Algebra M L] [Algebra F L] [IsScalarTower F M L] [Normal F M]

theorem res_apply (σ : L ≃ₐ[F] L) (x : M) : algebraMap M L (AlgEquiv.restrictNormalHom M σ x) = σ (algebraMap M L x) :=
  σ.restrictNormal_commutes M x

theorem comap_tower (w : ValuationSubring L) : (w.comap (algebraMap M L)).comap (algebraMap F M) = w.comap (algebraMap F L) := by
  rw [ValuationSubring.comap_comap, ← IsScalarTower.algebraMap_eq]

theorem res_mem_stab {w : ValuationSubring L} {σ : L ≃ₐ[F] L} (h : σ ∈ stab F w) :
    AlgEquiv.restrictNormalHom M σ ∈ stab F (w.comap (algebraMap M L)) := fun x => by
  rw [ValuationSubring.mem_comap, ValuationSubring.mem_comap, res_apply]
  exact h _

theorem map_stab (hc : Conj) [Normal F L] (w : ValuationSubring L) :
    (stab F w).map (AlgEquiv.restrictNormalHom M) = stab F (w.comap (algebraMap M L)) := by
  refine le_antisymm (by rintro _ ⟨σ, h, rfl⟩; exact res_mem_stab h) fun τ hτ => ?_
  obtain ⟨σ, rfl⟩ := AlgEquiv.restrictNormalHom_surjective L τ
  have := Normal.tower_top_of_normal F M L
  obtain ⟨u, hu⟩ := hc M L w (w.comap (σ : L →+* L)) (by
    ext x
    have := hτ x
    rw [ValuationSubring.mem_comap, res_apply] at this
    exact this.symm)
  refine ⟨σ * u.restrictScalars F, fun x => hu x, AlgEquiv.ext fun x => (algebraMap M L).injective ?_⟩
  rw [res_apply, res_apply]
  exact congrArg σ (u.commutes x)

theorem unramifiedOff_tower (hc : Conj) [Normal F L] {k : Type} [Field k] [Algebra k F] {η : Set (ValuationSubring F)}
    (h : UnramifiedOff k L η) : UnramifiedOff k M η := fun w h1 h2 => by
  obtain ⟨v, rfl⟩ := exists_comap (algebraMap M L) w
  rw [comap_tower] at h1 h2
  rw [← map_stab hc, h v h1 h2, Subgroup.map_bot]
end tower

theorem mem_stab_comap {F L : Type} [Field F] [Field L] [Algebra F L] (w : ValuationSubring L) (g σ : L ≃ₐ[F] L) :
    σ ∈ stab F (w.comap (g : L →+* L)) ↔ g * σ * g⁻¹ ∈ stab F w := by
  refine ⟨fun h x => ?_, fun h x => ?_⟩
  · simpa using h (g⁻¹ x)
  · simpa using h (g x)

theorem comap_equiv {F L : Type} [Field F] [Field L] [Algebra F L] (w : ValuationSubring L) (g : L ≃ₐ[F] L) :
    (w.comap (g : L →+* L)).comap (algebraMap F L) = w.comap (algebraMap F L) := by
  ext a; simp

theorem compact_all {G ι : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [Nonempty ι]
    (U : ι → Subgroup G) (hU : ∀ i, IsOpen (U i : Set G)) (C : ι → G → Prop) (hinv : ∀ i g, ∀ u ∈ U i, C i g → C i (g * u))
    (hdir : ∀ i j, ∃ l, ∀ g, C l g → C i g ∧ C j g) (hne : ∀ i, ∃ g, C i g) : ∃ g, ∀ i, C i g := by
  have hcl : ∀ i, IsClosed {g | C i g} := fun i => by
    rw [← isOpen_compl_iff, isOpen_iff_forall_mem_open]
    intro g hg
    refine ⟨(fun a => a⁻¹ * g) ⁻¹' (U i), fun a ha hC => hg ?_, (hU i).preimage (by fun_prop), by simp⟩
    simpa using hinv i a _ ha hC
  obtain ⟨g, hg⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed (fun i => {g | C i g})
    (fun i j => (hdir i j).imp fun l hl => ⟨fun g h => (hl g h).1, fun g h => (hl g h).2⟩) hne (fun i => (hcl i).isCompact) hcl
  exact ⟨g, Set.mem_iInter.1 hg⟩

theorem conj_sup {G : Type} [Group G] (B : G → Subgroup G) (B₀ : Subgroup G) (hB : ∀ g σ, σ ∈ B g ↔ g * σ * g⁻¹ ∈ B₀)
    (U : Subgroup G) (g u : G) (hu : u ∈ U) : B (g * u) ⊔ U = B g ⊔ U := by
  have key : ∀ g u, u ∈ U → B (g * u) ⊔ U ≤ B g ⊔ U := fun g u hu => by
    refine sup_le (fun σ hσ => ?_) le_sup_right
    have h1 : u * σ * u⁻¹ ∈ B g := (hB _ _).2 (by simpa [mul_assoc] using (hB _ _).1 hσ)
    have h2 : σ = u⁻¹ * (u * σ * u⁻¹) * u := by group
    rw [h2]
    exact mul_mem (mul_mem (Subgroup.mem_sup_right (inv_mem hu)) (Subgroup.mem_sup_left h1)) (Subgroup.mem_sup_right hu)
  refine le_antisymm (key g u hu) ?_
  simpa using key (g * u) u⁻¹ (inv_mem hu)

theorem mem_stab_of_sup {G ι F L : Type} [Group G] [Field F] [Field L] [Algebra F L] (φ : G →* (L ≃ₐ[F] L)) (w : ValuationSubring L)
    (U : ι → Subgroup G) (hn : ∀ i, (U i).Normal) (hU : ∀ y, ∃ i, ∀ u ∈ U i, φ u y = y) {σ : G}
    (h : ∀ i, σ ∈ (stab F w).comap φ ⊔ U i) : σ ∈ (stab F w).comap φ := fun y => by
  obtain ⟨i, hi⟩ := hU y
  have := hn i
  obtain ⟨a, ha, u, hu, rfl⟩ := Subgroup.mem_sup_of_normal_right.1 (h i)
  rw [map_mul, AlgEquiv.mul_apply, hi u hu]
  exact ha y

end SectionsAndComplements.FunctionField₂.ValuationRingExtensionInTowers
