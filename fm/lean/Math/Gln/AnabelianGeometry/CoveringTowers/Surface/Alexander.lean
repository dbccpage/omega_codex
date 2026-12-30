import Gln.AnabelianGeometry.CoveringTowers.Surface.AlexanderMap
import Gln.AnabelianGeometry.CoveringTowers.Surface.Layers
import Gln.AnabelianGeometry.CoveringTowers.Surface.Relator

set_option autoImplicit false

noncomputable section

namespace MainClauses.AnabelianReciprocity.Tower

open Function Tower.Profinite

variable {p g k : ℕ} [Fact p.Prime] {G : ProfiniteGrp.{0}}

theorem Surface.exists_crowell {T : Type} [CommGroup T] [TopologicalSpace T] [T2Space T] (hg : 2 ≤ g)
    {π : FreeProP p (Fin g ⊕ Fin g) →ₜ* T} (hπ : Surjective π) (hker : π.toMonoidHom.ker = derived ⊤ 1) :
    ∃ (K : Crowell p T) (c : π.toMonoidHom.ker →ₜ* Multiplicative K.module), K.rank = 2 * g ∧
      Surjective c ∧ (∀ u, c u = 1 ↔ ∃ a : Iwasawa p T, fox π u.1 = a • fox π (relator p g)) ∧
      ∀ v u u', u'.1 = v * u.1 * v⁻¹ → (c u').toAdd = Iwasawa.of p (π v) • (c u).toAdd := by
  have : T2Space (Multiplicative (Fin g ⊕ Fin g → ℤ_[p])) :=
    inferInstanceAs (T2Space (Fin g ⊕ Fin g → ℤ_[p]))
  have hb : IsBasis p fun i => π (FreeProP.gen p i) := by
    refine ⟨(quotientEquiv π hπ _ hker).symm.trans
      (quotientEquiv _ (FreeProP.abelianize_surjective p _) _ (FreeProP.ker_abelianize p _)), fun i => ?_⟩
    beta_reduce
    rw [← quotientEquiv_mk π hπ _ hker, ContinuousMulEquiv.trans_apply,
      ContinuousMulEquiv.symm_apply_apply, quotientEquiv_mk, FreeProP.abelianize_gen]
  have := hb.isFree
  obtain ⟨_, _, _⟩ := IsFree.profinite p T
  obtain ⟨σ⟩ : Nonempty (Fin (2 * g) ≃ Fin g ⊕ Fin g) := Fintype.card_eq.1 (by simp [two_mul])
  have hσ (v : Fin g ⊕ Fin g → Iwasawa p T) :
      ∑ i, v (σ i) * (Iwasawa.of p (π (FreeProP.gen p (σ i))) - 1) = Fox.boundary π v :=
    σ.sum_comp fun i => v i * (Iwasawa.of p (π (FreeProP.gen p i)) - 1)
  have hc (u) (hu : π u = 1) : Fox.boundary π (fox π u) = 0 := by
    rw [boundary_fox, hu, map_one, sub_self]
  let K : Crowell p T :=
    { rank := 2 * g
      four_le := by omega
      basis i := π (FreeProP.gen p (σ i))
      isBasis := hb.reindex σ
      relation := fox π (relator p g) ∘ σ
      sum_relation := (hσ _).trans (hc _ (by rw [map_surfaceRelator, surfaceRelator_eq_one]))
      span_relation := by rw [σ.surjective.range_comp, span_fox_relator hπ] }
  let z (u : π.toMonoidHom.ker) : K.cycles := ⟨fox π u.1 ∘ σ, (hσ _).trans (hc u u.2)⟩
  have hz : Continuous z := (continuous_pi fun i =>
    (continuous_apply (σ i)).comp ((continuous_fox π).comp continuous_subtype_val)).subtype_mk _
  have hmul (u v) : z (u * v) = z u + z v :=
    Subtype.ext (congrArg (· ∘ σ) (fox_mul_of_eq_one π u.2 v.1))
  refine ⟨K, ⟨.mk' (fun u => .ofAdd (K.mkQ (z u))) fun u v => by rw [hmul, map_add, ofAdd_add],
    continuous_ofAdd.comp (K.continuous_mkQ.comp hz)⟩, rfl, fun m => ?_, fun u => ?_, fun v u u' h => ?_⟩
  · obtain ⟨⟨v, hv⟩, hm⟩ := K.mkQ_surjective m.toAdd
    obtain ⟨v, rfl⟩ := σ.injective.surjective_comp_right v
    obtain ⟨u, hu, rfl⟩ := exists_fox_eq hπ ((hσ v).symm.trans hv)
    exact ⟨⟨u, hu⟩, hm⟩
  · exact (K.mkQ_eq_zero_iff (z u)).trans (exists_congr fun a =>
      σ.surjective.injective_comp_right.eq_iff (a := fox π u.1) (b := a • fox π (relator p g)))
  · have : z u' = Iwasawa.of p (π v) • z u :=
      Subtype.ext (congrArg (· ∘ σ) ((congrArg (fox π) h).trans (fox_conj π v u.2)))
    exact (congrArg K.mkQ this).trans (map_smul _ _ _)

theorem SurfaceGroup.exists_isAlexanderMap {E T : Type} [Group E] [TopologicalSpace E]
    [IsTopologicalGroup E] [T2Space E] [CommGroup T] [TopologicalSpace T] [T2Space T]
    {W : Subgroup E} (hg : 2 ≤ g) (θ : SurfaceGroup p g →ₜ* E)
    (hθ : θ.toMonoidHom.range = W) (hker : θ.toMonoidHom.ker ≤ derived ⊤ 2) (τ : W →ₜ* T)
    (hτ : Surjective τ) (hτ' : ∀ w, τ w = 1 ↔ w.1 ∈ derived W 1) :
    ∃ (K : Crowell p T) (q : derived W 1 →ₜ* Multiplicative K.module),
      K.rank = 2 * g ∧ K.IsAlexanderMap τ q := by
  let Θ := θ.comp (presentation p g)
  have hW (w) : w ∈ W ↔ ∃ u, Θ u = w := hθ ▸ (presentation_surjective p g).exists
  have hmap : (derived ⊤ 1).map Θ.toMonoidHom = derived W 1 := by
    rw [map_derived, ← MonoidHom.range_eq_map, show W = Θ.toMonoidHom.range from Subgroup.ext hW]
  have hΘ : Θ.toMonoidHom.ker ≤ consequences (relator p g) ⊔ derived ⊤ 2 := by
    rw [consequences, ← ker_presentation, sup_comm, ← Subgroup.comap_map_eq,
      map_derived_top _ (presentation_surjective p g)]
    exact fun u hu => hker hu
  have hrel : relator p g ∈ derived ⊤ 1 := (FreeProP.ker_abelianize p _).le
    ((map_surfaceRelator _ _).trans (surfaceRelator_eq_one _))
  let Θ' : FreeProP p (Fin g ⊕ Fin g) →ₜ* W :=
    ⟨Θ.toMonoidHom.codRestrict W fun u => (hW _).2 ⟨u, rfl⟩, Θ.continuous.subtype_mk _⟩
  have hΘ' : Surjective Θ' := fun w => ((hW w).1 w.2).imp fun _ h => Subtype.ext h
  let π := τ.comp Θ'
  have hπ : Surjective π := hτ.comp hΘ'
  have hR : π.toMonoidHom.ker = derived ⊤ 1 := by
    rw [← Subgroup.comap_map_eq_self (hΘ.trans (sup_le (consequences_le (isClosed_derived_top 1) hrel)
      (derived_antitone isClosed_univ one_le_two))), hmap]
    exact Subgroup.ext fun u => hτ' _
  obtain ⟨K, c, hK, hc, hone, hconj⟩ := Surface.exists_crowell hg hπ hR
  have := K.isFree
  obtain ⟨_, _, _⟩ := IsFree.profinite p T
  have := compactSpace_of_isClosed (isClosed_ker π)
  rw [← hR] at hmap hrel
  let r : π.toMonoidHom.ker →ₜ* derived W 1 := Profinite.restrict Θ fun u hu => hmap.le ⟨u, hu, rfl⟩
  have hr : Surjective r := fun x =>
    let ⟨u, hu, h⟩ := hmap.ge x.2
    ⟨⟨u, hu⟩, Subtype.ext h⟩
  have hcr (u) : c u = 1 ↔ (r u).1 ∈ derived W 2 := by
    rw [hone, exists_fox_eq_smul_iff_mem_derived hπ hrel (θ := Θ) ?_ (by rwa [hR]), hmap]
    · rfl
    · exact (congrArg θ ((ker_presentation p g).ge (mem_consequences _))).trans (map_one θ)
  obtain ⟨q, hq⟩ : ∃ q : derived W 1 →ₜ* Multiplicative K.module, ∀ u, q (r u) = c u :=
    ⟨_, descend_apply r hr c fun u (hu : r u = 1) => (hcr u).2 (hu ▸ one_mem _)⟩
  refine ⟨K, q, hK, hτ, hτ', hc.forall.2 fun u => ⟨_, hq u⟩, hr.forall.2 fun u => hq u ▸ hcr u,
    hΘ'.forall.2 fun v => hr.forall.2 fun u x h => ?_⟩
  obtain rfl : x = r (MulAut.conjNormal v u) :=
    Subtype.ext (h.trans (by simp : Θ v * Θ u * (Θ v)⁻¹ = Θ (v * u * v⁻¹)))
  rw [hq, hq]
  exact hconj v u _ rfl

theorem Level.exists_isAlexanderMap (X : Level p g k G) (hg : 2 ≤ g) (hk : 2 ≤ k)
    {W : Subgroup X.group} (hW : IsOpenIn W X.kernel) (hle : derived X.kernel (k - 2) ≤ W) {T : Type}
    [CommGroup T] [TopologicalSpace T] [T2Space T] (τ : W →ₜ* T) (hτ : Surjective τ)
    (hτ' : ∀ w, τ w = 1 ↔ w.1 ∈ derived W 1) :
    ∃ (K : Crowell p T) (q : derived W 1 →ₜ* Multiplicative K.module),
      K.rank = (2 * g - 2) * W.relIndex X.kernel + 2 ∧ K.IsAlexanderMap τ q := by
  obtain ⟨θ, hθ, hker⟩ := X.exists_presentation (by omega) hW hle (n := 2) (by omega)
  have := Nat.mul_ne_zero (by omega : g - 1 ≠ 0) (hW.relIndex_ne_zero X.isClosed_kernel)
  obtain ⟨K, q, hK, h⟩ := SurfaceGroup.exists_isAlexanderMap (by omega) θ hθ hker τ hτ hτ'
  exact ⟨K, q, by rw [hK, mul_add_one, ← mul_assoc, Nat.mul_sub_one], h⟩

theorem Level.exists_alexander (X : Level p g k G) (hg : 2 ≤ g) (hk : 2 ≤ k) {W : Subgroup X.group}
    (hW : IsOpenIn W X.kernel) (hle : derived X.kernel (k - 2) ≤ W) :
    ∃ (K : Crowell p (Layer W)) (A : K.Action (Layer.act W))
      (q : derived W 1 →ₜ* Multiplicative K.module),
      K.rank = (2 * g - 2) * W.relIndex X.kernel + 2 ∧ K.IsAlexanderMap (Layer.mk W) q ∧
      (∀ (w : W) v, A.rep ⟨w, Subgroup.le_normalizer w.2⟩ v = Iwasawa.of p (Layer.mk W w) • v) ∧
      ∀ e x x', x'.1 = e.1 * x.1 * e.1⁻¹ → (q x').toAdd = A.rep e (q x).toAdd := by
  obtain ⟨K, q, hK, h⟩ := X.exists_isAlexanderMap hg hk hW hle _ (Layer.mk_surjective W)
    fun _ => Layer.mk_eq_one_iff
  obtain ⟨A, hin, hA⟩ := h.exists_action (.id _) surjective_id (fun _ => .rfl) fun _ => rfl
  exact ⟨K, A, q, hK, h, hin, fun e => hA e e.2⟩

theorem Level.exists_alexander_kernel (X : Level p g k G) (hg : 2 ≤ g) (hk : 2 ≤ k) :
    ∃ (K : Crowell p (Layer X.kernel))
      (A : K.Action fun e : X.group =>
        Layer.conjugate e fun x hx => Subgroup.Normal.conj_mem inferInstance x hx e)
      (q : derived X.kernel 1 →ₜ* Multiplicative K.module),
      K.rank = 2 * g ∧ K.IsAlexanderMap (Layer.mk X.kernel) q ∧
      (∀ (w : X.kernel) v, A.rep w v = Iwasawa.of p (Layer.mk X.kernel w) • v) ∧
      ∀ e x x', x'.1 = e * x.1 * e⁻¹ → (q x').toAdd = A.rep e (q x).toAdd := by
  obtain ⟨K, A, q, hK, h, hin, hA⟩ := X.exists_alexander hg hk (.refl _) (derived_le X.isClosed_kernel _)
  let i : X.group →* Subgroup.normalizer (X.kernel : Set X.group) :=
    (MonoidHom.id _).codRestrict _ fun _ => X.kernel.normalizer_eq_top.ge trivial
  rw [Subgroup.relIndex_self] at hK
  exact ⟨K, ⟨A.rep.comp i, fun e => A.semilinear (i e),
    fun v => (A.continuous v).comp (continuous_id.subtype_mk _)⟩, q, by omega, h, hin, fun e => hA (i e)⟩

theorem Lift.exists_isAlexander {X : Level p g k G} (L : Lift X) (hg : 2 ≤ g) (hk : 1 ≤ k) :
    ∃ S : System X, S.IsAlexander L := by
  let W (U : Cover X) := U.subgroup.comap L.down.hom.toMonoidHom
  let τ (U : Cover X) : W U →ₜ* Layer U.subgroup :=
    (Layer.mk _).comp (Profinite.restrict L.down.hom fun _ h => h)
  have hτ (U : Cover X) : Surjective (τ U) :=
    (Layer.mk_surjective _).comp (L.down.surjective.restrictPreimage (U.subgroup : Set X.group))
  choose K q _ h using fun U : Cover X => L.level.exists_isAlexanderMap hg (by omega)
    (L.down.isOpenIn_comap U.isOpenIn)
    (Subgroup.map_le_iff_le_comap.1 ((L.down.map_derived_kernel _).trans_le U.derived_le)) (τ U) (hτ U)
    fun w => Layer.mk_eq_one_iff.trans (SetLike.ext_iff.1 (L.down.comap_derived_one hk U) w.1)
  choose A hin hA using fun U : Cover X =>
    (h U).exists_action L.down.hom L.down.surjective (fun _ => .rfl) fun _ => rfl
  refine ⟨⟨K, A, hin, fun U U₀ hU => ?_⟩, fun U => ⟨q U, (h U).surjective, (h U).eq_one_iff, hA U⟩⟩
  obtain ⟨f, hf⟩ := (h U).exists_transition (h U₀) ((Cover.isOpenIn_of_le hU).comap _)
    (U₀.isClosed.preimage L.down.hom.continuous) (Layer.inclusion hU) fun _ => rfl
  refine ⟨f, L.down.surjective.forall.2 fun y hy hy₀ v => ?_⟩
  obtain ⟨x, rfl⟩ := (h U).exists_toAdd_eq v
  have hle : derived (W U) 1 ≤ derived (W U₀) 1 := derived_mono (Subgroup.comap_mono hU) 1
  have hx := conj_mem_derived (fun w => ((L.down.mem_normalizer_comap U).2 hy w).1) x.2
  rw [← hA U y hy x ⟨_, hx⟩ rfl, ← hf x ⟨_, hle x.2⟩ rfl, ← hf ⟨_, hx⟩ ⟨_, hle hx⟩ rfl]
  exact hA U₀ y hy₀ _ _ rfl

end MainClauses.AnabelianReciprocity.Tower
