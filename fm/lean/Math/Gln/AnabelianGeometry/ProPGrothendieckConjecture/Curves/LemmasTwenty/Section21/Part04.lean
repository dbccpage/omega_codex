import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwenty.Part09
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CuspidalExtensions.Assembly.AddedCuspUniqueness
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CuspidalExtensions.Assembly.FiniteOrderExponent

noncomputable section
namespace ProPGrothendieck.CurveTowers.T.U
open Filter Multiplicative
variable {p : ℕ} [hp : Fact p.Prime] {Q : Type} [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q] [CompactSpace Q] [TotallyDisconnectedSpace Q] {r : ℕ} (S : CuspidalExtension.ProPSurfaceGroup p 1 (r + 1) Q)
omit [TopologicalSpace Q] [IsTopologicalGroup Q] [CompactSpace Q] [TotallyDisconnectedSpace Q] in
theorem conj_image_conj_image (u v : Q) (H : Set Q) : MulAut.conj u '' (MulAut.conj v '' H) = MulAut.conj (u * v) '' H := by rw [Set.image_image, map_mul]; rfl
omit [IsTopologicalGroup Q] [CompactSpace Q] [TotallyDisconnectedSpace Q] in
theorem conj_mem_sUnion_genusOneCuspSets {x : Q} (m : x ∈ ⋃₀ GenusOneCuspSets S) (g : Q) : g * x * g⁻¹ ∈ ⋃₀ GenusOneCuspSets S := by
  obtain ⟨_, ⟨i, q, rfl⟩, m⟩ := m
  exact ⟨_, ⟨i, g * q, rfl⟩, conj_image_conj_image g q _ ▸ ⟨x, m, rfl⟩⟩
theorem eq_one_of_commute_genusOneCuspSets {w : Q} (h : ∀ x ∈ ⋃₀ GenusOneCuspSets S, Commute x w) : w = 1 := by_contra fun n => by
  have : MeasureValuedCocycles.Pf Q := {}
  obtain ⟨c1, -, c2⟩ := CuspidalExtension.unitriangular_CU_holds p 1 (r + 1) Q S (by omega)
  obtain ⟨x, -, x1, x2⟩ := CuspidalExtension.finiteOrderExponent_CZ_holds p 1 (r + 1) Q S w (by omega) n
  have m : ∀ t, S.c 0 t ∈ ⋃₀ GenusOneCuspSets S := fun t => ⟨_, ⟨0, 1, rfl⟩, _, ⟨t, rfl⟩, by simp⟩
  refine n (c1.le (Subgroup.mem_center_iff.2 fun g => ?_))
  obtain ⟨s, e⟩ := (x1 _).1 (h _ (m (ofAdd 1)))
  by_cases o : s = 1
  · obtain ⟨t, rfl⟩ := (c2 0).2.1 g (by simp [e, o])
    exact h _ (m t)
  obtain ⟨t, f⟩ := (x1 _).1 (h _ (conj_mem_sUnion_genusOneCuspSets S (m (ofAdd 1)) g))
  exact (x1 g).2 (x2 g s t o (e ▸ f))
theorem exists_conj_mod_openNormal_on_genusOneCuspSets (fb : DeepUnramifiedLayerBases) (br : BoundedLengthWords) (p2 : p ≠ 2) (e : Multiplicative ℤ_[p] →* Q) (he : Set.range e ∈ GenusOneCuspSets S) (k : MulAut Q)
    (h : ∀ 𝓨 ⊆ GenusOneCuspSets S, 𝓨.Finite → ∃ᶠ a in atTop, ∃ U N, IsCuspModifiedLevel (insert {1} (GenusOneCuspSets S)) 𝓨 (Set.range e) (p ^ a) U N ∧ IsConjugationModulo k (Set.range e) U N) (O : OpenNormalSubgroup Q) :
    ∃ t, ∀ x ∈ ⋃₀ GenusOneCuspSets S, (k x)⁻¹ * (e t * x * (e t)⁻¹) ∈ O := by
  classical
  obtain ⟨b, hb⟩ := S.pro O.toOpenSubgroup
  have := O.isNormal'
  obtain ⟨β, hβ⟩ : ∃ β : ZMod (p ^ b), ∀ 𝓨 ⊆ GenusOneCuspSets S, 𝓨.Finite → ∃ a ≥ b, ∃ U N t, IsCuspModifiedLevel (insert {1} (GenusOneCuspSets S)) 𝓨 (Set.range e) (p ^ a) U N ∧ PadicInt.toZModPow b t = β ∧
      ∀ x ∈ U, (k x)⁻¹ * (e (ofAdd t) * x * (e (ofAdd t))⁻¹) ∈ N := by_contra fun n => by
    choose 𝓨 y using fun β => not_forall.1 (not_exists.1 n β)
    simp only [Classical.not_imp] at y
    obtain ⟨a, ⟨U, N, ⟨𝓕, 𝓜, m1, m2, m3, m4, m5⟩, _, ⟨t, rfl⟩, o⟩, ab⟩ := ((h (⋃ β, 𝓨 β) (Set.iUnion_subset fun β => (y β).1) (Set.finite_iUnion fun β => (y β).2.1)).and_eventually (eventually_ge_atTop b)).exists
    exact (y _).2.2 ⟨a, ab, U, N, t.toAdd, ⟨𝓕, 𝓜, m1, m2, m3, m4.mono_left (Set.subset_iUnion 𝓨 _), m5⟩, rfl, o⟩
  let H : Fin (r + 1) × Q → Set Q := fun w => MulAut.conj w.2 '' Set.range (S.c w.1)
  choose a ab U N t m ht o using fun τ : Fin (p ^ b) → Fin (r + 1) × Q => hβ (Set.range (H ∘ τ)) (Set.range_subset_iff.2 fun i => ⟨_, _, rfl⟩) (Set.finite_range _)
  obtain ⟨T, hT⟩ := isCompact_univ.elim_finite_subcover (fun τ : Fin (p ^ b) → Fin (r + 1) × Q => ⋂ i, (fun σ : Fin (p ^ b) → Fin (r + 1) × Q => ((σ i).1, (τ i).2 * (σ i).2⁻¹)) ⁻¹' ({(τ i).1} ×ˢ (U τ : Set Q)))
    (fun τ => isOpen_iInter_of_finite fun i => ((isOpen_discrete _).prod (U τ).isOpen).preimage (by fun_prop)) fun τ _ => Set.mem_iUnion.2 ⟨τ, Set.mem_iInter.2 fun i => ⟨rfl, by simp⟩⟩
  have cU : ∀ τ, ⋃₀ GenusOneCuspSets S ⊆ U τ := fun τ => (Set.sUnion_subset_sUnion (Set.subset_insert _ _)).trans (m τ).choose_spec.choose_spec.1
  obtain ⟨V, v1, v2, n, x, B, fe, x0, x1, b1, b2⟩ := fb p Q r S p2 _ he (T.inf U) O.toOpenSubgroup fun z c => Finset.inf_induction (p := fun W : OpenSubgroup Q => z ∈ W) trivial (fun _ i _ j => ⟨i, j⟩) fun τ _ => cU τ c
  obtain ⟨t₀, h₀⟩ : ∃ t₀, PadicInt.toZModPow b t₀ = β := ⟨_, ht fun _ => (0, 1)⟩
  refine ⟨ofAdd t₀, fun z c => ?_⟩
  have key : ∀ s : Finset (Fin n), s.card ≤ p ^ b → ∃ s' ⊇ s, (k z)⁻¹ * (e (ofAdd t₀) * z * (e (ofAdd t₀))⁻¹) ∈
      (Subgroup.normalClosure ({z | ∃ m ∉ s', z = x (Fin.succ (Fin.succ m))} ∪ Set.range (· ^ p ^ b))).topologicalClosure.map V.toSubgroup.subtype := fun s l => by
    choose i q w using fun m => (b1 m).1
    obtain ⟨f⟩ : Nonempty (s ↪ Fin (p ^ b)) := Function.Embedding.nonempty_of_card_le (by simpa using l)
    obtain ⟨τ, mτ, g⟩ := Set.mem_iUnion₂.1 (hT (Set.mem_univ (Function.extend f (fun m => (i m, q m)) fun _ => (0, 1))))
    obtain ⟨𝓕, 𝓜, m1, m2, m3, m4, m5, -, m6⟩ := m τ
    have vU : V ≤ U τ := v1.trans (Finset.inf_le mτ)
    refine ⟨Finset.univ.filter (B · ∉ 𝓕), fun j c => Finset.mem_filter.2 ⟨Finset.mem_univ _, fun d => ?_⟩, ?_⟩
    · obtain ⟨g1, g2⟩ := Set.mem_iInter.1 g (f ⟨j, c⟩)
      simp only [f.injective.extend_apply] at g1 g2
      have := (m3 _ g2 _).1 d
      rw [w, conj_image_conj_image, inv_mul_cancel_right, show i j = _ from g1] at this
      exact m4.notMem_of_mem_left ⟨_, rfl⟩ this
    generalize hA : ({z | ∃ m ∉ Finset.univ.filter (B · ∉ 𝓕), z = x (Fin.succ (Fin.succ m))} ∪ Set.range (· ^ p ^ b) : Set V.toSubgroup) = A
    have nm := Subgroup.is_normal_topologicalClosure (Subgroup.normalClosure A)
    have cl : IsClosed (((Subgroup.normalClosure A).topologicalClosure.map V.toSubgroup.subtype : Subgroup Q) : Set Q) := V.isClosed.isClosedMap_subtype_val _ (Subgroup.isClosed_topologicalClosure (G := V.toSubgroup) _)
    have r1 : ∀ y ∈ A, y.1 ∈ (Subgroup.normalClosure A).topologicalClosure.map V.toSubgroup.subtype := fun y c => ⟨y, Subgroup.le_topologicalClosure _ (Subgroup.subset_normalClosure c), rfl⟩
    have r2 : ∀ u ∈ V, ∀ y ∈ (Subgroup.normalClosure A).topologicalClosure.map V.toSubgroup.subtype, u * y * u⁻¹ ∈ (Subgroup.normalClosure A).topologicalClosure.map V.toSubgroup.subtype :=
      fun u c _ ⟨y, d, g⟩ => g ▸ ⟨_, nm.conj_mem y d ⟨u, c⟩, rfl⟩
    generalize (Subgroup.normalClosure A).topologicalClosure.map V.toSubgroup.subtype = R at cl r1 r2
    have r3 : ∀ y ∈ V, y ^ p ^ b ∈ R := fun y c => r1 (⟨y, c⟩ ^ p ^ b) (hA ▸ .inr ⟨_, rfl⟩)
    have iv : ∀ u ∈ V, ∀ G, MulAut.conj u '' G ∈ 𝓕 → G ∈ 𝓕 := fun u c G d => by
      have := (m3 _ (vU (inv_mem c)) _).1 d
      rw [conj_image_conj_image, inv_mul_cancel, map_one] at this
      exact Set.image_id G ▸ this
    have le : N τ ≤ R := m6 ▸ Subgroup.topologicalClosure_minimal _ ((Subgroup.closure_le _).2 (by
      rintro y (⟨G, d, c⟩ | ⟨y, ⟨G, d, c⟩, rfl⟩)
      · obtain rfl | g := m2 (.inl d)
        · exact c ▸ R.one_mem
        obtain ⟨u, mu, rfl | ⟨j, rfl⟩⟩ := b2 G g
        · exact (m5 (iv u mu _ d)).elim
        obtain ⟨y, c, rfl⟩ := c
        exact r2 u mu y (cl.closure_subset_iff.2 (Subgroup.zpowers_le.2 (r1 _ (hA ▸ .inl ⟨j, by simpa using iv u mu _ d, rfl⟩))) ((b1 j).2 ▸ c))
      have : y ∈ V := (m2 (.inr d)).elim (fun g => (g.le c : y = 1) ▸ one_mem V) fun g => v2 ⟨G, g, c⟩
      show y ^ p ^ a τ ∈ R
      rw [← Nat.sub_add_cancel (ab τ), pow_add, pow_mul]
      exact r3 _ (pow_mem this _))) cl
    have : t₀ - t τ ∈ RingHom.ker (PadicInt.toZModPow b) := by rw [RingHom.mem_ker, map_sub, h₀, ht, sub_self]
    rw [PadicInt.ker_toZModPow, Ideal.mem_span_singleton] at this
    obtain ⟨u, g⟩ := this
    have eV : ∀ t, e t ∈ V := fun t => v2 ⟨_, he, t, rfl⟩
    have d := r3 _ (eV (ofAdd u))
    rw [show e (ofAdd t₀) = e (ofAdd (t τ)) * e (ofAdd u) ^ p ^ b by rw [← map_pow, ← map_mul, ← ofAdd_nsmul, ← ofAdd_add, nsmul_eq_mul, Nat.cast_pow, ← g, add_sub_cancel]]
    convert mul_mem (le (o τ z (cU τ c))) (r2 _ (eV (ofAdd (t τ))) _ (mul_mem (r2 _ (inv_mem (v2 c)) _ d) (inv_mem d))) using 1
    group
  obtain ⟨-, -, y, -, hy⟩ := key ∅ (by simp)
  have cd : Nat.card (Q ⧸ O.toSubgroup) = p ^ b := hb
  have := isCompact_iff_compactSpace.1 V.isClosed.isCompact
  have : CompactSpace V.toSubgroup := this
  have : DiscreteTopology (Q ⧸ O.toSubgroup) := QuotientGroup.discreteTopology O.isOpen'
  have := O.toSubgroup.quotient_finite_of_isOpen O.isOpen'
  rw [← hy]
  refine (QuotientGroup.eq_one_iff _).1 (br p V.toSubgroup n x p2 fe (Q ⧸ O.toSubgroup) ((QuotientGroup.mk' O.toSubgroup).comp V.toSubgroup.subtype) y (IsPGroup.of_card cd)
    ((IsLocallyConstant.iff_continuous _).2 (QuotientGroup.continuous_mk.comp continuous_subtype_val)) ((QuotientGroup.eq_one_iff _).2 x0) ((QuotientGroup.eq_one_iff _).2 x1) fun s l => ?_)
  obtain ⟨s', i, y', j, g⟩ := key s (cd ▸ l)
  obtain rfl : y' = y := Subtype.ext (g.trans hy.symm)
  exact ⟨s', i, b, cd.le, j⟩
theorem genusOneSurfaceGroupLemma_of (fb : DeepUnramifiedLayerBases) (br : BoundedLengthWords) : GenusOneSurfaceGroupLemma := by
  rintro p _ Q _ _ _ _ _ r S p2 _ ⟨i, q, rfl⟩ k h
  let e := (MulAut.conj q).toMonoidHom.comp (S.c i).toMonoidHom
  have ec : Continuous e := (continuous_const.mul (S.c i).continuous).mul continuous_const
  have he : Set.range e = MulAut.conj q '' Set.range (S.c i) := Set.range_comp (MulAut.conj q) (S.c i)
  let Z : OpenNormalSubgroup Q → Set (Multiplicative ℤ_[p]) := fun O => ⋂ x ∈ ⋃₀ GenusOneCuspSets S, (fun t => (k x)⁻¹ * (e t * x * (e t)⁻¹)) ⁻¹' (O.toOpenSubgroup : Set Q)
  have cl : ∀ O, IsClosed (Z O) := fun O => isClosed_biInter fun x _ => O.toOpenSubgroup.isClosed.preimage (by fun_prop)
  have mo : ∀ {N N'}, N ≤ N' → Z N ⊆ Z N' := fun l => Set.iInter₂_mono fun d _ => Set.preimage_mono l
  have : Nonempty (OpenNormalSubgroup Q) := (ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one (G := Q) isOpen_univ trivial).nonempty
  obtain ⟨t, ht⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed Z (fun N N' => ⟨N ⊓ N', mo inf_le_left, mo inf_le_right⟩)
    (fun O => (exists_conj_mod_openNormal_on_genusOneCuspSets S fb br p2 e ⟨i, q, he⟩ k (he ▸ h) O).imp fun t a => Set.mem_iInter₂.2 a) (fun N => (cl N).isCompact) cl
  have a : ∀ x ∈ ⋃₀ GenusOneCuspSets S, k x = e t * x * (e t)⁻¹ := fun x m => inv_mul_eq_one.1 (by_contra fun n => by
    obtain ⟨N, hN⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one (isOpen_compl_singleton (x := (k x)⁻¹ * (e t * x * (e t)⁻¹))) fun z => n (Eq.symm z)
    exact hN (Set.mem_iInter₂.1 (Set.mem_iInter.1 ht N) x m) rfl)
  refine ⟨e t, fun y => ?_⟩
  have := eq_one_of_commute_genusOneCuspSets S (w := (e t * y)⁻¹ * k y * e t) fun x m => by
    have := a _ (conj_mem_sUnion_genusOneCuspSets S m y)
    rw [map_mul, map_mul, map_inv, a x m] at this
    exact Eq.trans (by group) ((congrArg (fun z => (e t * y)⁻¹ * z * k y * e t) this.symm).trans (by group))
  exact Eq.trans (by group) ((congrArg (fun z => e t * y * z * (e t)⁻¹) this).trans (by group))
end ProPGrothendieck.CurveTowers.T.U
