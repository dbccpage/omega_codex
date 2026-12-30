import Gln.AnabelianGeometry.GrothendieckTeichmuller.EllipticCurves.Uniformization.Cut
import Gln.AnabelianGeometry.GrothendieckTeichmuller.FundamentalGroups.GrothendieckTeichmuller.Lemmas
import Gln.AnabelianGeometry.GrothendieckTeichmuller.ModuliSpaces.ModularCovering.CoveringPart05
noncomputable section
open Classical Matrix UpperHalfPlane MatrixGroups Filter Topology
namespace PadicSections.GrothendieckTeichmullerTheory.R

private lemma false_of_two_mul_int_eq_one_or_neg_one (m : ℤ) (h : (2 * m : ℝ) = 1 ∨ (2 * m : ℝ) = -1) : False := by
  rcases h with h | h
  · have : (2 * m : ℤ) = 1 := by exact_mod_cast h
    omega
  · have : (2 * m : ℤ) = -1 := by exact_mod_cast h
    omega

private lemma not_pole_ep₂ (k : Fin 3) : ¬ Pole (ep k) := by
  intro h
  fin_cases k
  · obtain ⟨m, hm⟩ := h 1
    exact false_of_two_mul_int_eq_one_or_neg_one m (by simp [ep] at hm; first | (left; linarith) | (right; linarith))
  · obtain ⟨m, hm⟩ := h 0
    exact false_of_two_mul_int_eq_one_or_neg_one m (by simp [ep] at hm; first | (left; linarith) | (right; linarith))
  · obtain ⟨m, hm⟩ := h 0
    exact false_of_two_mul_int_eq_one_or_neg_one m (by simp [ep] at hm; first | (left; linarith) | (right; linarith))

private lemma exists_lat_two_sub_ep_of_not_pole (v : V) (h1 : Lat 1 v) (hp : ¬ Pole v) : ∃ k, Lat 2 (v - ep k) := by
  obtain ⟨a, ha⟩ := h1 0
  obtain ⟨b, hb⟩ := h1 1
  push_cast at ha hb
  rw [one_mul] at ha hb
  rcases Int.even_or_odd' a with ⟨a', ha' | ha'⟩ <;>
    rcases Int.even_or_odd' b with ⟨b', hb' | hb'⟩ <;> subst ha' hb'
  · refine ⟨0, fun c => ?_⟩
    fin_cases c
    · exact ⟨a', by simp [ep, ha]⟩
    · exact ⟨b', by simp [ep, hb]⟩
  · exact absurd (fun c => by
      fin_cases c
      · exact ⟨a', by simp [ha]⟩
      · exact ⟨b', by simp [hb]⟩) hp
  · refine ⟨1, fun c => ?_⟩
    fin_cases c
    · exact ⟨a', by simp [ep, ha]⟩
    · exact ⟨b', by simp [ep, hb]⟩
  · refine ⟨2, fun c => ?_⟩
    fin_cases c
    · exact ⟨a', by simp [ep, ha]⟩
    · exact ⟨b', by simp [ep, hb]⟩


private theorem isCoveringMap_and_finite_fibers_of_quotient {E B ι : Type} [TopologicalSpace E] [TopologicalSpace B] [Finite ι] (s : Setoid E)
    (g : C(Quotient s, B)) (ho : IsOpenMap fun a => g (Quotient.mk s a))
    (hs : Function.Surjective fun a => g (Quotient.mk s a))
    (hl : ∀ x, ∃ U ∈ 𝓝 x, Set.InjOn (fun a => g (Quotient.mk s a)) U)
    (hq : ∀ a b, s a b → ∃ φ : E → E, Continuous φ ∧ φ a = b ∧ ∀ z, s z (φ z))
    (hc : IsClosed {p : E × E | s p.1 p.2}) (d : ι → E → E) (dc : ∀ i, Continuous (d i))
    (df : ∀ i a, g (Quotient.mk s (d i a)) = g (Quotient.mk s a))
    (dt : ∀ a b, g (Quotient.mk s a) = g (Quotient.mk s b) → ∃ i, s (d i a) b) :
    IsCoveringMap g ∧ ∀ x, (g ⁻¹' {x}).Finite := by
  have qc : Continuous (Quotient.mk s) := continuous_quotient_mk'
  have qo : IsOpenMap (Quotient.mk s) := by
    intro U hU
    refine (isQuotientMap_quotient_mk' (s := s)).isOpen_preimage.1 (isOpen_iff_mem_nhds.2 ?_)
    rintro a ⟨b, hb, e⟩
    obtain ⟨φ, h1, rfl, h3⟩ := hq a b (Quotient.exact e.symm)
    filter_upwards [h1.continuousAt (hU.mem_nhds hb)] with z hz
    exact ⟨φ z, hz, (Quotient.sound (h3 z)).symm⟩
  have t2 : T2Space (Quotient s) := by
    rw [t2Space_iff_of_isOpenQuotientMap ⟨Quotient.mk_surjective, qc, qo⟩]
    simpa only [Quotient.eq] using hc
  have fin : ∀ x, (g ⁻¹' {x}).Finite := by
    intro x
    obtain ⟨a, rfl⟩ := hs x
    refine (Set.finite_range fun i => Quotient.mk s (d i a)).subset ?_
    rintro ⟨b⟩ hb
    obtain ⟨i, hi⟩ := dt a b hb.symm
    exact ⟨i, Quotient.sound hi⟩
  have go : IsOpenMap g := IsOpenMap.of_comp qc Quotient.mk_surjective ho
  have gc : IsClosedMap g := by
    intro C hC
    refine (ho.isQuotientMap (g.continuous.comp qc) hs).isClosed_preimage.1 ?_
    have : (fun a => g (Quotient.mk s a)) ⁻¹' (g '' C) = ⋃ i, (fun a => Quotient.mk s (d i a)) ⁻¹' C := by
      ext a
      simp only [Set.mem_iUnion, Set.mem_preimage]
      constructor
      · rintro ⟨⟨b⟩, hb, e⟩
        obtain ⟨i, hi⟩ := dt a b e.symm
        exact ⟨i, (Quotient.sound hi : Quotient.mk s _ = Quotient.mk s _) ▸ hb⟩
      · rintro ⟨i, hi⟩
        exact ⟨_, hi, df i a⟩
    rw [this]
    exact isClosed_iUnion_of_finite fun i => hC.preimage (qc.comp (dc i))
  have gl : IsLocalHomeomorph g := by
    rw [isLocalHomeomorph_iff_isOpenEmbedding_restrict]
    rintro ⟨a⟩
    obtain ⟨U, hU, hi⟩ := hl a
    obtain ⟨T, hT, To, aT⟩ := mem_nhds_iff.1 hU
    refine ⟨Quotient.mk s '' T, (qo T To).mem_nhds ⟨a, aT, rfl⟩, .of_continuous_injective_isOpenMap
      (g.continuous.comp continuous_subtype_val) ?_ (go.comp (qo T To).isOpenMap_subtype_val)⟩
    rintro ⟨_, b, hb, rfl⟩ ⟨_, c, hc, rfl⟩ e
    obtain rfl := hi (hT hb) (hT hc) e
    rfl
  exact ⟨isCoveringMap_iff_isCoveringMapOn_univ.2
    (gc.isCoveringMapOn_of_isLocalHomeomorphOn (fun x _ => fin x) gl.isLocalHomeomorphOn), fin⟩

section
variable {W : ℍ → V → ℂ} (hA : PillowcaseCoordinate W) {K : Type} (x : X K) (u : K)

private abbrev ComparisonIndex (u : K) : Type := {i : Fin 3 ⊕ K // i ≠ .inr u}

private def cfa : PlaneConfiguration (ComparisonIndex u) := forgetConfiguration (.subtype _) ⟨tup W x, tup_injective W hA x⟩

private theorem tuple_fibre_eq (y : MovingPointFibre x u) (i : ComparisonIndex u) : tup W y.1 i.1 = tup W x i.1 := by
  obtain ⟨k | k, h⟩ := i
  · simp only [tup, Sum.elim_inl, y.2.1]
  · simp only [tup, Sum.elim_inr, y.2.1, y.2.2 k fun e => h (congrArg _ e)]

private theorem cu : Continuous fun y : MovingPointFibre x u => y.1.1.2 u :=
  (continuous_apply u).comp (continuous_subtype_val.comp continuous_subtype_val).snd

private def ff : C(MovingPointFibre x u, PuncturedLine (cfa hA x u)) :=
  ⟨fun y => ⟨tup W y.1 (.inr u), fun ⟨i, h⟩ => i.2 (tup_injective W hA y.1 ((tuple_fibre_eq x u y i).trans h))⟩,
    by
      refine Continuous.subtype_mk ?_ _
      exact (continuous_apply (Sum.inr u)).comp ((continuous_tup W hA K).comp continuous_subtype_val)⟩

private theorem ff_coe_eq (y : MovingPointFibre x u) : (ff hA x u y).1 = W x.1.1 (y.1.1.2 u) :=
  congrArg (fun τ => W τ (y.1.1.2 u)) y.2.1

private theorem fibreValue_eq_iff_lattice_two (y z : MovingPointFibre x u) : ff hA x u y = ff hA x u z ↔
    Lat 2 (y.1.1.2 u - z.1.1.2 u) ∨ Lat 2 (y.1.1.2 u + z.1.1.2 u) := by
  rw [Subtype.ext_iff, ff_coe_eq, ff_coe_eq]
  exact hA.eq_iff _ _ _ (not_pole_of_not_Lat_one (y.1.2.1 u)) (not_pole_of_not_Lat_one (z.1.2.1 u))

private theorem fibre_ext₂ {y z : MovingPointFibre x u} (h : y.1.1.2 u = z.1.1.2 u) : y = z := by
  refine Subtype.ext (Subtype.ext (Prod.ext (y.2.1.trans z.2.1.symm) (funext fun i => ?_)))
  by_cases e : i = u
  · rw [e, h]
  · rw [y.2.2 i e, z.2.2 i e]

private theorem fibre_val_eq_update (y : MovingPointFibre x u) : y.1.1 = (x.1.1, Function.update x.1.2 u (y.1.1.2 u)) := by
  refine Prod.ext y.2.1 (funext fun i => ?_)
  by_cases e : i = u
  · subst e; simp
  · simp [e, y.2.2 i e]

private theorem isInducing_fibre_coord : IsInducing fun y : MovingPointFibre x u => y.1.1.2 u := by
  refine IsInducing.of_comp (g := fun v : V => (x.1.1, Function.update x.1.2 u v)) (cu x u)
    (continuous_const.prodMk (continuous_const.update u continuous_id)) ?_
  have h : IsInducing fun y : MovingPointFibre x u => y.1.1 := IsInducing.subtypeVal.comp IsInducing.subtypeVal
  convert h using 1
  exact funext fun y => (fibre_val_eq_update x u y).symm

private theorem exists_fibre_coord_eq (v : V) (hv : ¬ Pole v) (h : W x.1.1 v ∉ Set.range (cfa hA x u).1) :
    ∃ y : MovingPointFibre x u, y.1.1.2 u = v := by
  have h1 : ¬ Lat 1 v := fun h1 => by
    obtain ⟨k, hk⟩ := exists_lat_two_sub_ep_of_not_pole v h1 hv
    exact h ⟨⟨.inl k, Sum.inl_ne_inr⟩, ((hA.eq_iff _ _ _ hv (not_pole_ep₂ k)).2 (.inl hk)).symm⟩
  have h2 : ∀ j ≠ u, W x.1.1 (x.1.2 j) ≠ W x.1.1 v := fun j hj e =>
    h ⟨⟨.inr j, fun e => hj (Sum.inr_injective e)⟩, e⟩
  refine ⟨⟨⟨(x.1.1, Function.update x.1.2 u v), fun i => ?_, fun i j hij => ?_⟩, rfl,
    fun i hi => Function.update_of_ne hi _ _⟩, Function.update_self u v x.1.2⟩
  · by_cases e : i = u
    · subst e; simpa using h1
    · simpa [e] using x.2.1 i
  · by_cases e : i = u
    · subst e
      simp only [Function.update_self, Function.update_of_ne hij.symm]
      exact not_or.1 fun q => h2 j hij.symm ((hA.eq_iff _ _ _ hv (not_pole_of_not_Lat_one (x.2.1 j))).2 q).symm
    · by_cases e' : j = u
      · subst e'
        simp only [Function.update_self, Function.update_of_ne hij]
        exact not_or.1 fun q => h2 i hij ((hA.eq_iff _ _ _ (not_pole_of_not_Lat_one (x.2.1 i)) hv).2 q)
      · simp only [Function.update_of_ne e, Function.update_of_ne e']
        exact x.2.2 i j hij

private theorem ff_surjective : Function.Surjective (ff hA x u) := fun c => by
  obtain ⟨v, hv, e⟩ := hA.surj x.1.1 c.1
  obtain ⟨y, rfl⟩ := exists_fibre_coord_eq hA x u v hv (e ▸ c.2)
  exact ⟨y, Subtype.ext ((ff_coe_eq hA x u y).trans e)⟩

private theorem ff_isOpenMap : IsOpenMap (ff hA x u) := by
  refine IsOpenMap.of_nhds_le fun y U hU => ?_
  rw [mem_map, (isInducing_fibre_coord x u).nhds_eq_comap, mem_comap] at hU
  obtain ⟨S, hS, hU⟩ := hU
  have hv := not_pole_of_not_Lat_one (y.1.2.1 u)
  have hp : ∀ᶠ v in 𝓝 (y.1.1.2 u), ¬ Pole v := eventually_not_lat (continuous_id.sub continuous_const).continuousAt hv
  have h := eventually_exists_pillowcase_eq hA x.1.1 hv (inter_mem hS hp)
  rw [← ff_coe_eq hA] at h
  have hc : Continuous fun c : PuncturedLine (cfa hA x u) => (x.1.1, c.1) := continuous_const.prodMk continuous_subtype_val
  filter_upwards [hc.continuousAt.eventually h] with c hc
  obtain ⟨v, ⟨h1, h2⟩, e⟩ := hc
  obtain ⟨z, rfl⟩ := exists_fibre_coord_eq hA x u v h2 (e ▸ c.2)
  have : ff hA x u z = c := Subtype.ext ((ff_coe_eq hA x u z).trans e)
  exact this ▸ hU h1

private theorem ff_exists_nhds_injOn (y : MovingPointFibre x u) : ∃ U ∈ 𝓝 y, Set.InjOn (ff hA x u) U := by
  obtain ⟨S, hS, h⟩ := exists_nhds_eq_of_lat_two (y.1.2.1 u)
  exact ⟨_, (cu x u).continuousAt hS, fun a ha b hb e => fibre_ext₂ x u (h _ ha _ hb ((fibreValue_eq_iff_lattice_two hA x u a b).1 e))⟩

private theorem deck (s : ℤˣ) (t : Fin 2 → ℤ) : ∃ φ : MovingPointFibre x u → MovingPointFibre x u, Continuous φ ∧
    (∀ y, ff hA x u (φ y) = ff hA x u y) ∧
    ∀ y k, (φ y).1.1.2 u k = ((s : ℤ) : ℝ) * y.1.1.2 u k + 2 * t k := by
  have hl : ∀ v : V, Lat 2 ((fun k => ((s : ℤ) : ℝ) * v k + 2 * t k) - v) ∨
      Lat 2 ((fun k => ((s : ℤ) : ℝ) * v k + 2 * t k) + v) := fun v => by
    rcases Int.units_eq_one_or s with rfl | rfl
    · exact .inl fun k => ⟨t k, by simp⟩
    · exact .inr fun k => ⟨t k, by simp⟩
  have hn : ∀ v : V, ¬ Lat 1 v → ¬ Pole (fun k => ((s : ℤ) : ℝ) * v k + 2 * t k) := fun v hv =>
    not_pole_of_not_Lat_one fun h => hv fun k => by
      obtain ⟨m, hm⟩ := h k
      rcases Int.units_eq_one_or s with rfl | rfl
      · exact ⟨m - 2 * t k, by simp at hm ⊢; linarith⟩
      · exact ⟨2 * t k - m, by simp at hm ⊢; linarith⟩
  choose φ hφ using fun y : MovingPointFibre x u => exists_fibre_coord_eq hA x u _ (hn _ (y.1.2.1 u)) (by
    rw [(hA.eq_iff _ _ _ (hn _ (y.1.2.1 u)) (not_pole_of_not_Lat_one (y.1.2.1 u))).2 (hl _), ← ff_coe_eq hA]
    exact (ff hA x u y).2)
  refine ⟨φ, (isInducing_fibre_coord x u).continuous_iff.2 ?_, fun y => ?_, fun y k => congrFun (hφ y) k⟩
  · have : ((fun y : MovingPointFibre x u => y.1.1.2 u) ∘ φ) = _ := funext hφ
    rw [this]
    exact continuous_pi fun k =>
      (continuous_const.mul ((continuous_apply k).comp (cu x u))).add continuous_const
  · rw [fibreValue_eq_iff_lattice_two, hφ]
    exact hl _

private def st (n : ℕ) : Setoid (MovingPointFibre x u) where
  r y z := Lat (2 * n) (y.1.1.2 u - z.1.1.2 u)
  iseqv := ⟨fun _ k => ⟨0, by simp⟩, fun h => by simpa using lat_neg₂ h,
    fun h h' => by simpa using lat_add₂ h h'⟩

private def gg (n : ℕ) : C(Quotient (st x u n), PuncturedLine (cfa hA x u)) :=
  ⟨Quotient.lift (ff hA x u) fun a b h => (fibreValue_eq_iff_lattice_two hA x u a b).2 (.inl fun k => by
      obtain ⟨m, hm⟩ := h k
      exact ⟨n * m, by rw [hm, mul_assoc]⟩),
    (ff hA x u).continuous.quotient_lift _⟩

private theorem gg_isCoveringMap_and_finite_fibers (n : ℕ) (hn : 0 < n) :
    IsCoveringMap (gg hA x u n) ∧ ∀ c, (gg hA x u n ⁻¹' {c}).Finite := by
  choose φ h1 h2 h3 using deck hA x u
  refine isCoveringMap_and_finite_fibers_of_quotient (ι := ℤˣ × (Fin 2 → Set.Ico (0 : ℤ) n)) _ _ (ff_isOpenMap hA x u) (ff_surjective hA x u) (ff_exists_nhds_injOn hA x u)
    (fun a b h => ?_) ?_ (fun i => φ i.1 fun k => i.2 k) (fun i => h1 _ _) (fun i a => h2 _ _ a) fun a b h => ?_
  · choose m hm using h
    refine ⟨φ 1 fun k => -(n * m k), h1 _ _, fibre_ext₂ x u (funext fun k => ?_), fun z k => ⟨m k, ?_⟩⟩
    · have := hm k
      rw [h3]
      simp at this ⊢
      linarith
    · rw [Pi.sub_apply, h3]
      simp
      ring
  · exact (isClosed_setOf_lat (2 * n)).preimage (((cu x u).comp continuous_fst).sub ((cu x u).comp continuous_snd))
  · have hz : (0 : ℤ) < n := by exact_mod_cast hn
    have key : ∀ m : ℤ, (m : ℝ) = n * ((m / n : ℤ) : ℝ) + ((m % n : ℤ) : ℝ) := fun m => by
      exact_mod_cast (Int.mul_ediv_add_emod m n).symm
    rcases (fibreValue_eq_iff_lattice_two hA x u b a).1 h.symm with q | q <;> choose m hm using q
    · refine ⟨(1, fun k => ⟨m k % n, Int.emod_nonneg _ hz.ne', Int.emod_lt_of_pos _ hz⟩),
        fun k => ⟨-(m k / n), ?_⟩⟩
      have := hm k
      rw [Pi.sub_apply, h3]
      simp only [Pi.sub_apply, Int.cast_mul, Int.cast_ofNat, Int.cast_neg, Int.cast_natCast, Units.val_one,
        Int.cast_one] at this ⊢
      linear_combination -this - 2 * key (m k)
    · refine ⟨(-1, fun k => ⟨m k % n, Int.emod_nonneg _ hz.ne', Int.emod_lt_of_pos _ hz⟩),
        fun k => ⟨-(m k / n), ?_⟩⟩
      have := hm k
      rw [Pi.sub_apply, h3]
      simp only [Pi.add_apply, Int.cast_mul, Int.cast_ofNat, Int.cast_neg, Int.cast_natCast, Units.val_one,
        Units.val_neg, Int.cast_one] at this ⊢
      linear_combination -this - 2 * key (m k)
end

theorem liftingLoopSubgroup_of_baseFacts (l : BaseFacts) : LiftingLoopSubgroup := by
  intro e K Y _ _ x u ψ n hn hψ r hr h
  rw [mem_Pi] at hr
  have hA := e.pillowcaseCoordinate₂
  have : Nontrivial (ComparisonIndex u) := ⟨⟨.inl 0, Sum.inl_ne_inr⟩, ⟨.inl 1, Sum.inl_ne_inr⟩, by simp⟩
  have hc : (inc (cfa hA x u)).comp (ff hA x u) =
      (fg (Equiv.optionSubtypeNe (Sum.inr u)).toEmbedding).comp ((e.Wm K).comp (fb x u)) := by
    ext y
    obtain ⟨a, ha, e1⟩ := e.cov.rep K y.1
    change mk _ = fg _ (e.Wm K y.1)
    rw [e1, fg_mk]
    congr 1
    refine Subtype.ext (funext fun o => ?_)
    change _ = a.1 (Equiv.optionSubtypeNe (Sum.inr u) o)
    rw [ha]
    cases o with
    | none => rfl
    | some i => exact (tuple_fibre_eq x u y i).symm
  have h1 : profinitePathMap (ff hA x u) r = 1 := by
    refine (l.b.ex _ (cfa hA x u) _ _).injOn (P.map _ hr) (P.one _) ?_
    rw [← profinitePathMap_comp, hc, profinitePathMap_comp, profinitePathMap_comp, map_one]
    exact (congrArg _ h).trans (map_one _)
  let q : C(MovingPointFibre x u, Quotient (st x u n)) := ⟨Quotient.mk _, continuous_quotient_mk'⟩
  obtain ⟨c1, c2⟩ := gg_isCoveringMap_and_finite_fibers hA x u n hn
  have h2 : profinitePathMap q r = 1 := congrArg Prod.snd
    ((l.b.cv _ _ (gg hA x u n) c1 c2 (q (fb0 x u)) _ 1 (P.one _)).unique
      (y₁ := (q (fb0 x u), profinitePathMap q r)) (y₂ := (q (fb0 x u), 1))
      ⟨rfl, P.map q hr, (profinitePathMap_comp _ q r).symm.trans h1⟩ ⟨rfl, P.one _, map_one _⟩)
  let p : C(Quotient (st x u n), Y) := ⟨Quotient.lift ψ hψ, ψ.continuous.quotient_lift _⟩
  exact (profinitePathMap_comp p q r).trans (by rw [h2, map_one])

end PadicSections.GrothendieckTeichmullerTheory.R
