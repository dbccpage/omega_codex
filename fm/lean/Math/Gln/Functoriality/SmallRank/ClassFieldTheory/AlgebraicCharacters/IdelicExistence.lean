import Gln.Functoriality.SmallRank.ClassFieldTheory.AlgebraicCharacters.Conductors
import Gln.Functoriality.SmallRank.PadicHodgeTheory.HodgeTate.Subcharacters
import Gln.Functoriality.SmallRank.ClassFieldTheory.ArtinMap.TraceNormFormulas
import Gln.Functoriality.SmallRank.ClassFieldTheory.ArtinMap.ReciprocityStatements
section
open scoped NumberField Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement IsDedekindDomain NumberField Filter Topology WithZero WeilDeligneTheory.F WeilDeligneTheory.R
set_option linter.unusedSectionVars false
noncomputable section
namespace WeilDeligneTheory.A
variable {l : ℕ} [Fact l.Prime] {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L]
def CongruenceUnitIdeles₃ (c : K →+* L) (S : Finset (HeightOneSpectrum (𝓞 K))) (t : IdeleGroup₄ K) : Subgroup (IdeleGroup₄ L) :=
  IdelesUnitOutside₂ ∅ ⊓ ⨅ w, ⨅ _ : und c w ∉ S, (PrincipalUnits₅ w (-od (evI w (io c t)))).comap (evI w)
variable {c : K →+* L} {S : Finset (HeightOneSpectrum (𝓞 K))} {t : IdeleGroup₄ K}
lemma mem_congruenceUnitIdeles {u} : u ∈ CongruenceUnitIdeles₃ c S t ↔ (∀ w, evI w u ∈ CompletionUnits w) ∧
    ∀ w, und c w ∉ S → evI w u ∈ PrincipalUnits₅ w (-od (evI w (io c t))) := by
  simp [CongruenceUnitIdeles₃, mem_idelesUnitOutside₂, mem_completionUnits_iff_valued, Subgroup.mem_iInf]
lemma congruenceUnitIdeles_mem_nhds_one : (CongruenceUnitIdeles₃ c S t : Set (IdeleGroup₄ L)) ∈ 𝓝 1 := by
  obtain ⟨B, hB⟩ := exists_finset_ideleComponent_mem_units₂ (io c t)
  filter_upwards [(isOpen_idelesUnitOutside ∅).mem_nhds (one_mem _), (eventually_all_finset B).2 fun w _ =>
    ((isOpen_principalUnits₃ w (-od (evI w (io c t)))).preimage (continuous_ideleComponent₄ w)).mem_nhds (x := 1) (by simp)] with u h1 h2
  have h1 : ∀ w, Valued.v (evI w u : FinitePlaceCompletion w) = 1 := fun w => mem_idelesUnitOutside₂.1 h1 w (by simp)
  refine mem_congruenceUnitIdeles.2 ⟨fun w => mem_completionUnits_iff_valued.2 (h1 w), fun w _ => ?_⟩
  by_cases h : w ∈ B
  · exact h2 w h
  · rw [mem_completionUnits_iff_ord.1 (hB w h)]
    exact ⟨h1 w, Valuation.map_sub_le _ (h1 w).le (by simp)⟩
lemma fld_aux {B : Type} [Field B] {p q r s t : B} (h : p * q * r = 1) (h' : p * s * t = 1) : t / r = q / s := by
  have r0 := right_ne_zero_of_mul_eq_one h
  have s0 := right_ne_zero_of_mul (left_ne_zero_of_mul_eq_one h')
  rw [div_eq_div_iff r0 s0]
  linear_combination (q * r) * h' - (s * t) * h
lemma desc_key {σ : L ≃+* L} (e : σ.toRingHom.comp c = c) {a u} {x : Lˣ} (h : io c a * u * principalIdele₄ L x = 1)
    (w' : HeightOneSpectrum (𝓞 L)) : ∃ (w : _) (F : FinitePlaceCompletion w ≃+* FinitePlaceCompletion w'), und c w = und c w' ∧
      (∀ y, Valued.v (F y) = Valued.v y) ∧ algebraMap L (FinitePlaceCompletion w') (x / σ x) = F (evI w u) / evI w' u := by
  obtain ⟨w, hw⟩ := exists_place_below₄ σ.toRingHom w'
  obtain ⟨F, hF⟩ := hw.equiv
  obtain ⟨f, hf⟩ := (liesOver_placeBelow₂ c w).ex
  have o' := liesOver_comp e (liesOver_placeBelow₂ c w) hw
  refine ⟨w, F, (placeUnder_eq_of_liesOver₂ o').symm, fun y => val_eq hF hw F.surjective y, ?_⟩
  have hf' := hF.comp hf
  rw [e] at hf'
  have k : ∀ w, (evI w (io c a) : FinitePlaceCompletion w) * evI w u * algebraMap L _ (x : L) = 1 := fun w => by
    have := congrArg (evI w) h
    rw [map_mul, map_mul, map_one, ideleComponent_principalIdele₂] at this
    have := congrArg Units.val this
    rwa [Units.val_mul, Units.val_mul, Units.coe_map] at this
  have e1 := congrArg F (k w)
  have e2 := k w'
  rw [map_mul, map_mul, map_one, ideleComponent_ideleInclusion₂ (liesOver_placeBelow₂ c w) hf] at e1
  rw [ideleComponent_ideleInclusion₂ o' hf'] at e2
  have e3 : F (algebraMap L _ (x : L)) = algebraMap L _ (σ x) := hF.2 x
  rw [e3] at e1
  rw [map_div₀]
  exact fld_aux e1 e2
lemma descend {σ : L ≃+* L} (e : σ.toRingHom.comp c = c) (cm : ∀ (φ : L →+* ℂ) x, ‖φ (σ x)‖ = ‖φ x‖)
    {w₀ : HeightOneSpectrum (𝓞 L)} (h0 : und c w₀ ∉ S) (h1 : 0 < od (evI (und c w₀) t))
    (h2 : ∀ ζ : L, (∀ u : HeightOneSpectrum (𝓞 L), u.valuation L ζ ≤ 1) → (∀ φ : L →+* ℂ, ‖φ ζ‖ ≤ 1) →
      w₀.valuation L (ζ - 1) < 1 → ζ = 1) {a u x} (hu : u ∈ CongruenceUnitIdeles₃ c S t)
    (h : io c a * u * principalIdele₄ L x = 1) : σ x = x := by
  obtain ⟨u1, u2⟩ := mem_congruenceUnitIdeles.1 hu
  have sx : σ x ≠ 0 := by simp
  have key := desc_key e h
  have := h2 (x / σ x) (fun w' => by
      obtain ⟨w, F, -, a, b⟩ := key w'
      rw [← val_alg, b, map_div₀, a, mem_completionUnits_iff_valued.1 (u1 _), mem_completionUnits_iff_valued.1 (u1 _), div_one])
    (fun φ => by rw [map_div₀, norm_div, cm, div_self (by simp)]) (by
      obtain ⟨w, F, q, a, b⟩ := key w₀
      have lt : ∀ w, und c w = und c w₀ → Valued.v ((evI w u : FinitePlaceCompletion w) - 1) < 1 := fun w q => by
        obtain ⟨f, hf⟩ := (liesOver_placeBelow₂ c w).ex
        obtain ⟨n, n0, hn⟩ := exists_ord_map_eq_mul (liesOver_placeBelow₂ c w) hf
        refine (u2 w (q ▸ h0)).2.trans_lt ?_
        rw [ideleComponent_ideleInclusion₂ (liesOver_placeBelow₂ c w) hf, hn, ← exp_zero, exp_lt_exp, neg_lt_zero]
        exact mul_pos n0 (by rw [q]; exact h1)
      rw [← val_alg, map_sub, b, map_one, div_sub_one (Units.ne_zero _), map_div₀, mem_completionUnits_iff_valued.1 (u1 _), div_one,
        ← sub_sub_sub_cancel_right _ _ 1]
      exact Valuation.map_sub_lt _ (by rw [← map_one F, ← map_sub, a]; exact lt w q) (lt _ rfl))
  exact ((div_eq_one_iff_eq sx).1 this).symm
theorem ext_mu {σ : L ≃+* L} (e : σ.toRingHom.comp c = c) (cm : ∀ (φ : L →+* ℂ) x, ‖φ (σ x)‖ = ‖φ x‖)
    (fx : ∀ x, σ x = x → ∃ y, c y = x) {η : IdeleGroup₄ K →* (Ql l)ˣ} (η0 : Continuous η) (η1 : ∀ y, η (principalIdele₄ K y) = 1)
    (η2 : ∀ x, η (x, 1) = 1) {m : ℕ} (m0 : 0 < m) (η3 : ∀ v ∉ S, ∀ b ∈ CompletionUnits v, η (atF v b) ^ m = 1)
    {Ψ : IdeleGroup₄ L →* (Ql l)ˣ} (Ψ0 : Continuous Ψ) (Ψ1 : ∀ a, (∀ w, und c w ∈ S → evI w a = 1) → Ψ a = 1)
    (Ψ2 : ∀ v ∈ S, ∀ z ∈ CompletionUnits v, Ψ (io c (atF v z)) = η (atF v z)) :
    ∃ μ : IdeleGroup₄ L →* (Ql l)ˣ, Continuous μ ∧ (∀ x, μ (principalIdele₄ L x) = 1) ∧ (∀ x, μ (x, 1) = 1) ∧
      (∀ a, μ (io c a) = η a) ∧ ∀ w, und c w ∈ S → ∀ b ∈ CompletionUnits w, μ (atF w b) = Ψ (atF w b) := by
  obtain ⟨w₀, w1, w2⟩ := exists_aux (S.biUnion (PlacesOverHom c))
  have w1 : und c w₀ ∉ S := fun h => w1 (Finset.mem_biUnion.2 ⟨_, h, mem_placesOverHom.2 (liesOver_placeBelow₂ c w₀)⟩)
  obtain ⟨t, -, t2, t3⟩ := exists_cond η0 S m0 η3 (und c w₀)
  obtain ⟨μ, hμ⟩ := ext_hom (((io c).coprod (CongruenceUnitIdeles₃ c S t).subtype).coprod (principalIdele₄ L))
    ((η.coprod (Ψ.comp (CongruenceUnitIdeles₃ c S t).subtype)).comp (MonoidHom.fst _ _)) (by
      rintro ⟨⟨a, u, hu⟩, x⟩ h
      change io c a * u * principalIdele₄ L x = 1 at h
      change η a * Ψ u = 1
      obtain ⟨y, hy⟩ := fx _ (descend e cm w1 t2 w2 hu h)
      obtain ⟨y, rfl⟩ : ∃ y : Kˣ, un c y = x :=
        ⟨Units.mk0 y (by rintro rfl; exact x.ne_zero (hy.symm.trans (map_zero c))), Units.ext hy⟩
      obtain ⟨u1, u2⟩ := mem_congruenceUnitIdeles.1 hu
      have q : η a = η (a * principalIdele₄ K y) := by rw [map_mul, η1, mul_one]
      have k : ∀ w, evI w (io c (a * principalIdele₄ K y)) = (evI w u)⁻¹ := fun w => by
        rw [map_mul, map_mul, ideleInclusion_principalIdele₂, eq_inv_iff_mul_eq_one, mul_right_comm, ← map_mul, ← map_mul, h, map_one]
      rw [q]
      generalize a * principalIdele₄ K y = a at k
      have ou : ∀ v, evI v a ∈ CompletionUnits v := fun v => by
        obtain ⟨w, hw⟩ := exists_place_above₅ c v
        obtain ⟨f, hf⟩ := hw.ex
        obtain ⟨n, n0, hn⟩ := exists_ord_map_eq_mul hw hf
        have := mem_completionUnits_iff_ord.1 (inv_mem (u1 w))
        rw [← k, ideleComponent_ideleInclusion₂ hw hf, hn] at this
        exact (mul_eq_zero.1 this).resolve_left n0.ne'
      rw [prod_formula η0 S (η2 _) fun v hv => t3 v hv _ (by
        obtain ⟨w, hw⟩ := exists_place_above₅ c v
        obtain ⟨f, hf⟩ := hw.ex
        have := inv_mem (u2 w (placeUnder_eq_of_liesOver₂ hw ▸ hv))
        rw [← k, ideleComponent_ideleInclusion₂ hw hf, ideleComponent_ideleInclusion₂ hw hf] at this
        exact mem_principalUnits_of_map_mem hw hf this), ← Finset.prod_congr rfl fun v hv => Ψ2 v hv _ (ou v), ← map_prod, ← map_prod,
        ← part_eq, ← map_mul]
      refine Ψ1 _ fun w hw => ?_
      obtain ⟨f, hf⟩ := (liesOver_placeBelow₂ c w).ex
      rw [map_mul, ideleComponent_ideleInclusion₂ (liesOver_placeBelow₂ c w) hf, ideleComponent_part₂, if_pos hw, ← ideleComponent_ideleInclusion₂ (liesOver_placeBelow₂ c w) hf, k, inv_mul_cancel])
  have m1 : ∀ u ∈ CongruenceUnitIdeles₃ c S t, μ u = Ψ u := fun u hu => by simpa using hμ ((1, ⟨u, hu⟩), 1)
  refine ⟨μ, continuous_of_continuousAt_one μ (Ψ0.continuousAt.congr (mem_of_superset congruenceUnitIdeles_mem_nhds_one fun u hu =>
    (m1 u hu).symm)), fun x => by simpa using hμ (1, x), fun x => ?_, fun a => by simpa using hμ ((a, 1), 1),
    fun w hw b hb => m1 _ (mem_congruenceUnitIdeles.2 ⟨fun u => ?_, fun u hu => ?_⟩)⟩
  · rw [m1 _ (mem_congruenceUnitIdeles.2 ⟨fun w => by simp [ideleComponent_infinite_eq_one₂], fun w _ => by simp [ideleComponent_infinite_eq_one₂]⟩), Ψ1 _ fun w _ => ideleComponent_infinite_eq_one₂ _ _]
  · by_cases h : u = w
    · subst h; rwa [(localIdele_spec _ _).self]
    · rw [(localIdele_spec _ _).ne h]; exact one_mem _
  · rw [(localIdele_spec _ _).ne fun h : u = w => hu (h ▸ hw)]; exact one_mem _
end WeilDeligneTheory.A
end
end
section
open scoped NumberField Classical Pointwise
open CharactersWithLocalConditions AutomorphyLiftingStatement IsDedekindDomain NumberField Filter Topology WeilDeligneTheory.F WeilDeligneTheory.R
set_option linter.unusedSectionVars false
noncomputable section
namespace WeilDeligneTheory.A
variable {l : ℕ} [Fact l.Prime]
def toH {H : Subgroup G} {a : G → (Ol l)ˣ} (h : TensorProductLifting.IsCh H a) : H →* (Ql l)ˣ :=
  MonoidHom.mk' (fun g => uq l (a g)) fun x y => by rw [← map_mul, ← h.1 _ x.2 _ y.2]; rfl
lemma continuous_of_continuous_units_val {H : Type} [Group H] [TopologicalSpace H] [IsTopologicalGroup H] {χ : H →* (Ql l)ˣ}
    (h : Continuous fun s => (χ s : Ql l)) : Continuous χ :=
  Units.continuous_iff.2 ⟨h, (h.comp continuous_inv).congr fun x => by simp⟩
lemma continuous_toHom_of_isWeilCharacter {H : Subgroup G} {a : G → (Ol l)ˣ} (h : TensorProductLifting.IsCh H a) : Continuous (toH h) :=
  continuous_of_continuous_units_val (continuousOn_iff_continuous_domRestrict.1 h.2)
lemma ofH {k : Fld} {θ : Gal k →* (Ql l)ˣ} (h : Continuous θ) :
    ∃ a : G → (Ol l)ˣ, TensorProductLifting.IsCh (Gal k) a ∧ ∀ g : Gal k, uq l (a g) = θ g := by
  let t : Gal k → (Ol l)ˣ := fun g => ⟨⟨θ g, mem_padicClosureIntegers_iff_norm_le_one₂.2 (norm_le h g)⟩, ⟨θ g⁻¹, mem_padicClosureIntegers_iff_norm_le_one₂.2 (norm_le h _)⟩,
    Subtype.ext (by simp), Subtype.ext (by simp)⟩
  have e : ∀ g : Gal k, uq l (ext1 t g) = θ g := fun g => by rw [ext1_coe]; exact Units.ext rfl
  refine ⟨ext1 t, ⟨fun a ha b hb => uq_injective ?_, continuousOn_iff_continuous_domRestrict.2
    ((Units.continuous_val.comp h).congr fun g => congrArg Units.val (e g).symm)⟩, e⟩
  rw [map_mul, e ⟨a, ha⟩, e ⟨b, hb⟩, ← map_mul]; exact e ⟨_, mul_mem ha hb⟩
lemma loc_lift (hc : CFT) (x : Pt) {ψ : x.D →* (Ql l)ˣ} (h : Continuous ψ) :
    ∃ lam : x.Kˣ →* (Ql l)ˣ, Continuous lam ∧ ∀ w, lam (weilReciprocityMap x w) = ψ (weilGroupInclusion x w) := by
  obtain ⟨Φ, -, e⟩ := ab_lift ψ h
  refine ⟨(Φ.comp (localArtinMap₂ x))⁻¹, continuous_of_continuousAt_one _ fun s hs => ?_, fun w => by
    change (Φ (localArtinMap₂ x _))⁻¹ = _
    rw [localArtinMap_weilReciprocityMap hc, e, map_inv, inv_inv]⟩
  rw [map_one] at hs
  obtain ⟨B, b1, b2⟩ := small_sub hs
  have h2 : (B.comap ψ : Set x.D) ∈ 𝓝 1 := (b1.preimage h).mem_nhds (one_mem (B.comap ψ))
  rw [nhds_subtype_eq_comap, mem_comap] at h2
  obtain ⟨t, ht, h2⟩ := h2
  obtain ⟨N, hN, h3⟩ := (krullTopology_mem_nhds_one_iff ℚ Qb _).1 ht
  obtain ⟨y, hy, ey⟩ := F.exists_pt x (V := (B.comap ψ).map x.D.subtype) (N := N) (Subgroup.map_subtype_le _)
    fun g hg => ⟨⟨g, hg.1⟩, h2 (h3 hg.2), rfl⟩
  have ab : x.Ab y := ⟨hy, fun a ha b hb => by
    rw [ey]
    lift a to x.D using ha
    lift b to x.D using hb
    refine Subgroup.mem_map_of_mem x.D.subtype (x := a * b * a⁻¹ * b⁻¹) (Subgroup.mem_comap.2 ?_)
    rw [← e, toAb_comm, map_one]; exact one_mem _⟩
  obtain ⟨U, u1, u2⟩ := exists_isOpen_normGroup hc.le ab
  refine Filter.mem_map.2 (mem_of_superset (u2.mem_nhds (one_mem U)) fun a ha => b2 ?_)
  obtain ⟨g, eg⟩ := toAb_surj (localArtinMap₂ x a)
  have := (((phi_spec hc.lr x).2 y ab).1 a g eg).2 (by rw [← u1]; exact ha)
  rw [ey] at this
  obtain ⟨g', m, e'⟩ := this
  obtain rfl : g' = g := Subtype.ext e'
  change (Φ (localArtinMap₂ x a))⁻¹ ∈ B
  rw [eg, e]; exact inv_mem m
variable {K L : Fld} [NumberField K] [NumberField L]
structure Qd (K L : Fld) (le : K ≤ L) (σ : L ≃+* L) : Prop where
  two : (Gal L).relIndex (Gal K) = 2
  res : ∀ s ∈ Gal K, s ∉ Gal L → ∀ a, (σ a : Qb) = s a
  ex : ∃ s ∈ Gal K, s ∉ Gal L
lemma mul_iff (h : (Gal L).relIndex (Gal K) = 2) {a b : G} (ha : a ∈ Gal K) (hb : b ∈ Gal K) :
    a * b ∈ Gal L ↔ (a ∈ Gal L ↔ b ∈ Gal L) := Subgroup.mul_mem_iff_of_index_two h (a := ⟨a, ha⟩) (b := ⟨b, hb⟩)
lemma conj_mem_gal_of_relIndex_two (h : (Gal L).relIndex (Gal K) = 2) (le : K ≤ L) {s g : G} (hs : s ∈ Gal K) (hg : g ∈ Gal L) :
    s * g * s⁻¹ ∈ Gal L := by
  rw [mul_iff h (mul_mem hs (Gal_anti le hg)) (inv_mem hs), mul_mem_cancel_right hg, inv_mem_iff]
lemma exists_isQuadraticWithConj (le : K ≤ L) (h : (Gal L).relIndex (Gal K) = 2) : ∃ σ, Qd K L le σ := by
  obtain ⟨s, s1, s2⟩ : ∃ s ∈ Gal K, s ∉ Gal L := by
    by_contra! hn
    rw [Subgroup.relIndex_eq_one.2 hn] at h; omega
  let τ : L →+* L := (s.toRingEquiv.toRingHom.comp L.val.toRingHom).codRestrict L fun a =>
    mem_of_fixed fun t ht => by
      have := congrArg s (mem_Gal.1 (conj_mem_gal_of_relIndex_two h le (inv_mem s1) ht) a a.2)
      simpa using this
  refine ⟨RingEquiv.ofBijective τ (Algebra.IsAlgebraic.algHom_bijective τ.toRatAlgHom), h, fun s' a b x => ?_,
    s, s1, s2⟩
  have := congrArg s (mem_Gal.1 ((mul_iff h (inv_mem s1) a).2 (by simp [s2, b])) x x.2)
  exact Eq.symm (show s' x = s x by simpa using this)
abbrev ic (le : K ≤ L) : K →+* L := (IntermediateField.inclusion le).toRingHom
variable {le : K ≤ L} {σ : L ≃+* L} (q : Qd K L le σ)
include q
lemma Qd.comp : σ.toRingHom.comp (ic le) = ic le := by
  obtain ⟨s, s1, s2⟩ := q.ex
  exact RingHom.ext fun a => Subtype.ext ((q.res s s1 s2 _).trans (mem_Gal.1 s1 _ a.2))
lemma Qd.fx (x) (h : σ x = x) : ∃ y, ic le y = x :=
  ⟨⟨x, mem_of_fixed fun g hg => by
    by_cases c : g ∈ Gal L
    · exact mem_Gal.1 c _ x.2
    · rw [← q.res g hg c, h]⟩, rfl⟩
lemma Qd.ne : σ.toRingHom ≠ RingHom.id L := fun e => by
  obtain ⟨s, s1, s2⟩ := q.ex
  exact s2 (mem_Gal.2 fun a ha => (q.res s s1 s2 ⟨a, ha⟩).symm.trans
    (congrArg Subtype.val (DFunLike.congr_fun e ⟨a, ha⟩)))
lemma Qd.rank : letI := (ic le).toAlgebra; Module.finrank K L = 2 := (index_Gal le).symm.trans q.two
omit q in
lemma conj_mem_gal_and_not_mem [IsTotallyReal K] [IsTotallyComplex L] {φ : Qb →+* ℂ} {c : G}
    (h : ∀ z, φ (c z) = starRingEnd ℂ (φ z)) : c ∈ Gal K ∧ c ∉ Gal L :=
  ⟨mem_Gal.2 fun x hx => φ.injective ((h x).trans
    (RingHom.congr_fun (IsTotallyReal.complexEmbedding_isReal (φ.comp K.val.toRingHom)) ⟨x, hx⟩)),
  fun m => IsTotallyComplex.complexEmbedding_not_isReal (φ.comp L.val.toRingHom) (RingHom.ext fun x =>
    (h x).symm.trans (congrArg φ (mem_Gal.1 m _ x.2)))⟩
lemma Qd.cm [IsTotallyReal K] [IsTotallyComplex L] (φ : L →+* ℂ) (x) : ‖φ (σ x)‖ = ‖φ x‖ := by
  obtain ⟨j, hj⟩ := ext_emb L.val.toRingHom φ
  obtain ⟨c, hc⟩ := exists_conj j
  obtain ⟨a, b⟩ := conj_mem_gal_and_not_mem (K := K) (L := L) hc
  rw [← hj, ← hj]
  exact (congrArg (fun z => ‖j z‖) (q.res c a b x)).trans (by simp [hc])
lemma Qd.isCMField_of_isTotallyComplex [IsTotallyReal K] [IsTotallyComplex L] : IsCMField L := by
  let _ := (ic le).toAlgebra
  have : Algebra.IsQuadraticExtension K L := ⟨q.rank⟩
  exact IsCMField.ofCMExtension K L
lemma Qd.recL_eq_atF_mul_atF (hc : CFT) {s} (s1 : s ∈ Gal K) (s2 : s ∉ Gal L) {P P' hP hP' v w w' ho ho1 ho2} (e : P' = s • P)
    (g : WW L P) (g₀ : WW K P) (eg : (g₀ : G) = g) : ∃ g' : WW L P', (g' : G) = s * g * s⁻¹ ∧
      io (ic le) (atF v (weilReciprocityMap ⟨K, inferInstance, v, P, hP, ho⟩ g₀)) =
        atF w (weilReciprocityMap ⟨L, inferInstance, w, P, hP, ho1⟩ g) * atF w' (weilReciprocityMap ⟨L, inferInstance, w', P', hP', ho2⟩ g') := by
  let x : Pt := ⟨K, inferInstance, v, P, hP, ho⟩
  let y : Pt := ⟨L, inferInstance, w, P, hP, ho1⟩
  let y' : Pt := ⟨L, inferInstance, w', P', hP', ho2⟩
  have xy : x.IsLocalExtension y := ⟨le, rfl⟩
  obtain ⟨F, t⟩ := exists_localTransport (x := y) (x' := y') (σ := σ) (q.res s s1 s2) e
  obtain ⟨g', a, b⟩ := t.rc hc g
  obtain ⟨f, hf⟩ := (liesOver_inclusion_of_le xy).ex
  refine ⟨g', a, ?_⟩
  rw [show weilReciprocityMap ⟨L, inferInstance, w', P', hP', ho2⟩ g' = _ from b]
  refine ideleInclusion_norm q.rank q.comp q.ne (liesOver_inclusion_of_le xy) t.ov hf t.ex (fun u hu => ?_) _ _
    ((rec_norm hc x y xy g₀ g eg).trans (localNorm_eq₂ xy.1 hf _))
  obtain ⟨Q, hQ, oQ⟩ := exists_over L u
  obtain ⟨r, r1, rfl⟩ := trans_primes K P Q (by
    rw [ho, ← show _ = _ from hu, ← oQ, Ideal.under, Ideal.under, Ideal.comap_comap]; rfl)
  by_cases c : r ∈ Gal L
  · exact .inl (HeightOneSpectrum.ext (oQ.symm.trans ((Same.under ⟨r, c, rfl⟩).symm.trans ho1)))
  · refine .inr (HeightOneSpectrum.ext (oQ.symm.trans ((Same.under ⟨r * s⁻¹, ?_, ?_⟩).symm.trans ho2)))
    · exact (mul_iff q.two r1 (inv_mem s1)).2 (by simp [c, s2])
    · rw [e, mul_smul, inv_smul_smul]
end WeilDeligneTheory.A
end
end
section
open scoped NumberField Classical Pointwise
open CharactersWithLocalConditions AutomorphyLiftingStatement IsDedekindDomain NumberField Filter Topology WeilDeligneTheory.F WeilDeligneTheory.R
set_option linter.unusedSectionVars false
noncomputable section
namespace WeilDeligneTheory.A
variable {l : ℕ} [Fact l.Prime] {K L : Fld} [NumberField K] [NumberField L] {le : K ≤ L} {σ : L ≃+* L}
lemma hecke_even (h : GlobRec) {χ : Gal K →* (Ql l)ˣ} (hχ : Continuous χ)
    (e : ∀ v (c : Gal K), IsConjAt K v c → χ c = 1) (x) : hecke K χ (x, 1) = 1 := by
  obtain ⟨h1, h2⟩ := hecke_inf h K hχ
  obtain ⟨x, z⟩ := x
  let i : ({w : InfinitePlace K // w.IsReal} → ℝˣ) →* IdeleGroup₄ K := (MonoidHom.inl _ _).comp (MonoidHom.inl _ _)
  have e' : (((x, z), 1) : IdeleGroup₄ K) = i x * ((1, z), 1) := by simp [i]
  rw [e', map_mul, h2, mul_one, ← Finset.univ_prod_mulSingle x, map_prod, map_prod]
  refine Finset.prod_eq_one fun v _ => (x v).ne_zero.lt_or_gt.elim (fun a => ?_) (h1 v _).1
  obtain ⟨j, hj⟩ := ext_emb K.val.toRingHom v.1.embedding
  obtain ⟨c, hc⟩ := exists_conj j
  have m : c ∈ Gal K := mem_Gal.2 fun y hy => j.injective ((hc y).trans (by
    rw [show j y = _ from hj ⟨y, hy⟩]
    exact RingHom.congr_fun (InfinitePlace.isReal_iff.1 v.2) ⟨y, hy⟩))
  have : IsConjAt K v.1 c := ⟨j, by rw [show j.comp (algebraMap K Qb) = _ from RingHom.ext hj]; simp, hc⟩
  exact ((h1 v _).2 a ⟨c, m⟩ this).trans (e _ _ this)
lemma Qd.even [IsTotallyComplex L] (q : Qd K L le σ) {χ : Gal K →* (Ql l)ˣ} (hχ : Continuous χ)
    (e : ∀ v v' (c c' : Gal K), IsConjAt K v c → IsConjAt K v' c' → χ c = χ c') :
    ∃ χ' : Gal K →* (Ql l)ˣ, Continuous χ' ∧ (∀ v (c : Gal K), IsConjAt K v c → χ' c = 1) ∧
      ∀ g : Gal K, (g : G) ∈ Gal L → χ' g = χ g := by
  by_cases h : ∃ v, ∃ c : Gal K, IsConjAt K v c
  swap
  · exact ⟨χ, hχ, fun v c a => absurd ⟨v, c, a⟩ h, fun _ _ => rfl⟩
  obtain ⟨v₀, c₀, h⟩ := h
  have sq : χ c₀ * χ c₀ = 1 := by rw [← map_mul, show c₀ * c₀ = 1 from Subtype.ext (conj_sq h), map_one]
  let δ : Gal K →* (Ql l)ˣ := MonoidHom.mk' (fun g => if (g : G) ∈ Gal L then 1 else χ c₀) fun a b => by
    have := mul_iff q.two a.2 b.2
    by_cases x : (a : G) ∈ Gal L <;> by_cases y : (b : G) ∈ Gal L <;> simp [this, x, y, sq]
  refine ⟨χ * δ, hχ.mul (cont_of_ker δ (((isOpen_Gal L).preimage continuous_subtype_val).mem_nhds
    (one_mem (Gal L))) fun a ha => if_pos ha), fun v c a => ?_, fun g hg => by simp [δ, hg]⟩
  obtain ⟨φ, -, b⟩ := id a
  have : (c : G) ∉ Gal L := fun m => IsTotallyComplex.complexEmbedding_not_isReal (φ.comp L.val.toRingHom)
    (RingHom.ext fun x => (b x).symm.trans (congrArg φ (mem_Gal.1 m _ x.2)))
  simp [δ, this, e v v₀ c c₀ a h, sq]
theorem Qd.core [IsTotallyReal K] [IsTotallyComplex L] (q : Qd K L le σ) (hc : CFT) {I : Type} [Finite I]
    (P : I → Ideal Zb) (hP : ∀ i, (P i).IsMaximal) (χ : Gal K →* (Ql l)ˣ) (hχ : Continuous χ)
    (ev : ∀ v (c : Gal K), IsConjAt K v c → χ c = 1) (ψ : ∀ i, AutomorphyLiftingStatement.loc L (P i) →* (Ql l)ˣ)
    (hψ : ∀ i, Continuous (ψ i)) (h1 : ∀ i i', Same L (P i) (P i') → i = i')
    (h2 : ∀ Q : Ideal Zb, Q.IsMaximal → (l : Zb) ∈ Q → ∃ i, Same L (P i) Q)
    (h3 : ∀ i, ∀ s ∈ Gal K, ∃ i', Same L (P i') (s • P i))
    (h4 : ∀ i i', ∀ s ∈ Gal K, s ∉ Gal L → P i' = s • P i → ∀ (g : AutomorphyLiftingStatement.loc L (P i)) (g' : AutomorphyLiftingStatement.loc L (P i'))
      (g₀ : Gal K), (g : G) ∈ LocalInertiaGroup L (P i) → (g' : G) = s * g * s⁻¹ → (g₀ : G) = g → ψ i g * ψ i' g' = χ g₀)
    (h5 : ∀ i, LocalInertiaGroup K (P i) ≤ Gal L) : ∃ θ : Gal L →* (Ql l)ˣ, Continuous θ ∧
      (∀ s ∈ Gal K, s ∉ Gal L → ∀ (g g' : Gal L) (g₀ : Gal K), (g' : G) = s * g * s⁻¹ → (g₀ : G) = g →
        θ g * θ g' = χ g₀) ∧
      ∀ i (g : Gal L) (g' : AutomorphyLiftingStatement.loc L (P i)), (g : G) ∈ LocalInertiaGroup L (P i) → (g' : G) = g → θ g = ψ i g' := by
  have := q.isCMField_of_isTotallyComplex
  have := Fintype.ofFinite I
  let y : I → Pt := fun i => ⟨L, inferInstance, CharactersWithLocalConditions.placeUnderMaximalIdeal₃ L (P i), P i, hP i, rfl⟩
  let x : I → Pt := fun i => ⟨K, inferInstance, CharactersWithLocalConditions.placeUnderMaximalIdeal₃ K (P i), P i, hP i, rfl⟩
  have ov : ∀ i, F.PlaceLiesOverAlong₂ (ic le) (CharactersWithLocalConditions.placeUnderMaximalIdeal₃ K (P i)) (CharactersWithLocalConditions.placeUnderMaximalIdeal₃ L (P i)) := fun i => liesOver_inclusion_of_le (x := x i) (y := y i) ⟨le, rfl⟩
  choose lam l1 l2 using fun i => loc_lift hc (y i) (hψ i)
  let Ψ : IdeleGroup₄ L →* (Ql l)ˣ := ∏ i, (lam i).comp (evI (CharactersWithLocalConditions.placeUnderMaximalIdeal₃ L (P i)))
  have Ψe : ∀ a, Ψ a = ∏ i, lam i (evI (CharactersWithLocalConditions.placeUnderMaximalIdeal₃ L (P i)) a) := fun a => by simp [Ψ]
  have Ψa : ∀ i b, Ψ (atF (CharactersWithLocalConditions.placeUnderMaximalIdeal₃ L (P i)) b) = lam i b := fun i b => by
    rw [Ψe, Finset.prod_eq_single i (fun j _ hj => ?_) (by simp), (localIdele_spec _ _).self]
    rw [(localIdele_spec _ _).ne fun e => hj (h1 _ _ (trans_primes L _ _ (congrArg (·.asIdeal) e))), map_one]
  obtain ⟨m, m0, hm⟩ := fin_unit hc hχ
  obtain ⟨s, s1, s2⟩ := q.ex
  obtain ⟨η0, η1, -⟩ := (hecke' hc weil).spec K _ χ hχ
  obtain ⟨μ, a1, a2, a3, a4, a5⟩ := ext_mu (S := Finset.univ.image fun i => CharactersWithLocalConditions.placeUnderMaximalIdeal₃ K (P i)) q.comp q.cm q.fx
    η0 η1 (hecke_even hc.gr hχ ev) m0 (fun v hv => hm v fun h => hv (by
      obtain ⟨Q, a, b⟩ := exists_over K v
      obtain ⟨i, g, hg, e⟩ := h2 Q a ((mem_over b).2 h)
      exact Finset.mem_image.2 ⟨i, Finset.mem_univ _, HeightOneSpectrum.ext
        ((Same.under ⟨g, Gal_anti le hg, e⟩).trans b)⟩)) (Ψ := Ψ)
    ((continuous_finsetProd _ fun i _ => (l1 i).comp (continuous_ideleComponent₄ _)).congr fun a => (Ψe a).symm)
    (fun a ha => by
      rw [Ψe]
      exact Finset.prod_eq_one fun i _ => by
        rw [ha _ (Finset.mem_image.2 ⟨i, Finset.mem_univ _, (placeUnder_eq_of_liesOver₂ (ov i)).symm⟩), map_one])
    (fun v hv z hz => by
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hv
      obtain ⟨g₀, rfl⟩ := rec_surj hc (x i) z
      have hg : (g₀ : G) ∈ LocalInertiaGroup K (P i) := (deg_eq_zero g₀.2).1 (neg_eq_zero.1 ((ord_weilReciprocityMap hc (x i) g₀).symm.trans hz))
      have hg' : (g₀ : G) ∈ LocalInertiaGroup L (P i) := ⟨hg.1, h5 i hg⟩
      obtain ⟨i', r, r1, e⟩ := h3 i s s1
      have t1 := mul_mem (inv_mem (Gal_anti le r1)) s1
      have t2 : r⁻¹ * s ∉ Gal L := by rwa [mul_mem_cancel_left (inv_mem r1)]
      have t3 : P i' = (r⁻¹ * s) • P i := by rw [mul_smul, e, inv_smul_smul]
      obtain ⟨g', b1, b2⟩ := q.recL_eq_atF_mul_atF hc t1 t2 (hP := hP i) (hP' := hP i') (v := CharactersWithLocalConditions.placeUnderMaximalIdeal₃ K (P i))
        (w := CharactersWithLocalConditions.placeUnderMaximalIdeal₃ L (P i)) (w' := CharactersWithLocalConditions.placeUnderMaximalIdeal₃ L (P i')) (ho := rfl) (ho1 := rfl) (ho2 := rfl) t3
        ⟨g₀, localInertiaGroup_le_weilGroup hg'⟩ g₀ rfl
      refine (congrArg Ψ b2).trans ?_
      rw [map_mul, Ψa, Ψa]
      exact ((congrArg₂ _ (l2 i ⟨g₀, localInertiaGroup_le_weilGroup hg'⟩) (l2 i' g')).trans (h4 i i' _ t1 t2 t3
        (weilGroupInclusion (y i) ⟨g₀, localInertiaGroup_le_weilGroup hg'⟩) (weilGroupInclusion (y i') g') ⟨_, hg.2⟩ hg' b1 rfl)).trans
        ((loc_rec hc hχ _ (P i) (hP i) (x i).ov g₀).trans (ext1_mem _ hg.2)).symm)
  obtain ⟨θ, b1, rfl⟩ := gal_of_hecke hc μ a1 a2 a3
  refine ⟨θ, b1, fun s s1 s2 g g' g₀ e1 e2 => ?_, fun i g g' hg e => ?_⟩
  · let cj : Gal L →* Gal L := MonoidHom.mk' (fun g => ⟨_, conj_mem_gal_of_relIndex_two q.two le s1 g.2⟩) fun a b =>
      Subtype.ext (by simp [mul_assoc])
    let inc : Gal L →* Gal K := Subgroup.inclusion (Gal_anti le)
    have := eq_one_of_loc hc (ρ := θ * θ.comp cj * (χ.comp inc)⁻¹) ((b1.mul (b1.comp
      (((continuous_const.mul continuous_subtype_val).mul continuous_const).subtype_mk _))).mul
      (hχ.comp (continuous_subtype_val.subtype_mk _)).inv) (fun w Q hQ ho g hg => by
        have := max_smul hQ s
        obtain ⟨g', c1, c2⟩ := q.recL_eq_atF_mul_atF hc s1 s2 (hP := hQ) (hP' := this) (v := CharactersWithLocalConditions.placeUnderMaximalIdeal₃ K Q) (w := w)
          (w' := CharactersWithLocalConditions.placeUnderMaximalIdeal₃ L (s • Q)) (ho := rfl) (ho1 := ho) (ho2 := rfl) rfl ⟨g, hg⟩ ⟨g, weilGroup_le_of_le le hg⟩ rfl
        have c3 := congrArg (hecke L θ) c2
        rw [a4, map_mul] at c3
        have d1 := (loc_rec hc hχ (CharactersWithLocalConditions.placeUnderMaximalIdeal₃ K Q) Q hQ rfl ⟨g, weilGroup_le_of_le le hg⟩).trans (ext1_mem _ (inc g).2)
        have d2 := (loc_rec hc b1 w Q hQ ho ⟨g, hg⟩).trans (ext1_mem _ g.2)
        have d3 := (loc_rec hc b1 (CharactersWithLocalConditions.placeUnderMaximalIdeal₃ L (s • Q)) _ this rfl g').trans
          ((congrArg _ c1).trans (ext1_mem _ (cj g).2))
        exact mul_inv_eq_one.2 ((congrArg₂ _ d2 d3).symm.trans (c3.symm.trans d1))) g
    rw [show g' = cj g from Subtype.ext e1, show g₀ = inc g from Subtype.ext e2]
    exact mul_inv_eq_one.1 this
  · have := loc_rec hc b1 _ (P i) (hP i) (y i).ov ⟨g, localInertiaGroup_le_weilGroup hg⟩
    rw [a5 _ (Finset.mem_image.2 ⟨i, Finset.mem_univ _, (placeUnder_eq_of_liesOver₂ (ov i)).symm⟩) _
      ((ord_weilReciprocityMap hc (y i) _).trans (neg_eq_zero.2 ((deg_eq_zero (localInertiaGroup_le_weilGroup hg)).2 hg))), Ψa, ext1_coe] at this
    exact this.symm.trans ((l2 i _).trans (congrArg _ (Subtype.ext e.symm)))
end WeilDeligneTheory.A
namespace WeilDeligneTheory
open A
theorem cmCharacterExistence_of_cft (hc : CFT) : CMCharacterExistence := by
  intro l _ K L I _ P χ ψ hK le h2 hL hP h1 h3 h4 hχ hψ h5 _ h6 h7
  have := hK.1
  have := hK.2
  have : FiniteDimensional ℚ L := Module.finite_of_finrank_pos (by
    rw [← IntermediateField.finrank_bot_mul_relfinrank le, h2]; exact mul_pos Module.finrank_pos two_pos)
  have := nf K
  have := nf L
  obtain ⟨σ, q⟩ := exists_isQuadraticWithConj le ((relfinrank_eq le).1.symm.trans h2)
  obtain ⟨χ', c1, c2, c3⟩ := q.even (continuous_toHom_of_isWeilCharacter (isRep_rankOne_iff_isWeilCharacter.1 hχ)) fun v v' c c' a b => congrArg (uq l) (h7 v v' c c' a b)
  obtain ⟨θ, a1, a2, a3⟩ := q.core hc P hP χ' c1 c2 (fun i => toH (isRep_rankOne_iff_isWeilCharacter.1 (hψ i))) (fun i => continuous_toHom_of_isWeilCharacter _) h1 h3 h4
    (fun i i' s s1 s2 e g g' g₀ b1 b2 b3 => by
      rw [c3 g₀ (b3 ▸ b1.2)]
      change uq l _ * uq l _ = uq l _
      rw [← map_mul, b2, b3, h5 i i' s s1 s2 e g b1]) h6
  obtain ⟨t, t1, t2⟩ := ofH a1
  refine ⟨t, isRep_rankOne_iff_isWeilCharacter.2 t1, fun s s1 s2 g hg => uq_injective ?_, fun i g hg => uq_injective ?_⟩
  · rw [map_mul, t2 ⟨g, hg⟩, t2 ⟨_, conj_mem_gal_of_relIndex_two q.two le s1 hg⟩, a2 s s1 s2 _ _ ⟨g, Gal_anti le hg⟩ rfl rfl, c3 _ hg]
    rfl
  · rw [t2 ⟨g, hg.2⟩, a3 i _ ⟨g, localInertiaGroup_le_loc hg⟩ hg rfl]; rfl
end WeilDeligneTheory
end
end
