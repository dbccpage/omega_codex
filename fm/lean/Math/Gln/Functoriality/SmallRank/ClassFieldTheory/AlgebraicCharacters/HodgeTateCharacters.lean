import Gln.Functoriality.SmallRank.ClassFieldTheory.AlgebraicCharacters.IdeleProductFormula
import Gln.Functoriality.SmallRank.LocalFields.WeilGroup.Main
import Gln.Functoriality.SmallRank.GaloisRepresentations.WeilDeligne.Statement
import Gln.Functoriality.SmallRank.PadicHodgeTheory.AdmissibleRepresentations.Statements
import Gln.Functoriality.SmallRank.ClassFieldTheory.ArtinMap.ReciprocityStatements
import Gln.Functoriality.SmallRank.PadicHodgeTheory.HodgeTate.Subcharacters
import Gln.Functoriality.SmallRank.GaloisRepresentations.AutomorphyLifting.DoubleCosetCount
import Mathlib.Algebra.Category.Grp.Injective
import Gln.Functoriality.SmallRank.NumberFields.SUnits.Chevalley
import Gln.Functoriality.SmallRank.LocalFields.WeilGroup.ChangeOfField
import Gln.Functoriality.SmallRank.ClassFieldTheory.ArtinMap.HeckeCharacter
section
open scoped NumberField Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement NumberField IsDedekindDomain Finset Filter Topology WeilDeligneTheory.F
set_option linter.unusedSectionVars false
noncomputable section
namespace WeilDeligneTheory.R
variable {l : ℕ} [Fact l.Prime] {k : Fld}
def ext1 {A : Type} [One A] {H : Subgroup G} (f : H → A) : G → A := fun g => if h : g ∈ H then f ⟨g, h⟩ else 1
lemma ext1_coe {A : Type} [One A] {H : Subgroup G} (f : H → A) (g : H) : ext1 f g = f g := dif_pos g.2
lemma ext1_mem {A : Type} [One A] {H : Subgroup G} (f : H → A) {g} (h : g ∈ H) : ext1 f g = f ⟨g, h⟩ := dif_pos h
variable {χ : Gal k →* (Ql l)ˣ}
lemma cont_units (h : Continuous fun s => (χ s : Ql l)) : Continuous χ :=
  Units.continuous_iff.2 ⟨h, (h.comp continuous_inv).congr fun x => by simp⟩
lemma norm_le (h : Continuous χ) (g) : ‖(χ g : Ql l)‖ ≤ 1 := by
  obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn (Units.continuous_val.comp h).continuousOn
  by_contra! hn
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt C hn
  have := hC (g ^ n) trivial
  simp only [Function.comp, map_pow, Units.val_pow_eq_pow_val, norm_pow] at this
  linarith
lemma exists_pow_eq_one_on_inertia [FiniteDimensional ℚ k] (h : Continuous χ) : ∃ c, 0 < c ∧ ∀ P : Ideal Zb, P.IsMaximal →
    (l : Zb) ∉ P → ∀ g : Gal k, (g : G) ∈ Ine P → χ g ^ c = 1 := by
  let θ : Gal k → (Ol l)ˣ := fun g => ⟨⟨χ g, mem_padicClosureIntegers_iff_norm_le_one₂.2 (norm_le h g)⟩, ⟨χ g⁻¹, mem_padicClosureIntegers_iff_norm_le_one₂.2 (norm_le h _)⟩,
    Subtype.ext (by simp), Subtype.ext (by simp)⟩
  obtain ⟨N, hN, e⟩ := chrFin one_pos l k (ext1 θ) inferInstance ⟨fun a ha b hb => by
      ext i j
      simpa [TensorProductLifting.dg, ext1_mem, ha, hb, mul_mem ha hb, θ, Subsingleton.elim i j] using
        congrArg Units.val (map_mul χ ⟨a, ha⟩ ⟨b, hb⟩), by
    rw [continuousOn_iff_continuous_domRestrict]
    refine continuous_matrix fun i j => ?_
    convert Units.continuous_val.comp h using 1
    funext g
    simp [gen_diagonal_eq, Subsingleton.elim i j, ext1_mem _ g.2, θ]⟩
  have : Finite (G ⧸ Gal N) := Subgroup.quotient_finite_of_isOpen _ (isOpen_Gal N)
  refine ⟨(Gal N).index.factorial, Nat.factorial_pos _, fun P hP hl g hg => ?_⟩
  have := e P hP hl (g ^ (Gal N).index.factorial : Gal k) ⟨pow_mem hg _,
    Subgroup.pow_mem_of_index_ne_zero_of_dvd Subgroup.index_ne_zero_of_finite _ fun m => Nat.dvd_factorial⟩
  rw [ext1_coe] at this
  rw [← map_pow]
  exact Units.ext (congrArg (fun x : (Ol l)ˣ => (x.val : Ql l)) this)
variable [NumberField k]
lemma loc_rec (hc : CFT) (h : Continuous χ) (v P hP ho) (w : WW k P) :
    hecke k χ (atF v (weilReciprocityMap ⟨k, inferInstance, v, P, hP, ho⟩ w)) = ext1 χ w := by
  have := hP
  rw [ext1_mem _ (loc_le (weilGroup_le_loc w.2))]
  exact hecke_loc hc h v P hP ho w _ _ rfl (localIdele_spec _ _)
lemma mem_over {v : HeightOneSpectrum (𝓞 k)} {P : Ideal Zb} (ho : P.under (𝓞 k) = v.asIdeal) :
    (l : Zb) ∈ P ↔ (l : 𝓞 k) ∈ v.asIdeal := by
  rw [← ho, Ideal.under_def, Ideal.mem_comap, map_natCast]
lemma fin_unit (hc : CFT) (h : Continuous χ) : ∃ c, 0 < c ∧ ∀ v : HeightOneSpectrum (𝓞 k),
    (l : 𝓞 k) ∉ v.asIdeal → ∀ b ∈ CompletionUnits v, hecke k χ (atF v b) ^ c = 1 := by
  obtain ⟨c, c0, e⟩ := exists_pow_eq_one_on_inertia h
  refine ⟨c, c0, fun v hv b hb => ?_⟩
  obtain ⟨P, hP, ho⟩ := exists_over k v
  obtain ⟨w, rfl⟩ := rec_surj hc ⟨k, inferInstance, v, P, hP, ho⟩ b
  have hw : (w : G) ∈ LocalInertiaGroup k P := (deg_eq_zero w.2).1
    (neg_eq_zero.1 ((ord_weilReciprocityMap hc ⟨k, inferInstance, v, P, hP, ho⟩ w).symm.trans hb))
  rw [loc_rec hc h, ext1_mem _ hw.2]
  exact e P hP (mt (mem_over ho).1 hv) _ hw.1
def PlacesOverPrime₅ (k : Type) [Field k] [NumberField k] (l : ℕ) [Fact l.Prime] : Finset (HeightOneSpectrum (𝓞 k)) :=
  Set.Finite.toFinset (s := {v | (l : 𝓞 k) ∈ v.asIdeal}) ((Ideal.finite_factors (I := Ideal.span {(l : 𝓞 k)})
    (by simpa using (Fact.out : l.Prime).ne_zero)).subset fun v hv => Ideal.dvd_span_singleton.2 hv)
lemma mem_Sl {v : HeightOneSpectrum (𝓞 k)} : v ∈ PlacesOverPrime₅ k l ↔ (l : 𝓞 k) ∈ v.asIdeal := Set.Finite.mem_toFinset _
lemma loc_alg (hc : CFT) (hA : LocAlg) (hX : PadicHodge.T.Trans l) (h : Continuous χ) (ht : PadicHodge.isHodgeTateAboveEll k (r1 (ext1 χ)))
    (v : HeightOneSpectrum (𝓞 k)) (hv : v ∈ PlacesOverPrime₅ k l) :
    ∃ (S : Finset (FinitePlaceCompletion v →+* Ql l)) (n : (FinitePlaceCompletion v →+* Ql l) → ℤ) (U : Subgroup (FinitePlaceCompletion v)ˣ), (∀ τ ∈ S, Continuous τ) ∧
      IsOpen (U : Set (FinitePlaceCompletion v)ˣ) ∧ ∀ b ∈ U, (hecke k χ (atF v b) : Ql l) = ∏ τ ∈ S, τ b ^ n τ := by
  obtain ⟨P, hP, ho⟩ := exists_over k v
  obtain ⟨S, n, U, a, b, c⟩ := hA l ⟨k, inferInstance, v, P, hP, ho⟩ (ext1 χ) ((mem_over ho).2 (mem_Sl.1 hv))
    fun j hj => by rw [(hX.op P j k hj inferInstance).2.1]; exact ht j
  refine ⟨S, n, U, a, b, fun y hy => ?_⟩
  obtain ⟨w, rfl⟩ := rec_surj hc ⟨k, inferInstance, v, P, hP, ho⟩ y
  rw [loc_rec hc h]; exact c w hy
def locallyAlgebraicCharacter {k : Type} [Field k] [NumberField k] (S : ∀ v : HeightOneSpectrum (𝓞 k), Finset (FinitePlaceCompletion v →+* Ql l))
    (n : ∀ v : HeightOneSpectrum (𝓞 k), (FinitePlaceCompletion v →+* Ql l) → ℤ) : IdeleGroup₄ k →* (Ql l)ˣ :=
  ∏ v ∈ PlacesOverPrime₅ k l, ∏ τ ∈ S v, ((Units.map τ.toMonoidHom).comp (evI v)) ^ n v τ
def algN {k : Type} [Field k] [NumberField k] (S : ∀ v : HeightOneSpectrum (𝓞 k), Finset (FinitePlaceCompletion v →+* Ql l))
    (n : ∀ v : HeightOneSpectrum (𝓞 k), (FinitePlaceCompletion v →+* Ql l) → ℤ) (σ : k →+* Ql l) : ℤ :=
  ∑ v ∈ PlacesOverPrime₅ k l, ∑ τ ∈ S v with τ.comp (algebraMap k _) = σ, n v τ
section
variable {k : Type} [Field k] [NumberField k] {S : ∀ v : HeightOneSpectrum (𝓞 k), Finset (FinitePlaceCompletion v →+* Ql l)}
  {n : ∀ v : HeightOneSpectrum (𝓞 k), (FinitePlaceCompletion v →+* Ql l) → ℤ}
lemma coe_algebraicCharacter_eq_prod (a) : (locallyAlgebraicCharacter S n a : Ql l) = ∏ v ∈ PlacesOverPrime₅ k l, ∏ τ ∈ S v, τ (evI v a) ^ n v τ := by
  simp [locallyAlgebraicCharacter]
lemma continuous_algebraicCharacter (h : ∀ v ∈ PlacesOverPrime₅ k l, ∀ τ ∈ S v, Continuous τ) : Continuous (locallyAlgebraicCharacter S n) := by
  have : ⇑(locallyAlgebraicCharacter S n) = fun a => ∏ v ∈ PlacesOverPrime₅ k l, ∏ τ ∈ S v, (Units.map τ.toMonoidHom (evI v a)) ^ n v τ := by
    funext a; simp [locallyAlgebraicCharacter]
  rw [this]
  exact continuous_finsetProd _ fun v hv => continuous_finsetProd _ fun τ hτ =>
    ((Continuous.units_map _ (h v hv τ hτ)).comp (continuous_ideleComponent₄ v)).zpow _
lemma algebraicCharacter_infinite_eq_one (x) : locallyAlgebraicCharacter S n (x, 1) = 1 := Units.ext (by simp [coe_algebraicCharacter_eq_prod, ideleComponent_infinite_eq_one₂])
lemma coe_algebraicCharacter_localIdele (v b) : (locallyAlgebraicCharacter S n (atF v b) : Ql l) = if v ∈ PlacesOverPrime₅ k l then ∏ τ ∈ S v, τ b ^ n v τ else 1 := by
  rw [coe_algebraicCharacter_eq_prod]
  split_ifs with h
  · rw [prod_eq_single_of_mem v h fun w _ e => by simp [(localIdele_spec v b).ne e], (localIdele_spec _ _).self]
  · exact prod_eq_one fun w hw => by simp [(localIdele_spec v b).ne (w := w) fun e => h (e ▸ hw)]
lemma algC_principal_eq_prod (u : kˣ) : (locallyAlgebraicCharacter S n (principalIdele₄ k u) : Ql l) = ∏ σ, σ u ^ algN S n σ := by
  have z : ∀ (σ : k →+* Ql l) {I : Type} (s : Finset I) (f : I → ℤ), σ u ^ ∑ i ∈ s, f i = ∏ i ∈ s, σ u ^ f i :=
    fun σ I s f => by
      induction s using Finset.induction_on with
      | empty => simp
      | insert a s h ih => rw [sum_insert h, prod_insert h, zpow_add₀ (by simp), ih]
  simp only [coe_algebraicCharacter_eq_prod, algN, z]
  rw [Finset.prod_comm]
  refine prod_congr rfl fun v _ => ?_
  rw [← prod_fiberwise (S v) fun τ => τ.comp (algebraMap k _)]
  refine prod_congr rfl fun σ _ => prod_congr rfl fun τ hτ => ?_
  rw [← (mem_filter.1 hτ).2, ideleComponent_principalIdele₂]; rfl
end
theorem alg_l (hc : CFT) (hA : LocAlg) (hX : PadicHodge.T.Trans l) (h : Continuous χ) (ht : PadicHodge.isHodgeTateAboveEll k (r1 (ext1 χ))) :
    ∃ (S : ∀ v : HeightOneSpectrum (𝓞 k), Finset (FinitePlaceCompletion v →+* Ql l)) (n : ∀ v, (FinitePlaceCompletion v →+* Ql l) → ℤ),
      (∀ v ∈ PlacesOverPrime₅ k l, ∀ τ ∈ S v, Continuous τ) ∧ ∃ c, 0 < c ∧
      ∀ a ∈ IdelesUnitOutside₂ ∅, (hecke k χ a / locallyAlgebraicCharacter S n a) ^ c = 1 := by
  choose! S n U h1 h2 h3 using loc_alg hc hA hX h ht
  choose! m m0 hm using fun v hv => exists_pow_units_mem_of_isOpen (h2 v hv)
  obtain ⟨c, c0, e⟩ := fin_unit hc h
  have hμ := ((hecke' hc weil).spec k _ χ h).1
  refine ⟨S, n, h1, 2 * (c * ∏ v ∈ PlacesOverPrime₅ k l, m v), by have := prod_pos m0; positivity, fun a ha => ?_⟩
  have := prod_formula (μ := (hecke k χ / locallyAlgebraicCharacter S n) ^ (2 * (c * ∏ v ∈ PlacesOverPrime₅ k l, m v)))
    ((hμ.div' (continuous_algebraicCharacter h1)).pow _) ∅ (a := a) (by
      rw [MonoidHom.pow_apply, MonoidHom.div_apply, algebraicCharacter_infinite_eq_one, div_one, pow_mul, hecke_sq hc.gr k h, one_pow])
    fun v _ => by
      have hv := mem_completionUnits_iff_valued.2 (mem_idelesUnitOutside₂.1 ha v (by simp))
      rw [MonoidHom.pow_apply]
      by_cases hl : v ∈ PlacesOverPrime₅ k l
      · obtain ⟨d, hd⟩ : m v ∣ 2 * (c * ∏ v ∈ PlacesOverPrime₅ k l, m v) :=
          ((dvd_prod_of_mem m hl).mul_left _).mul_left _
        rw [hd, pow_mul, ← map_pow _ _ (m v), ← map_pow (atF v), MonoidHom.div_apply, div_eq_one.2, one_pow]
        ext; rw [h3 v hl _ (hm v hl _ hv), coe_algebraicCharacter_localIdele, if_pos hl]
      · rw [MonoidHom.div_apply, show locallyAlgebraicCharacter S n (atF v (evI v a)) = 1 from
          Units.ext (by rw [coe_algebraicCharacter_localIdele, if_neg hl]; rfl), div_one, mul_left_comm, pow_mul,
          e v (mt mem_Sl.2 hl) _ hv, one_pow]
  simpa using this
end WeilDeligneTheory.R
end
end
section
open scoped NumberField Classical Matrix
open CharactersWithLocalConditions AutomorphyLiftingStatement NumberField IsDedekindDomain Finset Filter Topology WeilDeligneTheory.F WithZero
set_option linter.unusedSectionVars false
noncomputable section
namespace WeilDeligneTheory.R
lemma dense_frob (hc : Chebotarev) {k : Fld} [fd : FiniteDimensional ℚ k] {l : ℕ} (hl : l.Prime) {Z : Set (Gal k)}
    (hZ : IsClosed Z) (e : ∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∉ P → ∀ φ : Gal k, IsFrob k P φ → φ⁻¹ ∈ Z) (g) :
    g ∈ Z := by
  by_contra ne
  have o : Subtype.val '' Zᶜ ∈ 𝓝 (g : G) :=
    ((isOpen_Gal k).isOpenMap_subtype_val _ hZ.isOpen_compl).mem_nhds ⟨g, ne, rfl⟩
  have c : ContinuousAt (fun x : G => x * g) 1 := by fun_prop
  obtain ⟨N, hN, hs⟩ := (krullTopology_mem_nhds_one_iff ℚ Qb _).1 (c.tendsto (by rwa [one_mul]))
  obtain ⟨M, c1, c2, c3, -⟩ := exists_normal' (fd_sup fd hN)
  obtain ⟨P, p1, p2, -, φ, p3, p4⟩ := hc k M c1 (c3.over (le_sup_left.trans c2)) g⁻¹ (inv_mem g.2)
    {l} (by simpa)
  obtain ⟨x, hx, ex⟩ := hs (Gal_anti (le_sup_right.trans c2) p4)
  simp only [inv_mul_cancel_right] at ex
  exact hx (by convert e P p1 (p2 l (by simp)) ⟨φ, p3.1⟩ p3; exact Subtype.ext ex)
section
variable {k : Type} [Field k] [NumberField k]
lemma exists_gen : ∃ h : ℕ, 0 < h ∧ ∀ v : HeightOneSpectrum (𝓞 k), ∃ π : kˣ,
    Valued.v (evI v (principalIdele₄ k π) : FinitePlaceCompletion v) = exp (-(h : ℤ)) ∧ (∀ w, w ≠ v → Valued.v (evI w (principalIdele₄ k π) : FinitePlaceCompletion w) = 1) ∧
    Algebra.norm ℚ (π : k) ^ 2 = (Ideal.absNorm v.asIdeal : ℚ) ^ (2 * h) := by
  refine ⟨Fintype.card (ClassGroup (𝓞 k)), Fintype.card_pos, fun v => ?_⟩
  set h := Fintype.card (ClassGroup (𝓞 k))
  have h0 := mem_nonZeroDivisors_of_ne_zero v.ne_bot
  obtain ⟨r, hr⟩ : (v.asIdeal ^ h).IsPrincipal := by
    rw [← ClassGroup.mk0_eq_one_iff (pow_mem h0 h), ← SubmonoidClass.mk_pow _ h0, map_pow, pow_card_eq_one]
  have hr : Ideal.span {r} = v.asIdeal ^ h := hr.symm
  have r0 : r ≠ 0 := by
    rintro rfl
    exact pow_ne_zero h v.ne_bot (by simpa using hr.symm)
  have e : ∀ w : HeightOneSpectrum (𝓞 k), Valued.v (evI w (principalIdele₄ k (Units.mk0 (r : k) (by simpa))) : FinitePlaceCompletion w) =
      w.intValuation r := fun w => (val_alg w _).trans (w.valuation_of_algebraMap r)
  refine ⟨Units.mk0 r (by simpa), ?_, fun w hw => ?_, ?_⟩
  · rw [e, v.intValuation_if_neg r0, hr, Associates.mk_pow, Associates.count_pow
      (Associates.mk_ne_zero.2 v.ne_bot) v.associates_irreducible, Associates.count_self v.associates_irreducible,
      mul_one]
  · rw [e, HeightOneSpectrum.intValuation_eq_one_iff]
    intro hm
    have := w.isPrime
    have : v.asIdeal ≤ w.asIdeal := Ideal.IsPrime.le_of_pow_le (hr ▸ (Ideal.span_singleton_le_iff_mem _).2 hm)
    exact hw (HeightOneSpectrum.ext (v.isMaximal.eq_of_le w.isPrime.ne_top this).symm)
  · have := Ideal.absNorm_span_singleton r
    rw [hr, map_pow] at this
    rw [Units.val_mk0, ← Algebra.coe_norm_int, pow_mul', ← Nat.cast_pow, this, Nat.cast_natAbs, Int.cast_abs, sq_abs]
lemma prod_emb {E : Type} [Field E] [CharZero E] [IsAlgClosed E] (x : k) :
    ∏ σ : k →+* E, σ x = (Algebra.norm ℚ x : ℚ) := by
  have := Algebra.norm_eq_prod_embeddings ℚ E x
  rw [← Equiv.prod_comp (RingHom.equivRatAlgHom k E)] at this
  exact this.symm
lemma principalIdele_unit_mem_idelesUnitOutside_empty (u : (𝓞 k)ˣ) : principalIdele₄ k (Units.map (algebraMap (𝓞 k) k).toMonoidHom u) ∈ IdelesUnitOutside₂ ∅ :=
  mem_idelesUnitOutside₂.2 fun w _ => ((val_alg w _).trans (w.valuation_of_algebraMap u.val)).trans
    (HeightOneSpectrum.intValuation_eq_one_iff.2 fun h =>
      w.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _ h u.isUnit))
end
variable {l : ℕ} [Fact l.Prime] {k : Fld} [NumberField k] {χ : Gal k →* (Ql l)ˣ}
lemma eps_ne (g : G) : eps l g ≠ 0 := by
  rw [eps_eq]; exact ((padicCyclotomicCharacter₃ l g).isUnit.map (iQ l)).ne_zero
lemma eps_mul' (g h : G) : eps l (g * h) = eps l g * eps l h := by simp [eps_eq]
theorem serre_core (hc : CFT) (hch : Chebotarev) (hA : LocAlg) (hX : PadicHodge.T.Trans l) (h : Continuous χ)
    (ht : PadicHodge.isHodgeTateAboveEll k (r1 (ext1 χ))) (hk : ∀ (T : Subfield k) [CharZero T], ¬ IsCMField T) :
    ∃ (a : ℤ) (n : ℕ), 0 < n ∧ ∀ s, ((χ s : Ql l) * eps l s ^ (-a)) ^ n = 1 := by
  obtain ⟨S, n, -, c, c0, e⟩ := alg_l hc hA hX h ht
  have hp := ((hecke' hc weil).spec k _ χ h).2.1
  obtain ⟨a', ha⟩ := weil_lemma hk (fun σ => algN S n σ * c) fun u => by
    have := e _ (principalIdele_unit_mem_idelesUnitOutside_empty u)
    rw [hp, one_div, inv_pow, inv_eq_one, Units.ext_iff, Units.val_pow_eq_pow_val, algC_principal_eq_prod, ← prod_pow] at this
    simpa [zpow_mul] using this
  obtain ⟨σ₀⟩ : Nonempty (k →+* Ql l) := ⟨(IsAlgClosed.lift (R := ℚ) (S := k) (M := Ql l)).toRingHom⟩
  have ha : ∀ σ, algN S n σ = algN S n σ₀ := fun σ =>
    mul_right_cancel₀ (by exact_mod_cast c0.ne') ((ha σ).trans (ha σ₀).symm)
  set a := algN S n σ₀
  obtain ⟨m, m0, hm⟩ := exists_gen (k := k)
  refine ⟨a, m * (c * 2), by positivity, dense_frob hch (Fact.out : l.Prime) (isClosed_eq
    (((Units.continuous_val.comp h).mul ((eps_cont.comp continuous_subtype_val).zpow₀ _
      fun _ => .inl (eps_ne _))).pow _) continuous_const) fun P hP hl φ hφ => ?_⟩
  obtain ⟨v, ho⟩ : ∃ v : HeightOneSpectrum (𝓞 k), P.under (𝓞 k) = v.asIdeal :=
    ⟨(ptP k inferInstance P hP).v, rfl⟩
  let x : Pt := ⟨k, inferInstance, v, P, hP, ho⟩
  obtain ⟨π, p1, p2, p3⟩ := hm v
  have hw : (φ : G)⁻¹ ∈ WW k P := inv_mem (mem_weilGroup_of_isFrob hφ)
  have hd : deg k P (φ : G)⁻¹ = -1 := by rw [deg_inv (mem_weilGroup_of_isFrob hφ), deg_frob hφ]
  let b : (FinitePlaceCompletion v)ˣ := weilReciprocityMap x ⟨_, hw⟩
  have hb : Valued.v (b : FinitePlaceCompletion v) = exp (-1) := (rec_val hc x _).trans (congrArg exp hd)
  have := e (principalIdele₄ k π * (atF v b ^ m)⁻¹) (mem_idelesUnitOutside₂.2 fun w _ => by
    rw [map_mul, map_inv, map_pow, Units.val_mul, map_mul]
    by_cases hw : w = v
    · subst hw
      rw [p1, (localIdele_spec _ _).self, Units.val_inv_eq_inv_val, Units.val_pow_eq_pow_val, map_inv₀, map_pow, hb,
        ← WithZero.exp_nsmul, ← WithZero.exp_neg, ← WithZero.exp_add]; simp
    · rw [p2 w hw, (localIdele_spec _ _).ne hw]; simp)
  have h1 : hecke k χ (atF v b) = χ φ⁻¹ := (loc_rec hc h v P hP ho ⟨_, hw⟩).trans (ext1_coe χ φ⁻¹)
  have h2 : locallyAlgebraicCharacter S n (atF v b) = 1 :=
    Units.ext (by rw [coe_algebraicCharacter_localIdele, if_neg (mt (fun h => (mem_over ho).2 (mem_Sl.1 h)) hl)]; rfl)
  simp only [map_mul, map_inv, map_pow, hp, h1, h2, one_mul, one_pow, inv_one, mul_one] at this
  rw [div_pow, div_eq_one, Units.ext_iff] at this
  simp only [Units.val_pow_eq_pow_val, algC_principal_eq_prod, ha, Finset.prod_zpow, prod_emb, inv_pow, inv_inv] at this
  have q : GaloisComparison.qq k P = Ideal.absNorm v.asIdeal := (weil.phi x).2.2.2
  have p4 := congrArg (fun z : ℚ => (z : Ql l)) p3
  simp only [Rat.cast_pow, Rat.cast_natCast, ← q] at p4
  change ((χ φ⁻¹ : Ql l) * eps l (φ : G)⁻¹ ^ (-a)) ^ _ = 1
  rw [eps_W hl hw, hd, mul_pow, map_inv, Units.val_inv_eq_inv_val, inv_pow, pow_mul, pow_mul, this,
    ← zpow_natCast _ c, ← zpow_mul, ← zpow_natCast _ 2, ← zpow_mul, mul_comm (a * c), zpow_mul, zpow_natCast, p4,
    ← zpow_natCast, ← zpow_natCast, ← zpow_mul, ← zpow_mul, ← zpow_mul, inv_mul_eq_one₀ (zpow_ne_zero _ residueCard_cast_ne_zero₆)]
  congr 1; push_cast; ring
end WeilDeligneTheory.R
namespace WeilDeligneTheory
open WeilDeligneTheory.R
theorem serre (hc : CFT) (hch : CharactersWithLocalConditions.Chebotarev) (hA : LocAlg) (hT : ∀ l [Fact l.Prime], PadicHodge.T.Tate l)
    (hX : ∀ l [Fact l.Prime], PadicHodge.T.Trans l) (hL : ∀ l [Fact l.Prime], PadicHodge.T.HodgeTateDeRhamProperties l) {R : Rest} (hR : HodgeTateCompatible R) :
    GaloisComparison.Serre (world R) := by
  intro ι K r M hM χ v _ hr fd hk hχ hv e
  obtain ⟨ρ, a1, a2, -⟩ := hR ι K r
  have := nf M
  refine serre_core (k := M) hc hch hA (hX ι.l) (cont_units hχ) (fun j => ?_) hk
  have hj := ((hX ι.l).inj j).2.1
  have o : IsOpen (((Gal M).comap (PadicHodge.res j) : Subgroup _) : Set (PadicHodge.Γ ι.l)) := (isOpen_Gal M).preimage hj
  refine S.ht_sub (hT ι.l) (((hL ι.l).res r.n _ _ _ (fun γ => ρ (PadicHodge.res j γ)) 1 1 o
    (fun g hg => by simpa using Gal_anti hM hg) (by simp)).2.2.2.1 (a2 hr j)).1
    ⟨o, fun a ha b hb => ?_, ?_⟩ hv fun g hg => ?_
  · have ha : PadicHodge.res j a ∈ Gal M := ha
    have hb : PadicHodge.res j b ∈ Gal M := hb
    ext i i'
    simp [TensorProductLifting.dg, ext1_mem, ha, hb, mul_mem ha hb, Subsingleton.elim i i']
    exact congrArg Units.val (map_mul χ ⟨_, ha⟩ ⟨_, hb⟩)
  · rw [continuousOn_iff_continuous_domRestrict]
    refine continuous_matrix fun i i' => ?_
    convert hχ.comp ((hj.comp continuous_subtype_val).subtype_mk
      fun g : (Gal M).comap (PadicHodge.res j) => g.2) using 1
    funext g
    have hg : PadicHodge.res j g ∈ Gal M := g.2
    rw [Subsingleton.elim i i']
    exact (Matrix.diagonal_apply_eq _ i').trans (congrArg Units.val (ext1_mem χ hg))
  · have hg : PadicHodge.res j g ∈ Gal M := hg
    have := e ⟨_, hg⟩
    rw [← a1] at this
    simp [TensorProductLifting.dg, ext1_mem _ hg]
    exact this
end WeilDeligneTheory
end
end
section
open scoped NumberField Classical WithZeroTopology
open CharactersWithLocalConditions AutomorphyLiftingStatement NumberField IsDedekindDomain Finset Filter Topology WeilDeligneTheory.F WithZero
set_option linter.unusedSectionVars false
noncomputable section
namespace WeilDeligneTheory.R
variable {l : ℕ} [Fact l.Prime] {k : Type} [Field k] [NumberField k]
def ExtendsEmbeddingToCompletion (σ : k →+* Ql l) {v : HeightOneSpectrum (𝓞 k)} (τ : FinitePlaceCompletion v →+* Ql l) : Prop :=
  Continuous τ ∧ τ.comp (algebraMap k _) = σ
lemma ExtendsEmbeddingToCompletion.lt {σ : k →+* Ql l} {v : HeightOneSpectrum (𝓞 k)} {τ : FinitePlaceCompletion v →+* Ql l} (h : ExtendsEmbeddingToCompletion σ τ) {a : 𝓞 k}
    (ha : a ∈ v.asIdeal) : ‖σ a‖ < 1 := by
  have h1 : ‖algebraMap k (FinitePlaceCompletion v) a‖ < 1 := Valued.toNormedField.norm_lt_one_iff.2
    ((val_alg v _).trans_lt ((v.valuation_lt_one_iff_mem a).2 ha))
  have := (h.1.tendsto' 0 0 (map_zero _)).comp (tendsto_pow_atTop_nhds_zero_of_norm_lt_one h1)
  rw [← h.2]
  exact tendsto_pow_atTop_nhds_zero_iff_norm_lt_one.1 (this.congr fun n => by simp)
lemma ExtendsEmbeddingToCompletion.uniq {σ : k →+* Ql l} {v v' : HeightOneSpectrum (𝓞 k)} {τ : FinitePlaceCompletion v →+* Ql l} {τ' : FinitePlaceCompletion v' →+* Ql l}
    (h : ExtendsEmbeddingToCompletion σ τ) (h' : ExtendsEmbeddingToCompletion σ τ') (x : IdeleGroup₄ k) : τ (evI v x) = τ' (evI v' x) := by
  obtain rfl : v = v' := by
    by_contra e
    obtain ⟨a, ha, b, hb, e⟩ := Ideal.isCoprime_iff_exists.1
      (Ideal.isCoprime_iff_sup_eq.2 (v.isMaximal.coprime_of_ne v'.isMaximal fun h => e (HeightOneSpectrum.ext h)))
    have := (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt (h.lt ha) (h'.lt hb))
    rw [← map_add, ← map_add, e] at this
    simp at this
  exact dense_ext h.1 h'.1 (fun a => DFunLike.congr_fun (h.2.trans h'.2.symm) a) _
lemma norm_int (σ : k →+* Ql l) (a : 𝓞 k) : ‖σ a‖ ≤ 1 :=
  mem_padicClosureIntegers_iff_norm_le_one₂.1 (Valuation.Integers.mem_of_integral (Valuation.integer.integers (Valued.v : Valuation (Ql l) NNReal))
    (x := σ a) (map_isIntegral_int σ a.isIntegral_coe).tower_top)
lemma norm_l_lt : ‖(l : Ql l)‖ < 1 := by
  rw [← map_natCast (algebraMap ℚ_[l] (Ql l)), norm_algebraMap']; exact Padic.norm_p_lt_one
lemma exists_place (σ : k →+* Ql l) : ∃ v : HeightOneSpectrum (𝓞 k), ∀ a : 𝓞 k, a ∈ v.asIdeal ↔ ‖σ a‖ < 1 := by
  let I : Ideal (𝓞 k) :=
    { carrier := {a | ‖σ a‖ < 1}
      zero_mem' := by simp
      add_mem' := fun {a b} ha hb => by
        simpa using (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt ha hb)
      smul_mem' := fun c a ha => by
        simpa using mul_lt_one_of_nonneg_of_lt_one_right (norm_int σ c) (norm_nonneg _) ha }
  refine ⟨⟨I, ⟨fun e => by simpa [I] using (e ▸ trivial : (1 : 𝓞 k) ∈ I), fun {a b} h => ?_⟩, fun e => ?_⟩,
    fun _ => Iff.rfl⟩
  · by_contra! hn
    have h : ‖σ a‖ * ‖σ b‖ < 1 := by simpa [I] using h
    exact h.not_ge (one_le_mul_of_one_le_of_one_le (not_lt.1 hn.1) (not_lt.1 hn.2))
  · have : (l : 𝓞 k) ∈ I := by simpa [I] using norm_l_lt
    rw [e] at this
    exact (Fact.out : l.Prime).ne_zero (by simpa using this)
lemma exists_ellAdicCharacterLocal (σ : k →+* Ql l) : ∃ (v : HeightOneSpectrum (𝓞 k)) (τ : FinitePlaceCompletion v →+* Ql l), ExtendsEmbeddingToCompletion σ τ := by
  obtain ⟨v, hv⟩ := exists_place σ
  have h1 : ∀ x : k, v.valuation k x < 1 → ‖σ x‖ ≤ 1 := fun x hx => by
    obtain ⟨n, d, e⟩ := v.exists_primeCompl_mul_eq_of_integer x hx.le
    have := congrArg (fun y => ‖σ y‖) e
    have hd : 1 ≤ ‖σ (d : 𝓞 k)‖ := not_lt.1 (mt (hv _).2 d.2)
    simp only [map_mul, norm_mul] at this
    exact (le_mul_of_one_le_right (norm_nonneg _) hd).trans (this.trans_le (norm_int σ n))
  let b := Module.finBasis ℚ k
  let E := IntermediateField.adjoin ℚ_[l] (Set.range fun i => σ (b i))
  have : FiniteDimensional ℚ_[l] E := IntermediateField.finiteDimensional_adjoin fun x _ =>
    Algebra.IsIntegral.isIntegral x
  have : CompleteSpace E := FiniteDimensional.complete ℚ_[l] E
  have hE : ∀ x, σ x ∈ E := fun x => by
    rw [← b.sum_repr x, map_sum]
    refine sum_mem fun i _ => ?_
    rw [Rat.smul_def, map_mul, map_ratCast]
    exact mul_mem (SubfieldClass.ratCast_mem _ _) (IntermediateField.subset_adjoin _ _ ⟨i, rfl⟩)
  let f : WithVal (v.valuation k) →+* E := (σ.codRestrict E hE).comp (WithVal.equiv _).toRingHom
  have hf : Continuous f := by
    refine continuous_of_continuousAt_zero f (Metric.tendsto_nhds.2 fun ε hε => ?_)
    obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hε (norm_l_lt (l := l))
    have hc0 : Continuous (Valued.v : WithVal (v.valuation k) → _) :=
      Valued.continuous_valuation_of_surjective (.of_comp (g := (WithVal.equiv _).symm)
        (v.valuation_surjective k))
    have l0 : (l : k) ^ n ≠ 0 := pow_ne_zero _ (by exact_mod_cast (Fact.out : l.Prime).ne_zero)
    have v0 : v.valuation k (l ^ n) ≠ 0 := (Valuation.ne_zero_iff _).2 l0
    refine Filter.mem_of_superset ((hc0.tendsto' 0 0 (by simp))
      (WithZeroTopology.Iio_mem_nhds_zero v0)) fun x hx => ?_
    have hx : v.valuation k (WithVal.equiv _ x) < v.valuation k (l ^ n) := hx
    have := h1 (WithVal.equiv _ x / l ^ n) (by rwa [map_div₀, div_lt_one₀ (zero_lt_iff.2 v0)])
    rw [map_div₀, norm_div, map_pow, norm_pow, map_natCast, div_le_one (pow_pos norm_l_pos _)] at this
    rw [Set.mem_ofPred_eq, map_zero, dist_zero_right]
    exact this.trans_lt hn
  exact ⟨v, E.val.toRingHom.comp ((UniformSpace.Completion.extensionHom f hf).comp
    (HeightOneSpectrum.adicCompletion.equiv k v).toRingHom),
    continuous_subtype_val.comp (UniformSpace.Completion.continuous_extension.comp
    (HeightOneSpectrum.adicCompletion.continuous_toCompletion k v)),
    RingHom.ext fun e => congrArg Subtype.val (UniformSpace.Completion.extensionHom_coe f hf ((WithVal.equiv _).symm e))⟩
def lAt (σ : k →+* Ql l) : IdeleGroup₄ k →* (Ql l)ˣ :=
  (Units.map (exists_ellAdicCharacterLocal σ).choose_spec.choose.toMonoidHom).comp (evI _)
lemma ExtendsEmbeddingToCompletion.lAt {σ : k →+* Ql l} {v : HeightOneSpectrum (𝓞 k)} {τ : FinitePlaceCompletion v →+* Ql l} (h : ExtendsEmbeddingToCompletion σ τ) (x : IdeleGroup₄ k) :
    (lAt σ x : Ql l) = τ (evI v x) := (exists_ellAdicCharacterLocal σ).choose_spec.choose_spec.uniq h x
lemma lAt_principal (σ : k →+* Ql l) (u : kˣ) : (lAt σ (principalIdele₄ k u) : Ql l) = σ u :=
  DFunLike.congr_fun (exists_ellAdicCharacterLocal σ).choose_spec.choose_spec.2 (u : k)
lemma lAt_inf (σ : k →+* Ql l) (x) : lAt σ (x, 1) = 1 := by simp [lAt, ideleComponent_infinite_eq_one₂]
lemma embeddingCharacter_localIdele_eq_one_of_not_mem (σ : k →+* Ql l) {v : HeightOneSpectrum (𝓞 k)} (hv : (l : 𝓞 k) ∉ v.asIdeal) (b) :
    lAt σ (atF v b) = 1 := by
  obtain ⟨w, τ, h⟩ := exists_ellAdicCharacterLocal σ
  ext
  rw [h.lAt, (localIdele_spec v b).ne, Units.val_one, map_one, Units.val_one]
  rintro rfl
  obtain ⟨a, c, hc, e⟩ := w.isMaximal.exists_inv hv
  have := (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt (show ‖σ (a * l : 𝓞 k)‖ < 1 by
    simpa using mul_lt_one_of_nonneg_of_lt_one_right (norm_int σ a) (norm_nonneg _) norm_l_lt) (h.lt hc))
  rw [← map_add, ← map_add, e] at this
  simp at this
lemma algebraicCharacter_eq_prod_embedding_zpow {S : ∀ v : HeightOneSpectrum (𝓞 k), Finset (FinitePlaceCompletion v →+* Ql l)} {n : ∀ v, (FinitePlaceCompletion v →+* Ql l) → ℤ}
    (h : ∀ v ∈ PlacesOverPrime₅ k l, ∀ τ ∈ S v, Continuous τ) (x : IdeleGroup₄ k) : locallyAlgebraicCharacter S n x = ∏ σ, lAt σ x ^ algN S n σ := by
  have z : ∀ (y : (Ql l)ˣ) {I : Type} (s : Finset I) (f : I → ℤ), y ^ ∑ i ∈ s, f i = ∏ i ∈ s, y ^ f i :=
    fun y I s f => by
      induction s using Finset.induction_on with
      | empty => simp
      | insert a s h ih => rw [sum_insert h, prod_insert h, zpow_add, ih]
  ext
  simp only [coe_algebraicCharacter_eq_prod, algN, z, Units.coe_prod, Units.val_zpow_eq_zpow_val]
  rw [Finset.prod_comm]
  refine prod_congr rfl fun v hv => ?_
  rw [← prod_fiberwise (S v) fun τ => τ.comp (algebraMap k _)]
  refine prod_congr rfl fun σ _ => prod_congr rfl fun τ hτ => ?_
  rw [ExtendsEmbeddingToCompletion.lAt ⟨h v hv τ (mem_filter.1 hτ).1, (mem_filter.1 hτ).2⟩]
open InfinitePlace in
def archimedeanComponentAt (τ : k →+* ℂ) : IdeleGroup₄ k →* ℂˣ :=
  (if h : (mk τ).IsReal then (Units.map Complex.ofRealHom.toMonoidHom).comp
      ((Pi.evalMonoidHom _ ⟨mk τ, h⟩).comp (MonoidHom.fst _ _))
    else (Units.map (if (mk τ).embedding = τ then RingHom.id ℂ else starRingEnd ℂ).toMonoidHom).comp
      ((Pi.evalMonoidHom _ ⟨mk τ, not_isReal_iff_isComplex.1 h⟩).comp (MonoidHom.snd _ _))).comp (MonoidHom.fst _ _)
lemma iAt_fin (τ : k →+* ℂ) {x : IdeleGroup₄ k} (h : x.1 = 1) : archimedeanComponentAt τ x = 1 := by
  rw [archimedeanComponentAt, MonoidHom.comp_apply, MonoidHom.coe_fst, h, map_one]
lemma iAt_cont (τ : k →+* ℂ) : Continuous (archimedeanComponentAt τ) := by
  unfold archimedeanComponentAt
  split_ifs
  · exact (Continuous.units_map _ Complex.continuous_ofReal).comp
      ((continuous_apply _).comp (continuous_fst.comp continuous_fst))
  · exact (Continuous.units_map _ continuous_id).comp
      ((continuous_apply _).comp (continuous_snd.comp continuous_fst))
  · exact (Continuous.units_map _ Complex.continuous_conj).comp
      ((continuous_apply _).comp (continuous_snd.comp continuous_fst))
open InfinitePlace in
lemma archimedeanComponentAt_principal (τ : k →+* ℂ) (u : kˣ) : (archimedeanComponentAt τ (principalIdele₄ k u) : ℂ) = τ u := by
  unfold archimedeanComponentAt
  split_ifs with h1 h2
  · exact (embedding_of_isReal_apply h1 _).trans
      (DFunLike.congr_fun (embedding_mk_eq_of_isReal (isReal_mk_iff.1 h1)) _)
  · exact DFunLike.congr_fun h2 _
  · change starRingEnd ℂ ((mk τ).embedding u) = _
    rw [(embedding_mk_eq τ).resolve_left h2]; simp
end WeilDeligneTheory.R
end
end
section
open scoped NumberField Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement NumberField IsDedekindDomain Finset Filter Topology WeilDeligneTheory.F WithZero
set_option linter.unusedSectionVars false
noncomputable section
namespace WeilDeligneTheory.R
variable {l : ℕ} [Fact l.Prime] {k : Fld} [NumberField k] {χ : Gal k →* (Ql l)ˣ}
lemma open_ker {M : Type} [Group M] [TopologicalSpace M] {ν : M →* (Ql l)ˣ} (h : Continuous ν) {U : Set M}
    (hU : U ∈ 𝓝 1) {c : ℕ} (c0 : 0 < c) (e : ∀ a ∈ U, ν a ^ c = 1) : ∀ᶠ a in 𝓝 1, ν a = 1 := by
  have : NeZero c := ⟨c0.ne'⟩
  have f : ((rootsOfUnity c (Ql l) : Set (Ql l)ˣ) \ {1}).Finite :=
    Set.Finite.sdiff (inferInstanceAs (Finite (rootsOfUnity c (Ql l))))
  filter_upwards [hU, (f.isClosed.isOpen_compl.preimage h).mem_nhds (x := 1) (by simp)] with a ha hb
  by_contra hn
  exact hb ⟨e a ha, hn⟩
theorem alg_lc (hc : CFT) (hA : LocAlg) (hX : PadicHodge.T.Trans l) (h : Continuous χ) (ht : PadicHodge.isHodgeTateAboveEll k (r1 (ext1 χ))) :
    ∃ (a : (k →+* Ql l) → ℤ) (c : ℕ), 0 < c ∧ (∀ x ∈ IdelesUnitOutside₂ ∅, (hecke k χ x * ∏ σ, lAt σ x ^ a σ) ^ c = 1) ∧
      ∀ᶠ x in 𝓝 1, hecke k χ x * ∏ σ, lAt σ x ^ a σ = 1 := by
  obtain ⟨S, n, h1, c, c0, e⟩ := alg_l hc hA hX h ht
  have q : ∀ x, hecke k χ x * ∏ σ, lAt σ x ^ (-algN S n σ) = (hecke k χ / locallyAlgebraicCharacter S n) x := fun x => by
    simp [algebraicCharacter_eq_prod_embedding_zpow h1, div_eq_mul_inv]
  refine ⟨fun σ => -algN S n σ, c, c0, fun x hx => by rw [q]; exact e x hx, ?_⟩
  simp only [q]
  exact open_ker (((hecke' hc weil).spec k _ χ h).1.div' (continuous_algebraicCharacter h1)) ((isOpen_idelesUnitOutside ∅).mem_nhds (one_mem _)) c0 e
end WeilDeligneTheory.R
namespace WeilDeligneTheory
open WeilDeligneTheory.R
theorem algHecke (hc : CFT) (hA : LocAlg) {l : ℕ} [Fact l.Prime] (hX : PadicHodge.T.Trans l) (ι : Ql l ≃+* ℂ) {k : Fld}
    [NumberField k] {χ : Gal k →* (Ql l)ˣ} (h : Continuous χ) (ht : PadicHodge.isHodgeTateAboveEll k (r1 (ext1 χ))) :
    ∃ (η : IdeleGroup₄ k →* ℂˣ) (a : (k →+* ℂ) → ℤ), Continuous η ∧ (∀ u, η (principalIdele₄ k u) = 1) ∧
      (∀ x, ι (hecke k χ x * ∏ τ : k →+* ℂ, lAt (ι.symm.toRingHom.comp τ) x ^ a τ : (Ql l)ˣ) =
        (η x * ∏ τ, archimedeanComponentAt τ x ^ a τ : ℂˣ)) ∧
      (∀ x : IdeleGroup₄ k, x.2 = 1 → (∀ w, 0 < (x.1.1 w : ℝ)) → η x = ∏ τ, archimedeanComponentAt τ x ^ (-a τ)) ∧
      (∀ v : HeightOneSpectrum (𝓞 k), (l : 𝓞 k) ∉ v.asIdeal → ∀ b, (η (atF v b) : ℂ) = ι (hecke k χ (atF v b))) ∧
      (∀ (P : Ideal Zb) v hP ho, (l : Zb) ∉ P → ∀ (w : WW k P) (g : Gal k), (g : G) = w →
        (η (atF v (weilReciprocityMap ⟨k, inferInstance, v, P, hP, ho⟩ w)) : ℂ) = ι (χ g)) ∧
      ∃ wt, ∀ τ, a τ + a (ComplexEmbedding.conjugate τ) = wt := by
  obtain ⟨a, c, c0, e1, e2⟩ := alg_lc hc hA hX h ht
  let ε : (k →+* ℂ) ≃ (k →+* Ql l) :=
    ⟨fun τ => ι.symm.toRingHom.comp τ, fun σ => ι.toRingHom.comp σ, fun τ => by ext; simp, fun σ => by ext; simp⟩
  let ν : IdeleGroup₄ k →* ℂˣ := (Units.map ι.toRingHom.toMonoidHom).comp (hecke k χ * ∏ τ, lAt (ε τ) ^ a (ε τ))
  have hν : ∀ x, (ν x : ℂ) = ι (hecke k χ x * ∏ τ, lAt (ε τ) x ^ a (ε τ) : (Ql l)ˣ) := fun x => by simp [ν]
  have hs : ∀ x, ∏ τ, lAt (ε τ) x ^ a (ε τ) = ∏ σ, lAt σ x ^ a σ := fun x => ε.prod_comp fun σ => lAt σ x ^ a σ
  let η : IdeleGroup₄ k →* ℂˣ := ν * ∏ τ, archimedeanComponentAt τ ^ (-a (ε τ))
  have hη : ∀ x, η x = ν x * ∏ τ, archimedeanComponentAt τ x ^ (-a (ε τ)) := fun x => by simp [η]
  have hp := ((hecke' hc weil).spec k _ χ h).2.1
  have pr : ∀ u, (ν (principalIdele₄ k u) : ℂ) = ∏ τ : k →+* ℂ, τ u ^ a (ε τ) := fun u => by
    simp [hν, hp, lAt_principal, ε]
  have off : ∀ v : HeightOneSpectrum (𝓞 k), (l : 𝓞 k) ∉ v.asIdeal → ∀ b,
      (η (atF v b) : ℂ) = ι (hecke k χ (atF v b)) := fun v hv b => by
    simp [hη, hν, iAt_fin _ (localIdele_fst₃ v b), embeddingCharacter_localIdele_eq_one_of_not_mem _ hv]
  refine ⟨η, fun τ => a (ε τ), ?_, fun u => ?_, fun x => ?_, fun ⟨⟨x, z⟩, y⟩ hy hx => ?_, off,
    fun P v hP ho hl w g e => ?_, ?_⟩
  · rw [show ⇑η = _ from funext hη]
    exact (cont_of_ker ν e2 fun x hx => Units.ext (by rw [hν, hs, hx]; simp)).mul
      (continuous_finsetProd _ fun τ _ => (iAt_cont τ).zpow _)
  · ext
    rw [hη, Units.val_mul, pr, Units.coe_prod, ← prod_mul_distrib]
    exact prod_eq_one fun τ _ => by
      rw [Units.val_zpow_eq_zpow_val, archimedeanComponentAt_principal, zpow_neg, mul_inv_cancel₀ (zpow_ne_zero _ (by simp))]
  · rw [hη, mul_assoc, ← prod_mul_distrib]; simp [hν, ε]
  · obtain rfl : y = 1 := hy
    obtain ⟨h1, h2⟩ := hecke_inf hc.gr k h
    let i : ({w : InfinitePlace k // w.IsReal} → ℝˣ) →* IdeleGroup₄ k := (MonoidHom.inl _ _).comp (MonoidHom.inl _ _)
    have : hecke k χ ((x, z), 1) = 1 := by
      rw [show (((x, z), 1) : IdeleGroup₄ k) = i x * ((1, z), 1) by simp [i], map_mul, h2, mul_one,
        ← univ_prod_mulSingle x, map_prod, map_prod]
      exact prod_eq_one fun v _ => (h1 v _).1 (hx v)
    rw [hη, show ν ((x, z), 1) = 1 from Units.ext (by simp [hν, this, lAt_inf]), one_mul]
  · rw [off v (mt (mem_over ho).2 hl), loc_rec hc h, ← e, ext1_coe]
  · have := dirichlet_card_mul_add_conjugate_eq_two_mul_sum (fun τ => a (ε τ) * c) fun u => by
      have := congrArg (fun y : (Ql l)ˣ => ι y) (e1 _ (principalIdele_unit_mem_idelesUnitOutside_empty u))
      simp only [← hs, Units.val_pow_eq_pow_val, map_pow, ← hν, pr, ← prod_pow] at this
      simpa [zpow_mul] using this
    obtain ⟨τ₀⟩ : Nonempty (k →+* ℂ) := inferInstance
    refine ⟨a (ε τ₀) + a (ε (ComplexEmbedding.conjugate τ₀)), fun τ => ?_⟩
    have := mul_left_cancel₀ (by exact_mod_cast Fintype.card_ne_zero) ((this τ).trans (this τ₀).symm)
    rw [← add_mul, ← add_mul] at this
    exact mul_right_cancel₀ (by exact_mod_cast c0.ne') this
end WeilDeligneTheory
end
end
section
open scoped NumberField Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement NumberField IsDedekindDomain Filter Topology WeilDeligneTheory.F WeilDeligneTheory.R
set_option linter.unusedSectionVars false
noncomputable section
namespace WeilDeligneTheory.A
variable {l : ℕ} [Fact l.Prime]
theorem ext_hom {A B : Type} [CommGroup A] [CommGroup B] (f : B →* A) (g : B →* (Ql l)ˣ) (h : f.ker ≤ g.ker) :
    ∃ χ : A →* (Ql l)ˣ, ∀ b, χ (f b) = g b := by
  let _ : DivisibleBy (Additive (Ql l)ˣ) ℕ := divisibleByOfSMulRightSurj _ _ fun {n} hn a => by
    obtain ⟨z, hz⟩ := IsAlgClosed.exists_pow_nat_eq (a.toMul : Ql l) (Nat.pos_of_ne_zero hn)
    have : z ≠ 0 := by rintro rfl; exact a.toMul.ne_zero (by rw [← hz, zero_pow hn])
    exact ⟨Additive.ofMul (Units.mk0 z this), Additive.toMul.injective (Units.ext (by simpa using hz))⟩
  let _ := AddGroup.divisibleByIntOfDivisibleByNat (Additive (Ql l)ˣ)
  obtain ⟨χ, e⟩ := (Module.Baer.of_divisible (Additive (Ql l)ˣ)).extension_property_addMonoidHom
    (QuotientGroup.kerLift f).toAdditive (QuotientGroup.kerLift_injective f)
    (QuotientGroup.lift f.ker g h).toAdditive
  exact ⟨χ.toMultiplicativeRight.comp (MonoidHom.id _) , fun b => DFunLike.congr_fun e (Additive.ofMul (b : B ⧸ f.ker))⟩
theorem small_sub {s : Set (Ql l)ˣ} (hs : s ∈ 𝓝 1) : ∃ B : Subgroup (Ql l)ˣ, IsOpen (B : Set (Ql l)ˣ) ∧
    (B : Set (Ql l)ˣ) ⊆ s := by
  rw [Units.isEmbedding_val₀.nhds_eq_comap, mem_comap] at hs
  obtain ⟨t, ht, h⟩ := hs
  obtain ⟨ε, e0, he⟩ := Metric.mem_nhds_iff.1 ht
  have n1 : ∀ a : Ql l, ‖a - 1‖ < min ε 1 → ‖a‖ = 1 := fun a ha => by
    have := IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm (x := a - 1) (y := 1)
      (by rw [norm_one]; exact (ha.trans_le (min_le_right _ _)).ne)
    rwa [sub_add_cancel, norm_one, max_eq_right (ha.le.trans (min_le_right _ _))] at this
  refine ⟨⟨⟨⟨{a | ‖(a : Ql l) - 1‖ < min ε 1}, fun {a b} ha hb => ?_⟩, by simpa⟩, fun {a} ha => ?_⟩,
    isOpen_lt (f := fun a : (Ql l)ˣ => ‖(a : Ql l) - 1‖) (by fun_prop) continuous_const, fun a ha => h (he (mem_ball_iff_norm.2 (lt_min_iff.1 ha).1))⟩
  · change ‖((a * b : (Ql l)ˣ) : Ql l) - 1‖ < _
    rw [show ((a * b : (Ql l)ˣ) : Ql l) - 1 = a * (b - 1) + (a - 1) by push_cast; ring]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt (by rwa [norm_mul, n1 a ha, one_mul]) ha)
  · change ‖((a⁻¹ : (Ql l)ˣ) : Ql l) - 1‖ < _
    rw [show ((a⁻¹ : (Ql l)ˣ) : Ql l) - 1 = -((a : Ql l)⁻¹ * (a - 1)) by simp [mul_sub], norm_neg, norm_mul,
      norm_inv, n1 a ha]
    simpa using ha
section
variable {k : Type} [Field k] [NumberField k]
theorem cpt_int : IsCompact {x : FiniteAdeleRing (𝓞 k) k | ∀ v, Valued.v (x v) ≤ 1} := by
  have c := (RestrictedProduct.isEmbedding_structureMap
    (R := fun v : HeightOneSpectrum (𝓞 k) => v.adicCompletion k)
    (A := fun v => (v.adicCompletionIntegers k : Set (v.adicCompletion k))) (𝓕 := cofinite)).continuous
  have : ∀ v : HeightOneSpectrum (𝓞 k), CompactSpace (v.adicCompletionIntegers k : Set (v.adicCompletion k)) :=
    fun v => isCompact_iff_compactSpace.1 (compact_O v)
  have e : {x : FiniteAdeleRing (𝓞 k) k | ∀ v, Valued.v (x v) ≤ 1} = Set.range (RestrictedProduct.structureMap
      (fun v : HeightOneSpectrum (𝓞 k) => v.adicCompletion k)
      (fun v => (v.adicCompletionIntegers k : Set (v.adicCompletion k))) cofinite) :=
    Set.ext fun x => ⟨fun h => ⟨fun v => ⟨x v, h v⟩, rfl⟩, fun ⟨y, e⟩ v => e ▸ (y v).2⟩
  exact e ▸ isCompact_range c
theorem cpt_cov [IsCMField k] : ∃ C : Set (IdeleGroup₄ k), IsCompact C ∧
    ∀ a, ∃ c ∈ C, ∃ u x, a = c * (principalIdele₄ k u * (x, 1)) := by
  obtain ⟨X, hX⟩ := idele_fin (E := k)
  have : T2Space (FiniteAdeleRing (𝓞 k) k) := inferInstanceAs (T2Space (RestrictedProduct _ _ _))
  have h : IsCompact {c : (FiniteAdeleRing (𝓞 k) k)ˣ | (∀ v, Valued.v (c.val v) ≤ 1) ∧
      ∀ v, Valued.v ((c⁻¹).val v) ≤ 1} :=
    (((Homeomorph.refl _).prodCongr MulOpposite.opHomeomorph.symm).isClosedEmbedding.comp
      Units.isClosedEmbedding_embedProduct).isCompact_preimage (cpt_int.prod cpt_int)
  refine ⟨_, (h.prod X.finite_toSet.isCompact).image (f := fun p => ((1, p.1 * p.2) : IdeleGroup₄ k)) (by fun_prop),
    fun a => ?_⟩
  obtain ⟨z, hz, u, e⟩ := hX a.2
  refine ⟨_, ⟨(_, z), ⟨⟨fun v => (e v).le, fun v => ?_⟩, hz⟩, rfl⟩, u, (principalIdele₄ k u).1⁻¹ * a.1, Prod.ext (by simp) ?_⟩
  · exact ((map_inv (vl v) _).trans (by rw [e v, inv_one])).le
  · change a.2 = _ * z * (FiniteAdeleRing.unitEmbedding (𝓞 k) k u * 1)
    simp [mul_comm, mul_left_comm]
end
variable {k : Fld} [NumberField k]
theorem dense_phi (hc : CFT) {Z : Set (Ab (Gal k))} (hZ : IsClosed Z) (h : ∀ a, globalArtinMap₂ k a ∈ Z) (g : Gal k) :
    toAb g ∈ Z := by
  by_contra hn
  have h2 : (toAb ⁻¹' Zᶜ : Set (Gal k)) ∈ 𝓝 g := (hZ.isOpen_compl.preimage (cont_toAb _)).mem_nhds hn
  rw [nhds_subtype_eq_comap, mem_comap] at h2
  obtain ⟨t, ht, h2⟩ := h2
  obtain ⟨N, hN, h3⟩ := (krullTopology_mem_nhds_one_iff ℚ Qb _).1
    ((continuous_const_mul (g : G)).tendsto' 1 g (mul_one _) ht)
  let C := (commutator (Gal k)).topologicalClosure
  let V := (C ⊔ (Gal N).subgroupOf (Gal k)).map (Gal k).subtype
  obtain ⟨L, hL, l1, l2, l3⟩ := exists_fld' (V := V) (N := N) le_rfl (Subgroup.map_subtype_le _)
    fun a ha => ⟨⟨a, ha.1⟩, Subgroup.mem_sup_right ha.2, rfl⟩
  obtain ⟨a, g', e, m⟩ := ((hc.gr k).2.2 L ⟨l1, hL, fun a ha b hb => l2
    ⟨_, Subgroup.mem_sup_left ((QuotientGroup.eq_one_iff _).1 (toAb_comm ⟨a, ha⟩ ⟨b, hb⟩)), rfl⟩⟩).2 g
  obtain ⟨y, hy, e'⟩ := l3 ⊤ le_top inf_le_right ⟨trivial, m⟩
  obtain ⟨c, hc', n, hn', rfl⟩ := Subgroup.mem_sup_of_normal_left.1 hy
  have e2 : g * n⁻¹ = g' * c := by
    have : c * n = g'⁻¹ * g := Subtype.ext e'
    rw [mul_inv_eq_iff_eq_mul, mul_assoc, this, mul_inv_cancel_left]
  refine h2 (a := g * n⁻¹) (h3 (inv_mem hn' : (n : G)⁻¹ ∈ Gal N)) ?_
  rw [e2, toAb_mul, show toAb c = 1 from (QuotientGroup.eq_one_iff _).2 hc', mul_one, ← e]
  exact h a
theorem phi_inf (hc : CFT) [IsCMField k] (x) : globalArtinMap₂ k (x, 1) = 1 := by
  have : IsEmpty {w : InfinitePlace k // w.IsReal} :=
    ⟨fun w => InfinitePlace.not_isReal_iff_isComplex.2 (IsTotallyComplex.isComplex _) w.2⟩
  obtain ⟨x, z⟩ := x
  rw [Subsingleton.elim x 1]
  exact (globalArtinMap_spec₂ hc.gr k).2.2.2 z
theorem phi_surj (hc : CFT) [IsCMField k] (g : Gal k) : ∃ a, globalArtinMap₂ k a = toAb g := by
  obtain ⟨C, c1, c2⟩ := cpt_cov (k := k)
  obtain ⟨a, -, e⟩ := dense_phi hc (c1.image (globalArtinMap_spec₂ hc.gr k).1).isClosed (fun a => by
    obtain ⟨c, hc', u, x, rfl⟩ := c2 a
    exact ⟨c, hc', by rw [map_mul, map_mul, phi_inf hc, (hc.gr k).2.1, mul_one, mul_one]⟩) g
  exact ⟨a, e⟩
theorem gal_of_hecke (hc : CFT) [IsCMField k] (μ : IdeleGroup₄ k →* (Ql l)ˣ) (h : Continuous μ)
    (h1 : ∀ u, μ (principalIdele₄ k u) = 1) (h2 : ∀ x, μ (x, 1) = 1) :
    ∃ θ : Gal k →* (Ql l)ˣ, Continuous θ ∧ hecke k θ = μ := by
  obtain ⟨C, c1, c2⟩ := cpt_cov (k := k)
  have key : ∀ s ∈ 𝓝 (1 : (Ql l)ˣ), ∃ N : Fld, FiniteDimensional ℚ N ∧
      ∀ a (g : Gal k), globalArtinMap₂ k a = toAb g → (g : G) ∈ Gal N → (μ a)⁻¹ ∈ s := fun s hs => by
    obtain ⟨B, b1, b2⟩ := small_sub hs
    let W := B.comap μ
    have o : IsOpen (W : Set (IdeleGroup₄ k)) := b1.preimage h
    have := QuotientGroup.discreteTopology o
    have : Finite (IdeleGroup₄ k ⧸ W) := Set.finite_univ_iff.1
      ((c1.image QuotientGroup.continuous_mk).finite_of_discrete.subset fun q _ => by
        obtain ⟨a, rfl⟩ := QuotientGroup.mk_surjective q
        obtain ⟨c, hc', u, x, rfl⟩ := c2 a
        exact ⟨c, hc', QuotientGroup.eq.2 (by simp [W, h1, h2])⟩)
    obtain ⟨χ, N, hN, e1, -, e2, -⟩ := exists_gal (k := k) (A := IdeleGroup₄ k ⧸ W) (hecke' hc weil) (QuotientGroup.mk' W)
      ((QuotientGroup.ker_mk' W).symm ▸ o)
      fun u => (QuotientGroup.eq_one_iff (N := W) (principalIdele₄ k u)).2 (by simp [W, h1])
    refine ⟨N, hN, fun a g e hg => b2 (inv_mem ?_)⟩
    have := e2 a g e
    rw [e1 g hg, inv_one] at this
    exact (QuotientGroup.eq_one_iff (N := W) a).1 this
  have k1 : ∀ a b, globalArtinMap₂ k a = globalArtinMap₂ k b → μ a = μ b := fun a b e => by
    by_contra hn
    obtain ⟨N, -, hN⟩ := key {(μ a)⁻¹ * μ b}ᶜ (isOpen_compl_singleton.mem_nhds
      fun e => hn (inv_mul_eq_one.1 (Eq.symm e)))
    exact hN (b⁻¹ * a) 1 (by simp [e, toAb_one]) (one_mem _) (by simp)
  choose a ha using phi_surj (k := k) hc
  refine ⟨MonoidHom.mk' (fun g => (μ (a g))⁻¹) fun s t => ?_, continuous_of_continuousAt_one _ fun s hs => ?_,
    hecke_eq fun b g eb => ?_⟩
  · rw [← mul_inv, ← map_mul, k1 _ (a s * a t) (by rw [map_mul, ha, ha, ha]; rfl)]
  · rw [map_one] at hs
    obtain ⟨N, _, hN⟩ := key s hs
    exact Filter.mem_map.2 (mem_of_superset (((isOpen_Gal N).preimage continuous_subtype_val).mem_nhds
      (one_mem (Gal N))) fun g hg => hN _ g (ha g) hg)
  · exact (k1 _ _ (eb.trans (ha g).symm)).trans (inv_inv _).symm
theorem eq_one_of_loc (hc : CFT) [IsCMField k] {ρ : Gal k →* (Ql l)ˣ} (h : Continuous ρ)
    (e : ∀ (v : HeightOneSpectrum (𝓞 k)) (P : Ideal Zb), P.IsMaximal → P.under (𝓞 k) = v.asIdeal →
      ∀ g : Gal k, (g : G) ∈ WW k P → ρ g = 1) (g) : ρ g = 1 := by
  obtain ⟨a, ha⟩ := phi_surj hc g
  have := prod_formula ((hecke' hc weil).spec k _ ρ h).1 ∅ (a := a)
    (by simpa using hecke_spec h _ 1 (phi_inf hc a.1)) fun v _ => by
      obtain ⟨P, hP, ho⟩ := exists_over k v
      obtain ⟨w, hw⟩ := rec_surj hc ⟨k, inferInstance, v, P, hP, ho⟩ (evI v a)
      rw [← hw, loc_rec hc h, ext1_mem _ (loc_le (weilGroup_le_loc w.2))]
      exact e v P hP ho _ w.2
  simpa [hecke_spec h a g ha] using this
end WeilDeligneTheory.A
end
end
section
namespace WeilDeligneTheory
theorem serre_of_hodgeTateCompatible (hc : CFT) (hch : CharactersWithLocalConditions.Chebotarev) (hA : LocAlg) (hT : ∀ l [Fact l.Prime], PadicHodge.T.Tate l)
    (hX : ∀ l [Fact l.Prime], PadicHodge.T.Trans l) (hL : ∀ l [Fact l.Prime], PadicHodge.T.HodgeTateDeRhamProperties l) {R : Rest} (hR : HodgeTateCompatible R) :
    GaloisComparison.Serre (world R) := serre hc hch hA hT hX hL hR
end WeilDeligneTheory
end
section
open scoped NumberField Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement IsDedekindDomain NumberField Filter Topology WithZero WeilDeligneTheory.F
noncomputable section
namespace WeilDeligneTheory.B
lemma extend_div {M K A : Type} [CommGroup M] [CommGroup K] [CommGroup A]
    (hA : ∀ n : ℕ, n ≠ 0 → Function.Surjective fun a : A => a ^ n) (f : K →* M) (l : K →* A)
    (h : f.ker ≤ l.ker) : ∃ μ : M →* A, ∀ u, μ (f u) = l u := by
  let _ : DivisibleBy (Additive A) ℕ := divisibleByOfSMulRightSurj _ _ fun {n} hn a => hA n hn a
  let _ := AddGroup.divisibleByIntOfDivisibleByNat (Additive A)
  let l' : f.range →* A := f.rangeRestrict.liftOfSurjective f.rangeRestrict_surjective
    ⟨l, by rwa [MonoidHom.ker_rangeRestrict]⟩
  obtain ⟨χ, e⟩ := (Module.Baer.of_divisible (Additive A)).extension_property_addMonoidHom
    (MonoidHom.toAdditive f.range.subtype) Subtype.val_injective (MonoidHom.toAdditive l')
  exact ⟨MonoidHom.toAdditive.symm χ, fun u => (DFunLike.congr_fun e (f.rangeRestrict u)).trans
    (show l' (f.rangeRestrict u) = l u from MonoidHom.liftOfRightInverse_comp_apply _ _ _ _ u)⟩

variable {k : Type} [Field k] [NumberField k]
def U1 (v : HeightOneSpectrum (𝓞 k)) : Subgroup (v.adicCompletion k)ˣ where
  carrier := {b | Valued.v ((b : v.adicCompletion k) - 1) < 1}
  one_mem' := by simp
  mul_mem' h h' := by simpa using v_mul h h'
  inv_mem' h := by simpa using v_inv h
lemma open_U1 (v : HeightOneSpectrum (𝓞 k)) : IsOpen (U1 v : Set (v.adicCompletion k)ˣ) := by
  refine Subgroup.isOpen_of_mem_nhds _ (g := 1) ?_
  have : {x : v.adicCompletion k | Valued.v x < 1} ∈ 𝓝 0 :=
    Valued.mem_nhds_zero.2 ⟨1, fun x hx => by simpa using hx⟩
  exact (show Continuous fun b : (v.adicCompletion k)ˣ => (b : v.adicCompletion k) - 1 by
    fun_prop).continuousAt.preimage_mem_nhds (x := 1) (by simpa using this)
lemma fin_order {A : Type} [CommGroup A] (μ : IdeleGroup₄ k →* A) (ho : IsOpen (μ.ker : Set (IdeleGroup₄ k)))
    (hp : ∀ u, μ (principalIdele₄ k u) = 1) {c : ℕ}
    (hc : 0 < c) (h : ∀ a ∈ IdelesUnitOutside₂ (k := k) ∅, μ a ^ c = 1) : ∃ N, 0 < N ∧ ∀ a, μ a ^ N = 1 := by
  obtain ⟨m, m0, hm⟩ := R.exists_gen (k := k)
  refine ⟨m * c, by positivity, fun a => R.mem_of_loc (Z := ((powMonoidHom (m * c)).comp μ).ker)
    (Subgroup.isClosed_of_isOpen _ (Subgroup.isOpen_mono (fun x hx => by
      simp [MonoidHom.mem_ker.1 hx]) ho)) ?_ fun w => ?_⟩
  · change μ _ ^ _ = 1
    rw [pow_mul', h _ (mem_idelesUnitOutside₂.2 fun w _ => by rw [ideleComponent_infinite_eq_one₂]; simp), one_pow]
  · obtain ⟨π, p1, p2, -⟩ := hm w
    generalize evI w a = b
    have hb : Valued.v (b : FinitePlaceCompletion w) ≠ 0 := by simp
    have := h (R.atF w b ^ m * principalIdele₄ k π ^ (log (Valued.v (b : FinitePlaceCompletion w)))) (mem_idelesUnitOutside₂.2 fun v _ => by
      rw [map_mul, map_pow, map_zpow, Units.val_mul, map_mul, Units.val_pow_eq_pow_val, map_pow,
        Units.val_zpow_eq_zpow_val, map_zpow₀]
      by_cases e : v = w
      · subst e
        rw [p1, (R.localIdele_spec v b).self]
        conv_lhs => lhs; rw [← exp_log hb]
        rw [← WithZero.exp_nsmul, ← WithZero.exp_zsmul, ← WithZero.exp_add]; simp [mul_comm]
      · rw [p2 v e, (R.localIdele_spec w b).ne e]; simp)
    rwa [map_mul, map_zpow, hp, one_zpow, mul_one, map_pow, ← pow_mul] at this
end WeilDeligneTheory.B

namespace WeilDeligneTheory
open B
theorem exists_hecke_character_extension_finite_order (hC : Chebotarev) (k : Fld) [NumberField k] (S : Finset (HeightOneSpectrum (𝓞 k)))
    {A : Type} [CommGroup A] (hA : ∀ n : ℕ, n ≠ 0 → Function.Surjective fun a : A => a ^ n)
    (l : IdeleGroup₄ k →* A) (hl : IsOpen (l.ker : Set (IdeleGroup₄ k))) {n : ℕ} (hn : 0 < n) (h : ∀ a, l a ^ n = 1) :
    ∃ (μ : IdeleGroup₄ k →* A) (T : Finset (HeightOneSpectrum (𝓞 k))), Disjoint T S ∧
      IsOpen (μ.ker : Set (IdeleGroup₄ k)) ∧ (∀ u, μ (principalIdele₄ k u) = 1) ∧ (∃ N, 0 < N ∧ ∀ a, μ a ^ N = 1) ∧
      (∀ a ∈ IdelesUnitOutside₂ (S : Set _), (∀ t ∈ T, evI t a ∈ U1 t) → μ a = l a) ∧
      ∀ a, (∀ v ∉ S, evI v a = 1) → μ a = l a := by
  obtain ⟨T, hd, hT⟩ := chevalley hC k S S n hn
  let U : Subgroup (IdeleGroup₄ k) := IdelesUnitOutside₂ (S : Set _) ⊓ ⨅ t, ⨅ _ : t ∈ T, (U1 t).comap (evI t)
  have mU : ∀ a, a ∈ U ↔ a ∈ IdelesUnitOutside₂ (S : Set _) ∧ ∀ t ∈ T, evI t a ∈ U1 t := fun a => by
    simp only [U, Subgroup.mem_inf, Subgroup.mem_iInf]; rfl
  obtain ⟨μ, hμ⟩ := extend_div hA (U.subtype.coprod (principalIdele₄ k))
    ((l.comp U.subtype).comp (MonoidHom.fst _ kˣ)) (by
    rintro ⟨b, u⟩ hz
    have e : (b : IdeleGroup₄ k) = principalIdele₄ k u⁻¹ := by
      rw [map_inv]; exact eq_inv_of_mul_eq_one_left hz
    obtain ⟨h1, h2⟩ := (mU _).1 (e ▸ b.2)
    obtain ⟨w, -, hw⟩ := hT u⁻¹ (fun v hv => (val_alg v _).symm.trans (mem_idelesUnitOutside₂.1 h1 v hv)) fun t ht => by
      rw [← val_alg, map_sub, map_one]; have := h2 t ht; rw [ideleComponent_principalIdele₂] at this; exact this
    change l b = 1
    rw [e, hw, map_pow, map_pow, h])
  have hU : ∀ a ∈ IdelesUnitOutside₂ (S : Set _), (∀ t ∈ T, evI t a ∈ U1 t) → μ a = l a := fun a a1 a2 => by
    simpa using hμ (⟨a, (mU a).2 ⟨a1, a2⟩⟩, 1)
  have hp : ∀ u, μ (principalIdele₄ k u) = 1 := fun u => by simpa using hμ (1, u)
  choose m m0 hm using fun t : HeightOneSpectrum (𝓞 k) => R.exists_pow_units_mem_of_isOpen (open_U1 t)
  have ho : IsOpen (μ.ker : Set (IdeleGroup₄ k)) := by
    refine Subgroup.isOpen_of_mem_nhds _ (g := 1) ?_
    have : ∀ᶠ a : IdeleGroup₄ k in 𝓝 1, ∀ v ∈ T, evI v a ∈ B.U1 v := (eventually_all_finset T).2 fun v _ =>
      ((open_U1 v).preimage (continuous_ideleComponent₄ v)).mem_nhds (by simp)
    filter_upwards [this, hl.mem_nhds (one_mem _), (isOpen_idelesUnitOutside (S : Set _)).mem_nhds (one_mem _)]
      with a h1 h2 h3
    exact (hU a h3 h1).trans h2
  refine ⟨μ, T, hd, ho, hp,
    fin_order μ ho hp (c := (∏ t ∈ T, m t) * n) (Nat.mul_pos (Finset.prod_pos fun t _ => m0 t) hn)
      fun a ha => ?_, hU, fun a ha => hU a (mem_idelesUnitOutside₂.2 fun v hv => by rw [ha v hv]; simp) fun t ht => by
        rw [ha t (Finset.disjoint_left.1 hd ht)]; exact one_mem _⟩
  · rw [pow_mul, ← map_pow, hU _ (pow_mem (mem_idelesUnitOutside₂.2 fun v _ => mem_idelesUnitOutside₂.1 ha v (by simp)) _) fun t ht => by
      obtain ⟨c, e⟩ := Finset.dvd_prod_of_mem m ht
      rw [e, map_pow, pow_mul]
      exact pow_mem (hm t _ (mem_completionUnits_iff_valued.2 (mem_idelesUnitOutside₂.1 ha t (by simp)))) c, h]
end WeilDeligneTheory
end
end
section
open scoped NumberField Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement IsDedekindDomain NumberField
noncomputable section
namespace WeilDeligneTheory.B
variable {F : Fld} [NumberField F] {S : Finset (HeightOneSpectrum (𝓞 F))}
  {P : HeightOneSpectrum (𝓞 F) → Ideal Zb} {M : HeightOneSpectrum (𝓞 F) → Fld} {b : InfinitePlace F → Prop}

lemma inv_all (hC : Chebotarev) (hG : GlobRec) (hH : T.Hecke) (hR : T.Rec) (hW : T.Weil)
    (h : Hyp S P M) : ∃ E, Inv S P M b E ∧ ∀ v ∈ S, AutomorphyLiftingStatement.loc E (P v) = AutomorphyLiftingStatement.loc (M v) (P v) := by
  obtain ⟨E, hE⟩ := inv0 b hC hG hH hW h
  induction hn : ∑ v ∈ S, (AutomorphyLiftingStatement.loc (M v) (P v)).relIndex (AutomorphyLiftingStatement.loc E (P v))
    using Nat.strong_induction_on generalizing E with
  | _ n ih =>
  by_cases ha : ∀ v ∈ S, AutomorphyLiftingStatement.loc E (P v) ≤ Gal (M v)
  · exact ⟨E, hE, fun v hv => le_antisymm (le_inf inf_le_left (ha v hv))
      (le_inf inf_le_left (hE.2.1 v hv))⟩
  push Not at ha
  obtain ⟨v₀, hv₀, hne⟩ := ha
  obtain ⟨E', hE', hle, hlt⟩ := inv_step hC hG hH hR hW h hE hv₀ hne
  refine ih _ ?_ E' hE' rfl
  have e : ∀ v ∈ S, _ * _ = (AutomorphyLiftingStatement.loc (M v) (P v)).relIndex (AutomorphyLiftingStatement.loc E (P v)) := fun v hv =>
    Subgroup.relIndex_mul_relIndex (AutomorphyLiftingStatement.loc (M v) (P v)) (AutomorphyLiftingStatement.loc E' (P v)) (AutomorphyLiftingStatement.loc E (P v))
      (le_inf inf_le_left (hE'.2.1 v hv)) (inf_le_inf_left _ hle)
  have n0 : ∀ v ∈ S, (AutomorphyLiftingStatement.loc (M v) (P v)).relIndex (AutomorphyLiftingStatement.loc E (P v)) ≠ 0 := fun v hv => by
    have := (h v hv).2.2.2.1
    have := finiteIndex_gal_of_finiteDimensional (M v)
    exact (Subgroup.finiteIndex_of_le (H := (Gal (M v)).subgroupOf (AutomorphyLiftingStatement.loc E (P v)))
      (K := (AutomorphyLiftingStatement.loc (M v) (P v)).subgroupOf _) fun g hg => ⟨g.2.1, hg⟩).index_ne_zero
  rw [← hn]
  refine Finset.sum_lt_sum (fun v hv => Nat.le_of_dvd (Nat.pos_of_ne_zero (n0 v hv)) ⟨_, (e v hv).symm⟩)
    ⟨v₀, hv₀, ?_⟩
  have h0 := n0 v₀ hv₀
  rw [← e v₀ hv₀] at h0 ⊢
  have h1 : (AutomorphyLiftingStatement.loc E' (P v₀)).relIndex (AutomorphyLiftingStatement.loc E (P v₀)) ≠ 1 := fun a =>
    hlt ((Subgroup.relIndex_eq_one.1 a).trans inf_le_right)
  have := mul_ne_zero_iff.1 h0
  exact (Nat.lt_mul_iff_one_lt_right (Nat.pos_of_ne_zero this.1)).2 (by omega)
end WeilDeligneTheory.B

namespace WeilDeligneTheory
open B
theorem solvableExtPrescribedCompletions_of_chebotarev (hc : CFT) (hC : Chebotarev) : SolvableExtPrescribedCompletions := by
  intro F A _ hA hFA S S' P M b h
  have := fin_quot (k := F) (L := A)
  have := Fintype.ofFinite (Gal F ⧸ (Gal A).subgroupOf (Gal F))
  obtain ⟨B, hB, -, hB'⟩ := exists_B S one_ne_zero
  choose Q hQ hQB _ φ hφ hq using fun q : Gal F ⧸ (Gal A).subgroupOf (Gal F) =>
    hC F A hA hFA q.out q.out.2 B hB
  choose R hR ho using exists_over F
  obtain ⟨E, ⟨h1, -, h2⟩, h3⟩ := inv_all (b := b) (S := S ∪ Finset.univ.image fun q => placeUnderMaximalIdeal₃ F (Q q))
    (P := fun v => if v ∈ S then P v else R v) (M := fun v => if v ∈ S then M v else F)
    hC hc.gr (hecke' hc weil) (rec' hc weil) weil fun v _ => by
      by_cases hv : v ∈ S
      · beta_reduce; rw [if_pos hv, if_pos hv]; exact h v hv
      · beta_reduce; rw [if_neg hv, if_neg hv]
        exact ⟨hR v, ho v, le_rfl, inferInstance, fun g hg x hx => mul_mem (mul_mem hg hx) (inv_mem hg)⟩
  refine ⟨E, h1.step, fun g hg => ?_, fun v hv => ?_, fun v _ => h2 v⟩
  · let q : Gal F ⧸ (Gal A).subgroupOf (Gal F) := (⟨g, hg⟩ : Gal F)
    have h4 := h3 _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ q)))
    simp only [if_neg (hB' _ (hQB q)).1] at h4
    have := hR (placeUnderMaximalIdeal₃ F (Q q))
    obtain ⟨s, hs, e⟩ := trans_primes F (R (placeUnderMaximalIdeal₃ F (Q q))) (Q q) (ho _)
    have h5 : s⁻¹ * φ q * s ∈ AutomorphyLiftingStatement.loc F (R (placeUnderMaximalIdeal₃ F (Q q))) :=
      ⟨mem_Dec_smul.1 (e ▸ frob_Dec (hφ q)), (Gal F).mul_mem ((Gal F).mul_mem (inv_mem hs) (hφ q).1) hs⟩
    rw [← h4] at h5
    refine ⟨φ q, (GalOver.conj_iff h1.2.1 hs).1 h5.2, ?_⟩
    have h6 : ((q.out⁻¹ * ⟨g, hg⟩ : Gal F) : G) ∈ Gal A :=
      (QuotientGroup.eq (s := (Gal A).subgroupOf (Gal F))).1 q.out_eq'
    simpa [mul_assoc] using mul_mem (hq q) h6
  · simpa only [if_pos hv] using h3 v (Finset.mem_union_left _ hv)

theorem solvableExtPrescribedCompletions_of_cft_of_cheb (hc : CFT) (hch : Cheb) : SolvableExtPrescribedCompletions := solvableExtPrescribedCompletions_of_chebotarev hc (chebotarev hch)
theorem chevalley' (hch : Cheb) : Chevalley := chevalley (chebotarev hch)
end WeilDeligneTheory
end
end
