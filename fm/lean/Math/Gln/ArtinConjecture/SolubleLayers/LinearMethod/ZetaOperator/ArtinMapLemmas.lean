import Gln.ArtinConjecture.SolubleLayers.LinearMethod.ZetaOperator.Adeles
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Characters.GlobalRankOne.NeatLevel
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Families.LimitFields.HeckeCharacters
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.LimitFieldLemmas
import Gln.ArtinConjecture.SolubleLayers.ZetaCocycles.PadicHeckeCharacter
noncomputable section
open Filter Topology NumberField IsDedekindDomain
namespace ArtinSoluble.L.Op.CentralCharacterReciprocity
open ArtinGalois.Z (FiniteAdeles₈ Under auxiliaryObject₂)
open C.Zeta (pl grp)
open CharacterCase.GlobalRankOne
variable {K : IntermediateField ℚ Qb} [NumberField K] {p : ℕ} [hp : Fact p.Prime]

theorem under_iff {v w} : Under K v w ↔ pl K v = w := ⟨fun h => (HeightOneSpectrum.ext (x := w) (y := pl K v) h).symm, fun h => h ▸ rfl⟩
theorem placeSet_eq_image_place (T) : auxiliaryObject₂ K T = pl K '' T := Set.ext fun w => by simp [auxiliaryObject₂, under_iff]

theorem mem_char {v w} (u : Under K v w) {l : ℕ} (h : l.Prime) : (l : 𝓞 K) ∈ w.asIdeal ↔ v.char = l := by
  rw [u, Ideal.mem_comap, map_natCast]
  refine ⟨fun m => by_contra fun ne => v.isMaximal.ne_top ((Ideal.eq_top_iff_one _).2 ?_), fun e => e ▸ v.char_mem⟩
  obtain ⟨a, b, e⟩ := ((Nat.coprime_primes v.char_prime h).2 ne).cast (R := AlgebraicIntegers₃)
  rw [← e]; exact add_mem (Ideal.mul_mem_left _ _ v.char_mem) (Ideal.mul_mem_left _ _ m)
theorem mem_tame {v w} (u : Under K v w) : w ∈ tame p K ↔ v.char ≠ p := (mem_char u hp.1).not

theorem frob_eq {A : Type} [CommMonoid A] [TopologicalSpace A] {χ : GQ → A} {S v φ ψ} (h : Z.IsChar (grp K) S χ)
    (un : ∀ i ∈ grp K, i ∈ QPlace.I v → χ i = 1) (a : Z.IsFrob (grp K) v φ) (b : Z.IsFrob (grp K) v ψ) : χ φ = χ ψ := by
  have m := mul_mem (inv_mem a.1) b.1
  rw [← mul_inv_cancel_left φ ψ, h.mul _ a.1 _ m, un _ m ?_, mul_one]
  intro x
  have := sub_mem ((Z.PadicHeckeCharacter.isFrob_iff.1 a).2 (ψ • x)) ((Z.PadicHeckeCharacter.isFrob_iff.1 b).2 (ψ • x))
  simpa [mul_smul] using this

theorem exists_lift {G A : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CommMonoid A] [TopologicalSpace A] [T2Space A] (f : G →* A)
    (c : Continuous f) : ∃ F : TopologicalAbelianization G →ₜ* Aˣ, ∀ g : G, (F (QuotientGroup.mk g) : A) = f g :=
  have c' : Continuous f.toHomUnits := Units.continuous_iff.2 ⟨c, c.comp continuous_inv⟩
  ⟨⟨QuotientGroup.lift _ f.toHomUnits (Subgroup.topologicalClosure_minimal _ (Abelianization.commutator_subset_ker _) (isClosed_singleton.preimage c')),
    (QuotientGroup.isQuotientMap_mk _).continuous_iff.2 c'⟩, fun _ => rfl⟩

section
open WeilDeligneTheory WeilDeligneTheory.F WeilDeligneTheory.A WeilDeligneTheory.R
open C.Zeta.ArtinReciprocity (pt)

theorem atFinitePlace_eq_idele (w : RamanujanSelberg.Pl K) (x) : atF w x = (1, idele w x) := Prod.ext (localIdele_spec w x).1 <| ext_of_localComponent fun u => by
  obtain rfl | h := eq_or_ne u w
  · exact (congrArg Units.val (localIdele_spec u x).self).trans (AdelicRules.ev_idele x).symm
  · exact (congrArg Units.val ((localIdele_spec w x).ne h)).trans (AdelicRules.ev_idele_ne h x).symm

theorem eq_one_of_loc {A : Type} [CommGroup A] [TopologicalSpace A] [T2Space A] (f : (FiniteAdeles₈ K)ˣ →ₜ* A) {y : (FiniteAdeles₈ K)ˣ}
    (h : ∀ w x, x.1 = y.1 w → f (idele w x) = 1) : f y = 1 :=
  show ((1, y) : IdeleGroup₄ K) ∈ (f.toMonoidHom.comp (.snd _ _)).ker from
    mem_of_loc (isClosed_singleton.preimage (f.continuous.comp continuous_snd)) (map_one f) fun w => by rw [atFinitePlace_eq_idele]; exact h _ _ rfl

theorem hecke_localReciprocity₂ {A : Type} [CommGroup A] [TopologicalSpace A] [T2Space A] (v) {θ : grp K →* A} (c : Continuous θ) (w : (C.Zeta.ArtinReciprocity.pt K v).W) :
    WeilDeligneTheory.hecke K θ (atF (pl K v) (weilReciprocityMap _ w)) = θ ⟨w, (weilGroup_le_loc w.2).2⟩ :=
  hecke_loc ClassFieldsTheory.classFieldTheory_of_reciprocity c (pl K v) v.ideal v.isMaximal rfl w _ _ rfl (localIdele_spec _ _)

variable (K) in
theorem exists_univ [IsTotallyComplex K] : ∃ Φ : (FiniteAdeles₈ K)ˣ →ₜ* TopologicalAbelianization K.fixingSubgroup,
    (∀ x : Kˣ, Φ (x.map (algebraMap K (FiniteAdeles₈ K)).toMonoidHom) = 1) ∧
    ∀ v (w : (C.Zeta.ArtinReciprocity.pt K v).W), Φ (idele (pl K v) (weilReciprocityMap _ w)) = QuotientGroup.mk ⟨w, (weilGroup_le_loc w.2).2⟩ := by
  have sp := globalArtinMap_spec₂ ClassFieldsTheory.classFieldTheory_of_reciprocity.gr K
  refine ⟨⟨((globalArtinMap₂ K).comp (.inr _ _))⁻¹, (sp.1.comp (Continuous.prodMk_right _)).inv⟩, fun x => inv_eq_one.2 ?_, fun v w => inv_eq_iff_eq_inv.2 ?_⟩
  · have (a : IdeleGroup₄ K) : globalArtinMap₂ K (1, a.2) = globalArtinMap₂ K a := by
      obtain ⟨⟨a, b⟩, y⟩ := a
      obtain rfl : a = 1 := funext fun w => (InfinitePlace.not_isReal_iff_isComplex.2 (IsTotallyComplex.isComplex w.1) w.2).elim
      rw [← one_mul (globalArtinMap₂ K (1, y)), ← sp.2.2.2 b, ← map_mul]; simp
    exact (this (principalIdele₄ K x)).trans ((ClassFieldsTheory.classFieldTheory_of_reciprocity.gr K).2.1 x)
  · have : T2Space (WeilDeligneTheory.Ab (CharactersWithLocalConditions.Gal K)) := have := (commutator (CharactersWithLocalConditions.Gal K)).isClosed_topologicalClosure; inferInstance
    have c : Continuous (QuotientGroup.mk' _ : CharactersWithLocalConditions.Gal K →* WeilDeligneTheory.Ab (CharactersWithLocalConditions.Gal K)) := continuous_quot_mk
    obtain ⟨F, -, a, b⟩ := hecke_lift c
    have id x : F x = x := QuotientGroup.induction_on x a
    have := (b _).symm.trans (hecke_localReciprocity₂ v c w)
    rw [id] at this
    exact (congrArg (globalArtinMap₂ K) (atFinitePlace_eq_idele (pl K v) _).symm).trans (inv_eq_iff_eq_inv.1 this)

theorem exists_W (v) (x : ((pl K v).adicCompletion K)ˣ) : ∃ w : (C.Zeta.ArtinReciprocity.pt K v).W, weilReciprocityMap _ w = x ∧ w.1 ∈ grp K ∧ (‖x.1‖ = 1 → w.1 ∈ v.I) ∧
    (RamanujanSelberg.Unif _ x → Z.IsFrob (grp K) v w.1) := by
  obtain ⟨w, e⟩ := rec_surj ClassFieldsTheory.classFieldTheory_of_reciprocity (C.Zeta.ArtinReciprocity.pt K v) x
  have d : WeilDeligneTheory.IsDeg K v.ideal w.1 (-od x) := by rw [← e, ord_weilReciprocityMap ClassFieldsTheory.classFieldTheory_of_reciprocity (C.Zeta.ArtinReciprocity.pt K v), neg_neg]; exact isDeg_deg w.2
  refine ⟨w, e, (weilGroup_le_loc w.2).2, fun h => ?_, fun (h : _ = _) => C.Zeta.ArtinReciprocity.isFrob (by simpa [od, h] using d)⟩
  have : Valued.v x.1 = 1 := (Valued.toNormedField.norm_le_one_iff.1 h.le).antisymm (Valued.toNormedField.one_le_norm_iff.1 h.ge)
  exact (isDeg_zero.1 (by simpa [od, this] using d : WeilDeligneTheory.IsDeg K v.ideal w.1 0)).1
end

theorem emb_eq (B : Base p) (g x) : B.toZ.emb g x = B.j (g x) := UniformSpace.Completion.coe_injective _ ((B.toZ.coe_emb g x).trans (B.coe_j _).symm)

theorem j_dec (B : Base p) (g : GQ) (s x) : B.j (g ((g⁻¹ * toAbsoluteGalois p (B.dec₀ s) * g) x)) = s (B.j (g x)) := by
  obtain ⟨a, e, h⟩ := B.dec₀_spec s
  simp [e, h]

theorem loc_eq (B : Base p) (g s) : B.toZ.loc g s = g⁻¹ * toAbsoluteGalois p (B.dec₀ s) * g :=
  AlgEquiv.ext fun x => (B.toZ.emb g).injective (by rw [B.toZ.emb_loc, emb_eq, emb_eq, j_dec])

theorem exists_symbol (B : Base p) {g : GQ} {𝒦 : PField p} {w : RamanujanSelberg.Pl K} {e : w.adicCompletion K ≃+* 𝒦} (c : IsHomeomorph e)
    (h : ∀ x : K, (e (algebraMap K _ x) : PadicAlgCl p) = B.j (g x)) (u : 𝒦ˣ) :
    ∃ (v : QPlace) (a : (C.Zeta.ArtinReciprocity.pt K v).W), idele w (u.map e.symm.toMonoidHom) = idele (pl K v) (WeilDeligneTheory.weilReciprocityMap _ a) ∧ a.1 = B.toZ.loc g (art 𝒦 u) := by
  obtain rfl : w = pl K (B.toZ.inducedPlace g) := HeightOneSpectrum.ext <| w.isMaximal.eq_of_le (HeightOneSpectrum.isPrime _).ne_top fun x hx =>
    (B.toZ.ind_inducedPlace g _).2 <| by
      have t := (c.continuous.tendsto 0).comp (tendsto_pow_atTop_nhds_zero_of_norm_lt_one ((FinitePlace.norm_lt_one_iff_mem K w x).2 hx))
      simp only [Function.comp_def, map_pow, map_zero, tendsto_pow_atTop_nhds_zero_iff_norm_lt_one] at t
      exact (congrArg norm ((emb_eq B g _).trans (h x).symm)).trans_lt t
  have E : ClassFieldsTheory.T.Emb (C.Zeta.ArtinReciprocity.pt K (B.toZ.inducedPlace g)) (B.toZ.emb g) (𝒦.val.toRingHom.comp e.toRingHom) :=
    ⟨B.toZ.ind_inducedPlace g, continuous_subtype_val.comp c.continuous, fun x => (h x).trans (emb_eq B g _).symm⟩
  let X : ClassFieldTheory₃.Model 𝒦 (B.toZ.emb g) := ⟨_, _, E, Subgroup.ext fun s => (ClassFieldsTheory.LT.mem_decompositionSubgroup_iff_fixes E).trans (e.surjective.forall (p := fun x : 𝒦 => s x = x)).symm⟩
  have : FiniteDimensional ℚ_[p] 𝒦 := (InfiniteGalois.isOpen_iff_finite 𝒦).1 (X.eq ▸ X.isOpen_D ⟨le_rfl, rfl⟩)
  obtain ⟨a, h, k⟩ := X.artin_eq_iff.1 (mk_art_eq_artin 𝒦 u).symm
  exact ⟨_, a, congrArg _ (Units.ext (e.symm_apply_eq.2 (Subtype.ext k.symm))), h.trans (congrFun (B.toZ.loc_eq_res g) _).symm⟩

theorem not_dvd_norm {w : RamanujanSelberg.Pl K} (h : w ∈ tame p K) : ¬ p ∣ Ideal.absNorm w.asIdeal := fun d => by
  letI := Ideal.Quotient.field w.asIdeal
  have := Ideal.finiteQuotientOfFreeOfNeBot _ w.ne_bot
  obtain ⟨x, hx⟩ := exists_prime_addOrderOf_dvd_card' (G := 𝓞 K ⧸ w.asIdeal) p d
  have := addOrderOf_nsmul_eq_zero x
  rw [hx, nsmul_eq_mul] at this
  obtain e | rfl := mul_eq_zero.1 this
  exacts [h (Ideal.Quotient.eq_zero_iff_mem.1 e), hp.1.ne_one (by simpa using hx.symm)]

theorem ray {S : Set (RamanujanSelberg.Pl K)} (fin : S.Finite) (sub : S ⊆ tame p K) :
    ∀ᶠ u : (FiniteAdeles₈ K)ˣ in 𝓝 1, ∀ χ : (FiniteAdeles₈ K)ˣ →ₜ* ℂ_[p]ˣ, ‖(χ (part S u) : ℂ_[p]) - 1‖ < 1 → χ (part S u) = 1 := by
  obtain ⟨N, hN, h⟩ : ∃ N, ¬ p ∣ N ∧ ∀ w ∈ S, (N : 𝓞 K) ∈ w.asIdeal :=
    ⟨_, hp.1.prime.not_dvd_finsetProd (S := fin.toFinset) fun w h => not_dvd_norm (w := w) (sub (by simpa using h)),
      fun w h => by rw [Nat.cast_prod]; exact Ideal.prod_mem _ (fin.mem_toFinset.2 h) (Ideal.absNorm_mem _)⟩
  have t : ∀ᶠ u : (FiniteAdeles₈ K)ˣ in 𝓝 1, Tendsto (part S u ^ N ^ ·) atTop (𝓝 1) := by
    clear sub
    induction S, fin using Set.Finite.induction_on with
    | empty => simp
    | @insert w S n _ ih =>
      have : CharZero (w.adicCompletion K) := charZero_of_injective_algebraMap (algebraMap K _).injective
      have N0 : (N : w.adicCompletion K) ≠ 0 := Nat.cast_ne_zero.2 fun h => hN (h ▸ dvd_zero _)
      have N1 : ‖(N : w.adicCompletion K)‖ < 1 := by simpa only [map_natCast] using (FinitePlace.norm_lt_one_iff_mem K w _).2 (h w (.inl rfl))
      filter_upwards [ih fun w k => h w (.inr k), ((continuous_cw w).tendsto' 1 1 rfl).eventually (eventually_norm_sub_lt 1 (norm_pos_iff.2 N0))] with u t a
      have e (u : (FiniteAdeles₈ K)ˣ) : idele w ((cw w).toHomUnits u) = part {w} u := ext_of_localComponent fun v => by
        rw [localComponent_part]; split_ifs with h
        · obtain rfl := h; exact AdelicRules.ev_idele _
        · exact AdelicRules.ev_idele_ne h _
      have s : Tendsto (fun n => (cw w).toHomUnits (u ^ N ^ n)) atTop (𝓝 ((cw w).toHomUnits 1)) :=
        Units.isEmbedding_val₀.tendsto_nhds_iff.2 (tendsto_iff_norm_sub_tendsto_zero.2 (by
          simpa [norm_pow_pow a] using (tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg _) N1).mul_const ‖cw w u - 1‖))
      have := (((AdelicRules.continuous_idele w).tendsto _).comp s).mul t
      simp only [Function.comp, e] at this
      rw [Set.insert_eq, AdelicRules.part_union (by simpa)]
      simpa only [map_pow, map_one, mul_one, mul_pow] using this
  refine t.mono fun u t χ s => ?_
  generalize part S u = y at t s
  have n1 : ‖(N : ℂ_[p])‖ = 1 := by
    rw [← map_natCast (algebraMap ℚ_[p] ℂ_[p]), norm_algebraMap', Padic.norm_natCast_eq_one_iff]; exact hp.1.coprime_iff_not_dvd.2 hN
  simpa [norm_pow_pow (s.trans_eq n1.symm), n1, sub_eq_zero] using ((((Units.continuous_val.comp (map_continuous χ)).tendsto 1).comp t).sub_const 1).norm
end ArtinSoluble.L.Op.CentralCharacterReciprocity
