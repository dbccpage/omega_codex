import Gln.ArtinConjecture.AllFields.EveryField.Automorphy.SolutionDefs
import Gln.ArtinConjecture.AllFields.EveryField.Automorphy.DomainFamilies
import Gln.ArtinConjecture.AllFields.Monodromy.LocalFiniteGeneration
import Gln.ArtinConjecture.SolubleLayers.Algebra.IwasawaAlgebra.Main
import Gln.ArtinConjecture.SolubleLayers.Algebra.CompleteLocalRings.Completeness
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.TriangularDiagonalCharacters
open ArtinSoluble ArtinSoluble.L ArtinAllFields ArtinAllFields.Gal ArtinAllFields.EF.EveryFieldAutomorphy IsLocalRing
open ArtinAllFields.EF.RankInduction₂ (WildPrime)
variable {p : ℕ} [Fact p.Prime] {E₁ : ImagQuad p} {F : ArtinAllFields.Fld E₁} {n : ℕ} {E : PField p}

theorem exists_quot (v : F.Prime) : ∃ (d : ℕ) (q : Dec v →* Multiplicative (Fin d → ℤ_[p])),
    Continuous q ∧ Function.Surjective q ∧ ∀ g : Dec v, q g = 1 ↔ ↑g ∈ Tors v := by
  have : IsFiniteZpModule p v.H := ArtinAllFields.LocalFinite.zpFinite F.K v.place Set.univ
  obtain ⟨d, e, he⟩ := IsFiniteZpModule.exists_equiv v.H
  let i : Dec v →* v.D := ⟨⟨fun g => ⟨g.1.1, g.2, g.1.2⟩, rfl⟩, fun _ _ => rfl⟩
  have ci : Continuous i := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
  refine ⟨d, (MonoidHom.snd _ _).comp (e.toMulEquiv.toMonoidHom.comp ((toCl v.D Set.univ).toMonoidHom.comp i)),
    continuous_snd.comp ((map_continuous e).comp ((map_continuous (toCl v.D Set.univ)).comp ci)), fun y => ?_, fun g => ⟨fun hg => ?_, fun hg => ?_⟩⟩
  · obtain ⟨⟨g, hD, hG⟩, hg⟩ := toCl_surjective v.D Set.univ (e.symm (1, y))
    refine ⟨⟨⟨g, hG⟩, hD⟩, ?_⟩
    change (e (toCl v.D Set.univ ⟨g, hD, hG⟩)).2 = y
    rw [hg, e.apply_symm_apply]
  · have hg' : (e (toCl v.D Set.univ (i g))).2 = 1 := hg
    refine ⟨g.2, ?_⟩
    rw [show cl v.D Set.univ (g.1 : 𝔾 p) = toCl v.D Set.univ (i g) from dif_pos (i g).2, ← e.symm_apply_apply (toCl v.D Set.univ (i g)),
      ← Prod.mk.eta (p := e (toCl v.D Set.univ (i g))), hg', he]
    exact (CommGroup.mem_torsion _).1 (e (toCl v.D Set.univ (i g))).1.2
  · have h : IsOfFinOrder (toCl v.D Set.univ (i g)) := by
      simpa [show cl v.D Set.univ (g.1 : 𝔾 p) = toCl v.D Set.univ (i g) from dif_pos (i g).2] using hg.2
    obtain ⟨m, m0, hm⟩ := isOfFinOrder_iff_pow_eq_one.1 (((MonoidHom.snd _ _).comp e.toMulEquiv.toMonoidHom).isOfFinOrder h)
    refine Multiplicative.toAdd.injective (funext fun j => ?_)
    have := congrFun (congrArg Multiplicative.toAdd hm) j
    simpa [m0.ne'] using this

theorem char_ext {B : Type} [CommRing B] (J : Ideal B) [IsHausdorff J B] (hp : (p : B) ∈ J) {d : ℕ}
    {φ φ' : Multiplicative (Fin d → ℤ_[p]) →* Bˣ} (h : ∀ x, (φ x : B) - 1 ∈ J) (h' : ∀ x, (φ' x : B) - 1 ∈ J)
    (e : ∀ j, φ (.ofAdd (Pi.single j 1)) = φ' (.ofAdd (Pi.single j 1))) : φ = φ' := by
  have c := (Iwasawa.AdicCont.of_sub_one_mem hp h).mul (Iwasawa.AdicCont.of_sub_one_mem hp h').inv
  refine MonoidHom.ext fun x => mul_inv_eq_one.1 (Units.ext ?_)
  refine sub_eq_zero.1 (Iwasawa.Adic.eq_zero J fun k => ?_)
  obtain ⟨U, hU⟩ := c k
  let N := ((Units.map (Ideal.Quotient.mk (J ^ k)).toMonoidHom).comp (φ * φ'⁻¹)).ker
  have hN (y) : y ∈ N ↔ ((φ y * (φ' y)⁻¹ : Bˣ) : B) - 1 ∈ J ^ k := by
    rw [MonoidHom.mem_ker, Units.ext_iff, ← Ideal.Quotient.eq]; simp
  have o : IsOpen (N : Set (Multiplicative (Fin d → ℤ_[p]))) :=
    Subgroup.isOpen_mono (H₁ := U.toSubgroup) (fun y hy => (hN y).2 (hU y hy)) U.isOpen
  exact (hN x).1 (IsFiniteZpModule.apply_mem (ContinuousMonoidHom.id _) N (OpenSubgroup.isClosed ⟨N, o⟩)
    (fun j => (hN _).2 (by simp [e j])) x)

theorem exists_eval {O : Type} [CommRing O] [CA.IsCNL O] {x : O} (hx : x ∈ maximalIdeal O) :
    ∃ f : PowerSeries O →ₐ[O] O, IsLocalHom f ∧ f PowerSeries.X = x := by
  obtain ⟨f, hf⟩ := CA.exists_eval (R := O) (S := O) (maximalIdeal O) (σ := Unit) (fun _ => x) fun _ => hx
  let g : PowerSeries O →ₐ[O] O := f
  have hX : g PowerSeries.X = x := hf ()
  refine ⟨g, ⟨fun a ha => PowerSeries.isUnit_iff_constantCoeff.2 ?_⟩, hX⟩
  by_contra nu
  refine (mem_maximalIdeal _).1 ?_ ha
  obtain ⟨b, hb⟩ : PowerSeries.X ∣ a - algebraMap O _ (PowerSeries.constantCoeff a) := by
    simp [PowerSeries.X_dvd_iff]
  have : g a = x * g b + PowerSeries.constantCoeff a := by
    conv_lhs => rw [eq_add_of_sub_eq hb]
    rw [map_add, map_mul, hX, AlgHom.commutes]; rfl
  rw [this]
  exact add_mem (Ideal.mul_mem_right _ _ hx) ((mem_maximalIdeal _).2 nu)

theorem exists_chars [FiniteDimensional ℚ_[p] E] {ι : Type} [Finite ι] (v : ι → WildPrime F)
    (r : Bool → ∀ a, Dec (v a).1 → Mat n (IntegerSubring₂ E)) (hr : ∀ t a, IsLift (r t a) ∧ IsTri (r t a)) :
    ∃ (e : Bool → (PowerSeries (IntegerSubring₂ E) →ₐ[IntegerSubring₂ E] IntegerSubring₂ E)) (δ : ∀ a, Dec (v a).1 → Mat n (PowerSeries (IntegerSubring₂ E))),
      (∀ t, IsLocalHom (e t)) ∧ e false PowerSeries.X ≠ e true PowerSeries.X ∧
      (∀ a, IsLift (δ a) ∧ IsTri (δ a)) ∧ (∀ a g i k, i ≠ k → δ a g i k = 0) ∧
      ∀ t a g i, e t (δ a g i i) = r t a g i i := by
  classical
  have : CA.IsCNL (PowerSeries (IntegerSubring₂ E)) := CA.IsCNL.mk (R := MvPowerSeries Unit (IntegerSubring₂ E))
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible (IntegerSubring₂ E)
  have hm := hϖ.maximalIdeal_eq
  have hπ : ϖ ∈ maximalIdeal (IntegerSubring₂ E) := hm.ge (Ideal.mem_span_singleton_self ϖ)
  choose ev hev hX using fun t : Bool => exists_eval (O := IntegerSubring₂ E) (x := if t then ϖ else 0) (by split <;> simp [hπ])
  have hpO : (p : IntegerSubring₂ E) ∈ maximalIdeal (IntegerSubring₂ E) := (mem_maximalIdeal _).2 (DomainFamilyAlgebra.p_nonunit E)
  have hpS : (p : PowerSeries (IntegerSubring₂ E)) ∈ maximalIdeal (PowerSeries (IntegerSubring₂ E)) := by
    refine (mem_maximalIdeal _).2 fun h => DomainFamilyAlgebra.p_nonunit E ?_
    simpa using PowerSeries.isUnit_iff_constantCoeff.1 h
  choose d q qc qs qk using fun a => exists_quot (v a).1
  have res (t a g i) : r t a g i i - 1 ∈ maximalIdeal (IntegerSubring₂ E) := (mem_maximalIdeal _).2 (by simpa using (hr t a).1.res g i i)
  have tri (t a g h i) : r t a (g * h) i i = r t a g i i * r t a h i i := by
    rw [(hr t a).1.mul, Matrix.mul_apply]
    refine Finset.sum_eq_single i (fun k _ hk => ?_) (by simp)
    have o : Out (up (v a).1) i k ∨ Out (up (v a).1) k i := by
      rcases hk.lt_or_gt with h' | h' <;> cases up (v a).1 <;> simp [Out, h']
    rcases o with o | o
    · rw [(hr t a).2.tri g i k o, zero_mul]
    · rw [(hr t a).2.tri h k i o, mul_zero]
  have one (t a i) : r t a 1 i i = 1 := (hr t a).2.tors 1 ((qk a 1).1 (map_one _)) i
  let χ (t a i) : Dec (v a).1 →* (IntegerSubring₂ E)ˣ := (⟨⟨fun g => r t a g i i, one t a i⟩, fun g h => tri t a g h i⟩ : Dec (v a).1 →* IntegerSubring₂ E).toHomUnits
  have ker (t a i) : (q a).ker ≤ (χ t a i).ker := fun g hg => Units.ext ((hr t a).2.tors g ((qk a g).1 hg) i)
  let χ' (t a i) := (q a).liftOfSurjective (qs a) ⟨χ t a i, ker t a i⟩
  have hχ (t a i g) : χ' t a i (q a g) = χ t a i g := MonoidHom.liftOfRightInverse_comp_apply _ _ _ _ g
  have resχ (t a i x) : (χ' t a i x : IntegerSubring₂ E) - 1 ∈ maximalIdeal (IntegerSubring₂ E) := by
    obtain ⟨g, rfl⟩ := qs a x
    rw [hχ]; exact res t a g i
  let s (a) (j : Fin (d a)) : Multiplicative (Fin (d a) → ℤ_[p]) := .ofAdd (Pi.single j 1)
  have free (a) : IsFreeFamily p (s a) := fun j => ⟨IsFiniteZpModule.coord j, by simp [s], fun k hk => by simp [s, Pi.single_eq_of_ne hk.symm]⟩
  choose w hw using fun a i j => Ideal.mem_span_singleton.1 (hm.le (show (χ' true a i (s a j) : IntegerSubring₂ E) - χ' false a i (s a j) ∈ maximalIdeal (IntegerSubring₂ E) by
    simpa using sub_mem (resχ true a i (s a j)) (resχ false a i (s a j))))
  let b (a i j) : PowerSeries (IntegerSubring₂ E) := algebraMap (IntegerSubring₂ E) _ (χ' false a i (s a j)) + PowerSeries.X * algebraMap (IntegerSubring₂ E) _ (w a i j)
  have hb (a i j) : b a i j - 1 ∈ maximalIdeal (PowerSeries (IntegerSubring₂ E)) := by
    refine (mem_maximalIdeal _).2 fun h => (mem_maximalIdeal _).1 (resχ false a i (s a j)) ?_
    simpa [b, PowerSeries.algebraMap_eq] using PowerSeries.isUnit_iff_constantCoeff.1 h
  choose ψ ψc ψr ψb using fun a i => (free a).exists_char (maximalIdeal (PowerSeries (IntegerSubring₂ E))) hpS (b a i) (hb a i)
  have evs (t a i) : (Units.map (ev t).toRingHom.toMonoidHom).comp (ψ a i) = χ' t a i := by
    refine char_ext (maximalIdeal (IntegerSubring₂ E)) hpO (fun x => ?_) (resχ t a i) fun j => Units.ext ?_
    · refine (mem_maximalIdeal _).2 fun h => (mem_maximalIdeal _).1 (ψr a i x) ((hev t).map_nonunit _ ?_)
      simpa using h
    · change ev t (ψ a i (s a j) : PowerSeries (IntegerSubring₂ E)) = χ' t a i (s a j)
      rw [ψb, map_add, map_mul, hX, AlgHom.commutes, AlgHom.commutes]
      cases t <;> simp [← hw]
  refine ⟨ev, fun a g => Matrix.diagonal fun i => (ψ a i (q a g) : PowerSeries (IntegerSubring₂ E)), hev, ?_, fun a => ⟨⟨fun g h => ?_, ?_, fun g i k => ?_⟩,
    ⟨fun g i k o => ?_, fun g hg i => ?_⟩⟩, fun a g i k h => Matrix.diagonal_apply_ne _ h, fun t a g i => ?_⟩
  · simpa [hX] using hϖ.ne_zero.symm
  · simp [Matrix.diagonal_mul_diagonal]
  · refine DomainFamilyAlgebra.isCont_mat.2 fun i k => isCont_self_iff.2 fun m g => ?_
    obtain ⟨U, hU⟩ := ψc a i m
    have nh : {h | (q a g)⁻¹ * q a h ∈ U} ∈ nhds g :=
      (U.isOpen.preimage ((continuous_const.mul continuous_id).comp (qc a))).mem_nhds (by simp)
    filter_upwards [nh] with h hh
    rcases eq_or_ne i k with rfl | ne
    · have := Ideal.mul_mem_left _ (ψ a i (q a g) : PowerSeries (IntegerSubring₂ E)) (hU _ hh)
      simpa [mul_sub, ← Units.val_mul] using this
    · simp [Matrix.diagonal_apply_ne _ ne]
  · rcases eq_or_ne i k with rfl | ne
    · simpa using (mem_maximalIdeal _).1 (ψr a i (q a g))
    · simp [Matrix.diagonal_apply_ne _ ne, Matrix.one_apply_ne ne]
  · exact Matrix.diagonal_apply_ne _ (by rintro rfl; revert o; cases up (v a).1 <;> simp [Out])
  · simp [(qk a g).2 hg]
  · simp only [Matrix.diagonal_apply_eq]
    exact (congrArg Units.val (DFunLike.congr_fun (evs t a i) (q a g))).trans (congrArg Units.val (hχ t a i g))

end ArtinAllFieldsProofs.TriangularDiagonalCharacters
