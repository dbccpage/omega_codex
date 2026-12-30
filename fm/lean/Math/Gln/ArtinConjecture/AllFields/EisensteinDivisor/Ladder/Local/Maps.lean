import Gln.ArtinConjecture.AllFields.EisensteinDivisor.Ladder.Local.Characters
noncomputable section
set_option linter.unusedSectionVars false
namespace ArtinAllFields.EisensteinLadder.Lo
open ArtinSoluble Gal Iwasawa IsLocalRing Fld.Lev
variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {F : Fld E} {O R R' Ω : Type} [CommRing O] [IsCoef p O] [CommRing R] [CommRing R']
  [IsLocalRing R] [IsLocalRing R'] [Field Ω] {n : ℕ} {S : F.Lev} {Th : Theory E O} {x : Pt O (S.Tor (n + 1)) R} {t : Fin n → R}
  {y : F.G → Mat n R}

theorem isOrderRepresentation_map (P : Th.ComplexesTheorems) (hS : S.Large) (h : IsOrderRepresentation Th x t y) (f : R →+* R') (hx : S.Near x) (hf : Th.IsPointOfSheet (x.map f)) :
    IsOrderRepresentation Th (x.map f) (f ∘ t) fun g => (y g).map f where
  mul a b := by rw [h.mul, map_orderMul]
  ker g hg := by simp [h.ker g hg]
  t_eq j := by rw [Pt.map, ← Ideal.map_map, ← h.t_eq, Ideal.map_span, Set.image_singleton]; rfl
  spans := span_map h.spans f
  diag g i := by
    rw [Set.range_comp, ← Ideal.map_span, Pt.coe_chr_map, Matrix.map_apply, ← map_sub]
    exact Ideal.mem_map_of_mem f (h.diag g i)
  hecke w hw φ hφ := by rw [← map_toMat, rev_map, h.hecke w hw φ hφ, (P.atLevel hS n).hecke_map x f hx hf w hw]
  loc w hw g hg := by rw [← map_toMat, rev_map, h.loc w hw g hg, locPoly_map]
  flag v hv := flag_map (h.flag v hv) (orderMap t f) (fun _ => rfl) fun _ _ => orderMap_algebraMap f _
  cont f' k hk := h.cont (f'.comp f) k hk

theorem exists_isOrderRepresentation_of_associated (h : IsOrderRepresentation Th x t y) {s : Fin n → R} (e : ∀ j, Associated (s j) (t j)) : ∃ y, IsOrderRepresentation Th x s y := by
  obtain ⟨u, hu, rfl⟩ : ∃ u : Fin n → R, (∀ j, IsUnit (u j)) ∧ s * u = t := by
    choose u hu using e; exact ⟨fun j => u j, fun _ => Units.isUnit _, funext hu⟩
  have m : ∀ y, toMat s (toMat u y) = toMat (s * u) y := fun y => by
    ext i k; simp only [toMat_apply, wt, ← mul_assoc, ← Finset.prod_mul_distrib, ite_mul_ite, mul_one, Pi.mul_apply]
  refine ⟨fun g => toMat u (y g), fun a b => by rw [h.mul, toMat_omul_mul_right], fun g hg => by simp [h.ker g hg],
    fun j => (Ideal.span_singleton_mul_right_unit (hu j) _).symm.trans (h.t_eq j), span_toMat h.spans hu, fun g i => ?_,
    by simpa only [m] using h.hecke, by simpa only [m] using h.loc,
    fun v hv => flag_map (h.flag v hv) (scale s u).toRingHom (fun _ => rfl) fun _ _ => (scale s u).commutes _, fun f k hk i l => ?_⟩
  · rw [toMat_apply, wt_self, one_mul]
    exact Ideal.span_le.2 (Set.range_subset_iff.2 fun j => Ideal.mul_mem_right (u j) _ (Ideal.subset_span (Set.mem_range_self j))) (h.diag g i)
  · let _ := (x.map f).toAlgebra
    exact ((IsCont.const (f (wt u i l))).mul (h.cont f k hk i l)).congr fun g => (f.map_mul _ _).symm

theorem exists_isGeneric_of_isOrderRepresentation (h : IsOrderRepresentation Th x t y) (ι : R →+* Ω) (ht : ∀ j, ι (t j) ≠ 0) :
    ∃ ρ : F.G →* Mat n Ω, (∀ g, ρ g = (toMat t (y g)).map ι) ∧ IsGeneric Th x ι ρ := by
  obtain ⟨ρ, e⟩ : ∃ ρ : F.G →* Mat n Ω, ∀ g, ρ g = (toMat t (y g)).map ι :=
    ⟨⟨⟨fun g => (toMat t (y g)).map ι, by simp [h.ker 1 (one_mem _)]⟩, fun a b => by simp [h.mul, toMat_orderMul]⟩, fun _ => rfl⟩
  refine ⟨ρ, e, ?_, fun g hg => by simp [e, h.ker g hg], fun w hw φ hφ => by rw [e, rev_map, h.hecke w hw φ hφ],
    fun w hw g hg => by rw [e, rev_map, h.loc w hw g hg],
    fun v hv => flag_map (h.flag v hv) (ι.mapMatrix.comp (Ot.mat t).toRingHom) (fun g => (e g).symm) fun i g => ?_⟩
  · simpa only [← map_toMat, ← e] using span_toMat (t := ι ∘ t) (span_map h.spans ι) fun j => (ht j).isUnit
  · ext a b; by_cases c : a = b <;> simp [Matrix.algebraMap_matrix_apply, c]

variable {ρ : F.G →* Mat n Ω}

theorem generic_comp (P : Th.ComplexesTheorems) (hS : S.Large) {f : R →+* R'} {ι : R' →+* Ω} (h : IsGeneric Th (x.map f) ι ρ) (hx : S.Near x)
    (hf : Th.IsPointOfSheet (x.map f)) : IsGeneric Th x (ι.comp f) ρ :=
  ⟨h.spans, h.ker, fun w hw φ hφ => by rw [h.hecke w hw φ hφ, (P.atLevel hS n).hecke_map x f hx hf w hw, Polynomial.map_map],
    fun w hw g hg => by rw [h.loc w hw g hg, locPoly_map, Polynomial.map_map], h.flag⟩

theorem generic_loc {ι : R →+* Ω} (h : IsGeneric Th x ι ρ) {v} (hv : v ∈ S.primes) (g : Dec v) :
    (ρ g).charpolyRev = ∏ i, (1 - Polynomial.C (ι (localChar x v i g)) * Polynomial.X) :=
  (h.loc _ (S.mem_primes.1 hv) g g.2).trans (locPoly_map x ι _ _).symm

theorem generic_flag [CharZero Ω] {ι : R →+* Ω} (h : IsGeneric Th x ι ρ) (inj : Function.Injective ι) (hU : S.HasSplitArtinAndInjectiveUnits)
    (hc : IsChainPt x.centre) {v} (hv : v ∈ S.primes) {s : Bool} (hs : Wild v → up v = s) :
    HasFlag (fun g : Dec v => ρ g) fun i g => ι (localChar x v (side s i) g) := by
  rcases hc.deep _ (S.mem_primes.1 hv) with w | d
  · obtain rfl := hs w; exact h.flag v w
  obtain ⟨π, H⟩ := exists_hasFlag (ρ.comp (Dec v).subtype) (fun i => ι.toMonoidHom.comp (localChar x v (side s i)))
    (fun g => (of_rev (δ := fun i => ι (localChar x v i g)) (generic_loc h hv g)).1.trans (Equiv.sum_comp (side s) _).symm)
    ((exists_distinct hc hv).imp fun g hg i k e => (side s).injective (hg (by
      simp only [← res_localChar hU hc.seed hv]; exact congrArg _ (inj e))))
  exact flag_perm (π := π) H fun a b => Commute.map (x := a.1) (y := b.1) (Subtype.ext (d.commute ⟨a.2, a.1.2⟩ ⟨b.2, b.1.2⟩)) ρ

theorem exists_trace [IsNoetherianRing R] (P : Th.ComplexesTheorems) (hS : S.Large) (hx : Th.IsPointOfSheet x) {ι : R →+* Ω} (h : IsGeneric Th x ι ρ)
    [Algebra (S.𝔸 O (n + 1)) R] (ha : algebraMap _ R = x) :
    ∃ T : F.G → R, (∀ g, (ρ g).trace = ι (T g)) ∧ (∀ g, residue R (T g) = ∑ i, residualChar x i g) ∧
      ∀ k : ℕ, (Submodule.span (S.𝔸 O (n + 1)) (Set.range fun g => Ideal.Quotient.mk ((S.eis O _).map x ^ k) (T g))).FG := by
  have : ∀ g : F.G, ∃ w ∉ S, ∃ k : F.G, ↑k ∈ pKer S ∧ w.IsFrob F.G ↑(g * k) := fun g => by
    obtain ⟨w, -, hw, φ, hφ, k⟩ := exists_frobIs S g.2
    exact ⟨w, hw, ⟨_, pKer_le k⟩, k, by simpa⟩
  choose w hw k hk fr using this
  refine ⟨fun g => -(Th.hecke x (F.prime (w g))).coeff 1, fun g => ?_, fun g => ?_, fun m => ?_⟩
  · rw [map_neg, ← Polynomial.coeff_map, ← h.hecke _ (hw g) _ (fr g)]; simp [h.ker _ (hk g)]
  · have o := P.on_map hS hx (hx.near.map_finite (.of_surjective _ residue_surjective))
    rw [map_neg, ← Polynomial.coeff_map, ← (P.atLevel hS n).hecke_map x _ hx.near o _ (hw g),
      P.hecke_sums hS o (fun i => (IU_le_eis_ideal i).trans (eis_le_ker hx.near.seed)) (hw g) (fr g), coeff_prod, neg_neg, map_mul,
      toCl_pKer (hk g), mul_one]
    rfl
  generalize e : (S.eis O _).map x ^ m = J
  rcases subsingleton_or_nontrivial (R ⧸ J) with _ | _
  · exact Submodule.fg_bot.of_le fun _ _ => Subsingleton.elim _ _
  have := IsLocalRing.of_surjective' (Ideal.Quotient.mk J) Ideal.Quotient.mk_surjective
  have o := P.on_map hS hx (hx.near.map_finite (.of_surjective (Ideal.Quotient.mk J) Ideal.Quotient.mk_surjective))
  obtain ⟨c, hc, H⟩ := (P.atLevel hS n).hecke_bdd _ o m fun a ha =>
    Ideal.Quotient.eq_zero_iff_mem.2 (by rw [← e, ← Ideal.map_pow]; exact Ideal.mem_map_of_mem x ha)
  obtain ⟨u, hu⟩ := IsUnit.exists_left_inv (not_not.1 hc)
  refine (Submodule.fg_span_singleton (-u)).of_le (Submodule.span_le.2 (Set.range_subset_iff.2 fun g => ?_))
  obtain ⟨a, e⟩ := H _ (hw g) 1
  rw [(P.atLevel hS n).hecke_map x _ hx.near o _ (hw g), Polynomial.coeff_map] at e
  refine Submodule.mem_span_singleton.2 ⟨a, ?_⟩
  rw [Algebra.smul_def, ← Ideal.Quotient.mk_algebraMap, ha, ← Pt.map_apply, e, mul_neg, mul_comm, ← mul_assoc, hu, one_mul, map_neg]
end ArtinAllFields.EisensteinLadder.Lo
