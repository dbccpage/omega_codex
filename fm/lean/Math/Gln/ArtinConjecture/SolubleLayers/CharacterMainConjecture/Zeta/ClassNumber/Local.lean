import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.Zeta.ClassNumber.LocalUnits
import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.Zeta.ClassNumber.Lattice
import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.Zeta.ClassNumber.Different
import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.ExplicitReciprocity.LocalFields.Main
namespace ArtinSoluble.C.Zeta.TateFactorsClassNumber
open Z PadicHodge
variable {p : ℕ} [Fact p.Prime]

namespace Lat
open Function
set_option linter.unusedSectionVars false
variable {H : Subgroup (Γ p)} {K : Type} [NormedField K] [NormedAlgebra ℚ_[p] K] [FiniteDimensional ℚ_[p] K]
  [IsUltrametricDist K] (i : K →ₐ[ℚ_[p]] Qp p)

theorem norm_map (a : K) : ‖i a‖ = ‖a‖ := (P.norm_toCp_eq _).symm.trans (Rec.LF.norm_emb ((IsScalarTower.toAlgHom _ _ _).comp i) a)

theorem exists_field (ho : IsOpen (H : Set (Γ p))) [Fintype (Γ p ⧸ H)] : ∃ (K : Type) (_ : NormedField K) (_ : NormedAlgebra ℚ_[p] K)
    (i : K →ₐ[ℚ_[p]] Qp p), Module.finrank ℚ_[p] K = Fintype.card (Γ p ⧸ H) ∧ (∀ x, (∃ a, i a = x) ↔ ∀ s ∈ H, s x = x) ∧
      ∀ s : Γ p, (∀ a, s (i a) = i a) → s ∈ H := by
  obtain ⟨E, rfl⟩ : ∃ E : IntermediateField ℚ_[p] (Qp p), E.fixingSubgroup = H :=
    ⟨_, InfiniteGalois.fixingSubgroup_fixedField ⟨H, H.isClosed_of_isOpen ho⟩⟩
  refine ⟨E, inferInstance, ⟨fun r x => norm_smul_le r x.1⟩, E.val, E.finrank_eq_fixingSubgroup_index.trans Nat.card_eq_fintype_card,
    fun x => ?_, fun _ h => h⟩
  rw [← IntermediateField.mem_fixedField_iff, InfiniteGalois.fixedField_fixingSubgroup]
  exact ⟨fun ⟨a, e⟩ => e ▸ a.2, fun h => ⟨⟨x, h⟩, rfl⟩⟩

theorem exists_powers {σ : Type} [Fintype σ] [DecidableEq σ] (u : σ → units H) (hu : ∀ a, ‖(u a).1.1 - 1‖ < 1) :
    ∃ f : Multiplicative (σ → ℤ_[p]) →* units H, ∀ z,
      P.padicLogarithm (f z).1.1 = ∑ a, algebraMap ℚ_[p] _ (z.toAdd a) * P.padicLogarithm (u a).1.1 := by
  obtain ⟨χ, hχ⟩ := P.exists_chars_eq _ hu
  have c : Continuous fun z => (χ (.ofAdd z)).1 := Units.continuous_val.comp (χ.continuous.comp continuous_ofAdd)
  have mem : ∀ z, χ (.ofAdd z) ∈ units H := fun z => ⟨P.Log.norm_char χ _, fun s hs => by
    have cs : Continuous s := (AddMonoidHomClass.isometry_of_norm s fun x => (spectralNorm_eq_of_equiv s x).symm).continuous
    refine (DenseRange.piMap fun _ : σ => PadicInt.denseRange_natCast).induction_on z (isClosed_eq (cs.comp c) c) fun n => ?_
    rw [show Pi.map (fun _ => Nat.cast) n = ∑ a, n a • (Pi.single a 1 : σ → ℤ_[p]) by ext; simp [Pi.single_apply]]
    simp only [ofAdd_sum, ofAdd_nsmul, map_prod, map_pow, Units.coe_prod, Units.val_pow_eq_pow_val, hχ, (u _).2.2 s hs]⟩
  obtain ⟨f, hf⟩ : ∃ f : Multiplicative (σ → ℤ_[p]) →* units H, ∀ z, (f z).1 = χ (.ofAdd z.toAdd) :=
    ⟨χ.toMonoidHom.codRestrict _ fun z => mem z.toAdd, fun _ => rfl⟩
  exact ⟨f, fun z => by rw [hf, P.padicLog_char_eq_sum]; simp only [hχ]⟩

variable {i} (fix : ∀ x, (∃ a, i a = x) ↔ ∀ s ∈ H, s x = x)
include fix

theorem exists_log : ∃ (val : AddChar (Additive (units H)) K) (lg : Additive (units H) →+ K),
    (∀ u, i (val u) = u.toMul.1.1) ∧ ∀ u, i (lg u) = P.padicLogarithm u.toMul.1.1 := by
  have inj : Injective i := i.injective
  choose v hv using fun u : Additive (units H) => (fix _).2 u.toMul.2.2
  choose l hl using fun u : Additive (units H) => (fix (P.padicLogarithm u.toMul.1.1)).2 fun s hs => by rw [← P.padicLogarithm_galois u.toMul.2.1, u.toMul.2.2 s hs]
  exact ⟨⟨v, inj (by simp [hv]), fun _ _ => inj (by simp [hv])⟩,
    .mk' l fun a b => inj (by simp [hl, P.padicLogarithm_mul₂ a.toMul.2.1 b.toMul.2.1]), hv, hl⟩

theorem exists_split {σ : Type} [Fintype σ] [DecidableEq σ] (b : Module.Basis σ ℚ_[p] K) (hb : ∀ a, ‖a‖ ≤ 1 ↔ ∀ i, ‖b.repr a i‖ ≤ 1) :
    ∃ (μ : Type) (_ : CommGroup μ) (E : μ × Multiplicative (σ → ℤ_[p]) ≃* units H) (e : Module.Basis σ ℚ_[p] K),
      (∀ z, P.padicLogarithm (E z).1.1 = i (∑ a, (z.2.toAdd a : ℚ_[p]) • e a)) ∧
      ‖b.det e‖ = ‖(Nat.card μ : ℚ_[p])‖ * ‖(Nat.card (IsLocalRing.ResidueField (Rec.LF.O K)) : ℚ_[p])‖ := by
  have inj : Injective i := i.injective
  obtain ⟨val, lg, hv, hl⟩ := exists_log fix
  obtain ⟨e, pr, span, det⟩ := exists_units (Rec.LF.nonempty_unif p K).some b hb val
    (fun u v h => Additive.toMul.injective (Subtype.ext (Units.ext (by rw [← hv, h, hv]))))
    (fun u => by rw [← norm_map i, hv, u.toMul.2.1]) (fun a h => by
      rw [← norm_map i] at h
      exact ⟨.ofMul ⟨.mk0 (i a) (norm_ne_zero_iff.1 (ne_zero_of_eq_one h)), h, (fix _).1 ⟨a, rfl⟩⟩, inj (hv _)⟩)
    lg fun u => by simp only [← norm_map i, map_sub, map_one, map_natCast, hv, hl]; exact P.norm_padicLogarithm
  choose u near hu using pr
  obtain ⟨f, hf⟩ := exists_powers (fun a => (u a).toMul) fun a => by simpa only [← norm_map i, map_sub, map_one, hv] using near a
  replace hf : ∀ z, lg (.ofMul (f z)) = ∑ a, (z.toAdd a : ℚ_[p]) • e a := fun z => inj (by
    simp only [map_sum, Algebra.smul_def, map_mul, i.commutes, ← hu, hl, toMul_ofMul, hf])
  obtain ⟨μ, mem, card⟩ : ∃ μ : Subgroup (units H), (∀ x, x ∈ μ ↔ lg (.ofMul x) = 0) ∧ Nat.card μ = Nat.card lg.ker :=
    ⟨lg.ker.toSubgroup', fun _ => .rfl, rfl⟩
  have key : ∀ z, lg (.ofMul (μ.subtype.coprod f z)) = ∑ a, (z.2.toAdd a : ℚ_[p]) • e a := fun z => by simp [hf, ← mem]
  have bij : Bijective (μ.subtype.coprod f) := by
    refine ⟨fun x y h => ?_, fun x => ?_⟩
    · have : x.2 = y.2 := Multiplicative.toAdd.injective <| funext fun a => PadicInt.ext (by
        simpa only [key, e.repr_sum_self] using congr(e.repr (lg (.ofMul $h)) a))
      exact Prod.ext (by simpa [this] using h) this
    obtain ⟨z, hz⟩ := span (.ofMul x)
    exact ⟨(⟨x / f (.ofAdd z), by simp [mem, hf, hz]⟩, .ofAdd z), by simp⟩
  exact ⟨μ, _, .ofBijective _ bij, e, fun z => by rw [← key, hl, toMul_ofMul, MulEquiv.ofBijective_apply], card ▸ det⟩

theorem isCompl (B : Base p) (F : IntermediateField ℚ Qb) [NumberField F] (g : GQ) (hH : locGrp B F g = H) :
    ∃ j : F →+* K, (∀ x, i (j x) = B.emb g x) ∧ IsCompl p (pl F (B.inducedPlace g)) j := by
  have inj : Injective i := i.injective
  have mem : ∀ s, s ∈ H ↔ ∀ x : F, s (B.emb g x) = B.emb g x := fun s => by
    simp only [← B.emb_loc, (B.emb g).injective.eq_iff, ← hH]; rfl
  obtain ⟨j, hj⟩ : ∃ j : F →+* K, ∀ x, i (j x) = B.emb g x := by
    choose j hj using fun x : F => (fix _).2 fun s h => (mem s).1 h x
    exact ⟨.mk' ⟨⟨j, inj (by simp [hj])⟩, fun _ _ => inj (by simp [hj])⟩ fun _ _ => inj (by simp [hj]), hj⟩
  have le : ∀ g (x y : F), ‖B.emb g x‖ ≤ ‖B.emb g y‖ ↔ (pl F (B.inducedPlace g)).valuation F x ≤ (pl F (B.inducedPlace g)).valuation F y :=
    fun g x y => by rw [← norm_emb_le_iff, ← PadicComplex.norm_extends, ← PadicComplex.norm_extends, B.coe_emb, B.coe_emb]; rfl
  refine ⟨j, hj, (AddMonoidHomClass.isometry_of_norm i (norm_map i)).isEmbedding.dense_iff.2 fun a => ?_,
    fun x y => by simp only [← norm_map i, hj, le], fun σ => ?_⟩
  · obtain ⟨C, hC⟩ : ∃ C : Subfield (Qp p), C = closure (Set.range (i ∘ j)) := ⟨(i.toRingHom.comp j).fieldRange.topologicalClosure, rfl⟩
    rw [← Set.range_comp, ← hC]
    have alg : ∀ x, algebraMap ℚ_[p] _ x ∈ C := fun x => (Padic.denseRange_ratCast p).induction_on x
      (IsClosed.preimage (t := (C : Set (Qp p))) (continuous_algebraMap _ _) (hC ▸ isClosed_closure))
      fun q => by rw [map_ratCast]; exact SubfieldClass.ratCast_mem C q
    exact (InfiniteGalois.fixedField_fixingSubgroup (C.toIntermediateField alg)).le fun s =>
      (fix _).1 ⟨a, rfl⟩ s ((mem s).2 fun x => s.2 ⟨_, hC.ge (subset_closure ⟨x, hj x⟩)⟩)
  obtain ⟨h, hh⟩ : ∃ h, ∀ x : F, B.emb h x = σ x := by
    let _ := σ.toRingHom.toAlgebra
    have : Algebra.IsAlgebraic F Qb := .tower_top (K := ℚ) F
    have τ : Qb →ₐ[F] Qp p := IsAlgClosed.lift
    exact (B.emb_bijective.2 τ).imp fun h e => by rw [e]; exact τ.commutes
  by_cases e : pl F (B.inducedPlace h) = pl F (B.inducedPlace g)
  · obtain ⟨k, hk, e⟩ := (place_eq_iff_exists_smul F).1 e
    obtain ⟨s, hs⟩ := (B.inducedPlace_eq_iff g (h * k⁻¹)).1 (by rw [B.inducedPlace_mul, inv_inv, e])
    refine .inl ⟨s.toAlgHom.comp i, fun x => show s (i (j x)) = _ from ?_⟩
    rw [hj, ← B.emb_loc, ← B.emb_mul, ← hs, B.emb_mul, show k⁻¹ x = x from inv_mem hk x, hh]
  · exact .inr ⟨_, e, fun x k => by simpa [hh] using (le h x 1).2 (by simpa using k)⟩

omit fix in
theorem norm_vol {F : Type} [Field F] [NumberField F] {v : Pl F} {j : F →+* K} (h : IsCompl p v j) (ι : ℝ →+* ℂ_[p]) :
    ‖(v.asIdeal.absNorm : ℂ_[p])‖ * Rec.rootDisc p K * ‖ι (vol {v})‖ = 1 := by
  obtain ⟨U⟩ := Rec.LF.nonempty_unif p K
  have q := h.absNorm.trans (Rec.LF.card_residue U)
  have d := eq_inv_of_mul_eq_one_left h.different
  have pos := Rec.LF.rootDisc_pos (p := p) (K := K)
  rw [vol, finprod_mem_singleton, map_div₀, norm_div]
  generalize multiplicity v.asIdeal _ = m at d
  have : ‖ι √((v.asIdeal.absNorm : ℝ) ^ m)‖ = Rec.rootDisc p K := by
    rw [← sq_eq_sq₀ (norm_nonneg _) pos.le, ← norm_pow, ← map_pow, Real.sq_sqrt (by positivity), d, q]
    simp [Rec.LF.norm_p p ℂ_[p]]
  rw [this, mul_assoc, mul_div_cancel₀ _ pos.ne', ← norm_mul, ← norm_pred (p := p) (Rec.LF.f_pos U) dvd_rfl |>.congr_right,
    ← norm_algebraMap' ℂ_[p] (_ : ℚ_[p]), q, Nat.cast_pred (NeZero.pos _)]
  simp only [map_sub, map_one, map_inv₀, map_natCast, mul_sub, mul_one, mul_inv_cancel₀ (NeZero.ne ((p ^ U.f : ℕ) : ℂ_[p]))]

omit fix in
theorem det_emb {σ : Type} [Fintype σ] [DecidableEq σ] (b : Module.Basis σ ℚ_[p] K) (τ : σ → Rec.Emb p K) (e : σ → K) :
    (Matrix.of fun s a => τ s (e a)).det = (Matrix.of fun s a => τ s (b a)).det * algebraMap _ _ (b.det e) := by
  rw [b.det_apply, RingHom.map_det, ← Matrix.det_mul]
  refine congrArg _ (Matrix.ext fun s a => ?_)
  rw [Matrix.of_apply, ← b.sum_repr (e a), map_sum, Matrix.mul_apply]
  exact Finset.sum_congr rfl fun k _ => by rw [map_smul, Algebra.smul_def, mul_comm]; rfl

end Lat

theorem exists_coords (B : Base p) {H : Subgroup (Γ p)} (ho : IsOpen (H : Set (Γ p))) [Fintype (Γ p ⧸ H)] [DecidableEq (Γ p ⧸ H)] :
    ∃ c : Coords H, ∀ (F : IntermediateField ℚ Qb) [NumberField F] (g : GQ), locGrp B F g = H →
      ‖c.M.det‖ * ‖B.ι (vol {pl F (B.inducedPlace g)})‖ = ‖(Nat.card c.μ : ℂ_[p])‖ := by
  obtain ⟨K, _, _, i, rank, fix, gal⟩ := Lat.exists_field ho
  have : FiniteDimensional ℚ_[p] K := .of_finrank_pos (rank ▸ Fintype.card_pos)
  have := Rec.LF.ultra p K
  obtain ⟨τ, hτ⟩ : ∃ τ : Γ p ⧸ H → Rec.Emb p K, ∀ s a, τ s a = P.toPadicComplex₂ (s.out (i a)) :=
    ⟨fun s => (IsScalarTower.toAlgHom _ _ _).comp (s.out.toAlgHom.comp i), fun _ _ => rfl⟩
  lift τ to Γ p ⧸ H ≃ Rec.Emb p K using (Fintype.bijective_iff_injective_and_card τ).2 ⟨fun s t e => by
    rw [← s.out_eq', ← t.out_eq']
    exact QuotientGroup.eq.2 (gal _ fun a => s.out.symm_apply_eq.2 (P.toPadicComplex₂.injective ((hτ t a).symm.trans (e ▸ hτ s a)))),
    by rw [Rec.LF.card_emb, rank]⟩
  obtain ⟨b, hb, disc⟩ := Rec.exists_intBasis p K
  obtain ⟨μ, _, E, e, log, det⟩ := Lat.exists_split fix (b.reindex τ.symm) fun a => by simpa using (hb a).trans τ.surjective.forall
  have : Finite μ := Nat.finite_of_card_ne_zero fun h => ((b.reindex τ.symm).isUnit_det e).ne_zero (by simpa [h] using det)
  refine ⟨⟨μ, E, .of fun a s => s.out (i (e a)), fun z s => ?_⟩, fun F _ g hH => ?_⟩
  · rw [P.padicLogarithm_galois (E z).2.1, log]
    simp only [map_sum, map_smul, Matrix.of_apply]
    exact Finset.sum_congr rfl fun a _ => (s.out.toLinearMap.map_smul _ _).trans (algebraMap_smul ℚ_[p] (z.2.toAdd a) _)
  obtain ⟨j, -, h⟩ := Lat.isCompl fix B F g hH
  have nn : ∀ m : ℕ, ‖(m : ℚ_[p])‖ = ‖(m : ℂ_[p])‖ := fun m => by rw [← norm_algebraMap' ℂ_[p] (m : ℚ_[p]), map_natCast]
  have m₁ : P.toPadicComplex₂.mapMatrix (.of fun a (s : Γ p ⧸ H) => s.out (i (e a))) = (Matrix.of fun s a => τ s (e a)).transpose :=
    Matrix.ext fun _ _ => (hτ _ _).symm
  have m₂ : (Matrix.of fun s a => τ s (b.reindex τ.symm a)) = (Matrix.of fun σ τ : Rec.Emb p K => σ (b τ)).submatrix τ τ := by ext; simp
  dsimp only
  rw [← P.norm_toCp_eq, RingHom.map_det, m₁, Matrix.det_transpose, Lat.det_emb (b.reindex τ.symm), m₂, Matrix.det_submatrix_equiv_self,
    norm_mul, disc, norm_algebraMap', det, nn, nn, ← h.absNorm]
  have := Lat.norm_vol h (B.ι.comp Complex.ofRealHom)
  rw [RingHom.comp_apply, Complex.ofRealHom_eq_coe] at this
  linear_combination ‖(Nat.card μ : ℂ_[p])‖ * this

end ArtinSoluble.C.Zeta.TateFactorsClassNumber
