import Gln.ArtinConjecture.AllFields.EveryField.LocalAtP.BasePointConstruction.Induction.FirstDefs
import Gln.ArtinConjecture.AllFields.EveryField.LocalAtP.ParallelSolutions.Operations
import Gln.ArtinConjecture.AllFields.EveryField.LocalAtP.ParallelSolutions.ParallelLoci
section
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.GrowthAtP
open ArtinAllFields ArtinAllFields.EF ArtinAllFields.EF.LocalAtP ArtinSoluble ArtinSoluble.CA ArtinAllFields.Gal ArtinAllFields.EF.RankInduction₂ Filter IsLocalRing
open scoped Classical Matrix
variable {p : ℕ} [Fact p.Prime] {O : Type} [CommRing O] [IsScal p O] {D : Setting p} {A : D.Cls}

theorem constantCoeff_fv_chainPoint (a n M : ℕ) (x : Fin (n + 1)) :
    MvPowerSeries.constantCoeff (fv (O := O) D a n M x) = 0 ∧ fv (O := O) D a n M x ≠ 0 := by
  have hX : ∀ y : Fin (n + 1), (MvPowerSeries.X y : R0 O n) ≠ 0 := fun y h => by
    simpa [MvPowerSeries.coeff_X] using congrArg (MvPowerSeries.coeff (Finsupp.single y 1)) h
  have hsub : ∀ y y' : Fin (n + 1), y < y' → (MvPowerSeries.X y - MvPowerSeries.X y' : R0 O n) ≠ 0 := by
    intro y y' hy h
    exact hy.ne (MvPowerSeries.X_inj.mp (sub_eq_zero.mp h))
  have hmix : mix (O := O) D a n ≠ 0 := by
    refine Finset.prod_ne_zero_iff.mpr fun y _ => ?_
    split_ifs
    · refine mul_ne_zero (hX y) (Finset.prod_ne_zero_iff.mpr fun y' _ => ?_)
      split_ifs with hy
      · exact hsub y y' hy.2
      · exact one_ne_zero
    · exact one_ne_zero
  unfold fv
  split_ifs
  · exact ⟨by simp, mul_ne_zero (hX x) (pow_ne_zero _ hmix)⟩
  · exact ⟨by simp, hX x⟩

end ArtinAllFieldsProofs.GrowthAtP
end
end

section
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.GrowthAtP
open ArtinAllFields ArtinAllFields.EF ArtinAllFields.EF.LocalAtP ArtinSoluble ArtinSoluble.CA ArtinAllFields.Gal ArtinAllFields.EF.RankInduction₂ IsLocalRing Polynomial

variable {p : ℕ} [Fact p.Prime] {D : Setting p} {J R R' : Type} {n k : ℕ} [CommRing R] [CommRing R']

theorem along_map (φ : R →+* R') (e : Fin (k + 1) → Fin (n + 1)) (P : Pl D J n R) :
    (P.along e).map φ = (P.map φ).along e := by
  have t : φ ∘ (0 : Fin k → R) = 0 := funext fun _ => φ.map_zero
  unfold Pl.along
  refine (Pl.push_map φ (f := fun y : Mat n R => y.submatrix e e) (f' := fun y : Mat n R' => y.submatrix e e) fun _ => rfl).trans ?_
  rw [t]
  congr 1
  funext v i
  rw [Function.comp_apply, ← Polynomial.coeff_map,
    Polynomial.map_modByMonic φ (monic_prod_of_monic _ _ fun _ _ => monic_X_sub_C _)]
  simp [RankInduction₂.poly, Polynomial.map_sum, Polynomial.map_prod]

end ArtinAllFieldsProofs.GrowthAtP
end
end

section
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.GrowthAtP
open ArtinAllFields ArtinAllFields.EF ArtinAllFields.EF.LocalAtP ArtinSoluble ArtinSoluble.CA ArtinAllFields.Gal ArtinAllFields.EF.RankInduction₂ Filter IsLocalRing
open scoped Classical Matrix
variable {p : ℕ} [Fact p.Prime] {O : Type} [CommRing O] [IsScal p O] {D : Setting p} {A : D.Cls}

theorem ker_along {k n : ℕ} (e : Fin (k + 1) → Fin (n + 1)) {P : Pl D Unit n (RootPowerSeriesRing O n)} {P' : Pl D Unit k (RootPowerSeriesRing O k)}
    (φ : RootPowerSeriesRing O k →ₐ[O] RootPowerSeriesRing O n) (inj : Function.Injective φ) (eq : P.along e = P'.map φ)
    (ev : ∀ i, P.hom O (Ser.X O i) = P.co i) (ev' : ∀ i, P'.hom O (Ser.X O i) = P'.co i)
    (sm : ∀ i, MvPowerSeries.constantCoeff (MvPowerSeries.constantCoeff (P.co i)) = 0)
    (sm' : ∀ i, MvPowerSeries.constantCoeff (MvPowerSeries.constantCoeff (P'.co i)) = 0) :
    (RingHom.ker (P.hom O)).comap (((uP O D Unit n).along e).hom O) = RingHom.ker (P'.hom O) := by
  clear sm sm'
  have mem {b : RootPowerSeriesRing O n} (h : MvPowerSeries.constantCoeff (MvPowerSeries.constantCoeff b) = 0) : b ∈ maximalIdeal _ := fun u =>
    not_isUnit_zero (h ▸ (u.map MvPowerSeries.constantCoeff).map MvPowerSeries.constantCoeff)
  have res (b : RootPowerSeriesRing O n) : ∃ c, b - algebraMap O (RootPowerSeriesRing O n) c ∈ maximalIdeal _ := by
    obtain ⟨c, hc⟩ := residue_surjective (R := O) (MvPowerSeries.constantCoeff (MvPowerSeries.constantCoeff b))
    exact ⟨c, mem (by simp [MvPowerSeries.algebraMap_apply, hc])⟩
  have : IsLocalHom (algebraMap O (RootPowerSeriesRing O n)) := ⟨fun c u => by
    have := (u.map MvPowerSeries.constantCoeff).map MvPowerSeries.constantCoeff
    simp only [MvPowerSeries.algebraMap_apply, MvPowerSeries.constantCoeff_C] at this
    exact isUnit_of_map_unit (residue O) c this⟩
  have : IsCNL (RootPowerSeriesRing O n) := {}
  have := Ser.isLocalHom_of_res (P.hom O) res
  have := Ser.isLocalHom_of_res ((P.hom O).comp (((uP O D Unit n).along e).hom O)) res
  have := Ser.isLocalHom_of_res (φ.comp (P'.hom O)) res
  have hP : (uP O D Unit n).map (P.hom O) = P := Pl.co_inj.2 fun a => by rw [Pl.co_map, uP, Pl.co_of, ev]
  have co (a) : P.hom O (((uP O D Unit n).along e).co a) = φ (P'.hom O (Ser.X O a)) := by
    rw [ev', ← Pl.co_map, ← Pl.co_map, ← eq]
    exact congrArg (fun Q => Q.co a) ((along_map (P.hom O).toRingHom e _).trans (congrArg (Pl.along e) hP))
  have m (a) : ((uP O D Unit n).along e).co a ∈ maximalIdeal _ := fun u =>
    (Ser.isLocalHom_iff (φ.comp (P'.hom O))).1 ‹_› a ((co a).subst (u.map (P.hom O)))
  have f : (P.hom O).comp (((uP O D Unit n).along e).hom O) = φ.comp (P'.hom O) := Ser.hom_ext _ _ fun a => by
    rw [AlgHom.comp_apply, AlgHom.comp_apply, show ((uP O D Unit n).along e).hom O (Ser.X O a) = _ from Ser.ev_X m a, co]
  ext r
  rw [Ideal.mem_comap, RingHom.mem_ker, RingHom.mem_ker, ← AlgHom.comp_apply, f, AlgHom.comp_apply, map_eq_zero_iff _ inj]

end ArtinAllFieldsProofs.GrowthAtP
end
end

section
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.GrowthAtP
open ArtinAllFields ArtinAllFields.EF ArtinAllFields.EF.LocalAtP ArtinSoluble ArtinSoluble.CA ArtinAllFields.Gal ArtinAllFields.EF.RankInduction₂ Filter IsLocalRing
open scoped Classical Matrix
variable {p : ℕ} [Fact p.Prime] {O : Type} [CommRing O] [IsScal p O] {D : Setting p} {A : D.Cls}

theorem l_mem (s : Seeds D) {a n : ℕ} {P : Pl D Unit n (RootPowerSeriesRing O n)} (hP : IsRootPt s A a n P) :
    (uP O D Unit n).l () ∈ RingHom.ker (P.hom O) := by
  rw [RingHom.mem_ker]
  show P.hom O (Ser.X O (.inr (.inl ()))) = 0
  rw [hP.ev]
  exact hP.l

end ArtinAllFieldsProofs.GrowthAtP
end
end

section
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.GrowthAtP
open ArtinAllFields ArtinAllFields.EF ArtinAllFields.EF.LocalAtP ArtinSoluble ArtinSoluble.CA ArtinAllFields.Gal ArtinAllFields.EF.RankInduction₂ Filter IsLocalRing
open scoped Classical Matrix
variable {p : ℕ} [Fact p.Prime] {O : Type} [CommRing O] [IsScal p O] {D : Setting p} {A : D.Cls}

theorem witness_fam (s : Seeds D) {a n : ℕ} {P : Pl D Unit n (RootPowerSeriesRing O n)} (hP : IsRootPt s A a n P) (v : WildPrime D.K) :
    ∃ γ : Gal.Dec v.1 →ₜ* Multiplicative ℤ_[p], (∃ g, γ g = 1 ∧ D.K.σ g.1 ≠ 0) ∧
      ∀ g i, γ g = 1 → (uP O D Unit n).δ v g i - 1 ∈ RingHom.ker (P.hom O) := by
  have mem : ∀ g : Gal.Dec v.1, g.1.1 ∈ s.F'.toSubgroup ⊓ D.E.E.toSubgroup := fun g =>
    ⟨s.galois.le (D.K_le_F g.1.2), D.K.le g.1.2⟩
  have dec : ∀ g : Gal.Dec v.1, g.1.1 ∈ v.1.place.D := fun g => g.2
  have zero : s.γ 1 = 0 := by
    have := s.anti.add 1 (one_mem _) 1 (one_mem _)
    simpa using this
  let γ : Gal.Dec v.1 →ₜ* Multiplicative ℤ_[p] :=
    { toFun := fun g => Multiplicative.ofAdd (s.γ g.1.1)
      map_one' := by simp [zero]
      map_mul' := fun g h => by
        simp [s.anti.add g.1.1 (mem g) h.1.1 (mem h)]
      continuous_toFun := continuous_ofAdd.comp
        (s.anti.cont.comp_continuous (continuous_subtype_val.comp continuous_subtype_val) mem) }
  refine ⟨γ, ?_, fun g i hg => ?_⟩
  · obtain ⟨g, hg, hσ, h0⟩ := s.kill v.1.place v.2
    exact ⟨⟨g, hg⟩, congrArg Multiplicative.ofAdd h0, hσ⟩
  · obtain ⟨f, hf, -, hδ⟩ := hP.chars
    have h0 : s.γ g.1.1 = 0 := Multiplicative.ofAdd.injective hg
    have hk : kindOf s (a + i.1) g.1.1 = 0 := by
      unfold kindOf
      split_ifs
      · exact s.triv' _ v.2 _ ⟨dec g, (mem g).1⟩
      · exact h0
    have h1 : chr O 0 (f i) = 1 := by
      rw [chr, PowerSeries.binomialSeries_zero, map_one, ← PowerSeries.coe_substAlgHom
        (PowerSeries.HasSubst.of_constantCoeff_zero (hf i).1), map_one]
    have e : (uP O D Unit n).δ v g i - 1 = Ser.X O (Sum.inl (SCo.loc (LCo.par (PCo.δ v g i)))) :=
      add_sub_cancel_left 1 _
    have e' : P.co (Sum.inl (SCo.loc (LCo.par (PCo.δ v g i)))) = P.δ v g i - 1 := rfl
    rw [RingHom.mem_ker, e, hP.ev, e', hδ, hk, h1, map_one, sub_self]

end ArtinAllFieldsProofs.GrowthAtP
end
end

section
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.GrowthAtP
open ArtinAllFields ArtinAllFields.EF ArtinAllFields.EF.LocalAtP ArtinSoluble ArtinSoluble.CA ArtinAllFields.Gal ArtinAllFields.EF.RankInduction₂ Filter IsLocalRing
open scoped Classical Matrix
variable {p : ℕ} [Fact p.Prime] {O : Type} [CommRing O] [IsScal p O] {D : Setting p} {A : D.Cls}

theorem pall_diag_toChain {n : ℕ} (S : D.K.Lev) :
    conditionSolutionIdeal O (0 : Exp Empty n) D.F (.diag { modp := True }) S ≤
      (conditionSolutionIdeal O (disc n) D.F (.diag { modp := True }) S).comap (((uP O D Unit n).toChain (disc n)).hom O) := by
  refine sup_le (le_trans ((⟨disc_ok, .inr rfl⟩ : Std D (disc n) D.F).toChain_le fun _ a i k => ?_) (Ideal.comap_mono le_sup_left))
    (Ideal.map_le_iff_le_comap.1 (le_sup_of_le_right ?_))
  · simp only [disc]; grind
  have m0 : ∀ a, ((uP O D Unit n).toChain (disc n)).co a ∈ maximalIdeal _ :=
    Pl.toChain_mem disc_ok Pl.uP_mem'
  rw [Cond.map_ideal, show (uP O D Empty n).toLoc.map _ = ((uP O D Unit n).toChain (disc n)).toLoc from
    congrArg (fun P : Pl D _ _ _ => P.toLoc) (Pl.map_hom (O := O) m0)]
  generalize uP O D Unit n = P
  have m {r} (h : (Cond.diag { modp := True }).Eqn O P.toLoc r) := h.mem
  have self (i : Fin (n + 1)) : (∏ a, P.l a ^ disc n a i i) = 1 := by simp [disc_ok.self]
  refine Ideal.span_le.2 fun r (e : Cond.Eqn O _ _ r) => SetLike.mem_coe.2 ?_
  cases e with
  | w => exact m .w
  | tri v g i k o => exact Ideal.mul_mem_left _ _ (m (.tri v g i k o))
  | chr v g i =>
    show scale (disc n) P.l (P.c v g).y i i - P.δ v g i ∈ _
    rw [scale, Matrix.of_apply, self, one_mul]; exact m (.chr v g i)
  | tors v g j a => exact Ideal.zero_mem _
  | wt v g i h a b => exact m (.wt v g i h a b)
  | zero j a => exact m (.zero j a)
  | cut v g i k a => exact Ideal.mul_mem_left _ _ (m (.cut v g i k a))
  | half v _ _ _ a => exact a.elim
  | tie v _ _ _ a => exact a.elim
  | modp a b c => exact m (.modp a b c)

end ArtinAllFieldsProofs.GrowthAtP
end
end

section
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.GrowthAtP
open ArtinAllFields ArtinAllFields.EF ArtinAllFields.EF.LocalAtP ArtinSoluble ArtinSoluble.CA ArtinAllFields.Gal ArtinAllFields.EF.RankInduction₂ Filter IsLocalRing
open scoped Classical Matrix
variable {p : ℕ} [Fact p.Prime] {O : Type} [CommRing O] [IsScal p O] {D : Setting p} {A : D.Cls}

theorem chain_pt (s : Seeds D) {n : ℕ} {Φ : PlainUniversalRing O D Unit n →ₐ[O] PowerSeries (ResidueField O)} (hΦ : IsSumPt O s Φ) :
    IsLocalHom (Φ.comp (((uP O D Unit n).toChain (disc n)).hom O)) ∧
      let P := (uP O D Empty n).map (Φ.comp (((uP O D Unit n).toChain (disc n)).hom O))
      (∀ j, P.t j = .X) ∧ (∀ v, (P.j (base D v)).y = 1) ∧ ∀ g ∈ D.k,
        P.r g = .diagonal fun i => (PowerSeries.binomialSeries ℤ_[p] (p ^ i.1 * s.γ₁ g)).map ((residue O).comp (padicIntHom p O)) := by
  have loc := hΦ.loc
  have := Ser.isLocalHom_ser (((uP O D Unit n).toChain (disc n)).hom O)
  refine ⟨⟨fun a u => .of_map (((uP O D Unit n).toChain (disc n)).hom O) a (.of_map Φ _ u)⟩, ?_⟩
  intro P
  have hP : P = ((uP O D Unit n).map Φ).toChain (disc n) := by
    refine (?_ : P = ((uP O D Unit n).toChain (disc n)).map Φ).trans (Pl.toChain_map Φ.toRingHom _)
    conv_rhs => rw [← Pl.map_hom (O := O) (Pl.toChain_mem disc_ok Pl.uP_mem')]
    rfl
  have sc (y : Mat n (PowerSeries (ResidueField O))) :
      scale (disc n) ((uP O D Unit n).map Φ).l y = Matrix.diagonal fun i => y i i := by
    refine Matrix.ext fun i k => ?_
    by_cases h : i = k
    · subst h; simp [scale, disc]
    · have l0 : Φ ((uP O D Unit n).l ()) = 0 := hΦ.l
      simp [scale, disc, h, l0]
  rw [hP]
  refine ⟨hΦ.t, fun v => ?_, fun g hg => ?_⟩
  · exact (sc _).trans ((congrArg Matrix.diagonal (funext (hΦ.j v))).trans Matrix.diagonal_one)
  · exact (sc _).trans (congrArg Matrix.diagonal (funext (hΦ.r g hg)))

end ArtinAllFieldsProofs.GrowthAtP
end
end
