import Gln.ArtinConjecture.SolubleLayers.AutomorphicForms.AutomorphicFamilies.ChangeOfWeight.LatticeMaps
import Gln.ArtinConjecture.GaloisFields.Families.CoefficientLattice.NormalizedDiagonalPreservesLattice
import Gln.ArtinConjecture.GaloisFields.Families.Nebentypus.WeightLattice
import Gln.ArtinConjecture.GaloisFields.Families.Nebentypus.AlgebraicFiniteFactorisation
import Gln.ArtinConjecture.GaloisFields.Families.ComparisonMap.LocalBlockClearing
noncomputable section
set_option maxHeartbeats 800000
namespace ArtinSoluble.X.ChangeOfWeight₂
open ArtinGalois.Fam ArtinGaloisProofs.NormalizedDiagonalPreservesLattice Filter Topology NumberField
open DworkFamily.St (Ql)
variable {B : ArtinGalois.Fam.Base} {D : Datum B} {c : Coef B} {lam : ArtinGalois.Fam.RegularWeightTuple D} {χ : Arith D} {W0 : BasicWeightData D}

def Same (lam : ArtinGalois.Fam.RegularWeightTuple D) : Prop := ∀ τ, (∑ i, if i = lastIndex₂ D then 0 else lam.l τ i) = ex D
theorem same_basic : Same (basic D) := fun _ => rfl
theorem same_lam : Same (lamOf χ) := fun _ => Fintype.sum_congr _ _ fun _ => ite_congr rfl (fun _ => rfl) fun n =>
  add_eq_left.2 (if_neg fun e => n (Fin.ext (Nat.eq_sub_of_add_eq e)))
theorem Same.ok (h : Same lam) (W : LowestWeightDataChoice D lam) (τ) : Ok (W τ).k (lastIndex₂ D) (ex D) (W τ).S := ⟨(W τ).stab, h τ ▸ support (W τ) _ le_last⟩

theorem pin_pair {W} (h : IsBuiltFromBasicWeight W0 χ W) (O τ) : ∃ α, Pair O (lastIndex₂ D) (ex D) (χ.m τ) (W τ).k W0.k (W τ).S W0.S α := by
  have o₀ : Ok W0.k (lastIndex₂ D) (ex D) W0.S := same_basic.ok (WFb W0) τ
  have o := same_lam.ok W τ
  specialize h τ
  generalize W τ = V at h o ⊢
  obtain z | pos := (χ.m τ).eq_zero_or_pos
  · have e : (lamOf χ).l τ = (basic D).l τ := by ext; simp [lamOf, z]
    replace h := h.1 z
    generalize (lamOf χ).l τ = a at V e
    subst e; cases h
    exact ⟨_, z ▸ o₀.pair_id⟩
  obtain ⟨em, ek, t, f, ev, e⟩ := h.2 pos
  clear h
  generalize V.S = S at o e ⊢
  generalize V.m = m at S em
  subst em
  rw [ek] at o ⊢
  exact ⟨_, o₀.pair o pos.ne' W0.vS (weyl_gen W0) (by simp only [eq_of_heq e, ev, map_sum, up_tprod])⟩

theorem in_P {i : Fac D} (h : χ.m i.tau ≠ 0) : D.LiesAbovePlaceSet₂ D.P i.1.1 := of_not_not fun n => h (χ.m0 _ fun v m k => n ⟨v, m, by
  obtain ⟨P, mx, o⟩ := i.1.1.asIdeal.exists_maximal_ideal_liesOver_of_isIntegral (S := DworkFamily.St.Zb)
  obtain ⟨u, o⟩ : ∃ u : RamanujanSelberg.Pl D.F, PlaceLiesAbove i.1.1 u := ⟨⟨P.under (𝓞 D.F), inferInstance, NeZero.ne _⟩, P, mx, o.1.symm, rfl⟩
  rwa [show v = u from IsDedekindDomain.HeightOneSpectrum.ext (Ideal.ext fun x => (k x).trans ((mem_asIdeal_iff_incl_mem_of_liesOver D.hFK o x).trans (ind i _)).symm)]⟩)

variable (hE : ∀ (σ : D.K →+* Ql B.p) x, σ x ∈ c.Ep)

theorem mem_span {s t : CoeffIntegerSubring c} (s0 : s.1 ≠ 0) (h : ‖t.1‖ ≤ ‖s.1‖) : t ∈ Ideal.span {s} :=
  Ideal.mem_span_singleton'.2 ⟨⟨t / s, show _ ∈ c.Ep from div_mem t.2.1 s.2.1,
    show ‖t.1 / s.1‖ ≤ 1 by rwa [norm_div, div_le_one (norm_pos_iff.2 s0)]⟩, Subtype.ext (div_mul_cancel₀ _ s0)⟩

include hE in
open Classical in
theorem last_row (i : Fac D) (P : D.LiesAbovePlaceSet₂ D.P i.1.1) (k : ℕ) : ∀ᶠ cc in atTop, ∀ u ∈ LevelSubgroup D 0 cc, ∃ s : CoeffIntegerSubring c,
    s = i.2.1 (lowerBlockDet D (D.N - 1) (atW D i.1.1 u)) ^ (if Str D i.1.1 then 1 else -1 : ℤ) ∧
    ∀ j, ‖(embeddingFactorHom D i (pPart D u)).1 (lastIndex₂ D) j - if j = lastIndex₂ D then s.1 else 0‖ ≤ ‖(B.p ^ k : Ql B.p)‖ := by
  obtain ⟨q, eq⟩ : ∃ q, (B.p ^ k : Ql B.p) = i.2.1 q := ⟨B.p ^ k, by simp⟩
  have q0 : i.2.1 q ≠ 0 := eq ▸ pow_ne_zero _ (NeZero.ne _)
  have v0 : Valued.v q ≠ 0 := by simpa using q0
  filter_upwards [eventually_ge_atTop 1, eventually_ge_atTop (Valued.v q).log.natAbs] with cc pos big u m
  have small {x} (h : Valued.v x ≤ WithZero.exp (-cc : ℤ)) : ‖i.2.1 x‖ ≤ ‖i.2.1 q‖ := by
    rw [← div_le_one (norm_pos_iff.2 q0), ← norm_div, ← map_div₀]
    refine ArtinGaloisProofs.LatticeIntegralStability.norm_emb _ i.2.2 ?_
    rw [map_div₀, div_le_one₀ (zero_lt_iff.2 v0)]
    exact h.trans ((WithZero.le_log_iff_exp_le v0).1 (by omega))
  obtain ⟨⟨o, a⟩, -, b⟩ := ArtinGaloisProofs.LowestWeightNebentypus.J_of_levelSubgroup pos m P
  have lt {j : Fin D.N} (n : j ≠ lastIndex₂ D) : j.1 < D.N - 1 := (le_last j).lt_of_ne n
  rw [ArtinGaloisProofs.UOperatorLatticeComparison.lowerBlockDet_eq_last_entry, eq]
  by_cases s : Str D i.1.1 <;> simp only [s, if_true, if_false] at a b ⊢
  · refine ⟨⟨_, ArtinGaloisProofs.LowestWeightNebentypus.continuous_embedding_mem_integers hE _ i.2.2 (o.1 _ _)⟩, (zpow_one _).symm, fun j => ?_⟩
    rw [ArtinGaloisProofs.LatticeIntegralStability.factorComponent_of_up ((up_iff i).2 s)]
    split_ifs with n
    · simp [n, pPart]
    · rw [sub_zero]; exact small (a _ _ ⟨le_rfl, lt n⟩)
  rw [ArtinGaloisProofs.LatticeIntegralStability.factorComponent_of_not_up (mt (up_iff i).1 s), pPart]
  generalize atW D i.1.1 u = g at o b ⊢
  have e := congrFun₂ g.mul_inv (lastIndex₂ D) (lastIndex₂ D)
  rw [Matrix.mul_apply, Matrix.one_apply_eq, Fintype.sum_eq_add_sum_compl (lastIndex₂ D)] at e
  have le : Valued.v (g.1 (lastIndex₂ D) (lastIndex₂ D) * g⁻¹.1 (lastIndex₂ D) (lastIndex₂ D) - 1) ≤ WithZero.exp (-cc : ℤ) := by
    rw [← e, sub_add_cancel_left, Valuation.map_neg]
    exact Valuation.map_sum_le _ fun j m => (map_mul ..).trans_le (mul_le_of_le_one_of_le (o.1 _ _) (b _ _ ⟨lt (by simpa using m), le_rfl⟩))
  have one : Valued.v (g.1 (lastIndex₂ D) (lastIndex₂ D)) = 1 := by
    have := Valued.v.map_one_add_of_lt (le.trans_lt (WithZero.exp_lt_exp.2 (show (-cc : ℤ) < 0 by omega)))
    rw [add_sub_cancel, map_mul] at this
    exact (o.1 _ _).antisymm (this.ge.trans (mul_le_of_le_one_right' (o.2 _ _)))
  refine ⟨⟨_, ArtinGaloisProofs.LowestWeightNebentypus.continuous_embedding_mem_integers hE _ i.2.2 (x := (g.1 (lastIndex₂ D) (lastIndex₂ D))⁻¹) (by rw [map_inv₀, one, inv_one])⟩, by simp, fun j => ?_⟩
  split_ifs with n
  · have := small (x := g⁻¹.1 j (lastIndex₂ D) - (g.1 (lastIndex₂ D) (lastIndex₂ D))⁻¹) (by
      rwa [← one_mul (Valued.v _), ← one, ← map_mul, mul_sub, mul_inv_cancel₀ (Valued.v.ne_zero_iff.1 (one.trans_ne one_ne_zero)), n])
    rw [map_sub] at this; exact this
  · rw [sub_zero]; exact small (b _ _ ⟨lt n, le_rfl⟩)

variable [Fintype (Fac D)] {R : Type} [CommRing R] [Algebra c.O R]

theorem coefficientModule_finite [IsNoetherianRing c.O] (W : LowestWeightDataChoice D lam) : Module.Finite c.O (WeylModuleLattice (CoeffIntegerSubring c) W) := by
  classical
  refine .of_fg ((Submodule.fg_span (Set.finite_range fun d : ∀ i : Fac D, Fin (W i.tau).m → Fin D.N =>
    (PiTensorProduct.tprod (Ql B.p) fun i => StandardTensor (d i) : AmbientWeightTensorSpace W))).of_le (Submodule.span_le.2 ?_))
  rintro _ ⟨f, m, rfl⟩
  rw [show f = _ from funext fun i => ArtinGaloisProofs.NormalizedDiagonalPreservesLattice.expand (f i), MultilinearMap.map_sum]
  refine Submodule.sum_mem _ fun d _ => ?_
  rw [MultilinearMap.map_smul_univ]
  exact Submodule.smul_mem _ (⟨_, prod_mem fun i _ => (mem_lat.1 (m i)).2 (d i)⟩ : c.O) (Submodule.subset_span (Set.mem_range_self d))

theorem vRep_eq_piTensorProduct_map (W : LowestWeightDataChoice D lam) (g) : WeylModulePadicRepresentation W g = PiTensorProduct.map fun i : Fac D => (W i.tau).ξ (embeddingFactorHom D i g) := rfl

def Diag (g : PadicGeneralLinearProduct D) (t : Fac D → CoeffIntegerSubring c) : Prop := ∀ i, (t i).1 ≠ 0 ∧ (embeddingFactorHom D i g).1 = DiagonalWithOneAt (lastIndex₂ D) (t i).1
def normalizedWeylAction (W : LowestWeightDataChoice D lam) (g : PadicGeneralLinearProduct D) (t : Fac D → CoeffIntegerSubring c) : Module.End (Ql B.p) (AmbientWeightTensorSpace W) := (∏ i, ((t i).1 ^ ex D)⁻¹) • WeylModulePadicRepresentation W g
variable (c R) in
abbrev rd {W : LowestWeightDataChoice D lam} (f : Module.End (Ql B.p) (AmbientWeightTensorSpace W)) := red R (WeylModuleLattice (CoeffIntegerSubring c) W) (WeylModuleLattice (CoeffIntegerSubring c) W) f

theorem Diag.mem {g} {t : Fac D → CoeffIntegerSubring c} (d : Diag g t) (h : Same lam) (W : LowestWeightDataChoice D lam) : ∀ x ∈ WeylModuleLattice (CoeffIntegerSubring c) W, normalizedWeylAction W g t x ∈ WeylModuleLattice (CoeffIntegerSubring c) W := by
  rw [normalizedWeylAction, vRep_eq_piTensorProduct_map, ← tensorMap_smul]
  refine map_mem_tensorLattice fun i x m => ?_
  have := (h.ok W i.tau).zt_mem_lattice (t i) m
  rw [← (h.ok W _).torusContraction_eq (d i).1 (d i).2 (mem_lat.1 m).1] at this; exact this

include hE in
theorem fibre {W} (pin : IsBuiltFromBasicWeight W0 χ W) (nil : IsNilpotent (B.p : R)) : ∃ α : MaW D c (WeylModuleLattice (CoeffIntegerSubring c) W) R →ₗ[R] MaW D c (WeylModuleLattice (CoeffIntegerSubring c) (WFb W0)) R,
    (∀ᶠ cc in atTop, ∀ u ∈ LevelSubgroup D 0 cc, IsIntegralAboveP (pPart D u) → ∃ a : CoeffIntegerSubring c, a = algebraicNebentypusPart χ u ∧
      α ∘ₗ rd c R (WeylModulePadicRepresentation W (pPart D u)) = algebraMap _ R a • (rd c R (WeylModulePadicRepresentation _ (pPart D u)) ∘ₗ α)) ∧
    ∀ g (t : Fac D → CoeffIntegerSubring c), Diag g t → α ∘ₗ rd c R (normalizedWeylAction W g t) = rd c R (normalizedWeylAction _ g t) ∘ₗ α ∧ ((∀ i : Fac D, D.LiesAbovePlaceSet₂ D.P i.1.1 → ‖(t i).1‖ < 1) →
      ∃ (s : R) (β : _ →ₗ[R] _), IsNilpotent s ∧ (∃ E, rd c R (normalizedWeylAction W g t) = β ∘ₗ α + s • E) ∧ ∃ E, rd c R (normalizedWeylAction _ g t) = α ∘ₗ β + s • E) := by
  classical
  have this (i : Fac D) : ∃ α, Pair (CoeffIntegerSubring c) (lastIndex₂ D) (ex D) (χ.m i.tau) (W i.tau).k (WFb W0 i.tau).k (W i.tau).S (WFb W0 i.tau).S α := pin_pair pin _ _
  generalize WFb W0 = V at this ⊢
  choose α h using this
  obtain ⟨k, nil⟩ := nil
  have p0 : (B.p ^ k : CoeffIntegerSubring c).1 ≠ 0 := pow_ne_zero k (NeZero.ne (B.p : Ql B.p))
  replace nil : algebraMap (CoeffIntegerSubring c) R (B.p ^ k) = 0 := by simpa using nil
  have mα : ∀ x ∈ WeylModuleLattice (CoeffIntegerSubring c) W, PiTensorProduct.map α x ∈ WeylModuleLattice (CoeffIntegerSubring c) V := map_mem_tensorLattice fun i => (h i).lat
  refine ⟨red R _ _ (PiTensorProduct.map α), ?_, fun g t d => ⟨?_, fun lt => ?_⟩⟩
  · filter_upwards [eventually_all.2 fun i => eventually_imp_distrib_left.2 (last_row hE i · k)] with cc row u m int
    choose! s es row using (row · · u m)
    refine ⟨∏ i, s i ^ χ.m i.tau, ?_, ?_⟩
    · rw [algebraicNebentypusPart, finprod_eq_prod_of_fintype]
      push_cast
      refine Fintype.prod_congr _ _ fun i => ?_
      by_cases P : D.LiesAbovePlaceSet₂ D.P i.1.1
      · rw [finprod_eq_if, if_pos P, es i P, zpow_mul', zpow_natCast]
      · rw [finprod_eq_if, if_neg P, of_not_not (mt (in_P (χ := χ)) P), pow_zero]
    have mV (x m) := ArtinGaloisProofs.LowestWeightNebentypus.weightRep_mem_weightLattice hE V int (mα x m)
    rw [red_comp mα fun _ => ArtinGaloisProofs.LowestWeightNebentypus.weightRep_mem_weightLattice hE W int, red_comp (fun _ => ArtinGaloisProofs.LowestWeightNebentypus.weightRep_mem_weightLattice hE V int) mα, ← red_smul (f := _ ∘ₗ _) _ mV]
    refine (red_sub (R := R) (f := PiTensorProduct.map α ∘ₗ WeylModulePadicRepresentation W (pPart D u)) (g := (∏ i, s i ^ χ.m i.tau).1 • (WeylModulePadicRepresentation V (pPart D u) ∘ₗ PiTensorProduct.map α)) p0
      (fun x m => Submodule.smul_mem _ (∏ i, s i ^ χ.m i.tau) (mV x m)) ?_).elim fun E e => by rwa [nil, zero_smul, add_zero] at e
    rw [vRep_eq_piTensorProduct_map, vRep_eq_piTensorProduct_map, ← PiTensorProduct.map_comp, ← PiTensorProduct.map_comp, SubmonoidClass.coe_finset_prod, ← tensorMap_smul]
    exact tensorLattice_map_sub_mem (fun i x m => Submodule.smul_mem _ (s i ^ χ.m i.tau) (ArtinGaloisProofs.LatticeIntegralStability.lat_act _ (ArtinGaloisProofs.LowestWeightNebentypus.factor_integral_of_isIntegralAboveP hE int i) ((h i).lat x m)))
      fun i => (h i).act (ArtinGaloisProofs.LowestWeightNebentypus.factor_integral_of_isIntegralAboveP hE int i) _ (s i) fun n j => mem_span p0 (by have := row i (in_P n) j; split_ifs at this ⊢ <;> exact this)
  · rw [red_comp mα (d.mem same_lam W), red_comp (d.mem same_basic V) mα, normalizedWeylAction, normalizedWeylAction, LinearMap.comp_smul, LinearMap.smul_comp, vRep_eq_piTensorProduct_map, vRep_eq_piTensorProduct_map,
      ← PiTensorProduct.map_comp, ← PiTensorProduct.map_comp]
    exact congrArg _ (congrArg _ (congrArg _ (funext fun i => LinearMap.ext ((h i).dm (d i).2))))
  obtain ⟨s, ms, mx⟩ := Set.exists_max_image _ (fun s : CoeffIntegerSubring c => ‖s.1‖) (((Set.toFinite {i : Fac D | D.LiesAbovePlaceSet₂ D.P i.1.1}).image t).insert (B.p : CoeffIntegerSubring c)) (Set.insert_nonempty ..)
  obtain ⟨s0, s1⟩ : s.1 ≠ 0 ∧ ‖s.1‖ < 1 := by
    obtain rfl | ⟨i, P, rfl⟩ := ms
    exacts [⟨NeZero.ne (B.p : Ql B.p), norm_p_lt⟩, ⟨(d i).1, lt i P⟩]
  choose β lat b₁ b₂ using fun i => (h i).inv (t i) _ (d i).1 (d i).2 fun n => mem_span s0 (mx _ (.inr ⟨i, in_P n, rfl⟩))
  have mβ : ∀ x ∈ WeylModuleLattice (CoeffIntegerSubring c) V, PiTensorProduct.map β x ∈ WeylModuleLattice (CoeffIntegerSubring c) W := map_mem_tensorLattice lat
  refine ⟨algebraMap _ R s, red R _ _ (PiTensorProduct.map β), (exists_pow_lt_of_lt_one (norm_pos_iff.2 p0) s1).imp fun n lt => ?_, ?_, ?_⟩
  · rw [← zero_dvd_iff, ← nil, ← map_pow]
    exact map_dvd _ (Ideal.mem_span_singleton.1 (mem_span p0 ((norm_pow s.1 n).trans_le lt.le)))
  · rw [red_comp mβ mα]
    refine red_sub s0 (fun x m => mβ _ (mα x m)) ?_
    rw [normalizedWeylAction, vRep_eq_piTensorProduct_map, ← tensorMap_smul, ← PiTensorProduct.map_comp]
    exact tensorLattice_map_sub_mem (fun i x m => lat i _ ((h i).lat x m)) b₁
  · rw [red_comp mα mβ]
    refine red_sub s0 (fun x m => mα _ (mβ x m)) ?_
    rw [normalizedWeylAction, vRep_eq_piTensorProduct_map, ← tensorMap_smul, ← PiTensorProduct.map_comp]
    exact tensorLattice_map_sub_mem (fun i x m => (h i).lat _ (lat i x m)) b₂
end ArtinSoluble.X.ChangeOfWeight₂
