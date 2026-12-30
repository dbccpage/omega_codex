import Gln.Functoriality.SmallRank.EllipticCurves.LocalGlobalCompatibility.LucasSequences
import Gln.Functoriality.SmallRank.EllipticCurves.HasseWeil.ReductionType
import Gln.Functoriality.SmallRank.EllipticCurves.TotallyRealModularity.GoodModels
import Gln.Functoriality.SmallRank.EllipticCurves.TotallyRealModularity.GoodModelTransport
import Gln.Functoriality.SmallRank.NumberFields.Towers.CMFields
import Gln.Functoriality.SmallRank.GaloisRepresentations.TensorProductLifting.IrreducibleFactors
import Gln.Functoriality.SmallRank.LFunctions.EpsilonFactors.MackeyDecomposition
import Gln.Functoriality.SmallRank.GaloisRepresentations.WeilDeligne.CharacterDecomposition
import Gln.Functoriality.SmallRank.ClassFieldTheory.Reciprocity.ArtinReciprocity
import Gln.Functoriality.SmallRank.ClassFieldTheory.ArtinMap.ReciprocityStatements
section
open scoped Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement NumberField Polynomial Filter
open AutomorphicRepresentationsGL (incl)
open AutomorphicTensorProduct (und fd)
set_option linter.unusedSectionVars false
noncomputable section
namespace TotallyRealModularity.FrobeniusRootsBaseChange
variable {k K : Fld} [NumberField k] [NumberField K] {l : ℕ} [Fact l.Prime]

theorem good_iff_goodAt_place (B : EllipticTateModule.T.MinimalModelComparison) (W : WeierstrassCurve k) (hΔ : W.Δ ≠ 0) {P : Ideal Zb} (hP : P.IsMaximal) (v : Pl k)
    (hv : P.under (𝓞 k) = v.asIdeal) : EllipticTateModule.IsEllipticCurveOver k (W.map (algebraMap k Qb)) ∧ EllipticTateModule.normOfPlaceUnder k P = q v ∧
    (Good W v → EllipticTateModule.GoodAt k (W.map (algebraMap k Qb)) P (a W v)) ∧
    ∀ b, EllipticTateModule.GoodAt k (W.map (algebraMap k Qb)) P b → Good W v :=
  B k (algebraMap k Qb) k W v P (fun x => ⟨fun h => ⟨⟨x, h⟩, rfl⟩, fun ⟨y, h⟩ => h ▸ y.2⟩) hΔ hP (fun x z e => by
    have : z = algebraMap (𝓞 k) Zb x := Subtype.ext e
    rw [this, ← hv]; rfl)

theorem map_incl (h : k ≤ K) (W : WeierstrassCurve k) :
    (W.map (incl h)).map (algebraMap K Qb) = W.map (algebraMap k Qb) := by
  rw [WeierstrassCurve.map_map]; rfl

theorem ex_l (P : Ideal Zb) (hP : P.IsMaximal) : ∃ l : ℕ, l.Prime ∧ (l : Zb) ∉ P := by
  by_cases h : ((2 : ℕ) : Zb) ∈ P
  · refine ⟨3, Nat.prime_three, fun h3 => hP.ne_top ((Ideal.eq_top_iff_one _).2 ?_)⟩
    have := P.sub_mem h3 h
    simpa using (by norm_num : ((3 : ℕ) : Zb) - ((2 : ℕ) : Zb) = 1) ▸ this
  · exact ⟨2, Nat.prime_two, h⟩

theorem hom_pow {ρ : Rep 2 ℤ_[l]} {H : Subgroup G} (hh : IsHom H ρ) {g : G} (hg : g ∈ H) (n : ℕ) :
    ρ (g ^ n) = ρ g ^ n := by
  have one : ρ 1 = 1 := by
    have := hh 1 (one_mem _) 1 (one_mem _)
    simpa using this
  induction n with
  | zero => simpa using one
  | succ n ih => rw [pow_succ, hh _ (pow_mem hg n) _ hg, ih, pow_succ]

theorem roots_eq_map_pow {c c' : ℂ} {α β : ℂ} (f : ℕ) (h1 : α + β = c) (h2 : α * β = 1) (h3 : α ^ f + β ^ f = c') :
    rt c' = (rt c).map (· ^ f) := by
  rw [roots_eq_pair h1 h2, roots_eq_pair h3 (by rw [← mul_pow, h2, one_pow])]
  simp

theorem isDeg_of {P : Ideal Zb} {g : G} {f : ℕ} (hg : g ∈ Gal k) (h : ∀ x : Zb, g • x - x ^ (GaloisComparison.qq k P ^ f) ∈ P) :
    WeilDeligneTheory.IsDeg k P g f := ⟨hg, f, 0, by simp, fun x => by simpa using h x⟩

theorem frobeniusRoots_baseChange (B : EllipticTateModule.T.MinimalModelComparison) (X : EllipticTateModule.T.TateModuleExistence) (T : EllipticTateModule.T.TateModuleGoodReduction) (h : k ≤ K) (W : WeierstrassCurve k) [W.IsElliptic]
    (w : Pl K) (g1 : Good W (und h w)) (g2 : Good (W.map (incl h)) w) :
    sE (W.map (incl h)) w = (sE W (und h w)).map (· ^ fd h w) := by
  have hW0 : W.Δ ≠ 0 := W.isUnit_Δ.ne_zero
  have hK0 : (W.map (incl h)).Δ ≠ 0 := (W.map (incl h)).isUnit_Δ.ne_zero
  obtain ⟨P, hP, hw⟩ : ∃ P : Ideal Zb, P.IsMaximal ∧ P.under (𝓞 K) = w.asIdeal :=
    ⟨_, (WeilDeligneTheory.ptV K w).max, (WeilDeligneTheory.ptV K w).ov⟩
  have hu : P.under (𝓞 k) = (und h w).asIdeal := AutomorphicTensorProduct.under_eq_placeUnder_of_under hw
  haveI := hP
  obtain ⟨l, lp, hl⟩ := ex_l P hP
  haveI : Fact l.Prime := ⟨lp⟩
  have Bk := good_iff_goodAt_place B W hW0 hP _ hu
  have BK := good_iff_goodAt_place B (W.map (incl h)) hK0 hP w hw
  rw [map_incl] at BK
  set A := W.map (algebraMap k Qb) with hA
  obtain ⟨e, ρ, hT⟩ := ((X k A Bk.1).2.2.2.2 l).1
  have hom : IsHom (Gal k) ρ := (((X k A Bk.1).2.2.2.2 l).2 e ρ hT).1
  have hTK : EllipticTateModule.Tate K A e ρ := ⟨hT.1, fun g hg => hT.2 g (Gal_anti h hg)⟩
  obtain ⟨un, fr⟩ := T l k A e ρ P _ Bk.1 hT hP (Bk.2.2.1 g1) hl
  obtain ⟨-, fr'⟩ := T l K A e ρ P _ BK.1 hTK hP (BK.2.2.1 g2) hl
  obtain ⟨φ, hφ⟩ := exists_frob k P
  obtain ⟨φ', hφ'⟩ := exists_frob K P
  set f := fd h w with hf
  have qk : GaloisComparison.qq k P = q (und h w) := Bk.2.1
  have qK : GaloisComparison.qq K P = q w := BK.2.1
  have qf : q w = q (und h w) ^ f := (AutomorphicTensorProduct.absNorm_eq_absNorm_placeUnder_pow h w).1
  have dg : WeilDeligneTheory.IsDeg k P φ' f := isDeg_of (Gal_anti h hφ'.1) fun x => by
    rw [qk, ← qf, ← qK]; exact hφ'.2 x
  have ii := (WeilDeligneTheory.isDeg_iff hφ).1 dg
  rw [zpow_natCast] at ii
  have e1 : ρ φ' = ρ φ ^ f := by
    have e0 : φ' = φ ^ f * ((φ ^ f)⁻¹ * φ') := by simp
    have := hom _ (pow_mem hφ.1 f) _ ii.2
    rw [← e0] at this
    rw [this, un _ ⟨ii.1, ii.2⟩, mul_one, hom_pow hom hφ.1]
  have t1 := (fr φ hφ).1
  have t2 := (fr φ hφ).2.1
  have t3 := (fr' φ' hφ').1
  rw [e1, Units.val_pow_eq_pow_val, trace_pow_eq_lucas (a := a W (und h w)) (q := q (und h w)) _ t1 (by rw [t2, Bk.2.1]; simp)] at t3
  have t4 : lu (a W (und h w)) (q (und h w)) f = a (W.map (incl h)) w := by exact_mod_cast t3
  obtain ⟨α, β, s1, s2, -⟩ := exists_roots_eq_pair ((a W (und h w) : ℂ) / (√(q (und h w)) : ℝ))
  have q0 : (√(q (und h w)) : ℝ) ≠ 0 := by
    have := HasseBoundPowerSeries.q2 (und h w)
    exact (Real.sqrt_pos.2 (by exact_mod_cast (by omega : 0 < q (und h w)))).ne'
  have q0' : ((√(q (und h w)) : ℝ) : ℂ) ≠ 0 := by exact_mod_cast q0
  have sq : ((√(q (und h w)) : ℝ) : ℂ) ^ 2 = q (und h w) := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt (by positivity)]; simp
  have l1 : (√(q (und h w)) : ℝ) * α + (√(q (und h w)) : ℝ) * β = ((a W (und h w) : ℤ) : ℂ) := by
    rw [← mul_add, s1]; field_simp
  have l2 : ((√(q (und h w)) : ℝ) * α) * ((√(q (und h w)) : ℝ) * β) = ((q (und h w) : ℤ) : ℂ) := by
    rw [mul_mul_mul_comm, s2, mul_one, ← pow_two, sq]; simp
  have l3 := pow_add_pow_eq_lucas l1 l2 f
  rw [t4, mul_pow, mul_pow, ← mul_add] at l3
  have rq : ((√(q w) : ℝ) : ℂ) = ((√(q (und h w)) : ℝ) : ℂ) ^ f := by
    rw [qf, Nat.cast_pow, Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity), mul_comm,
      Real.rpow_mul (by positivity), Real.rpow_natCast]
    simp [Real.sqrt_eq_rpow]
  exact roots_eq_map_pow f s1 s2 (by
    rw [rq, eq_div_iff (pow_ne_zero _ q0'), mul_comm, l3])
end TotallyRealModularity.FrobeniusRootsBaseChange
end
end
section
open scoped Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement NumberField Complex Polynomial
open SymmetricPowerDeduction.Loc (ParameterLFactorInv)
open Filter Topology
noncomputable section
namespace TotallyRealModularity.UnramifiedQuadraticLocalFactors

theorem qx (x : WeilDeligneTheory.Pt) : x.q = q x.v := by
  show Nat.card (𝓞 x.k ⧸ x.P.under (𝓞 x.k)) = _
  rw [x.ov]
  simp only [q, Ideal.absNorm_apply, Submodule.cardQuot_apply]

theorem qpt {k : Fld} [NumberField k] (u : Pl k) : (WeilDeligneTheory.ptV k u).q = q u := qx _

theorem parameterLFactorInv_of_unramified (x : WeilDeligneTheory.Pt) (φ : WeilDeligneTheory.Par x) (h : SymmetricPowerDeduction.Loc.Unr φ) (s : ℂ) :
    ParameterLFactorInv φ s = ((SymmetricPowerDeduction.Loc.sat φ).map fun z => 1 - z * (x.q : ℂ) ^ (-s)).prod := by
  have q0 : (x.q : ℂ) ≠ 0 := by
    rw [qx]; have := HasseBoundPowerSeries.q2 x.v; exact_mod_cast (by omega : q x.v ≠ 0)
  unfold ParameterLFactorInv SymmetricPowerDeduction.Loc.sat
  rw [Multiset.map_map]
  congr 1
  refine Multiset.map_congr rfl fun b hb => ?_
  obtain ⟨h1, h2⟩ := h b hb
  show (if WeilDeligneTheory.IsUnramifiedIrreducible b.1.1 then 1 - b.1.1.1 (WeilDeligneTheory.Phi x.k x.P) * (x.q : ℂ) ^ (-(s + b.2 + (b.1.2 : ℂ) / 2)) else 1) = _
  rw [if_pos h2, h1]
  simp only [Function.comp, WeilDeligneTheory.locOf, Nat.cast_zero, zero_div, add_zero]
  rw [mul_assoc, Complex.ofReal_natCast, ← Complex.cpow_add _ _ q0, show -(b.2 : ℂ) + -s = -(s + b.2) by ring]
theorem vieta (t : ℂ) : ∃ r r' : ℂ, (X ^ 2 - C t * X + 1 : ℂ[X]).roots = {r, r'} ∧ r + r' = t ∧ r * r' = 1 := by
  set f : ℂ[X] := X ^ 2 - C t * X + 1 with hf
  have hd : f.natDegree = 2 := by rw [hf]; compute_degree!
  have hm : f.Monic := by rw [hf]; monicity!
  have hsp : f.Splits := IsAlgClosed.splits f
  have hcard : Multiset.card f.roots = 2 := by rw [← hsp.natDegree_eq_card_roots, hd]
  obtain ⟨r, r', e⟩ := Multiset.card_eq_two.1 hcard
  have hp : f = (X - C r) * (X - C r') := by
    have := hsp.eq_prod_roots_of_monic hm
    rw [e] at this
    simpa using this
  have hp' : (X ^ 2 - C t * X + 1 : ℂ[X]) = X ^ 2 - C (r + r') * X + C (r * r') := by
    rw [← hf, hp]; simp only [C_add, C_mul]; ring
  refine ⟨r, r', e, ?_, ?_⟩
  · have := congrArg (fun p : ℂ[X] => p.coeff 1) hp'
    simp [coeff_one, coeff_C] at this
    linear_combination this
  · have := congrArg (fun p : ℂ[X] => p.coeff 0) hp
    simpa [hf] using this.symm

theorem sqrt_cpow (Q : ℕ) : (((√Q : ℝ)) : ℂ) = (Q : ℂ) ^ (1 / 2 : ℂ) := by
  rw [Real.sqrt_eq_rpow, Complex.ofReal_cpow (by positivity)]
  simp

theorem frobeniusRoots_prod_eq_one {F : Type} [Field F] [NumberField F] (W : WeierstrassCurve F) (v : Pl F) : (sE W v).prod = 1 := by
  obtain ⟨r, r', e, -, h⟩ := vieta ((a W v : ℂ) / (√(q v) : ℝ))
  rw [sE, e]; simpa using h

theorem good_fac (Q : ℕ) (hQ : 0 < Q) (t : ℤ) (α β : ℂ) (h1 : α + β = t) (h2 : α * β = Q) (s : ℂ) :
    ((X ^ 2 - C ((t : ℂ) / (√Q : ℝ)) * X + 1 : ℂ[X]).roots.map fun z => 1 - z * (Q : ℂ) ^ (-(s - 1 / 2))).prod
      = (1 - α * (Q : ℂ) ^ (-s)) * (1 - β * (Q : ℂ) ^ (-s)) := by
  obtain ⟨r, r', e, e1, e2⟩ := vieta ((t : ℂ) / (√Q : ℝ))
  rw [e]
  have q0 : (Q : ℂ) ≠ 0 := by exact_mod_cast hQ.ne'
  have hs : ((√Q : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.2 (by exact_mod_cast hQ)).ne'
  have c : (Q : ℂ) ^ (-(s - 1 / 2)) = ((√Q : ℝ) : ℂ) * (Q : ℂ) ^ (-s) := by
    rw [sqrt_cpow, ← Complex.cpow_add _ _ q0]; congr 1; ring
  have sq : ((√Q : ℝ) : ℂ) ^ 2 = Q := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt (Nat.cast_nonneg _)]; simp
  have e3 : (r + r') * ((√Q : ℝ) : ℂ) = t := by rw [e1]; field_simp
  simp only [Multiset.insert_eq_cons, Multiset.map_cons, Multiset.map_singleton, Multiset.prod_cons,
    Multiset.prod_singleton]
  rw [c]
  linear_combination (-(Q : ℂ) ^ (-s)) * e3 + (Q : ℂ) ^ (-s) * h1 +
    ((√Q : ℝ) : ℂ) ^ 2 * ((Q : ℂ) ^ (-s)) ^ 2 * e2 + ((Q : ℂ) ^ (-s)) ^ 2 * sq - ((Q : ℂ) ^ (-s)) ^ 2 * h2

section
variable {F : Type} [Field F] [NumberField F]
open WeierstrassCurve IsDedekindDomain in
theorem not_mult (W : WeierstrassCurve F) [W.IsElliptic] (v : Pl F) (hj : IsJIntegralAt₂ W v) :
    ¬ (minEq W v).HasMultiplicativeReduction (v.adicCompletionIntegers F) := by
  intro hM
  have co : ∀ x : F, algebraMap F (v.adicCompletion F) x = (x : v.adicCompletion F) := fun x => by
    rw [HeightOneSpectrum.algebraMap_adicCompletion]; rfl
  have hr : algebraMap F (v.adicCompletion F) (W.c₄ ^ 3 / W.Δ) ∈ v.adicCompletionIntegers F := by
    rw [co, HeightOneSpectrum.mem_adicCompletionIntegers, HeightOneSpectrum.valuedAdicCompletion_eq_valuation']
    exact hj
  obtain ⟨Cv, hC⟩ : ∃ Cv : VariableChange (v.adicCompletion F),
      minEq W v = Cv • W.baseChange (v.adicCompletion F) := ⟨_, rfl⟩
  have hW0 : W.Δ ≠ 0 := W.isUnit_Δ.ne_zero
  have hΔ : (minEq W v).Δ ≠ 0 := by
    rw [hC, variableChange_Δ]; simp [baseChange, hW0]
  have hj' : (minEq W v).c₄ ^ 3 / (minEq W v).Δ = algebraMap F (v.adicCompletion F) (W.c₄ ^ 3 / W.Δ) := by
    rw [hC, variableChange_c₄, variableChange_Δ]
    simp only [baseChange, map_c₄, map_Δ]
    have hu : ((Cv.u⁻¹ : (v.adicCompletion F)ˣ) : v.adicCompletion F) ≠ 0 := Units.ne_zero _
    have hd : algebraMap F (v.adicCompletion F) W.Δ ≠ 0 := by simpa using hW0
    rw [map_div₀, map_pow]
    field_simp
  have ed := integralModel_Δ_eq (v.adicCompletionIntegers F) (minEq W v)
  have ec := integralModel_c₄_eq (v.adicCompletionIntegers F) (minEq W v)
  have h1 := hM.badReduction
  have h2 := hM.multiplicativeReduction
  rw [← ed, HeightOneSpectrum.valuation_lt_one_iff_mem] at h1
  have hc : (integralModel (v.adicCompletionIntegers F) (minEq W v)).c₄ ∉
      IsLocalRing.maximalIdeal (v.adicCompletionIntegers F) := fun h => by
    rw [← ec] at h2
    exact ((HeightOneSpectrum.valuation_lt_one_iff_mem _ _).2 h).ne h2
  apply hc
  refine (IsLocalRing.maximalIdeal.isMaximal _).isPrime.mem_of_pow_mem 3 ?_
  have e : (integralModel (v.adicCompletionIntegers F) (minEq W v)).c₄ ^ 3 =
      ⟨_, hr⟩ * (integralModel (v.adicCompletionIntegers F) (minEq W v)).Δ := by
    apply IsFractionRing.injective (v.adicCompletionIntegers F) (v.adicCompletion F)
    rw [map_pow, map_mul, ec, ed]
    change _ = algebraMap F (v.adicCompletion F) (W.c₄ ^ 3 / W.Δ) * _
    rw [← hj']
    field_simp
  rw [e]
  exact Ideal.mul_mem_left _ _ h1

theorem ps_bad (W : WeierstrassCurve F) (v : Pl F) (hg : ¬ Good W v)
    (hm : ¬ (minEq W v).HasMultiplicativeReduction (v.adicCompletionIntegers F)) : HasseBoundPowerSeries.ps W v = 1 := by
  unfold HasseBoundPowerSeries.ps WeierstrassCurve.localPowerSeries WeierstrassCurve.localPolynomial
  split_ifs with g g1
  · exact (hg g).elim
  · exact (hm g1.toHasMultiplicativeReduction).elim
  · simpa using PowerSeries.mul_invOfUnit (1 : PowerSeries ℤ) 1 (by simp)

theorem geo_eq {α β : ℂ} (hb : β = 0) (h : HasseBoundPowerSeries.geo α * HasseBoundPowerSeries.geo β = 1) : α = 0 := by
  subst hb
  have h0 : HasseBoundPowerSeries.geo 0 = 1 := by
    ext n; cases n <;> simp [HasseBoundPowerSeries.geo, PowerSeries.coeff_one]
  rw [h0, mul_one] at h
  have := congrArg (PowerSeries.coeff 1) h
  simpa [HasseBoundPowerSeries.geo, PowerSeries.coeff_one] using this
end

section
variable {k F : Type} [Field k] [NumberField k] [Field F] [NumberField F] (σ : k ≃+* F)
  {u : Pl k} {v : Pl F}

theorem jIntegral_map_of_over (h : AutomorphicRepresentationsGL.Over σ u v) (W : WeierstrassCurve F) (hj : IsJIntegralAt₂ W v) : IsJIntegralAt₂ (W.map (σ.symm : F →+* k)) u := by
  have e := h.val (σ.symm (W.c₄ ^ 3 / W.Δ))
  rw [RingEquiv.apply_symm_apply] at e
  unfold IsJIntegralAt₂
  simp only [WeierstrassCurve.map_c₄, WeierstrassCurve.map_Δ, ← map_pow, ← map_div₀]
  rw [show ((σ.symm : F →+* k) (W.c₄ ^ 3 / W.Δ)) = σ.symm (W.c₄ ^ 3 / W.Δ) from rfl, ← e]
  exact hj

theorem good_iff (gm : GoodModelsExist) (gt : GTr) (h : AutomorphicRepresentationsGL.Over σ u v) (W : WeierstrassCurve F) [W.IsElliptic] :
    (Good (W.map (σ.symm : F →+* k)) u ↔ Good W v) ∧ (Good W v → a (W.map (σ.symm : F →+* k)) u = a W v) ∧
      q u = q v := by
  have g1 := gm F W
  have g2 := gm k (W.map (σ.symm : F →+* k))
  obtain ⟨hq, hg⟩ := gt k F σ v u h
  have hs : AutomorphicRepresentationsGL.Over σ.symm v u := h.symm
  obtain ⟨-, hg'⟩ := gt F k σ.symm u v hs
  have ew : (W.map (σ.symm : F →+* k)).map (σ.symm.symm : k →+* F) = W := by
    rw [WeierstrassCurve.map_map]
    convert W.map_id
    ext x; simp
  refine ⟨⟨fun hu => ?_, fun hv => ?_⟩, fun hv => ?_, hq⟩
  · obtain ⟨b, hb⟩ := (g2.1 u).1.1 hu
    have := hg' _ b hb
    rw [ew] at this
    exact (g1.1 v).1.2 ⟨b, this⟩
  · obtain ⟨b, hb⟩ := (g1.1 v).1.1 hv
    exact (g2.1 u).1.2 ⟨b, hg W b hb⟩
  · obtain ⟨b, hb⟩ := (g1.1 v).1.1 hv
    rw [← (g2.1 u).2 b (hg W b hb), (g1.1 v).2 b hb]
end

theorem gammaC_diff {s : ℂ} (hs : 0 < s.re) : DifferentiableAt ℂ Gammaℂ s := by
  have h2 : (2 * (Real.pi : ℂ)) ≠ 0 := by
    have := Real.pi_pos; exact mul_ne_zero two_ne_zero (by exact_mod_cast this.ne')
  have hg : DifferentiableAt ℂ Gamma s := differentiableAt_Gamma s fun m e => by
    have := congrArg Complex.re e; simp at this; linarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)]
  have : Gammaℂ = fun s => 2 * (2 * (Real.pi : ℂ)) ^ (-s) * Gamma s := funext Gammaℂ_def
  rw [this]
  exact ((differentiableAt_id.neg.const_cpow (Or.inl h2)).const_mul 2).mul hg

theorem functional_equation_shift_half (L Λ : ℂ → ℂ) (A : ℝ) (w : ℂ) (d : ℕ) (hL : Differentiable ℂ L) (hΛ : Differentiable ℂ Λ)
    (hA : 0 < A) (hf : ∀ s : ℂ, 0 < s.re → Λ s = (A : ℂ) ^ (s / 2) * Gammaℂ (s + 1 / 2) ^ d * L s)
    (he : ∀ s, Λ (1 - s) = w * Λ s) :
    Differentiable ℂ (fun s => (A : ℂ) ^ (1 / 4 : ℂ) * Λ (s - 1 / 2)) ∧
    (∀ s : ℂ, 0 < s.re → (A : ℂ) ^ (1 / 4 : ℂ) * Λ (s - 1 / 2) = (A : ℂ) ^ (s / 2) * Gammaℂ s ^ d * L (s - 1 / 2)) ∧
    ∀ s, (A : ℂ) ^ (1 / 4 : ℂ) * Λ ((2 - s) - 1 / 2) = w * ((A : ℂ) ^ (1 / 4 : ℂ) * Λ (s - 1 / 2)) := by
  have A0 : (A : ℂ) ≠ 0 := by exact_mod_cast hA.ne'
  have dΛ : Differentiable ℂ (fun s => (A : ℂ) ^ (1 / 4 : ℂ) * Λ (s - 1 / 2)) :=
    (hΛ.comp (differentiable_id.sub_const _)).const_mul _
  refine ⟨dΛ, fun s hs => ?_, fun s => ?_⟩
  · let U : Set ℂ := {s | 0 < s.re}
    have hU : IsOpen U := isOpen_lt continuous_const Complex.continuous_re
    have hc : IsPreconnected U := (convex_halfSpace_re_gt 0).isPreconnected
    have fa : AnalyticOnNhd ℂ (fun s => (A : ℂ) ^ (1 / 4 : ℂ) * Λ (s - 1 / 2)) U :=
      fun z _ => dΛ.analyticAt z
    have ga : AnalyticOnNhd ℂ (fun s => (A : ℂ) ^ (s / 2) * Gammaℂ s ^ d * L (s - 1 / 2)) U := by
      refine DifferentiableOn.analyticOnNhd (fun z hz => ?_) hU
      refine DifferentiableAt.differentiableWithinAt ?_
      exact ((((differentiableAt_id.div_const 2).const_cpow (Or.inl A0))).mul ((gammaC_diff hz).pow d)).mul
        ((hL.comp (differentiable_id.sub_const _)) z)
    have ev : (fun s => (A : ℂ) ^ (1 / 4 : ℂ) * Λ (s - 1 / 2)) =ᶠ[𝓝 1]
        (fun s => (A : ℂ) ^ (s / 2) * Gammaℂ s ^ d * L (s - 1 / 2)) := by
      have : {s : ℂ | 1 / 2 < s.re} ∈ 𝓝 (1 : ℂ) :=
        (isOpen_lt continuous_const Complex.continuous_re).mem_nhds (by norm_num)
      filter_upwards [this] with z hz
      rw [hf _ (by simp only [Complex.sub_re, Complex.one_re, Complex.div_re] at hz ⊢; norm_num at hz ⊢; linarith),
        show z - 1 / 2 + 1 / 2 = z by ring, ← mul_assoc, ← mul_assoc, ← Complex.cpow_add _ _ A0]
      congr 3; ring
    exact ga.eqOn_of_preconnected_of_eventuallyEq fa hc (by simp [U]) ev.symm hs |>.symm
  · rw [show (2 - s) - 1 / 2 = 1 - (s - 1 / 2) by ring, he]; ring
end TotallyRealModularity.UnramifiedQuadraticLocalFactors
end
end
section
open scoped Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement NumberField Complex
open AutomorphicRepresentationsGL (Cusp Hecke UC)
open SymmetricPowerDeduction.Loc (ParameterLFactorInv)
noncomputable section
namespace TotallyRealModularity

theorem hasseWeilIntegralJAssembly_of_inputs (pu : RamanujanSelberg.UnramifiedParameterSatakeMatch) (me : ModularityAndHasseBound) : HasseWeilIntegralJAssembly := by
  intro mf fez loz cc gm gt tr md F _ _ _ W _ hj
  obtain ⟨f, k, _, _, _, x, s, σ, -, -, hk, -⟩ := md.1 ℚ F
  have : IsTotallyReal k := hk inferInstance
  obtain ⟨π, hW, hM⟩ := mf k (W.map (σ.symm : F →+* k))
  have hb' := (me k (W.map (σ.symm : F →+* k)) ⟨π, hW, hM⟩).2.2
  have hcc : π.IsCC (Hecke.one k) := cc k 2 π two_pos hW.1
    ((gm k (W.map (σ.symm : F →+* k))).2.mono fun u hu => by rw [(hM u hu).2, UnramifiedQuadraticLocalFactors.frobeniusRoots_prod_eq_one])
  obtain ⟨L, Λ, A, w, hL, hΛ, hA, hw, hP, hf, he⟩ := fez k π hW hcc
  have ho : ∀ v, AutomorphicRepresentationsGL.Over σ (AutomorphicRepresentationsGL.plE σ v) v := AutomorphicRepresentationsGL.over_placeTransport σ
  have hbF : ∀ v, Good W v → |(a W v : ℝ)| ≤ 2 * √(q v) := fun v hv => by
    obtain ⟨g1, g2, g3⟩ := UnramifiedQuadraticLocalFactors.good_iff σ gm gt (ho v) W
    have := hb' (AutomorphicRepresentationsGL.plE σ v) (g1.2 hv)
    rwa [g2 hv, g3] at this
  choose α β hps ha hb hg hn using fun v => HasseBoundPowerSeries.loc W v (hbF v)
  have key : ∀ v (s : ℂ), ParameterLFactorInv (Cusp.par (WeilDeligneTheory.ptV k (AutomorphicRepresentationsGL.plE σ v)) π) (s - 1 / 2) =
      (1 - α v * (q v : ℂ) ^ (-s)) * (1 - β v * (q v : ℂ) ^ (-s)) := by
    intro v s
    obtain ⟨g1, g2, g3⟩ := UnramifiedQuadraticLocalFactors.good_iff σ gm gt (ho v) W
    by_cases hv : Good W v
    · obtain ⟨hS, hsat⟩ := hM _ (g1.2 hv)
      have pu' := pu k ⟨⟨2, π⟩, two_pos, hW.1⟩ (AutomorphicRepresentationsGL.plE σ v)
      change ParameterLFactorInv ((TotallyRealAndCMFunctoriality.cuspidalLocalParameters ⟨⟨2, π⟩, two_pos, hW.1⟩).fin (AutomorphicRepresentationsGL.plE σ v)) _ = _
      rw [UnramifiedQuadraticLocalFactors.parameterLFactorInv_of_unramified _ _ (pu'.1.1 hS), pu'.2 hS]
      change ((RamanujanSelberg.satR π (AutomorphicRepresentationsGL.plE σ v)).map fun z => 1 - z * ((WeilDeligneTheory.ptV k (AutomorphicRepresentationsGL.plE σ v)).q : ℂ) ^ (-(s - 1 / 2))).prod = _
      rw [hsat, UnramifiedQuadraticLocalFactors.qpt, sE, g2 hv, g3]
      obtain ⟨h1, h2⟩ := hg v hv
      exact UnramifiedQuadraticLocalFactors.good_fac (q v) (by have := HasseBoundPowerSeries.q2 v; omega) (a W v) (α v) (β v) h1 h2 s
    · have hu : ¬ Good (W.map (σ.symm : F →+* k)) (AutomorphicRepresentationsGL.plE σ v) := fun h => hv (g1.1 h)
      rw [(loz k _ π hW hM (AutomorphicRepresentationsGL.plE σ v) (UnramifiedQuadraticLocalFactors.jIntegral_map_of_over σ (ho v) W (hj v)) hu).2 (s - 1 / 2)]
      obtain ⟨-, hn2⟩ := hn v hv
      have a0 : α v = 0 := UnramifiedQuadraticLocalFactors.geo_eq hn2 (by rw [← hps v, UnramifiedQuadraticLocalFactors.ps_bad W v hv (UnramifiedQuadraticLocalFactors.not_mult W v (hj v)), map_one])
      rw [a0, hn2]; simp
  have hLS : ∀ s : ℂ, 3 / 2 < s.re → L (s - 1 / 2) = W.LSeries s := fun s hs => by
    have h2 := hP (s - 1 / 2) (by simp; linarith)
    have h3 := (AutomorphicRepresentationsGL.plE σ).hasProd_iff.2 h2
    simp only [Function.comp_def, key] at h3
    exact h3.unique (HasseBoundPowerSeries.euler W hps ha hb hs)
  obtain ⟨dΛ', hf', he'⟩ := UnramifiedQuadraticLocalFactors.functional_equation_shift_half L Λ A w (Module.finrank ℚ k) hL hΛ hA hf he
  have hd : Module.finrank ℚ k = Module.finrank ℚ F :=
    (AlgEquiv.ofRingEquiv (f := σ) fun x => by simp).toLinearEquiv.finrank_eq
  refine ⟨fun s => L (s - 1 / 2), fun s => (A : ℂ) ^ (1 / 4 : ℂ) * Λ (s - 1 / 2), A, w,
    hL.comp (differentiable_id.sub_const _), dΛ', hA, hw, hLS, fun s hs => ?_, he'⟩
  dsimp only
  rw [hf' s hs, hd]

end TotallyRealModularity
end
end
section
open scoped Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement NumberField Complex
open AutomorphicRepresentationsGL (Cusp Hecke UC)
open SymmetricPowerDeduction.Loc (ParameterLFactorInv)
noncomputable section
namespace TotallyRealModularity.Zz
section
variable {k F : Type} [Field k] [NumberField k] [Field F] [NumberField F] (σ : k ≃+* F)
  {u : Pl k} {v : Pl F}
open WeierstrassCurve IsDedekindDomain

theorem jIntegral_of_map (h : AutomorphicRepresentationsGL.Over σ u v) (W : WeierstrassCurve F) (hj : IsJIntegralAt₂ (W.map (σ.symm : F →+* k)) u) : IsJIntegralAt₂ W v := by
  have e := h.val (σ.symm (W.c₄ ^ 3 / W.Δ))
  rw [RingEquiv.apply_symm_apply] at e
  unfold IsJIntegralAt₂ at hj ⊢
  simp only [WeierstrassCurve.map_c₄, WeierstrassCurve.map_Δ, ← map_pow, ← map_div₀] at hj
  rw [e]
  exact hj

theorem tr (h : AutomorphicRepresentationsGL.Over σ u v) (W : WeierstrassCurve F) [W.IsElliptic] :
    ((minEq W v).HasMultiplicativeReduction (v.adicCompletionIntegers F) ↔
      (minEq (W.map (σ.symm : F →+* k)) u).HasMultiplicativeReduction (u.adicCompletionIntegers k)) ∧
    ((minEq W v).HasSplitMultiplicativeReduction (v.adicCompletionIntegers F) ↔
      (minEq (W.map (σ.symm : F →+* k)) u).HasSplitMultiplicativeReduction (u.adicCompletionIntegers k)) := by
  obtain ⟨c, hc, hc2⟩ := h.equiv
  have hn : ∀ x, ‖c x‖ = ‖x‖ := hc.norm_map_of_map_zero (map_zero _)
  have m : ∀ x, x ∈ u.adicCompletionIntegers k ↔ c x ∈ v.adicCompletionIntegers F := fun x => by
    rw [HeightOneSpectrum.mem_adicCompletionIntegers, HeightOneSpectrum.mem_adicCompletionIntegers,
      ← Valued.toNormedField.norm_le_one_iff, ← Valued.toNormedField.norm_le_one_iff, hn]
  let φ : v.adicCompletionIntegers F ≃+* u.adicCompletionIntegers k :=
    { toFun := fun x => ⟨c.symm x.1, (m _).2 (by simp)⟩
      invFun := fun y => ⟨c y.1, (m _).1 y.2⟩
      left_inv := fun x => Subtype.ext (by simp)
      right_inv := fun y => Subtype.ext (by simp)
      map_mul' := fun x y => Subtype.ext (by simp)
      map_add' := fun x y => Subtype.ext (by simp) }
  let d : v.adicCompletion F →+* u.adicCompletion k := (c.symm : _ ≃+* _)
  have e1 : (W.map (σ.symm : F →+* k)).baseChange (u.adicCompletion k) =
      (W.baseChange (v.adicCompletion F)).map d := by
    simp only [baseChange, WeierstrassCurve.map_map]
    congr 1
    refine RingHom.ext fun x => ?_
    have := hc2 (σ.symm x)
    simp only [RingEquiv.apply_symm_apply] at this
    exact (c.symm_apply_eq.2 this.symm).symm
  obtain ⟨Cb, hCb⟩ : ∃ Cb : VariableChange (v.adicCompletion F),
      minEq W v = Cb • W.baseChange (v.adicCompletion F) := ⟨_, rfl⟩
  obtain ⟨Ca, hCa⟩ : ∃ Ca : VariableChange (u.adicCompletion k),
      minEq (W.map (σ.symm : F →+* k)) u = Ca • (W.map (σ.symm : F →+* k)).baseChange (u.adicCompletion k) := ⟨_, rfl⟩
  have hW0 : W.Δ ≠ 0 := W.isUnit_Δ.ne_zero
  refine red_tr φ c.symm (fun _ => rfl) (minEq W v) (minEq _ u) ?_ (Ca * (Cb.map d)⁻¹) ?_
  · rw [hCb, variableChange_Δ]
    simp [baseChange, hW0]
  · change (Ca * (Cb.map d)⁻¹) • (minEq W v).map d = _
    rw [mul_smul, hCb, ← map_variableChange, inv_smul_smul, ← e1, ← hCa]
end

section
variable {F : Type} [Field F] [NumberField F]

theorem geo_eq2 {α b : ℂ} (h : HasseBoundPowerSeries.geo α * HasseBoundPowerSeries.geo 0 = HasseBoundPowerSeries.geo b * HasseBoundPowerSeries.geo 0) : α = b := by
  have h0 : HasseBoundPowerSeries.geo 0 = 1 := by
    ext n; cases n <;> simp [HasseBoundPowerSeries.geo, PowerSeries.coeff_one]
  rw [h0, mul_one, mul_one] at h
  have := congrArg (PowerSeries.coeff 1) h
  simpa [HasseBoundPowerSeries.geo] using this

theorem ps_spl (W : WeierstrassCurve F) (v : Pl F) (hg : ¬ Good W v)
    (hS : (minEq W v).HasSplitMultiplicativeReduction (v.adicCompletionIntegers F)) :
    (HasseBoundPowerSeries.ps W v).map (Int.castRingHom ℂ) = HasseBoundPowerSeries.geo 1 * HasseBoundPowerSeries.geo 0 := by
  unfold HasseBoundPowerSeries.ps WeierstrassCurve.localPowerSeries WeierstrassCurve.localPolynomial
  split_ifs with g
  · exact (hg g).elim
  · simpa using HasseBoundPowerSeries.map_inv 1 0 (α := 1) (β := 0) (by simp) (by simp)

theorem ps_non (W : WeierstrassCurve F) (v : Pl F) (hg : ¬ Good W v)
    (hS : ¬ (minEq W v).HasSplitMultiplicativeReduction (v.adicCompletionIntegers F))
    (hM : (minEq W v).HasMultiplicativeReduction (v.adicCompletionIntegers F)) :
    (HasseBoundPowerSeries.ps W v).map (Int.castRingHom ℂ) = HasseBoundPowerSeries.geo (-1) * HasseBoundPowerSeries.geo 0 := by
  unfold HasseBoundPowerSeries.ps WeierstrassCurve.localPowerSeries WeierstrassCurve.localPolynomial
  split_ifs with g
  · exact (hg g).elim
  · simpa using HasseBoundPowerSeries.map_inv (-1) 0 (α := -1) (β := 0) (by simp) (by simp)
end
end TotallyRealModularity.Zz
namespace TotallyRealModularity
open Zz

theorem hasseWeilAssembly_holds : HasseWeilAssembly := by
  intro mf fez loz lom cc gm gt tr' md pu me F _ _ _ W _
  obtain ⟨f, k, _, _, _, x, s, σ, -, -, hk, -⟩ := md.1 ℚ F
  have : IsTotallyReal k := hk inferInstance
  obtain ⟨π, hW, hM⟩ := mf k (W.map (σ.symm : F →+* k))
  have hb' := (me k (W.map (σ.symm : F →+* k)) ⟨π, hW, hM⟩).2.2
  have hcc : π.IsCC (Hecke.one k) := cc k 2 π two_pos hW.1
    ((gm k (W.map (σ.symm : F →+* k))).2.mono fun u hu => by rw [(hM u hu).2, UnramifiedQuadraticLocalFactors.frobeniusRoots_prod_eq_one])
  obtain ⟨L, Λ, A, w, hL, hΛ, hA, hw, hP, hf, he⟩ := fez k π hW hcc
  have ho : ∀ v, AutomorphicRepresentationsGL.Over σ (AutomorphicRepresentationsGL.plE σ v) v := AutomorphicRepresentationsGL.over_placeTransport σ
  have hbF : ∀ v, Good W v → |(a W v : ℝ)| ≤ 2 * √(q v) := fun v hv => by
    obtain ⟨g1, g2, g3⟩ := UnramifiedQuadraticLocalFactors.good_iff σ gm gt (ho v) W
    have := hb' (AutomorphicRepresentationsGL.plE σ v) (g1.2 hv)
    rwa [g2 hv, g3] at this
  choose α β hps ha hb hg hn using fun v => HasseBoundPowerSeries.loc W v (hbF v)
  have key : ∀ v (s : ℂ), ParameterLFactorInv (Cusp.par (WeilDeligneTheory.ptV k (AutomorphicRepresentationsGL.plE σ v)) π) (s - 1 / 2) =
      (1 - α v * (q v : ℂ) ^ (-s)) * (1 - β v * (q v : ℂ) ^ (-s)) := by
    intro v s
    obtain ⟨g1, g2, g3⟩ := UnramifiedQuadraticLocalFactors.good_iff σ gm gt (ho v) W
    by_cases hv : Good W v
    · obtain ⟨hS, hsat⟩ := hM _ (g1.2 hv)
      have pu' := pu k ⟨⟨2, π⟩, two_pos, hW.1⟩ (AutomorphicRepresentationsGL.plE σ v)
      change ParameterLFactorInv ((TotallyRealAndCMFunctoriality.cuspidalLocalParameters ⟨⟨2, π⟩, two_pos, hW.1⟩).fin (AutomorphicRepresentationsGL.plE σ v)) _ = _
      rw [UnramifiedQuadraticLocalFactors.parameterLFactorInv_of_unramified _ _ (pu'.1.1 hS), pu'.2 hS]
      change ((RamanujanSelberg.satR π (AutomorphicRepresentationsGL.plE σ v)).map fun z => 1 - z * ((WeilDeligneTheory.ptV k (AutomorphicRepresentationsGL.plE σ v)).q : ℂ) ^ (-(s - 1 / 2))).prod = _
      rw [hsat, UnramifiedQuadraticLocalFactors.qpt, sE, g2 hv, g3]
      obtain ⟨h1, h2⟩ := hg v hv
      exact UnramifiedQuadraticLocalFactors.good_fac (q v) (by have := HasseBoundPowerSeries.q2 v; omega) (a W v) (α v) (β v) h1 h2 s
    · have hu : ¬ Good (W.map (σ.symm : F →+* k)) (AutomorphicRepresentationsGL.plE σ v) := fun h => hv (g1.1 h)
      obtain ⟨-, hn2⟩ := hn v hv
      by_cases hj : IsJIntegralAt₂ W v
      · rw [(loz k _ π hW hM (AutomorphicRepresentationsGL.plE σ v) (UnramifiedQuadraticLocalFactors.jIntegral_map_of_over σ (ho v) W hj) hu).2 (s - 1 / 2)]
        have a0 : α v = 0 := UnramifiedQuadraticLocalFactors.geo_eq hn2 (by rw [← hps v, UnramifiedQuadraticLocalFactors.ps_bad W v hv (UnramifiedQuadraticLocalFactors.not_mult W v hj), map_one])
        rw [a0, hn2]; simp
      · have hj' : ¬ IsJIntegralAt₂ (W.map (σ.symm : F →+* k)) (AutomorphicRepresentationsGL.plE σ v) := fun h => hj (jIntegral_of_map σ (ho v) W h)
        obtain ⟨t1, t2⟩ := Zz.tr σ (ho v) W
        rw [lom k _ π hW hM (AutomorphicRepresentationsGL.plE σ v) hj' (s - 1 / 2), g3, show s - 1 / 2 + 1 / 2 = s by ring, hn2]
        by_cases hS : (minEq W v).HasSplitMultiplicativeReduction (v.adicCompletionIntegers F)
        · rw [if_pos (t2.1 hS)]
          have a1 : α v = 1 := geo_eq2 (by rw [← hn2, ← hps v, ps_spl W v hv hS, hn2])
          rw [a1]; simp
        · rw [if_neg (fun g => hS (t2.2 g))]
          by_cases hM' : (minEq W v).HasMultiplicativeReduction (v.adicCompletionIntegers F)
          · rw [if_pos (t1.1 hM')]
            have a1 : α v = -1 := geo_eq2 (by rw [← hn2, ← hps v, ps_non W v hv hS hM', hn2])
            rw [a1]; simp
          · rw [if_neg (fun g => hM' (t1.2 g))]
            have a0 : α v = 0 := UnramifiedQuadraticLocalFactors.geo_eq hn2 (by rw [← hps v, UnramifiedQuadraticLocalFactors.ps_bad W v hv hM', map_one])
            rw [a0]; simp
  have hLS : ∀ s : ℂ, 3 / 2 < s.re → L (s - 1 / 2) = W.LSeries s := fun s hs => by
    have h2 := hP (s - 1 / 2) (by simp; linarith)
    have h3 := (AutomorphicRepresentationsGL.plE σ).hasProd_iff.2 h2
    simp only [Function.comp_def, key] at h3
    exact h3.unique (HasseBoundPowerSeries.euler W hps ha hb hs)
  obtain ⟨dΛ', hf', he'⟩ := UnramifiedQuadraticLocalFactors.functional_equation_shift_half L Λ A w (Module.finrank ℚ k) hL hΛ hA hf he
  have hd : Module.finrank ℚ k = Module.finrank ℚ F :=
    (AlgEquiv.ofRingEquiv (f := σ) fun x => by simp).toLinearEquiv.finrank_eq
  refine ⟨fun s => L (s - 1 / 2), fun s => (A : ℂ) ^ (1 / 4 : ℂ) * Λ (s - 1 / 2), A, w,
    hL.comp (differentiable_id.sub_const _), dΛ', hA, hw, hLS, fun s hs => ?_, he'⟩
  dsimp only
  rw [hf' s hs, hd]

end TotallyRealModularity
end
end
section
open scoped NumberField Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement NumberField
noncomputable section
namespace TotallyRealModularity.CyclotomicInertiaAction
attribute [local instance] Ideal.Quotient.field

lemma conj_mem_gal_cyclotomic₄ (n : ℕ) (s : G) {x : G} (hx : x ∈ Gal (cyc n)) : s * x * s⁻¹ ∈ Gal (cyc n) :=
  mem_Gal_cyc.2 fun z hz => by
    have h1 : (s⁻¹ z) ^ n = 1 := by rw [← map_pow, hz, map_one]
    have h2 := mem_Gal_cyc.1 hx _ h1
    rw [AlgEquiv.mul_apply, AlgEquiv.mul_apply, h2]
    exact s.apply_symm_apply z

lemma apply_rootOfUnity_eq_pow₂ {P : Ideal Zb} [P.IsPrime] {n : ℕ} (hn : (n : Zb) ∉ P) {σ : G} {e : ℕ}
    (h : ∀ y : Zb, σ • y - y ^ e ∈ P) {z : Qb} (hz : z ^ n = 1) : σ z = z ^ e := by
  have n0 : 0 < n := Nat.pos_of_ne_zero (by rintro rfl; exact hn (by simp))
  let y : Zb := ⟨z, IsIntegral.of_pow n0 (hz ▸ isIntegral_one)⟩
  have yn : y ^ n = 1 := RingOfIntegers.ext (by push_cast; exact hz)
  have ye : y ^ e ∉ P := fun a => by
    have : (y ^ e) ^ n ∈ P := P.pow_mem_of_mem a n n0
    rw [← pow_mul, mul_comm, pow_mul, yn, one_pow] at this
    exact Ideal.IsPrime.ne_top ‹_› ((Ideal.eq_top_iff_one _).2 this)
  have key : σ • y = y ^ e := kummer_eq hn ye
    (by rw [← smul_pow', yn, smul_one, ← pow_mul, mul_comm, pow_mul, yn, one_pow]) (h y)
  have := congrArg (fun x : Zb => (x : Qb)) key
  rw [show ((y ^ e : Zb) : Qb) = z ^ e by push_cast; rfl] at this
  exact this

lemma inertia_le_gal_cyclotomic₂ {P : Ideal Zb} [P.IsPrime] {n : ℕ} (hn : (n : Zb) ∉ P) : Ine P ≤ Gal (cyc n) :=
  fun σ hσ => mem_Gal_cyc.2 fun z hz => by
    simpa using apply_rootOfUnity_eq_pow₂ hn (σ := σ) (e := 1) (fun y => by simpa using (AddSubgroup.mem_inertia.1 hσ) y) hz

lemma act_pow {P : Ideal Zb} {a : G} {Q : ℕ} (h : ∀ x : Zb, a • x - x ^ Q ∈ P) (j : ℕ) (x : Zb) :
    a ^ j • x - x ^ (Q ^ j) ∈ P := by
  rw [← Ideal.Quotient.eq, map_pow]
  induction j generalizing x with
  | zero => simp
  | succ j ih =>
    rw [pow_succ', mul_smul, Ideal.Quotient.eq.2 (h _), map_pow, ih, ← pow_mul, pow_succ]

lemma act_Dec {P : Ideal Zb} [P.IsMaximal] {a : G} {Q : ℕ} (hQ : 0 < Q) (h : ∀ x : Zb, a • x - x ^ Q ∈ P) :
    a ∈ Dec P :=
  mem_Dec_of fun x => by
    rw [← Ideal.Quotient.eq_zero_iff_mem, ← Ideal.Quotient.eq_zero_iff_mem, Ideal.Quotient.eq.2 (h _),
      map_pow, pow_eq_zero_iff hQ.ne']

lemma act_cyc {P : Ideal Zb} [P.IsPrime] {a : G} {Q : ℕ} (h : ∀ x : Zb, a • x - x ^ Q ∈ P) {n j : ℕ}
    (hn : (n : Zb) ∉ P) (hd : n ∣ Q ^ j - 1) (hq : 0 < Q) : a ^ j ∈ Gal (cyc n) :=
  mem_Gal_cyc.2 fun z hz => by
    rw [apply_rootOfUnity_eq_pow₂ hn (act_pow h j) hz]
    obtain ⟨c, hc⟩ := hd
    have q1 : 1 ≤ Q ^ j := Nat.one_le_pow _ _ hq
    rw [show Q ^ j = n * c + 1 by omega, pow_succ, pow_mul, hz, one_pow, one_mul]

lemma cyc_act {P : Ideal Zb} [P.IsPrime] {a : G} {Q : ℕ} (h : ∀ x : Zb, a • x - x ^ Q ∈ P) {n j : ℕ}
    (hn : (n : Zb) ∉ P) (hj : a ^ j ∈ Gal (cyc n)) (hq : 0 < Q) : n ∣ Q ^ j - 1 := by
  have n0 : n ≠ 0 := by rintro rfl; exact hn (by simp)
  have : NeZero n := ⟨n0⟩
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot Qb n
  have e1 := apply_rootOfUnity_eq_pow₂ hn (act_pow h j) hζ.pow_eq_one
  rw [mem_Gal_cyc.1 hj ζ hζ.pow_eq_one] at e1
  apply hζ.dvd_of_pow_eq_one
  have q1 : 1 ≤ Q ^ j := Nat.one_le_pow _ _ hq
  have : ζ ^ (Q ^ j - 1) * ζ = 1 * ζ := by
    rw [← pow_succ, Nat.sub_add_cancel q1, one_mul, ← e1]
  exact mul_right_cancel₀ (hζ.ne_zero n0) this

lemma nat_aux {q b c : ℕ} (hq : 2 ≤ q) (hb : b < c) (h : q ^ c - 1 ∣ q ^ b - 1) : b = 0 := by
  by_contra h0
  have h1 : q ^ b < q ^ c := Nat.pow_lt_pow_right (by omega) hb
  have h2 : 1 < q ^ b := Nat.one_lt_pow h0 (by omega)
  have := Nat.le_of_dvd (by omega) h
  omega

lemma pow_sub_one_notMem {P : Ideal Zb} (hP : P.IsMaximal) {q c : ℕ} (hq : (q : Zb) ∈ P) (hc : 0 < c)
    (q1 : 1 ≤ q) : ((q ^ c - 1 : ℕ) : Zb) ∉ P := fun h => by
  have h2 : (q : Zb) ^ c ∈ P := P.pow_mem_of_mem hq c hc
  rw [Nat.cast_sub (Nat.one_le_pow _ _ q1), Nat.cast_pow, Nat.cast_one] at h
  exact hP.ne_top ((Ideal.eq_top_iff_one _).2 (by simpa using P.sub_mem h2 h))

def GeneratedByElementAndGal (a : G) (E : Fld) (h : ∀ j : ℤ, ∀ x ∈ Gal E, a ^ j * x * (a ^ j)⁻¹ ∈ Gal E) : Subgroup G where
  carrier := {σ | ∃ j : ℤ, a ^ j * σ ∈ Gal E}
  one_mem' := ⟨0, by simp [one_mem]⟩
  mul_mem' := by
    rintro σ τ ⟨i, hi⟩ ⟨j, hj⟩
    refine ⟨j + i, ?_⟩
    have := mul_mem (h j _ hi) hj
    convert this using 1
    rw [zpow_add]; group
  inv_mem' := by
    rintro σ ⟨i, hi⟩
    refine ⟨-i, ?_⟩
    have := h (-i) _ (inv_mem hi)
    convert this using 1
    group

lemma mem_Hs {a : G} {E : Fld} {h} {σ : G} : σ ∈ GeneratedByElementAndGal a E h ↔ ∃ j : ℤ, a ^ j * σ ∈ Gal E := Iff.rfl

end TotallyRealModularity.CyclotomicInertiaAction
end
end
section
open scoped NumberField Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement NumberField
noncomputable section
namespace TotallyRealModularity
open CyclotomicInertiaAction

theorem totallyRealFieldWithFrobeniusPower_of (h21 : CharactersWithLocalConditions.ExtensionWithPrescribedCompletions) : TotallyRealFieldWithFrobeniusPower := by
  intro k _ _ P g N d hP hgk hg fN gN d0
  have := hP
  set q := GaloisComparison.qq k P with hq
  have q2 : 2 ≤ q := GaloisComparison.two_le_residueCard₄ inferInstance hP
  have qP : (q : Zb) ∈ P := WeilDeligneTheory.F.q_mem (WeilDeligneTheory.ptP k inferInstance P hP)
  set Q := q ^ d with hQ
  have Q2 : 2 ≤ Q := q2.trans (Nat.le_self_pow d0.ne' q)
  have QP : (Q : Zb) ∈ P := by rw [hQ, Nat.cast_pow]; exact P.pow_mem_of_mem qP d d0
  obtain ⟨m, m0, gm⟩ : ∃ m, 0 < m ∧ g ^ m ∈ Gal N := by
    have := WeilDeligneTheory.gal_fi fN
    exact ⟨(Gal N).normalCore.index, Nat.pos_of_ne_zero Subgroup.FiniteIndex.index_ne_zero,
      (Gal N).normalCore_le ((Gal N).normalCore.pow_index_mem g)⟩
  have Qm : Q ≤ Q ^ m := Nat.le_self_pow m0.ne' Q
  set r₁ := Q ^ 1 - 1 with hr₁
  set r₂ := Q ^ m - 1 with hr₂
  have n₁ : (r₁ : Zb) ∉ P := pow_sub_one_notMem hP QP one_pos (by omega)
  have n₂ : (r₂ : Zb) ∉ P := pow_sub_one_notMem hP QP m0 (by omega)
  have p₁ : 0 < r₁ := by rw [hr₁, pow_one]; omega
  have p₂ : 0 < r₂ := by omega
  let M : Fld := N ⊔ (cyc r₁ ⊔ cyc r₂)
  have fM : FiniteDimensional ℚ M := by
    have := fd_cyc p₁; have := fd_cyc p₂; infer_instance
  have gM : GalOver k M := ⟨gN.1.trans le_sup_left, fun s hs x hx => by
    obtain ⟨x1, x2⟩ := mem_Gal_sup.1 hx
    obtain ⟨x3, x4⟩ := mem_Gal_sup.1 x2
    exact mem_Gal_sup.2 ⟨gN.2 s hs x x1, mem_Gal_sup.2 ⟨conj_mem_gal_cyclotomic₄ _ s x3, conj_mem_gal_cyclotomic₄ _ s x4⟩⟩⟩
  obtain ⟨E, sE, tE, hE⟩ := h21 k inferInstance {placeUnderMaximalIdeal₃ k P} (fun _ => M) (fun _ _ => ⟨fM, gM⟩)
  have hEM : Dec P ⊓ Gal E = Dec P ⊓ Gal M := hE _ (Finset.mem_singleton_self _) P hP rfl
  have gE : GalOver k E := WeilDeligneTheory.SolStep.galOver sE
  have fE : FiniteDimensional ℚ E := sE.2.1
  let H := GeneratedByElementAndGal g E fun j x hx => gE.2 _ (zpow_mem hgk j) x hx
  have h1 : H ≤ Gal k := by
    rintro σ ⟨j, hj⟩
    simpa using mul_mem (inv_mem (zpow_mem hgk j)) (Gal_anti sE.1 hj)
  have h2 : Gal E ≤ H := fun σ hσ => ⟨0, by simpa using hσ⟩
  obtain ⟨K, nK, kK, eK⟩ := ClassFieldsTheory.G.exists_sub fE H h1 h2
  have KE : K ≤ E := ClassFieldsTheory.R.le_of_Gal (by rw [eK]; exact h2)
  have tK : IsTotallyReal K := by
    have := nf E
    let _ : Algebra K E := (IntermediateField.inclusion KE).toAlgebra
    have : IsScalarTower ℚ K E := IsScalarTower.of_algebraMap_eq fun _ => rfl
    have : Algebra.IsAlgebraic K E := Algebra.IsAlgebraic.tower_top (K := ℚ) K
    exact IsTotallyReal.of_algebra (F := K) (K := E)
  have gK : g ∈ Gal K := by rw [eK]; exact ⟨-1, by simp [one_mem]⟩
  have gD : g ∈ Dec P := act_Dec (by omega) hg
  have key : ∀ σ ∈ Dec P ⊓ Gal K, ∃ j : ℤ, g ^ j * σ ∈ Gal M := by
    rintro σ ⟨hD, hK⟩
    rw [eK] at hK
    obtain ⟨j, hj⟩ := hK
    exact ⟨j, (hEM.le ⟨mul_mem (zpow_mem gD j) hD, hj⟩).2⟩
  have c₁ : g ∈ Gal (cyc r₁) := by simpa using act_cyc hg n₁ (j := 1) dvd_rfl (by omega)
  have locK : loc K P ≤ Gal (cyc r₁) := fun σ hσ => by
    obtain ⟨j, hj⟩ := key σ hσ
    simpa using mul_mem (zpow_mem c₁ (-j)) (mem_Gal_sup.1 (mem_Gal_sup.1 hj).2).1
  have qK1 : GaloisComparison.qq K P ≤ Q := PolarisedDeformation.ke.qq_le_of_smul_sub_pow_mem gK hg (by omega)
  have qK2 : GaloisComparison.qq K P ≡ 1 [MOD r₁] := PolarisedDeformation.mk2.qq_modEq_one_of_loc_le_gal_cyc hP n₁ locK
  have qK3 : 2 ≤ GaloisComparison.qq K P := GaloisComparison.two_le_residueCard₄ inferInstance hP
  have qKe : GaloisComparison.qq K P = Q := by
    have a := (Nat.modEq_iff_dvd' (by omega)).1 qK2.symm
    have b := Nat.le_of_dvd (by omega) a
    rw [hr₁, pow_one] at b
    omega
  refine ⟨K, kK, inferInstance, tK, ⟨gK, fun x => by
    show g • x - x ^ GaloisComparison.qq K P ∈ P; rw [qKe]; exact hg x⟩, qKe, fun σ hσ => ?_⟩
  obtain ⟨j, hj⟩ := key σ ⟨Ine_le_Dec P hσ.1, hσ.2⟩
  have hN := (mem_Gal_sup.1 hj).1
  have hc := (mem_Gal_sup.1 (mem_Gal_sup.1 hj).2).2
  have a1 : g ^ j ∈ Gal (cyc r₂) := by simpa using mul_mem hc (inv_mem (inertia_le_gal_cyclotomic₂ n₂ hσ.1))
  have c₂ : g ^ m ∈ Gal (cyc r₂) := act_cyc hg n₂ dvd_rfl (by omega)
  have hm : (0 : ℤ) < m := by exact_mod_cast m0
  obtain ⟨b, hb⟩ : ∃ b : ℕ, (b : ℤ) = j % m := ⟨(j % m).toNat, Int.toNat_of_nonneg (Int.emod_nonneg _ hm.ne')⟩
  have bm : b < m := by have := Int.emod_lt_of_pos j hm; omega
  have e : g ^ j = (g ^ m) ^ (j / m) * g ^ b := by
    rw [← zpow_natCast g m, ← zpow_mul, ← zpow_natCast g b, ← zpow_add, hb]
    rw [Int.mul_ediv_add_emod]
  have gb : g ^ b ∈ Gal (cyc r₂) := by
    have := mul_mem (inv_mem (zpow_mem c₂ (j / m))) a1
    rwa [e, inv_mul_cancel_left] at this
  have b0 : b = 0 := nat_aux Q2 bm (cyc_act hg n₂ gb (by omega))
  rw [b0, pow_zero, mul_one] at e
  have gj : g ^ j ∈ Gal N := e ▸ zpow_mem gm _
  simpa using mul_mem (inv_mem gj) hN

theorem totallyRealFieldWithFrobenius_of (h21 : CharactersWithLocalConditions.ExtensionWithPrescribedCompletions) : TotallyRealFieldWithFrobenius := by
  intro k _ _ P g N d hP hg fN gN d0
  exact totallyRealFieldWithFrobeniusPower_of h21 k P (g ^ d) N d hP (pow_mem hg.1 d) (PolarisedDeformation.ke.frob_pow hg d) fN gN d0

theorem fldA'_of (h : WeilDeligneTheory.SolvableExtPrescribedCompletions) : TotallyRealFieldWithFrobeniusPower := totallyRealFieldWithFrobeniusPower_of (WeilDeligneTheory.a21 h)
theorem totallyRealFieldWithFrobenius_of_solvable (h : WeilDeligneTheory.SolvableExtPrescribedCompletions) : TotallyRealFieldWithFrobenius := totallyRealFieldWithFrobenius_of (WeilDeligneTheory.a21 h)

end TotallyRealModularity
end
end
