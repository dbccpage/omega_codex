import Gln.Functoriality.SmallRank.LFunctions.AutomorphicLFunctions.RankinSelberg
import Gln.Functoriality.SmallRank.GaloisRepresentations.WeilDeligne.InductionMackey
open NumberField Filter Topology IsDedekindDomain
open scoped Classical
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace AutomorphicRepresentationsGL
open SymmetricPowerDeduction SymmetricPowerDeduction.Loc SymmetricPowerDeduction.AutomorphicData WeilDeligneTheory EulerProductAnalysis
variable {X : GaloisHodgeTateData} {K : TotallyRealSubfield}
theorem Hecke.unitary_fin {k : Type} [Field k] [NumberField k] (η : Hecke k) {r : ℕ} (h : 0 < r)
    (e : ∀ x, η.χ x ^ r = 1) : η.cusp.Unitary := by
  obtain ⟨s, hs⟩ := η.exp
  have : (r : ℂ) * s = 0 := exp_inj fun t => by
    rw [mul_assoc, Complex.exp_nat_mul, ← hs, ← Units.val_pow_eq_pow_val, e]; simp
  exact ⟨s, by rw [(mul_eq_zero.1 this).resolve_left (by exact_mod_cast h.ne')]; rfl, η.cen hs⟩
theorem cyc_two (hC : T.CycOf) {F F' : TotallyRealSubfield} (h : F ≤ F') (r : rk F F' = 2) :
    ∃ s σ η, CycExt F.K F'.K 2 s σ η := by
  have i : ((CharactersWithLocalConditions.Gal F'.K).subgroupOf (CharactersWithLocalConditions.Gal F.K)).index = 2 := (rk_rel h).trans r
  obtain ⟨s, hs⟩ : ∃ s : CharactersWithLocalConditions.Gal F.K, s ∉ (CharactersWithLocalConditions.Gal F'.K).subgroupOf (CharactersWithLocalConditions.Gal F.K) := by
    by_contra! c
    rw [(Subgroup.eq_top_iff' _).2 c] at i; simp at i
  refine ⟨s, hC _ _ 2 (fun g => if g ∈ CharactersWithLocalConditions.Gal F'.K then 1 else Multiplicative.ofAdd 1) s Nat.prime_two h
    (fun a ha b hb => ?_) (fun g _ => ?_) s.2 (if_neg hs)⟩
  · have : a * b ∈ CharactersWithLocalConditions.Gal F'.K ↔ (a ∈ CharactersWithLocalConditions.Gal F'.K ↔ b ∈ CharactersWithLocalConditions.Gal F'.K) :=
      Subgroup.mul_mem_iff_of_index_two i (a := ⟨a, ha⟩) (b := ⟨b, hb⟩)
    by_cases p : a ∈ CharactersWithLocalConditions.Gal F'.K <;> by_cases q : b ∈ CharactersWithLocalConditions.Gal F'.K <;> simp only [this, p, q] <;> simp
    decide
  · split_ifs with p <;> simp [p]
namespace AutomorphicLFunctionHypotheses
variable (A : AutomorphicLFunctionHypotheses)
include A
theorem ac (hA : T.ArtinFiniteOrderGaloisToHeckeCharacter) (hC : T.CycOf) {F F' : TotallyRealSubfield} (h : F ≤ F') (r : rk F F' = 2) :
    ∃ η : UC F.K, η.1.1 = 1 ∧ (∀ w, placeRamificationIdx h w = 2 → ¬ Unr (η.par (.inl (finitePlaceBelow h w)))) ∧
    ∀ ρ : UC F.K, ρ.tw η ≠ ρ → ∃ ρ' : UC F'.K, ∀ w, ρ'.par w = RestrictFamily (W := world X) h ρ.par w := by
  obtain ⟨s, σ, η, C⟩ := cyc_two hC h r
  obtain ⟨χ, h1, h2⟩ := C.eta
  obtain ⟨η', a1, ⟨m, m0, a2⟩, -, a3, -⟩ := hA.2 F.K χ F'.K F'.fd fun g => (h1 g).2
  obtain rfl : η = η' := Hecke.ext' fun x => by rw [h2 x, a1 x]
  refine ⟨⟨⟨1, η.cusp⟩, one_pos, η.unitary_fin m0 a2⟩, rfl, fun w e u => ?_, fun ρ n => ?_⟩
  · have o := liesOver_point_below weil h w
    have k : ∀ v P hP ho, parameterOfQuasicharacter ⟨F.K, F.fd, v, P, hP, ho⟩ (η.loc v) =
        parameterOfCharacter ⟨F.K, F.fd, v, P, hP, ho⟩ (restrictConjCharacter (WW F.K P) 1 (subgroupExtendByZero₃ fun g => (χ g : ℂ))) := fun v P hP ho => by
      obtain rfl : (ptk F.K P hP).v = v := HeightOneSpectrum.ext ho
      exact a3 P hP
    have d := GaloisRepresentationBasics.sat_card u
    have d1 := A.par_dim ⟨⟨1, η.cusp⟩, one_pos, η.unitary_fin m0 a2⟩ (.inl (finitePlaceBelow h w))
    have p : Cusp.par (pt F (finitePlaceBelow h w)) η.cusp = _ :=
      (char_par A.W A.B A.G A.O (pt F (finitePlaceBelow h w)) η).trans (k _ _ _ _)
    obtain ⟨ψ, -, b1, b2, b3⟩ := exists_isSmoothCharacterBounded_restrict weil (χ := χ) (L := F') (fun g => (h1 g).2) (finitePlaceBelow h w)
    have key : ∀ g ∈ LocalInertiaGroup F.K (pt F (finitePlaceBelow h w)).P, g ∈ CharactersWithLocalConditions.Gal F'.K := fun g hg => by
      have hW := (weil.le (pt F (finitePlaceBelow h w))).1 hg
      have z := GaloisRepresentationBasics.Z_unr u 1 hW
      rw [(mem_localInertiaGroup_iff_deg_eq_zero weil hW).1 hg] at z
      simp only [neg_zero, zpow_zero, Multiset.map_const', Multiset.sum_replicate, d.trans d1, one_smul] at z
      have z' := (invariant_parameterOfCharacter weil _ (b1 ▸ b2) 1 g).symm.trans ((congrArg (Z _ · 1 g) p).symm.trans z)
      replace z' := (congrFun b1 g).symm.trans z'
      rw [subgroupExtendByZero_of_mem₂ _ hW, b3] at z'
      exact (h1 ⟨g, hg.2⟩).1 (Units.ext z')
    have : LocalInertiaGroup F.K (pt F' w).P ≤ LocalInertiaGroup F'.K (pt F' w).P := fun g hg => ⟨hg.1, by
      have m := mul_mem (mul_mem (inv_mem o.mem) hg.2) o.mem
      have := (h1 ⟨_, m⟩).2 (key _ (o.memI.1 hg))
      rw [show (⟨_, m⟩ : CharactersWithLocalConditions.Gal F.K) = ⟨_, o.mem⟩⁻¹ * ⟨g, hg.2⟩ * ⟨_, o.mem⟩ from rfl, map_mul, map_mul, map_inv,
        mul_comm, ← mul_assoc, mul_inv_cancel, one_mul] at this
      exact (h1 _).1 this⟩
    have := (Subgroup.relIndex_eq_one.2 this).symm.trans (weil.idx h w).1
    omega
  · obtain ⟨c, c1, -, c2⟩ := UC.rank_one ⟨⟨1, η.cusp⟩, one_pos, η.unitary_fin m0 a2⟩ rfl
    obtain rfl : η = c := Hecke.cusp_inj (eq_of_heq (Sigma.mk.inj c1).2)
    obtain ⟨π', b, -⟩ := (A.G.ac _ _ 2 s σ η C Nat.prime_two).1 _ ρ.1.2 ρ.2.1 fun e =>
      n (UC.ext' (by rw [c2, e]))
    obtain ⟨w⟩ : Nonempty (TotallyRealFieldFinitePlace F') := by
      obtain ⟨P, hP⟩ := Ideal.exists_maximal CharactersWithLocalConditions.Zb
      exact ⟨(ptP F'.K F'.fd P hP).v⟩
    refine ⟨⟨⟨_, π'⟩, ρ.2.1, A.unitary_of ρ.2.1 π' w ?_⟩, ?_⟩
    · rw [A.parameter_strong_base_change h b w]
      refine Eq.trans ?_ (congrArg (resP _ _ _) (A.G.exp F ρ (.inl (finitePlaceBelow h w))).2)
      simp only [AutomorphicRepresentationsGL.resP, Multiset.map_bind, Multiset.bind_map, Multiset.map_map]; rfl
    · rintro (w | w)
      · exact A.parameter_strong_base_change h b w
      · exact (b.2.2 _ _ rfl).trans (restrictParameter_real h _ _ _).symm
variable (lf : LocalFacts (world X)) (sh : AutomorphicComparison.LocalFactorShape (world X))
include lf
theorem tr_one (ρ : UC K.K) (h : ρ.1.1 = 1) (v : TotallyRealFieldFinitePlace K) (u : Unr (ρ.par (.inl v))) :
    trSym ρ v = tr (pp X ρ ρ) v := funext fun k => by
  have e : tr (pp X ρ ρ) v k = _ := (lf.laws K (.inl v)).trPow_satake_tensorParameter (GaloisRepresentationBasics.q_pos (pt K v)).ne' u u k
  obtain ⟨a, ha⟩ := Multiset.card_eq_one.1 ((GaloisRepresentationBasics.sat_card u).trans ((A.par_dim ρ _).trans h))
  rw [e, trSym]
  erw [ha]
  simp [DirichletSeriesPositivity.trPow]; ring
include sh
theorem sym (ρ : UC K.K) : ∀ᶠ S : Finset (SymmetricPowerDeduction.Pl K) in atTop, ∃ (L : ℂ → ℂ) (x₀ : ℝ),
    MeromorphicAt L 1 ∧ meromorphicOrderAt L 1 ≤ 0 ∧ DifferentiableOn ℂ L H1 ∧
    ∀ s : ℂ, x₀ < s.re → HasPartialEulerProduct (trSym ρ) S s (L s) := by
  by_cases h : ρ.1.1 = 1
  · obtain ⟨f, g, e, Q, C⟩ := A.core lf sh ρ ρ
    filter_upwards [A.big ρ ρ] with S b
    obtain ⟨h1, -, h3, h4, h5⟩ := A.part lf sh b C
    exact ⟨_, 1, mero_div h1 C.dQ 1, ord_le (h5 1 (by simp)), h4, fun s hs =>
      (h3 s hs).congr fun v hv => (A.tr_one lf ρ h v (b.2 v hv).1).symm⟩
  · filter_upwards [A.G.sym2 K ρ (by have := ρ.2.1; omega)] with S ⟨L, x, a, b, c, d⟩
    exact ⟨L, x, a 1 trivial, d 1 rfl, b, c⟩
theorem autFacts (hA : T.ArtinFiniteOrderGaloisToHeckeCharacter) (hC : T.CycOf) (hF : T.HeckeF) : AutFacts (world X) where
  rank_pos ρ := ρ.2.1
  par_dim := A.par_dim
  par_unr := A.par_unr
  par_one _ := A.par_one
  par_dual ρ := funext (A.par_dual ρ)
  par_tw ρ χ h := funext (A.par_tw ρ χ h)
  cc_unit := A.cc_unit
  cc ρ h w := (congrArg detSign (Multiset.map_id' _)).trans (A.cc ρ h w)
  exp := A.G.exp _
  smo S S' h := A.G.jacquetShalikaMultiplicityOne _ S S' (h.mono fun _ e => congrArg sat e)
  rs := A.rs lf sh
  rankinSelberg_functionalEq ρ ρ' := ⟨A.hasMeromorphicFunctionalEq_rankinSelberg lf sh ρ ρ', A.nice' lf sh⟩
  gj := A.gj lf sh
  takeda_symmSq_holomorphic ρ := (A.sym lf sh ρ).mono fun _ ⟨L, x, _, _, a, b⟩ => ⟨L, x, a, b⟩
  ber S h _ := unlinked_small (A.small S h _)
  ac h r := let ⟨η, a, b, c⟩ := A.ac (X := X) hA hC h r
    ⟨η, a, b, fun ρ n => (c ρ n).imp fun _ e => ⟨.of_forall fun w => e (.inl w), fun w _ => e w⟩⟩
  norm := (hF X).1
  hecke := (hF X).2.1
  chi1 := (hF X).2.2.1
  chi2 := (hF X).2.2.2
end AutomorphicLFunctionHypotheses
theorem autFacts (W : WeilGroupTheorems) (B : Bas) (G : GlobalGLTheorems) (O : T.ParOps) (hE : WeilDeligneTheory.T.EpsLoc) (hA : T.ArtinFiniteOrderGaloisToHeckeCharacter)
    (hC : T.CycOf) (hF : T.HeckeF) (X : GaloisHodgeTateData) : AutFacts (world X) :=
  AutomorphicLFunctionHypotheses.autFacts ⟨W, B, G, O⟩ (localFacts weil hE _) (localShape_world weil hE _) hA hC hF
end AutomorphicRepresentationsGL
