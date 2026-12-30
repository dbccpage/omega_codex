import Gln.ArtinConjecture.AllFieldsProofs.Selmer.LiftingObstruction.Defs
import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.VersalDeformation.Defs
import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.VersalDeformation.UniversalRing
import Gln.ArtinConjecture.AllFieldsProofs.Selmer.LiftingObstruction.ScalarProjection
import Gln.ArtinConjecture.AllFieldsProofs.Selmer.LiftingObstruction.PassageToLimit
import Gln.ArtinConjecture.AllFieldsProofs.Selmer.LiftingObstruction.TraceZeroFiniteLayer
import Gln.ArtinConjecture.AllFieldsProofs.Selmer.LiftingObstruction.DualSelmerLayers
import Gln.ArtinConjecture.AllFieldsProofs.Selmer.LiftingObstruction.FiniteLayers
import Gln.ArtinConjecture.AllFieldsProofs.Selmer.LiftingObstruction.TameChartCoefficients
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.SquareZeroLiftDefects
open ArtinAllFields ArtinAllFields.EF ArtinAllFields.EF.EveryFieldAutomorphy ArtinSoluble ArtinSoluble.L ArtinAllFields.Gal IsLocalRing ArtinAllFieldsProofs.EventuallyVersal
open ArtinAllFields.EF.RankInduction₂ (WildPrime TamePrime far)
variable {p : ℕ} [Fact p.Prime] {n : ℕ} {E : PField p}

variable {E₁ : ImagQuad p} {F : Fld E₁}

theorem base_facts {D : Setting p} {j : ℕ} {y : Arc p n} {A : D.Cls} (S₀ : A.Level) {S : D.K.Lev} (hN : ¬ p ∣ n + 1)
    (hj : 0 < j) (hy : IsFirstOrderSurjectiveSolution D S₀.1.set j ⊥ y) (hS : S₀.1 ≤ S) (hSA : D.IsLevel A.set S) (hg : Good S₀.1 S y) (hl : S.L1) (L : Dom E) (c : Cmp D.K n L)
    (hc : ∀ v, IsLift (c v)) (hd : DetTrivialOnTorsion c) [ArtinSoluble.CA.IsCNL (U c S)] (f : U c S →+* Kb p) (hf : IsPowerSeriesPoint y (uSol c S) f)
    (hm : ∀ a ∈ maximalIdeal L, f (algebraMap L (U c S) a) = 0) :
    ArtinSoluble.CA.IsCNL (U c S ⧸ RingHom.ker f) ∧ IsSol S ((uSol c S).map (Ideal.Quotient.mk (RingHom.ker f))) ∧
      IsUnit (((n + 1 : ℕ)) : U c S ⧸ RingHom.ker f) := by
  classical
  have hPr : (RingHom.ker f).IsPrime := RingHom.ker_isPrime f
  have : IsDomain (U c S ⧸ RingHom.ker f) := Ideal.Quotient.isDomain _
  have cD : ArtinSoluble.CA.IsCNL (U c S ⧸ RingHom.ker f) :=
    ArtinSoluble.CA.isCNL_of_surjective_of_nontrivial (Ideal.Quotient.mk _) Ideal.Quotient.mk_surjective
  have hne : solIdeal c S ≠ ⊤ := Ideal.Quotient.nontrivial_iff.1 inferInstance
  obtain ⟨-, -, hsol⟩ := univ L c hc S hne
  have hinj : Function.Injective (Ideal.Quotient.lift (RingHom.ker f) f fun a ha => ha) :=
    RingHom.lift_injective_of_ker_le_ideal _ _ le_rfl
  have hK : CharP (Kb p) p := charP_of_injective_ringHom (algebraMap (ZMod p) (Kb p)).injective p
  have : CharP (U c S ⧸ RingHom.ker f) p := ⟨fun x => by
    rw [← hinj.eq_iff, map_natCast, map_zero]
    exact CharP.cast_eq_zero_iff (Kb p) p x⟩
  refine ⟨cD, hsol _ (RingHom.ker_ne_top f), ?_⟩
  have h1 : ((n + 1 : ℕ) : ZMod p) ≠ 0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff]; exact hN
  have := (isUnit_iff_ne_zero.2 h1).map (ZMod.castHom (dvd_refl p) (U c S ⧸ RingHom.ker f))
  simpa using this

theorem trace_killed {D : Setting p} {j : ℕ} {y : Arc p n} {A : D.Cls} (S₀ : A.Level) {S : D.K.Lev} (hN : ¬ p ∣ n + 1)
    (hj : 0 < j) (hy : IsFirstOrderSurjectiveSolution D S₀.1.set j ⊥ y) (hS : S₀.1 ≤ S) (hSA : D.IsLevel A.set S) (hg : Good S₀.1 S y) (hl : S.L1) (L : Dom E) (c : Cmp D.K n L)
    (hc : ∀ v, IsLift (c v)) (hd : DetTrivialOnTorsion c) [ArtinSoluble.CA.IsCNL (U c S)] (f : U c S →+* Kb p) (hf : IsPowerSeriesPoint y (uSol c S) f)
    (hm : ∀ a ∈ maximalIdeal L, f (algebraMap L (U c S) a) = 0)
    (f₂ : D.K.G → D.K.G → Mat n (U c S ⧸ RingHom.ker f)) (w : WildPrime D.K → D.K.G → Mat n (U c S ⧸ RingHom.ker f))
    (e : TamePrime D.K → Mat n (U c S ⧸ RingHom.ker f)) (ho : IsLiftObstruction S (Base.of ((uSol c S).map (Ideal.Quotient.mk (RingHom.ker f)))) f₂ w e) :
    ∃ u ≠ 0, ∃ (f' : D.K.G → D.K.G → Mat n (U c S ⧸ RingHom.ker f)) (w' : WildPrime D.K → D.K.G → Mat n (U c S ⧸ RingHom.ker f))
      (e' : TamePrime D.K → Mat n (U c S ⧸ RingHom.ker f)), IsLiftObstruction S (Base.of ((uSol c S).map (Ideal.Quotient.mk (RingHom.ker f)))) f' w' e' ∧ IsScal (Base.of ((uSol c S).map (Ideal.Quotient.mk (RingHom.ker f)))) f' w' e' ∧
      (∀ g h, ((f₂ - f') g h * ((uSol c S).map (Ideal.Quotient.mk (RingHom.ker f))).x (g * h)⁻¹).trace = 0) ∧
      (∀ (v : WildPrime D.K) (g : Dec v.1), ((w - w') v ↑g * (((uSol c S).map (Ideal.Quotient.mk (RingHom.ker f))).x ↑g *
        ((uSol c S).map (Ideal.Quotient.mk (RingHom.ker f))).j v)⁻¹).trace = 0) ∧
      Killed S (Base.of ((uSol c S).map (Ideal.Quotient.mk (RingHom.ker f)))) u (f₂ - f') (w - w') (e - e') := by
  classical
  have hPr : (RingHom.ker f).IsPrime := RingHom.ker_isPrime f
  have : IsDomain (U c S ⧸ RingHom.ker f) := Ideal.Quotient.isDomain _
  have cD : ArtinSoluble.CA.IsCNL (U c S ⧸ RingHom.ker f) :=
    ArtinSoluble.CA.isCNL_of_surjective_of_nontrivial (Ideal.Quotient.mk _) Ideal.Quotient.mk_surjective
  have hne : solIdeal c S ≠ ⊤ := Ideal.Quotient.nontrivial_iff.1 inferInstance
  obtain ⟨-, hres, hsol⟩ := univ L c hc S hne
  have hP : IsSol S ((uSol c S).map (Ideal.Quotient.mk (RingHom.ker f))) := hsol _ (RingHom.ker_ne_top f)
  have hinj : Function.Injective (Ideal.Quotient.lift (RingHom.ker f) f fun a ha => ha) :=
    RingHom.lift_injective_of_ker_le_ideal _ _ le_rfl
  have hK : CharP (Kb p) p := charP_of_injective_ringHom (algebraMap (ZMod p) (Kb p)).injective p
  have : CharP (U c S ⧸ RingHom.ker f) p := ⟨fun x => by
    rw [← hinj.eq_iff, map_natCast, map_zero]
    exact CharP.cast_eq_zero_iff (Kb p) p x⟩
  have hp0 : ((p : ℕ) : U c S ⧸ RingHom.ker f) = 0 := CharP.cast_eq_zero _ p
  have hN' : IsUnit (((n + 1 : ℕ)) : U c S ⧸ RingHom.ker f) := by
    have h1 : ((n + 1 : ℕ) : ZMod p) ≠ 0 := by
      rw [Ne, ZMod.natCast_eq_zero_iff]; exact hN
    have := (isUnit_iff_ne_zero.2 h1).map (ZMod.castHom (dvd_refl p) (U c S ⧸ RingHom.ker f))
    simpa using this
  obtain ⟨f', w', e', ho', hs', ho0, hf0, hw0, he0⟩ := split_scalar S _ hP hN' f₂ w e ho
  obtain ⟨u, hu, hdual⟩ := dual_layer S₀ hN hj hy hS hSA hg hl L c hc hd f hf hm
  refine ⟨u, hu, f', w', e', ho', hs', hf0, hw0, ?_⟩
  have : IsLocalRing (U c S ⧸ RingHom.ker f) := cD.isLocalRing
  have : Finite (ResidueField (U c S ⧸ RingHom.ker f)) := finite_residue L hres (RingHom.ker_ne_top f)
  have hpm : ((p : ℕ) : U c S ⧸ RingHom.ker f) ∈ maximalIdeal (U c S ⧸ RingHom.ker f) := by rw [hp0]; exact zero_mem _
  refine layer_killed hpm S _ hP _ _ _ ho0 u fun N => ?_
  rcases Nat.eq_zero_or_pos N with rfl | hN0
  · have : Subsingleton ((U c S ⧸ RingHom.ker f) ⧸ maximalIdeal (U c S ⧸ RingHom.ker f) ^ 0) := by
      rw [pow_zero, Ideal.one_eq_top]; exact Ideal.Quotient.subsingleton_iff.2 rfl
    exact killed_of_subsingleton _ _ _ _ _ _
  · set I := maximalIdeal (U c S ⧸ RingHom.ker f) ^ N with hI
    have hIt : I ≠ ⊤ := by
      rw [hI]; exact fun h => (IsLocalRing.maximalIdeal.isMaximal _).ne_top
        (Ideal.eq_top_iff_one _ |>.2 (Ideal.pow_le_self hN0.ne' ((Ideal.eq_top_iff_one _).1 h)))
    have : Nontrivial ((U c S ⧸ RingHom.ker f) ⧸ I) := Ideal.Quotient.nontrivial_iff.2 hIt
    have : IsLocalRing ((U c S ⧸ RingHom.ker f) ⧸ I) :=
      IsLocalRing.of_surjective' (Ideal.Quotient.mk I) Ideal.Quotient.mk_surjective
    have : Finite ((U c S ⧸ RingHom.ker f) ⧸ I) := finite_quot N
    have : IsLocalHom (Ideal.Quotient.mk I) := Function.Surjective.isLocalHom _ Ideal.Quotient.mk_surjective
    have hPN := isSol_map S hP (Ideal.Quotient.mk I) Ideal.Quotient.mk_surjective
    have hpN : ((p : ℕ) : (U c S ⧸ RingHom.ker f) ⧸ I) = 0 := by
      rw [← map_natCast (Ideal.Quotient.mk I), hp0, map_zero]
    have hηN : ∀ v : TamePrime D.K, v.1 ∈ S.primes → v.1 ∉ S₀.1.primes →
        (((uSol c S).map (Ideal.Quotient.mk (RingHom.ker f))).map (Ideal.Quotient.mk I)).η v = 0 := fun v h1 h2 => by
      have := eta_new S₀ hN hj hy hS hSA hg hl L c hc hd f hf hm v h1 h2
      funext i
      simp only [Sol.map_η] at this ⊢
      have hi := congrFun this i
      simp only [Sol.map_η] at hi
      rw [hi]; simp
    have hunitj : ∀ (v : WildPrime D.K) (g : D.K.G), IsUnit ((((uSol c S).map (Ideal.Quotient.mk (RingHom.ker f))).x g) *
        ((uSol c S).map (Ideal.Quotient.mk (RingHom.ker f))).j v).det := fun v g => by
      rw [Matrix.det_mul]
      exact (res1_det (hP.rep.res g)).mul (res1_det (hP.j_res v))
    have hdualN := hdual N
    rw [← maximalIdeal_quot (RingHom.ker_ne_top f)] at hdualN
    refine cone_killed S₀ hS hSA hN hpN _ hPN hηN _ _ _ (ho0.map _ Ideal.Quotient.mk_surjective) (fun g h => ?_)
      (fun v g => ?_) (fun v => ?_) _ hdualN
    · have h0 := hf0 g h
      simp only [Sol.map_x] at h0 ⊢
      rw [tr_map_mul, h0, map_zero]
    · have h0 := hw0 v g
      have hu := hunitj v g
      simp only [Sol.map_x, Sol.map_j] at h0 hu ⊢
      rw [trace_map _ _ _ _ hu, h0, map_zero]
    · have h0 := he0 v
      simp only [Sol.map_x] at h0 ⊢
      rw [tr_map_mul, h0, map_zero]

end ArtinAllFieldsProofs.SquareZeroLiftDefects
