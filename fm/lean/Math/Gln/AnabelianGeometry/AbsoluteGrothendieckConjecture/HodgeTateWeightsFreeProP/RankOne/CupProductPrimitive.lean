import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.HodgeTateWeightsFreeProP.RankOne.TriangularMatrixGroup
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.HodgeTateWeightsFreeProP.RankOne.PadicIntegerLimits
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.HodgeTateWeightsFreeProP.RankOne.CupProductInvariant

namespace AbsoluteGrothendieck.FreeProPHodgeTateWeights

open MonoidAlgebra

noncomputable section

section

variable (p : ℕ) [Fact p.Prime] {F : Type} [Group F] [TopologicalSpace F]
  {K : Type} [Field K] [TopologicalSpace K] [IsTopologicalRing K]

theorem finite_monoidAlgebra_zmod_prime_pow (μ : Type) [CommGroup μ] [Finite μ] (r : ℕ) :
    Finite (MonoidAlgebra (ZMod (p ^ r)) μ) :=
  haveI : NeZero (p ^ r) := ⟨pow_ne_zero r (Fact.out : p.Prime).ne_zero⟩
  Finite.of_equiv _ (MonoidAlgebra.coeffEquiv.trans Finsupp.equivFunOnFinite).symm

theorem alg_card (μ : Type) [CommGroup μ] [Finite μ] (r : ℕ) :
    Nat.card (MonoidAlgebra (ZMod (p ^ r)) μ) = p ^ (r * Nat.card μ) := by
  rw [Nat.card_congr (MonoidAlgebra.coeffEquiv.trans Finsupp.equivFunOnFinite), Nat.card_fun,
    Nat.card_zmod, pow_mul]

theorem exists_cupProduct_primitive (x y : F)
    (hF : ∀ (P : Type) [Group P] [Finite P], IsPGroup p P → ∀ a b : P,
      ∃! f : F →* P, IsLocallyConstant f ∧ f x = a ∧ f y = b)
    (ι : ℤ_[p] →+* K) (hι : Continuous ι) (n : ℕ) (ψ : F →* Kˣ) (hψl : IsLocallyConstant ψ)
    (hψn : ∀ g, ψ g ^ (p ^ n) = 1) :
    ∃ φ a κ : F → K, cupProductPrimitiveData (fun g => (ψ g : K)) φ a κ ∧ Continuous φ ∧ Continuous a ∧
      Continuous κ ∧ φ x = 1 ∧ φ y = 0 ∧ a x = 1 ∧ a y = 0 := by
  classical
  set μ : Subgroup Kˣ := rootsOfUnity (p ^ n) K with hμdef
  haveI : Finite μ := inferInstance
  haveI : Fintype μ := Fintype.ofFinite μ
  have hμp : IsPGroup p μ := fun ζ => ⟨n, Subtype.ext ((mem_rootsOfUnity _ _).mp ζ.2)⟩
  let ψb : F →* μ := ψ.codRestrict μ (fun g => (mem_rootsOfUnity _ _).mpr (hψn g))
  have hψb : ∀ g, ((ψb g : Kˣ) : K) = ψ g := fun g => rfl
  have hψbl : IsLocallyConstant ψb := by
    rw [IsLocallyConstant.iff_eventually_eq]
    intro g
    filter_upwards [hψl.eventually_eq g] with h hh
    exact Subtype.ext hh
  let P : ℕ → Type := fun r => triangularMatrixGroup (MonoidAlgebra (ZMod (p ^ r)) μ) μ (of _ _)
  haveI hfin : ∀ r, Finite (MonoidAlgebra (ZMod (p ^ r)) μ) := fun r => finite_monoidAlgebra_zmod_prime_pow p μ r
  haveI : ∀ r, Finite (P r) := fun r => inferInstanceAs (Finite (triangularMatrixGroup _ _ _))
  have hP : ∀ r, IsPGroup p (P r) := fun r =>
    triangularMatrixGroup.isPGroup p (r * Nat.card μ) (alg_card p μ r) hμp
  let X : ∀ r, P r := fun r => triangularMatrixGroup.mk 1 (ψb x) 0 1
  let Y : ∀ r, P r := fun r => triangularMatrixGroup.mk 0 (ψb y) 0 0
  have hM : ∀ r, ∃! f : F →* P r, IsLocallyConstant f ∧ f x = X r ∧ f y = Y r :=
    fun r => hF (P r) (hP r) (X r) (Y r)
  choose M hMspec hMuniq using hM
  have hof : ∀ {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) (z : μ),
      mapRingHom μ f (of R μ z) = of S μ z := fun f z => by
    rw [of_apply, of_apply, mapRingHom_single, map_one]
  let red : ∀ r, P (r + 1) →* P r := fun r =>
    triangularMatrixGroup.map (mapRingHom μ (ZMod.castHom (pow_dvd_pow p (Nat.le_succ r)) (ZMod (p ^ r))))
      (hof _)
  have hred : ∀ r g, red r (M (r + 1) g) = M r g := by
    intro r g
    have hX : red r (X (r + 1)) = X r :=
      triangularMatrixGroup.ext' (map_one _) rfl (map_zero _) (map_one _)
    have hY : red r (Y (r + 1)) = Y r :=
      triangularMatrixGroup.ext' (map_zero _) rfl (map_zero _) (map_zero _)
    have := hMuniq r ((red r).comp (M (r + 1)))
      ⟨(hMspec (r + 1)).1.comp (red r), by
        rw [MonoidHom.comp_apply, (hMspec (r + 1)).2.1, hX],
       by
        rw [MonoidHom.comp_apply, (hMspec (r + 1)).2.2, hY]⟩
    exact congrArg (fun f : F →* P r => f g) this
  have hz : ∀ r g, (M r g).ez = ψb g := by
    intro r g
    obtain ⟨f, _, hf⟩ := hF μ hμp (ψb x) (ψb y)
    have h1 := hf (triangularMatrixGroup.zHom.comp (M r))
      ⟨(hMspec r).1.comp triangularMatrixGroup.zHom, by rw [MonoidHom.comp_apply, (hMspec r).2.1]; rfl,
        by rw [MonoidHom.comp_apply, (hMspec r).2.2]; rfl⟩
    have h2 := hf ψb ⟨hψbl, rfl, rfl⟩
    exact congrArg (fun f : F →* μ => f g) (h1.trans h2.symm)
  have lim : ∀ (e : ∀ r, P r → MonoidAlgebra (ZMod (p ^ r)) μ),
      (∀ r m, e r (red r m) = mapRingHom μ
        (ZMod.castHom (pow_dvd_pow p (Nat.le_succ r)) (ZMod (p ^ r))) (e (r + 1) m)) →
      ∀ g, ∃ E : MonoidAlgebra ℤ_[p] μ, ∀ r,
        mapRingHom μ (PadicInt.toZModPow r) E = e r (M r g) := by
    intro e he g
    exact exists_lim_alg (fun r => e r (M r g)) (fun r => by rw [← he, hred])
  obtain ⟨A, hA⟩ : ∃ A : F → MonoidAlgebra ℤ_[p] μ, ∀ g r,
      mapRingHom μ (PadicInt.toZModPow r) (A g) = (M r g).ea := by
    choose A hA using lim (fun r m => m.ea) (fun r m => rfl)
    exact ⟨A, fun g r => hA g r⟩
  obtain ⟨B, hB⟩ : ∃ B : F → MonoidAlgebra ℤ_[p] μ, ∀ g r,
      mapRingHom μ (PadicInt.toZModPow r) (B g) = (M r g).eb := by
    choose B hB using lim (fun r m => m.eb) (fun r m => rfl)
    exact ⟨B, fun g r => hB g r⟩
  obtain ⟨D, hD⟩ : ∃ D : F → MonoidAlgebra ℤ_[p] μ, ∀ g r,
      mapRingHom μ (PadicInt.toZModPow r) (D g) = (M r g).ed := by
    choose D hD using lim (fun r m => m.ed) (fun r m => rfl)
    exact ⟨D, fun g r => hD g r⟩
  have iA : ∀ g h, A (g * h) = A g * of ℤ_[p] μ (ψb h) + A h := fun g h =>
    monoidAlgebra_ext_of_toZModPow fun r => by
      rw [map_add, map_mul, hA, hA, hA, hof, map_mul, triangularMatrixGroup.mul_entryA, hz, add_comm]
  have iD : ∀ g h, D (g * h) = D g + of ℤ_[p] μ (ψb g) * D h := fun g h =>
    monoidAlgebra_ext_of_toZModPow fun r => by
      rw [map_add, map_mul, hD, hD, hD, hof, map_mul, triangularMatrixGroup.mul_entryD, hz]
  have iB : ∀ g h, B (g * h) = B g + B h + A g * D h := fun g h =>
    monoidAlgebra_ext_of_toZModPow fun r => by
      rw [map_add, map_add, map_mul, hB, hB, hB, hA, hD, map_mul, triangularMatrixGroup.mul_entryB]
  have vA : A x = 1 ∧ A y = 0 :=
    ⟨monoidAlgebra_ext_of_toZModPow fun r => by rw [hA, (hMspec r).2.1]; exact (map_one _).symm,
      monoidAlgebra_ext_of_toZModPow fun r => by rw [hA, (hMspec r).2.2]; exact (map_zero _).symm⟩
  have vD : D x = 1 ∧ D y = 0 :=
    ⟨monoidAlgebra_ext_of_toZModPow fun r => by rw [hD, (hMspec r).2.1]; exact (map_one _).symm,
      monoidAlgebra_ext_of_toZModPow fun r => by rw [hD, (hMspec r).2.2]; exact (map_zero _).symm⟩
  have cc : ∀ (E : F → MonoidAlgebra ℤ_[p] μ) (e : ∀ r, P r → MonoidAlgebra (ZMod (p ^ r)) μ),
      (∀ g r, mapRingHom μ (PadicInt.toZModPow r) (E g) = e r (M r g)) →
      ∀ ζ, Continuous fun g => (E g).coeff ζ := by
    intro E e hE ζ
    refine cont_of_mod _ fun r => ?_
    have : (fun g => PadicInt.toZModPow r ((E g).coeff ζ)) = fun g => (e r (M r g)).coeff ζ := by
      funext g
      rw [← hE, coeff_mapRingHom]
    rw [this]
    exact (hMspec r).1.comp (fun m => (e r m).coeff ζ)
  let χμ : μ →* K := (Units.coeHom K).comp μ.subtype
  let ev : MonoidAlgebra ℤ_[p] μ →+* K := liftNCRingHom ι χμ (fun _ _ => Commute.all _ _)
  have evof : ∀ z, ev (of ℤ_[p] μ z) = ((z : Kˣ) : K) := fun z => by
    simp [ev, χμ, of_apply, liftNCRingHom_single]
  refine ⟨fun g => ev (D g), fun g => ev (A g), fun g => ev (B g), ⟨?_, ?_, ?_, ?_, ?_⟩,
    continuous_liftNCRingHom_of_continuous_coeff ι hι χμ _ D (cc D (fun r m => m.ed) hD),
    continuous_liftNCRingHom_of_continuous_coeff ι hι χμ _ A (cc A (fun r m => m.ea) hA),
    continuous_liftNCRingHom_of_continuous_coeff ι hι χμ _ B (cc B (fun r m => m.eb) hB), ?_, ?_, ?_, ?_⟩
  · intro g h; simp
  · intro g; exact Units.ne_zero _
  · intro g h; simp only [iD, map_add, map_mul, evof, hψb]
  · intro g h; simp only [iA, map_add, map_mul, evof, hψb]
  · intro g h; simp only [iB, map_add, map_mul]
  · simp only [vD.1, map_one]
  · simp only [vD.2, map_zero]
  · simp only [vA.1, map_one]
  · simp only [vA.2, map_zero]

end

end

end AbsoluteGrothendieck.FreeProPHodgeTateWeights
