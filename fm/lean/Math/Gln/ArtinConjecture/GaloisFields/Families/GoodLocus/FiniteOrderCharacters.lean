import Gln.ArtinConjecture.GaloisFields.Statements.Families.GoodPoints
import Gln.ArtinConjecture.GaloisFields.Families.CoefficientRings.DivisibilityByNorm
set_option autoImplicit false
open NumberField Filter Matrix Topology
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.f7_74
open ArtinGalois.Fam
open DworkFamily.St (Ql AbsGaloisRat Gal)

section gen
variable {G : Type} [CommGroup G] {K : Type} [Field K] [IsAlgClosed K] [CharZero K]

theorem sep [Fintype G] (a : G → K) (h : ∀ ψ : G →* Kˣ, ∑ g, a g * (ψ g : K) = 0) : a = 0 := by
  haveI : NeZero (Monoid.exponent G : K) := ⟨Nat.cast_ne_zero.2 Monoid.exponent_ne_zero_of_finite⟩
  haveI : HasEnoughRootsOfUnity K (Monoid.exponent G) := inferInstance
  have hcard := CommGroup.card_monoidHom_of_hasEnoughRootsOfUnity G K
  haveI : Finite (G →* Kˣ) := Nat.finite_of_card_ne_zero (by rw [hcard]; exact Nat.card_pos.ne')
  haveI : Fintype (G →* Kˣ) := Fintype.ofFinite _
  let v : (G →* Kˣ) → G → K := fun ψ g => (ψ g : K)
  have hli : LinearIndependent K v :=
    (linearIndependent_monoidHom G K).comp (fun ψ : G →* Kˣ => (Units.coeHom K).comp ψ)
      fun ψ₁ ψ₂ h => MonoidHom.ext fun g => Units.ext (DFunLike.congr_fun h g)
  have hspan : Submodule.span K (Set.range v) = ⊤ := hli.span_eq_top_of_card_eq_finrank' (by
    rw [Module.finrank_fintype_fun_eq_card, ← Nat.card_eq_fintype_card, hcard, Nat.card_eq_fintype_card])
  have key : ∀ w : G → K, ∑ g, a g * w g = 0 := fun w => by
    refine Submodule.span_induction (p := fun w _ => ∑ g, a g * w g = 0) ?_ ?_ ?_ ?_ (hspan ▸ Submodule.mem_top :
      w ∈ Submodule.span K (Set.range v))
    · rintro _ ⟨ψ, rfl⟩; exact h ψ
    · simp
    · intro x y _ _ hx hy; simp [mul_add, Finset.sum_add_distrib, hx, hy]
    · intro s x _ hx; simp [mul_left_comm, ← Finset.mul_sum, hx]
  funext g
  simpa [Pi.single_apply] using key (Pi.single g 1)

variable [TopologicalSpace G]

theorem evalLevel_sum {A : Type} [CommRing A] (i : A →+* K) (U : OpenSubgroup G) [Fintype (G ⧸ U.toSubgroup)]
    (ψ : G ⧸ U.toSubgroup →* Kˣ) (h) (z : ArtinSoluble.Iwasawa.Level A U) :
    ArtinSoluble.Iwasawa.evalLevel i (ψ.comp (QuotientGroup.mk' U.toSubgroup)) U h z =
      ∑ q, i (MonoidAlgebra.coeff z q) * (ψ q : K) := by
  induction z using ArtinSoluble.Iwasawa.Level.induction with
  | single g a =>
      rw [ArtinSoluble.Iwasawa.evalLevel_single, Finset.sum_eq_single (g : G ⧸ U.toSubgroup)]
      · simp
      · intro q _ hq; simp [hq, Ne.symm hq]
      · simp
  | add x y hx hy =>
      rw [map_add, hx, hy, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun q _ => by simp [add_mul]

theorem exists_char {A : Type} [CommRing A] (i : A →+* K) (hi : Function.Injective i) (U : OpenSubgroup G)
    [Finite (G ⧸ U.toSubgroup)] {z : ArtinSoluble.Iwasawa.Level A U} (hz : z ≠ 0) :
    ∃ (μ : G →* Kˣ) (h : ∀ g ∈ U, μ g = 1), IsOfFinOrder μ ∧ ArtinSoluble.Iwasawa.evalLevel i μ U h z ≠ 0 := by
  haveI : Fintype (G ⧸ U.toSubgroup) := Fintype.ofFinite _
  by_contra hne
  push Not at hne
  apply hz
  have h0 := sep (fun q => i (MonoidAlgebra.coeff z q)) fun ψ => by
    have h1 : ∀ g ∈ U, ψ.comp (QuotientGroup.mk' U.toSubgroup) g = 1 := fun g hg => by
      show ψ (QuotientGroup.mk g) = 1
      rw [(QuotientGroup.eq_one_iff g).2 hg, map_one]
    rw [← evalLevel_sum i U ψ h1 z]
    refine hne _ h1 (isOfFinOrder_iff_pow_eq_one.2 ⟨Nat.card (G ⧸ U.toSubgroup), Nat.card_pos, ?_⟩)
    refine MonoidHom.ext fun g => ?_
    show ψ (QuotientGroup.mk g) ^ _ = 1
    rw [← map_pow, pow_card_eq_one', map_one]
  ext q
  exact hi (by simpa using congrFun h0 q)

end gen

theorem cont_of_ker {G : Type} [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G] {K : Type} [Field K]
    [TopologicalSpace K] (μ : G →* Kˣ) {s : Set G} (hs : IsOpen s) (h1 : (1 : G) ∈ s) (h : ∀ g ∈ s, μ g = 1) :
    Continuous fun g => (μ g : K) := by
  refine IsLocallyConstant.continuous ((IsLocallyConstant.iff_exists_open _).2 fun x =>
    ⟨(x * ·) '' s, (Homeomorph.mulLeft x).isOpenMap s hs, ⟨1, h1, mul_one x⟩, ?_⟩)
  rintro _ ⟨g, hg, rfl⟩
  rw [map_mul, h g hg, mul_one]

variable {B : Base} {D : Datum B}

theorem exists_arith (n : ℕ) (μ : WeightGroup D →* (Ql B.p)ˣ) (U : OpenSubgroup (WeightGroup D)) (hμ : ∀ g ∈ U, μ g = 1)
    (hfμ : IsOfFinOrder μ) (δ : Dg D →* (Ql B.p)ˣ) (hfδ : IsOfFinOrder δ)
    (hδ : ∀ x : Fin D.r → ℤ_[B.p], δ (Multiplicative.ofAdd ((B.p : ℤ_[B.p]) ^ n • x)) = 1) :
    ∃ χ : Arith D, χ.μ = μ ∧ χ.δ = δ := by
  refine ⟨{
    μ := μ
    δ := δ
    cμ := cont_of_ker μ U.isOpen U.one_mem hμ
    cδ := ?_
    fδ := hfδ
    χ := fun v => μ.comp ((QuotientGroup.mk' _).comp (MonoidHom.mulSingle (fun v : D.P => (v.1.adicCompletionIntegers D.F)ˣ) v))
    fχ := fun v => ?_
    m := fun _ => 0
    m0 := fun _ _ => rfl
    eq := fun v x => ?_ }, rfl, rfl⟩
  · let s : Set (Dg D) := Multiplicative.toAdd ⁻¹' Set.univ.pi fun _ => Metric.closedBall (0 : ℤ_[B.p]) ((B.p : ℝ) ^ (-n : ℤ))
    refine cont_of_ker δ (s := s) ?_ ?_ fun g hg => ?_
    · refine (isOpen_set_pi Set.finite_univ fun _ _ => IsUltrametricDist.isOpen_closedBall _ ?_).preimage continuous_toAdd
      exact (zpow_pos (by exact_mod_cast B.fp.out.pos) _).ne'
    · intro i _
      simp [zpow_nonneg]
    · have hm : ∀ i, ∃ y : ℤ_[B.p], Multiplicative.toAdd g i = (B.p : ℤ_[B.p]) ^ n * y := fun i => by
        have := hg i (Set.mem_univ i)
        rw [mem_closedBall_zero_iff, PadicInt.norm_le_pow_iff_mem_span_pow, Ideal.mem_span_singleton] at this
        exact this
      choose y hy using hm
      rw [← hδ y]
      congr 1
      exact funext hy
  · obtain ⟨k, hk, hk1⟩ := isOfFinOrder_iff_pow_eq_one.1 hfμ
    exact isOfFinOrder_iff_pow_eq_one.2 ⟨k, hk, MonoidHom.ext fun x => DFunLike.congr_fun hk1 _⟩
  · simp [atv]

theorem level_of_evS {c : Coef B} {n : ℕ} (hn : 1 ≤ n) {χ : Arith D} {f : LevelWeightDiamondAlgebra D c n →+* Ql B.p} (hf : EvS χ n f) : χ.Lev n := by
  have hmul : ∀ d e : DiamondGroupModPow D n, χ.δ (diamondRepresentativeLift (d * e)) = χ.δ (diamondRepresentativeLift d) * χ.δ (diamondRepresentativeLift e) := fun d e => Units.ext (by
    rw [Units.val_mul, ← hf.2, ← hf.2, ← hf.2]
    exact (congrArg f (map_mul (MonoidAlgebra.of (WeightIwasawaAlgebra D c) (DiamondGroupModPow D n)) d e)).trans (map_mul f _ _))
  let F : (Fin D.r → ℤ_[B.p]) → Ql B.p := fun x => χ.δ (Multiplicative.ofAdd ((B.p : ℤ_[B.p]) ^ n • x))
  have hF : Continuous F := χ.cδ.comp (continuous_ofAdd.comp (continuous_const_smul _))
  let g : Multiplicative (Fin D.r → ℕ) →* (Ql B.p)ˣ :=
    { toFun := fun m => χ.δ (Multiplicative.ofAdd fun i => (Multiplicative.toAdd m i : ℤ_[B.p]))
      map_one' := by rw [← map_one χ.δ]; exact congrArg _ (funext fun i => Nat.cast_zero)
      map_mul' := fun a b => by rw [← map_mul]; congr 1; exact funext fun i => Nat.cast_add _ _ }
  let l : Multiplicative (Fin D.r → ℕ) →* (Ql B.p)ˣ :=
    { toFun := fun m => χ.δ (diamondRepresentativeLift (n := n) (Multiplicative.ofAdd fun i => (Multiplicative.toAdd m i : ZMod (B.p ^ n))))
      map_one' := by rw [← map_one χ.δ]; congr 1; exact funext fun i => show ((((0 : ℕ) : ZMod (B.p ^ n)).val : ℕ) : ℤ_[B.p]) = 0 by simp
      map_mul' := fun a b => by
        rw [← hmul]; congr 2
        exact funext fun i => Nat.cast_add _ _ }
  have hn0 : NeZero (B.p ^ n) := ⟨pow_ne_zero _ B.fp.out.ne_zero⟩
  have hgl : g = l := by
    have h1 : ∀ i, g (Multiplicative.ofAdd (Pi.single i 1)) = l (Multiplicative.ofAdd (Pi.single i 1)) := fun i => by
      show χ.δ _ = χ.δ _
      congr 1
      refine funext fun j => ?_
      show ((Pi.single i 1 : Fin D.r → ℕ) j : ℤ_[B.p]) = ((((Pi.single i 1 : Fin D.r → ℕ) j : ZMod (B.p ^ n)).val : ℕ) : ℤ_[B.p])
      by_cases hj : j = i
      · subst hj
        have : Fact (1 < B.p ^ n) := ⟨Nat.one_lt_pow (by omega) B.fp.out.one_lt⟩
        simp [ZMod.val_one]
      · simp [hj]
    refine MonoidHom.ext fun m => ?_
    have hm : m = ∏ i, Multiplicative.ofAdd (Pi.single i 1) ^ (Multiplicative.toAdd m i) := by
      apply Multiplicative.toAdd.injective
      rw [toAdd_prod]
      funext j
      simp [Finset.sum_apply, Pi.single_apply]
    rw [hm, map_prod, map_prod]
    exact Finset.prod_congr rfl fun i _ => by rw [map_pow, map_pow, h1]
  refine fun x => Units.ext ?_
  show F x = 1
  refine congrFun ((DenseRange.piMap fun _ : Fin D.r => PadicInt.denseRange_natCast).equalizer hF continuous_const
    (funext fun m => ?_)) x
  have hm : g (Multiplicative.ofAdd (B.p ^ n • m)) = 1 := by
    rw [hgl]
    show χ.δ (diamondRepresentativeLift _) = 1
    rw [← map_one χ.δ]
    congr 1
    refine funext fun i => ?_
    show ((((B.p ^ n • m) i : ℕ) : ZMod (B.p ^ n)).val : ℤ_[B.p]) = 0
    simp
  show (χ.δ _ : Ql B.p) = _
  rw [← Units.val_one, ← hm]
  exact congrArg (fun z : Fin D.r → ℤ_[B.p] => (χ.δ (Multiplicative.ofAdd z) : Ql B.p)) (funext fun i => by simp)

end ArtinGaloisProofs.f7_74
end
