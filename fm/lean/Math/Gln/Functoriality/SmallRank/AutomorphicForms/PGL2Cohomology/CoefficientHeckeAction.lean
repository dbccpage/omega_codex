import Gln.Functoriality.SmallRank.AutomorphicForms.PGL2Cohomology.IwahoriCharacter
import Gln.Functoriality.SmallRank.AutomorphicForms.PGL2Cohomology.SystemExistence
import Gln.Functoriality.SmallRank.HomologicalAlgebra.DerivedPatching.InjectiveModulesPID
open scoped Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing MvPolynomial
open ArithmeticGroupCohomology (Level PGa localToAdelicPGL localToAdelicGL localComponentGL prodSubgroupPGL prodGL)
noncomputable section
namespace DerivedPatching.UOperatorInvertibility
section lev
variable {S 𝒢 H T : Type} [CommRing S] [Group 𝒢] [Group H] [CommRing T] [Algebra S T] (N : Type) [AddCommGroup N]
  [Module S N]
def RightInvariantFunctions₆ (Z : Set 𝒢) : Submodule S (𝒢 → N) where
  carrier := {f | ∀ u ∈ Z, ∀ g, f (g * u) = f g}
  add_mem' ha hb u hu g := by simp [ha u hu g, hb u hu g]
  zero_mem' _ _ _ := rfl
  smul_mem' c f hf u hu g := by simp [hf u hu g]
def rW (j : H →* 𝒢) (Z : Set 𝒢) (hZ : ∀ u ∈ Z, ∀ y, Commute u (j y)) : Representation S H (RightInvariantFunctions₆ (S := S) N Z) where
  toFun h :=
    { toFun := fun f => ⟨fun g => f.1 (g * j h), fun u hu g => by
        show f.1 (g * u * j h) = f.1 (g * j h)
        rw [mul_assoc, (hZ u hu h).eq, ← mul_assoc]; exact f.2 u hu _⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  map_one' := LinearMap.ext fun f => Subtype.ext (_root_.funext fun g => by simp)
  map_mul' x y := LinearMap.ext fun f => Subtype.ext (_root_.funext fun g => by
    show f.1 _ = f.1 _
    simp [mul_assoc])
variable {N}
theorem rW_val (j : H →* 𝒢) (Z : Set 𝒢) (hZ) (h : H) (f : RightInvariantFunctions₆ (S := S) N Z) (g : 𝒢) :
    (rW N j Z hZ h f).1 g = f.1 (g * j h) := rfl
theorem act_bij {L : Level S 𝒢} (a : L.Act T) (j : H →* 𝒢) {J P : Subgroup H} {s ω : H} (t : T)
    (h : BruhatData J P s ω) (hχ : ∀ k, L.χ k = 1) (hJ : ∀ y ∈ J, j y ∈ L.K)
    (hd : ∀ u : L.K, ∃ g : J, ∃ u' : L.K, (u : 𝒢) = j g * u' ∧ ∀ y, Commute (u' : 𝒢) (j y))
    [Fintype (J ⧸ ConjugateIntersectionSubgroup₂ J s ω)] (r : S) (hr : r * ((Fintype.card (J ⧸ ConjugateIntersectionSubgroup₂ J s ω) : ℕ) : S) = 1)
    (ht : a.op t - DerivedPatching.IwahoriCharacterSystem.doubleCosetOperator j J 1 (s * ω) ∈ L.ideal) :
    Function.Bijective fun f : ArithmeticGroupCohomology.Fn a N => t • f := by
  let Z : Set 𝒢 := {u | u ∈ L.K ∧ ∀ y, Commute u (j y)}
  have hZ : ∀ u ∈ Z, ∀ y, Commute u (j y) := fun u hu => hu.2
  let ρ := rW (S := S) N j Z hZ
  have hsub : ∀ {f : 𝒢 → N}, f ∈ L.sub N ↔ ∀ k ∈ L.K, ∀ g, f (g * k) = f g := fun {f} =>
    ⟨fun hf k hk g => by
      have : f (g * k) = (L.χ ⟨k, hk⟩).val • f g := hf ⟨k, hk⟩ g
      simpa [hχ] using this, fun hf k g => by
      show f (g * k) = (L.χ k).val • f g
      simp [hχ, hf k k.2 g]⟩
  have hin : ∀ f : ArithmeticGroupCohomology.Fn a N, ∃ m : RightInvariantFunctions₆ (S := S) N Z, m.1 = f.val ∧ IsFixedBySubgroup₄ ρ J m := fun f =>
    ⟨⟨f.val, fun u hu g => hsub.1 f.2 u hu.1 g⟩, rfl, fun u hu => Subtype.ext (_root_.funext fun g =>
      hsub.1 f.2 _ (hJ u hu) g)⟩
  have hout : ∀ m : RightInvariantFunctions₆ (S := S) N Z, IsFixedBySubgroup₄ ρ J m → m.1 ∈ L.sub N := fun m hm => hsub.2 fun k hk g => by
    obtain ⟨g0, u', e, hc⟩ := hd ⟨k, hk⟩
    have e' : k = j g0 * u' := e
    rw [e', ← mul_assoc, m.2 _ ⟨u'.2, hc⟩]
    exact congrFun (congrArg Subtype.val (hm g0 g0.2)) g
  have hU : ∀ (f : ArithmeticGroupCohomology.Fn a N) (m : RightInvariantFunctions₆ (S := S) N Z), m.1 = f.val → (IwahoriDoubleCosetOperator₂ ρ J s ω m).1 = (t • f).val := by
    intro f m hm
    funext g
    have e1 : (t • f).val = ArithmeticGroupCohomology.transl N (DerivedPatching.IwahoriCharacterSystem.doubleCosetOperator j J 1 (s * ω)) f.val := ArithmeticGroupCohomology.Level.Act.congr N ht f.2
    rw [e1, DerivedPatching.IwahoriCharacterSystem.doubleCosetOperator_eq_sum₃, map_sum, LinearMap.sum_apply, Finset.sum_apply, IwahoriDoubleCosetOperator₂, AddSubmonoidClass.coe_finsetSum,
      Finset.sum_apply]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [DerivedPatching.IwahoriCharacterSystem.doubleCosetTerm, ArithmeticGroupCohomology.transl_single, ← hm]
    simp [ρ, rW_val, mul_assoc]
  obtain ⟨hi, hs⟩ := iwahoriDoubleCosetOperator_bijective_on_fixed (ρ := ρ) h r hr
  refine ⟨fun f f' e => ?_, fun f => ?_⟩
  · obtain ⟨m, hm, hm'⟩ := hin f
    obtain ⟨n, hn, hn'⟩ := hin f'
    have := hi m n hm' hn' (Subtype.ext (by rw [hU f m hm, hU f' n hn]; exact congrArg ArithmeticGroupCohomology.Fn.val e))
    exact Subtype.ext ((hm.symm.trans (congrArg Subtype.val this)).trans hn)
  · obtain ⟨m, hm, hm'⟩ := hin f
    obtain ⟨n, hn, hn'⟩ := hs m hm'
    refine ⟨⟨n.1, hout n hn⟩, Subtype.ext ?_⟩
    show (t • _ : ArithmeticGroupCohomology.Fn a N).val = f.val
    rw [← hm, ← hn']
    exact (hU ⟨n.1, hout n hn⟩ n rfl).symm
end lev
section sys
variable {F : Type} [Field F] [NumberField F] {S : Type} [CommRing S]
theorem tame_one (w : AdelicSymplecticBasics.Pl F) : TameTaylorWilesSystems.IsTameChar w (fun _ => (1 : S)) := ⟨rfl, fun _ _ _ _ => by simp, fun _ _ => rfl⟩
theorem psi_one (w : AdelicSymplecticBasics.Pl F) : DerivedPatching.psi w (fun _ => (1 : S)) = 1 := funext fun g => by
  rw [DerivedPatching.IwahoriCharacterSystem.psi_eq]; simp
theorem chi_one {D : Finset (AdelicSymplecticBasics.Pl F)} {I : Set (AdelicSymplecticBasics.Pl F)} {ϖ} (Y : DerivedPatching.PGL2IwahoriSystem S D 1 I ϖ) (k : Y.L.K) :
    Y.L.χ k = 1 := by
  obtain ⟨u, hu⟩ := k
  have hu' := hu
  rw [Y.hK] at hu'
  obtain ⟨g, hg, rfl⟩ := hu'
  refine Units.ext ((Y.hχ g hg hu).trans (Finset.prod_eq_one fun w _ => ?_))
  exact congrFun (psi_one w) _
end sys
end DerivedPatching.UOperatorInvertibility
open DerivedPatching.UOperatorInvertibility DerivedPatching.IwahoriCharacterSystem in
theorem DerivedPatching.B.uOperator_invertible : DerivedPatching.B.UOperatorInvertible := by
  intro F _ _ S _ D I ϖ Y N _ _ v j hU hD hq
  have hJw : DerivedPatching.IwahoriLevelOn D v.1 = TameTaylorWilesSystems.IwahoriSubgroup₃ v.1 2 := iwahoriLevelOn_of_mem hD
  have hc : ∀ w ∈ D, TameTaylorWilesSystems.IsTameChar w ((1 : ∀ w : AdelicSymplecticBasics.Pl F, TameTaylorWilesSystems.Fv w → S) w) := fun w _ => tame_one w
  have hb : BruhatData (DerivedPatching.IwahoriLevelOn D v.1) (TameTaylorWilesSystems.Kx v.1 2) swapMatrix₄ (om (ϖ v.1)) := hJw ▸ bn (hU v.1)
  have hfin : Finite (DerivedPatching.IwahoriLevelOn D v.1 ⧸ ConjugateIntersectionSubgroup₂ (DerivedPatching.IwahoriLevelOn D v.1) swapMatrix₄ (om (ϖ v.1))) :=
    hJw ▸ (TameTaylorWilesSystems.finIdx F v.1 2 (fun i => i.val) (fun i => i.val) (swapMatrix₄ * om (ϖ v.1))).1
  let := Fintype.ofFinite (DerivedPatching.IwahoriLevelOn D v.1 ⧸ ConjugateIntersectionSubgroup₂ (DerivedPatching.IwahoriLevelOn D v.1) swapMatrix₄ (om (ϖ v.1)))
  have hcard : Nat.card (DerivedPatching.IwahoriLevelOn D v.1 ⧸ ConjugateIntersectionSubgroup₂ (DerivedPatching.IwahoriLevelOn D v.1) swapMatrix₄ (om (ϖ v.1))) = Ideal.absNorm v.1.asIdeal :=
    hJw ▸ card_iwahori_double_coset_eq_absNorm (hU v.1)
  obtain ⟨r, hr⟩ := hq.exists_left_inv
  have hr' : r * ((Fintype.card (DerivedPatching.IwahoriLevelOn D v.1 ⧸ ConjugateIntersectionSubgroup₂ (DerivedPatching.IwahoriLevelOn D v.1) swapMatrix₄ (om (ϖ v.1))) : ℕ) : S) = 1 := by
    rw [← Nat.card_eq_fintype_card, hcard]; exact hr
  have ht : Y.a.op (X v) - doubleCosetOperator (localToAdelicPGL v.1) (DerivedPatching.IwahoriLevelOn D v.1) 1 (swapMatrix₄ * om (ϖ v.1)) ∈ Y.L.ideal := by
    have := Y.hop v
    rw [if_pos hD, diagonalPowerOnSet_eq_swap_mul] at this
    have e : DerivedPatching.psi v.1 ((1 : ∀ w : AdelicSymplecticBasics.Pl F, TameTaylorWilesSystems.Fv w → S) v.1) = 1 := psi_one v.1
    rw [e] at this
    exact this
  refine coh_bij (ArithmeticGroupCohomology.coef Y.a N (ArithmeticGroupCohomology.rationalToAdelicPGL F)) (X v) (act_bij Y.a (localToAdelicPGL v.1) (X v) hb (chi_one Y) ?_ ?_ r hr' ht) j
  · intro y hy
    rw [Y.hK]
    exact ⟨localToAdelicGL v.1 y, loc_mem (J := DerivedPatching.IwahoriLevelOn D) hy, rfl⟩
  · intro u
    obtain ⟨g, u', e, hcm⟩ := iwahoriLevel_local_decomposition hc v.1 ⟨u.1, show u.1 ∈ prodSubgroupPGL (DerivedPatching.IwahoriLevelOn D) from Y.hK ▸ u.2⟩
    exact ⟨g, ⟨u'.1, by rw [Y.hK]; exact u'.2⟩, e, hcm⟩
theorem DerivedPatching.B.congruent_characters_same_cohomology (hB : DerivedPatching.B.BCh) (hS : DerivedPatching.PGLTwoSystemExists) : DerivedPatching.B.CongruentCharacterCohomology := by
  intro F _ _ S _ D c c' I ϖ Y Y' 𝔟 j hc hc' hcc
  let d : ∀ w : AdelicSymplecticBasics.Pl F, TameTaylorWilesSystems.Fv w → S ⧸ 𝔟 := fun w y => Ideal.Quotient.mk 𝔟 (c w y)
  have hd : DerivedPatching.Tm D d ϖ := ⟨fun w hw => ⟨by simp [d, (hc.1 w hw).1], fun x y hx hy => by
    simp [d, (hc.1 w hw).2.1 x y hx hy], fun x hx => by simp [d, (hc.1 w hw).2.2 x hx]⟩, hc.2⟩
  obtain ⟨Y''⟩ := hS F (S ⧸ 𝔟) D d I ϖ hd
  have hu : ∀ (s : S) (x : S ⧸ 𝔟), AddEquiv.refl (S ⧸ 𝔟) (s • x) = Ideal.Quotient.mk 𝔟 s • AddEquiv.refl (S ⧸ 𝔟) x :=
    fun s x => by simp [Algebra.smul_def]
  obtain ⟨e, he⟩ := hB F S (S ⧸ 𝔟) (Ideal.Quotient.mk 𝔟) D c d I I subset_rfl ϖ Y Y'' (S ⧸ 𝔟) (S ⧸ 𝔟)
    (AddEquiv.refl _) j hc hd (fun _ _ _ _ => rfl) hu
  obtain ⟨e', he'⟩ := hB F S (S ⧸ 𝔟) (Ideal.Quotient.mk 𝔟) D c' d I I subset_rfl ϖ Y' Y'' (S ⧸ 𝔟) (S ⧸ 𝔟)
    (AddEquiv.refl _) j hc' hd (fun w hw y hy => (Ideal.Quotient.eq.2 (hcc w hw y hy)).symm) hu
  refine ⟨{ (e.trans e'.symm) with map_smul' := fun f x => ?_ }⟩
  apply e'.injective
  simp [he, he']
