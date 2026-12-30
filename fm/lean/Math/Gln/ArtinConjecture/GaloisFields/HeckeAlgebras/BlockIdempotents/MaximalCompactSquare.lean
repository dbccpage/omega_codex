import Gln.ArtinConjecture.GaloisFields.HeckeAlgebras.BlockIdempotents.MaximalCompactElement
import Gln.ArtinConjecture.GaloisFields.Families.HeckeActionOnComplexes.UnitHomotopyModIdeal
set_option autoImplicit false
set_option maxHeartbeats 800000
open CategoryTheory HomologicalComplex ArtinGalois.Fam ArtinGaloisProofs.CochainHomotopyLifting
open DworkFamily.St (Ql)
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.BernsteinMaximalCompactElement
variable {B : Base} {D : Datum B} {c : Coef B} {W0 : BasicWeightData D} {w0 : RamanujanSelberg.Pl D.K} (hw0 : D.LiesAbovePlaceSet₂ (↑D.S0 \ D.P) w0)

def idx : ℕ := Nat.card (KwG w0 hw0 ⧸ (ArtinGaloisProofs.LocalLevelHeckeOperator.TameLocalLevelSubgroup D).subgroupOf (KwG w0 hw0))

theorem idx_ne : idx hw0 ≠ 0 := by
  have := quot_finite hw0
  exact Nat.card_pos.ne'

theorem exists_reps {u : c.O} (hu : u ≠ 0) : ∃ Rs : Finset (FiniteAdelicGL₁₁ D), Rs.card = idx hw0 ∧
    ArtinGaloisProofs.LocalLevelHeckeOperator.Valid D (hK (W0 := W0) hw0 u) Rs := by
  have := quot_finite hw0
  have := Fintype.ofFinite (KwG w0 hw0 ⧸ (ArtinGaloisProofs.LocalLevelHeckeOperator.TameLocalLevelSubgroup D).subgroupOf (KwG w0 hw0))
  let o := fun q : KwG w0 hw0 ⧸ (ArtinGaloisProofs.LocalLevelHeckeOperator.TameLocalLevelSubgroup D).subgroupOf (KwG w0 hw0) => (q.out : FiniteAdelicGL₁₁ D)
  refine ⟨Finset.univ.image o, ?_, fun x hx => ?_, fun y hy => ?_⟩
  · rw [Finset.card_image_of_injective _ (fun q q' h => by rw [← q.out_eq, ← q'.out_eq, Subtype.ext (show o q = o q' from h)]),
      Finset.card_univ]
    exact Nat.card_eq_fintype_card.symm
  · obtain ⟨q, -, rfl⟩ := Finset.mem_image.1 hx
    exact (hK_support hw0 hu _).2 q.out.2
  · have hyK := (hK_support hw0 hu _).1 hy
    let qy : KwG w0 hw0 ⧸ (ArtinGaloisProofs.LocalLevelHeckeOperator.TameLocalLevelSubgroup D).subgroupOf (KwG w0 hw0) := QuotientGroup.mk ⟨y, hyK⟩
    refine ⟨o qy, ⟨Finset.mem_image_of_mem _ (Finset.mem_univ _),
      Subgroup.mem_subgroupOf.1 (QuotientGroup.eq.1 (QuotientGroup.out_eq' qy))⟩, ?_⟩
    rintro z ⟨hz, hzy⟩
    obtain ⟨q, -, rfl⟩ := Finset.mem_image.1 hz
    have e : (QuotientGroup.mk q.out : KwG w0 hw0 ⧸ (ArtinGaloisProofs.LocalLevelHeckeOperator.TameLocalLevelSubgroup D).subgroupOf (KwG w0 hw0)) = QuotientGroup.mk ⟨y, hyK⟩ :=
      QuotientGroup.eq.2 (Subgroup.mem_subgroupOf.2 hzy)
    rw [QuotientGroup.out_eq'] at e
    rw [e]

theorem scAct_smul {A : Type} [CommRing A] [Algebra c.O A] (u : c.O) {a : PadicGeneralLinearProduct D}
    (ha : ∀ y ∈ DescendedBasicLattice c W0, WeylModulePadicRepresentation (WFb W0) a y ∈ DescendedBasicLattice c W0) (m : TensorProduct c.O A (DescendedBasicLattice c W0)) :
    scAct D (DescendedBasicLattice c W0) A (u : Ql B.p) a m =
      algebraMap c.O A u • LinearMap.baseChange A (((WeylModulePadicRepresentation (WFb W0) a).restrictScalars c.O).restrict ha) m := by
  have h : ∀ x ∈ DescendedBasicLattice c W0, ((u : Ql B.p) • WeylModulePadicRepresentation (WFb W0) a) x ∈ DescendedBasicLattice c W0 := fun x hx =>
    Submodule.smul_mem (DescendedBasicLattice c W0) u (ha x hx)
  unfold scAct
  rw [dif_pos h]
  have e : (((u : Ql B.p) • WeylModulePadicRepresentation (WFb W0) a).restrictScalars c.O).restrict h =
      u • ((WeylModulePadicRepresentation (WFb W0) a).restrictScalars c.O).restrict ha := LinearMap.ext fun x => Subtype.ext rfl
  rw [e, LinearMap.baseChange_smul, LinearMap.smul_apply, algebraMap_smul]

theorem heckeOp_sq {n : ℕ} {𝔞 : Ideal (LevelWeightDiamondAlgebra D c n)} {cc k : ℕ} {u : c.O} (hu : u ≠ 0)
    (hk : (idx hw0 : c.O) * u = (B.p : c.O) ^ k)
    (ψ : FuR D (LevelSubgroup D n cc) (coefficientModuleRep D c W0 n 𝔞 cc) ⟶ FuR D (LevelSubgroup D n cc) (coefficientModuleRep D c W0 n 𝔞 cc))
    (hψ : IsHeckeAlgebraOperator D c W0 n 𝔞 cc (hK hw0 u) ψ) : ψ ≫ ψ = (B.p ^ k : ℕ) • ψ := by
  obtain ⟨Rs, hcard, hRs⟩ := exists_reps (W0 := W0) hw0 hu
  have hval : ∀ x ∈ Rs, x ∈ KwG w0 hw0 := fun x hx => (hK_support hw0 hu x).1 (hRs.1 x hx)
  have hh : ∀ x ∈ KwG w0 hw0, (hK (W0 := W0) hw0 u).h x = u := fun x hx => if_pos hx
  refine Rep.hom_ext (Representation.IntertwiningMap.ext (LinearMap.ext fun f => Subtype.ext (funext fun g => ?_)))
  let uA : LevelWeightDiamondAlgebra D c n ⧸ 𝔞 := algebraMap c.O (LevelWeightDiamondAlgebra D c n ⧸ 𝔞) u
  have key : ∀ x ∈ Rs, scAct D (DescendedBasicLattice c W0) (LevelWeightDiamondAlgebra D c n ⧸ 𝔞) (((hK (W0 := W0) hw0 u).h x : c.O) : Ql B.p) (pPart D x)
      ((Rep.fn D ψ f).1 (g * x)) = uA • (Rep.fn D ψ f).1 g := by
    intro x hx
    have hxK := hval x hx
    have hxv : ArtinGaloisProofs.LocalLevelHeckeOperator.Valid D (hK (W0 := W0) hw0 u) (Rs.image (x * ·)) := by
      refine ⟨fun z hz => ?_, fun y hy => ?_⟩
      · obtain ⟨r, hr, rfl⟩ := Finset.mem_image.1 hz
        exact (hK_support hw0 hu _).2 ((KwG w0 hw0).mul_mem hxK (hval r hr))
      · obtain ⟨r, ⟨hr, hr'⟩, huniq⟩ := hRs.2 (x⁻¹ * y) ((hK_support hw0 hu _).2
          ((KwG w0 hw0).mul_mem ((KwG w0 hw0).inv_mem hxK) ((hK_support hw0 hu _).1 hy)))
        refine ⟨x * r, ⟨Finset.mem_image_of_mem _ hr, by rwa [mul_inv_rev, mul_assoc]⟩, ?_⟩
        rintro z ⟨hz, hzy⟩
        obtain ⟨r', hr2, rfl⟩ := Finset.mem_image.1 hz
        rw [huniq r' ⟨hr2, by rwa [mul_inv_rev, mul_assoc] at hzy⟩]
    rw [hψ Rs hRs.1 hRs.2 f (g * x), hψ _ hxv.1 hxv.2 f g, map_sum, Finset.smul_sum,
      Finset.sum_image (fun a _ b _ h => mul_left_cancel h)]
    refine Finset.sum_congr rfl fun y hy => ?_
    have hyK := hval y hy
    rw [hh x hxK, hh y hyK, hh _ ((KwG w0 hw0).mul_mem hxK hyK), scAct_smul u (VRep_mem_descendedBasicLattice_of_mem_KwG hw0 hyK), map_smul,
      ArtinGaloisProofs.LocalLevelHeckeOperator.scaledAction_baseChange_apply D (DescendedBasicLattice c W0) _ _ _ _ (fun z hz => Submodule.smul_mem (DescendedBasicLattice c W0) u (VRep_mem_descendedBasicLattice_of_mem_KwG hw0 hxK z hz))
        (VRep_mem_descendedBasicLattice_of_mem_KwG hw0 hyK), ← ArtinGaloisProofs.LocalLevelHeckeOperator.pPart_mul, mul_assoc]
  show (Rep.fn D ψ (Rep.fn D ψ f)).1 g = (B.p ^ k : ℕ) • (Rep.fn D ψ f).1 g
  rw [hψ Rs hRs.1 hRs.2 (Rep.fn D ψ f) g, Finset.sum_congr rfl key, Finset.sum_const, hcard,
    ← Nat.cast_smul_eq_nsmul (LevelWeightDiamondAlgebra D c n ⧸ 𝔞), ← Nat.cast_smul_eq_nsmul (LevelWeightDiamondAlgebra D c n ⧸ 𝔞), smul_smul]
  congr 1
  simp only [uA]
  rw [← map_natCast (algebraMap c.O (LevelWeightDiamondAlgebra D c n ⧸ 𝔞)) (idx hw0), ← map_mul, hk, map_pow, map_natCast, Nat.cast_pow]

theorem level2 (hI : LiftIn) (C : Cx D c (RamifiedHeckeFunction D c W0)) (hD : D.Neat) (hC : C.Spec2 W0) {k : ℕ} {u : c.O} (hu : u ≠ 0)
    (hk : (idx hw0 : c.O) * u = (B.p : c.O) ^ k) (n : ℕ) (𝔞 : Ideal (LevelWeightDiamondAlgebra D c n)) (ha : IsOpenLevelIdeal n 𝔞) :
    Hq (opB C n 𝔞 (Sum.inr (Sum.inr (Sum.inl (hK hw0 u)))) ≫ opB C n 𝔞 (Sum.inr (Sum.inr (Sum.inl (hK hw0 u)))))
      (((B.p : LevelWeightDiamondAlgebra D c n ⧸ 𝔞) ^ k) • opB C n 𝔞 (Sum.inr (Sum.inr (Sum.inl (hK hw0 u))))) := by
  obtain ⟨hops, hG, -, hOF⟩ := hI
  obtain ⟨hid, hfin⟩ := hOF B D c n 𝔞 ha
  have hfinH := finite_Cc hops descendedLatticeFreeSpanningAllBases_holds D c W0 hD n 𝔞 hfin
  obtain ⟨-, -, h7, h8T, h8U, h8H, h8R, h8G, h9, -, h11, -⟩ := hops
  obtain ⟨c7, hc7⟩ := h7 B D c W0 n 𝔞 hid
  obtain ⟨c8, hc8⟩ := h8G B D c W0 n 𝔞 hid
  obtain ⟨πU, hπ, hs⟩ := hC
  obtain ⟨c0, hc0⟩ := hs n 𝔞 ha
  obtain ⟨cc, k1, k8, k7, k0⟩ : ∃ cc, 1 ≤ cc ∧ c8 ≤ cc ∧ c7 ≤ cc ∧ c0 ≤ cc :=
    ⟨1 + c8 + c7 + c0, by omega, by omega, by omega, by omega⟩
  have hop : OpHyp D c W0 n 𝔞 cc := ⟨hid, k1, hc7 cc k7⟩
  let U := LevelSubgroup D n cc
  let ρ := coefficientModuleRep D c W0 n 𝔞 cc
  choose ψT hψT using fun (w : PlaceOutsideLevel D n) (i : Fin D.N) =>
    (h8T B D c W0 n 𝔞 cc hop w.1 w.2).1 (i.val + 1) (by omega) (by omega)
  choose ψI hψI using fun w : PlaceOutsideLevel D n => (h8T B D c W0 n 𝔞 cc hop w.1 w.2).2
  choose ψH hψH using h8H B D c W0 n 𝔞 cc hop
  choose ψU hψU using fun w : {w : RamanujanSelberg.Pl D.K // D.LiesAbovePlaceSet₂ D.P w} => h8U B D c W0 n 𝔞 cc hop w.1 w.2 _ (hπ w)
  have eP : ∀ (w : {w : RamanujanSelberg.Pl D.K // D.LiesAbovePlaceSet₂ (D.AuxiliaryPlaceSet₂ n) w}) (i : ℕ), ∃ ψ, i ≤ B.b + 1 →
      IsPositiveDiagonalOperator D U ρ w.1 i (positiveMonoidAction D c W0 n 𝔞) ψ := fun w i =>
    if h : i ≤ B.b + 1 then ((h8R B D c W0 n 𝔞 cc hop w.1 w.2).1 i h).imp fun ψ hψ _ => hψ else ⟨0, fun h' => absurd h' h⟩
  choose ψP hψP using eP
  have eM : ∀ (w : {w : RamanujanSelberg.Pl D.K // D.LiesAbovePlaceSet₂ (D.AuxiliaryPlaceSet₂ n) w}) (i : ℕ), ∃ ψ, i ≤ B.b →
      IsShiftedNegativeDiagonalOperator D U ρ w.1 i (positiveMonoidAction D c W0 n 𝔞) ψ := fun w i =>
    if h : i ≤ B.b then ((h8R B D c W0 n 𝔞 cc hop w.1 w.2).2.1 i h).imp fun ψ hψ _ => hψ else ⟨0, fun h' => absurd h' h⟩
  choose ψM hψM using eM
  have eG : ∀ (γ : DworkFamily.St.AbsGaloisRat) (hγ' : GalK D γ⁻¹), ∃ ψ, ∀ hγ : GalK D γ, IsGalOpI D c W0 n 𝔞 cc γ hγ hγ' ψ := fun γ hγ' =>
    if h : GalK D γ then (hc8 cc k8 hop γ h hγ' (hG B D n cc γ h k1)).imp fun ψ hψ _ => hψ
    else ⟨0, fun h' => absurd h' h⟩
  choose ψG hψG using eG
  obtain ⟨f, hf, hfω⟩ := hc0 cc k0 ψT ψI ψH ψU ψP ψM ψG hψT hψI hψH hψU hψP hψM fun γ hγ hγ' => hψG γ hγ' hγ
  have q := fun ω => Hq.of_homotopy (hfω ω).some
  let S : (LevelCochainComplex₃ D U ρ ⟶ LevelCochainComplex₃ D U ρ) → Prop := fun e => Lifts f e
  have hSU : ∀ w, S (cochainMapOfHom D (ψU w)) := fun w => ⟨_, q (Sum.inr (Sum.inr (Sum.inr (Sum.inl w))))⟩
  have hSP : ∀ w i, i < B.b + 2 → S (cochainMapOfHom D (ψP w i)) := fun w i hi =>
    ⟨_, q (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (w, ⟨i, hi⟩))))))⟩
  have hSM : ∀ w i, i < B.b + 1 → S (cochainMapOfHom D (ψM w i)) := fun w i hi =>
    ⟨_, q (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (w, ⟨i, hi⟩)))))))⟩
  have hc : ∀ a b : FuR D U ρ ⟶ FuR D U ρ, cochainMapOfHom D (a ≫ b) = cochainMapOfHom D a ≫ cochainMapOfHom D b := fun a b => Functor.map_comp _ a b
  have oc : ∀ ψ ψ' : FuR D U ρ ⟶ FuR D U ρ, ψ ≫ ψ' = ψ' ≫ ψ → ∀ i, Commute (hm (cochainMapOfHom D ψ) i) (hm (cochainMapOfHom D ψ') i) := by
    intro ψ ψ' h i
    have := congrArg (fun x => hm (cochainMapOfHom D x) i) h
    simp only [hc, cohomologyEnd_comp₂] at this
    exact this.symm
  let Bs : (LevelCochainComplex₃ D U ρ ⟶ LevelCochainComplex₃ D U ρ) → Prop := fun e => (∃ w, e = cochainMapOfHom D (ψU w)) ∨
    ∃ (w : {w : RamanujanSelberg.Pl D.K // D.LiesAbovePlaceSet₂ (D.AuxiliaryPlaceSet₂ n) w}) (ψ : _), e = cochainMapOfHom D ψ ∧ IsPositiveOperatorAt D c W0 n 𝔞 cc w.1 ψ
  have atU : ∀ w, IsLocalOperatorOnDomain D c W0 n 𝔞 cc w.1 (ψU w) := fun w => Or.inr (Or.inl ⟨w.2, _, hψU w⟩)
  have atR : ∀ (w : {w : RamanujanSelberg.Pl D.K // D.LiesAbovePlaceSet₂ (D.AuxiliaryPlaceSet₂ n) w}) ψ, IsPositiveOperatorAt D c W0 n 𝔞 cc w.1 ψ → IsLocalOperatorOnDomain D c W0 n 𝔞 cc w.1 ψ :=
    fun w ψ h => Or.inr (Or.inr ⟨w.2, h⟩)
  have o9 : ∀ (w w' : RamanujanSelberg.Pl D.K) ψ ψ', IsLocalOperatorOnDomain D c W0 n 𝔞 cc w ψ → IsLocalOperatorOnDomain D c W0 n 𝔞 cc w' ψ' → w' ≠ w →
      ψ ≫ ψ' = ψ' ≫ ψ := fun w w' ψ ψ' hw hw' hne => h9 B D c W0 n 𝔞 cc ψ ψ' w hop hw (Or.inl ⟨w', hne, hw'⟩)
  have hBB : ∀ a b, Bs a → Bs b → ∀ i, Commute (hm a i) (hm b i) := by
    rintro a b (⟨w, rfl⟩ | ⟨w, ψ, rfl, hw⟩) (⟨w', rfl⟩ | ⟨w', ψ', rfl, hw'⟩) i
    · by_cases h : w' = w
      · subst h; exact Commute.refl _
      · exact oc _ _ (o9 _ _ _ _ (atU w) (atU w') fun e => h (Subtype.ext e)) i
    · exact oc _ _ (o9 _ _ _ _ (atU w) (atR w' ψ' hw') fun e => not_mem_both_place_sets D n w.1 w.2 (e ▸ w'.2)) i
    · exact oc _ _ (o9 _ _ _ _ (atR w ψ hw) (atU w') fun e => not_mem_both_place_sets D n w'.1 w'.2 (e ▸ w.2)) i
    · by_cases h : w' = w
      · subst h; exact oc _ _ (h11 B D c W0 n 𝔞 cc ψ ψ' w'.1 hop w'.2 hw hw') i
      · exact oc _ _ (o9 _ _ _ _ (atR w ψ hw) (atR w' ψ' hw') fun e => h (Subtype.ext e)) i
  have bU : ∀ w, Bs (cochainMapOfHom D (ψU w)) := fun w => Or.inl ⟨w, rfl⟩
  have bP : ∀ w i, i ≤ B.b + 1 → Bs (cochainMapOfHom D (ψP w i)) := fun w i hi => Or.inr ⟨w, _, rfl, Or.inl ⟨i, hψP w i hi⟩⟩
  have bM : ∀ w i, i ≤ B.b → Bs (cochainMapOfHom D (ψM w i)) := fun w i hi => Or.inr ⟨w, _, rfl, Or.inr (Or.inl ⟨i, hψM w i hi⟩)⟩
  obtain ⟨m, hm'⟩ := C.bnd
  have : Fintype {w : RamanujanSelberg.Pl D.K // D.LiesAbovePlaceSet₂ D.P w} := (ArtinGaloisProofs.LevelSubgroupCompactOpen.In_finite (D.S0.finite_toSet.subset ArtinGaloisProofs.LevelSubgroupCompactOpen.P_sub)).fintype
  have : Fintype {w : RamanujanSelberg.Pl D.K // D.LiesAbovePlaceSet₂ (D.AuxiliaryPlaceSet₂ n) w} := (ArtinGaloisProofs.LevelSubgroupCompactOpen.In_finite (Rn_finite D n)).fintype
  let op := Sum.elim
    (fun j : {w : RamanujanSelberg.Pl D.K // D.LiesAbovePlaceSet₂ D.P w} ⊕ {w : RamanujanSelberg.Pl D.K // D.LiesAbovePlaceSet₂ (D.AuxiliaryPlaceSet₂ n) w} => match j with
      | Sum.inl w => cochainMapOfHom D (ψU w)
      | Sum.inr w => cochainMapOfHom D (ψP w (B.b + 1)))
    (fun j : ({w : RamanujanSelberg.Pl D.K // D.LiesAbovePlaceSet₂ (D.AuxiliaryPlaceSet₂ n) w} × Fin (B.b + 2)) ⊕ ({w : RamanujanSelberg.Pl D.K // D.LiesAbovePlaceSet₂ (D.AuxiliaryPlaceSet₂ n) w} × Fin (B.b + 1)) =>
      match j with
      | Sum.inl (w, i) => ((-1 : LevelWeightDiamondAlgebra D c n ⧸ 𝔞) ^ i.val * ringZPow ((Ideal.absNorm w.1.asIdeal : ℕ) : LevelWeightDiamondAlgebra D c n ⧸ 𝔞)
            (((i.val * (i.val - 1) / 2 : ℕ) : ℤ) - ((i.val * B.b : ℕ) : ℤ))) • cochainMapOfHom D (ψP w i.val) -
          (((-1 : LevelWeightDiamondAlgebra D c n ⧸ 𝔞) ^ i.val * (Nat.choose (B.b + 1) i.val : LevelWeightDiamondAlgebra D c n ⧸ 𝔞)) • 𝟙 (LevelCochainComplex₃ D U ρ))
      | Sum.inr (w, i) => ((-1 : LevelWeightDiamondAlgebra D c n ⧸ 𝔞) ^ i.val * ringZPow ((Ideal.absNorm w.1.asIdeal : ℕ) : LevelWeightDiamondAlgebra D c n ⧸ 𝔞)
            ((i.val * (i.val + 1) / 2 : ℕ) : ℤ)) • cochainMapOfHom D (ψM w i.val) -
          ((Nat.choose B.b i.val : LevelWeightDiamondAlgebra D c n ⧸ 𝔞) • cochainMapOfHom D (ψP w (B.b + 1))))
  have hbase : ∀ i u b, Bs b → Commute (hm (op u) i) (hm b i) := by
    rintro i ((w | w) | (⟨w, j⟩ | ⟨w, j⟩)) b hb
    · exact hBB _ _ (bU w) hb i
    · exact hBB _ _ (bP w _ le_rfl) hb i
    · simp only [op, Sum.elim_inr]
      rw [cohomologyEnd_sub, cohomologyEnd_smul₂, cohomologyEnd_smul₂, cohomologyEnd_id]
      exact ((hBB _ _ (bP w _ (by omega)) hb i).smul_left _).sub_left ((Commute.one_left _).smul_left _)
    · simp only [op, Sum.elim_inr]
      rw [cohomologyEnd_sub, cohomologyEnd_smul₂, cohomologyEnd_smul₂]
      exact ((hBB _ _ (bM w _ (by omega)) hb i).smul_left _).sub_left ((hBB _ _ (bP w _ le_rfl) hb i).smul_left _)
  have hcomm : ∀ i, i ≤ m → ∀ u v, Commute (hm (op u) i) (hm (op v) i) := by
    rintro i - u ((w | w) | (⟨w, j⟩ | ⟨w, j⟩))
    · exact hbase i u _ (bU w)
    · exact hbase i u _ (bP w _ le_rfl)
    · simp only [op, Sum.elim_inr]
      rw [cohomologyEnd_sub, cohomologyEnd_smul₂, cohomologyEnd_smul₂, cohomologyEnd_id]
      exact ((hbase i u _ (bP w _ (by omega))).smul_right _).sub_right ((Commute.one_right _).smul_right _)
    · simp only [op, Sum.elim_inr]
      rw [cohomologyEnd_sub, cohomologyEnd_smul₂, cohomologyEnd_smul₂]
      exact ((hbase i u _ (bM w _ (by omega))).smul_right _).sub_right ((hbase i u _ (bP w _ le_rfl)).smul_right _)
  obtain ⟨e, he, hproj⟩ := exists_proj (Sum.elim (fun _ => true) (fun _ => false)) op m (fun i _ => hfinH cc k1 i)
    hcomm S (Lifts.one f) (fun a b ha hb => ha.comp hb) (fun a b ha hb => ha.sub hb) (by
      rintro ((w | w) | (⟨w, j⟩ | ⟨w, j⟩))
      · exact hSU w
      · exact hSP w _ (by omega)
      · exact ((hSP w _ j.2).smul _).sub ((Lifts.one f).smul _)
      · exact ((hSM w _ j.2).smul _).sub ((hSP w _ (by omega)).smul _))
  have r1 : ∀ i, LinearMap.range (homologyMap f i).hom =
      ⨅ u, fittingPart (Sum.elim (fun _ => true) (fun _ => false) u) (hm (op u) i) := fun i => (hf i).2.trans (part3_eq _ _ i)
  have E1 : Eff f e m := eff_of (nice_base C n 𝔞 fun i hi => hm' n i hi) (fun i => (hf i).1)
    (fun i hi => (r1 i).symm ▸ (hproj i hi).1) (fun i hi x hx => (hproj i hi).2 x ((r1 i) ▸ hx)) he
  refine E1.unique E1.1 ?_
  have h : Hq (opB C n 𝔞 (Sum.inr (Sum.inr (Sum.inl (hK hw0 u)))) ≫ f) (f ≫ cochainMapOfHom D (ψH (hK hw0 u))) :=
    q (Sum.inr (Sum.inr (Sum.inl (hK hw0 u))))
  generalize opB C n 𝔞 (Sum.inr (Sum.inr (Sum.inl (hK hw0 u)))) = a at h ⊢
  have h1 := h.whiskerL a
  have h2 := h.whiskerR (cochainMapOfHom D (ψH (hK hw0 u)))
  simp only [Category.assoc] at h2
  rw [Category.assoc]
  refine h1.trans (h2.trans ?_)
  rw [← hc, heckeOp_sq hw0 hu hk _ (hψH _), show cochainMapOfHom D ((B.p ^ k : ℕ) • ψH (hK hw0 u)) = (B.p ^ k : ℕ) • cochainMapOfHom D (ψH (hK hw0 u))
    from Functor.map_nsmul _, Preadditive.comp_nsmul, ← Nat.cast_smul_eq_nsmul (LevelWeightDiamondAlgebra D c n ⧸ 𝔞), Nat.cast_pow,
    Linear.smul_comp]
  exact (h.smul' _).symm

end ArtinGaloisProofs.BernsteinMaximalCompactElement
