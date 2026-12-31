import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.ToralBaseChange.CharacterRestrictions
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.ToralBaseChange.PadicEmbeddings
set_option autoImplicit false
open NumberField IsDedekindDomain
open scoped Classical
open DworkFamily.St (Fld Qb Ql)
open ArtinGalois.Fam (PlaceLiesAbove Ind rs)
open LocalCorrespondence (WD LF Ext)
noncomputable section
namespace ArtinGaloisProofs.CyclicTowerPrimeRefinement

theorem artin_eq_nm_of_im (hC : LocalCorrespondence.LLC) {a : LocalCorrespondence.ArtinMapFamily} {ε : LocalCorrespondence.EpsilonFactorFunction} {r : LocalCorrespondence.Rec} (hI : LocalCorrespondence.IsLocalLanglandsData a ε r) {x y : LF} (e : Ext x y)
    {w' : y.W} {w : x.W} (hi : e.Im w' w) : (a x w : x.K) = e.nm (a y w') :=
  ((hC.2.2.2.2.2.2 a ε r hI).2 x y e).1 w' w hi

theorem nm_extComp (hC : LocalCorrespondence.LLC) {x y z : LF} (e : Ext x y) (e' : Ext y z) {u : z.K} (hu : u ≠ 0) :
    (extComp e e').nm u = e.nm (e'.nm u) := by
  obtain ⟨a, ε, r, hI⟩ := hC.2.2.1
  obtain ⟨g'', hg''⟩ := (hI.1 z).1 (Units.mk0 u hu)
  obtain ⟨g', hg', -⟩ := hC.2.1.2.1 _ _ e' g''
  obtain ⟨g, hg, -⟩ := hC.2.1.2.1 _ _ e g'
  have h1 := artin_eq_nm_of_im hC hI _ (im_comp hg hg')
  rw [artin_eq_nm_of_im hC hI e hg, artin_eq_nm_of_im hC hI e' hg', hg''] at h1
  simpa using h1.symm

theorem ind_res {A B : Fld} [NumberField A] [NumberField B] (h : A ≤ B) {p : ℕ} [Fact p.Prime] {w : RamanujanSelberg.Pl B}
    {ι : B →+* Ql p} (hι : Ind ι w) :
    letI := (IntermediateField.inclusion h).toRingHom.toAlgebra; Ind (rs h ι) (w.under (𝓞 A)) := by
  intro x
  exact hι _

def DegAt {A B : Fld} [NumberField A] [NumberField B] (h : A ≤ B) (p : ℕ) [Fact p.Prime] (w : RamanujanSelberg.Pl B) : Prop :=
  ∃ (v : RamanujanSelberg.Pl A) (e : Ext (LocalCorrespondence.lf v) (LocalCorrespondence.lf w)) (d : ℕ), PlaceLiesAbove w v ∧ EOv e ∧
    e.nm (p : (LocalCorrespondence.lf w).K) = (p : (LocalCorrespondence.lf v).K) ^ d ∧
    ∀ g : (A →+* Ql p) → ℤ, ∑ᶠ ι : {ι : B →+* Ql p // Ind ι w}, g (rs h ι.1) =
      (d : ℤ) * ∑ᶠ ι : {ι : A →+* Ql p // Ind ι v}, g ι.1

theorem deg_chain (hC : LocalCorrespondence.LLC) {p : ℕ} [Fact p.Prime] {n : ℕ} {hn : 0 < n} {A B : Fld}
    [NumberField A] [NumberField B] {φ : RamanujanSelberg.G A n → ℂ} {φ' : RamanujanSelberg.G B n → ℂ}
    (hc : WChain n hn A φ B φ') : ∀ (w : RamanujanSelberg.Pl B) (hAB : A ≤ B), DegAt hAB p w := by
  have hp : ∀ (K : Fld) [NumberField K] (w : RamanujanSelberg.Pl K), (p : (LocalCorrespondence.lf w).K) ≠ 0 := fun K _ w => by
    have : CharZero (LocalCorrespondence.lf w).K := charZero_of_injective_algebraMap (algebraMap K (LocalCorrespondence.lf w).K).injective
    exact Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  induction hc with
  | refl =>
    intro w hAB
    obtain ⟨P, hP, e⟩ := lies_ex w
    refine ⟨w, ⟨RingHom.id _, continuous_id, RingEquiv.refl _, fun _ => rfl⟩, 1, ⟨P, hP, e, e⟩,
      fun a b h => congrArg (algebraMap A (LocalCorrespondence.lf w).K) (Subtype.ext h : a = b), ?_, fun g => ?_⟩
    · rw [pow_one]
      show Algebra.norm (LocalCorrespondence.lf w).K ((p : (LocalCorrespondence.lf w).K)) = _
      simp [Algebra.norm_self]
    · rw [Nat.cast_one, one_mul]
      exact finsum_congr fun ι => congrArg g (RingHom.ext fun z => rfl)
  | @tail K1 K2 _ _ φ1 φ2 h h1 h2 hd hbc hc ih =>
    intro w hAB
    have hA : A ≤ K1 := le_of_wChain hc
    let _ : Algebra K1 K2 := (IntermediateField.inclusion h).toRingHom.toAlgebra
    let u := w.under (𝓞 K1)
    obtain ⟨e12, he12⟩ := hC.2.1.2.2 K1 K2 w
    obtain ⟨v, e, d, hov, he, hnm, hsum⟩ := ih u hA
    obtain ⟨P, hP, ew⟩ := lies_ex w
    have ho : PlaceLiesAbove w u := ⟨P, hP, ew, by
      show P.under (𝓞 K1) = w.asIdeal.under (𝓞 K1)
      rw [← ew]; exact (under_comap h P).symm⟩
    refine ⟨v, extComp e e12, d * e12.deg, place_over_trans₃ hA hov ho, eOv_extComp hA he (extOver_of_over h e12 he12), ?_, fun g => ?_⟩
    · have h2 : e12.nm (p : (LocalCorrespondence.lf w).K) = (p : (LocalCorrespondence.lf u).K) ^ e12.deg := by
        letI := e12.f.toAlgebra
        rw [← map_natCast e12.f]
        exact Algebra.norm_algebraMap (p : (LocalCorrespondence.lf u).K)
      rw [nm_extComp hC e e12 (hp _ w), h2]
      have h3 : ∀ (z : (LocalCorrespondence.lf u).K) (k : ℕ), e.nm (z ^ k) = e.nm z ^ k := fun z k => by
        letI := e.f.toAlgebra
        exact map_pow (Algebra.norm (LocalCorrespondence.lf v).K) z k
      rw [h3, hnm, ← pow_mul]
    · have exists_place_above₆ : ∀ ι0 : {ι : K1 →+* Ql p // Ind ι u}, Nat.card (Fib h w ι0.1) = e12.deg := fun ι0 => by
        rw [place_over_smul h ⟨hd.1, hd.2.1⟩ ι0.2]
        exact ((ArtinGaloisProofs.e_deg.deg_eq w e12 he12).1).symm
      let _ := Fintype.ofFinite {ι : K2 →+* Ql p // Ind ι w}
      let _ := Fintype.ofFinite {ι : K1 →+* Ql p // Ind ι u}
      let π : {ι : K2 →+* Ql p // Ind ι w} → {ι : K1 →+* Ql p // Ind ι u} := fun ι => ⟨rs h ι.1, ind_res h ι.2⟩
      have hc1 : ∀ ι0, (Finset.univ.filter fun ι => π ι = ι0).card = e12.deg := fun ι0 => by
        rw [← exists_place_above₆ ι0, ← Fintype.card_subtype, ← Nat.card_eq_fintype_card]
        exact Nat.card_congr
          { toFun := fun ι => ⟨ι.1.1, ι.1.2, congrArg Subtype.val ι.2⟩
            invFun := fun ι => ⟨⟨ι.1, ι.2.1⟩, Subtype.ext ι.2.2⟩
            left_inv := fun _ => rfl
            right_inv := fun _ => rfl }
      have h4 := hsum g
      rw [finsum_eq_sum_of_fintype] at h4
      rw [finsum_eq_sum_of_fintype, ← Finset.sum_fiberwise Finset.univ π]
      have h5 : ∀ ι0, ∑ ι ∈ Finset.univ.filter (fun ι => π ι = ι0), g (rs hAB ι.1) =
          (e12.deg : ℤ) * g (rs hA ι0.1) := fun ι0 => by
        rw [Finset.sum_congr rfl (g := fun _ => g (rs hA ι0.1)), Finset.sum_const, hc1, nsmul_eq_mul]
        intro ι hι
        rw [← (Finset.mem_filter.1 hι).2]
        rfl
      rw [Finset.sum_congr rfl fun ι0 _ => h5 ι0, ← Finset.mul_sum, h4]
      push_cast
      ring

end ArtinGaloisProofs.CyclicTowerPrimeRefinement
