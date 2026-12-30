import Gln.ArtinConjecture.GaloisFields.Families.CyclicAction.ActionOnPlaces
import Gln.ArtinConjecture.GaloisFields.HeckeAlgebras.BaseChangeMap.IwasawaMapLimit
set_option autoImplicit false
set_option maxHeartbeats 800000
open NumberField IsDedekindDomain Filter MvPolynomial
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.F12_zero
open ArtinGalois.Fam
open DworkFamily.St (Fld Qb Zb Ql AbsGaloisRat Gal)
open ArtinSoluble.Iwasawa (proj)

variable [CanP] {B : Base} {D D' : Datum B} {c : Coef B} {A : F0 D} {A' : F0 D'} {f : ℕ}

structure Gd (Y : Cyc A A' f) where
  π : Equiv.Perm (Fin D'.r)
  bij : Function.Bijective Y.σ
  hW : ∀ x : WeightGroup D', (Y.σ (x, 1)).2 = 1
  hν : ∀ z, Y.L.ν (Y.σ z) = Y.L.ν z
  hq : ∀ᶠ n in NatHyperfilter₂, ∀ i, MvP Y.γ (D'.q i n) (D'.q (π i) n)
  hρ : ∀ i, Y.L.ρ (π i) = Y.L.ρ i
  hS : ∀ v : RamanujanSelberg.Pl D'.F, generatorActionOnPlaces Y v ∈ D'.S0 ↔ v ∈ D'.S0

variable {Y : Cyc A A' f} (G : Gd Y) (c)

def sW : WeightGroup D' →* WeightGroup D' := (MonoidHom.fst _ _).comp (Y.σ.comp (MonoidHom.inl _ _))

theorem continuous_sW : Continuous (sW (Y := Y)) := continuous_fst.comp (Y.cont.comp (Continuous.prodMk_left 1))

include G in
theorem Gd.σ_inl (g : WeightGroup D') : Y.σ (g, 1) = (sW (Y := Y) g, 1) := Prod.ext rfl (G.hW g)

theorem Gd.σ_inr (z : Fin D'.r → ℤ_[B.p]) :
    Y.σ (1, Multiplicative.ofAdd z) = (1, Multiplicative.ofAdd fun i => z (G.π.symm i)) := by
  let φ : Dg D' →* WeightGroup D' × Dg D' := Y.σ.comp (MonoidHom.inr _ _)
  let e : Dg D' →* Dg D' := MonoidHom.mk' (fun x => Multiplicative.ofAdd fun i => Multiplicative.toAdd x (G.π.symm i))
    fun _ _ => rfl
  show φ (Multiplicative.ofAdd z) = (MonoidHom.inr (WeightGroup D') _).comp e (Multiplicative.ofAdd z)
  rw [← Finset.univ_sum_single z, ofAdd_sum, map_prod, map_prod]
  refine Finset.prod_congr rfl fun i _ => (Y.σD i (G.π i) (G.hq.mono fun n h => h i) (z i)).trans ?_
  refine Prod.ext rfl (Multiplicative.toAdd.injective (funext fun j => ?_))
  show (Pi.single (G.π i) (z i) : Fin D'.r → ℤ_[B.p]) j = (Pi.single i (z i) : Fin D'.r → ℤ_[B.p]) (G.π.symm j)
  simp only [Pi.single_apply, Equiv.symm_apply_eq]

def iwasawaGeneratorAction : WeightIwasawaAlgebra D' c →+* WeightIwasawaAlgebra D' c := iwasawaAlgebraMap (RingHom.id _) (sW (Y := Y)) (continuous_sW (Y := Y))

include G in
theorem Gd.bijective_sW : Function.Bijective (sW (Y := Y)) := by
  refine ⟨fun a b h => congrArg Prod.fst (G.bij.1 (a₁ := (a, 1)) (a₂ := (b, 1)) ?_), fun w => ?_⟩
  · rw [G.σ_inl, G.σ_inl, h]
  · obtain ⟨⟨a, b⟩, hab⟩ := G.bij.2 (w, 1)
    refine ⟨a, ?_⟩
    rw [show ((a, b) : WeightGroup D' × Dg D') = (a, 1) * (1, b) from Prod.ext (mul_one a).symm (one_mul b).symm,
      map_mul, G.σ_inl, show (b : Dg D') = Multiplicative.ofAdd (Multiplicative.toAdd b) from rfl, G.σ_inr] at hab
    simpa using congrArg Prod.fst hab

include G in
theorem Gd.iwasawaGeneratorAction_surjective (hS : WeightRingProperties) : Function.Surjective (iwasawaGeneratorAction c (Y := Y)) := by
  obtain ⟨m, ⟨e⟩⟩ := (hS B D' c).1
  haveI : CompactSpace (Multiplicative (Fin m → ℤ_[B.p])) := inferInstanceAs (CompactSpace (Fin m → ℤ_[B.p]))
  haveI : T2Space (Multiplicative (Fin m → ℤ_[B.p])) := inferInstanceAs (T2Space (Fin m → ℤ_[B.p]))
  haveI : CompactSpace (WeightGroup D') := e.toHomeomorph.symm.compactSpace
  haveI : T2Space (WeightGroup D') := e.toHomeomorph.symm.t2Space
  let s : WeightGroup D' ≃* WeightGroup D' := MulEquiv.ofBijective (sW (Y := Y)) G.bijective_sW
  have hc : Continuous s.toEquiv := continuous_sW (Y := Y)
  have hi : Continuous s.symm.toMonoidHom := hc.continuous_symm_of_equiv_compact_to_t2
  intro x
  refine ⟨iwasawaAlgebraMap (RingHom.id _) s.symm.toMonoidHom hi x, ?_⟩
  unfold iwasawaGeneratorAction
  refine (ArtinGaloisProofs.F8R_T.iwasawaAlgebraMap_comp _ hi _ continuous_sW (MonoidHom.id _) continuous_id (fun g => s.apply_symm_apply g) x).trans ?_
  simp only [iwasawaAlgebraMap, RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, ArtinSoluble.Iwasawa.mapCoeff_id]
  exact ArtinSoluble.Iwasawa.push_id x

def Gd.dn (n : ℕ) : DiamondGroupModPow D' n →* DiamondGroupModPow D' n :=
  MonoidHom.mk' (fun z => Multiplicative.ofAdd fun i => Multiplicative.toAdd z (G.π.symm i)) fun _ _ => rfl

def Gd.sM (n : ℕ) : MonoidAlgebra (WeightIwasawaAlgebra D' c) (DiamondGroupModPow D' n) →+* MonoidAlgebra (WeightIwasawaAlgebra D' c) (DiamondGroupModPow D' n) :=
  MonoidAlgebra.liftNCRingHom ((algebraMap (WeightIwasawaAlgebra D' c) _).comp (iwasawaGeneratorAction c (Y := Y)))
    ((MonoidAlgebra.of (WeightIwasawaAlgebra D' c) (DiamondGroupModPow D' n)).comp (G.dn n)) fun _ _ => Commute.all _ _

theorem Gd.sM_single_eq_single (n : ℕ) (d : DiamondGroupModPow D' n) (a : WeightIwasawaAlgebra D' c) :
    G.sM c n (MonoidAlgebra.single d a) = MonoidAlgebra.single (G.dn n d) (iwasawaGeneratorAction c (Y := Y) a) := by
  refine (MonoidAlgebra.liftNC_single _ _ _ _).trans ?_
  simp [MonoidAlgebra.coe_algebraMap, MonoidAlgebra.single_mul_single]

def Gd.sN (n : ℕ) : LevelWeightDiamondAlgebra D' c n →+* LevelWeightDiamondAlgebra D' c n := G.sM c n

theorem Gd.sN_algebraMap_eq (n : ℕ) (a : WeightIwasawaAlgebra D' c) :
    G.sN c n (algebraMap (WeightIwasawaAlgebra D' c) (LevelWeightDiamondAlgebra D' c n) a) = algebraMap (WeightIwasawaAlgebra D' c) _ (iwasawaGeneratorAction c (Y := Y) a) := by
  have := G.sM_single_eq_single c n 1 a
  rw [map_one] at this
  exact this

theorem Gd.sN_of_eq_of_dn (n : ℕ) (d : DiamondGroupModPow D' n) : G.sN c n (LevelWeightDiamondAlgebra.of D' c d) = LevelWeightDiamondAlgebra.of D' c (G.dn n d) := by
  have := G.sM_single_eq_single c n d 1
  rw [map_one] at this
  exact this

theorem Gd.key (n : ℕ) (U : OpenSubgroup (WeightGroup D' × Dg D')) (s : MonoidAlgebra (WeightIwasawaAlgebra D' c) (DiamondGroupModPow D' n)) :
    proj U (ArtinGaloisProofs.F8R_T.levelLiftAddHom D' c n (G.sM c n s)) = proj U (Y.sS c (ArtinGaloisProofs.F8R_T.levelLiftAddHom D' c n s)) := by
  suffices h : (ArtinGaloisProofs.F8R_T.levelLiftAddHom D' c n).comp (G.sM c n).toAddMonoidHom =
      (Y.sS c).toAddMonoidHom.comp (ArtinGaloisProofs.F8R_T.levelLiftAddHom D' c n) from congrArg (proj U) (DFunLike.congr_fun h s)
  refine MonoidAlgebra.addMonoidHom_ext fun d a => ?_
  show ArtinGaloisProofs.F8R_T.levelLiftAddHom D' c n (G.sM c n (MonoidAlgebra.single d a)) =
    Y.sS c (ArtinGaloisProofs.F8R_T.levelLiftAddHom D' c n (MonoidAlgebra.single d a))
  rw [G.sM_single_eq_single, ArtinGaloisProofs.F8R_T.levelLiftAddHom_single, ArtinGaloisProofs.F8R_T.levelLiftAddHom_single, map_mul]
  refine congrArg₂ (· * ·) ?_ ?_
  · unfold inW iwasawaGeneratorAction Cyc.sS
    exact ArtinGaloisProofs.F8R_T.iwasawaAlgebraMap_comm_square _ _ _ _ _ _ _ _ (fun g => (G.σ_inl g).symm) a
  · unfold Cyc.sS
    rw [ArtinGaloisProofs.F8R_T.iwasawaAlgebraMap_of₄]
    refine congrArg _ (Eq.trans ?_ (G.σ_inr _).symm)
    rfl

theorem map_sub_mem {R S F : Type*} [CommRing R] [CommRing S] [FunLike F R S] [AddMonoidHomClass F R S]
    (g : R →+* R) (P : F) (I : Ideal S) (a b a' : R)
    (e : P a' = P (g a)) (h : P (g (a - b)) ∈ I) : P (a' - g b) ∈ I := by
  rw [map_sub, e, ← map_sub, ← map_sub]
  exact h

theorem Gd.lim (s : bS D' c) (x : WeightDiamondIwasawaAlgebra D' c) (h : IsLimS D' c s x) :
    IsLimS D' c (show ∀ n, LevelWeightDiamondAlgebra D' c n from fun n => G.sN c n (s n)) (Y.sS c x) := by
  intro U k
  obtain ⟨V, hV⟩ := ArtinGaloisProofs.F8R_T.proj_iwasawaAlgebraMap₂ (O := c.O) Y.σ Y.cont U
  refine (h V k).mono fun n hn => ?_
  have h2 : proj U (Y.sS c (ArtinGaloisProofs.F8R_T.levelLiftAddHom D' c n (s n) - x)) ∈ _ := (hV _).2 B.p k hn
  exact map_sub_mem (S := MonoidAlgebra c.O _) (Y.sS c) (proj U) (Ideal.span _) (ArtinGaloisProofs.F8R_T.levelLiftAddHom D' c n (s n)) x
    (ArtinGaloisProofs.F8R_T.levelLiftAddHom D' c n (G.sM c n (s n))) (G.key c n U (s n)) h2

theorem Gd.surjective_sN (hS : WeightRingProperties) (n : ℕ) : Function.Surjective (G.sN c n) := fun s => by
  show s ∈ (G.sM c n).range
  induction s using MonoidAlgebra.induction_linear with
  | zero => exact zero_mem _
  | add a b ha hb => exact add_mem ha hb
  | single d a =>
    obtain ⟨u, rfl⟩ := G.iwasawaGeneratorAction_surjective c hS a
    refine ⟨MonoidAlgebra.single (Multiplicative.ofAdd fun i => Multiplicative.toAdd d (G.π i)) u, ?_⟩
    rw [G.sM_single_eq_single]
    refine congrArg (fun d => MonoidAlgebra.single d _) (Multiplicative.toAdd.injective (funext fun i => ?_))
    simp [Gd.dn]

theorem Gd.in_mv {n : ℕ} (hn : ∀ i, MvP Y.γ (D'.q i n) (D'.q (G.π i) n)) (w : RamanujanSelberg.Pl D'.K) :
    D'.LiesAbovePlaceSet₂ (↑D'.S0 ∪ D'.AuxiliaryPlaceSet₂ n) (mv Y w) ↔ D'.LiesAbovePlaceSet₂ (↑D'.S0 ∪ D'.AuxiliaryPlaceSet₂ n) w := by
  have hr : ∀ v, generatorActionOnPlaces Y v ∈ (↑D'.S0 ∪ D'.AuxiliaryPlaceSet₂ n : Set _) ↔ v ∈ (↑D'.S0 ∪ D'.AuxiliaryPlaceSet₂ n : Set _) := fun v => by
    refine or_congr (G.hS v) ?_
    unfold Datum.AuxiliaryPlaceSet₂
    split_ifs with h0
    · exact Iff.rfl
    · constructor
      · rintro ⟨i, e⟩
        refine ⟨G.π.symm i, generatorActionOnPlaces_injective Y ?_⟩
        rw [← e, generatorActionOnPlaces_eq Y (hn (G.π.symm i)), Equiv.apply_symm_apply]
      · rintro ⟨i, rfl⟩
        exact ⟨G.π i, (generatorActionOnPlaces_eq Y (hn i)).symm⟩
  constructor
  · rintro ⟨v, hv, hov⟩
    obtain ⟨u, rfl⟩ := generatorActionOnPlaces_surjective Y v
    have hu := ArtinGaloisProofs.F8R_T.liesOver_placeBelow₃ D'.hFK w
    have : generatorActionOnPlaces Y (AutomorphicTensorProduct.und D'.hFK w) = generatorActionOnPlaces Y u :=
      (ArtinGaloisProofs.F8R_T.placeBelow_eq_of_liesOver D'.hFK (liesOver_generatorActionOnPlaces Y hu)).symm.trans (ArtinGaloisProofs.F8R_T.placeBelow_eq_of_liesOver D'.hFK hov)
    exact ⟨u, (hr u).1 hv, generatorActionOnPlaces_injective Y this ▸ hu⟩
  · rintro ⟨v, hv, hov⟩
    exact ⟨generatorActionOnPlaces Y v, (hr v).2 hv, liesOver_generatorActionOnPlaces Y hov⟩

def Gd.Ok (n : ℕ) : Prop := ∀ i, MvP Y.γ (D'.q i n) (D'.q (G.π i) n)

def Gd.mvG {n : ℕ} (hn : G.Ok n) (w : PlaceOutsideLevel D' n) : PlaceOutsideLevel D' n := ⟨mv Y w.1, fun h => w.2 ((G.in_mv hn w.1).1 h)⟩

theorem Gd.mvG_surjective {n : ℕ} (hn : G.Ok n) : Function.Surjective (G.mvG hn) := fun w => by
  obtain ⟨u, hu⟩ := mv_surj Y w.1
  exact ⟨⟨u, fun h => w.2 (hu ▸ (G.in_mv hn u).2 h)⟩, Subtype.ext hu⟩

def Gd.tP {n : ℕ} (hn : G.Ok n) : MvPolynomial (Gen D' n) (LevelWeightDiamondAlgebra D' c n) →+* MvPolynomial (Gen D' n) (LevelWeightDiamondAlgebra D' c n) :=
  eval₂Hom ((C : LevelWeightDiamondAlgebra D' c n →+* _).comp (G.sN c n))
    (Sum.elim (fun wi => X (Sum.inl (G.mvG hn wi.1, wi.2))) fun w => X (Sum.inr (G.mvG hn w)))

def Gd.tN {n : ℕ} (hn : G.Ok n) : AbstractLevelHeckeAlgebra D' c n →+* AbstractLevelHeckeAlgebra D' c n :=
  Ideal.Quotient.lift (heckeRelationIdeal D' c n) ((Ideal.Quotient.mk (heckeRelationIdeal D' c n)).comp (G.tP c hn)) (by
    show heckeRelationIdeal D' c n ≤ RingHom.ker ((Ideal.Quotient.mk (heckeRelationIdeal D' c n)).comp (G.tP c hn))
    refine Ideal.span_le.2 ?_
    rintro _ ⟨w, rfl⟩
    refine Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.subset_span ⟨G.mvG hn w, ?_⟩)
    simp [Gd.tP])

theorem Gd.tN_mk_eq_mk_tP {n : ℕ} (hn : G.Ok n) (P : MvPolynomial (Gen D' n) (LevelWeightDiamondAlgebra D' c n)) :
    G.tN c hn (AbstractLevelHeckeAlgebra.mk D' c P) = AbstractLevelHeckeAlgebra.mk D' c (G.tP c hn P) := rfl

theorem Gd.tN_algebraMap_eq_algebraMap_sN {n : ℕ} (hn : G.Ok n) (s : LevelWeightDiamondAlgebra D' c n) :
    G.tN c hn (algebraMap (LevelWeightDiamondAlgebra D' c n) (AbstractLevelHeckeAlgebra D' c n) s) = algebraMap (LevelWeightDiamondAlgebra D' c n) _ (G.sN c n s) := by
  show G.tN c hn (AbstractLevelHeckeAlgebra.mk D' c (C s)) = AbstractLevelHeckeAlgebra.mk D' c (C (G.sN c n s))
  rw [G.tN_mk_eq_mk_tP]; simp [Gd.tP]

theorem Gd.tN_hecke_eq_hecke_mvG {n : ℕ} (hn : G.Ok n) (w : PlaceOutsideLevel D' n) (i : ℕ) :
    G.tN c hn (T D' c n w i) = T D' c n (G.mvG hn w) i := by
  unfold T
  split_ifs with h h'
  · rw [G.tN_mk_eq_mk_tP]; simp [Gd.tP]
  · exact map_one _
  · exact map_zero _

theorem Gd.surjective_tN (hS : WeightRingProperties) {n : ℕ} (hn : G.Ok n) : Function.Surjective (G.tN c hn) := fun t => by
  obtain ⟨P, rfl⟩ := Ideal.Quotient.mk_surjective t
  show AbstractLevelHeckeAlgebra.mk D' c P ∈ (G.tN c hn).range
  induction P using MvPolynomial.induction_on with
  | C s =>
    obtain ⟨u, rfl⟩ := G.surjective_sN c hS n s
    exact ⟨_, G.tN_algebraMap_eq_algebraMap_sN c hn u⟩
  | add p q hp hq => rw [show AbstractLevelHeckeAlgebra.mk D' c (p + q) = AbstractLevelHeckeAlgebra.mk D' c p + AbstractLevelHeckeAlgebra.mk D' c q from map_add _ _ _]; exact add_mem hp hq
  | mul_X p x hp =>
    rw [show AbstractLevelHeckeAlgebra.mk D' c (p * X x) = AbstractLevelHeckeAlgebra.mk D' c p * AbstractLevelHeckeAlgebra.mk D' c (X x) from map_mul _ _ _]
    refine mul_mem hp ?_
    rcases x with ⟨w, i⟩ | w
    · obtain ⟨u, rfl⟩ := G.mvG_surjective hn w
      exact ⟨AbstractLevelHeckeAlgebra.mk D' c (X (Sum.inl (u, i))), by rw [G.tN_mk_eq_mk_tP]; simp [Gd.tP]⟩
    · obtain ⟨u, rfl⟩ := G.mvG_surjective hn w
      exact ⟨AbstractLevelHeckeAlgebra.mk D' c (X (Sum.inr u)), by rw [G.tN_mk_eq_mk_tP]; simp [Gd.tP]⟩

def Gd.bt : bT D' c →+* bT D' c := RingHom.pi fun n =>
  (if hn : G.Ok n then G.tN c hn else RingHom.id _).comp (prT D' c n)

theorem Gd.surjective_bt (hS : WeightRingProperties) : Function.Surjective (G.bt c) := fun t => by
  have : ∀ n, ∃ u, (if hn : G.Ok n then G.tN c hn else RingHom.id _) u = t.at n := fun n => by
    split_ifs with hn
    · exact G.surjective_tN c hS hn _
    · exact ⟨_, rfl⟩
  choose u hu using this
  exact ⟨u, funext hu⟩

theorem Gd.bt_at_eq_tN {n : ℕ} (hn : G.Ok n) (t : bT D' c) : (G.bt c t).at n = G.tN c hn (t.at n) := by
  show (if h : G.Ok n then G.tN c h else RingHom.id _) (t.at n) = _
  rw [dif_pos hn]

theorem Gd.ok : ∀ᶠ n in NatHyperfilter₂, G.Ok n := G.hq

end ArtinGaloisProofs.F12_zero
