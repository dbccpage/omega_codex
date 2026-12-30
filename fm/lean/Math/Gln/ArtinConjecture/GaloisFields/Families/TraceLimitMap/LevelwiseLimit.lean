import Gln.ArtinConjecture.GaloisFields.Families.GenericTrace.TraceStatements
import Gln.ArtinConjecture.GaloisFields.Families.TraceLimitMap.OpenSubgroups
import Gln.ArtinConjecture.GaloisFields.Families.TraceLimitMap.GroupRingLimits
set_option autoImplicit false
open Filter Topology
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.F8_trace
open ArtinGalois.Fam
open DworkFamily.St (Ql)
set_option maxHeartbeats 800000

theorem norm_le_one_of_mem_integers₄ (B : Base) (Ep : IntermediateField ℚ_[B.p] (Ql B.p)) : ∀ o ∈ Oof B Ep, ‖o‖ ≤ 1 := by
  intro o ho
  have h : Valued.v o ≤ 1 := ho.2
  have h' : ‖o‖₊ ≤ 1 := h
  exact_mod_cast h'

theorem monoidAlgebra_mapDomain_comp {R A A' A'' : Type} [Semiring R] [Monoid A] [Monoid A'] [Monoid A''] (f : A → A') (g : A' → A'')
    (x : MonoidAlgebra R A) :
    MonoidAlgebra.mapDomain g (MonoidAlgebra.mapDomain f x) = MonoidAlgebra.mapDomain (g ∘ f) x := by
  induction x using MonoidAlgebra.induction_linear with
  | zero => simp [MonoidAlgebra.mapDomain_zero]
  | add x y hx hy => simp only [MonoidAlgebra.mapDomain_add, hx, hy]
  | single a r => simp [MonoidAlgebra.mapDomain_single]

theorem monoidAlgebra_mapDomain_id {R A : Type} [Semiring R] [Monoid A] (x : MonoidAlgebra R A) :
    MonoidAlgebra.mapDomain id x = x := by
  induction x using MonoidAlgebra.induction_linear with
  | zero => simp [MonoidAlgebra.mapDomain_zero]
  | add x y hx hy => simp only [MonoidAlgebra.mapDomain_add, hx, hy]
  | single a r => simp [MonoidAlgebra.mapDomain_single]

theorem trans_eq {A G : Type} [CommRing A] [CommGroup G] [TopologicalSpace G] {U V : OpenSubgroup G} (h : U ≤ V)
    (x : ArtinSoluble.Iwasawa.Level A U) :
    ArtinSoluble.Iwasawa.transition A h x = MonoidAlgebra.mapDomain (QuotientGroup.map U.toSubgroup V.toSubgroup
      (MonoidHom.id G) h) x := rfl

section lvl
variable {B : Base} (D : Datum B) (c : Coef B)

def OpenImageModPow (n : ℕ) (V : OpenSubgroup (WeightGroup D × Dg D)) : OpenSubgroup (WeightDiamondModPow D n) where
  toSubgroup := V.toSubgroup.map (QuotientGroup.mk' _)
  isOpen' := QuotientGroup.isOpenMap_coe _ V.isOpen

def lq (n : ℕ) (V : OpenSubgroup (WeightGroup D × Dg D))
    (h : (powMonoidHom (B.p ^ n) : WeightGroup D × Dg D →* WeightGroup D × Dg D).range ≤ V.toSubgroup) :
    WeightDiamondModPow D n ⧸ (OpenImageModPow D n V).toSubgroup →* (WeightGroup D × Dg D) ⧸ V.toSubgroup :=
  QuotientGroup.lift _ (QuotientGroup.map _ _ (MonoidHom.id _) fun _ hx => h hx) (by
    rintro _ ⟨g, hg, rfl⟩
    simp only [MonoidHom.mem_ker, QuotientGroup.mk'_apply]
    exact (QuotientGroup.eq_one_iff g).2 hg)

theorem lq_mk (n : ℕ) (V : OpenSubgroup (WeightGroup D × Dg D))
    (h : (powMonoidHom (B.p ^ n) : WeightGroup D × Dg D →* WeightGroup D × Dg D).range ≤ V.toSubgroup) (g : WeightGroup D × Dg D) :
    lq D n V h ((g : WeightDiamondModPow D n) : WeightDiamondModPow D n ⧸ (OpenImageModPow D n V).toSubgroup) = (g : (WeightGroup D × Dg D) ⧸ V.toSubgroup) := rfl

def kap1 (n : ℕ) (V : OpenSubgroup (WeightGroup D × Dg D))
    (h : (powMonoidHom (B.p ^ n) : WeightGroup D × Dg D →* WeightGroup D × Dg D).range ≤ V.toSubgroup) :
    Sbr D c n →+* MonoidAlgebra c.Br ((WeightGroup D × Dg D) ⧸ V.toSubgroup) :=
  (MonoidAlgebra.mapDomainRingHom c.Br (lq D n V h)).comp (ArtinSoluble.Iwasawa.proj (OpenImageModPow D n V)).toRingHom

theorem levelToQuotientMap_apply (n : ℕ) (V : OpenSubgroup (WeightGroup D × Dg D))
    (h : (powMonoidHom (B.p ^ n) : WeightGroup D × Dg D →* WeightGroup D × Dg D).range ≤ V.toSubgroup) (y : Sbr D c n) :
    kap1 D c n V h y = MonoidAlgebra.mapDomain (lq D n V h) (ArtinSoluble.Iwasawa.proj (OpenImageModPow D n V) y) := rfl

def kap (n : ℕ) (V : OpenSubgroup (WeightGroup D × Dg D)) :
    Sbr D c n →+* MonoidAlgebra c.Br ((WeightGroup D × Dg D) ⧸ V.toSubgroup) :=
  if h : (powMonoidHom (B.p ^ n) : WeightGroup D × Dg D →* WeightGroup D × Dg D).range ≤ V.toSubgroup then kap1 D c n V h
  else (algebraMap c.Br _).comp ((ArtinSoluble.Iwasawa.evalLevel (RingHom.id c.Br) 1 ⊤ fun _ _ => rfl).comp
    (ArtinSoluble.Iwasawa.proj (⊤ : OpenSubgroup (WeightDiamondModPow D n))).toRingHom)

theorem kap_of (n : ℕ) (V : OpenSubgroup (WeightGroup D × Dg D))
    (h : (powMonoidHom (B.p ^ n) : WeightGroup D × Dg D →* WeightGroup D × Dg D).range ≤ V.toSubgroup) (y : Sbr D c n) :
    kap D c n V y = MonoidAlgebra.mapDomain (lq D n V h) (ArtinSoluble.Iwasawa.proj (OpenImageModPow D n V) y) := by
  rw [← levelToQuotientMap_apply D c n V h]
  unfold kap
  rw [dif_pos h]

theorem kap_trans (n : ℕ) {U V : OpenSubgroup (WeightGroup D × Dg D)} (hUV : U ≤ V)
    (h : (powMonoidHom (B.p ^ n) : WeightGroup D × Dg D →* WeightGroup D × Dg D).range ≤ U.toSubgroup) (y : Sbr D c n) :
    ArtinSoluble.Iwasawa.transition c.Br hUV (kap D c n U y) = kap D c n V y := by
  have hV : (powMonoidHom (B.p ^ n) : WeightGroup D × Dg D →* WeightGroup D × Dg D).range ≤ V.toSubgroup :=
    fun x hx => hUV (h hx)
  have hW : OpenImageModPow D n U ≤ OpenImageModPow D n V := by
    rintro _ ⟨g, hg, rfl⟩
    exact ⟨g, hUV hg, rfl⟩
  have hf : (QuotientGroup.map U.toSubgroup V.toSubgroup (MonoidHom.id _) hUV) ∘ (lq D n U h) =
      (lq D n V hV) ∘ (QuotientGroup.map (OpenImageModPow D n U).toSubgroup (OpenImageModPow D n V).toSubgroup (MonoidHom.id _) hW) := by
    funext z
    induction z using QuotientGroup.induction_on with
    | H z =>
      induction z using QuotientGroup.induction_on with
      | H g => rfl
  calc ArtinSoluble.Iwasawa.transition c.Br hUV (kap D c n U y)
      = MonoidAlgebra.mapDomain (QuotientGroup.map U.toSubgroup V.toSubgroup (MonoidHom.id _) hUV)
          (MonoidAlgebra.mapDomain (lq D n U h) (ArtinSoluble.Iwasawa.proj (OpenImageModPow D n U) y)) :=
        (congrArg (ArtinSoluble.Iwasawa.transition c.Br hUV) (kap_of D c n U h y)).trans (trans_eq hUV _)
    _ = MonoidAlgebra.mapDomain ((QuotientGroup.map U.toSubgroup V.toSubgroup (MonoidHom.id _) hUV) ∘ (lq D n U h))
          (ArtinSoluble.Iwasawa.proj (OpenImageModPow D n U) y) := monoidAlgebra_mapDomain_comp _ _ _
    _ = MonoidAlgebra.mapDomain ((lq D n V hV) ∘
          (QuotientGroup.map (OpenImageModPow D n U).toSubgroup (OpenImageModPow D n V).toSubgroup (MonoidHom.id _) hW))
          (ArtinSoluble.Iwasawa.proj (OpenImageModPow D n U) y) := congrArg (fun f => MonoidAlgebra.mapDomain f _) hf
    _ = MonoidAlgebra.mapDomain (lq D n V hV) (MonoidAlgebra.mapDomain
          (QuotientGroup.map (OpenImageModPow D n U).toSubgroup (OpenImageModPow D n V).toSubgroup (MonoidHom.id _) hW)
          (ArtinSoluble.Iwasawa.proj (OpenImageModPow D n U) y)) := (monoidAlgebra_mapDomain_comp _ _ _).symm
    _ = MonoidAlgebra.mapDomain (lq D n V hV) (ArtinSoluble.Iwasawa.proj (OpenImageModPow D n V) y) :=
        congrArg (MonoidAlgebra.mapDomain (lq D n V hV))
          ((trans_eq hW (ArtinSoluble.Iwasawa.proj (OpenImageModPow D n U) y)).symm.trans (ArtinSoluble.Iwasawa.transition_proj hW y))
    _ = kap D c n V y := (kap_of D c n V hV y).symm
end lvl

end ArtinGaloisProofs.F8_trace
