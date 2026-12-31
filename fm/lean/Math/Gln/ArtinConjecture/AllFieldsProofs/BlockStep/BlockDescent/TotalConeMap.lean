import Gln.ArtinConjecture.AllFieldsProofs.BlockStep.BlockDescent.TotalComplexProperties
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.KoszulConeDescent
open CategoryTheory CategoryTheory.Limits ArtinAllFields.CyclicPatchedModules ArtinAllFields.EF.Sh

variable {A : Type} [CommRing A] {r : ℕ} {𝒞 : Type 1} [Category.{0} 𝒞] [Preadditive 𝒞]

theorem totDesc_of {Φ : 𝒞 ⥤ Cx A} [Φ.Additive] {π : CochainComplex 𝒞 ℤ} {M : ModuleCat.{0} A} {a b n : ℤ} (h : a + b = n)
    (F : ∀ a b, (Φ.obj (π.X a)).X b ⟶ M) (y : (Φ.obj (π.X a)).X b) :
    (totDesc Φ n F).hom ((totOf Φ π a b n).hom y) = (F a b).hom y := by
  have := congr(($(totOf_desc (Φ := Φ) (V := π) h F)).hom y)
  simpa using this

theorem totMap_of {Φ Ψ : 𝒞 ⥤ Cx A} [Φ.Additive] [Ψ.Additive] (T : Φ ⟶ Ψ) {π : CochainComplex 𝒞 ℤ} {a b n : ℤ} (y : (Φ.obj (π.X a)).X b) :
    (((totMap T).app π).f n).hom ((totOf Φ π a b n).hom y) = (totOf Ψ π a b n).hom (((T.app (π.X a)).f b).hom y) := by
  exact congr(($(totOf_totMap (Φ := Φ) (V := π) (a := a) (b := b) (n := n) T)).hom y)

theorem split_ip' {B W X : Cx A} {i : B ⟶ W} {p : W ⟶ X} (h : i ≫ p = 0) {n : ℤ} (b : B.X n) : (p.f n).hom ((i.f n).hom b) = 0 := by
  simpa using congr((($h).f n).hom b)

namespace FunctorialDescentData
variable (Y : FunctorialDescentData A 𝒞 r) (h : Y.Ok) {π : CochainComplex 𝒞 ℤ} (hip : ∀ a, Y.incl.app (π.X a) ≫ Y.proj.app (π.X a) = 0)

def TotalConeMapComponent (n : ℤ) : ((tot Y.ConeFunctor).obj π).X n ⟶ ((tot Y.X).obj π).X n :=
  totDesc Y.ConeFunctor n fun a b => ModuleCat.ofHom ((totOf Y.X π a b n).hom ∘ₗ ((Y.proj.app (π.X a)).f b).hom ∘ₗ
    LinearMap.snd A (ShiftedTerm (Y.B.obj (π.X a)) b) ((Y.W.obj (π.X a)).X b))

theorem KF_of {a b n : ℤ} (hab : a + b = n) (y : (Y.ConeFunctor.obj (π.X a)).X b) :
    (Y.TotalConeMapComponent (π := π) n).hom ((totOf Y.ConeFunctor π a b n).hom y) = (totOf Y.X π a b n).hom (((Y.proj.app (π.X a)).f b).hom y.2) :=
  by unfold TotalConeMapComponent; exact totDesc_of hab _ y

include hip in
theorem KF_d (n : ℤ) (x : ((tot Y.ConeFunctor).obj π).X n) :
    (((tot Y.X).obj π).d n (n + 1)).hom ((Y.TotalConeMapComponent (π := π) n).hom x) = (Y.TotalConeMapComponent (π := π) (n + 1)).hom ((((tot Y.ConeFunctor).obj π).d n (n + 1)).hom x) := by
  refine tot_induction (P := fun x => (((tot Y.X).obj π).d n (n + 1)).hom ((Y.TotalConeMapComponent (π := π) n).hom x) =
    (Y.TotalConeMapComponent (π := π) (n + 1)).hom ((((tot Y.ConeFunctor).obj π).d n (n + 1)).hom x)) x ?_ ?_
  · intro a b hab y
    rw [KF_of Y hab, totOf_ap (Φ := Y.X) hab rfl rfl rfl, totOf_ap (Φ := Y.ConeFunctor) hab rfl rfl rfl, map_add, Units.smul_def,
      Units.smul_def, map_zsmul, KF_of Y (by omega), KF_of Y (by omega)]
    congr 2
    · exact (congr((($(Y.proj.naturality (π.d a (a + 1)))).f b).hom y.2)).symm
    · congr 1
      show ((Y.X.obj (π.X a)).d b (b + 1)).hom (((Y.proj.app (π.X a)).f b).hom y.2) =
        ((Y.proj.app (π.X a)).f (b + 1)).hom ((((cone (Y.incl.app (π.X a))).d b (b + 1)).hom y).2)
      rw [cone_d']
      show _ = ((Y.proj.app (π.X a)).f (b + 1)).hom (((Y.W.obj (π.X a)).d b (b + 1)).hom y.2 + ((Y.incl.app (π.X a)).f (b + 1)).hom (y.1 ⟨b + 1, rfl⟩))
      rw [map_add, split_ip' (hip a), add_zero, comm_ap]
  · intro u v hu hv
    simp only [map_add] at hu hv ⊢
    rw [hu, hv]
end FunctorialDescentData

theorem end_pow_f {M : Cx A} (F : End M) (𝔟 : Ideal A) (k : ℕ) (n : ℤ) (x : M.X n) :
    (((F ^ k : End M).f n).hom x) = (((AdditiveChainMapModIdeal.ofHom F 𝔟).e n) ^ k) x := by
  induction k with
  | zero => rfl
  | succ k ih => rw [pow_succ', pow_succ', end_mul_apply, ← ih]; rfl

namespace FunctorialDescentData
variable (Y : FunctorialDescentData A 𝒞 r) (h : Y.Ok) {π : CochainComplex 𝒞 ℤ} (hip : ∀ a, Y.incl.app (π.X a) ≫ Y.proj.app (π.X a) = 0)

theorem KF_ι (n : ℤ) (x : ((tot Y.W).obj π).X n) :
    (Y.TotalConeMapComponent (π := π) n).hom ((((totMap Y.ιN).app π).f n).hom x) = (((totMap Y.proj).app π).f n).hom x := by
  refine tot_induction (P := fun x => (Y.TotalConeMapComponent (π := π) n).hom ((((totMap Y.ιN).app π).f n).hom x) = (((totMap Y.proj).app π).f n).hom x) x ?_ ?_
  · intro a b hab y
    rw [totMap_of, KF_of Y hab, totMap_of]; rfl
  · intro u v hu hv
    simp only [map_add] at hu hv ⊢
    rw [hu, hv]

theorem KF_z (n : ℤ) (x : ((tot Y.ConeFunctor).obj π).X n) :
    (Y.TotalConeMapComponent (π := π) n).hom ((((totMap (Y.zConeNatTrans h)).app π).f n).hom x) = (((totMap Y.zX).app π).f n).hom ((Y.TotalConeMapComponent (π := π) n).hom x) := by
  refine tot_induction (P := fun x => (Y.TotalConeMapComponent (π := π) n).hom ((((totMap (Y.zConeNatTrans h)).app π).f n).hom x) =
    (((totMap Y.zX).app π).f n).hom ((Y.TotalConeMapComponent (π := π) n).hom x)) x ?_ ?_
  · intro a b hab y
    rw [totMap_of, KF_of Y hab, KF_of Y hab, totMap_of]
    congr 1
    exact congr((($(NatTrans.congr_app h.z_proj (π.X a))).f b).hom y.2)
  · intro u v hu hv
    simp only [map_add] at hu hv ⊢
    rw [hu, hv]

theorem KF_z_pow (𝔟 : Ideal A) (k : ℕ) (n : ℤ) (x : ((tot Y.ConeFunctor).obj π).X n) :
    (Y.TotalConeMapComponent (π := π) n).hom ((((AdditiveChainMapModIdeal.ofHom ((totMap (Y.zConeNatTrans h)).app π) 𝔟).e n) ^ k) x) =
      (((AdditiveChainMapModIdeal.ofHom ((totMap Y.zX).app π) 𝔟).e n) ^ k) ((Y.TotalConeMapComponent (π := π) n).hom x) := by
  induction k with
  | zero => rfl
  | succ k ih => rw [pow_succ', end_mul_apply, pow_succ', end_mul_apply, ← ih]; exact Y.KF_z h n _

include hip in
theorem KF_map_boundaries {𝔟 : Ideal A} (n : ℤ) (x : ((tot Y.ConeFunctor).obj π).X n) (hx : x ∈ boundary₂ ((tot Y.ConeFunctor).obj π) 𝔟 n) :
    (Y.TotalConeMapComponent (π := π) n).hom x ∈ boundary₂ ((tot Y.X).obj π) 𝔟 n := by
  obtain ⟨u, hu⟩ := (mem_boundaries_iff_exists_sub_differential _ 𝔟 (k := n - 1) (by ring) x).1 hx
  refine (mem_boundaries_iff_exists_sub_differential _ 𝔟 (k := n - 1) (by ring) _).2 ⟨(Y.TotalConeMapComponent (π := π) (n - 1)).hom u, ?_⟩
  have e : dif ((tot Y.X).obj π) (n - 1) n ((Y.TotalConeMapComponent (π := π) (n - 1)).hom u) = (Y.TotalConeMapComponent (π := π) n).hom (dif ((tot Y.ConeFunctor).obj π) (n - 1) n u) := by
    have := Y.KF_d hip (n - 1) u
    rw [show n - 1 + 1 = n by ring] at this
    exact this
  rw [e, ← map_sub]
  exact lin_mem _ hu
end FunctorialDescentData

namespace FunctorialDescentData
variable (Y : FunctorialDescentData A 𝒞 r) (h : Y.Ok)

theorem zConeNatTrans_comp_coneToShiftNatTrans : Y.zConeNatTrans h ≫ Y.coneToShiftNatTrans = Y.coneToShiftNatTrans ≫ Y.zShiftNatTrans := by
  ext V : 2
  exact HomologicalComplex.hom_ext _ _ fun n => rfl

theorem tot_comp_ap {Φ Ψ Θ' : 𝒞 ⥤ Cx A} [Φ.Additive] [Ψ.Additive] [Θ'.Additive] (T : Φ ⟶ Ψ) (T' : Ψ ⟶ Θ') (π : CochainComplex 𝒞 ℤ) (n : ℤ)
    (x : ((tot Φ).obj π).X n) :
    (((totMap (T ≫ T')).app π).f n).hom x = (((totMap T').app π).f n).hom ((((totMap T).app π).f n).hom x) := by
  rw [totMap_comp]; rfl

theorem nilOn_proj {π : CochainComplex 𝒞 ℤ} {w : ℕ} (hw : Within w π) (hip : ∀ a, Y.incl.app (π.X a) ≫ Y.proj.app (π.X a) = 0)
    (GT : ∀ j, 1 ≤ j → ∀ n, Y.TotalComplexProperties h j hw n) :
    ArtinAllFields.EF.BlockStep₂.NilOn (Ideal.span {Y.ϖ}) ((totMap Y.proj).app π) ((totMap Y.zX).app π) := by
  intro j i x hx
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · refine ⟨0, Submodule.mem_sup_right ?_⟩
    rw [pow_zero, Ideal.one_eq_top, Submodule.top_smul]; exact Submodule.mem_top
  have G := GT j hj i
  set ιA := AdditiveChainMapModIdeal.ofHom ((totMap Y.ιN).app π) (Ideal.span {Y.ϖ} ^ j)
  set pA := AdditiveChainMapModIdeal.ofHom ((totMap Y.coneToShiftNatTrans).app π) (Ideal.span {Y.ϖ} ^ j)
  set zDA := AdditiveChainMapModIdeal.ofHom ((totMap Y.zShiftNatTrans).app π) (Ideal.span {Y.ϖ} ^ j)
  set ΨA := AdditiveChainMapModIdeal.ofHom ((totMap (Y.ΨN h)).app π) (Ideal.span {Y.ϖ} ^ j)
  have hp0 : pA.H i (ιA.H i (cls x hx)) = 0 := by
    rw [AdditiveChainMapModIdeal.H_cls, AdditiveChainMapModIdeal.H_cls, cls_eq_zero]
    have : (((totMap Y.coneToShiftNatTrans).app π).f i).hom ((((totMap Y.ιN).app π).f i).hom x) = 0 := by
      rw [← tot_comp_ap, Y.coneIncl_comp_coneToShiftNatTrans, totMap_zero]; rfl
    show (((totMap Y.coneToShiftNatTrans).app π).f i).hom ((((totMap Y.ιN).app π).f i).hom x) ∈ _
    rw [this]; exact Submodule.zero_mem _
  have iP : Inter (pA.H i) ((Y.zT h j π).eH i) (zDA.eH i) := fun c =>
    AdditiveChainMapModIdeal.H_comm (Y.zT h j π) zDA pA pA (fun n y => by
      show (((totMap Y.coneToShiftNatTrans).app π).f n).hom ((((totMap (Y.zConeNatTrans h)).app π).f n).hom y) =
        (((totMap Y.zShiftNatTrans).app π).f n).hom ((((totMap Y.coneToShiftNatTrans).app π).f n).hom y)
      rw [← tot_comp_ap, ← tot_comp_ap, zConeNatTrans_comp_coneToShiftNatTrans]) i c
  have hΘ : ∀ c, (Y.ΘT h j π).H i c = ΨA.H i (pA.H i c) := fun c => by
    obtain ⟨y, hy, rfl⟩ := cls_surj c
    rw [AdditiveChainMapModIdeal.H_cls, AdditiveChainMapModIdeal.H_cls, AdditiveChainMapModIdeal.H_cls]
    exact cls_congr _ (tot_comp_ap Y.coneToShiftNatTrans (Y.ΨN h) π i y)
  obtain ⟨c1, h1, h0⟩ := decomp (G.1 (ιA.H i (cls x hx)))
  have hpc1 : pA.H i c1 = 0 := by
    refine unique ?_ (h1.map iP.sub_one)
    have e : pA.H i c1 = -(pA.H i (ιA.H i (cls x hx) - c1)) := by rw [map_sub, hp0, zero_sub, neg_neg]
    rw [e]; exact (h0.map iP).neg
  have hc1 : c1 = 0 := G.2.2.2 c1 h1 (by rw [hΘ, hpc1, map_zero]; exact IsKilledByPower.zero _)
  rw [hc1, sub_zero] at h0
  obtain ⟨k, hk⟩ := h0
  rw [AdditiveChainMapModIdeal.H_cls] at hk
  obtain ⟨hc', e⟩ := AdditiveChainMapModIdeal.H_pow _ i (Y.zT h j π) k (ιA.cyc hx)
  rw [e, cls_eq_zero] at hk
  have hb := Y.KF_map_boundaries hip i _ hk
  rw [Y.KF_z_pow h, show (ιA.f i) x = (((totMap Y.ιN).app π).f i).hom x from rfl, Y.KF_ι i x] at hb
  refine ⟨k, ?_⟩
  rw [end_pow_f _ (Ideal.span {Y.ϖ} ^ j)]
  exact hb
end FunctorialDescentData

end ArtinAllFieldsProofs.KoszulConeDescent
