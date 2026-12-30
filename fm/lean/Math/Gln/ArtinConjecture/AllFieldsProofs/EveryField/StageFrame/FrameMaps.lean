import Gln.ArtinConjecture.AllFieldsProofs.EveryField.StageFrame.Frame
import Gln.ArtinConjecture.AllFields.EveryField.BlockStep.LawsDefs
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open scoped Classical
namespace ArtinAllFieldsProofs.StepFrameModP
open ArtinAllFields ArtinAllFields.Zeta ArtinAllFields.Zeta.FrameConstruction Ch ArtinAllFields.Cx CategoryTheory
open scoped ArtinAllFields.CyclicPatchedModules
open CyclicPatchedModules (mat Cap capDeg)
open ArtinAllFields.EF.BlockStep₂ (BoundarySequence Maps)
attribute [local instance] Setup1.ring₂ Setup1.alg₂

section
variable {A ι : Type} [CommRing A] {r : ℕ} {Y : BoundarySequence A} (Φ : Maps r Y) (p : ℕ) (𝔟 : Ideal A) (g : ℤ) (Z : Y.E ⟶ Y.E)
  (dZ : Fin (r + 1) → (Y.E ⟶ Y.E)) (op : ι → Y.SequenceOperator) (own : Set ι)

structure CoreM : Prop where
  split : CyclicPatchedModules.IsSplit Y.incl Y.proj
  augmentation_compatibility : CyclicPatchedModules.IsChainMapMod 𝔟 g Φ.aug
  Theta_isChainMap : CyclicPatchedModules.IsChainMapMod 𝔟 g Φ.Θ
  m_isChainMap : CyclicPatchedModules.IsChainMapMod 𝔟 (-g - r) Φ.m
  iZero_isChainMap : CyclicPatchedModules.IsChainMapMod 𝔟 (-g - r) Φ.i₀
  cap_isChainMap : ∀ c, CyclicPatchedModules.IsChainMapMod 𝔟 (capDeg c) (Φ.capB c) ∧ CyclicPatchedModules.IsChainMapMod 𝔟 (capDeg c) (Φ.capW c) ∧ CyclicPatchedModules.IsChainMapMod 𝔟 (capDeg c) (Φ.capX c)
  cap_incl : ∀ c, CyclicPatchedModules.Null 𝔟 (capDeg c) (Φ.capW c ∘[0] mat Y.incl - mat Y.incl ∘[capDeg c] Φ.capB c)
  cap_proj : ∀ c, CyclicPatchedModules.Null 𝔟 (capDeg c) (Φ.capX c ∘[0] mat Y.proj - mat Y.proj ∘[capDeg c] Φ.capW c)
  Θ_incl : CyclicPatchedModules.Null 𝔟 g (Φ.Θ ∘[0] mat Y.incl - mat Z ∘[g] Φ.aug)
  proj_m : CyclicPatchedModules.Null 𝔟 (-g - r) (mat Y.proj ∘[-g - r] Φ.m - Φ.i₀)
  i₀_Z : CyclicPatchedModules.Null 𝔟 (-g - r) (Φ.i₀ ∘[0] mat Z)
  mirror : ∀ η, CyclicPatchedModules.deg η = r → CyclicPatchedModules.Null 𝔟 0 (Φ.Θ ∘[r] CyclicPatchedModules.word Φ.capW η ∘[-g - r] Φ.m - ∑ a, CyclicPatchedModules.alt (some a :: η) • mat (dZ a))
  root : ∀ b, Φ.c b ^ (p - 1) - 1 ∈ 𝔟
  op_aug : ∀ ν, CyclicPatchedModules.Inter 𝔟 g Φ.aug (op ν).B (Φ.c false • (op ν).E)
  op_capB : ∀ ν c, CyclicPatchedModules.Inter 𝔟 (capDeg c) (Φ.capB c) (op ν).B (op ν).B
  op_i₀ : ∀ ν ∈ own, CyclicPatchedModules.Inter 𝔟 (-g - r) Φ.i₀ (Φ.c true • (op ν).E) (op ν).X
  op_capX : ∀ ν ∈ own, ∀ c, CyclicPatchedModules.Inter 𝔟 (capDeg c) (Φ.capX c) (op ν).X (op ν).X
end

variable {p n q r : ℕ} [Fact p.Prime] {K A : Type} [Field K] [NumberField K] [CommRing A] [Algebra ℤ_[p] A]
  {X : Side p K} {S : Set (Pl K)}

theorem exists_bdry' {R R' : Type} [CommRing R] [Algebra ℤ_[p] R] [CommRing R'] [Algebra ℤ_[p] R'] {φ : R →+* R'} {κ : X.KroneckerData R} {κ' : X.KroneckerData R'}
    (e : IsKroneckerKernelImage φ κ κ') (nil : IsNilpotent (p : R)) (S : Set (Pl K)) (n : ℕ) (b : Bool) :
    ∃ c : Rˣ, (c : R) ^ (p - 1) - 1 ∈ Ideal.span {(p : R)} ∧ HasBdry κ' S n b (φ c) := by
  obtain ⟨c, hc, k⟩ := boundary_map κ nil n b
  obtain ⟨u, k⟩ := k R' ⟨φ, alg_map nil φ⟩ κ' fun N => funext₂ (e N N)
  refine ⟨Units.map (algebraMap ℤ_[p] R).toMonoidHom u * c, ?_, ?_⟩
  · have h1 : ((u : ℤ_[p]) ^ (p - 1) - 1) ∈ Ideal.span {(p : ℤ_[p])} := by
      rw [← PadicInt.maximalIdeal_eq_span_p, ← PadicInt.ker_toZMod, RingHom.mem_ker, map_sub, map_pow, map_one, sub_eq_zero]
      exact ZMod.pow_card_sub_one_eq_one ((u.isUnit.map PadicInt.toZMod).ne_zero)
    obtain ⟨t, ht⟩ := Ideal.mem_span_singleton.1 h1
    obtain ⟨s, hs⟩ := hc
    have e1 : Ideal.Quotient.mk (Ideal.span {(p : R)}) (c : R) = 1 := by
      rw [← sub_eq_zero, ← map_one (Ideal.Quotient.mk _), ← map_sub, Ideal.Quotient.eq_zero_iff_mem, hs]
      exact Ideal.mul_mem_right _ _ (Ideal.subset_span rfl)
    have e2 : Ideal.Quotient.mk (Ideal.span {(p : R)}) (algebraMap ℤ_[p] R u) ^ (p - 1) = 1 := by
      rw [← map_pow, ← sub_eq_zero, ← map_one (Ideal.Quotient.mk _), ← map_sub, Ideal.Quotient.eq_zero_iff_mem, ← map_pow,
        ← map_one (algebraMap ℤ_[p] R), ← map_sub, ht, map_mul, map_natCast]
      exact Ideal.mul_mem_right _ _ (Ideal.subset_span rfl)
    rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_pow, map_one, sub_eq_zero, Units.val_mul, map_mul, mul_pow, e1, one_pow, mul_one]
    simpa using e2
  · change HasBdry κ' S n b (φ (algebraMap ℤ_[p] R u * c))
    rw [map_mul, alg_map nil, ← Algebra.smul_def]; exact k S

variable [NeZero q] {κ : X.KroneckerData A} {H : Hyp n A X S} {δ : (Af K)ˣ →* Aˣ} {τ : Fin (r + 1) → Chr q K} {ψ : Fin (r + 1) → Chr p K}
  {G : Given K A} {P : Setup1 κ H δ τ ψ G.b}

namespace FrameMapLifts
variable (D : FrameMapLifts G P)

abbrev frameSequence : BoundarySequence A := ⟨G.E, D.k.B false, D.k.W, G.Y, D.k.incl false, D.k.proj⟩

theorem classOperator_comm_incl {la : (Af K)ˣ → A} (cl : IsClassFn S la) : (D.k.oB false).Z S la ≫ D.k.incl false = D.k.incl false ≫ D.k.oW.Z S la := by
  have lev := D.m₀.ok.lev
  have z := (ord_high D.m₀.ok .univ).std κ (cls_mul D.m₀.tY.cls le_rfl cl)
  exact (((D.m₀.tB false).zeta lev le_rfl cl).seq (D.m₀.incl false)).ext ((D.m₀.incl false).seq (D.m₀.tW.zeta lev le_rfl cl))
    ((comm_endIn D.m₀.ok _).zeta z le_rfl)

theorem classOperator_comm_proj {la : (Af K)ˣ → A} (cl : IsClassFn S la) : D.k.oW.Z S la ≫ D.k.proj = D.k.proj ≫ G.oY.Z S la := by
  have lev := D.m₀.ok.lev
  have z := (ord_high D.m₀.ok .univ).std κ (cls_mul D.m₀.tY.cls le_rfl cl)
  exact ((D.m₀.tW.zeta lev le_rfl cl).seq D.m₀.proj).ext (D.m₀.proj.seq (D.m₀.tY.zeta lev le_rfl cl)) ((comm_res D.m₀.ok (Set.subset_univ _)).zeta z le_rfl)

def classFunctionSequenceOperator (ν : {la : (Af K)ˣ → A // IsClassFn S la}) : D.frameSequence.SequenceOperator :=
  ⟨G.oE.Z S (bdLetter κ S G.χ ν.1), (D.k.oB false).Z S ν.1, D.k.oW.Z S ν.1, G.oY.Z S ν.1, D.classOperator_comm_incl ν.2, D.classOperator_comm_proj ν.2⟩

end FrameMapLifts

namespace FrameMapLifts
variable (D : FrameMapLifts G P)

theorem core (hb : G.b = true) : ∃ Φ : Maps r D.frameSequence, CoreM Φ p (.span {(p : A)}) (deg K * n : ℕ) (G.oE.Z S fun x => (G.χ x⁻¹ : A))
    (fun a => G.oE.Z S fun x => ((ψ a x).toAdd.val : A) * G.χ x⁻¹) D.classFunctionSequenceOperator .univ := by
  have nil := D.m₀.ok.nil
  have lev := D.m₀.ok.lev
  obtain ⟨ω, J, I⟩ := D.base
  obtain ⟨cf, rf, bf⟩ := exists_bdry' P.k₂ nil S n (false == G.b)
  obtain ⟨κ', kk⟩ := exists_isKroneckerKernelImage P.κ₂ D.m₂.ok.nil (algebraMap _ (Cyc P.R₂ q))
  obtain ⟨ct, rt, bt⟩ := exists_bdry' (φ := (algebraMap _ (Cyc P.R₂ q)).comp P.φ₂) (κ := κ) (κ' := κ')
    (fun _ _ _ _ => by rw [kk, P.k₂]; rfl) nil S n G.b
  have cl1 : IsClassFn S (fun _ : (Af K)ˣ => (1 : A)) := cls_map (cls_eps X lev nil) fun _ => (1 : A)
  have hZ : (fun x : (Af K)ˣ => (1 : A) * ↑(G.χ x⁻¹)) = fun x => ↑(G.χ x⁻¹) := funext fun _ => one_mul _
  have L₁ := D.m₂.letter nil cl1 (fun x => (eps p .univ P.R₂ x⁻¹ : P.R₂)) fun x => by rw [map_one, one_mul]
  have L₀ := D.m₂.letter nil cl1 1 fun x => by rw [map_one, one_mul, eps_one X P.modp.ch, Units.val_one, Pi.one_apply]
  rw [hZ] at L₁ L₀
  refine ⟨⟨D.aug false, D.Θ, D.mm, D.i₀, D.capB false, D.capW, D.capY, fun b => if b then (ct : A) else (cf : A)⟩,
    D.m₀.isSplit (P.q₂.goodHigh _).good.1, (D.rep_augmentation false).isChainMap_of_rep ((hom_aug D.m₂.ok _).smul D.m₂.E.dg _),
    D.rΘ.isChainMap_of_rep (isHom_theta D.m₂.ok (isKernel P.κ₂ _ _)).2, D.rm.isChainMap_of_rep D.hm, D.ri.isChainMap_of_rep I.hom,
    fun c => ⟨(D.rB false c).isChainMap_of_rep (P.modp.hom_edgeCap (D.hB false) c), (D.rW c).isChainMap_of_rep (P.modp.hom_cap D.hW c), (D.rY c).isChainMap_of_rep (P.modp.hom_cap D.hY c)⟩,
    fun i => ((D.rW i).comp (D.m₂.incl false)).null ((D.m₂.incl false).comp (D.rB false i)) (P.modp.cap_endIn (D.hB false) D.hW i).symm,
    fun i => ((D.rY i).comp D.m₂.proj).null (D.m₂.proj.comp (D.rW i)) (P.modp.cap_res D.hW D.hY i).symm,
    ?_, ?_, ?_, fun η e => ?_, fun b => ?_, fun ν => ?_, fun ν c => ?_, fun ν _ => ?_, fun ν _ c => ?_⟩
  · exact (D.rΘ.comp (D.m₂.incl false)).null (L₁.comp (D.rep_augmentation false)) ((D.edge false).congr (fun _ => rfl) fun x => by simp [hb])
  · exact (D.m₂.proj.comp D.rm).null D.ri (.refl _)
  · exact (D.ri.comp L₀).null₀ (I.down P.κ₂)
  · have hw := Rep.word D.rW η
    rw [e] at hw
    have dz (a) := (D.m₂.letter nil (cls_map (P.modp.basis.cls a) fun y => (y.toAdd.val : A)) (fun x => ((ψ a x).toAdd.val : P.R₂)) fun x => by
      rw [eps_one X P.modp.ch, Units.val_one, mul_one, map_natCast]).zsmul (CyclicPatchedModules.alt (some a :: η))
    exact ((D.rΘ.comp hw).comp D.rm).null (.sum .univ dz) (D.mirror η e)
  · cases b
    · simpa using rf
    · simpa using rt
  · have c₀ := cls_mul D.m₂.tY.cls le_rfl ν.2
    exact (D.rep_augmentation false).inter ((D.m₂.tB false).zeta lev le_rfl ν.2) ((D.m₂.bd nil P.k₂ lev le_rfl ν.2).hsmul (cf : A))
      (((aug_zeta D.m₂.ok bf lev le_rfl (cls_map c₀ P.φ₂)).smul D.m₂.E.dg (D.c false).val).congr (fun _ => rfl) fun x => by
        simp only [LinearMap.smul_apply, map_smul]; exact smul_comm _ _ _)
  · have c₂ := cls_map (cls_mul D.m₂.tY.cls le_rfl ν.2) P.φ₂
    exact (D.rB false c).inter ((D.m₂.tB false).zeta lev le_rfl ν.2) ((D.m₂.tB false).zeta lev le_rfl ν.2)
      (((P.modp.quo _).goodEdge _).cap_zeta P.modp.cyc (D.hB false c) P.κ₂ c₂).symm
  · have c₂ := cls_map (cls_mul D.m₂.tY.cls le_rfl ν.2) P.φ₂
    exact D.ri.inter ((D.m₂.bd nil P.k₂ lev le_rfl ν.2).hsmul (ct : A)) (D.m₂.tY.zeta lev le_rfl ν.2) (I.zeta kk (c := P.φ₂ ct) bt c₂).symm
  · have c₂ := cls_map (cls_mul D.m₂.tY.cls le_rfl ν.2) P.φ₂
    exact (D.rY c).inter (D.m₂.tY.zeta lev le_rfl ν.2) (D.m₂.tY.zeta lev le_rfl ν.2) (((P.modp.quo _).goodHigh _).cap_zeta P.modp.cyc (D.hY c) P.κ₂ c₂).symm

end FrameMapLifts
end ArtinAllFieldsProofs.StepFrameModP
