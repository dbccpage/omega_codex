import Gln.ArtinConjecture.AllFields.Complexes.OrdinaryChains.Conjugation.Pullback
import Gln.ArtinConjecture.AllFields.Complexes.OrdinaryChains.Conjugation.Coefficients
import Gln.ArtinConjecture.AllFields.Complexes.OrdinaryChains.Conjugation.KernelClass
import Gln.ArtinConjecture.AllFields.Complexes.OrdinaryChains.Zeta
import Gln.ArtinConjecture.AllFields.Chains.ToCochainComplex
import Gln.ArtinConjecture.AllFields.PatchedComplexes.Frames.GradedMapCalculus
noncomputable section
open scoped Classical
namespace ArtinAllFields.Cx.StageConjugation
open Ch Lc Function
open scoped SphereSpectrum.EquivariantOperator
open SphereSpectrum.EquivariantOperator (adelicGeneralLinearMap_bijective generalLinearEmbeddingMap_bijective mat_bij galPt)
variable {p N : ℕ} {K R W G : Type} [Field K] [NumberField K] [CommRing R] [AddCommGroup W] [Module R W] [Group G] [MulSemiringAction G K] {X : Side p K}
  {S : Set (Pl K)} (σ : G)

def fx : FibreVertex₂ K N → FibreVertex₂ K N := Vx.map (generalLinearEmbeddingMap (gal K σ)) ((subspaceBaseChange (gal K σ)).prodMap .id)

theorem bijective_fx : Bijective (fx (K := K) (N := N) σ) := by
  refine bijective_iff_has_inverse.2 ⟨fx σ⁻¹, fun _ => ?_, fun _ => ?_⟩ <;> ext1 <;> simp [fx, Set.image_image, Prod.map]

theorem flagConj_smul (γ : GeneralLinearOver K N) (v : FibreVertex₂ K N) : fx σ (γ • v) = generalLinearEmbeddingMap (gal K σ) γ • fx σ v :=
  Vx.ext (map_mul (generalLinearEmbeddingMap (gal K σ)) γ v.g) (Set.image_comm fun x => Prod.ext (FieldEmbedding.subspaceBaseChange_move _ γ x.1) rfl)

theorem mem_flag_flagConj {v : FibreVertex₂ K N} {F i} : (subspaceBaseChange (gal K σ) F, i) ∈ (fx σ v).fl ↔ (F, i) ∈ v.fl := ((sub_bij σ).1.prodMap injective_id).mem_set_image (a := (F, i))

theorem finrank_gal (F : CoordSubspace K N) : Module.finrank K (subspaceBaseChange (gal K σ) F) = Module.finrank K F :=
  congrArg Cardinal.toNat (rank_eq_of_equiv_equiv (M := F) (M₁ := subspaceBaseChange (gal K σ) F) (gal K σ)
    ⟨(MulAction.toPerm σ).subtypeEquiv (p := (· ∈ F)) (q := (· ∈ subspaceBaseChange (gal K σ) F)) fun _ => (FieldEmbedding.comp_mem_subspaceBaseChange (gal K σ)).symm,
      fun x y => Subtype.ext (smul_add σ x.1 y.1)⟩
    (MulAction.bijective σ) fun r x => Subtype.ext (funext fun j => smul_mul' σ r (x.1 j))).symm

theorem pairUp_gal (v : FibreVertex₂ K N × SubspaceFlagVertex K N) : pairUp (v.map (fx σ) (vertexEmbeddingMap (gal K σ))) = kx σ (pairUp v) := by
  have b := (sub_bij (K := K) (N := N) σ).prodMap (sub_bij (K := K) (N := N) σ)
  refine Vx.ext rfl (Set.ext (b.2.forall.2 fun ⟨F, F'⟩ => .trans (b := (F, F') ∈ (pairUp v).fl) (and_congr ?_ (or_congr (sub_bot σ) (or_congr (sub_top σ) (sub_bij σ).1.mem_set_image)))
    (b.1.mem_set_image (s := (pairUp v).fl) (a := (F, F'))).symm))
  exact (mem_flag_flagConj σ).trans (iff_of_eq (congrArg (fun n => (F, n) ∈ v.1.fl) (finrank_gal σ F')))

theorem forget_gal (v : FibreVertex₂ K N × SubspaceFlagVertex K N) : forget (v.map (fx σ) (vertexEmbeddingMap (gal K σ))) = vertexEmbeddingMap (gal K σ) (forget v) := Vx.ext rfl (Set.image_comm fun _ => rfl)

def move (Ψ' Ψ : OrdinaryCoefficientSystem N K R W) : Ψ'.Ch →ₗ[R] Ψ.Ch := Ψ'.map Ψ (vertexEmbeddingMap (gal K σ)) (tr σ⁻¹)

variable [Fact p.Prime] [Algebra ℤ_[p] R]

variable (X S) in
structure Takes (δ' δ : Fin N → (Af K)ˣ →* Rˣ) : Prop extends Keeps X S σ where
  chr : ∀ k x, δ k (ideleMap (gal K σ) x) = δ' k x

variable {σ}

theorem Keeps.fund [NeZero N] (h : Keeps X S σ) :
    (fib K N N).IsFund (dimX K N) X.latAct X.good fun a t => X.fund N N (a.map (Set.image (adelicGeneralLinearMap (gal K σ)))) (t.map (fx σ)) := by
  have sh {t : List (FibreVertex₂ K N)} {F i} : Shares (t.map (fx σ)) (subspaceBaseChange (gal K σ) F, i) ↔ Shares t (F, i) := by simp only [Shares, List.forall_mem_map, mem_flag_flagConj]
  exact fund_comap (X.isFund N N) (.ofBijective _ (generalLinearEmbeddingMap_bijective σ)) (.ofBijective _ (bijective_fx σ)) (flagConj_smul σ)
    (fun t => forall₃_congr fun _ _ _ => (sub_bij σ).2.exists.trans (exists_congr fun _ => sh))
    (fun t => (sub_bij σ).2.exists.trans (exists_congr fun _ => ((sub_bot σ).not.and sh).or ((sub_top σ).not.and sh))) (adelicGeneralLinearMap_bijective σ).1.image_injective h.latAct h.good

open CategoryTheory in
theorem inter_of {Y Y' : CyclicPatchedModules.Cx R} {f : Y ⟶ Y'} {a b} (H : Homotopy (a ≫ f) (f ≫ b)) : CyclicPatchedModules.Inter ⊥ 0 (CyclicPatchedModules.mat f) a b := fun i j e => by
  obtain rfl : i = j := by omega
  have c := H.comm i
  rw [dNext_eq (i' := i + 1) _ rfl, prevD_eq (j' := i - 1) _ (sub_add_cancel i 1)] at c
  refine ⟨(H.hom _ _).hom, (H.hom _ _).hom, ?_⟩
  have m (g : Y ⟶ Y') : CyclicPatchedModules.mat g i i = (g.f i).hom := by simp
  rw [← CyclicPatchedModules.mat_comp, ← CyclicPatchedModules.mat_comp, Pi.sub_apply, Pi.sub_apply, m, m, c]; simp [CyclicPatchedModules.dif]

namespace Takes
variable {δ' δ : Fin N → (Af K)ˣ →* Rˣ} (h : Takes X S σ δ' δ) (𝓘 : Types)
variable (W)
include h
set_option quotPrecheck false
local notation "𝐂" δ:max => X.ord S δ (X.allow S 𝓘) W

theorem symm : Takes X S σ⁻¹ δ δ' := ⟨h.inv, fun k x => (h.chr k _).symm.trans (congrArg _ (Units.ext (by simp)))⟩

theorem map : Sys.IsMap (𝐂 δ') (𝐂 δ) (generalLinearEmbeddingMap (gal K σ)) (vertexEmbeddingMap (gal K σ)) (tr σ⁻¹) := h.isMap (fun _ => h.inv.ps h.symm.chr) 𝓘

theorem isHom : IsHom 0 (move σ (𝐂 δ') (𝐂 δ)) := (h.map W 𝓘).isHom X.valid_sys X.valid_sys

theorem move_of (s f) : move σ (𝐂 δ') (𝐂 δ) (Sys.of _ s f) = Sys.of _ (s.map (vertexEmbeddingMap (gal K σ))) (tr σ⁻¹ f) := by
  by_cases m : f ∈ X.ps W S δ'
  · exact (h.map W 𝓘).map_of m
  · rw [Sys.of_eq_zero (.inr (.inl m)), map_zero, Sys.of_eq_zero (.inr (.inl fun k => m (by simpa using h.ps h.chr k)))]

theorem comp : move σ⁻¹ (𝐂 δ) (𝐂 δ') ∘ₗ move σ (𝐂 δ') (𝐂 δ) = .id := Sys.hom_ext fun s _ f _ => by
  rw [LinearMap.comp_apply, h.move_of W 𝓘, h.symm.move_of W 𝓘]; simp [comp_def]

theorem move_hecke (lev : IsLev p S) {v} (hv : v ∉ S) (i) : move σ (𝐂 δ') (𝐂 δ) ∘ₗ hecke (below (gal K σ) v) i _ = hecke v i _ ∘ₗ move σ _ _ :=
  Sys.hom_ext fun s ne f m => by
    have k := (h.map W 𝓘).sub s ne f m
    have a := X.isSupp_allow (𝓘 := 𝓘) lev
    have hw := mt (h.mem_S v).1 hv
    simp only [LinearMap.comp_apply, hecke]
    rw [(X.isMap_hecke lev hw a i).map_of m, h.move_of W 𝓘, h.move_of W 𝓘, (X.isMap_hecke lev hv a i).map_of k, h.inv.hecke lev hw i m]; simp

theorem move_zeta [NeZero N] (lev : IsLev p S) (nil : IsNilpotent (p : R)) {c : Ker N N K R} (hc : X.IsKernel c) {w} (st : KeepsKer X σ c w) : ∃ u : ℤˣ, ∀ la, IsClassFn S la →
    Htpy R 0 ⇑(move σ (𝐂 δ') (𝐂 δ) ∘ₗ X.zeta S c (la ∘ ideleMap (gal K σ)) _) fun x => (w * (u : ℤ)) • X.zeta S c la _ (move σ _ _ x) := by
  obtain ⟨hc', ex⟩ := st
  have F := h.fund (N := N)
  obtain ⟨u, sg⟩ := pull_sign R (GeneralLinearOver K N) (SubspaceFlagVertex K N) (GA K N → W) W (Pt N N K) (X.isFund N N) F
  refine ⟨u, fun la cl => ?_⟩
  have mk {la} (cl : IsClassFn S la) δ := ((Side.isStdZ lev nil hc cl).isTransfer (π := X.principalSeriesAt W S δ) le_rfl (X.isSupp_allow (𝓘 := 𝓘) lev)).toShape.isTr
  have T := mk cl δ
  have T' := mk (IsClassFn.comp_ideleMap (gal K σ) S (h.stable.symm ▸ cl)) δ'
  have a := T'.htpy_zero (g := dimX K N) (c := (-w : R) • kerGal σ c + c) (by simpa only [one_mul] using! Kron.AffineCocycles.cochain_comb hc'.1 hc.1 (-w) 1) ex
  rw [T'.linear hc'.1 hc.1, T'.eq_comp hc'.1, sub_self] at a
  have C := T'.isCocycle (g := dimX K N) hc'
  have b := (((sg T'.pull).left (C.isHom T'.valid X.valid_sys)).cast (add_neg_cancel _)).smul X.valid_sys.isDifferentialGraded₂ (w : R)
  have co := C.1.isCo T'.valid X.valid_sys (Sys.isCo_of _)
  have eq := congrArg (move σ (𝐂 δ') (𝐂 δ) ∘ₗ ·) (T'.pull.isCo F.1 co).2
  replace eq := Eq.trans (a := X.zeta S c la (𝐂 δ) ∘ₗ move σ (𝐂 δ') _) (Sys.hom_ext fun s ne f m => ?_) eq
  · refine ((a.add b).left (h.isHom W 𝓘)).congr fun x => ?_
    rw [show X.zeta S c la _ (move σ _ _ x) = _ from LinearMap.congr_fun eq x]
    simp only [LinearMap.add_apply, LinearMap.smul_apply, LinearMap.comp_apply, comp_apply, Pi.zero_apply, zero_add]
    simp only [neg_smul, neg_add_cancel_comm, map_smul, mul_smul]; rfl
  have k := (h.map W 𝓘).sub s ne f m
  simp only [LinearMap.comp_apply]
  rw [(T'.pull.isCo F.1 co).1.desc_of m, T'.pull.map_pull F.1 m _ fun r => (co.lin r).zero, h.move_of W 𝓘]
  refine ((T.isCo hc.1 (Sys.isCo_of _)).desc_of k).trans ?_
  rw [Side.transfer_eq_pull]
  refine pull_iso T.pull (X.isFund N N).1 (bijective_fx σ) (generalLinearEmbeddingMap_bijective σ).2 (flagConj_smul σ) k ((T.isCap hc.1).isCo T.valid X.valid_sys (Sys.isCo_of _)) fun v t r =>
    .trans ?_ (h.move_of W 𝓘 _ _).symm
  simp only [cup, ← List.map_take, ← List.map_drop, List.length_map, Prod.map_id, List.map_id]
  refine congrArg₂ _ (by simp only [List.map_map, comp_def, forget_gal]) (funext ((adelicGeneralLinearMap_bijective σ).2.forall.2 fun a => ?_))
  rw [tr, SphereSpectrum.EquivariantOperator.adelicGeneralLinearMap_galois_mul, inv_mul_cancel, gal_one, adelicGeneralLinearMap_id, push, ← integ_image (mat_bij σ).2]
  refine congrArg₂ integ (funext fun U => by simp only [kerGal, List.map_map, comp_def, pairUp_gal]) (funext fun y => ?_)
  change Pl.coef _ _ _ _ _ (galPt σ (a, y)) = _
  simp only [Pl.coef, h.zetaKernel_galois (Side.isStdZ lev nil hc cl) k, List.map_map, comp_def, h.zetaLattice_galois, tr_tr, inv_mul_cancel, tr_one]

theorem equiv [NeZero N] (lev : IsLev p S) (nil : IsNilpotent (p : R)) {c : Ker N N K R} (hc : X.IsKernel c) {w} (st : KeepsKer X σ c w) {Ψ' Ψ : OrdinaryCoefficientSystem N K R W}
    (e' : Ψ' = 𝐂 δ') (e : Ψ = 𝐂 δ) (D' : IsDifferentialGraded R Ψ'.Ch) (D : IsDifferentialGraded R Ψ.Ch) : ∃ (f : HomotopyEquiv D'.cx D.cx) (u : ℤˣ),
    (∀ la, IsClassFn S la →
      CyclicPatchedModules.Inter ⊥ 0 (CyclicPatchedModules.mat f.hom) (D'.toHom D' (X.zeta S c (la ∘ ideleMap (gal K σ)) _)) ((w * (u : ℤ)) • D.toHom D (X.zeta S c la _))) ∧
    ∀ v ∉ S, ∀ i, CyclicPatchedModules.Inter ⊥ 0 (CyclicPatchedModules.mat f.hom) (D'.toHom D' (hecke (below (gal K σ) v) i _)) (D.toHom D (hecke v i _)) := by
  subst e e'
  obtain ⟨u, z⟩ := h.move_zeta W 𝓘 lev nil hc st
  have a := h.isHom W 𝓘
  have b := h.symm.isHom W 𝓘
  have su := X.isSupp_allow (𝓘 := 𝓘) lev
  refine ⟨.ofIso ⟨D'.toHom D (move σ _ _), D.toHom D' (move σ⁻¹ _ _), ?_, ?_⟩, u, fun la cl => ?_, fun v n i => CyclicPatchedModules.inter_mat (φ := D'.toHom D (move σ _ _)) ?_⟩
  · rw [← IsDifferentialGraded.toHom_comp _ _ _ a b, h.comp W 𝓘, IsDifferentialGraded.toHom_id]
  · rw [← IsDifferentialGraded.toHom_comp _ _ _ b a, ← IsDifferentialGraded.toHom_id, ← h.symm.comp W 𝓘, inv_inv]
  · have k {la} (cl : IsClassFn S la) δ : IsHom 0 (X.zeta S c la (𝐂 δ)) := by
      have := ((Side.isStdZ lev nil hc cl).isTransfer (π := X.principalSeriesAt W S δ) le_rfl su).isHom (g := dimX K N) hc
      rwa [sub_self] at this
    exact inter_of (f := D'.toHom D (move σ _ _)) (Nonempty.some <| D'.homotopy D (z la cl)
      (fun i x => (D'.val_toHom D a _).trans (congrArg _ (D'.val_toHom D' (k (IsClassFn.comp_ideleMap (gal K σ) S (h.stable.symm ▸ cl)) δ') x)))
      fun i x => by rw [← D'.val_toHom D a, ← D.val_toHom D (k cl δ), ← map_smul]; rfl)
  · have k δ : IsHom 0 (hecke (N := N) (R := R) v i (𝐂 δ)) := (X.isMap_hecke lev n su i).isHom X.valid_sys X.valid_sys
    rw [← IsDifferentialGraded.toHom_comp _ _ _ a (k δ), ← h.move_hecke W 𝓘 lev n]
    exact (IsDifferentialGraded.toHom_comp _ _ _ ((X.isMap_hecke lev (mt (h.mem_S v).1 n) su i).isHom X.valid_sys X.valid_sys) a).symm

end ArtinAllFields.Cx.StageConjugation.Takes
