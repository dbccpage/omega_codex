import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.BaseChange
import Gln.ArtinConjecture.AllFieldsProofs.BlockStep.HomologyModel.Defs
import Gln.ArtinConjecture.AllFieldsProofs.BlockStep.HomologyModel.FaithfulLinearAlgebra
import Gln.ArtinConjecture.AllFieldsProofs.BlockStep.HomologyModel.FaithfulProducts
import Gln.ArtinConjecture.AllFieldsProofs.BlockStep.HomologyModel.FaithfulStage
noncomputable section
namespace ArtinAllFields.EF.BlockStep₂.PatchedLaws
open CategoryTheory _root_.ArtinAllFields.Cx Sh ArtinAllFieldsProofs.StageRingChange TensorProduct
open ArtinSoluble (Iwasawa)
variable {S A O J : Type} [CommRing S] [CommRing A] [CommRing O] {h : ℕ}

theorem evp_mem_ker_smul_top {𝔅 : Type} [Ring 𝔅] [Algebra A 𝔅] (x : S →+* A) (π : A →+* O) (a : Matrix (Fin h) (Fin h) S →+* 𝔅) (lin : ∀ c M, a (c • M) = x c • a M) (γ : A)
    (m : J → Matrix (Fin h) (Fin h) S) {P} (z : evalWords π (fun ν => π γ • (π.comp x).mapMatrix (m ν)) P = 0) : evalWords id (fun ν => γ • a (m ν)) P ∈ RingHom.ker π • (⊤ : Submodule A 𝔅) := by
  have word {A 𝔅 : Type} [CommRing A] [Ring 𝔅] [Algebra A 𝔅] (a : Matrix (Fin h) (Fin h) S →+* 𝔅) (γ : A) (w : List J) :
      (w.map fun ν => γ • a (m ν)).prod = γ ^ w.length • a (w.map m).prod := by
    induction w with
    | nil => simp
    | cons _ _ e => simp only [List.map_cons, List.prod_cons, e, map_mul, smul_mul_smul_comm, List.length_cons, pow_succ']
  obtain ⟨b, e⟩ : ∃ b : Fin h × Fin h → 𝔅, ∀ M, a M = ∑ u, x (M u.1 u.2) • b u := ⟨fun u => a (.single u.1 u.2 1), fun M => by
    simp only [← lin, ← map_sum, Fintype.sum_prod_type, Matrix.smul_single, smul_eq_mul, mul_one, ← Matrix.matrix_eq_sum_single]⟩
  simp only [evalWords, word, Finsupp.sum] at z ⊢
  simp only [e, Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  refine sum_mem fun u _ => ?_
  rw [← Finset.sum_smul]
  exact Submodule.smul_mem_smul (by simpa [Matrix.sum_apply] using congrFun₂ z u.1 u.2) trivial

section
open FaithfulProd
variable {I : Type} [DecidableEq I] {R : I → Type} [∀ q, CommRing (R q)] {ι : I → Type} {M N M' N' M'' N'' : ModuleCat.{0} (∀ q, R q)}

variable (ι M N) in
structure Cop where
  P : ∀ q, ModuleCat.{0} (R q)
  e : M ≃ₗ[∀ q, R q] ∀ q, P q
  e' : N ≃ₗ[∀ q, R q] ∀ q, ι q →₀ P q

variable (a : Cop ι M N) (b : Cop ι M' N') (c : Cop ι M'' N'')

def cop : (M →ₗ[∀ q, R q] M') →ₗ[∀ q, R q] N →ₗ[∀ q, R q] N' := (a.e'.symm.arrowCongr b.e'.symm).toLinearMap ∘ₗ tlL ι ∘ₗ (a.e.arrowCongr b.e).toLinearMap

theorem cop_apply (u) : cop a b u = a.e'.symm.arrowCongr b.e'.symm (tl ι (a.e.arrowCongr b.e u)) := rfl

theorem cop_comp (u v) : cop b c u ∘ₗ cop a b v = cop a c (u ∘ₗ v) := by
  simp only [cop_apply, ← LinearEquiv.arrowCongr_comp, ← tl_map_comp]

theorem cop_sub (u v) : cop a b (u - v) = cop a b u - cop a b v := (cop a b).map_sub u v
theorem cop_smul (r : ∀ q, R q) (u) : cop a b (r • u) = r • cop a b u := (cop a b).map_smul r u

theorem cop_id : cop a a .id = .id := by
  rw [cop_apply, show a.e.arrowCongr a.e .id = .id from a.e.conj_id, copiesMap_id]; exact a.e'.symm.conj_id

variable (ι) in
def Copies {Y Y' : ArtinAllFields.OperatorCalculus.Cx (∀ q, R q)} (z : J → (Y ⟶ Y)) (z' : J → (Y' ⟶ Y')) : Prop := ∃ c : ∀ k, Cop ι (Y.X k) (Y'.X k),
  (∀ i j, cop (c i) (c j) (Y.d i j).hom = (Y'.d i j).hom) ∧ ∀ ν i, cop (c i) (c i) ((z ν).f i).hom = ((z' ν).f i).hom

set_option maxHeartbeats 800000 in
attribute [local irreducible] cop in
theorem Copies.null {Y Y' : ArtinAllFields.OperatorCalculus.Cx (∀ q, R q)} {z : J → (Y ⟶ Y)} {z' : J → (Y' ⟶ Y')} (co : Copies ι z z') (x : (∀ q, R q) →+* A) (π : A →+* O) {γ : ∀ q, R q} {γ' : A} (inv : x γ * γ' = 1)
    {s : ∀ i, Y.X i →ₗ[∀ q, R q] Fin h → ∀ q, R q} {t : ∀ i, (Fin h → ∀ q, R q) →ₗ[∀ q, R q] Y.X i} {B : ℤ → Module.End (∀ q, R q) (Fin h → ∀ q, R q)} (hs : ∀ i, B i ∘ₗ s i = s i)
    (sd : ∀ i, s (i + 1) ∘ₗ (Y.d i (i + 1)).hom ∈ (RingHom.ker π).comap x • (⊤ : Submodule (∀ q, R q) _))
    (dt : ∀ i, (Y.d i (i + 1)).hom ∘ₗ t i ∈ (RingHom.ker π).comap x • (⊤ : Submodule (∀ q, R q) _))
    (st : ∀ i, s i ∘ₗ t i - γ • B i ∈ (RingHom.ker π).comap x • (⊤ : Submodule (∀ q, R q) _))
    (ts : ∀ i, ∃ e a b, IsUnit (x e) ∧ t i ∘ₗ s i - e • LinearMap.id - (Y.d (i - 1) i).hom ∘ₗ a - b ∘ₗ (Y.d i (i + 1)).hom ∈ (RingHom.ker π).comap x • (⊤ : Submodule (∀ q, R q) _))
    {m : J → Matrix (Fin h) (Fin h) (∀ q, R q)} (hm : ∀ ν i, s i ∘ₗ ((z ν).f i).hom ∘ₗ t i - (m ν).toLin' ∘ₗ B i ∈ (RingHom.ker π).comap x • (⊤ : Submodule (∀ q, R q) _))
    {P} (hP : evalWords π (fun ν => π γ' • (π.comp x).mapMatrix (m ν)) P = 0) :
    CyclicPatchedModules.Null (RingHom.ker π) 0 (CyclicPatchedModules.mat (evalWords id (fun ν => End.of ((ArtinAllFields.OperatorCalculus.tens x).cx.map (z' ν))) P : End _)) := by
  intro k j e
  obtain rfl : k = j := by omega
  have ev {Z : CyclicPatchedModules.Cx A} (v : J → End Z) : ((evalWords id v P : End Z).f k).hom = evalWords id (fun ν => ((v ν).f k).hom) P := by
    let g : End Z →ₐ[A] Module.End A (Z.X k) := ⟨⟨⟨⟨fun u => (u.f k).hom, rfl⟩, fun _ _ => rfl⟩, rfl, fun _ _ => rfl⟩, fun _ => rfl⟩
    change g _ = evalWords id (g ∘ v) P
    simp only [evalWords, map_finsuppSum, map_smul, map_list_prod, List.map_map]
  rw [CyclicPatchedModules.mat_same, ev]
  let := x.toAlgebra
  obtain ⟨c, d, ez⟩ := co
  obtain ⟨Q, ⟨q⟩⟩ : ∃ Q, Nonempty (Cop ι (.of (∀ q, R q) (Fin h → ∀ q, R q)) Q) := ⟨.of _ (∀ q, ι q →₀ Fin h → R q), ⟨fun q => .of _ (Fin h → R q), toSt h, .refl _ _⟩⟩
  obtain ⟨ε, a, b, un, ts⟩ := ts k
  have mem {M N M' N'} (a : Cop (R := R) ι M N) (b : Cop ι M' N') {u} (m : u ∈ (RingHom.ker π).comap x • (⊤ : Submodule (∀ q, R q) _)) :
      (cop a b u).baseChange A ∈ RingHom.ker π • (⊤ : Submodule A _) := baseChange_mem_ideal_smul_top _ _ (fun _ h => h) (FaithfulCore.map_mem _ (cop a b) m)
  have sm {M : ModuleCat.{0} (∀ q, R q)} (r) (u : M →ₗ[∀ q, R q] M) : x r • u.baseChange A = (r • u).baseChange A := (linearMap_baseChange_smul r u).symm
  replace sd (i j) (e : i + 1 = j) : s j ∘ₗ (Y.d i j).hom ∈ (RingHom.ker π).comap x • (⊤ : Submodule (∀ q, R q) _) := by subst e; exact sd i
  refine FaithfulCore.evp_nullHomotopic_mod_ideal (RingHom.ker π) (d₀ := (Y'.d (k - 1) k).hom.baseChange A) (d₁ := (Y'.d k (k + 1)).hom.baseChange A) (s := (cop (c k) q (s k)).baseChange A)
    (t := (cop q (c k) (t k)).baseChange A) (B := (cop q q (B k)).baseChange A) (z₀ := fun ν => ((z' ν).f _).hom.baseChange A) (z := fun ν => ((z' ν).f _).hom.baseChange A)
    (z₂ := fun ν => ((z' ν).f _).hom.baseChange A) (m := fun ν => γ' • (cop q q (m ν).toLin').baseChange A) (a := (cop (c _) (c _) a).baseChange A) (b := (cop (c _) (c _) b).baseChange A)
    ?_ ?_ ?_ (.of_mul_eq_one _ inv) un ?_ ?_ (fun ν => ?_) (fun ν => ?_) (fun ν => ?_) P (FaithfulCore.comp_right _ _ ?_)
  · rw [← linearMap_baseChange_comp, cop_comp, hs]
  · rw [← linearMap_baseChange_comp, ← d, cop_comp]; exact mem _ _ (sd _ _ (sub_add_cancel ..))
  · rw [← linearMap_baseChange_comp, ← d, cop_comp]; exact mem _ _ (dt k)
  · rw [← linearMap_baseChange_id, ← cop_id (c k), ← linearMap_baseChange_comp, cop_comp (c k) q (c k)]
    simpa only [← linearMap_baseChange_comp, ← d, cop_comp, sm, cop_sub, cop_smul, linearMap_baseChange_sub] using mem (c k) (c k) ts
  · rw [← linearMap_baseChange_comp, cop_comp q (c k) q, sm, ← linearMap_baseChange_sub, ← cop_smul q q, ← cop_sub q q]; exact mem q q (st k)
  · simp only [← linearMap_baseChange_comp, ← ModuleCat.hom_comp, (z' ν).comm]
  · simp only [← linearMap_baseChange_comp, ← ModuleCat.hom_comp, (z' ν).comm]
  · rw [LinearMap.smul_comp, smul_smul, inv, one_smul, ← linearMap_baseChange_comp, ← linearMap_baseChange_comp, ← linearMap_baseChange_comp, ← ez, cop_comp q (c k) (c k), cop_comp q (c k) q, cop_comp q q q, ← linearMap_baseChange_sub, ← cop_sub q q]
    exact mem q q (hm ν k)
  · let g := (AlgHom.ofLinearMap (cop q q) (cop_id q) fun u v => (cop_comp q q q u v).symm).comp Matrix.toLinAlgEquiv'.toAlgHom
    exact evp_mem_ker_smul_top x π ((Module.End.baseChangeHom _ A Q).toRingHom.comp g.toRingHom) (fun r M => (congrArg (LinearMap.baseChange A) (map_smul g r M)).trans (sm r _).symm) γ' m hP

open FaithfulStage in
theorem copies {p n M : ℕ} [Fact p.Prime] {K : Type} [Field K] [NumberField K] [∀ q, Algebra ℤ_[p] (R q)] {S : I → Set (Pl K)} {B : Blk n M K} (𝔫 : NeatLevel p B)
    {Φ : ∀ q, Rep.{0} (R q) (GroupTimesTorus n M K) ⥤ CyclicPatchedModules.Cx (R q)} (su : ∀ q, IsSum (S q) B (Φ q)) {V : ∀ q, Rep.{0} (R q) (GroupTimesTorus n M K)} (e : ∀ q, V q ≅ 𝔫.basic (R q) (S q) (ι q →₀ R q)) (T : J → ∀ q, Φ q ⟶ Φ q) :
    Copies ι (fun ν => ArtinAllFields.OperatorCalculus.piMap fun q => (T ν q).app (𝔫.basic (R q) (S q) (Unit →₀ R q))) fun ν => ArtinAllFields.OperatorCalculus.piMap fun q => (T ν q).app (V q) := by
  have key {P P' Q Q' : ∀ q, ModuleCat.{0} (R q)} (a : ∀ q, Q q ≃ₗ[R q] ι q →₀ P q) (b : ∀ q, Q' q ≃ₗ[R q] ι q →₀ P' q) (u : ∀ q, P q →ₗ[R q] P' q) (v : ∀ q, Q q →ₗ[R q] Q' q)
      (h : ∀ q, b q ∘ₗ v q = Finsupp.mapRange.linearMap (u q) ∘ₗ (a q).toLinearMap) :
      cop (M := .of _ (∀ q, P q)) (N := .of _ (∀ q, Q q)) (M' := .of _ (∀ q, P' q)) (N' := .of _ (∀ q, Q' q)) ⟨P, .refl _ _, .ofBijective (piL fun q => (a q).toLinearMap) (.piMap fun q => (a q).bijective)⟩
        ⟨P', .refl _ _, .ofBijective (piL fun q => (b q).toLinearMap) (.piMap fun q => (b q).bijective)⟩ (piL u) = piL v :=
    LinearMap.ext fun x => by
      rw [cop_apply, LinearEquiv.arrowCongr_apply, LinearEquiv.symm_apply_eq]
      exact (LinearMap.congr_fun (tl_piL_eq_piL_mapRange ι u) fun q => a q (x q)).trans (funext fun q => (LinearMap.congr_fun (h q) (x q)).symm)
  let a (k q) := LinearEquiv.ofLinear (re₁₂ := .ids) (re₂₁ := .ids) _ _ (dec_rec 𝔫 (su q) (e q) k) (rec_dec 𝔫 (su q) (e q) k)
  exact ⟨fun k => ⟨fun q => ((Φ q).obj (𝔫.basic (R q) (S q) (Unit →₀ R q))).X k, .refl _ _, .ofBijective (piL fun q => (a k q).toLinearMap) (.piMap fun q => (a k q).bijective)⟩,
    fun i j => key (a i) (a j) _ _ fun q => dec_nat 𝔫 (su q) (e q) _ _ (d_comm_coordMap 𝔫 (e q) i j), fun ν i => key (a i) (a i) _ _ fun q => dec_nat 𝔫 (su q) (e q) _ _ (natTrans_comm_coordMap 𝔫 (e q) (T ν q) i)⟩
end

variable {p n M : ℕ} [Fact p.Prime] {E : ArtinSoluble.ImagQuad p} {F : Fld E} {W : Type} [CommRing W] [Algebra ℤ_[p] W] [IsCoef p W]
  (C : Ctx F W) {𝔯 𝔯' : Rings p W} {k : Type} [Field k] (f' : 𝔯'.Λ →+* k) {B : Blk n M C.D.K} (𝔫 : NeatLevel p B)

attribute [local irreducible] Ctx.katz Oper.nat Num.chr Num.lev chains torRel in
theorem faithful {y : Datum n (StageRingProduct 𝔯'.R) C.S} (ok : y.Ok) {Z : ZetaOperators h F 𝔯'.Λ} {c : StageRingProduct 𝔯'.R} (hc : f' (𝔯'.x c) ≠ 0) (rep : IsRepSt C f' 𝔫 y Z c) (φ : 𝔯'.Hom 𝔯) (f : 𝔯.Λ →+* A) (π : A →+* O)
    [IsLocalHom π] (j : k →+* O) (hj : ∀ a, π (f (φ.f a)) = j (f' a)) :
    C.Faithful f (y.map φ.sq).δ 𝔫 π fun ν => j (f' (𝔯'.x c))⁻¹ • (Z ν.T).map fun μ => π (f (CyclicPatchedModules.integ (Iwasawa.mapCoeff _ φ.f μ) ν.l)) := fun V hV P hP => by
  have e (a) : π (f.comp 𝔯.x (φ.sq a)) = j (f' (𝔯'.x a)) := by rw [← hj, φ.comm]; rfl
  have un {a} (h : f' (𝔯'.x a) ≠ 0) : IsUnit (f.comp 𝔯.x (φ.sq a)) := .of_map π _ (e a ▸ h.isUnit.map j)
  obtain ⟨γ, inv⟩ := (un hc).exists_right_inv
  have eγ : j (f' (𝔯'.x c))⁻¹ = π γ := left_inv_eq_right_inv (a := j (f' (𝔯'.x c))) (by rw [← map_mul, inv_mul_cancel₀ hc, map_one]) (by rw [← e, ← map_mul, inv, map_one])
  have su (q : StageIndex₂) : IsSum (C.D.lev C.S q.2) B (lowChainFunctor C.D.X (C.D.lev C.S q.2) B (C.D.stageCharacter₂ ⟨(y.map φ.sq).δ, 0, 0⟩ q)) :=
    have ic := C.D.isChar (y := y.map φ.sq) (ok.change fun q => (φ.φ q).toRingHom) q
    ArtinAllFieldsProofs.CoefficientDirectSum.isSum_chains (ArtinAllFieldsProofs.CoefficientDirectSum.isRel_tor ic.lev.finite ic.nil ic.smooth (𝔫.wild.trans ic.lev.wild)) ∅
  choose ι iso using hV
  have co : Copies ι (fun ν : DeepModulusLetter C.S 𝔯.Λ => opSt C 𝔯 𝔫 (y.map φ.sq).δ (C.katz 𝔯 n ν.l)) _ :=
    copies 𝔫 su (fun q => (iso q).some) fun (ν : DeepModulusLetter C.S 𝔯.Λ) q => (C.katz 𝔯 n ν.l q).nat _ _
  obtain ⟨deg, -, rep⟩ := rep
  obtain ⟨s, t, hs, -, sd, dt, st, ts, hZ⟩ := rep 𝔯 φ ((RingHom.ker π).comap (f.comp 𝔯.x)) fun a z => by rw [Ideal.mem_comap, RingHom.mem_ker, e, z, map_zero]
  choose m em hm using fun ν : DeepModulusLetter C.S 𝔯.Λ => hZ ν.T ν.mdl ν.l ν.letter
  have := co.null (f.comp 𝔯.x) π inv hs sd dt st (fun i => by obtain ⟨e, a, b, u, h⟩ := ts i; exact ⟨_, a, b, un u, h⟩) hm (P := P)
    (.trans (congrArg (evalWords π · P) (funext fun ν => congrArg₂ _ eγ.symm (congrArg (Matrix.map · fun a => π (f a)) (em ν)))) hP)
  exact this

end ArtinAllFields.EF.BlockStep₂.PatchedLaws
