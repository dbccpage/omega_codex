import Gln.ArtinConjecture.AllFieldsProofs.PatchedComplexes.ChartFiniteness.BlockDefs
set_option autoImplicit false
set_option maxSynthPendingDepth 3

noncomputable section
open scoped Classical

namespace ArtinAllFieldsProofs.GroupRingTensorRank
open CategoryTheory TensorProduct ArtinAllFieldsProofs.BlockStagewiseFiniteness

variable {A : Type} [CommRing A] {Jg : Type} [Group Jg] {H : Subgroup Jg} [H.Normal]

section gact
variable (H) in
def cosetRepresentativeAction₂ (W : Rep.{0} A Jg) (q : Jg ⧸ H) : W →ₗ[A] W := W.ρ (Quotient.out q)

variable {W : Rep.{0} A Jg} (hW : ∀ x ∈ H, W.ρ x = 1)
include hW

theorem quotientAction_mk (g : Jg) : cosetRepresentativeAction₂ H W (g : Jg ⧸ H) = W.ρ g := by
  obtain ⟨h, e⟩ := QuotientGroup.mk_out_eq_mul H g
  rw [cosetRepresentativeAction₂, e, map_mul, hW h h.2, mul_one]

theorem cosetRepresentativeAction_mul (q q' : Jg ⧸ H) : cosetRepresentativeAction₂ H W (q * q') = cosetRepresentativeAction₂ H W q * cosetRepresentativeAction₂ H W q' := by
  obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q
  obtain ⟨g', rfl⟩ := QuotientGroup.mk_surjective q'
  rw [← QuotientGroup.mk_mul, quotientAction_mk hW, quotientAction_mk hW, quotientAction_mk hW, map_mul]

theorem cosetRepresentativeAction_smul (j : Jg) (q : Jg ⧸ H) : cosetRepresentativeAction₂ H W (j • q) = W.ρ j * cosetRepresentativeAction₂ H W q := by
  obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q
  rw [MulAction.Quotient.smul_mk, quotientAction_mk hW, quotientAction_mk hW, smul_eq_mul, map_mul]
end gact

section phi
variable (H) in
def cosetOrbitMap (W : Rep.{0} A Jg) (w : W) : ((Jg ⧸ H) →₀ A) →ₗ[A] W :=
  Finsupp.linearCombination A (fun q => cosetRepresentativeAction₂ H W q w)

theorem cosetOrbitMap_single (W : Rep.{0} A Jg) (w : W) (q : Jg ⧸ H) (c : A) :
    cosetOrbitMap H W w (Finsupp.single q c) = c • cosetRepresentativeAction₂ H W q w := Finsupp.linearCombination_single ..

theorem cosetOrbitMap_add (W : Rep.{0} A Jg) (w w' : W) : cosetOrbitMap H W (w + w') = cosetOrbitMap H W w + cosetOrbitMap H W w' := by
  apply Finsupp.lhom_ext; intro q c; simp [cosetOrbitMap_single, smul_add]

theorem cosetOrbitMap_smul (W : Rep.{0} A Jg) (c : A) (w : W) : cosetOrbitMap H W (c • w) = c • cosetOrbitMap H W w := by
  apply Finsupp.lhom_ext; intro q a; simp [cosetOrbitMap_single, smul_comm a c]

theorem cosetOrbitMap_mapDomain {W : Rep.{0} A Jg} (hW : ∀ x ∈ H, W.ρ x = 1) (w : W) (q : Jg ⧸ H) (c : (Jg ⧸ H) →₀ A) :
    cosetOrbitMap H W w (Finsupp.lmapDomain A A (fun x => x * q) c) = cosetOrbitMap H W (cosetRepresentativeAction₂ H W q w) c := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add f f' hf hf' => simp only [map_add, hf, hf']
  | single q' a => simp [cosetOrbitMap_single, cosetRepresentativeAction_mul hW, Module.End.mul_apply]

theorem hom_quotientAction_comm {W W' : Rep.{0} A Jg} (κ : W ⟶ W') (q : Jg ⧸ H) (w : W) :
    κ.hom (cosetRepresentativeAction₂ H W q w) = cosetRepresentativeAction₂ H W' q (κ.hom w) :=
  LinearMap.congr_fun (κ.hom.isIntertwining' (Quotient.out q)) w

theorem hom_cosetOrbitMap {W W' : Rep.{0} A Jg} (κ : W ⟶ W') (w : W) (c : (Jg ⧸ H) →₀ A) :
    κ.hom (cosetOrbitMap H W w c) = cosetOrbitMap H W' (κ.hom w) c := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add f f' hf hf' => simp only [map_add, hf, hf']
  | single q' a => simp [cosetOrbitMap_single, hom_quotientAction_comm]

variable (H) in
def phiLin (W : Rep.{0} A Jg) (w : W) : MonoidAlgebra A (Jg ⧸ H) →ₗ[A] W :=
  cosetOrbitMap H W w ∘ₗ (MonoidAlgebra.coeffLinearEquiv A).toLinearMap

theorem phiLin_single (W : Rep.{0} A Jg) (w : W) (q : Jg ⧸ H) (c : A) :
    phiLin H W w (MonoidAlgebra.single q c) = c • cosetRepresentativeAction₂ H W q w := by
  simp [phiLin, cosetOrbitMap_single]

variable (H) in
def phi (W : Rep.{0} A Jg) (hW : ∀ x ∈ H, W.ρ x = 1) (w : W) : Rep.ofMulAction A Jg (Jg ⧸ H) ⟶ W :=
  Rep.ofHom (σ := W.ρ) ⟨phiLin H W w, fun j => by
    refine LinearMap.ext fun f => ?_
    induction f using MonoidAlgebra.induction_linear with
    | zero => simp
    | add f f' hf hf' => simp only [map_add, hf, hf']
    | single q c => simp [phiLin_single, Representation.ofMulAction_single, cosetRepresentativeAction_smul hW, Module.End.mul_apply]⟩

theorem phi_apply (W : Rep.{0} A Jg) (hW : ∀ x ∈ H, W.ρ x = 1) (w : W) (f : MonoidAlgebra A (Jg ⧸ H)) :
    (phi H W hW w).hom f = phiLin H W w f := rfl

end phi
end ArtinAllFieldsProofs.GroupRingTensorRank

namespace ArtinAllFieldsProofs.GroupRingTensorRank
open CategoryTheory TensorProduct ArtinAllFieldsProofs.BlockStagewiseFiniteness

variable {A : Type} [CommRing A] {Jg : Type} [Group Jg] {H : Subgroup Jg} [H.Normal]

theorem comp_hom_apply {X Y Z : Rep.{0} A Jg} (f : X ⟶ Y) (g : Y ⟶ Z) (x : X) : (f ≫ g).hom x = g.hom (f.hom x) := rfl

theorem comp_phi {W W' : Rep.{0} A Jg} (hW : ∀ x ∈ H, W.ρ x = 1) (hW' : ∀ x ∈ H, W'.ρ x = 1) (κ : W ⟶ W') (w : W) :
    phi H W hW w ≫ κ = phi H W' hW' (κ.hom w) := by
  apply Rep.hom_ext; apply Representation.IntertwiningMap.ext
  refine LinearMap.ext fun f => ?_
  induction f using MonoidAlgebra.induction_linear with
  | zero => simp
  | add f f' hf hf' => simp only [map_add, hf, hf']
  | single q c =>
    change (phi H W hW w ≫ κ).hom (MonoidAlgebra.single q c) = (phi H W' hW' (κ.hom w)).hom (MonoidAlgebra.single q c)
    rw [comp_hom_apply, phi_apply, phi_apply, phiLin_single, phiLin_single, map_smul, hom_quotientAction_comm]

theorem rmul_phi {W : Rep.{0} A Jg} (hW : ∀ x ∈ H, W.ρ x = 1) (q : Jg ⧸ H) (w : W) :
    rmul A H q ≫ phi H W hW w = phi H W hW (cosetRepresentativeAction₂ H W q w) := by
  apply Rep.hom_ext; apply Representation.IntertwiningMap.ext
  refine LinearMap.ext fun f => ?_
  induction f using MonoidAlgebra.induction_linear with
  | zero => simp
  | add f f' hf hf' => simp only [map_add, hf, hf']
  | single q' c =>
    change (rmul A H q ≫ phi H W hW w).hom (MonoidAlgebra.single q' c) = (phi H W hW (cosetRepresentativeAction₂ H W q w)).hom (MonoidAlgebra.single q' c)
    rw [comp_hom_apply, phi_apply, phi_apply, phiLin_single]
    change phiLin H W w (MonoidAlgebra.single q' c * MonoidAlgebra.single q 1) = _
    rw [MonoidAlgebra.single_mul_single, phiLin_single, mul_one, cosetRepresentativeAction_mul hW, Module.End.mul_apply]

theorem phi_add {W : Rep.{0} A Jg} (hW : ∀ x ∈ H, W.ρ x = 1) (w w' : W) :
    phi H W hW (w + w') = phi H W hW w + phi H W hW w' := by
  apply Rep.hom_ext; rw [Rep.add_hom]; apply Representation.IntertwiningMap.ext
  refine LinearMap.ext fun f => ?_
  induction f using MonoidAlgebra.induction_linear with
  | zero => simp
  | add f f' hf hf' => simp only [map_add, hf, hf']
  | single q c =>
    change (phi H W hW (w + w')).hom (MonoidAlgebra.single q c) =
      (phi H W hW w).hom (MonoidAlgebra.single q c) + (phi H W hW w').hom (MonoidAlgebra.single q c)
    rw [phi_apply, phi_apply, phi_apply, phiLin_single, phiLin_single, phiLin_single, map_add, smul_add]

theorem phi_smul {W : Rep.{0} A Jg} (hW : ∀ x ∈ H, W.ρ x = 1) (c : A) (w : W) :
    phi H W hW (c • w) = c • phi H W hW w := by
  apply Rep.hom_ext; rw [Rep.smul_hom]; apply Representation.IntertwiningMap.ext
  refine LinearMap.ext fun f => ?_
  induction f using MonoidAlgebra.induction_linear with
  | zero => simp
  | add f f' hf hf' => simp only [map_add, hf, hf']
  | single q a =>
    change (phi H W hW (c • w)).hom (MonoidAlgebra.single q a) = c • (phi H W hW w).hom (MonoidAlgebra.single q a)
    rw [phi_apply, phi_apply, phiLin_single, phiLin_single, map_smul, smul_comm]

section psi
variable (Φ : Rep.{0} A Jg ⥤ ArtinAllFields.OperatorCalculus.Cx A) [Φ.Additive] [Φ.Linear A]

variable (H) in
def psi (W : Rep.{0} A Jg) (hW : ∀ x ∈ H, W.ρ x = 1) (m : ℤ) :
    ((Φ.obj (Rep.ofMulAction A Jg (Jg ⧸ H))).X m) ⊗[A] W →ₗ[A] (Φ.obj W).X m :=
  TensorProduct.lift (LinearMap.mk₂ A (fun x w => ((Φ.map (phi H W hW w)).f m).hom x)
    (fun x x' w => map_add _ x x') (fun c x w => map_smul _ c x)
    (fun x w w' => by rw [phi_add, Φ.map_add, HomologicalComplex.add_f_apply, ModuleCat.hom_add, LinearMap.add_apply])
    (fun c x w => by rw [phi_smul, Φ.map_smul, HomologicalComplex.smul_f_apply, ModuleCat.hom_smul, LinearMap.smul_apply]))

theorem psi_tmul (W : Rep.{0} A Jg) (hW : ∀ x ∈ H, W.ρ x = 1) (m : ℤ) (x) (w : W) :
    psi H Φ W hW m (x ⊗ₜ w) = ((Φ.map (phi H W hW w)).f m).hom x := by
  simp [psi]

theorem psi_act (W : Rep.{0} A Jg) (hW : ∀ x ∈ H, W.ρ x = 1) (m : ℤ) (q : Jg ⧸ H) (x) (w : W) :
    psi H Φ W hW m (((Φ.map (rmul A H q)).f m).hom x ⊗ₜ w) = psi H Φ W hW m (x ⊗ₜ cosetRepresentativeAction₂ H W q w) := by
  rw [psi_tmul, psi_tmul, ← rmul_phi hW, Φ.map_comp, HomologicalComplex.comp_f, ModuleCat.hom_comp, LinearMap.comp_apply]

variable (H) in
def rel (W : Rep.{0} A Jg) (m : ℤ) : Submodule A (((Φ.obj (Rep.ofMulAction A Jg (Jg ⧸ H))).X m) ⊗[A] W) :=
  Submodule.span A {z | ∃ (q : Jg ⧸ H) (x : (Φ.obj (Rep.ofMulAction A Jg (Jg ⧸ H))).X m) (w : W),
    z = ((Φ.map (rmul A H q)).f m).hom x ⊗ₜ w - x ⊗ₜ cosetRepresentativeAction₂ H W q w}

theorem rel_le_map {W W' : Rep.{0} A Jg} (hW' : ∀ x ∈ H, W'.ρ x = 1) (κ : W ⟶ W') {k l : ℤ}
    (u : (Φ.obj (Rep.ofMulAction A Jg (Jg ⧸ H))).X k ⟶ (Φ.obj (Rep.ofMulAction A Jg (Jg ⧸ H))).X l)
    (hu : ∀ q, (Φ.map (rmul A H q)).f k ≫ u = u ≫ (Φ.map (rmul A H q)).f l) :
    rel H Φ W k ≤ LinearMap.ker (psi H Φ W' hW' l ∘ₗ TensorProduct.map u.hom κ.hom.toLinearMap) := by
  refine Submodule.span_le.2 ?_
  rintro _ ⟨q, x, w, rfl⟩
  have hx : u.hom (((Φ.map (rmul A H q)).f k).hom x) = ((Φ.map (rmul A H q)).f l).hom (u.hom x) := by
    simpa using LinearMap.congr_fun (congrArg ModuleCat.Hom.hom (hu q)) x
  have hk : κ.hom.toLinearMap (cosetRepresentativeAction₂ H W q w) = cosetRepresentativeAction₂ H W' q (κ.hom.toLinearMap w) := hom_quotientAction_comm κ q w
  simp only [SetLike.mem_coe, LinearMap.mem_ker, map_sub, LinearMap.comp_apply, TensorProduct.map_tmul]
  rw [hx, psi_act, hk, sub_self]

end psi
end ArtinAllFieldsProofs.GroupRingTensorRank

namespace ArtinAllFieldsProofs.GroupRingTensorRank
open CategoryTheory TensorProduct ArtinAllFieldsProofs.BlockStagewiseFiniteness

variable {A : Type} [CommRing A] {Jg : Type} [Group Jg] {H : Subgroup Jg} [H.Normal]

section descend
variable {M N Z : Type} [AddCommGroup M] [Module A M] [AddCommGroup N] [Module A N] [AddCommGroup Z] [Module A Z]

def descend (Ψ : M →ₗ[A] N) (hs : Function.Surjective Ψ) (L : M →ₗ[A] Z)
    (h : LinearMap.ker Ψ ≤ LinearMap.ker L) : N →ₗ[A] Z :=
  (LinearMap.ker Ψ).liftQ L h ∘ₗ (Ψ.quotKerEquivOfSurjective hs).symm.toLinearMap

theorem descend_apply (Ψ : M →ₗ[A] N) (hs : Function.Surjective Ψ) (L : M →ₗ[A] Z)
    (h : LinearMap.ker Ψ ≤ LinearMap.ker L) (x : M) : descend Ψ hs L h (Ψ x) = L x := by
  have e : (Ψ.quotKerEquivOfSurjective hs).symm (Ψ x) = Submodule.Quotient.mk x := by
    rw [LinearEquiv.symm_apply_eq, LinearMap.quotKerEquivOfSurjective_apply_mk]
  rw [descend, LinearMap.comp_apply, LinearEquiv.coe_coe, e, Submodule.liftQ_apply]
end descend

variable (A) in
def reidx (r gg : ℕ) : (Fin gg → Fin r → A) →ₗ[A] (Fin (r * gg) → A) where
  toFun v k := v (finProdFinEquiv.symm k).2 (finProdFinEquiv.symm k).1
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

variable (A) in
def reindexInverse (r gg : ℕ) : (Fin (r * gg) → A) →ₗ[A] (Fin gg → Fin r → A) where
  toFun u j i := u (finProdFinEquiv (i, j))
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

omit [CommRing A] in
theorem apply_finProdFinEquiv_symm_apply {r gg : ℕ} (v : Fin gg → Fin r → A) (j : Fin gg) (i : Fin r) :
    v (finProdFinEquiv.symm (finProdFinEquiv (i, j))).2 (finProdFinEquiv.symm (finProdFinEquiv (i, j))).1 = v j i := by
  simp

theorem reindexInverse_reidx (r gg : ℕ) (v : Fin gg → Fin r → A) : reindexInverse A r gg (reidx A r gg v) = v := by
  funext j i; exact apply_finProdFinEquiv_symm_apply v j i

variable (A H) in
def ej {gg : ℕ} (j : Fin gg) : Fin gg → (Jg ⧸ H) →₀ A := Pi.single j (Finsupp.single 1 1)

theorem rmulFree_basisVector {gg : ℕ} (q : Jg ⧸ H) (j : Fin gg) :
    (rmulFree A gg q).hom (ej A H j) = Pi.single j (Finsupp.single q 1) := by
  funext i
  by_cases h : i = j
  · subst h; simp [rmulFree, ej, Finsupp.mapDomain_single]
  · simp [rmulFree, ej, h]

theorem toLinearMap_cosetOrbitMap {W W' : Rep.{0} A Jg} (κ : W ⟶ W') (w : W) (c : (Jg ⧸ H) →₀ A) :
    κ.hom.toLinearMap (cosetOrbitMap H W w c) = cosetOrbitMap H W' (κ.hom.toLinearMap w) c := hom_cosetOrbitMap κ w c

section ev
variable (Φ : Rep.{0} A Jg ⥤ ArtinAllFields.OperatorCalculus.Cx A) [Φ.Additive] [Φ.Linear A]

variable (H) in
def evS (W : Rep.{0} A Jg) {k : ℤ} {gg : ℕ}
    (sg : (Φ.obj (Rep.ofMulAction A Jg (Jg ⧸ H))).X k ⟶ ModuleCat.of A (Fin gg → (Jg ⧸ H) →₀ A)) :
    ((Φ.obj (Rep.ofMulAction A Jg (Jg ⧸ H))).X k) ⊗[A] W →ₗ[A] (Fin gg → W) :=
  TensorProduct.lift (LinearMap.mk₂ A (fun x w j => cosetOrbitMap H W w (sg.hom x j))
    (fun x x' w => by funext j; simp)
    (fun c x w => by funext j; simp)
    (fun x w w' => by funext j; simp [cosetOrbitMap_add])
    (fun c x w => by funext j; simp [cosetOrbitMap_smul]))

theorem evaluation_tmul_eq_cosetOrbitMap (W : Rep.{0} A Jg) {k : ℤ} {gg : ℕ}
    (sg : (Φ.obj (Rep.ofMulAction A Jg (Jg ⧸ H))).X k ⟶ ModuleCat.of A (Fin gg → (Jg ⧸ H) →₀ A)) (x) (w : W) :
    evS H Φ W sg (x ⊗ₜ w) = fun j => cosetOrbitMap H W w (sg.hom x j) := by
  simp [evS]

theorem relations_le_ker_evaluation {W : Rep.{0} A Jg} (hW : ∀ x ∈ H, W.ρ x = 1) {k : ℤ} {gg : ℕ}
    (sg : (Φ.obj (Rep.ofMulAction A Jg (Jg ⧸ H))).X k ⟶ ModuleCat.of A (Fin gg → (Jg ⧸ H) →₀ A))
    (hs : ∀ q, (Φ.map (rmul A H q)).f k ≫ sg = sg ≫ rmulFree A gg q) :
    rel H Φ W k ≤ LinearMap.ker (evS H Φ W sg) := by
  refine Submodule.span_le.2 ?_
  rintro _ ⟨q, x, w, rfl⟩
  have hx : sg.hom (((Φ.map (rmul A H q)).f k).hom x) = (rmulFree A gg q).hom (sg.hom x) := by
    simpa using LinearMap.congr_fun (congrArg ModuleCat.Hom.hom (hs q)) x
  simp only [SetLike.mem_coe, LinearMap.mem_ker, map_sub, evaluation_tmul_eq_cosetOrbitMap, hx]
  funext j
  simp only [Pi.sub_apply, Pi.zero_apply]
  rw [show (rmulFree A gg q).hom (sg.hom x) j = Finsupp.lmapDomain A A (fun y => y * q) (sg.hom x j) from rfl,
    cosetOrbitMap_mapDomain hW, sub_self]

variable (H) in
def coev (W' : Rep.{0} A Jg) (hW' : ∀ x ∈ H, W'.ρ x = 1) {k : ℤ} {gg : ℕ}
    (tg : ModuleCat.of A (Fin gg → (Jg ⧸ H) →₀ A) ⟶ (Φ.obj (Rep.ofMulAction A Jg (Jg ⧸ H))).X k) :
    (Fin gg → W') →ₗ[A] (Φ.obj W').X k :=
  ∑ j : Fin gg, (psi H Φ W' hW' k ∘ₗ TensorProduct.mk A _ _ (tg.hom (ej A H j))) ∘ₗ LinearMap.proj j

theorem coev_apply (W' : Rep.{0} A Jg) (hW' : ∀ x ∈ H, W'.ρ x = 1) {k : ℤ} {gg : ℕ}
    (tg : ModuleCat.of A (Fin gg → (Jg ⧸ H) →₀ A) ⟶ (Φ.obj (Rep.ofMulAction A Jg (Jg ⧸ H))).X k) (v : Fin gg → W') :
    coev H Φ W' hW' tg v = ∑ j, psi H Φ W' hW' k (tg.hom (ej A H j) ⊗ₜ v j) := by
  simp [coev]

theorem tmul_eq_coevaluation_cosetOrbitMap {W' : Rep.{0} A Jg} (hW' : ∀ x ∈ H, W'.ρ x = 1) {k : ℤ} {gg : ℕ}
    (tg : ModuleCat.of A (Fin gg → (Jg ⧸ H) →₀ A) ⟶ (Φ.obj (Rep.ofMulAction A Jg (Jg ⧸ H))).X k)
    (ht : ∀ q, rmulFree A gg q ≫ tg = tg ≫ (Φ.map (rmul A H q)).f k) (c : Fin gg → (Jg ⧸ H) →₀ A) (w : W') :
    psi H Φ W' hW' k (tg.hom c ⊗ₜ w) = coev H Φ W' hW' tg (fun j => cosetOrbitMap H W' w (c j)) := by
  let L1 : (Fin gg → (Jg ⧸ H) →₀ A) →ₗ[A] (Φ.obj W').X k :=
    psi H Φ W' hW' k ∘ₗ (TensorProduct.mk A _ _).flip w ∘ₗ tg.hom
  let L2 : (Fin gg → (Jg ⧸ H) →₀ A) →ₗ[A] (Φ.obj W').X k :=
    coev H Φ W' hW' tg ∘ₗ LinearMap.pi (fun j => cosetOrbitMap H W' w ∘ₗ LinearMap.proj j)
  have hL : L1 = L2 := by
    refine LinearMap.pi_ext' fun i => Finsupp.lhom_ext' fun q => LinearMap.ext_ring ?_
    have htq : tg.hom ((rmulFree A gg q).hom (ej A H i)) = ((Φ.map (rmul A H q)).f k).hom (tg.hom (ej A H i)) := by
      simpa using LinearMap.congr_fun (congrArg ModuleCat.Hom.hom (ht q)) (ej A H i)
    simp only [L1, L2, LinearMap.comp_apply, LinearMap.single_apply, Finsupp.lsingle_apply, TensorProduct.mk_apply,
      LinearMap.flip_apply]
    conv_lhs => rw [← rmulFree_basisVector]
    rw [htq, psi_act, coev_apply, Finset.sum_eq_single i]
    · simp [cosetOrbitMap_single]
    · intro j _ hj; simp [hj]
    · simp
  exact LinearMap.congr_fun hL c

variable (H) in
def Pres (W : Rep.{0} A Jg) (m : ℤ) : Prop :=
  ∀ φ : W → (Rep.ofMulAction A Jg (Jg ⧸ H) ⟶ W),
    (∀ w q c, (φ w).hom (MonoidAlgebra.single q c) = c • W.ρ (Quotient.out q) w) →
    ∀ Ψ : ((Φ.obj (Rep.ofMulAction A Jg (Jg ⧸ H))).X m) ⊗[A] W →ₗ[A] (Φ.obj W).X m,
    (∀ x w, Ψ (x ⊗ₜ w) = ((Φ.map (φ w)).f m).hom x) →
    Function.Surjective Ψ ∧ LinearMap.ker Ψ ≤ Submodule.span A {z | ∃ (q : Jg ⧸ H)
      (x : (Φ.obj (Rep.ofMulAction A Jg (Jg ⧸ H))).X m) (w : W),
      z = ((Φ.map (rmul A H q)).f m).hom x ⊗ₜ w - x ⊗ₜ W.ρ (Quotient.out q) w}

theorem pres_psi {W : Rep.{0} A Jg} {m : ℤ} (h : Pres H Φ W m) (hW : ∀ x ∈ H, W.ρ x = 1) :
    Function.Surjective (psi H Φ W hW m) ∧ LinearMap.ker (psi H Φ W hW m) ≤ rel H Φ W m :=
  h (phi H W hW) (fun w q c => phiLin_single W w q c) (psi H Φ W hW m) (psi_tmul Φ W hW m)

end ev
end ArtinAllFieldsProofs.GroupRingTensorRank

namespace ArtinAllFieldsProofs.GroupRingTensorRank
open CategoryTheory TensorProduct ArtinAllFieldsProofs.BlockStagewiseFiniteness

variable {A : Type} [CommRing A] {Jg : Type} [Group Jg] {H : Subgroup Jg} [H.Normal]
variable (Φ : Rep.{0} A Jg ⥤ ArtinAllFields.OperatorCalculus.Cx A) [Φ.Additive] [Φ.Linear A]

theorem rankAt_of_pres (g : ℤ → ℕ)
    (hg : GrpRank (Φ.obj (Rep.ofMulAction A Jg (Jg ⧸ H))) (fun q => Φ.map (rmul A H q)) g)
    (W W' : Rep.{0} A Jg) (κ : W ⟶ W') (hW : ∀ x ∈ H, W.ρ x = 1 ∧ W'.ρ x = 1)
    (n r b : ℕ) (s : W →ₗ[A] Fin r → A) (t : (Fin r → A) →ₗ[A] W') (e : W →ₗ[A] W')
    (hκ : κ.hom.toLinearMap = t ∘ₗ s + n ^ b • e) (m : ℤ) (pm : Pres H Φ W m) (pm1 : Pres H Φ W (m + 1)) :
    ArtinAllFields.OperatorCalculus.RankAt (quotientSpanPowMk A (n : A) b) (Φ.map κ) m (r * g m) := by
  have h1 : ∀ x ∈ H, W.ρ x = 1 := fun x hx => (hW x hx).1
  have h2 : ∀ x ∈ H, W'.ρ x = 1 := fun x hx => (hW x hx).2
  obtain ⟨a, bb, sg, tg, ha, hb, hs, ht, hid⟩ := hg m
  obtain ⟨sur0, ker0⟩ := pres_psi Φ pm h1
  obtain ⟨sur1, ker1⟩ := pres_psi Φ pm1 h1
  have hκv : ∀ v, κ.hom.toLinearMap v = t (s v) + ((n : A) ^ b) • e v := fun v => by
    have := LinearMap.congr_fun hκ v
    rw [LinearMap.add_apply, LinearMap.smul_apply, LinearMap.comp_apply, ← Nat.cast_smul_eq_nsmul A,
      Nat.cast_pow] at this
    exact this
  obtain ⟨A', hA'⟩ : ∃ A' : (Φ.obj W).X m →ₗ[A] (Φ.obj W').X (m - 1), ∀ x w,
      A' (psi H Φ W h1 m (x ⊗ₜ w)) = psi H Φ W' h2 (m - 1) (a.hom x ⊗ₜ κ.hom.toLinearMap w) :=
    ⟨descend _ sur0 _ (ker0.trans (rel_le_map Φ h2 κ a ha)), fun x w => by rw [descend_apply]; rfl⟩
  obtain ⟨B', hB'⟩ : ∃ B' : (Φ.obj W).X (m + 1) →ₗ[A] (Φ.obj W').X m, ∀ x w,
      B' (psi H Φ W h1 (m + 1) (x ⊗ₜ w)) = psi H Φ W' h2 m (bb.hom x ⊗ₜ κ.hom.toLinearMap w) :=
    ⟨descend _ sur1 _ (ker1.trans (rel_le_map Φ h2 κ bb hb)), fun x w => by rw [descend_apply]; rfl⟩
  obtain ⟨SD, hSD⟩ : ∃ SD : (Φ.obj W).X m →ₗ[A] (Fin (g m) → W), ∀ x w,
      SD (psi H Φ W h1 m (x ⊗ₜ w)) = fun j => cosetOrbitMap H W w (sg.hom x j) :=
    ⟨descend _ sur0 _ (ker0.trans (relations_le_ker_evaluation Φ h1 sg hs)), fun x w => by rw [descend_apply, evaluation_tmul_eq_cosetOrbitMap]⟩
  let S' : (Φ.obj W).X m →ₗ[A] (Fin (r * g m) → A) :=
    reidx A r (g m) ∘ₗ LinearMap.pi (fun j => s ∘ₗ LinearMap.proj j) ∘ₗ SD
  let T' : (Fin (r * g m) → A) →ₗ[A] (Φ.obj W').X m :=
    coev H Φ W' h2 tg ∘ₗ LinearMap.pi (fun j => t ∘ₗ LinearMap.proj j) ∘ₗ reindexInverse A r (g m)
  let E' : (Φ.obj W).X m →ₗ[A] (Φ.obj W').X m :=
    coev H Φ W' h2 tg ∘ₗ LinearMap.pi (fun j => e ∘ₗ LinearMap.proj j) ∘ₗ SD
  let P := Φ.obj (Rep.ofMulAction A Jg (Jg ⧸ H))
  have hcomm : ∀ {V : Rep.{0} A Jg} (φ : Rep.ofMulAction A Jg (Jg ⧸ H) ⟶ V) (i j : ℤ) (y : P.X i),
      ((Φ.obj V).d i j).hom (((Φ.map φ).f i).hom y) = ((Φ.map φ).f j).hom ((P.d i j).hom y) := fun φ i j y => by
    have := LinearMap.congr_fun (congrArg ModuleCat.Hom.hom ((Φ.map φ).comm i j)) y
    simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at this
    exact this
  have key : ∀ y, ((Φ.map κ).f m).hom y - ((Φ.obj W').d (m - 1) m).hom (A' y) - B' (((Φ.obj W).d m (m + 1)).hom y)
      - T' (S' y) = ((n : A) ^ b) • E' y := by
    let Lhs : (Φ.obj W).X m →ₗ[A] (Φ.obj W').X m := ((Φ.map κ).f m).hom - ((Φ.obj W').d (m - 1) m).hom ∘ₗ A'
      - B' ∘ₗ ((Φ.obj W).d m (m + 1)).hom - T' ∘ₗ S'
    suffices hL : Lhs = ((n : A) ^ b) • E' from fun y => LinearMap.congr_fun hL y
    have hL : Lhs ∘ₗ psi H Φ W h1 m = (((n : A) ^ b) • E') ∘ₗ psi H Φ W h1 m := by
      refine TensorProduct.ext' fun x w => ?_
      have hx : x = (P.d (m - 1) m).hom (a.hom x) + bb.hom ((P.d m (m + 1)).hom x) + tg.hom (sg.hom x) := by
        have := LinearMap.congr_fun (congrArg ModuleCat.Hom.hom hid) x
        simpa [ModuleCat.hom_add, ModuleCat.hom_comp] using this
      have hf : ((Φ.map κ).f m).hom (psi H Φ W h1 m (x ⊗ₜ w)) = psi H Φ W' h2 m (x ⊗ₜ κ.hom.toLinearMap w) := by
        have hc : phi H W h1 w ≫ κ = phi H W' h2 (κ.hom.toLinearMap w) := comp_phi h1 h2 κ w
        rw [psi_tmul, psi_tmul, ← hc, Φ.map_comp, HomologicalComplex.comp_f, ModuleCat.hom_comp,
          LinearMap.comp_apply]
      have hA : ((Φ.obj W').d (m - 1) m).hom (A' (psi H Φ W h1 m (x ⊗ₜ w)))
          = psi H Φ W' h2 m ((P.d (m - 1) m).hom (a.hom x) ⊗ₜ κ.hom.toLinearMap w) := by
        rw [hA', psi_tmul, psi_tmul, hcomm]
      have hd : ((Φ.obj W).d m (m + 1)).hom (psi H Φ W h1 m (x ⊗ₜ w))
          = psi H Φ W h1 (m + 1) ((P.d m (m + 1)).hom x ⊗ₜ w) := by
        rw [psi_tmul, psi_tmul, hcomm]
      have hTS : T' (S' (psi H Φ W h1 m (x ⊗ₜ w))) = coev H Φ W' h2 tg (fun j => t (s (cosetOrbitMap H W w (sg.hom x j)))) := by
        simp only [T', S', LinearMap.comp_apply, hSD, reindexInverse_reidx]
        rfl
      have hE : E' (psi H Φ W h1 m (x ⊗ₜ w)) = coev H Φ W' h2 tg (fun j => e (cosetOrbitMap H W w (sg.hom x j))) := by
        simp only [E', LinearMap.comp_apply, hSD]
        rfl
      have hsplit : psi H Φ W' h2 m (x ⊗ₜ κ.hom.toLinearMap w) = psi H Φ W' h2 m ((P.d (m - 1) m).hom (a.hom x) ⊗ₜ κ.hom.toLinearMap w)
          + psi H Φ W' h2 m (bb.hom ((P.d m (m + 1)).hom x) ⊗ₜ κ.hom.toLinearMap w)
          + psi H Φ W' h2 m (tg.hom (sg.hom x) ⊗ₜ κ.hom.toLinearMap w) := by
        conv_lhs => rw [hx]
        rw [add_tmul, add_tmul, map_add, map_add]
      have hfun : (fun j => cosetOrbitMap H W' (κ.hom.toLinearMap w) (sg.hom x j))
          = (fun j => t (s (cosetOrbitMap H W w (sg.hom x j)))) + ((n : A) ^ b) • (fun j => e (cosetOrbitMap H W w (sg.hom x j))) := by
        funext j
        rw [← toLinearMap_cosetOrbitMap, hκv]
        rfl
      have htail : psi H Φ W' h2 m (tg.hom (sg.hom x) ⊗ₜ κ.hom.toLinearMap w)
          = coev H Φ W' h2 tg (fun j => t (s (cosetOrbitMap H W w (sg.hom x j))))
            + ((n : A) ^ b) • coev H Φ W' h2 tg (fun j => e (cosetOrbitMap H W w (sg.hom x j))) := by
        rw [tmul_eq_coevaluation_cosetOrbitMap Φ h2 tg ht, hfun, map_add, map_smul]
      simp only [Lhs, LinearMap.comp_apply, LinearMap.sub_apply, LinearMap.smul_apply]
      rw [hf, hA, hd, hB', hTS, hE, hsplit, htail]
      abel
    refine LinearMap.ext fun y => ?_
    obtain ⟨z, rfl⟩ := sur0 y
    exact LinearMap.congr_fun hL z
  refine ⟨1, by simp, ModuleCat.ofHom A', ModuleCat.ofHom B', ModuleCat.ofHom S', ModuleCat.ofHom T', ?_⟩
  have hker : ((n : A) ^ b) ∈ RingHom.ker (quotientSpanPowMk A (n : A) b) := by
    rw [RingHom.mem_ker, quotientSpanPowMk, Ideal.Quotient.eq_zero_iff_mem]
    exact Ideal.mem_span_singleton_self _
  convert Submodule.smul_mem_smul hker (Submodule.mem_top (x := ModuleCat.ofHom E')) using 1
  apply ModuleCat.hom_ext
  refine LinearMap.ext fun y => ?_
  simpa [ModuleCat.hom_sub, ModuleCat.hom_smul, ModuleCat.hom_comp] using key y

end ArtinAllFieldsProofs.GroupRingTensorRank

namespace ArtinAllFieldsProofs.GroupRingTensorRank
open CategoryTheory TensorProduct ArtinAllFieldsProofs.BlockStagewiseFiniteness

variable {A : Type} [CommRing A] {Jg : Type} [Group Jg] {H : Subgroup Jg} [H.Normal]

theorem rankAt_of_pres₂ {C : Type*} [Category C] (Φ₁ : Rep.{0} A Jg ⥤ C) (Φ₂ : C ⥤ ArtinAllFields.OperatorCalculus.Cx A)
    [(Φ₁ ⋙ Φ₂).Additive] [(Φ₁ ⋙ Φ₂).Linear A] (g : ℤ → ℕ)
    (hg : GrpRank (Φ₂.obj (Φ₁.obj (Rep.ofMulAction A Jg (Jg ⧸ H)))) (fun q => Φ₂.map (Φ₁.map (rmul A H q))) g)
    (W W' : Rep.{0} A Jg) (κ : W ⟶ W') (hW : ∀ x ∈ H, W.ρ x = 1 ∧ W'.ρ x = 1)
    (n r b : ℕ) (s : W →ₗ[A] Fin r → A) (t : (Fin r → A) →ₗ[A] W') (e : W →ₗ[A] W')
    (hκ : κ.hom.toLinearMap = t ∘ₗ s + n ^ b • e) (m : ℤ)
    (pres : ∀ k : ℤ, ∀ φ : W → (Rep.ofMulAction A Jg (Jg ⧸ H) ⟶ W),
      (∀ w q c, (φ w).hom (MonoidAlgebra.single q c) = c • W.ρ (Quotient.out q) w) →
      ∀ Ψ : ((Φ₂.obj (Φ₁.obj (Rep.ofMulAction A Jg (Jg ⧸ H)))).X k) ⊗[A] W →ₗ[A] (Φ₂.obj (Φ₁.obj W)).X k,
      (∀ x w, Ψ (x ⊗ₜ w) = ((Φ₂.map (Φ₁.map (φ w))).f k).hom x) →
      Function.Surjective Ψ ∧ LinearMap.ker Ψ ≤ Submodule.span A {z | ∃ (q : Jg ⧸ H)
        (x : (Φ₂.obj (Φ₁.obj (Rep.ofMulAction A Jg (Jg ⧸ H)))).X k) (w : W),
        z = ((Φ₂.map (Φ₁.map (rmul A H q))).f k).hom x ⊗ₜ w - x ⊗ₜ W.ρ (Quotient.out q) w}) :
    ArtinAllFields.OperatorCalculus.RankAt (quotientSpanPowMk A (n : A) b) (Φ₂.map (Φ₁.map κ)) m (r * g m) :=
  rankAt_of_pres (Φ₁ ⋙ Φ₂) g hg W W' κ hW n r b s t e hκ m (pres m) (pres (m + 1))

end ArtinAllFieldsProofs.GroupRingTensorRank

namespace ArtinAllFieldsProofs.GroupRingTensorRank
open CategoryTheory TensorProduct ArtinAllFieldsProofs.BlockStagewiseFiniteness

variable {A : Type} [CommRing A] {Jg : Type} [Group Jg] {H : Subgroup Jg} [H.Normal]

theorem rankAt_of_pres₃ {C : Type*} [Category C] (Φ₁ : Rep.{0} A Jg ⥤ C) (Φ₂ : C ⥤ ArtinAllFields.OperatorCalculus.Cx A)
    [(Φ₁ ⋙ Φ₂).Additive] [(Φ₁ ⋙ Φ₂).Linear A] (Y : ArtinAllFields.OperatorCalculus.Cx A) (act : Jg ⧸ H → (Y ⟶ Y))
    (hY : Y = Φ₂.obj (Φ₁.obj (Rep.ofMulAction A Jg (Jg ⧸ H))))
    (hact : ∀ q, HEq (act q) (Φ₂.map (Φ₁.map (rmul A H q)))) (g : ℤ → ℕ) (hg : GrpRank Y act g)
    (W W' : Rep.{0} A Jg) (κ : W ⟶ W') (hW : ∀ x ∈ H, W.ρ x = 1 ∧ W'.ρ x = 1)
    (n r b : ℕ) (s : W →ₗ[A] Fin r → A) (t : (Fin r → A) →ₗ[A] W') (e : W →ₗ[A] W')
    (hκ : κ.hom.toLinearMap = t ∘ₗ s + n ^ b • e) (m : ℤ)
    (pres : ∀ k : ℤ, ∀ φ : W → (Rep.ofMulAction A Jg (Jg ⧸ H) ⟶ W),
      (∀ w q c, (φ w).hom (MonoidAlgebra.single q c) = c • W.ρ (Quotient.out q) w) →
      ∀ Ψ : ((Φ₂.obj (Φ₁.obj (Rep.ofMulAction A Jg (Jg ⧸ H)))).X k) ⊗[A] W →ₗ[A] (Φ₂.obj (Φ₁.obj W)).X k,
      (∀ x w, Ψ (x ⊗ₜ w) = ((Φ₂.map (Φ₁.map (φ w))).f k).hom x) →
      Function.Surjective Ψ ∧ LinearMap.ker Ψ ≤ Submodule.span A {z | ∃ (q : Jg ⧸ H)
        (x : (Φ₂.obj (Φ₁.obj (Rep.ofMulAction A Jg (Jg ⧸ H)))).X k) (w : W),
        z = ((Φ₂.map (Φ₁.map (rmul A H q))).f k).hom x ⊗ₜ w - x ⊗ₜ W.ρ (Quotient.out q) w}) :
    ArtinAllFields.OperatorCalculus.RankAt (quotientSpanPowMk A (n : A) b) (Φ₂.map (Φ₁.map κ)) m (r * g m) := by
  subst hY
  obtain rfl : act = fun q => Φ₂.map (Φ₁.map (rmul A H q)) := funext fun q => eq_of_heq (hact q)
  exact rankAt_of_pres₂ Φ₁ Φ₂ g hg W W' κ hW n r b s t e hκ m pres

end ArtinAllFieldsProofs.GroupRingTensorRank
