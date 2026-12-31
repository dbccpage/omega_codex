import Gln.ArtinConjecture.SolubleLayers.LinearMethod.PatchedFamilies.Ordinary.CochainBaseChange
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.PatchedFamilies.OrdinarySummandDefs
import Gln.ArtinConjecture.GaloisFields.HeckeAlgebras.OperatorExistence.UniformizerRatio
import Gln.ArtinConjecture.GaloisFields.HeckeAlgebras.DisjointSupport.Expansion
import Gln.ArtinConjecture.GaloisFields.HeckeAlgebras.OperatorsAtP.LocalAdeles
import Gln.ArtinConjecture.GaloisFields.Statements.CohomologyComparison.ComparisonAndCount
noncomputable section
namespace ArtinSoluble.L.PatchedFamilies.OrdinaryEulerFactors
open CategoryTheory ArtinGalois.Fam TensorProduct Matrix
open DworkFamily.St (Ql)
variable {J : ArtinGalois.Fam.Base} {D : Datum J} {n cc : ℕ}

section
variable {O Λ K : Type} [CommRing O] [CommRing Λ] [CommRing K] {σ : Λ →+* K}

theorem rel_of {M M' : Type} [AddCommGroup M] [Module Λ M] [AddCommGroup M'] [Module K M'] {q : M →ₛₗ[σ] M'} {ρ : Representation Λ (LevelSubgroup D n cc) M}
    {ρ' : Representation K (LevelSubgroup D n cc) M'} (hq : ∀ u m, q (ρ u m) = ρ' u (q m)) (one : 1 ≤ cc) {A A' w a ψ ψ'}
    (h : ∀ t, IsLocAt D w (diagonal a) t → IsDoubleCosetOperatorOnReps D _ ρ t A ψ) (h' : ∀ t, IsLocAt D w (diagonal a) t → IsDoubleCosetOperatorOnReps D _ ρ' t A' ψ')
    (hA : ∀ m, q (A m) = A' (q m)) (ne : ∀ i, a i ≠ 0) : Rel (cochainBaseChange hq) (cochainBaseChange hq) (cochainMapOfHom D ψ) (cochainMapOfHom D ψ') := by
  obtain ⟨t, ht⟩ := ArtinGaloisProofs.LevelConjugateDecomposition.exists_loc (D := D) w (.mkOfDetNeZero (diagonal a) (by simpa [Finset.prod_eq_zero_iff] using ne))
  obtain ⟨Rs, a, b, -⟩ := ArtinGaloisProofs.OperatorSupportExpansion.loc_reps (n := n) one (fun _ => True) (t := t) fun _ h => (h trivial).elim
  refine fun k x => funext fun s => Subtype.ext (funext fun g => ?_)
  refine (h' t ht Rs a b _ g).trans (.trans ?_ (congrArg q (h t ht Rs a b _ g)).symm)
  rw [map_sum]
  refine Finset.sum_congr rfl fun y m => ?_
  simp only [dif_pos (b y m), LinearMap.comp_apply, hq, hA]; rfl

section
variable [Algebra O Λ] [Algebra O K] (al : ∀ o, σ (algebraMap O Λ o) = algebraMap O K o) (V : Type) [AddCommGroup V] [Module O V]

def tq : Λ ⊗[O] V →ₛₗ[σ] K ⊗[O] V where
  __ := ((AlgHom.mk σ al).toLinearMap.rTensor V).toAddHom
  map_smul' a x := by
    induction x with
    | zero => simp
    | tmul b v => exact congrArg (· ⊗ₜ[O] v) (σ.map_mul a b)
    | add x y a b => simp_all

theorem tq_apply_tmul (a v) : tq al V (a ⊗ₜ v) = σ a ⊗ₜ v := rfl
theorem tq_baseChange_comm (f : V →ₗ[O] V) (x) : tq al V (f.baseChange Λ x) = f.baseChange K (tq al V x) := by induction x <;> simp [tq_apply_tmul, *]
theorem free_tq_of_basis {ι : Type} (b : Module.Basis ι O V) : Free (tq al V) :=
  ⟨ι, b.baseChange Λ, b.baseChange K, fun x i => by induction x <;> simp [tq_apply_tmul, Algebra.smul_def, *]⟩
end

variable {O : Subring (Ql J.p)} [Algebra O Λ] [Algebra O K] (al : ∀ o, σ (algebraMap O Λ o) = algebraMap O K o) {lam : RegularWeightTuple D} {W : LowestWeightDataChoice D lam}
  (V : Submodule O (AmbientWeightTensorSpace W))

theorem tq_scAct_comm (r g x) : tq al V (scAct D V Λ r g x) = scAct D V K r g (tq al V x) := by
  unfold scAct
  split
  exacts [tq_baseChange_comm al V _ x, (tq al V).map_zero]

set_option maxHeartbeats 800000 in
theorem tq_twRep_comm (fr : Free (tq al V)) {U : Type} [Monoid U] {act : U → PadicGeneralLinearProduct D} {ε : U → Λˣ} {ε' : U → Kˣ} (h : TwIsAct V Λ act ε) (e : ∀ u, σ (ε u) = ε' u) (u x) :
    tq al V (twRep V Λ act ε u x) = twRep V K act ε' u (tq al V x) := by
  have k (u x) : twAct V K act ε' u (tq al V x) = tq al V (twAct V Λ act ε u x) := by
    rw [twAct, twAct, dif_pos (h.1 u), dif_pos (h.1 u), LinearMap.smul_apply, LinearMap.smul_apply, LinearMap.map_smulₛₗ, tq_baseChange_comm, e]
  rw [twRep, twRep, dif_pos h.2, dif_pos]
  · exact (k u x).symm
  exact ⟨fr.ext fun x => by rw [k, h.2.1]; rfl, fun u v => fr.ext fun x => by rw [Module.End.mul_apply, k, k, k, h.2.2]; rfl⟩
end

variable {c : Coef J} {ℋ : Type} (C : Cx D c ℋ) {A : Type} [CommRing A]

theorem base_d (g : LevelWeightDiamondAlgebra D c n →+* A) (k x) : (C.base n g).d k (k + 1) x = (C.d n k).map g *ᵥ x := by
  have : (C.base n g).d k (k + 1) = ModuleCat.ofHom ((C.d n k).map g).mulVecLin := by simp [Cx.base, toCC]
  rw [this]; rfl

def opB (g : LevelWeightDiamondAlgebra D c n →+* A) (t : AbstractLevelHeckeAlgebra D c n) : C.base n g ⟶ C.base n g :=
  toCCHom _ _ _ (fun j => (C.opT n t j).map g) fun j => by simp only [← Matrix.map_mul, C.opT_isChain n t j]

def Eig (m : ℕ) (f : AbstractLevelHeckeAlgebra D c n →+* Ql J.p) (x : Fin (C.rk n (m + 1)) → Ql J.p) : Prop := (C.d n (m + 1)).map (chS f) *ᵥ x = 0 ∧
  ∀ t, ∃ (k : ℕ) (y : _), ((C.opT n t (m + 1)).map (chS f) - f t • 1) ^ k *ᵥ x = (C.d n m).map (chS f) *ᵥ y

def Acts (m : ℕ) (f : AbstractLevelHeckeAlgebra D c n →+* Ql J.p) (u : Matrix (Fin (C.rk n (m + 1))) (Fin (C.rk n (m + 1))) (LevelWeightDiamondAlgebra D c n)) (z : Ql J.p) : Prop :=
  ∀ x, Eig C m f x → ∃ y, u.map (chS f) *ᵥ x - z • x = (C.d n m).map (chS f) *ᵥ y

variable {C} {f : AbstractLevelHeckeAlgebra D c n →+* Ql J.p} {m : ℕ}

open Polynomial in
theorem Eig.cls {x} (h : Eig C m f x) : ∃ ξ, (x, ξ) ∈ cls (C.base n (chS f)) (m + 1) ∧
    ∀ t, ξ ∈ Module.End.maxGenEigenspace (H (opB C (chS f) t) (m + 1)) (f t) := by
  refine (exists_cls ((base_d C _ _ x).trans h.1)).imp fun ξ cl => ⟨cl, fun t => (Module.End.mem_maxGenEigenspace ..).2 ((h.2 t).imp fun k ⟨y, e⟩ => ?_)⟩
  have ev {R : Type} [Ring R] [Algebra (Ql J.p) R] (a : R) : aeval a ((X - Polynomial.C (f t)) ^ k) = (a - f t • 1) ^ k := by
    simp [Algebra.algebraMap_eq_smul_one]
  rw [← ev] at e ⊢
  exact (cls_zero (cls_aeval cl _ _)).2 ⟨y, (LinearMap.congr_fun (aeval_algHom_apply Matrix.toLinAlgEquiv' ((C.opT n t (m + 1)).map (chS f)) _) x).trans
    (e.trans (base_d C _ _ y).symm)⟩

variable (f cc) in
def OrdVal (W0 : BasicWeightData D) (k : ℕ) (w : RamanujanSelberg.Pl D.K) (hp : (J.p : NumberField.RingOfIntegers D.K) ∈ w.asIdeal) (ϖ : w.adicCompletion D.K) (i : ℕ) (z : Ql J.p) : Prop :=
  ∀ U, IsUpOperator D _ (twistedLevelRepAtPoint₂ W0 f cc) w ϖ (zF W0 w ϖ) U → ∀ x ∈ unitPart (cohomologyEndomorphism k (cochainMapOfHom D U)),
    (∀ (u : PlaceOutsideLevel D n) (j : Fin D.N), ∃ ψ, ArtinGalois.Fam.IsTop D _ (twistedLevelRepAtPoint₂ W0 f cc) u.1 (j.1 + 1) ψ ∧
      x ∈ (cohomologyEndomorphism k (cochainMapOfHom D ψ)).maxGenEigenspace (f (ArtinGalois.Fam.T D c n u (j.1 + 1)))) →
    ∀ ψ, IsPartialUpOperator D _ (twistedLevelRepAtPoint₂ W0 f cc) w i ϖ (scAct D (DescendedBasicLattice c W0) (Ql J.p) (lowestWeightEigenvalueAt (basic D) ⟨w, hp⟩ i ϖ)⁻¹ (Classical.epsilon (IsPartialUniformiserDiagonal ⟨w, hp⟩ i ϖ))) ψ →
      cohomologyEndomorphism k (cochainMapOfHom D ψ) x = z • x

open ArtinGaloisProofs.DoubleCosetSumOperator in
theorem exists_top {M : Type} [AddCommGroup M] [Module A M] (ρ : Representation A (LevelSubgroup D n cc) M) (w : PlaceOutsideLevel D n) (h : ∀ u, u.1 ∈ SupportedAtPlaceSubgroup D w.1 → ρ u = 1) (i) :
    ∃ ψ, ArtinGalois.Fam.IsTop D _ ρ w.1 i ψ :=
  (exists_isDoubleCosetOperatorOnReps (ρ := ρ) (Good := fun t => ∃ π, IsUnif π ∧ IsLocAt D w.1 (diagonal fun j => if j.val < i then π else 1) t) (SupportedAtPlaceSubgroup D w.1) h
    (fun _ ⟨_, _, h⟩ => mem_supportedAtPlaceSubgroup_iff.2 h.2) fun _ _ ⟨_, a, b⟩ ⟨_, a', b'⟩ => ratio_mem w.2 (fun π (j : Fin D.N) => if j.val < i then π else 1)
      (fun _ _ h h' j => by split; exacts [⟨unif_ne h, unif_ratio h h'⟩, by simp]) a a' b b').imp fun _ h π a t b => h t ⟨π, a, b⟩

theorem core {K : Type} [NormedField K] [IsUltrametricDist K] [IsAlgClosed K] {σ : A →+* K} (int : ∀ s, ‖σ s‖ ≤ 1) {X Y X' Y'} {a : Ov σ X X'} {b : Ov σ Y Y'}
    (fr : ∀ k, Free (a.q k)) (_ : Module.Finite A (X.X (m + 1))) (_ : Module.Finite K (X'.X (m + 1))) {i : X ⟶ Y} {r} (ir : Homotopy (i ≫ r) (𝟙 _))
    (out : ∃ s s', Rel b a s s' ∧ Nonempty (Homotopy s r)) {x ξ} (cl : (x, ξ) ∈ cls X' (m + 1)) : ∃ η : Y'.homology (m + 1),
    (∀ {t t' T T' z}, Homotopy (t ≫ i) (i ≫ T) → Rel b b T T' → ξ ∈ Module.End.maxGenEigenspace (H t' _) z → Rel a a t t' →
      η ∈ Module.End.maxGenEigenspace (H T' _) z) ∧
    (∀ (u : HomotopyEquiv X X) {T T'}, Homotopy (u.hom ≫ i) (i ≫ T) → Rel b b T T' → η ∈ ⨆ z : {z : K // ‖z‖ = 1}, Module.End.maxGenEigenspace (H T' _) z.1) ∧
    ∀ {T T'} {z : K}, Rel b b T T' → H T' _ η = z • η → ∀ u : Module.End K (X'.X (m + 1)), (∀ y, u (a.q _ y) = a.q _ ((i ≫ T ≫ r).f _ y)) →
      ∃ y, u x - z • x = X'.d m (m + 1) y := by
  obtain ⟨s, s', hs, ⟨sr⟩⟩ := out
  obtain ⟨i', hi⟩ := exists_rel fr b i
  have one {ξ t t' T T' z} (h : Homotopy (t ≫ i) (i ≫ T)) (hT : Rel b b T T') (m : ξ ∈ Module.End.maxGenEigenspace (H t' (m + 1)) z) (ht : Rel a a t t') :
      H i' _ ξ ∈ Module.End.maxGenEigenspace (H T' _) z :=
    map_gen _ (fun x => by rw [← H_comp, ← H_comp, (ht.comp hi).homology fr (hi.comp hT) h]) m
  refine ⟨H i' _ ξ, one, fun u T T' h hT => ?_, fun {T T' z} hT e u hu => ?_⟩
  · obtain ⟨u', hu⟩ := exists_rel fr a u.hom
    refine Submodule.mem_comap.1 ((units_top (m + 1) int fr u hu).ge.trans (iSup_le fun z _ m => ?_) Submodule.mem_top)
    exact Submodule.mem_comap.2 (Submodule.mem_iSup_of_mem z (one h hT m hu))
  obtain ⟨u', h⟩ := exists_rel fr a (i ≫ T ≫ r)
  obtain rfl : u = (u'.f _).hom := (fr _).ext fun y => (hu y).trans (h _ y).symm
  refine (cls_zero (sub_mem (cls_map cl u') (Submodule.smul_mem _ z cl))).1 (sub_eq_zero.2 (show H u' _ ξ = z • ξ from ?_))
  rw [← (hi.comp (hT.comp hs)).homology fr h ((sr.compLeft T).compLeft i), H_comp, H_comp, e, map_smul, ← H_comp,
    (hi.comp hs).homology fr .id ((sr.compLeft i).trans ir), H_id]

set_option maxHeartbeats 1600000 in
theorem transfer {W0 : BasicWeightData D} {C : Cx D c (RamifiedHeckeFunction D c W0)} {𝔞} (S : Summand C n 𝔞 cc) (neat : D.Neat) {w hp ϖ i z ψ} (hw : D.LiesAbovePlaceSet₂ D.P w)
    (val : OrdVal cc f W0 (m + 1) w hp ϖ i z) (hψ : IsPartialUpOperator D _ (coefficientModuleRep D c W0 n 𝔞 cc) w i ϖ (normalisedDiagonalAction D c W0 n 𝔞 w i ϖ) ψ)
    (ker : 𝔞 ≤ RingHom.ker (chS f)) (int : ∀ s, ‖chS f s‖ ≤ 1) (al : ∀ o : c.O, chS f (algebraMap _ _ o) = o)
    {u : Matrix _ _ (LevelWeightDiamondAlgebra D c n)} (hu : ∀ x, u.map (Ideal.Quotient.mk 𝔞) *ᵥ x = (S.i ≫ cochainMapOfHom D ψ ≫ S.r).f (m + 1) x) : Acts C m f u z := by
  obtain ⟨σ, hσ⟩ : ∃ σ : LevelWeightDiamondAlgebra D c n ⧸ 𝔞 →+* Ql J.p, ∀ s, σ (Ideal.Quotient.mk 𝔞 s) = chS f s := ⟨Ideal.Quotient.lift 𝔞 _ ker, fun _ => rfl⟩
  have al (o : c.O) : σ (algebraMap _ _ o) = algebraMap _ _ o := (hσ _).trans (al o)
  have fr := free_tq_of_basis al _ (ArtinGaloisProofs.CochainModelStabilisers.bV c W0)
  have hq : ∀ u x, tq al (DescendedBasicLattice c W0) (coefficientModuleRep D c W0 n 𝔞 cc u x) = twistedLevelRepAtPoint₂ W0 f cc u (tq al (DescendedBasicLattice c W0) x) := tq_twRep_comm al _ fr S.tw fun _ => hσ _
  have mv {a b} (M : Matrix (Fin a) (Fin b) (LevelWeightDiamondAlgebra D c n)) (x) : M.map (chS f) *ᵥ (σ ∘ x) = σ ∘ (M.map (Ideal.Quotient.mk 𝔞) *ᵥ x) :=
    funext fun _ => by simp only [Function.comp_def, σ.map_mulVec, Matrix.map_map, hσ]
  let a : Ov σ (C.base n (Ideal.Quotient.mk 𝔞)) (C.base n (chS f)) :=
    ⟨fun k => ⟨⟨fun x i => σ (x i), fun _ _ => funext fun _ => σ.map_add ..⟩, fun _ _ => funext fun _ => σ.map_mul ..⟩,
      fun k x => by rw [base_d, base_d]; exact mv _ x⟩
  intro x hx
  obtain ⟨ξ, cl, gen⟩ := hx.cls
  obtain ⟨η, top, ord, fin⟩ := core (Ideal.Quotient.mk_surjective.forall.2 fun s => hσ s ▸ int s) (a := a)
    (fun k => ⟨Fin (C.rk n k), Pi.basisFun _ _, Pi.basisFun _ _, fun _ _ => rfl⟩) (.of_basis (Pi.basisFun _ (Fin _))) (.of_basis (Pi.basisFun _ (Fin _)))
    S.ir.some (exists_out hq fr neat S.one_le a S.r) cl
  have ne := ArtinGaloisProofs.PartialUOperatorExistence.unif_ne hψ.1
  obtain ⟨U, U', hU, hU', rU⟩ := exists_ops hq fr (A' := zF W0 w ϖ) (by rw [normalizedActionOnCoefficients, zF, dif_pos hp, dif_pos hp]; exact tq_scAct_comm al _ _ _)
    (ArtinGaloisProofs.UOperatorCommutation.comm_z c W0 n 𝔞 cc S.tw w ϖ ne)
  have co := ArtinGaloisProofs.PartialUOperatorExistence.comm_normalisedDiagonalAction_partialOperatorDiagonal c W0 n 𝔞 cc S.tw w i ϖ ne
  rw [normalisedDiagonalAction, dif_pos hp] at co hψ
  obtain ⟨_, ψ', -, hψ', -⟩ := exists_ops hq fr (tq_scAct_comm al _ _ _) co
  obtain ⟨e, ⟨he⟩⟩ := S.uw w hw ϖ U ⟨hψ.1, hU⟩
  refine (fin (rel_of hq S.one_le hψ.2 hψ' (tq_scAct_comm al _ _ _) (ArtinGaloisProofs.PartialUOperatorExistence.partialOperatorDiagonal_ne_zero ne)) (val U' ⟨hψ.1, hU'⟩ η (ord e he rU) (fun v j => ?_) ψ' ⟨hψ.1, hψ'⟩)
    (u.map (chS f)).mulVecLin fun y => (mv u y).trans (congrArg _ (hu y))).imp fun y e => e.trans (base_d ..)
  obtain ⟨T, hT⟩ := exists_top _ v (ArtinGaloisProofs.DoubleCosetSumOperator.coefficientModuleRep_triv v.2 c W0 𝔞 cc) (j.1 + 1)
  obtain ⟨T', hT'⟩ := exists_top (twistedLevelRepAtPoint₂ W0 f cc) v (fun u h => fr.ext fun x => by rw [← hq, ArtinGaloisProofs.DoubleCosetSumOperator.coefficientModuleRep_triv v.2 c W0 𝔞 cc u h]; rfl) (j.1 + 1)
  obtain ⟨π, hπ⟩ : ∃ π : v.1.adicCompletion D.K, IsUnif π := IsDedekindDomain.HeightOneSpectrum.valuedAdicCompletion_surjective D.K v.1 _
  exact ⟨T', hT', top (S.top v j T hT).some (rel_of hq S.one_le (hT π hπ) (hT' π hπ) (fun _ => rfl) fun _ => by
    split; exacts [ArtinGaloisProofs.PartialUOperatorExistence.unif_ne hπ, one_ne_zero]) (gen _) fun k => mv _⟩

end ArtinSoluble.L.PatchedFamilies.OrdinaryEulerFactors
