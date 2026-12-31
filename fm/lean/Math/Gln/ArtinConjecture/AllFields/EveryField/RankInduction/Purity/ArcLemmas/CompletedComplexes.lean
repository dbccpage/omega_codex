import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.NegligibleBlockStrata
import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Exchange.Join.PartBaseChange
import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.ProductFormula
import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.NegligibleStrata
import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.OpenFace
import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.BaseChange
import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.Kunneth.FiniteRankMaps
import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.OperatorPushforward
import Gln.ArtinConjecture.AllFields.RigidSpaces.RieszProjector.Idempotent
import Gln.ArtinConjecture.AllFields.PatchedComplexes.RankOne.BarDomination
noncomputable section
namespace ArtinAllFields.EF.RankInduction₂.Purity₃.ArcLemmas.FaceFiniteModels
open CategoryTheory IsLocalRing Function ArtinSoluble.CA
open ArtinAllFields.OperatorCalculus (Coeff tens)
open Sh (Perf Betti Carries IsHomotopyEquivalence)
open Ex (OrdinaryComplexParts)
variable {B R : Type} {Ω : Type*} [CommRing B] [CommRing R] {γ : B →+* R} {P X Y : OrdinaryComplexParts B Ω} {u : B}

abbrev chg (C : Coeff γ) (X : OrdinaryComplexParts B Ω) : OrdinaryComplexParts R Ω := ⟨C.cx.obj X.X, fun T => C.cx.map (X.op T)⟩

theorem carries (C : Coeff γ) {f} (h : Carries f X.op Y.op) : Carries (C.cx.map f) (chg C X).op (chg C Y).op := fun T => ((CommSq.mk (h T)).map C.cx).w

theorem eqv_of {X Y : ArtinAllFields.OperatorCalculus.Cx B} {a : Ω → (X ⟶ X)} {b} : (∃ e : HomotopyEquiv X Y, ∀ T, ArtinAllFields.OperatorCalculus.Htpy (a T ≫ e.hom) (e.hom ≫ (b : Ω → (Y ⟶ Y)) T)) → OrdinaryComplexParts.Eqv ⟨X, a⟩ ⟨Y, b⟩ :=
  fun ⟨e, k⟩ => ⟨e, k, fun T => InductionComplexes.htpy_iff.2 (CommSq.vert_inv (f := (HomotopyCategory.quotient _ _).map (a T)) (i := (HomotopyCategory.quotient _ _).map (b T))
    (g := HomotopyCategory.isoOfHomotopyEquiv e) (h := HomotopyCategory.isoOfHomotopyEquiv e) ⟨InductionComplexes.htpy_iff.1 (k T)⟩).w⟩

theorem eqv_chg (C : Coeff γ) : X.Eqv Y → (chg C X).Eqv (chg C Y) := fun ⟨e, a, _⟩ => eqv_of ⟨C.F.mapHomotopyEquiv e, fun T => by
  have := C.F.mapHomotopy (a T).some
  rw [Functor.map_comp, Functor.map_comp] at this
  exact ⟨this⟩⟩

theorem perf_eqv (h : Perf u X.X) : X.Eqv Y → Perf u Y.X := fun ⟨e, _⟩ =>
  h.imp fun _ h => h.retract (f := e.hom) (g := e.inv) (k := 0) (by rw [pow_zero, one_smul]; exact ⟨e.homotopyInvHomId⟩)

theorem perf_baseChange (h : Perf u X.X) (γ : B →+* R) : Perf (γ u) (X.bc γ).X := h.imp fun _ h => h.coeff _

theorem perf_unit {v} {X : ArtinAllFields.OperatorCalculus.Cx B} (h : Perf (u * v) X) (un : IsUnit v) : Perf u X :=
  h.imp fun _ h i => (h i).imp fun k h => by rw [mul_comm, mul_pow, mul_smul] at h; exact h.of_smul (un.pow k)

variable (P X Y) in
def Short : Prop := ∃ i r, CyclicPatchedModules.IsSplit i r ∧ Carries i P.op X.op ∧ Carries r X.op Y.op

theorem Short.chg (C : Coeff γ) : Short P X Y → Short (chg C P) (chg C X) (chg C Y) := fun ⟨_, _, s, a, b⟩ => ⟨_, _, s.coeff C, carries C a, carries C b⟩

theorem Short.tri : Short P X Y → InductionComplexes.Tri P.op X.op Y.op := fun ⟨i, r, ⟨w, s⟩, a, b⟩ => by
  have se : (ShortComplex.mk _ _ w).ShortExact := HomologicalComplex.shortExact_of_degreewise_shortExact _ fun n => by
    obtain ⟨a, b, c, d, e⟩ := s n
    exact ShortComplex.Splitting.shortExact ⟨a, b, c, d, e⟩
  have ex {S : ShortComplex (ModuleCat.{0} B)} := (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact S).1
  exact ⟨i, r, fun T => ⟨⟨.ofEq (a T)⟩, ⟨.ofEq (b T)⟩⟩, fun j => ⟨se.δ j (j + 1) rfl, fun T =>
    (HomologicalComplex.HomologySequence.δ_naturality (S₁ := .mk _ _ w) (S₂ := .mk _ _ w) ⟨_, _, _, a T, b T⟩ se se j (j + 1) rfl).symm,
    ex (se.homology_exact₂ j), ex (se.homology_exact₃ j _ rfl), ex (se.homology_exact₁ j _ rfl)⟩⟩

theorem Short.perf : Short P X Y → Perf u P.X → Perf u Y.X → Perf u X.X := fun ⟨i, r, sp, _⟩ ⟨a, ha⟩ ⟨b, hb⟩ => ⟨b + a, fun j => by
  obtain ⟨⟨k, ha⟩, l, hb⟩ := And.intro (ha j) (hb j)
  rw [Finsupp.add_apply]
  exact ⟨k + l, ArtinAllFields.OperatorCalculus.RieszCalculus.of_eq (ArtinAllFields.OperatorCalculus.RieszCalculus.ghost (α := u ^ l • 𝟙 X.X) (β := u ^ k • 𝟙 X.X) (CyclicPatchedModules.Compression₂.weakKer sp) (by simpa using hb.precomp r) (by simpa using ha.postcomp i))
    (by simp [pow_add, mul_smul])⟩⟩

variable (X) in
def IsBoundedMultiplicative [Monoid Ω] : Prop := (∃ b, ∀ i > b, Subsingleton (X.X.X i)) ∧ ∃ f : Ω →* CategoryTheory.End X.X, ⇑f = X.op

theorem IsBoundedMultiplicative.chg [Monoid Ω] (C : Coeff γ) : IsBoundedMultiplicative X → IsBoundedMultiplicative (chg C X) := fun ⟨⟨b, h⟩, f, e⟩ =>
  ⟨⟨b, fun i l => ModuleCat.isZero_iff_subsingleton.1 (C.F.map_isZero (ModuleCat.isZero_iff_subsingleton.2 (h i l)))⟩,
    (C.cx.mapEnd _).comp f, funext fun T => congrArg C.cx.map (congrFun e T)⟩

theorem eqv_unit (C : Coeff (.id B)) (o : 𝟭 _ ⟶ C.F) (bij : ∀ r, Bijective (o.app (.of B (Fin r → B)))) (h : Perf u X.X) (un : IsUnit (γ u)) :
    ((chg C X).bc γ).Eqv (X.bc γ) := by
  obtain ⟨r, h⟩ := h
  let η := Functor.whiskerRight o (tens γ).F
  refine InductionComplexes.Eqv.symm (InductionComplexes.Eqv.of (Sh.ScalarKoszulComplex.isHomotopyEquivalence_map_app_of_betti (tens γ) (C.comp (tens γ)) η (fun r => ?_) h un) fun T => (NatTrans.mapHomologicalComplex η _).naturality (X.op T))
  exact @Functor.map_isIso _ _ _ _ _ _ (tens γ).F _ ((ConcreteCategory.isIso_iff_bijective _).2 (bij r))

variable (B) in
def bidual : Coeff (.id B) where
  F := ⟨fun M => .of B (Module.Dual B (Module.Dual B M)), fun f => ModuleCat.ofHom f.hom.dualMap.dualMap, fun _ => rfl, fun _ _ => rfl⟩
  additive := ⟨fun {M _ f g} => ModuleCat.hom_ext (LinearMap.ext fun x : Module.Dual B (Module.Dual B M) => LinearMap.ext fun ℓ =>
    (congrArg x (LinearMap.comp_add f.hom g.hom ℓ)).trans (x.map_add _ _))⟩
  smul {M _} a f := ModuleCat.hom_ext (LinearMap.ext fun x : Module.Dual B (Module.Dual B M) => LinearMap.ext fun ℓ =>
    (congrArg x (LinearMap.comp_smul ℓ a f.hom)).trans (x.map_smul a _))
  unit := ⟨(Module.evalEquiv B B).symm.toModuleIso⟩

theorem dual_of [IsNoetherianRing B] (J : Ideal B) (R M : Type) [CommRing R] [Algebra B R] [AddCommGroup M] [Module B M] [IsAdicComplete J R] :
    Bijective ((AdicCompletion.of J M).baseChange R).dualMap := by
  refine ⟨(injective_iff_map_eq_zero _).2 fun ℓ z => ?_, fun ℓ => ?_⟩
  · let ψ : AdicCompletion J M →ₗ[B] R := (LinearMap.liftBaseChangeEquiv R).symm ℓ
    refine (LinearMap.liftBaseChangeEquiv R).symm.map_eq_zero_iff.1 (LinearMap.ext fun x => IsHausdorff.haus' (I := J) (ψ x) fun n => SModEq.zero.2 ?_)
    obtain ⟨y, e⟩ := Submodule.mkQ_surjective _ (AdicCompletion.eval J M n x)
    have m : x - AdicCompletion.of J M y ∈ J ^ n • (⊤ : Submodule B (AdicCompletion J M)) := by
      rw [AdicCompletion.pow_smul_top_eq_ker_eval (IsNoetherian.noetherian J), LinearMap.mem_ker, map_sub, ← e]; exact sub_self _
    have o : ψ (AdicCompletion.of J M y) = 0 := LinearMap.congr_fun z (1 ⊗ₜ y)
    simpa only [Submodule.mem_comap, map_sub, o, sub_zero] using Submodule.smul_top_le_comap_smul_top _ ψ m
  · refine ⟨((AdicCompletion.ofLinearEquiv J R).symm.toLinearMap ∘ₗ (AdicCompletion.map J ((LinearMap.liftBaseChangeEquiv R).symm ℓ)).restrictScalars B).liftBaseChange R, ?_⟩
    ext y
    exact (one_smul R _).trans ((AdicCompletion.ofLinearEquiv J R).symm_apply_apply (ℓ (1 ⊗ₜ y)))

section
variable [IsCNL B]

variable (X) in
def hat : OrdinaryComplexParts B Ω := chg (ArtinAllFields.OperatorCalculus.compl (maximalIdeal B)) X

theorem perf_hat (h : Perf u X.X) : Perf u (hat X).X := h.imp fun _ h => h.coeff (ArtinAllFields.OperatorCalculus.compl (maximalIdeal B))

theorem eqv_hat (h : Perf u X.X) (un : IsUnit (γ u)) : ((hat X).bc γ).Eqv (X.bc γ) :=
  eqv_unit (ArtinAllFields.OperatorCalculus.compl (maximalIdeal B)) ⟨fun M => ModuleCat.ofHom (AdicCompletion.of (maximalIdeal B) M), fun _ _ _ => rfl⟩
    (fun r => have := isAdicComplete_of_finite (M := Fin r → B) (maximalIdeal B); AdicCompletion.of_bijective (maximalIdeal B) (Fin r → B)) h un

theorem fin_hat [Monoid Ω] (n : IsBoundedMultiplicative X) (h : Perf u (hat X).X) (un : IsUnit (γ u)) : ((hat X).bc γ).IsFin :=
  have k := (n.chg (ArtinAllFields.OperatorCalculus.compl (maximalIdeal B))).chg (tens γ)
  ⟨⟨_, un, perf_baseChange h γ⟩, k.1, k.2⟩

theorem contract {Z : ArtinAllFields.OperatorCalculus.Cx B} (c : ∀ i, IsAdicComplete (maximalIdeal B) (Z.X i)) (h : ArtinAllFields.OperatorCalculus.Null (residue B) (𝟙 Z)) : Betti 1 Z 0 := by
  obtain ⟨v, e, s⟩ := ArtinAllFields.OperatorCalculus.Mod.exists_small (x := residue B) residue_surjective (ArtinAllFields.OperatorCalculus.Mod.cl (𝟙 Z))
  have i (i) : IsIso ((𝟙 Z - v).f i) := ArtinAllFields.OperatorCalculus.Mod.Sm.isIso (J := maximalIdeal B) (by simpa [ker_residue] using s i (ArtinAllFields.OperatorCalculus.Mod.rk_cl.2 (h i)))
  have := HomologicalComplex.Hom.isIso_of_components (𝟙 Z - v)
  obtain ⟨H⟩ := ArtinAllFields.OperatorCalculus.Mod.cl_eq.1 (e.trans (mul_one (ArtinAllFields.OperatorCalculus.Mod.cl (𝟙 Z)))).symm
  have k := (Homotopy.equivSubZero H).compRight (inv (𝟙 Z - v))
  rw [IsIso.hom_inv_id] at k
  exact fun j => ⟨0, by simpa using ArtinAllFields.OperatorCalculus.Htpy.null (.id B) ⟨k⟩ j⟩

theorem eqv_near {f : X.X ⟶ Y.X} (h : Sh.Near (residue B) f) (c : Carries f X.op Y.op) : (hat X).Eqv (hat Y) := by
  have co (M) : IsAdicComplete (maximalIdeal B) ((ArtinAllFields.OperatorCalculus.compl (maximalIdeal B)).F.obj M) := AdicCompletion.isAdicComplete (IsNoetherian.noetherian _)
  unfold hat
  generalize ArtinAllFields.OperatorCalculus.compl (maximalIdeal B) = C at co
  have k := contract (Z := C.cx.obj (CochainComplex.mappingCone f)) (fun _ => co _) fun i => by rw [← C.cx.map_id]; exact C.rankAt (h i)
  have e := CochainComplex.mappingCone.mapHomologicalComplexIso f C.F
  have he {Y Z : ArtinAllFields.OperatorCalculus.Cx B} {g : Y ⟶ Z} (k : Betti 1 (CochainComplex.mappingCone g) 0) : IsHomotopyEquivalence g :=
    k.isHomotopyEquivalence_coeff_map (g := .id B) ⟨𝟭 _, fun _ _ => rfl, ⟨.refl _⟩⟩ isUnit_one
  exact InductionComplexes.Eqv.of (he (k.retract (f := e.hom) (g := e.inv) (k := 0) ⟨.ofEq (by simp)⟩)) (carries C c)

theorem model {X' Y' Z : OrdinaryComplexParts B Ω} (s : Short P X' Y') (a : X'.Eqv X) (b : Y'.Eqv Y) (c : (hat Y).Eqv (hat Z)) (hP : Perf u P.X) (hZ : Perf u Z.X) :
    Perf u (hat X).X ∧ ∀ {R : Type} [CommRing R] (γ : B →+* R), IsUnit (γ u) → ∀ Z', (Z.bc γ).Eqv Z' → InductionComplexes.Tri (P.bc γ).op ((hat X).bc γ).op Z'.op :=
  have s : Short (hat P) (hat X') (hat Y') := s.chg _
  have a : (hat X').Eqv (hat X) := eqv_chg _ a
  have c : (hat Y').Eqv (hat Z) := (eqv_chg _ b).trans c
  ⟨perf_eqv (s.perf (perf_hat hP) (perf_eqv (perf_hat hZ) c.symm)) a,
    fun γ un _ e => (s.chg (tens γ)).tri.congr (eqv_hat hP un) (a.bc γ) (((c.bc γ).trans (eqv_hat hZ un)).trans e)⟩

def DualIso {M N : ModuleCat.{0} B} (g : M ⟶ N) : Prop := ∀ (R : Type) [CommRing R] [Algebra B R] [Module.Finite B R], Bijective (g.hom.baseChange R).dualMap

theorem dualIso_of (M : ModuleCat.{0} B) : DualIso (M := M) (ModuleCat.ofHom (AdicCompletion.of (maximalIdeal B) M)) := fun R _ _ _ => by
  have := isAdicComplete_of_finite (M := R) (maximalIdeal B)
  exact dual_of (maximalIdeal B) R M

variable (B) in
theorem exists_of : ∃ o : 𝟭 _ ⟶ (ArtinAllFields.OperatorCalculus.compl (maximalIdeal B)).F, ∀ M, DualIso (o.app M) :=
  ⟨⟨fun M => ModuleCat.ofHom (AdicCompletion.of (maximalIdeal B) M), fun _ _ _ => rfl⟩, dualIso_of⟩

theorem iso_bidual {M N : ModuleCat.{0} R} (g : M ⟶ N) (k : Bijective g.hom.dualMap) : IsIso ((bidual R).F.map g) :=
  (LinearEquiv.ofBijective _ k).dualMap.toModuleIso.isIso_hom

theorem DualIso.tens {M N : ModuleCat.{0} B} {g : M ⟶ N} (h : DualIso g) (su : Surjective γ) : Bijective ((tens γ).F.map g).hom.dualMap :=
  letI := γ.toAlgebra
  haveI : Module.Finite B R := .of_surjective (Algebra.linearMap B R) su
  h R

theorem eqv_nat {C : Coeff (.id B)} (o : 𝟭 _ ⟶ C.F) (T : Coeff γ) (D : Coeff (.id R)) (h : ∀ M, IsIso (D.F.map (T.F.map (o.app M)))) :
    (chg D (chg T X)).Eqv (chg D (chg T (chg C X))) := by
  have he {Y Z : ArtinAllFields.OperatorCalculus.Cx R} {g : Y ⟶ Z} (k : ∀ i, IsIso (g.f i)) : IsHomotopyEquivalence g := have := HomologicalComplex.Hom.isIso_of_components g; ⟨.ofIso (asIso g), rfl⟩
  refine InductionComplexes.Eqv.of ?_ (carries D (carries T (X := X) (Y := chg C X) (f := (NatTrans.mapHomologicalComplex o _).app X.X)
    fun a => (NatTrans.mapHomologicalComplex o _).naturality (X.op a)))
  exact he fun i => h (X.X.X i)

theorem baseChange_eq_chg (X : OrdinaryComplexParts B Ω) : X.bc γ = chg (tens γ) X := rfl

theorem eqv_bidual (su : Surjective γ) : (chg (bidual R) (X.bc γ)).Eqv (chg (bidual R) ((hat X).bc γ)) := by
  obtain ⟨o, h⟩ := exists_of B
  rw [baseChange_eq_chg, baseChange_eq_chg, hat]
  exact eqv_nat o _ _ fun M => iso_bidual _ ((h M).tens su)

omit [IsCNL B] in
theorem eqv_comp {C : Coeff (.id B)} {Z} (h : ((chg C X).bc γ).Eqv Z) : InductionComplexes.Eqv (fun T => (C.comp (tens γ)).cx.map (X.op T)) Z.op := by
  have k (D : Coeff γ) (h : (chg D (chg C X)).Eqv Z) : InductionComplexes.Eqv (fun T => (C.comp D).cx.map (X.op T)) Z.op := h
  exact k _ h

variable (Ω γ) in
theorem exists_coeff (un : IsUnit (γ u)) : ∃ (B' : Type) (_ : CommRing B') (π : B →+* B') (γ' : B' →+* R) (Φ : Coeff γ'), (∀ a, γ a = 0 → π a = 0) ∧
    ∀ {X : OrdinaryComplexParts B Ω} {X'}, Perf u (hat X).X → (X.bc π).Eqv X' → InductionComplexes.Eqv (fun T => Φ.cx.map (X'.op T)) ((hat X).bc γ).op := by
  obtain ⟨B', _, π, γ', su, z, rfl⟩ : ∃ (B' : Type) (_ : CommRing B') (π : B →+* B') (γ' : B' →+* R), Surjective π ∧ (∀ a, γ a = 0 → π a = 0) ∧ γ'.comp π = γ :=
    ⟨_, _, Ideal.Quotient.mk _, γ.kerLift, Ideal.Quotient.mk_surjective, fun _ z => Ideal.Quotient.eq_zero_iff_mem.2 z, rfl⟩
  refine ⟨B', _, π, _, (bidual B').comp (tens γ'), z, fun {X X'} h e => ?_⟩
  have a := ((eqv_chg (bidual B') e.symm).trans (eqv_bidual su)).bc γ'
  have b := eqv_unit (γ := γ') (bidual B') ⟨fun M => ModuleCat.ofHom (Module.Dual.eval B' M), fun _ _ _ => rfl⟩ (fun r => Module.bijective_dual_eval B' (Fin r → B')) (perf_baseChange h π) un
  exact eqv_comp ((a.trans b).trans ((hat X).baseChange_baseChange₂ π γ'))
end

section
open Sh _root_.ArtinAllFields.Cx
variable {p N M : ℕ} [Fact p.Prime] {E : ArtinSoluble.ImagQuad p} {F : Fld E} (D : Sh.Num F) {S : F.Lev} {A A' : ℕ → Type} [∀ j, CommRing (A j)] [∀ j, CommRing (A' j)]
  [∀ j, Algebra ℤ_[p] (A j)] (x : StageRingProduct A →+* B) (𝒜 : ℕ → Set (Pos D.K)) (y : Sh.Datum N (StageRingProduct A) S) (K : Sh.Blk N M D.K) (V : Sh.Tower M D.K A) (T : Ω → D.Ops N S A)

def oo : OrdinaryComplexParts B Ω := ⟨D.patchedFlagComplex x 𝒜 y, fun a => D.patchedOperatorEnd x 𝒜 (T a) y⟩
def bb : OrdinaryComplexParts B Ω := ⟨(D.bcx x 𝒜 y K).obj V, fun a => (D.blockPatchedOperator x 𝒜 (T a) y K).app V⟩

theorem oo_baseChange_eqv (γ : B →+* R) : ((oo D x 𝒜 y T).bc γ).Eqv (oo D (γ.comp x) 𝒜 y T) := by
  obtain ⟨i⟩ := nonempty_patF_comp_tens_iso x γ
  exact InductionComplexes.Eqv.iso (i.app _) fun a => i.hom.naturality _

theorem bb_baseChange_eqv (γ : B →+* R) : ((bb D x 𝒜 y K V T).bc γ).Eqv (bb D (γ.comp x) 𝒜 y K V T) := by
  obtain ⟨i⟩ := nonempty_patF_comp_tens_iso x γ
  exact InductionComplexes.Eqv.iso (i.app _) fun a => i.hom.naturality _

theorem push_hom (φ : ∀ i : Pat.StageIndex₂, A' i.1 →+* A i.1) : ∃ f : D.Ops N S A' →* D.Ops N S A, ⇑f = D.push S φ :=
  ⟨⟨⟨D.push S φ, funext fun i => (Oper.pushHom (φ i) le_rfl).map_one⟩, fun _ _ => funext fun i => (Oper.pushHom (φ i) le_rfl).map_mul _ _⟩, rfl⟩

variable {D x 𝒜 y K V T}

theorem neat_oo_of_isSupp [Monoid Ω] (su : ∀ m, D.X.IsSupp (D.lev S m) (𝒜 m)) (h : ∃ f : Ω →* _, ⇑f = T) : IsBoundedMultiplicative (oo D x 𝒜 y T) := by
  obtain ⟨T, rfl⟩ := h
  refine ⟨⟨0, fun k l => Sh.OperatorProjectors.sub_tens (Y := ArtinAllFields.OperatorCalculus.pi _) x ⟨fun _ _ => funext fun _ => (Pat.RankOne₂.cx_pos _ l).elim _ _⟩⟩,
    MonoidHom.comp ⟨⟨fun T => D.patchedOperatorEnd x 𝒜 T y, ?_⟩, fun _ _ => ?_⟩ T, rfl⟩
  · refine (congrArg (patchingFunctor x).map (funext fun i => ?_)).trans ((patchingFunctor x).map_id _)
    simp only [Oper.on, dif_pos (su i.2)]; rfl
  · refine (congrArg (patchingFunctor x).map (funext fun i => ?_)).trans ((patchingFunctor x).map_comp _ _)
    simp only [CategoryTheory.Pi.comp_apply, Oper.on, dif_pos (su i.2)]; rfl

theorem neat_bb_of_isSupp_of_within [Monoid Ω] (su : ∀ m, D.X.IsSupp (D.lev S m) (𝒜 m)) (h : ∃ f : Ω →* _, ⇑f = T) (w : ∃ b, ∀ i, Within b (V i)) : IsBoundedMultiplicative (bb D x 𝒜 y K V T) := by
  obtain ⟨⟨T, rfl⟩, b, w⟩ := And.intro h w
  have k (Φ : Sh.Tower M D.K A ⥤ ArtinAllFields.OperatorCalculus.Cx B) (f : D.Ops N S A → CategoryTheory.End Φ) (o : f 1 = 1) (m : ∀ a b, f (a * b) = f a * f b)
      (bd : ∀ i > (b : ℤ), Subsingleton ((Φ.obj V).X i)) : IsBoundedMultiplicative ⟨Φ.obj V, fun a => (f (T a)).app V⟩ :=
    ⟨⟨_, bd⟩, MonoidHom.comp ⟨⟨fun T => (f T).app V, NatTrans.congr_app o V⟩, fun _ _ => NatTrans.congr_app (m ..) V⟩ T, rfl⟩
  exact k (D.bcx x 𝒜 y K) (D.blockPatchedOperator x 𝒜 · y K) (patchOp_one _ _ _ _ _ su) (fun _ _ => patchOp_mul ..) (patch_above _ _ _ _ _ fun i k l => w i k (by omega))

theorem hat_bb_faces_eqv [IsCNL B] {n n' : ℕ} (n0 : NeZero n) (n1 : NeZero n') (e : n + n' = N) (ok : y.Ok) (ae : FactorsThroughGerm x) (full : S.Full) (hp : (p : ResidueField B) = 0)
    (le : K.V ⊆ wild p _) (pos : ∀ v ∈ K.V, K.o v + M ≤ n ∨ n ≤ K.o v) (test : Sh.IsTest p K.V V)
    (ng : ∀ J : S.Fam N, S.IsFamily J → (∃ s : Bool, ∀ v i, i ∈ J v ↔ (i.1 < n ↔ s)) ∨ D.Negligible (y.map ((residue B).comp x)) K J) :
    (hat (bb D x (D.faces n n' S ∅) y K V T)).Eqv (hat (bb D x ⊥ y K V T)) := by
  subst e
  have su (m) : D.X.IsSupp (D.lev S m) (D.faces n n' S ∅ m) ∧ D.X.IsSupp (D.lev S m) ((⊥ : ℕ → Set _) m) := ⟨D.faces_isSupp _ m, fun _ h => h.elim⟩
  have nr := D.near_res bot_le su ok ae full (residue B) hp le (fun m => ⟨Face.blk_inv (D.isLev S m) pos _, fun _ _ _ _ _ _ h => h.elim⟩) test
    (.of_forall fun m I h f => (ng _ (D.isFamily_fam f m)).resolve_left fun ⟨s, k⟩ => (D.mem_faces f (b := s) (by ext; simp [k, faceFam]) ∅).1 h.1)
  have k {Φ Ψ : Sh.Tower M D.K A ⥤ ArtinAllFields.OperatorCalculus.Cx B} {r : Φ ⟶ Ψ} (a b) (c : Carries (ι := D.Ops (n + n') S A) r a b) (h : Sh.Near (residue B) (r.app V)) :
      (hat ⟨Φ.obj V, fun o => (a (T o)).app V⟩).Eqv (hat ⟨Ψ.obj V, fun o => (b (T o)).app V⟩) := eqv_near h fun o => NatTrans.congr_app (c (T o)) V
  exact k (D.blockPatchedOperator x _ · y K) (D.blockPatchedOperator x ⊥ · y K) (patchRes_op _ _ _ _ _ bot_le su) nr
end

end ArtinAllFields.EF.RankInduction₂.Purity₃.ArcLemmas.FaceFiniteModels
