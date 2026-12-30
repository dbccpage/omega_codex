import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.Kunneth.TensorComplex
import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.Projectors.DiagramChase
noncomputable section
namespace ArtinAllFields.EF.MC.MainConjecturePropagation.Lw
open CategoryTheory MonoidalCategory Sh Sh.Kunneth₂
open HomologicalComplex (homologyMap homologyMap_comp homologyFunctor)
open _root_.ArtinAllFields.OperatorCalculus (tens Htpy)
open _root_.ArtinAllFields.EF.Sh.OperatorProjectors (HAt hm)
variable {A : Type} [CommRing A] {P Q P' : ArtinAllFields.OperatorCalculus.Cx A} {k : ℤ}

section
variable {L N : Type} [CommRing L] [AddCommGroup N] [Module L N] (g : A →+* L)

def up : P.X k →ₛₗ[g] ((tens g).cx.obj P).X k :=
  letI := g.toAlgebra
  ⟨(TensorProduct.mk A L (P.X k) 1).toAddHom, fun a v => ((TensorProduct.mk A L (P.X k) 1).map_smul a v).trans (algebraMap_smul L a _).symm⟩

theorem map_up (f : P ⟶ Q) (v : P.X k) : (((tens g).cx.map f).f k).hom (up g v) = up g ((f.f k).hom v) := rfl

theorem d_up (j) (v : P.X k) : (((tens g).cx.obj P).d k j).hom (up g v) = up g ((P.d k j).hom v) := rfl

theorem up_ind {G : ((tens g).cx.obj P).X k → Prop} (a : ∀ (l : L) v, G (l • up g v)) (b : ∀ x y, G x → G y → G (x + y)) (z) : G z :=
  letI := g.toAlgebra
  TensorProduct.induction_on (R := A) (M := L) (N := P.X k) z ((congrArg G (zero_smul L _)).mp (a 0 0))
    (fun l v => (congrArg G (TensorProduct.tmul_eq_smul_one_tmul l v)).mpr (a l v)) b

theorem up_ext {f f' : ((tens g).cx.obj P).X k →ₗ[L] N} (h : ∀ v, f (up g v) = f' (up g v)) : f = f' :=
  LinearMap.ext (up_ind g (fun l v => by rw [map_smul, map_smul, h]) fun _ _ a b => by rw [map_add, map_add, a, b])

theorem up_desc (f : P.X k →ₛₗ[g] N) : ∃ F : ((tens g).cx.obj P).X k →ₗ[L] N, ∀ v, F (up g v) = f v :=
  letI := g.toAlgebra
  letI := Module.compHom N g
  haveI : IsScalarTower A L N := .of_algebraMap_smul fun _ _ => rfl
  ⟨LinearMap.liftBaseChange (R := A) L ⟨f.toAddHom, f.map_smulₛₗ⟩, fun v => one_smul L (f v)⟩

attribute [irreducible] up

theorem ext_up {f f' : ((tens g).cx.obj (P ⊗ Q)).X k →ₗ[L] N} (h : ∀ b (v : P.X (k - b)) (w : Q.X b), f (up g (tm k v w)) = f' (up g (tm k v w))) : f = f' :=
  letI := Module.compHom N g
  up_ext g (LinearMap.congr_fun (tensorObj_ext_tmul (f := ⟨(f.comp (up g)).toAddHom, (f.comp (up g)).map_smulₛₗ⟩) (g := ⟨(f'.comp (up g)).toAddHom, (f'.comp (up g)).map_smulₛₗ⟩) h))

variable (P Q) in
theorem exists_term (k) : ∃ e : ((tens g).cx.obj (P ⊗ Q)).X k ≅ ((tens g).cx.obj P ⊗ (tens g).cx.obj Q).X k,
    ∀ a b, a + b = k → ∀ (v : P.X a) (w : Q.X b), e.hom.hom (up g (tm k v w)) = tm k (up g v) (up g w) := by
  let _ := Module.compHom (((tens g).cx.obj P ⊗ (tens g).cx.obj Q).X k) g
  obtain ⟨F, hF⟩ := tensorObj_exists_lift (P := P) (Q := Q) (n := k) fun b => .mk₂ A (fun v w => tm k (up g v) (up g w)) (by intros; rw [map_add, map_add]; rfl)
    (by intros; rw [LinearMap.map_smulₛₗ, map_smul]; rfl) (by intros; rw [map_add, map_add]) (by intros; rw [LinearMap.map_smulₛₗ, map_smul]; rfl)
  obtain ⟨ν, hν⟩ := up_desc g ⟨F.toAddHom, F.map_smul⟩
  have hν (b) (v : P.X (k - b)) (w : Q.X b) : ν (up g (tm k v w)) = tm k (up g v) (up g w) := (hν _).trans (hF b v w)
  choose B hB using fun b (v : P.X (k - b)) => up_desc g ((up g).comp (tm (Q := Q) (b := b) k v))
  choose B' hB' using fun b => up_desc g ⟨⟨B b, fun _ _ => up_ext g fun _ => by simp only [LinearMap.add_apply, hB, LinearMap.comp_apply, map_add]⟩,
    fun _ _ => up_ext g fun _ => by simp only [LinearMap.smul_apply, hB, LinearMap.comp_apply, LinearMap.map_smulₛₗ, RingHom.id_apply]⟩
  obtain ⟨μ, hμ⟩ := tensorObj_exists_lift B'
  have hμ (b) (v : P.X (k - b)) (w : Q.X b) : μ (tm k (up g v) (up g w)) = up g (tm k v w) := by rw [hμ, hB']; exact hB b v w
  refine ⟨⟨ModuleCat.ofHom ν, ModuleCat.ofHom μ, ModuleCat.hom_ext (ext_up g fun b v w => (congrArg μ (hν b v w)).trans (hμ b v w)),
    ModuleCat.hom_ext (tensorObj_ext_tmul fun b => LinearMap.congr_fun₂ (f := (tm k).compr₂ (ν ∘ₗ μ)) (g := tm k) ?_)⟩, fun a b e => ?_⟩
  · exact up_ext g fun v => up_ext g fun w => (congrArg ν (hμ b v w)).trans (hν b v w)
  · obtain rfl : a = k - b := by omega
    exact hν b

variable (P Q) in
theorem exists_tens : ∃ e : (tens g).cx.obj (P ⊗ Q) ≅ (tens g).cx.obj P ⊗ (tens g).cx.obj Q,
    ∀ f f', (tens g).cx.map (f ⊗ₘ f') ≫ e.hom = e.hom ≫ ((tens g).cx.map f ⊗ₘ (tens g).cx.map f') := by
  choose e h using exists_term P Q g
  refine ⟨HomologicalComplex.Hom.isoOfComponents e ?_, fun f f' => HomologicalComplex.hom_ext _ _ fun k => ModuleCat.hom_ext (ext_up g fun b v w => ?_)⟩
  · rintro k _ rfl
    refine ModuleCat.hom_ext (ext_up g fun b v w => ?_)
    simp (disch := omega) only [ModuleCat.hom_comp, LinearMap.comp_apply, h, tensorObj_d_tmul, d_up, map_add, map_zsmul]
  · simp (disch := omega) only [HomologicalComplex.comp_f, HomologicalComplex.Hom.isoOfComponents_hom_f, ModuleCat.hom_comp, LinearMap.comp_apply, h, map_up, tensorHom_apply_tmul]

end

theorem exists_formal (e : HomotopyEquiv P Q) (z : ∀ k, P.d k (k + 1) = 0) (k) :
    ∃ σ : P.X k ≃ₗ[A] Q.homology k, ∀ (f : Q ⟶ Q) v, (homologyMap f k).hom (σ v) = σ (((e.hom ≫ f ≫ e.inv).f k).hom v) := by
  obtain ⟨q, su, ex, nat⟩ := Sh.OperatorProjectors.exists_cls k P (z k)
  have z (i) (e : i + 1 = k) : P.d i k = 0 := e ▸ z i
  refine ⟨.ofBijective q ⟨(injective_iff_map_eq_zero q).2 fun v e => ?_, su⟩ ≪≫ₗ (e.toHomologyIso k).toLinearEquiv, fun f v => ?_⟩
  · obtain ⟨w, rfl⟩ := (ex v).1 e
    rw [z _ (by omega)]; rfl
  · change _ = (e.toHomologyIso k).toLinearEquiv (q _)
    rw [nat, homologyMap_comp, homologyMap_comp]
    exact ((e.toHomologyIso k).toLinearEquiv.apply_symm_apply _).symm

variable {L : Type} [Field L] (g : A →+* L)

def Formal (Y : ArtinAllFields.OperatorCalculus.Cx L) : Prop := ∃ (P : ArtinAllFields.OperatorCalculus.Cx L) (_ : HomotopyEquiv P Y), ∀ k, P.d k (k + 1) = 0

theorem formal {u r} (b : Betti u P r) (un : IsUnit (g u)) {t} (ab : ∀ i > t, Subsingleton (P.X i)) : Formal ((tens g).cx.obj P) := by
  obtain ⟨Q, -, z, ⟨e⟩⟩ := (b.coeff (tens g)).exists_minimal un ⟨t, fun i l => Sh.OperatorProjectors.sub_tens g (ab i l)⟩
  exact ⟨Q, e, fun k => ModuleCat.hom_ext (by simpa [IsLocalRing.maximalIdeal_eq_bot, LinearMap.range_eq_bot] using z k (k + 1))⟩

def Crossed (Y Z : ArtinAllFields.OperatorCalculus.Cx L) (k : ℤ) (M : ModuleCat.{0} L) (op : (Y ⟶ Y) → (Z ⟶ Z) → M →ₗ[L] M) : Prop :=
  ∃ c : ∀ b, Y.homology (k - b) →ₗ[L] Z.homology b →ₗ[L] M, (∀ N : Submodule L M, (∀ b v w, c b v w ∈ N) → ∀ z, z ∈ N) ∧
    ∀ f f' b v w, op f f' (c b v w) = c b ((homologyMap f _).hom v) ((homologyMap f' _).hom w)

theorem Formal.crossed {Y Z : ArtinAllFields.OperatorCalculus.Cx L} (a : Formal Y) (b : Formal Z) (k) : Crossed Y Z k _ fun f f' => (homologyMap (f ⊗ₘ f') k).hom := by
  obtain ⟨P, e, z⟩ := a
  obtain ⟨Q, e', z'⟩ := b
  choose σ hσ using exists_formal e z
  choose σ' hσ' using exists_formal e' z'
  have inv {P Q Y Z : ArtinAllFields.OperatorCalculus.Cx L} (e : HomotopyEquiv P Y) (e' : HomotopyEquiv Q Z) : Htpy ((e.hom ⊗ₘ e'.hom) ≫ (e.inv ⊗ₘ e'.inv)) (𝟙 _) := by
    rw [tensorHom_comp_tensorHom, ← id_tensorHom_id]; exact htpy_tensor ⟨e.homotopyHomInvId⟩ ⟨e'.homotopyHomInvId⟩
  obtain ⟨τ, hτ⟩ := exists_formal ⟨e.hom ⊗ₘ e'.hom, e.inv ⊗ₘ e'.inv, (inv e e').some, (inv e.symm e'.symm).some⟩
    (fun k => ModuleCat.hom_ext (tensorObj_ext_tmul fun b v w => by rw [tensorObj_d_tmul (by omega), z, z']; simp)) k
  refine ⟨fun b => ((tm k).compl₁₂ (σ (k - b)).symm.toLinearMap (σ' b).symm.toLinearMap).compr₂ τ.toLinearMap,
    fun N h => τ.surjective.forall.2 (tensorObj_map_mem_of_tmul τ.toLinearMap N fun b v w => by simpa using h b (σ _ v) (σ' _ w)),
    fun f f' b => (σ _).surjective.forall.2 fun v => (σ' _).surjective.forall.2 fun w => ?_⟩
  simp only [LinearMap.compr₂_apply, LinearMap.compl₁₂_apply, LinearEquiv.coe_coe, hσ, hσ', hτ, LinearEquiv.symm_apply_apply, tensorHom_comp_tensorHom, tensorHom_apply_tmul]

theorem exists_cross (a : Formal ((tens g).cx.obj P)) (b : Formal ((tens g).cx.obj Q)) (t j : ℤ) :
    ∃ c : ∀ b, HAt g (t + j - b) P →ₗ[L] HAt g b Q →ₗ[L] HAt g j ((P ⊗ Q)⟦t⟧), (∀ N : Submodule L _, (∀ b v w, c b v w ∈ N) → ∀ z, z ∈ N) ∧
      ∀ f f' b v w, hm g j ((f ⊗ₘ f')⟦t⟧') (c b v w) = c b (hm g _ f v) (hm g _ f' w) := by
  obtain ⟨c, sp, nat⟩ := a.crossed b (t + j)
  obtain ⟨e, he⟩ := exists_tens P Q g
  have s : shiftFunctor _ t ⋙ (tens g).cx ⋙ homologyFunctor _ _ j ≅ (tens g).cx ⋙ homologyFunctor _ _ (t + j) :=
    Functor.isoWhiskerRight ((tens g).cx.commShiftIso t) (homologyFunctor _ _ j) ≪≫
      Functor.isoWhiskerLeft (tens g).cx (CochainComplex.ShiftSequence.shiftIso (ModuleCat L) t j (t + j) rfl)
  obtain ⟨τ, hτ⟩ : ∃ τ : HAt g j ((P ⊗ Q)⟦t⟧) ≃ₗ[L] ((tens g).cx.obj P ⊗ (tens g).cx.obj Q).homology (t + j),
      ∀ f f' z, τ (hm g j ((f ⊗ₘ f')⟦t⟧') z) = (homologyMap ((tens g).cx.map f ⊗ₘ (tens g).cx.map f') _).hom (τ z) := by
    refine ⟨(s.app _ ≪≫ (homologyFunctor _ _ _).mapIso e).toLinearEquiv, fun f f' z => ?_⟩
    have := congrArg (homologyMap · (t + j)) (he f f')
    simp only [homologyMap_comp] at this
    exact (congrArg (homologyMap e.hom (t + j)).hom congr($(s.hom.naturality (f ⊗ₘ f')).hom z)).trans congr(($this).hom ((s.hom.app _).hom z))
  refine ⟨fun b => (c b).compr₂ τ.symm.toLinearMap, fun N h => τ.symm.surjective.forall.2 (sp (N.comap τ.symm.toLinearMap) h), fun f f' b v w => ?_⟩
  exact τ.eq_symm_apply.2 ((hτ f f' _).trans ((congrArg _ (τ.apply_symm_apply (c b v w))).trans (nat _ _ b v w)))

end ArtinAllFields.EF.MC.MainConjecturePropagation.Lw
