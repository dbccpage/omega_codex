import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.Multiplicities.GeneralisedEigenspace
import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.Patching
import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.CuspLineDefs
noncomputable section
namespace ArtinAllFields.EF.MC.GeneralisedEigenspace₂
open Module LinearMap Polynomial Sh TensorProduct
variable {A K L V H H' ι : Type} [CommRing A] [Field K] [Field L] [AddCommGroup V] [AddCommGroup H] [Module K H] [AddCommGroup H'] [Module L H']

section
variable [Module K V] {Z : Submodule K V} {π : V →ₗ[K] H} {M N : End K V} {w t : End K H}

variable (Z π) in
def rel : Subalgebra K (End K V × End K H) where
  carrier := {x | ∀ z ∈ Z, x.1 z ∈ Z ∧ π (x.1 z) = x.2 (π z)}
  mul_mem' a b z m := ⟨(a _ (b z m).1).1, (a _ (b z m).1).2.trans (congrArg _ (b z m).2)⟩
  add_mem' a b z m := ⟨Z.add_mem (a z m).1 (b z m).1, by simp [a z m, b z m]⟩
  algebraMap_mem' c z m := ⟨Z.smul_mem c m, π.map_smul c z⟩

theorem rel_aeval (h : (M, w) ∈ rel Z π) (q : K[X]) : (aeval M q, aeval w q) ∈ rel Z π :=
  aeval_prod_apply (M, w) q ▸ Algebra.adjoin_singleton_le h (aeval_mem_adjoin_singleton K _)

theorem aeval_ker {h} (e : w h = 0) (q : K[X]) : aeval w q h = q.eval 0 • h := End.aeval_apply_of_mem_apply_eq_smul (by simpa)

theorem gen_le {T : ι → End K H} {t} (c : ∀ a, Commute (T a) w) (h : ker w ≤ HomotopyMultiplicities.eig T t) : w.maxGenEigenspace 0 ≤ HomotopyMultiplicities.eig T t := fun v m => by
  obtain ⟨k, e⟩ := (End.mem_maxGenEigenspace ..).1 m
  rw [zero_smul, sub_zero] at e; clear m
  induction k generalizing v with
  | zero => exact (show v = 0 from e) ▸ zero_mem _
  | succ k ih =>
    refine HomotopyMultiplicities.mem_eig.2 fun a => ?_
    obtain ⟨i, hi⟩ := HomotopyMultiplicities.mem_eig.1 (ih (w v) e) a
    obtain ⟨j, hj⟩ := HomotopyMultiplicities.mem_eig.1 (h ((LinearMap.congr_fun (((c a).sub_left ((Commute.one_left w).smul_left (t a))).pow_left i).eq v).symm.trans hi)) a
    exact ⟨j + i, by rw [pow_add]; exact hj⟩

variable [FiniteDimensional K V]

variable (M) in
def cof : K[X] := M.charpoly /ₘ X ^ M.charpoly.natTrailingDegree
variable (M) in
theorem cof_ne : (cof M).eval 0 ≠ 0 := by
  simpa [rootMultiplicity_eq_natTrailingDegree', cof] using eval_divByMonic_pow_rootMultiplicity_ne_zero 0 M.charpoly_monic.ne_zero
theorem cof_mem (x) : aeval M (cof M) x ∈ M.maxGenEigenspace 0 := (End.mem_maxGenEigenspace ..).2 ⟨M.charpoly.natTrailingDegree, by
  simpa [rootMultiplicity_eq_natTrailingDegree', cof, aeval_self_charpoly] using congrArg (aeval M · x) (pow_mul_divByMonic_rootMultiplicity_eq M.charpoly 0)⟩

theorem sandwich (sur : ∀ h, h ∈ Z.map π) (h : (M, w) ∈ rel Z π) {U} (le : U ≤ ker w) : finrank K U ≤ M.charpoly.natTrailingDegree ∧
    (M.charpoly.natTrailingDegree ≤ finrank K U → ∀ x ∈ rel Z π, U ≤ ker x.2 → aeval M (cof M) * x.1 * aeval M (cof M) = 0) := by
  rw [← finrank_maxGenEigenspace_zero_eq]
  have r := rel_aeval h (cof M)
  have l : U ≤ (M.maxGenEigenspace 0 ⊓ Z).map π := fun u m => by
    obtain ⟨z, k, rfl⟩ := sur u
    exact (Submodule.smul_mem_iff _ (cof_ne M)).1 ⟨_, ⟨cof_mem z, (r z k).1⟩, (r z k).2.trans (aeval_ker (le m) _)⟩
  have h₁ := Submodule.finrank_mono l
  have h₂ := HomotopyMultiplicities.rank_add π (M.maxGenEigenspace 0 ⊓ Z)
  have h₃ := Submodule.finrank_mono (inf_le_left (a := M.maxGenEigenspace 0) (b := Z))
  refine ⟨by omega, fun _ x m k => LinearMap.ext fun v => ?_⟩
  have a := (Submodule.eq_of_le_of_finrank_le (inf_le_left (a := M.maxGenEigenspace 0) (b := Z)) (by omega)).ge (cof_mem v)
  have b := k ((Submodule.eq_of_le_of_finrank_le l (by omega)).ge ⟨_, a, rfl⟩)
  have c := mul_mem r m _ a.2
  exact (Submodule.finrank_eq_zero (S := M.maxGenEigenspace 0 ⊓ Z ⊓ ker π) |>.1 (by omega)).le
    ⟨⟨cof_mem _, c.1⟩, c.2.trans ((congrArg (aeval w (cof M)) b).trans (map_zero _))⟩
end

section
variable {m : ℕ} {f : A →+* K} {g : A →+* L} {M N : Matrix (Fin m) (Fin m) A}

variable (f) in
def at_ : Matrix (Fin m) (Fin m) A →+* End K (Fin m → K) := Matrix.toLinAlgEquiv'.toRingHom.comp f.mapMatrix
theorem at_smul (c : A) : at_ f (c • M) = f c • at_ f M :=
  (congrArg Matrix.toLin' (by ext; simp : (c • M).map f = f c • M.map f)).trans (map_smul _ _ _)
theorem at_eq {θ : K} : at_ f M = θ • at_ f N ↔ ∀ i j, f (M i j) = θ * f (N i j) := by
  change Matrix.toLin' (M.map f) = θ • Matrix.toLin' (N.map f) ↔ _
  rw [← _root_.map_smul, EmbeddingLike.apply_eq_iff_eq, ← Matrix.ext_iff]; rfl
theorem at_charpoly : (at_ f M).charpoly = M.charpoly.map f := (Matrix.charpoly_toLin' _).trans (M.charpoly_map f)
theorem at_cof : aeval (at_ f M) (cof (at_ f M)) = at_ f (aeval M (M.charpoly /ₘ X ^ (at_ f M).charpoly.natTrailingDegree)) := by
  rw [map_aeval_eq_aeval_map (φ := f) (RingHom.ext fun c => by simp [Algebra.algebraMap_eq_smul_one, at_smul]), map_divByMonic _ (monic_X_pow _), cof]
  simp [at_charpoly]
theorem ord_le (le : RingHom.ker f ≤ RingHom.ker g) : (at_ f M).charpoly.natTrailingDegree ≤ (at_ g M).charpoly.natTrailingDegree :=
  natTrailingDegree_le_of_ne_zero fun h => coeff_natTrailingDegree_ne_zero.2 (at_ g M).charpoly_monic.ne_zero (by
    simp only [at_charpoly, coeff_map] at h ⊢; exact le h)

variable {𝓔 : Type} [Ring 𝓔] {ρ : 𝓔 →+* End K H} {σ : 𝓔 →+* End L H'}

variable (f g ρ σ) in
def Spec : Prop := RingHom.ker f ≤ RingHom.ker g ∧ ∃ (m : ℕ) (M : 𝓔 → Matrix (Fin m) (Fin m) A) (Z : Submodule K (Fin m → K)) (π : _ →ₗ[K] H) (e : (Fin m → L) ≃ₗ[L] H'),
  (∀ h, h ∈ Z.map π) ∧ ∀ T, (at_ f (M T), ρ T) ∈ rel Z π ∧ e.conjAlgEquiv L (at_ g (M T)) = σ T

theorem Spec.finite : Spec f g ρ σ → FiniteDimensional K H ∧ FiniteDimensional L H' :=
  fun ⟨_, _, _, _, π, e, s, _⟩ => ⟨.of_surjective π fun h => (s h).imp fun _ => And.right, e.finiteDimensional⟩

theorem Spec.singular (s : Spec f g ρ σ) {T} (ne : ker (ρ T) ≠ ⊥) : (σ T).HasEigenvalue 0 := by
  obtain ⟨_, _⟩ := s.finite
  obtain ⟨le, m, M, Z, π, e, sur, h⟩ := s
  have := ((Submodule.one_le_finrank_iff.2 ne).trans (sandwich sur (h T).1 le_rfl).1).trans (ord_le le)
  rw [← e.charpoly_conj] at this
  rw [End.hasEigenvalue_iff_isRoot_charpoly, IsRoot, ← coeff_zero_eq_eval_zero, ← (h T).2]
  exact coeff_eq_zero_of_lt_natTrailingDegree this

theorem Spec.rigid (s : Spec f g ρ σ) {n : ι → 𝓔} {T : ι → End K H} {T' : ι → End L H'} {t : ι → K} {t' : ι → L} (hn : ∀ a, ρ (n a) = T a - t a • 1) (hn' : ∀ a, σ (n a) = T' a - t' a • 1)
    (c : ∀ a b, Commute (T' a) (T' b)) (dim : finrank L (HomotopyMultiplicities.eig T' t') ≤ finrank K (HomotopyMultiplicities.eig T t)) (ne : HomotopyMultiplicities.eig T' t' ≠ ⊥)
    {x} (cx : ∀ a, Commute (σ x) (T' a)) {θ : K} (hθ : ∀ h ∈ HomotopyMultiplicities.eig T t, ρ x h = θ • h) :
    ∃ b c, g c ≠ 0 ∧ f c * θ = f b ∧ ∀ h ∈ HomotopyMultiplicities.eig T' t', σ x h = (g b / g c) • h := by
  obtain ⟨_, _⟩ := s.finite
  obtain ⟨w, k, k', gen⟩ : ∃ w, HomotopyMultiplicities.eig T t ≤ ker (ρ w) ∧ HomotopyMultiplicities.eig T' t' ≤ ker (σ w) ∧ (σ w).maxGenEigenspace 0 ≤ HomotopyMultiplicities.eig T' t' := by
    let C := (Subring.centralizer (Set.range T')).comap σ
    let n' (a) : C := ⟨n a, by rintro _ ⟨b, rfl⟩; change Commute _ (σ _); rw [hn']; exact (c b a).sub_right (.smul_right (.one_right _) _)⟩
    obtain ⟨w, m, l⟩ := HomotopyMultiplicities.exists_ker_le (σ.comp C.subtype) (n := n') hn' c (finrank K H ⊔ finrank L H')
    exact ⟨w, HomotopyMultiplicities.eig_le_ker (ρ.comp C.subtype) (n := n') hn le_sup_left m, HomotopyMultiplicities.eig_le_ker (σ.comp C.subtype) (n := n') hn' le_sup_right m,
      gen_le (fun a => w.2 _ ⟨a, rfl⟩) l⟩
  obtain ⟨le, m, M, Z, π, e, sur, h⟩ := s
  obtain ⟨h₁, z⟩ := sandwich sur (h w).1 k
  have h₂ := ord_le (M := M w) le
  have h₃ := Submodule.finrank_mono gen
  rw [finrank_maxGenEigenspace_zero_eq, ← (h w).2, show (e.conjAlgEquiv L (at_ g (M w))).charpoly = _ from e.charpoly_conj _] at h₃
  replace z := z (by omega) (at_ f (M x) - θ • 1, ρ x - θ • 1) (sub_mem (h x).1 (Subalgebra.algebraMap_mem _ θ)) fun h m => sub_eq_zero.2 (hθ h m)
  obtain ⟨E, ef, eg⟩ : ∃ E, aeval (at_ f (M w)) (cof (at_ f (M w))) = at_ f E ∧ aeval (at_ g (M w)) (cof (at_ g (M w))) = at_ g E :=
    ⟨_, at_cof, by rw [h₂.antisymm (by omega), at_cof]⟩
  obtain ⟨q, q0, act⟩ : ∃ q : L, q ≠ 0 ∧ ∀ h ∈ HomotopyMultiplicities.eig T' t', e.conjAlgEquiv L (at_ g E) h = q • h :=
    ⟨_, cof_ne (at_ g (M w)), fun _ m => by rw [← eg, ← aeval_algHom_apply, (h w).2, aeval_ker (k' m)]⟩
  rw [ef, mul_sub, sub_mul, sub_eq_zero, mul_smul_one, smul_mul_assoc, ← map_mul, ← map_mul, ← map_mul, at_eq] at z
  obtain ⟨i, j, ne⟩ : ∃ i j, g ((E * E) i j) ≠ 0 := by
    by_contra! z
    obtain ⟨v, m, ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot ne
    have := congrArg (e.conjAlgEquiv L · v) ((at_eq (M := E * E) (N := 0) (f := g) (θ := 0)).2 (by simpa))
    simp only [map_mul, End.mul_apply, act v m, _root_.map_smul] at this
    simp [q0, ne] at this
  refine ⟨(E * M x * E) i j, _, ne, by rw [z, mul_comm], fun v m => ?_⟩
  have := congrArg (e.conjAlgEquiv L · v) ((at_eq (M := E * M x * E) (N := E * E) (f := g) (θ := g ((E * M x * E) i j) / g ((E * E) i j))).2 fun a b => by
    rw [div_mul_eq_mul_div, eq_div_iff ne, ← map_mul, ← map_mul, ← RingHom.sub_mem_ker_iff]
    exact le (by simp [z]; ring))
  simp only [map_mul, End.mul_apply, act v m, _root_.map_smul, LinearMap.smul_apply, (h x).2, act _ (HomotopyMultiplicities.map_mem (σ x) (fun a => LinearMap.congr_fun (cx a).eq) v m)] at this
  exact smul_right_injective _ (mul_ne_zero q0 q0) (by dsimp only; linear_combination (norm := module) this)
end

open CategoryTheory hiding End Free
open HomologicalComplex
open ArtinAllFields.OperatorCalculus (tens Htpy)
variable {Y P : ArtinAllFields.OperatorCalculus.Cx A} {Y₁ : ArtinAllFields.OperatorCalculus.Cx K} {Y₂ : ArtinAllFields.OperatorCalculus.Cx L} {f : A →+* K} {g : A →+* L}

scoped instance (priority := high) proj : Module.Projective K H := .of_basis (Basis.ofVectorSpace K H)

def hm (j : ℤ) : CategoryTheory.End Y →ₐ[A] End A (Y.homology j) := .mk'
  (.mk' ⟨⟨fun T => (homologyMap T j).hom, congrArg ModuleCat.Hom.hom (homologyMap_id Y j)⟩, fun a b => congrArg ModuleCat.Hom.hom (homologyMap_comp b a j)⟩ fun a b => congrArg ModuleCat.Hom.hom (homologyMap_add a b j))
  fun c T => congrArg ModuleCat.Hom.hom (ShortComplex.homologyMap_smul ((shortComplexFunctor _ _ j).map T) c)

variable (Y₁) in
theorem exists_class (j : ℤ) : ∃ (i : Y₁.homology j →ₗ[K] Y₁.X j) (π : Y₁.X j →ₗ[K] Y₁.homology j), (∀ h, (Y₁.d j (j + 1)).hom (i h) = 0 ∧ π (i h) = h) ∧
    (∀ y, π ((Y₁.d (j - 1) j).hom y) = 0) ∧ ∀ z, (Y₁.d j (j + 1)).hom z = 0 →
      (π z = 0 → ∃ y, (Y₁.d (j - 1) j).hom y = z) ∧ ∀ T : Y₁ ⟶ Y₁, π ((T.f j).hom z) = hm j T (π z) := by
  have ap {U V W V' : ModuleCat K} {a : U ⟶ V} {b : V ⟶ W} {c : U ⟶ V'} {d} (h : a ≫ b = c ≫ d) (x) : b.hom (a.hom x) = d.hom (c.hom x) := congr($h x)
  obtain ⟨r, hr⟩ := (Y₁.iCycles j).hom.exists_leftInverse_of_injective (ModuleCat.ker_eq_bot_of_mono _)
  obtain ⟨s, hs⟩ := (Y₁.homologyπ j).hom.exists_rightInverse_of_surjective (ModuleCat.range_eq_top_of_epi _)
  have hr (x) : r ((Y₁.iCycles j).hom x) = x := congr($hr x)
  have bd (y) : (Y₁.iCycles j).hom ((Y₁.toCycles (j - 1) j).hom y) = (Y₁.d (j - 1) j).hom y := congr($(Y₁.toCycles_i _ _) y)
  refine ⟨(Y₁.iCycles j).hom ∘ₗ s, (Y₁.homologyπ j).hom ∘ₗ r, ?_⟩
  simp only [LinearMap.comp_apply, ← bd, hr]
  refine ⟨fun h => ⟨congr($(Y₁.iCycles_d j _) (s h)), congr($hs h)⟩, fun y => congr($(Y₁.toCycles_comp_homologyπ _ j) y), fun z h => ?_⟩
  obtain ⟨z, rfl⟩ : ∃ x, (Y₁.iCycles j).hom x = z := (ShortComplex.moduleCat_exact_iff _).1
    (ShortComplex.exact_of_f_is_kernel (.mk _ _ (Y₁.iCycles_d j (j + 1))) (Y₁.cyclesIsKernel j _ (by simp))) z h
  simp only [fun T : Y₁ ⟶ Y₁ => (ap (cyclesMap_i T j) z).symm, hr]
  exact ⟨fun h => ((ShortComplex.moduleCat_exact_iff _).1 (ShortComplex.exact_of_g_is_cokernel (.mk _ _ (Y₁.toCycles_comp_homologyπ (j - 1) j))
    (Y₁.homologyIsCokernel _ j (by simp))) z h).imp fun _ => congrArg _, fun T => (ap (homologyπ_naturality T j) z).symm⟩

def Fibre (f : A →+* K) (ρ : CategoryTheory.End Y →+* CategoryTheory.End Y₁) : Prop :=
  ∃ e : (tens f).cx.obj Y ≅ Y₁, ∀ T : Y ⟶ Y, e.inv ≫ (tens f).cx.map T ≫ e.hom = ρ T

theorem exists_fibre (e : (tens f).cx.obj Y ≅ Y₁) : ∃ ρ : CategoryTheory.End Y →+* CategoryTheory.End Y₁, Fibre f ρ ∧
    ∀ T U, (tens f).cx.map T ≫ e.hom = e.hom ≫ U → ρ T = U :=
  ⟨.mk' (e.conj.toMonoidHom.comp ((tens f).cx.mapEnd Y)) fun (a b : Y ⟶ Y) =>
    show e.inv ≫ (tens f).cx.map (a + b) ≫ e.hom = _ by rw [Functor.map_add, Preadditive.add_comp, Preadditive.comp_add]; rfl,
    ⟨e, fun _ => rfl⟩, fun _ _ => e.inv_comp_eq.2⟩

variable {ρ : CategoryTheory.End Y →+* CategoryTheory.End Y₁} {σ : CategoryTheory.End Y →+* CategoryTheory.End Y₂}

theorem Fibre.smul (h : Fibre f ρ) (c : A) (T) : ρ (c • T) = f c • ρ T := by
  obtain ⟨e, h⟩ := h
  have (T : Y ⟶ Y) : e.inv ≫ (tens f).cx.map (c • T) ≫ e.hom = f c • (e.inv ≫ (tens f).cx.map T ≫ e.hom) := by
    rw [show (tens f).cx.map (c • T) = f c • (tens f).cx.map T from hom_ext _ _ fun _ => (tens f).smul .., Linear.smul_comp, Linear.comp_smul]
  exact (h _).symm.trans ((this T).trans (congrArg _ (h T)))

theorem Fibre.model (h : Fibre f ρ) (q : HomotopyEquiv P Y) (j) : ∃ e : ((tens f).cx.obj P).homology j ≃ₗ[K] Y₁.homology j,
    ∀ T v, e (hm j ((tens f).cx.map (q.hom ≫ T ≫ q.inv)) v) = hm j (ρ T) (e v) := by
  obtain ⟨e, h⟩ := h
  let r := ((tens f).F.mapHomotopyEquiv q).trans (.ofIso e)
  refine ⟨(r.toHomologyIso j).toLinearEquiv, fun T v => ?_⟩
  have k : (tens f).cx.map (q.hom ≫ T ≫ q.inv) = r.hom ≫ ρ T ≫ r.inv := by
    rw [← h]; change _ = ((tens f).cx.map q.hom ≫ e.hom) ≫ _ ≫ e.inv ≫ (tens f).cx.map q.inv; simp
  have (U : Y₁ ⟶ Y₁) : homologyMap (r.hom ≫ U ≫ r.inv) j ≫ (r.toHomologyIso j).hom = (r.toHomologyIso j).hom ≫ homologyMap U j := by
    rw [← Iso.eq_comp_inv, homologyMap_comp, homologyMap_comp]; rfl
  rw [k]; exact congr($(this (ρ T)) v)

theorem Fibre.term (h : Fibre f ρ) (q : HomotopyEquiv P Y) {j m} (b : Basis (Fin m) A (P.X j)) :
    ∃ (Z : Submodule K (Fin m → K)) (π : _ →ₗ[K] Y₁.homology j), (∀ h, h ∈ Z.map π) ∧
      (∀ T, (at_ f (toMatrix b b ((q.hom ≫ T ≫ q.inv).f j).hom), hm j (ρ T)) ∈ rel Z π) ∧
      ((∀ i j, range (P.d i j).hom ≤ RingHom.ker f • ⊤) → (∀ z, z ∈ Z) ∧ Function.Injective π) := by
  obtain ⟨e, he⟩ := h.model q j
  obtain ⟨i, π, s, -, k⟩ := exists_class ((tens f).cx.obj P) j
  let _ := f.toAlgebra
  obtain ⟨u, hu⟩ : ∃ u : (Fin m → K) ≃ₗ[K] ((tens f).cx.obj P).X j, ∀ (T : P ⟶ P) x, u (at_ f (toMatrix b b (T.f j).hom) x) = (((tens f).cx.map T).f j).hom (u x) := by
    let c := Algebra.TensorProduct.basis K b
    have (T : End A (P.X j)) (x) : c.equivFun.symm (at_ f (toMatrix b b T) x) = T.baseChange K (c.equivFun.symm x) := by
      obtain ⟨x, rfl⟩ := c.equivFun.surjective x
      rw [LinearEquiv.symm_apply_apply, LinearEquiv.symm_apply_eq]
      exact Eq.trans (by rw [toMatrix_baseChange]; rfl) (toMatrix_mulVec_repr c c (T.baseChange K) x)
    exact ⟨c.equivFun.symm, fun _ => this _⟩
  refine ⟨(ker (((tens f).cx.obj P).d j (j + 1)).hom).comap u.toLinearMap, e.toLinearMap ∘ₗ π ∘ₗ u.toLinearMap, fun h => ⟨u.symm (i (e.symm h)), ?_⟩, fun T z m => ?_, fun mn => ?_⟩
  · simp only [SetLike.mem_coe, Submodule.mem_comap, mem_ker, LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply, s, and_self]
  · simp only [Submodule.mem_comap, mem_ker, LinearMap.comp_apply, LinearEquiv.coe_coe, hu] at m ⊢
    exact ⟨by rw [← LinearMap.comp_apply, ← ModuleCat.hom_comp, Hom.comm, ModuleCat.hom_comp, LinearMap.comp_apply, m, map_zero], by rw [(k _ m).2, he]⟩
  have z (i j) : (P.d i j).hom.baseChange K = 0 := by
    ext x
    exact Submodule.smul_induction_on (p := fun y => (1 : K) ⊗ₜ[A] y = 0) (mn i j ⟨x, rfl⟩)
      (fun c (m : algebraMap A K c = 0) y _ => by rw [← smul_tmul, Algebra.smul_def, m, zero_mul, zero_tmul]) fun _ _ a b => by rw [tmul_add, a, b, add_zero]
  have z (i j x) : (((tens f).cx.obj P).d i j).hom x = 0 := LinearMap.congr_fun (z i j) x
  exact ⟨fun _ => z _ _ _, (injective_iff_map_eq_zero _).2 fun x h =>
    ((k (u x) (z _ _ _)).1 (e.map_eq_zero_iff.1 h)).elim fun y h => u.map_eq_zero_iff.1 (h.symm.trans (z _ _ _))⟩

theorem Fibre.spec [IsLocalRing A] (h : Fibre f ρ) (k : Fibre g σ) {r} (bt : Betti 1 Y r) (bd : ∃ b, ∀ i > b, Subsingleton (Y.X i))
    (mx : IsLocalRing.maximalIdeal A ≤ RingHom.ker g) (j) : Spec f g ((hm j).toRingHom.comp ρ) ((hm j).toRingHom.comp σ) := by
  obtain ⟨P, fr, mn, ⟨q⟩⟩ := bt.exists_minimal isUnit_one bd
  obtain ⟨_, _, -⟩ := fr j
  obtain ⟨Z, π, s, r, -⟩ := h.term q (finBasis A (P.X j))
  obtain ⟨Z', π', s', r', t⟩ := k.term q (finBasis A (P.X j))
  obtain ⟨t, inj⟩ := t fun i j => (mn i j).trans (Submodule.smul_mono_left mx)
  let e := LinearEquiv.ofBijective π' ⟨inj, fun h => (s' h).imp fun _ => And.right⟩
  exact ⟨(IsLocalRing.le_maximalIdeal (RingHom.ker_ne_top f)).trans mx, _, _, Z, π, e, s, fun T =>
    ⟨r T, LinearMap.ext fun x => (r' T (e.symm x) (t _)).2.trans (congrArg _ (e.apply_symm_apply x))⟩⟩

theorem lift_htpy [∀ i, Free A (P.X i)] {I : Ideal A} {T : P ⟶ P} (h : Homotopy ((tens (Ideal.Quotient.mk I)).cx.map T) 0) (j : ℤ) :
    ∃ (a : P.X j →ₗ[A] P.X (j - 1)) (b : P.X (j + 1) →ₗ[A] P.X j), ∀ x,
        ((T.f j).hom - (b ∘ₗ (P.d j (j + 1)).hom + (P.d (j - 1) j).hom ∘ₗ a) : End A (P.X j)) x ∈ I • (⊤ : Submodule A (P.X j)) := by
  have key (B : Type) [CommRing B] [Algebra A B] (s : Function.Surjective (algebraMap A B)) (k : RingHom.ker (algebraMap A B) = I)
      (a : B ⊗[A] P.X j →ₗ[B] B ⊗[A] P.X (j - 1)) (b : B ⊗[A] P.X (j + 1) →ₗ[B] B ⊗[A] P.X j)
      (e : (T.f j).hom.baseChange B = b ∘ₗ (P.d j (j + 1)).hom.baseChange B + (P.d (j - 1) j).hom.baseChange B ∘ₗ a) :
      ∃ (a : P.X j →ₗ[A] P.X (j - 1)) (b : P.X (j + 1) →ₗ[A] P.X j), ∀ x,
        ((T.f j).hom - (b ∘ₗ (P.d j (j + 1)).hom + (P.d (j - 1) j).hom ∘ₗ a) : End A (P.X j)) x ∈ I • (⊤ : Submodule A (P.X j)) := by
    have up {i j} (a : B ⊗[A] P.X i →ₗ[B] B ⊗[A] P.X j) : ∃ u : P.X i →ₗ[A] P.X j, ∀ x, a (1 ⊗ₜ x) = 1 ⊗ₜ u x :=
      (projective_lifting_property (TensorProduct.mk A B _ 1) (a.restrictScalars A ∘ₗ TensorProduct.mk A B _ 1) (mk_surjective _ _ _ s)).imp
        fun _ h => LinearMap.congr_fun h.symm
    obtain ⟨u, hu⟩ := up a; obtain ⟨v, hv⟩ := up b
    have z (y : P.X j) (h : (1 : B) ⊗ₜ[A] y = 0) : y ∈ I • (⊤ : Submodule A _) := by
      have φ : B →ₐ[A] A ⧸ I := k ▸ (Ideal.quotientKerAlgEquivOfSurjective (f := Algebra.ofId A B) s).symm.toAlgHom
      simpa using congrArg (fun y => quotTensorEquivQuotSMul _ I (φ.toLinearMap.rTensor _ y)) h
    exact ⟨u, v, fun x => z _ (by simpa [tmul_sub, tmul_add, hu, hv, sub_eq_zero] using congr($e (1 ⊗ₜ x)))⟩
  have := h.comm j
  rw [dNext_eq _ (i' := j + 1) rfl, prevD_eq _ (j' := j - 1) (by simp), zero_f, add_zero] at this
  exact @key _ _ (Ideal.Quotient.mk I).toAlgebra Ideal.Quotient.mk_surjective Ideal.mk_ker _ _ (congrArg ModuleCat.Hom.hom this)

theorem Fibre.bounded (h : Fibre f ρ) {r} (bt : Betti 1 Y r) (bd : ∃ b, ∀ i > b, Subsingleton (Y.X i)) {j} {v : Y₁.homology j} (ne : v ≠ 0) :
    letI := f.toAlgebra
    ∃ N : Submodule A K, N.FG ∧ ∀ (T : Y ⟶ Y) (θ : K), hm j (ρ T) v = θ • v → θ ∈ N ∧ ∀ I : Ideal A, Htpy ((tens (Ideal.Quotient.mk I)).cx.map T) 0 → θ ∈ I • N := by
  let _ := f.toAlgebra
  obtain ⟨P, fr, -, ⟨q⟩⟩ := bt.exists_free isUnit_one bd
  have f₁ (i : ℤ) := (fr i).1; have := (fr j).2
  obtain ⟨z, l, cy, co, val⟩ : ∃ (z : K ⊗[A] P.X j) (l : K ⊗[A] P.X j →ₗ[K] K), (P.d j (j + 1)).hom.baseChange K z = 0 ∧ (∀ y, l ((P.d (j - 1) j).hom.baseChange K y) = 0) ∧
      ∀ (T : Y ⟶ Y) (θ : K), hm j (ρ T) v = θ • v → l (((q.hom ≫ T ≫ q.inv).f j).hom.baseChange K z) = θ := by
    obtain ⟨e, he⟩ := h.model q j
    obtain ⟨i, π, s, b, k⟩ := exists_class ((tens f).cx.obj P) j
    obtain ⟨l, one⟩ := Projective.exists_dual_eq_one K ne
    refine ⟨i (e.symm v), (l ∘ₗ e.toLinearMap) ∘ₗ π, (s _).1, fun y => (congrArg (l ∘ₗ e.toLinearMap) (b y)).trans (map_zero _), fun T θ h =>
      (congrArg (fun x => l (e x)) ((k _ (s _).1).2 ((tens f).cx.map (q.hom ≫ T ≫ q.inv)))).trans ?_⟩
    rw [he, (s _).2, e.apply_symm_apply, h, l.map_smul, one]; exact mul_one θ
  obtain ⟨N, fg, hN⟩ : ∃ N : Submodule A K, N.FG ∧ ∀ (I : Ideal A) (u : End A (P.X j)), (∀ x, u x ∈ I • (⊤ : Submodule A _)) → l (u.baseChange K z) ∈ I • N := by
    clear cy val
    induction z with
    | zero => exact ⟨⊥, Submodule.fg_bot, by simp⟩
    | tmul c x => exact ⟨.map (l.restrictScalars A ∘ₗ TensorProduct.mk A K _ c) ⊤, .map _ Finite.fg_top, fun I u h => by
        rw [← Submodule.map_smul'']; exact ⟨_, h x, rfl⟩⟩
    | add x y a b =>
      obtain ⟨N, a, h⟩ := a; obtain ⟨N', b, k⟩ := b
      exact ⟨_, a.sup b, fun I u m => by rw [map_add, map_add, Submodule.smul_sup]; exact Submodule.add_mem_sup (h I u m) (k I u m)⟩
  refine ⟨N, fg, fun T θ e => ?_⟩
  rw [← val T θ e]
  refine ⟨Submodule.smul_le_right (hN ⊤ _ (by simp)), fun I ⟨t⟩ => ?_⟩
  obtain ⟨a, b, m⟩ := lift_htpy (I := I) (T := q.hom ≫ T ≫ q.inv) (by
    rw [Functor.map_comp, Functor.map_comp]; exact ((t.compRight _).compLeft _).trans (.ofEq (by simp))) j
  simpa [baseChange_comp, cy, co] using hN I _ m

end ArtinAllFields.EF.MC.GeneralisedEigenspace₂
