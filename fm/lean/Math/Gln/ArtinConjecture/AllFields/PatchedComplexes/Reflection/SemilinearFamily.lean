import Mathlib
import Gln.ArtinConjecture.AllFields.PatchedComplexes.Compression.ChangeOfCoefficients
import Gln.ArtinConjecture.AllFields.PatchedComplexes.Compression.NullEntries
import Gln.ArtinConjecture.AllFields.PatchedComplexes.Compression.DerivationBaseChange
import Gln.ArtinConjecture.AllFields.PatchedComplexes.Frames.CompressionCoefficients
import Gln.ArtinConjecture.AllFields.PatchedComplexes.Compression.SummandFrame
import Gln.ArtinConjecture.AllFields.PatchedComplexes.Reflection.Twist

noncomputable section
namespace ArtinAllFieldsProofs.ConjugatedBruhatMaps
open CategoryTheory IsLocalRing ArtinAllFields ArtinAllFields.CyclicPatchedModules ArtinSoluble.CA
set_option linter.unusedSimpArgs false

theorem mem_seq {A M : Type} [CommRing A] [AddCommGroup M] [Module A M] {r : ℕ} (a : Fin r → A) {z : M}
    (h : z ∈ Ideal.span (Set.range a) • (⊤ : Submodule A M)) : ∃ w : Fin r → M, z = ∑ k, a k • w k := by
  refine Submodule.smul_induction_on h (fun c hc x _ => ?_) fun x x' ⟨w, e⟩ ⟨w', e'⟩ => ⟨w + w', ?_⟩
  · obtain ⟨f, rfl⟩ := (Ideal.mem_span_range_iff_exists_fun).1 hc
    exact ⟨fun k => f k • x, by rw [Finset.sum_smul]; exact Finset.sum_congr rfl fun k _ => by rw [smul_smul, mul_comm]⟩
  · simp [e, e', Finset.sum_add_distrib]

section Conj
variable {A : Type} [CommRing A] {φ : A →+* A} {X Y : ArtinAllFields.CyclicPatchedModules.Cx A}

def conj (f : X ⟶ Y) (g : Y ⟶ X) (M : Mat Y ((twist φ).obj Y)) : Mat X ((twist φ).obj X) :=
  fun i j => (((twist φ).map g).f j).hom ∘ₗ M i j ∘ₗ (f.f i).hom

variable (f : X ⟶ Y) (g : Y ⟶ X) {M : Mat Y ((twist φ).obj Y)}

theorem conj_smul (c : A) (M : Mat Y ((twist φ).obj Y)) : conj f g (c • M) = c • conj f g M := by
  funext i j; simp [conj, LinearMap.comp_smul, LinearMap.smul_comp]

theorem conj_add (M M' : Mat Y ((twist φ).obj Y)) : conj f g (M + M') = conj f g M + conj f g M' := by
  funext i j; simp [conj, LinearMap.comp_add, LinearMap.add_comp]

theorem conj_sum {α : Type} (t : Finset α) (M : α → Mat Y ((twist φ).obj Y)) : conj f g (∑ a ∈ t, M a) = ∑ a ∈ t, conj f g (M a) :=
  map_sum (AddMonoidHom.mk' (conj f g) (conj_add f g)) M t

theorem conj_comm (n : ℤ) (M : Mat Y ((twist φ).obj Y)) {i j : ℤ} (e : i + n + 1 = j) :
    comm n (conj f g M) i j = conj f g (comm n M) i j := by
  refine LinearMap.ext fun x => ?_
  simp [-Functor.mapHomologicalComplex_map_f, -Functor.mapHomologicalComplex_obj_X, conj, ArtinAllFields.CyclicPatchedModules.comm, ArtinAllFields.CyclicPatchedModules.comp, hom_dif, Units.smul_def, map_sub, map_zsmul]

theorem conj_inter {n : ℤ} (ch : IsChainMapMod ⊥ n M) {a : X ⟶ X} {b : Y ⟶ Y} (hf : ArtinAllFields.OperatorCalculus.Htpy (a ≫ f) (f ≫ b))
    (hg : ArtinAllFields.OperatorCalculus.Htpy (b ≫ g) (g ≫ a)) (h : Inter ⊥ n M b ((twist φ).map b)) : Inter ⊥ n (conj f g M) a ((twist φ).map a) := by
  obtain ⟨hg⟩ := hg
  have hg' : ArtinAllFields.OperatorCalculus.Htpy ((twist φ).map b ≫ (twist φ).map g) ((twist φ).map g ≫ (twist φ).map a) :=
    ⟨by simpa only [Functor.map_comp] using Functor.mapHomotopy (ModuleCat.restrictScalars φ) hg⟩
  refine inter_iff.2 fun i j e => ?_
  have t1 := Compression₂.post ((twist φ).map g) (ch.post_nulls (Compression₂.htpy hf ⊥ i) j e)
  have t2 := Compression₂.post ((twist φ).map g) (Compression₂.pre f (h.entry i j e))
  have t3 := ((ch.comp (isCh_zero_mat f) (zero_add n))).pre_nulls (Compression₂.htpy hg' ⊥ j) i e
  convert add_mem (add_mem t1 t2) t3 using 1
  refine LinearMap.ext fun x => ?_
  simp [-Functor.mapHomologicalComplex_map_f, -Functor.mapHomologicalComplex_obj_X, conj, comp_mat_at, map_sub]

end Conj

section Big
variable {B R : Type} [CommRing B] [CommRing R] [IsCNL R] {y : B →+* R} {φ : B →+* B} {s : R →+* R}
  (hs : ∀ b, s (y b) = y (φ b)) (invol : ∀ r, s (s r) = r) {Y : ArtinAllFields.CyclicPatchedModules.Cx B} {z : End Y} (m : ArtinAllFields.OperatorCalculus.Summand y z)

def bigE (i j : ℤ) : (Y.X i →ₗ[B] ((twist φ).obj Y).X j) →ₛₗ[y]
    (((ArtinAllFields.OperatorCalculus.hat y).cx.obj Y).X i →ₗ[R] ((twist s).obj ((ArtinAllFields.OperatorCalculus.hat y).cx.obj Y)).X j) where
  toFun M := ((νc hs invol Y).f j).hom ∘ₗ coefficientEntry (ArtinAllFields.OperatorCalculus.hat y) M
  map_add' M M' := by rw [map_add, LinearMap.comp_add]
  map_smul' c M := by rw [map_smulₛₗ, LinearMap.comp_smul]

def big (M : Mat Y ((twist φ).obj Y)) : Mat ((ArtinAllFields.OperatorCalculus.hat y).cx.obj Y) ((twist s).obj ((ArtinAllFields.OperatorCalculus.hat y).cx.obj Y)) :=
  fun i j => bigE hs invol i j (M i j)

theorem big_eq {n : ℤ} (M : Mat Y ((twist φ).obj Y)) {i j : ℤ} (e : i + n = j) :
    (mat (νc hs invol Y) ∘[n] coefficientGradedMap (ArtinAllFields.OperatorCalculus.hat y) M) i j = big hs invol M i j := by
  rw [mat_comp_at _ _ e]; rfl

theorem big_comm (n : ℤ) (M : Mat Y ((twist φ).obj Y)) {i j : ℤ} (e : i + n + 1 = j) :
    comm n (big hs invol M) i j = bigE hs invol i j (comm n M i j) := by
  have h : coefficientGradedMap (ArtinAllFields.OperatorCalculus.hat y) (ArtinAllFields.CyclicPatchedModules.comm n M) = ArtinAllFields.CyclicPatchedModules.comm n (coefficientGradedMap (ArtinAllFields.OperatorCalculus.hat y) M) := by
    simp only [ArtinAllFields.CyclicPatchedModules.comm, Units.smul_def, map_sub, map_zsmul, cmat_map_comp]; rfl
  have h' : coefficientEntry (ArtinAllFields.OperatorCalculus.hat y) (comm n M i j) = comm n (coefficientGradedMap (ArtinAllFields.OperatorCalculus.hat y) M) i j := congrFun (congrFun h i) j
  refine LinearMap.ext fun x => ?_
  show _ = (((νc hs invol Y).f j).hom) (coefficientEntry (ArtinAllFields.OperatorCalculus.hat y) (comm n M i j) x)
  rw [h']
  simp [-Functor.mapHomologicalComplex_obj_X, big, bigE, ArtinAllFields.CyclicPatchedModules.comm, ArtinAllFields.CyclicPatchedModules.comp, cmat_apply₂, hom_dif, Units.smul_def, map_sub, map_zsmul]

theorem big_inter {n : ℤ} {M : Mat Y ((twist φ).obj Y)} (ch : IsChainMapMod ⊥ n M) {a : Y ⟶ Y} (h : Inter ⊥ n M a ((twist φ).map a)) :
    Inter ⊥ n (big hs invol M) ((ArtinAllFields.OperatorCalculus.hat y).cx.map a) ((twist s).map ((ArtinAllFields.OperatorCalculus.hat y).cx.map a)) := by
  have k := (inter_mat (𝔟 := ⊥) (νc_natural hs invol a)).comp (h.coeff (ArtinAllFields.OperatorCalculus.hat y) Ideal.map_bot.le) (isCh_zero_mat _)
    (ch.coeff (ArtinAllFields.OperatorCalculus.hat y) Ideal.map_bot.le) (add_zero n)
  refine inter_iff.2 fun i j e => ?_
  rw [← big_eq hs invol M e]
  exact k.entry i j e

def smE (i j : ℤ) : (Y.X i →ₗ[B] ((twist φ).obj Y).X j) →ₛₗ[y] (m.P.X i →ₗ[R] ((twist s).obj m.P).X j) where
  toFun M := (((twist s).map m.π).f j).hom ∘ₗ bigE hs invol i j M ∘ₗ (m.ι.f i).hom
  map_add' M M' := by rw [map_add, LinearMap.add_comp, LinearMap.comp_add]
  map_smul' c M := by rw [map_smulₛₗ, LinearMap.smul_comp, LinearMap.comp_smul]

def sm (M : Mat Y ((twist φ).obj Y)) : Mat m.P ((twist s).obj m.P) := fun i j => smE hs invol m i j (M i j)

theorem comm_summandMap (n : ℤ) (M : Mat Y ((twist φ).obj Y)) {i j : ℤ} (e : i + n + 1 = j) :
    comm n (sm hs invol m M) i j = smE hs invol m i j (comm n M i j) := by
  show _ = (((twist s).map m.π).f j).hom ∘ₗ bigE hs invol i j (comm n M i j) ∘ₗ (m.ι.f i).hom
  rw [← big_comm hs invol n M e]
  refine LinearMap.ext fun x => ?_
  simp [-Functor.mapHomologicalComplex_map_f, -Functor.mapHomologicalComplex_obj_X, sm, smE, big, ArtinAllFields.CyclicPatchedModules.comm, ArtinAllFields.CyclicPatchedModules.comp, hom_dif, Units.smul_def, map_sub, map_zsmul]

theorem inter_sm_act {n : ℤ} {M : Mat Y ((twist φ).obj Y)} (ch : IsChainMapMod ⊥ n M) (hz : Inter ⊥ n M z ((twist φ).map z))
    {a : Y ⟶ Y} (h : Inter ⊥ n M a ((twist φ).map a)) : Inter ⊥ n (sm hs invol m M) (m.act a) ((twist s).map (m.act a)) := by
  have cb : IsChainMapMod ⊥ n (big hs invol M) := fun i j e => by
    rw [big_comm hs invol n M e]
    have := ch i j e
    rw [Submodule.bot_smul, Submodule.mem_bot] at this
    rw [this, map_zero]; exact zero_mem _
  let mX : ArtinAllFields.OperatorCalculus.Model (maximalIdeal R) ((ArtinAllFields.OperatorCalculus.hat y).cx.map z) := m
  have k := ((cb.cp mX (twModel invol mX))).inter ((big_inter hs invol ch hz).eqv mX (twModel invol mX) cb)
    (big_inter hs invol ch h)
  have e : (twist s).map (m.act a) = (twModel invol mX).ι ≫ (twist s).map ((ArtinAllFields.OperatorCalculus.hat y).cx.map a) ≫ (twModel invol mX).π := by
    simp [ArtinAllFields.OperatorCalculus.Summand.act, twModel, mX]
  rw [e]
  exact k

variable {I : Ideal R} {𝔞 : Ideal B}

include hs in
theorem summandMap_sub_act_mem_smul_top (le : 𝔞.map y ≤ I) (congr : ∀ r, s r - r ∈ I) {M : Mat Y ((twist φ).obj Y)} (L : Y ⟶ Y) {i : ℤ}
    (h : ∀ x, dn φ (Y.X i) (M i i x) - L.f i x ∈ 𝔞 • (⊤ : Submodule B (Y.X i))) (x : m.P.X i) :
    dn s (m.P.X i) (sm hs invol m M i i x) - (m.act L).f i x ∈ I • (⊤ : Submodule R (m.P.X i)) := by
  letI := y.toAlgebra
  let Fl := (((twist s).map m.π).f i).hom ∘ₗ bigE hs invol i i (M i i)
  let L' := (m.π.f i).hom ∘ₗ (((ArtinAllFields.OperatorCalculus.hat y).cx.map L).f i).hom
  suffices key : ∀ v, dn s (m.P.X i) (Fl v) - L' v ∈ I • (⊤ : Submodule R (m.P.X i)) from key (m.ι.f i x)
  intro v
  refine Compression₂.krull (𝔟 := I) le_rfl fun k => ⟨0, zero_mem _, ?_⟩
  rw [sub_zero]
  obtain ⟨t, ht⟩ := (Compression₂.dense_of (J := maximalIdeal R) _ (IsNoetherian.noetherian _)).surj k v
  have small := sub_mem (tw_small s (map_pow_maximal invol k) (small_map Fl ht)) (small_map L' ht)
  have main : ∀ t : TensorProduct B R (Y.X i), dn s (m.P.X i) (Fl (AdicCompletion.of (maximalIdeal R) ((ArtinAllFields.OperatorCalculus.tens y).F.obj (Y.X i)) t)) - L' (AdicCompletion.of (maximalIdeal R) ((ArtinAllFields.OperatorCalculus.tens y).F.obj (Y.X i)) t)
      ∈ I • (⊤ : Submodule R (m.P.X i)) := fun t => by
    have e : dn s (m.P.X i) (Fl (AdicCompletion.of (maximalIdeal R) ((ArtinAllFields.OperatorCalculus.tens y).F.obj (Y.X i)) t)) - L' (AdicCompletion.of (maximalIdeal R) ((ArtinAllFields.OperatorCalculus.tens y).F.obj (Y.X i)) t) =
        ((m.π.f i).hom ∘ₗ AdicCompletion.of (maximalIdeal R) (TensorProduct B R (Y.X i)))
          ((show TensorProduct B R (Y.X i) from dn s ((ArtinAllFields.OperatorCalculus.tens y).F.obj (Y.X i)) (νt hs (Y.X i) ((M i i).baseChange R t))) - (L.f i).hom.baseChange R t) := by
      rw [map_sub]
      exact congrArg₂ (· - ·) (congrArg (m.π.f i).hom (ν_of hs invol (Y.X i) ((M i i).baseChange R t))) rfl
    rw [e]
    refine small_map _ ?_
    clear e
    let P : TensorProduct B R (Y.X i) → TensorProduct B R (Y.X i) :=
      fun t => dn s ((ArtinAllFields.OperatorCalculus.tens y).F.obj (Y.X i)) (νt hs (Y.X i) ((M i i).baseChange R t))
    have P0 : P 0 = 0 := (congrArg (fun z => dn s ((ArtinAllFields.OperatorCalculus.tens y).F.obj (Y.X i)) (νt hs (Y.X i) z)) (map_zero _)).trans
      ((congrArg (dn s ((ArtinAllFields.OperatorCalculus.tens y).F.obj (Y.X i))) (map_zero (νt hs (Y.X i)))).trans (map_zero _))
    have Pa (a b) : P (a + b) = P a + P b := (congrArg (fun z => dn s ((ArtinAllFields.OperatorCalculus.tens y).F.obj (Y.X i)) (νt hs (Y.X i) z)) (map_add _ a b)).trans
      ((congrArg (dn s ((ArtinAllFields.OperatorCalculus.tens y).F.obj (Y.X i))) (map_add (νt hs (Y.X i)) _ _)).trans (map_add _ _ _))
    show P t - (L.f i).hom.baseChange R t ∈ I • (⊤ : Submodule R (TensorProduct B R (Y.X i)))
    induction t with
    | zero => rw [P0, map_zero, sub_zero]; exact zero_mem _
    | add a b ha hb =>
      rw [Pa, map_add, add_sub_add_comm]
      exact add_mem ha hb
    | tmul r x =>
      have one (w : Y.X i) (hw : w ∈ 𝔞 • (⊤ : Submodule B (Y.X i))) :
          (1 : R) ⊗ₜ[B] w ∈ I • (⊤ : Submodule R (TensorProduct B R (Y.X i))) := by
        refine Submodule.smul_induction_on hw (fun c hc q _ => ?_) fun p q hp hq => ?_
        · rw [TensorProduct.tmul_smul, ← algebraMap_smul R c]
          exact Submodule.smul_mem_smul (le (Ideal.mem_map_of_mem y hc)) trivial
        · rw [TensorProduct.tmul_add]; exact add_mem hp hq
      have t1 : (s r - r) • ((1 : R) ⊗ₜ[B] dn φ (Y.X i) (M i i x)) ∈ I • (⊤ : Submodule R (TensorProduct B R (Y.X i))) :=
        Submodule.smul_mem_smul (congr r) trivial
      have t2 := Submodule.smul_mem (I • (⊤ : Submodule R (TensorProduct B R (Y.X i)))) r (one _ (h x))
      refine Compression₂.mem_eq (add_mem t1 t2) ?_
      have er : r ⊗ₜ[B] (L.f i).hom x = r • ((1 : R) ⊗ₜ[B] (L.f i).hom x) := by rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
      have eP : P (r ⊗ₜ[B] x) = s r • ((1 : R) ⊗ₜ[B] dn φ (Y.X i) (M i i x)) := rfl
      rw [eP, LinearMap.baseChange_tmul, er, TensorProduct.tmul_sub, smul_sub, sub_smul]
      abel
  rw [Submodule.sup_smul]
  have e2 := Submodule.add_mem_sup (main t) small
  refine Compression₂.mem_eq e2 ?_
  have e3 : ∀ a c, dn s (m.P.X i) (Fl (a - c)) = dn s (m.P.X i) (Fl a) - dn s (m.P.X i) (Fl c) := fun a c =>
    (congrArg (dn s (m.P.X i)) (map_sub Fl a c)).trans (map_sub _ _ _)
  have gen : ∀ p q a b c d : (m.P.X i), a = p - b → c = q - d → p - q = (b - d) + (a - c) := by
    intros; subst_vars; abel
  exact gen _ _ _ _ _ _ (e3 v _) (map_sub L' v _)

variable {I : Ideal R}

include invol in
theorem exists_lift (congr : ∀ r, s r - r ∈ I) {f g : m.P ⟶ m.P} (h : ArtinAllFields.OperatorCalculus.Htpy f g) :
    ∃ D : m.P ⟶ (twist s).obj m.P, (∀ i j : ℤ, i + 0 = j → mat D i j ∈ nulls m.P ((twist s).obj m.P) ⊥ i j) ∧
      ∀ i x, dn s (m.P.X i) ((D.f i).hom x) - ((f.f i).hom x - (g.f i).hom x) ∈ I • (⊤ : Submodule R (m.P.X i)) := by
  obtain ⟨h⟩ := h
  let b (i : ℤ) := Module.Free.chooseBasis R (m.P.X i)
  let H (i j : ℤ) : m.P.X i ⟶ ((twist s).obj m.P).X j :=
    ConcreteCategory.ofHom (C := ModuleCat R) ((b i).constr R fun e => upt s (m.P.X j) ((h.hom i j).hom (b i e)))
  have hH {i j : ℤ} (x : m.P.X i) : dn s (m.P.X j) ((H i j).hom x) - (h.hom i j).hom x ∈ I • (⊤ : Submodule R (m.P.X j)) := by
    have hx : x ∈ Submodule.span R (Set.range (b i)) := by simp [(b i).span_eq]
    induction hx using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨e, rfl⟩ := hx
      refine Compression₂.mem_eq (zero_mem _) (sub_eq_zero.2 ?_)
      exact congrArg (dn s (m.P.X j)) ((b i).constr_basis R (fun e => upt s (m.P.X j) ((h.hom i j).hom (b i e))) e)
    | zero =>
      refine Compression₂.mem_eq (zero_mem _) (sub_eq_zero.2 ?_)
      exact (congrArg (dn s (m.P.X j)) (map_zero (H i j).hom)).trans ((map_zero _).trans (map_zero _).symm)
    | add p q _ _ hp hq =>
      refine Compression₂.mem_eq (add_mem hp hq) ?_
      have e1 : dn s (m.P.X j) ((H i j).hom (p + q)) = dn s (m.P.X j) ((H i j).hom p) + dn s (m.P.X j) ((H i j).hom q) :=
        (congrArg (dn s (m.P.X j)) (map_add (H i j).hom p q)).trans (map_add _ _ _)
      rw [e1, map_add]; abel
    | smul c p _ hp =>
      refine Compression₂.mem_eq (add_mem (Submodule.smul_mem _ (s c) hp)
        (Submodule.smul_mem_smul (congr c) (Submodule.mem_top (x := (h.hom i j).hom p)))) ?_
      have e1 : dn s (m.P.X j) ((H i j).hom (c • p)) = s c • dn s (m.P.X j) ((H i j).hom p) :=
        (congrArg (dn s (m.P.X j)) (map_smul (H i j).hom c p)).trans (map_smulₛₗ _ _ _)
      rw [e1, map_smul, smul_sub, sub_smul]
      abel
  have hz (i j : ℤ) (n : ¬ (ComplexShape.up ℤ).Rel j i) : H i j = 0 := by
    refine ModuleCat.hom_ext ((b i).ext fun e => ((b i).constr_basis R _ e).trans ?_)
    simp [h.zero i j n]
  refine ⟨Homotopy.nullHomotopicMap H, fun i j e => ?_, fun i x => ?_⟩
  · obtain rfl : i = j := by omega
    rw [mat_same]
    simpa using Compression₂.htpy ⟨Homotopy.nullHomotopy H hz⟩ ⊥ i
  · have r1 : (ComplexShape.up ℤ).Rel i (i + 1) := rfl
    have r2 : (ComplexShape.up ℤ).Rel (i - 1) i := sub_add_cancel i 1
    have e1 := congr($(h.comm i).hom x)
    rw [dNext_eq h.hom r1, prevD_eq h.hom r2] at e1
    rw [Homotopy.nullHomotopicMap_f r2 r1 H]
    refine Compression₂.mem_eq (add_mem (hH (dif m.P i (i + 1) x)) (small_map (dif m.P (i - 1) i) (hH x))) ?_
    simp only [ModuleCat.hom_add, ModuleCat.hom_comp, LinearMap.add_apply, LinearMap.comp_apply] at e1 ⊢
    rw [e1]
    refine Eq.trans (congrArg (· - _) (map_add (dn s (m.P.X i)) _ _)) ?_
    simp only [map_sub, dif]
    show dn s (m.P.X i) ((H (i + 1) i).hom _) + (m.P.d (i - 1) i).hom (dn s (m.P.X (i - 1)) ((H i (i - 1)).hom x)) - _ = _
    abel

end Big
end ArtinAllFieldsProofs.ConjugatedBruhatMaps
