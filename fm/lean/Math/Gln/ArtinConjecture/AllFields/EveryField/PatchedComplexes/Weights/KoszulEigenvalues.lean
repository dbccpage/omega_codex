import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.Weights.Nakayama
import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.Multiplicities.Semicontinuity
noncomputable section
open scoped Classical
namespace ArtinAllFields.EF.Sh.WeightEigenvalues
open CategoryTheory CochainComplex HomologicalComplex HomotopyMultiplicities
open ArtinAllFields.OperatorCalculus (tens)
variable {U Λ L ι κ κ' : Type} [CommRing U] [CommRing Λ] [Field L] {X : ArtinAllFields.OperatorCalculus.Cx L} {t : κ → L}

def Occurs (a : κ → (X ⟶ X)) (t : κ → L) : Prop := ∃ k, OccursInSubquotient (fun i => (homologyMap (a i) k).hom) t

theorem Occurs.not_exact {a : κ → (X ⟶ X)} (h : Occurs a t) : ∃ k, ¬ X.ExactAt k := h.imp fun _ ⟨P, v, n, _⟩ e =>
  n ((ModuleCat.subsingleton_of_isZero e.isZero_homology).elim 0 v ▸ P.zero_mem)

theorem Occurs.cone {u : X ⟶ X} {a : κ → (X ⟶ X)} {b : κ → (mappingCone u ⟶ mappingCone u)} (o : Occurs b t)
    (h : ∀ i, (∃ e, b i = mappingCone.map u u (a i) (a i) e) ∨ (a i = u ∨ a i = 0) ∧ b i = 0) : Occurs a t := by
  obtain ⟨k, o⟩ := o
  let δ : mappingCone u ⟶ X⟦(1 : ℤ)⟧ := (mappingCone.triangle u).mor₃
  have sq {X Y : ArtinAllFields.OperatorCalculus.Cx L} {f : X ⟶ Y} {a b} (h : ho.map (a ≫ f) = ho.map (f ≫ b)) (v) :
      (homologyMap f k).hom ((homologyMap a k).hom v) = (homologyMap b k).hom ((homologyMap f k).hom v) := by
    simpa [homologyMap_comp] using congr($((HomotopyCategory.homotopyOfEq _ _ h).homologyMap_eq k).hom v)
  have d := HomotopyCategory.mappingCone_triangleh_distinguished u
  have z₁ : ho.map u ≫ ho.map (mappingCone.inr u) = 0 := Pretriangulated.comp_distTriang_mor_zero₁₂ _ d
  have z₂ : ho.map δ ≫ ho.map (u⟦(1 : ℤ)⟧') = 0 := Limits.zero_of_comp_mono (((ho (A := L)).commShiftIso (1 : ℤ)).hom.app X) <|
    (Category.assoc ..).trans ((ho.map δ ≫= ho.commShiftIso_hom_naturality u (1 : ℤ)).trans ((Category.assoc ..).symm.trans (Pretriangulated.comp_distTriang_mor_zero₃₁ _ d)))
  have c (i) : ho.map (a i ≫ mappingCone.inr u) = ho.map (mappingCone.inr u ≫ b i) ∧ ho.map (b i ≫ δ) = ho.map (δ ≫ (a i)⟦(1 : ℤ)⟧') := by
    obtain ⟨e, q⟩ | ⟨e | e, q⟩ := h i <;> rw [q]
    · exact ⟨congrArg _ (mappingCone.triangleMap u u _ _ e).comm₂.symm, congrArg _ (mappingCone.triangleMap u u _ _ e).comm₃.symm⟩
    all_goals simp [e, z₁, z₂]
  obtain o | o := o.exact (α := (homologyMap (mappingCone.inr u) k).hom) (β := (homologyMap δ k).hom)
    ((shortExact_of_degreewise_shortExact _ fun i => (mappingCone.triangleRotateShortComplexSplitting u i).shortExact).homology_exact₂ k).moduleCat_range_eq_ker.ge
    (fun i => sq (c i).1) fun i => sq (c i).2
  · exact ⟨k, o⟩
  obtain ⟨e, c⟩ := (conj_nat (ShiftSequence.shiftIso (ModuleCat.{0} L) 1 k (k + 1) (add_comm ..)) a).symm
  exact ⟨k + 1, o.of_surjective (α := e.hom.hom) e.toLinearEquiv.surjective fun i v => congr($(c i).hom v)⟩

def ops {K : Kos ι (ModuleCat.{0} L)} (T : κ → (K ⟶ K)) (I : Set ι) : ι ⊕ κ → (K.C ⟶ K.C) := Sum.elim (fun a => if a ∈ I then K.U a else 0) fun a => (T a).1

theorem Occurs.cones {K : Kos ι (ModuleCat.{0} L)} {T : κ → (K ⟶ K)} {t} {l : List ι} {I} (o : Occurs (ops (fun a => (Kos.cones l).map (T a)) I) t)
    (all : ∀ a, a ∈ l ∨ a ∈ I) : Occurs (ops T .univ) t := by
  have step (i I) {K : Kos ι (ModuleCat.{0} L)} (T : κ → (K ⟶ K)) (o : Occurs (ops (fun a => (Kos.cone i).map (T a)) I) t) : Occurs (ops T (insert i I)) t := by
    refine Occurs.cone (u := K.U i) o ?_
    rintro (a | a)
    swap; exact .inl ⟨(T a).2 i, rfl⟩
    by_cases m : a ∈ I
    · rw [show ops T (insert i I) (.inl a) = K.U a from if_pos (.inr m)]; exact .inl ⟨K.comm i a, if_pos m⟩
    exact .inr ⟨by by_cases e : a = i <;> simp [ops, e, m], if_neg m⟩
  induction l generalizing I with
  | nil => obtain rfl : I = .univ := Set.eq_univ_of_forall (by simpa using all); exact o
  | cons i l ih => exact ih (step i I _ o) fun a => by have := all a; simp at this ⊢; tauto

variable [Fintype ι]

theorem op_comm {Z : HeckeKoszulComplex U ι κ'} (c : Comm Z.T) (s) : Comm (Z.op s) := Comm.map (a := Z.operatorOnSub s) (fun i j => Subtype.ext (congrArg Subtype.val (c i j) :)) kos

theorem occurs_of_mu {Z : HeckeKoszulComplex L ι κ'} (c : Comm Z.T) {σ : κ → κ'} {s k} (h : mu (fun a => Z.op s (σ a)) t k ≠ 0) :
    Occurs (Sum.elim Z.K.U fun a => (Z.T (σ a)).1) (Sum.elim s t) := by
  obtain ⟨P, v, n, q⟩ := occ_of_finrank_iInf_maxGenEigenspace_ne_zero (T := fun a => (homologyMap (Z.op s (σ a)) k).hom) (t := t)
    (fun a b => congrArg ModuleCat.Hom.hom ((op_comm c s).map (homologyFunctor _ _ k) (σ b) (σ a))) h
  have z : (∀ w ∈ P, (homologyMap (0 : kos.obj (Z.sub s) ⟶ _) k).hom w ∈ P) ∧ (homologyMap (0 : kos.obj (Z.sub s) ⟶ _) k).hom v - (0 : L) • v ∈ P := by simp
  obtain ⟨j, P, v, n, q⟩ := Occurs.cones (T := fun a => Z.operatorOnSub s (σ a)) (l := Finset.univ.toList) (I := ∅) (t := Sum.elim 0 t)
    ⟨k, P, v, n, Sum.rec (fun a => by simp only [ops, Sum.elim_inl, Set.mem_empty_iff_false, if_false]; exact z) q⟩ (by simp)
  refine ⟨j, P, v, n, Sum.rec (fun a => ?_) fun a => q (.inr a)⟩
  have key {X : ArtinAllFields.OperatorCalculus.Cx L} (u : X ⟶ X) (P : Submodule L (X.homology j)) (v)
      (h : (∀ w ∈ P, (homologyMap (u - s a • 𝟙 X : X ⟶ X) j).hom w ∈ P) ∧ (homologyMap (u - s a • 𝟙 X : X ⟶ X) j).hom v - (0 : L) • v ∈ P) :
      (∀ w ∈ P, (homologyMap u j).hom w ∈ P) ∧ (homologyMap u j).hom v - s a • v ∈ P := by
    rw [homologyMap_sub, show homologyMap (s a • 𝟙 X) j = s a • homologyMap (𝟙 X) j from ShortComplex.homologyMap_smul ((shortComplexFunctor _ _ j).map (𝟙 X)) (s a),
      homologyMap_id, zero_smul, sub_zero] at h
    exact ⟨fun w m => (P.sub_mem_iff_left (P.smul_mem (s a) m)).1 (h.1 w m), h.2⟩
  have := q (.inl a)
  simp only [ops, Sum.elim_inl, Set.mem_univ, if_true] at this
  exact key (Z.K.U a) P v this

theorem Occurs.fg [IsNoetherianRing U] [Algebra U Λ] {f : Λ →+* L} (inj : Function.Injective f) {Y : ArtinAllFields.OperatorCalculus.Cx U} {r} (b : Betti 1 Y r) (bd : ∀ i > 0, Subsingleton (Y.X i))
    {T : κ → (Y ⟶ Y)} {t : κ → Λ} (o : Occurs (fun a => (tens (f.comp (algebraMap U Λ))).cx.map (T a)) fun a => f (t a)) : (Algebra.adjoin U (.range t)).toSubmodule.FG := by
  obtain ⟨k, o⟩ := o
  obtain ⟨P, fr, -, ⟨e⟩⟩ := b.exists_free isUnit_one ⟨0, bd⟩
  obtain ⟨T', l⟩ := exists_like e T
  obtain ⟨e, c⟩ := (l.map (tens (f.comp (algebraMap U Λ))).F).homology k
  obtain ⟨_, _⟩ := fr k
  have z {X : ArtinAllFields.OperatorCalculus.Cx L} (W : X ⟶ X) (h : W.f k = 0) : (homologyMap W k).hom = 0 := by
    have : cyclesMap W k = 0 := by simp [← cancel_mono (X.iCycles k), h]
    rw [show homologyMap W k = 0 by simp [← cancel_epi (X.homologyπ k), this]]; rfl
  exact OccursInSubquotient.fg (M := Module.End U (P.X k)) (T := T') inj (act P (f.comp (algebraMap U Λ)) k) (fun u W => by rw [← smul_one_mul, map_mul, act_scalar, smul_one_mul]; rfl)
    ⟨⟨fun W => (W.f k).hom, fun _ _ => rfl⟩, fun _ _ => rfl⟩
    (fun W h => z ((tens _).cx.map W) ((congrArg (tens (f.comp (algebraMap U Λ))).F.map (ModuleCat.hom_ext h : W.f k = 0)).trans (Functor.map_zero ..)))
    (o.of_surjective (α := e.hom.hom) e.toLinearEquiv.surjective fun i v => congr($(c i).hom v))

theorem fg_of_mu [IsNoetherianRing U] [Algebra U Λ] {f : Λ →+* L} (inj : Function.Injective f) {Z : HeckeKoszulComplex U ι κ'} (b : ∃ r, Betti 1 Z.K.C r)
    (bd : ∀ i > 0, Subsingleton (Z.K.C.X i)) (c : Comm Z.T) {σ : κ → κ'} {s : ι → Λ} {t : κ → Λ} {k}
    (h : mu (fun a => (Z.map (f.comp (algebraMap U Λ))).op (fun a => f (s a)) (σ a)) (fun a => f (t a)) k ≠ 0) :
    ∃ B : Subalgebra U Λ, B.toSubmodule.FG ∧ (∀ a, s a ∈ B) ∧ ∀ a, t a ∈ B := by
  obtain ⟨j, P, v, n, q⟩ := occurs_of_mu (Z := Z.map (f.comp (algebraMap U Λ))) (c.map (koszulChangeOfCoefficients (tens (f.comp (algebraMap U Λ))).F)) h
  exact ⟨_, Occurs.fg inj b.choose_spec bd (T := Sum.elim Z.K.U fun a => (Z.T (σ a)).1) (t := Sum.elim s t) ⟨j, P, v, n, Sum.rec (q <| .inl ·) (q <| .inr ·)⟩,
    fun a => Algebra.subset_adjoin ⟨.inl a, rfl⟩, fun a => Algebra.subset_adjoin ⟨.inr a, rfl⟩⟩
end ArtinAllFields.EF.Sh.WeightEigenvalues
