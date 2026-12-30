import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.Multiplicities.GeneralisedEigenspace
import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.Multiplicities.HomotopyOperators
import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.MultiplicityDefs
noncomputable section
namespace ArtinAllFields.EF.Sh.HomotopyMultiplicities
open CategoryTheory CochainComplex HomologicalComplex
open Module (finrank)
open ArtinAllFields.OperatorCalculus (tens Htpy)
variable {A L ι κ κ' : Type} [CommRing A] [Field L] {k : ℤ}

section
variable {𝒞 𝒟 : Type*} [Category 𝒞] [Category 𝒟] {X Y : 𝒞} {a : κ → (X ⟶ X)} {b : κ → (Y ⟶ Y)}
variable (a) in
def Comm : Prop := ∀ i j, a i ≫ a j = a j ≫ a i
theorem Comm.map (h : Comm a) (Φ : 𝒞 ⥤ 𝒟) : Comm fun i => Φ.map (a i) := fun i j => by simp only [← Φ.map_comp, h i j]
theorem Conj.comm : Conj a b → Comm b → Comm a := fun ⟨e, (h : ∀ _, _)⟩ c i j => by
  rw [← cancel_mono e.hom]; simp only [Category.assoc, h, reassoc_of% h, c i j]
end

section
variable {X Y : ArtinAllFields.OperatorCalculus.Cx L} {a : κ → (X ⟶ X)} {b : κ → (Y ⟶ Y)} {t : κ → L}

variable (a t) in
def mu (k : ℤ) : ℕ := finrank L (genEig X a t k)

theorem Conj.eig {M M' : ModuleCat.{0} L} {a : κ → (M ⟶ M)} {b : κ → (M' ⟶ M')} (h : Conj a b) :
    finrank L (eig (fun i => (a i).hom) t) = finrank L (eig (fun i => (b i).hom) t) :=
  h.elim fun e h => eig_congr e.toLinearEquiv fun i v => congr($(h i).hom v)
theorem Like.mu (h : Like a b) (t k) : mu a t k = mu b t k := (h.homology k).eig
theorem mu_comp (_ : FiniteDimensional L (X.homology k)) (a : κ → (X ⟶ X)) (t) (f : κ' → κ) : mu a t k ≤ mu (fun i => a (f i)) (fun i => t (f i)) k :=
  Submodule.finrank_mono (le_iInf_comp _ f)

variable (X k) in
theorem pres : Function.Injective (X.iCycles k).hom ∧ Function.Surjective (X.homologyπ k).hom ∧
    (X.iCycles k).hom.range = (X.d k (k + 1)).hom.ker ∧ (X.toCycles (k - 1) k).hom.range = (X.homologyπ k).hom.ker :=
  ⟨(ModuleCat.mono_iff_injective _).1 inferInstance, (ModuleCat.epi_iff_surjective _).1 inferInstance,
    (ShortComplex.exact_of_f_is_kernel (.mk _ _ (X.iCycles_d k (k + 1))) (X.cyclesIsKernel k _ (by simp))).moduleCat_range_eq_ker,
    (ShortComplex.exact_of_g_is_cokernel (.mk _ _ (X.toCycles_comp_homologyπ (k - 1) k)) (X.homologyIsCokernel _ k (by simp))).moduleCat_range_eq_ker⟩

theorem finite_homology {u : L} {r} (h : Betti u X r) (hu : u ≠ 0) (k) : FiniteDimensional L (X.homology k) ∧ finrank L (X.homology k) ≤ r k := by
  obtain ⟨c, hc, a, b, s, t, e⟩ := h.rankAt hu.isUnit k
  rw [(RingHom.injective_iff_ker_eq_bot (RingHom.id L)).1 Function.injective_id, Submodule.bot_smul, Submodule.mem_bot] at e
  obtain ⟨inj, sur, ei, eπ⟩ := pres k X
  let f := s.hom ∘ₗ (X.iCycles k).hom
  have le : f.ker ≤ (X.homologyπ k).hom.ker := fun z (m : s.hom _ = 0) => by
    have d : (X.d k (k + 1)).hom ((X.iCycles k).hom z) = 0 := ei.le ⟨z, rfl⟩
    have := congr($(e).hom ((X.iCycles k).hom z))
    refine (Submodule.smul_mem_iff_of_isUnit _ hc).1 (eπ.le ⟨a.hom ((X.iCycles k).hom z), inj (congr($(X.toCycles_i (k - 1) k).hom _).trans (.symm ?_))⟩)
    simpa [d, m, sub_eq_zero] using this
  have : Function.Surjective (f.ker.liftQ _ le ∘ₗ f.quotKerEquivRange.symm.toLinearMap) :=
    (Function.Surjective.of_comp (f := f.ker.liftQ _ le) (g := f.ker.mkQ) sur).comp f.quotKerEquivRange.symm.surjective
  exact ⟨.of_surjective _ this, (LinearMap.finrank_le_finrank_of_surjective this).trans (f.range.finrank_le.trans (by simp))⟩

theorem ker_homology [FiniteDimensional L (X.X k)] [FiniteDimensional L (X.X (k - 1))] (W : X ⟶ X) :
    finrank L (blk (X.d (k - 1) k).hom (X.d k (k + 1)).hom (W.f k).hom).ker = finrank L (homologyMap W k).hom.ker + finrank L (X.X (k - 1)) :=
  let ⟨inj, sur, ei, eπ⟩ := pres k X
  have := FiniteDimensional.of_injective _ inj
  ker_blk (w := (cyclesMap W k).hom) inj sur ei eπ (fun x => congr($(X.toCycles_i (k - 1) k).hom x)) (fun x => congr($(cyclesMap_i W k).hom x))
    congr($((homologyπ_naturality W k).symm).hom)

theorem mu_cone {r} (h : Betti 1 X r) (u : X ⟶ X) (c : Comm a) (e : ∀ i, u ≫ a i = a i ≫ u) :
    mu (fun i => mappingCone.map u u _ _ (e i)) t k ≤ mu a t k + mu a t (k + 1) := by
  let H := homologyFunctor (ModuleCat.{0} L) (.up ℤ)
  let s : CategoryTheory.shiftFunctor (ArtinAllFields.OperatorCalculus.Cx L) (1 : ℤ) ⋙ H k ≅ H (k + 1) := ShiftSequence.shiftIso _ 1 k (k + 1) (add_comm ..)
  have := fun k => (finite_homology h one_ne_zero k).1
  have := (finite_homology (h.cone h u) one_ne_zero k).1
  have i : (X⟦(1 : ℤ)⟧).homology k ≅ X.homology (k + 1) := s.app X
  have := Module.Finite.equiv i.symm.toLinearEquiv
  have sh : mu (fun i => (a i)⟦(1 : ℤ)⟧') t k = mu a t (k + 1) := (conj_nat s a).eig
  have sq {X Y : ArtinAllFields.OperatorCalculus.Cx L} {f : X ⟶ Y} {a b} (h : f ≫ b = a ≫ f) (v) :
      (homologyMap f k).hom ((homologyMap a k).hom v) = (homologyMap b k).hom ((homologyMap f k).hom v) := by
    simpa [homologyMap_comp] using congr((homologyMap $(h.symm) k).hom v)
  rw [← sh]
  exact eig_exact (H := X.homology k) (H' := (mappingCone u).homology k) (H'' := (X⟦(1 : ℤ)⟧).homology k)
    ((shortExact_of_degreewise_shortExact _ fun i => (mappingCone.triangleRotateShortComplexSplitting u i).shortExact).homology_exact₂ k).moduleCat_range_eq_ker
    (fun i j => congr($(c.map (H k) j i).hom)) (fun i => sq (mappingCone.triangleMap u u _ _ (e i)).comm₂) fun i => sq (mappingCone.triangleMap u u _ _ (e i)).comm₃

theorem mu_kos [Fintype ι] {K : Kos ι (ModuleCat.{0} L)} (h : ∃ r, Betti 1 K.C r) {T : κ → (K ⟶ K)} (c : Comm T) (t k) :
    mu (fun i => kos.map (T i)) t k ≤ ∑ j ∈ .range (Fintype.card ι + 1), (Fintype.card ι).choose j * mu (fun i => (T i).1) t (k + j) := by
  suffices ∀ (l : List ι) k, mu (fun i => ((Kos.cones l).map (T i)).1) t k ≤ ∑ j ∈ .range (l.length + 1), l.length.choose j * mu (fun i => (T i).1) t (k + j) from
    (this _ k).trans (by simp)
  intro l
  induction l with
  | nil => intro k; simp; rfl
  | cons x l ih =>
    intro k
    obtain ⟨r, b⟩ := betti_cones h l
    refine (mu_cone b _ (fun i j => congrArg Subtype.val (c.map (Kos.cones l) i j)) fun i => ((Kos.cones l).map (T i)).2 x).trans ((add_le_add (ih _) (ih _)).trans ?_)
    simpa [add_assoc, add_comm (1 : ℤ)] using (Finset.sum_choose_succ_mul (fun j _ => mu (fun i => (T i).1) t (k + j)) l.length).ge
end

variable {Y : ArtinAllFields.OperatorCalculus.Cx A} {T : κ → (Y ⟶ Y)}

variable (T) in
def muAt (t : κ → A) (f : A →+* L) (k : ℤ) : ℕ := mu (fun i => (tens f).cx.map (T i)) (fun i => f (t i)) k

variable (Y) in
def act (f : A →+* L) (k : ℤ) : End Y →+* Module.End L (((tens f).cx.obj Y).homology k) :=
  (ModuleCat.endRingEquiv _).toRingHom.comp (.mk' (((tens f).cx ⋙ homologyFunctor _ _ k).mapEnd Y) fun _ _ => ((tens f).cx ⋙ homologyFunctor _ _ k).map_add)

theorem act_scalar (f : A →+* L) (s : A) : act Y f k (s • 1) = f s • 1 := by
  have : (tens f).cx.map (s • 𝟙 Y) = f s • 𝟙 _ :=
    hom_ext _ _ fun i => ((tens f).smul s (𝟙 _)).trans (congrArg _ (CategoryTheory.Functor.map_id ..))
  have e (X : ArtinAllFields.OperatorCalculus.Cx L) : homologyMap (f s • 𝟙 X) k = f s • 𝟙 _ :=
    (ShortComplex.homologyMap_smul (φ := 𝟙 (X.sc k)) (f s)).trans (congrArg _ (ShortComplex.homologyMap_id _))
  exact congrArg ModuleCat.Hom.hom ((congrArg (homologyMap · k) this).trans (e _))

theorem open_free (fr : ∀ i, Module.Free A (Y.X i) ∧ Module.Finite A (Y.X i)) {u r} (h : Betti u Y r) (hu : IsUnit u) (t : κ → A) (g : A →+* L)
    (c : Comm fun i => homologyMap ((tens g).cx.map (T i)) k) : ∃ c, g c ≠ 0 ∧ ∀ (K : Type) [Field K] (f : A →+* K), f c ≠ 0 → muAt T t f k ≤ muAt T t g k := by
  choose _ _ using fr
  have := g.domain_nontrivial
  have e {K : Type} [Field K] (f : A →+* K) (i) : act Y f k (End.of (T i) - t i • 1) = (homologyMap ((tens f).cx.map (T i)) k).hom - f (t i) • 1 := by
    rw [map_sub, act_scalar]; rfl
  obtain ⟨W, m, le⟩ := have := (finite_homology (h.coeff (tens g)) (hu.map g).ne_zero k).1
    exists_ker_le _ (e g) (fun i j => congr($(c j i).hom)) (r k)
  have key {K : Type} [Field K] (f : A →+* K) : letI := f.toAlgebra
      finrank K (blk ((Y.d (k - 1) k).hom.baseChange K) ((Y.d k (k + 1)).hom.baseChange K) ((W.f k).hom.baseChange K)).ker =
        finrank K (act Y f k W).ker + finrank A (Y.X (k - 1)) := by
    letI := f.toAlgebra
    have fin (i) : FiniteDimensional K (((tens f).cx.obj Y).X i) := inferInstanceAs (Module.Finite K (TensorProduct A K (Y.X i)))
    exact (ker_homology (k := k) ((tens f).cx.map W)).trans (congrArg _ (Module.finrank_baseChange (R := K) (S := A) (M' := Y.X (k - 1))))
  obtain ⟨c, ne, H⟩ := letI := g.toAlgebra; ker_blk_le L (Y.d (k - 1) k).hom (Y.d k (k + 1)).hom (W.f k).hom
  refine ⟨c, ne, fun K _ f ne => ?_⟩
  obtain ⟨_, bd⟩ := finite_homology (h.coeff (tens f)) (hu.map f).ne_zero k
  have := (finite_homology (h.coeff (tens g)) (hu.map g).ne_zero k).1
  exact (Submodule.finrank_mono (eig_le_ker _ (e f) bd m)).trans
    ((Nat.le_of_add_le_add_right ((key f).ge.trans ((@H K _ f.toAlgebra ne).trans (key g).le))).trans (Submodule.finrank_mono le))

theorem exists_open {u r} (h : Betti u Y r) (hu : IsUnit u) (bd : ∃ b, ∀ i > b, Subsingleton (Y.X i)) (c : Comm fun i => ho.map (T i)) (t : κ → A) (g : A →+* L) (k) :
    ∃ c, g c ≠ 0 ∧ ∀ (K : Type) [Field K] (f : A →+* K), f c ≠ 0 → muAt T t f k ≤ muAt T t g k := by
  obtain ⟨P, fr, -, ⟨e⟩⟩ := h.exists_free hu bd
  obtain ⟨T', l⟩ := exists_like e T
  have eq {K : Type} [Field K] (f : A →+* K) : muAt T t f k = muAt T' t f k := (l.symm.map _).mu _ _
  simp only [eq]
  exact open_free fr (h.retract (f := e.inv) (g := e.hom) (k := 0) ⟨e.homotopyHomInvId.trans (.ofEq (by simp))⟩) hu t g
    ((conj_nat (HomotopyCategory.homologyFunctorFactors _ _ k) fun i => (tens g).cx.map (T' i)).symm.comm
      (((l.1.comm c).map ((tens g).F.mapHomotopyCategory _)).map (HomotopyCategory.homologyFunctor _ _ k)))

theorem muAt_le {K : Type} [Field K] {u r} (h : Betti u Y r) (bd : ∃ b, ∀ i > b, Subsingleton (Y.X i)) (c : Comm fun i => ho.map (T i)) (t : κ → A)
    {f : A →+* K} {g : A →+* L} (hu : g u ≠ 0) (le : RingHom.ker f ≤ RingHom.ker g) (k) : muAt T t f k ≤ muAt T t g k := by
  let a := algebraMap A (Localization.Away u)
  have lift {K : Type} [Field K] (f : A →+* K) (h : f u ≠ 0) : ∃ f' : _ →+* K, f'.comp a = f := ⟨_, IsLocalization.Away.lift_comp u h.isUnit⟩
  obtain ⟨f, rfl⟩ := lift f fun z => hu (le z)
  obtain ⟨g, rfl⟩ := lift g hu
  have eq {K : Type} [Field K] (f : _ →+* K) : muAt T t (f.comp a) k = muAt (fun i => (tens a).cx.map (T i)) (a ∘ t) f k :=
    (conj_nat (Tot.tens_comp a f).some.symm T).like.mu _ _
  rw [eq, eq]
  obtain ⟨c, ne, H⟩ := exists_open (T := fun i => (tens a).cx.map (T i)) (h.coeff (tens a)) (IsLocalization.Away.algebraMap_isUnit u)
    (bd.imp fun _ h i l => ModuleCat.subsingleton_of_isZero ((tens a).F.map_isZero (ModuleCat.isZero_iff_subsingleton.2 (h i l))))
    (c.map ((tens a).F.mapHomotopyCategory _)) (a ∘ t) g k
  exact H K f fun z => ne (((IsLocalization.orderEmbedding (.powers u) _).le_iff_le (a := RingHom.ker f) (b := RingHom.ker g)).1 le z)

end ArtinAllFields.EF.Sh.HomotopyMultiplicities
