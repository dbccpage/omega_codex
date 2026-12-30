import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.ChartFlagComparison.KoszulTensor
import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.Kunneth.BoundaryOrdinary
import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.Chart
import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.Patching
noncomputable section
open scoped Classical
namespace ArtinAllFields.EF.Sh.ChartFlagComparison
open CategoryTheory MonoidalCategory _root_.ArtinAllFields.Cx
variable {p N M : ℕ} [Fact p.Prime] {A ι G H : Type} [CommRing A] [Fintype ι] [Group G] [Group H]

theorem betti_dvd {u v : A} {Y r} (h : Betti u Y r) (d : u ∣ v) : Betti v Y r := fun i => (h i).imp fun k h => by
  obtain ⟨c, rfl⟩ := d
  rw [mul_pow, mul_comm, mul_smul]; exact h.smul _

theorem betti_isog {u v : A} {Y Y' : ArtinAllFields.OperatorCalculus.Cx A} {f : Y ⟶ Y'} {k : ℕ} {r} (i : Isog (v ^ k) f) (h : Betti u Y r) : Betti (u * v) Y' r := by
  obtain ⟨g, -, ⟨e⟩⟩ := i
  refine (betti_dvd h (dvd_mul_right u v)).retract (f := f) (g := u ^ k • g) (k := k) ?_
  rw [Linear.smul_comp, mul_pow, mul_smul]; exact ⟨e.smul _⟩

theorem transport {κ : Type 1} {X Y X' Y' : ArtinAllFields.OperatorCalculus.Cx A} {u : A} {f : X ⟶ Y} {a : κ → _} {b a' b'} (h : Carries f a b) (i : ∃ k : ℕ, Isog (u ^ k) f) (l : X' ≅ X)
    (r : ∃ e : Y ≅ Y', Carries e.hom b b') (hl : Carries l.hom a' a) : ∃ (c : X' ⟶ Y') (k : ℕ), Carries c a' b' ∧ Isog (u ^ k) c := by
  obtain ⟨k, i⟩ := i
  obtain ⟨r, hr⟩ := r
  exact ⟨l.hom ≫ f ≫ r.hom, k, fun T => by simp [reassoc_of% hl T, reassoc_of% h T, hr T], (isog_left l rfl).2 (isog_right i r)⟩

theorem exists_aug {W P : Rep.{0} A G} {U : ι → (W ⟶ W)} {u : A} (q : ∃ f : kos.obj (Kos.of (one.obj W) fun a => one.map (U a)) ⟶ one.obj P, IsIsogenyQuasiIsoUpToScalar u f)
    (comm : ∀ a b, U a ≫ U b = U b ≫ U a) : ∃ (g : W ⟶ P) (c : _) (z : _), (∀ a, U a ≫ g = 0) ∧
      IsIsogenyQuasiIsoUpToScalar u (Aug.cones (Z := ⟨one.obj W, fun a => one.map (U a), c⟩) ⟨one.map g, z⟩ Finset.univ.toList).1 := by
  have c (a b) : one.map (U a) ≫ one.map (U b) = one.map (U b) ≫ one.map (U a) := ((CommSq.mk (comm a b)).map one).w
  have e (C : RepCochainComplex A G) (U : ι → (C ⟶ C)) (c) : Kos.of C U = ⟨C, U, c⟩ := by unfold Kos.of; congr; exact if_pos c
  rw [e _ _ c] at q
  obtain ⟨f, q⟩ := q
  have low : Low (one.obj W) (one.obj P) := fun i j l h => by
    by_cases z : j = 0
    · exact (within_one (b := 0) P i (by omega)).eq_of_tgt _ _
    · exact (within_one (b := 0) W j (by omega)).eq_of_src _ _
  obtain ⟨⟨g, z⟩, rfl⟩ := Low.exists_aug (Z := ⟨one.obj W, fun a => one.map (U a), c⟩) low (l := Finset.univ.toList) (by simp) f
  obtain ⟨g, rfl⟩ := one.map_surjective (X := W) (Y := P) g
  exact ⟨g, c, z, fun a => one.map_injective (by rw [Functor.map_comp, Functor.map_zero]; exact z a), q⟩

section
variable {K : Type} [Field K] [NumberField K] {T T' : Set (Pl K)}

theorem exists_nat {Φ : Rep.{0} A (GA K N) ⥤ ArtinAllFields.OperatorCalculus.Cx A} [Φ.Additive] (h : IsEx T Φ) {W P : Rep.{0} A (GA K N)} (mW : IsMod T W) (mP : IsMod T P)
    (U : ι → (W ⟶ W)) (s : ι → A) {u : A} (q : ∃ f : kos.obj (Kos.of (one.obj W) fun a => one.map (U a - s a • 𝟙 _)) ⟶ one.obj P, IsIsogenyQuasiIsoUpToScalar u f)
    (comm : ∀ a b, U a ≫ U b = U b ≫ U a) {F F' : Rep.{0} A (GA K M) ⥤ Rep.{0} A (GA K N)} [F.Additive] [F'.Additive] (e : F ⋙ tensorRight P ≅ F')
    (md : ∀ V, IsMod T' V → IsMod T (F.obj V)) (cm) :
    ∃ c : onComplexes F ⋙ Kos.ofNat (fun a => tensNat (commOr U a)) cm s ⋙ kos ⟶ onComplexes F', ∀ (V : RepCochainComplex A (GA K M)) b, Within b V → (∀ k, IsMod T' (V.X k)) →
      Isog (u ^ (4 * (Finset.univ : Finset ι).toList.length + 4)) ((tot Φ).map (c.app V)) := by
  obtain ⟨g, c, z, hg, q⟩ := exists_aug q fun a b => by
    simp only [Preadditive.sub_comp, Preadditive.comp_sub, Linear.smul_comp, Linear.comp_smul, Category.id_comp, Category.comp_id, comm a b]
    module
  have eU (V : RepCochainComplex A (GA K N)) (a) : (tens V).map (commOr U a) - s a • 𝟙 _ = (tens V).map (U a - s a • 𝟙 _) := by
    rw [commOr, if_pos comm, Functor.map_sub, Functor.map_smul, CategoryTheory.Functor.map_id]
  have z' (V : RepCochainComplex A (GA K N)) (a) : ((tens V).map (commOr U a) - s a • 𝟙 _) ≫ (tens V).map g = 0 := by rw [eU, ← Functor.map_comp, hg, Functor.map_zero]
  obtain ⟨c, hc⟩ : ∃ c : Kos.ofNat (fun a => tensNat (commOr U a)) cm s ⋙ kos ⟶ onComplexes (tensorRight P), ∀ (V : RepCochainComplex A (GA K N)) b, Within b V → (∀ k, IsMod T (V.X k)) →
      Isog (u ^ (4 * (Finset.univ : Finset ι).toList.length + 4)) ((tot Φ).map (c.app V)) := by
    let Z := Kos.ofNat (fun a => tensNat (commOr U a)) cm s
    let a (V) : Aug (Z.obj V) ((tens V).obj P) := ⟨(tens V).map g, z' V⟩
    refine ⟨⟨fun V => ((a V).cones Finset.univ.toList).1, fun V V' f => (a V).nat (a V') (Z.map f) _ ((tensNat g).naturality f) _⟩, fun V b bd mv => ?_⟩
    exact isog_swap Φ (tens V) (isog_tens h bd mv q (within_cones (within_one W) _) (within_one P) (isMod_cones _ (isMod_one mW) _) (isMod_one mP)) (eU V) (Z.obj V).comm (z' V)
  have k {X Y Z : RepCochainComplex A (GA K N)} {v} {f : X ⟶ Y} (i : Isog v ((tot Φ).map f)) (e : Y ≅ Z) : Isog v ((tot Φ).map (f ≫ e.hom)) := by
    rw [Functor.map_comp]; exact isog_right i ((tot Φ).mapIso e)
  have E : onComplexes F ⋙ onComplexes (tensorRight P) ≅ onComplexes F' := NatIso.mapHomologicalComplex e (.up ℤ)
  exact ⟨Functor.whiskerLeft _ c ≫ E.hom, fun V b bd mv => k (hc ((onComplexes F).obj V) b (fun i l => F.map_isZero (bd i l)) fun i => md _ (mv i)) (E.app V)⟩

variable {δ : Fin N → (Af K)ˣ →* Aˣ}

omit [Fact p.Prime] in
theorem smooth (h : IsChar p T δ) (le : T' ⊆ T) (k) : IsLocallyConstant (δ k ∘ part T') := by
  simpa only [Function.comp_def, ArtinAllFields.Cx.part_part, Set.inter_eq_right.2 le] using (h.smooth k).comp_continuous (Lc.continuous_part (T := T'))

theorem isAt_ind {𝔅 : Set (GA K N × H × A)} (off : ∀ b, (part T'ᶜ b, 1, 1) ∈ 𝔅) (le : T' ⊆ T) (V) : IsAt T ((ind 𝔅).obj V) :=
  ⟨isSmoothRep_ind _ _, fun g => LinearMap.ext fun f => Subtype.ext <| funext fun a => ExactFreeChains.ind_congr off f (a := (part T g)⁻¹ * a) (b := g⁻¹ * a) <| by
    simp only [map_mul, map_inv, ArtinAllFields.Cx.part_part, Set.inter_eq_left.2 le]⟩

variable [Algebra ℤ_[p] A] (X : Side p K) (h : IsChar p T δ) {B : Blk N M K} (le : B.V ⊆ wild p K)
include h le

theorem isMod_wild (V) (m : IsMod B.V V) : IsMod T ((par X (wild p K) δ B).obj V) :=
  isMod_mono (isMod_par X (h.lev.finite.subset h.lev.wild) h.nil (smooth h h.lev.wild) le m) h.lev.wild

theorem isEx_wild {Φ : Rep.{0} A (GA K N) ⥤ ArtinAllFields.OperatorCalculus.Cx A} (e : IsEx T Φ) : IsEx B.V (par X (wild p K) δ B ⋙ Φ) :=
  isEx_comp e _ (isMod_wild X h le) (fun V _ => isAt_ind (ExactFreeChains.off_par X δ B) h.lev.wild V) (par_exact X (h.lev.finite.subset h.lev.wild) h.nil (smooth h h.lev.wild) le)

theorem wild_ord : Nonempty ((onComplexes (par X (wild p K) δ B)).obj (one.obj (ps X B.V fun k => ∏ᶠ v ∈ B.V, (δ (B.idx v k)).comp (part {v}))) ≅ one.obj (ps X (wild p K) δ)) := by
  have fn := h.lev.finite.subset h.lev.wild
  have fin := fn.subset le
  obtain ⟨e, -⟩ := par_ps X fn h.nil (smooth h h.lev.wild) le (δ' := fun k => ∏ᶠ v ∈ B.V, (δ (B.idx v k)).comp (part {v})) fun v m k a => by
    rw [finprod_mem_eq_finite_toFinset_prod _ fin, MonoidHom.finsetProd_apply, Finset.prod_eq_single_of_mem v (fin.mem_toFinset.2 m) fun w _ ne => ?_]
    · rw [MonoidHom.comp_apply, part_part, Set.inter_self]
    · rw [MonoidHom.comp_apply, part_part, Set.singleton_inter_eq_empty.2 (show w ∉ {v} from ne), Lc.part_empty, map_one]
  exact ⟨(HomologicalComplex.singleMapHomologicalComplex (par X (wild p K) δ B) (.up ℤ) 0).app _ ≪≫ one.mapIso e⟩
end

variable {R : ℕ → Type} [∀ j, CommRing (R j)] {x : StageRingProduct R →+* A}

theorem patched (ae : FactorsThroughGerm x) {κ : StageIndex₂ → Type 1} {Φ : ∀ i : StageIndex₂, Rep.{0} (R i.1) G ⥤ ArtinAllFields.OperatorCalculus.Cx (R i.1)} {Ψ : ∀ i : StageIndex₂, Rep.{0} (R i.1) H ⥤ ArtinAllFields.OperatorCalculus.Cx (R i.1)}
    {F : ∀ i : StageIndex₂, Rep.{0} (R i.1) H ⥤ Rep.{0} (R i.1) G} [∀ i, (Φ i).Additive] [∀ i, (Ψ i).Additive] [∀ i, (F i).Additive]
    {τ : ∀ i, κ i → (Φ i ⟶ Φ i)} {σ : ∀ i, κ i → (Ψ i ⟶ Ψ i)} (e : ∀ i, ∃ e : F i ⋙ Φ i ≅ Ψ i, Carries e.hom (fun Z => Functor.whiskerLeft _ (τ i Z)) (σ i))
    {L : ∀ i : StageIndex₂, RepCochainComplex (R i.1) H ⥤ RepCochainComplex (R i.1) G} {L' : ∀ i : StageIndex₂, RepCochainComplex (R i.1) G ⥤ RepCochainComplex (R i.1) G} (c : ∀ i, L i ⋙ L' i ⟶ onComplexes (F i)) :
    ∃ C : Functor.pi L ⋙ Functor.pi L' ⋙ Tot.pt x Φ ⟶ Tot.pt x Ψ, ∀ π,
      (Carries (C.app π) (fun T : ∀ i, κ i => (Tot.op x Φ fun i => τ i (T i)).app ((Functor.pi L').obj ((Functor.pi L).obj π))) fun T => (Tot.op x Ψ fun i => σ i (T i)).app π) ∧
      ∀ (u : StageRingProduct R) (k : ℕ), (∀ᶠ i in StageUltrafilter₃, Isog (u i ^ k) ((tot (Φ i)).map ((c i).app (π i)))) → Isog (x u ^ k) (C.app π) := by
  have (i : StageIndex₂) : ∃ C : (L i ⋙ L' i) ⋙ tot (Φ i) ⟶ tot (Ψ i), ∀ V, (∀ Z, (totMap (τ i Z)).app _ ≫ C.app V = C.app V ≫ (totMap (σ i Z)).app V) ∧
      ∀ u, Isog u ((tot (Φ i)).map ((c i).app V)) → Isog u (C.app V) := by
    obtain ⟨e, he⟩ := e i
    refine ⟨Functor.whiskerRight (c i) _ ≫ totMap e.hom, fun V => ⟨fun Z => ?_, fun u h => isog_right h ((totIso e).app V)⟩⟩
    have := congrArg totMap (he Z)
    rw [totMap_comp, totMap_comp] at this
    exact ((CommSq.mk ((totMap (τ i Z)).naturality ((c i).app V)).symm).vert_comp ((CommSq.mk this).map ((evaluation _ _).obj V))).w
  choose C hC using this
  have sq {Y₁ Y₂ Y₃ Y₄ : ∀ i : StageIndex₂, ArtinAllFields.OperatorCalculus.Cx (R i.1)} (a : Y₁ ⟶ Y₂) (b : Y₂ ⟶ Y₄) (c : Y₁ ⟶ Y₃) (d : Y₃ ⟶ Y₄) (h : ∀ i, a i ≫ b i = c i ≫ d i) :
      (patchingFunctor x).map a ≫ (patchingFunctor x).map b = (patchingFunctor x).map c ≫ (patchingFunctor x).map d := by
    rw [← Functor.map_comp, ← Functor.map_comp]; exact congrArg _ (funext h)
  refine ⟨Functor.whiskerRight (NatTrans.pi C) (patchingFunctor x), fun π => ⟨fun T => sq _ _ _ _ fun i => (hC i (π i)).1 (T i), fun u k h => ?_⟩⟩
  rw [← map_pow]
  exact ae.map_isog (f := (NatTrans.pi C).app π) (h.mono fun i => (hC i (π i)).2 _)

theorem patched_ind (ae : FactorsThroughGerm x) {K : Type} [Field K] [NumberField K] (X : Side p K) (S : ℕ → Set (Pl K)) (𝔅 : ∀ i : StageIndex₂, Set (GA K N × GA K M × R i.1))
    {𝒜 : ℕ → Set (Pos K)} (h𝒜 : 𝒜 = ⊥ ∨ 𝒜 = ⊤) (off : ∀ (i : StageIndex₂) b, (part (S i.2)ᶜ b, 1, 1) ∈ 𝔅 i) {Q : Set (Pl K)} {u : StageRingProduct R} {k : ℕ}
    {L : ∀ i : StageIndex₂, RepCochainComplex (R i.1) (GA K M) ⥤ RepCochainComplex (R i.1) (GA K N)} {L' : ∀ i : StageIndex₂, RepCochainComplex (R i.1) (GA K N) ⥤ RepCochainComplex (R i.1) (GA K N)}
    (h : ∀ᶠ i : StageIndex₂ in StageUltrafilter₃, ∃ c : L i ⋙ L' i ⟶ onComplexes (ind (𝔅 i)), ∀ (V : RepCochainComplex (R i.1) (GA K M)) b, Within b V → (∀ k, IsMod Q (V.X k)) →
      Isog (u i ^ k) ((tot (chains X (S i.2) (idRel N (R i.1) (S i.2)) (𝒜 i.2))).map (c.app V))) :
    ∃ (C : Functor.pi L ⋙ Functor.pi L' ⋙ patch X S x (fun i => idRel N _ (S i.2)) 𝒜 ⟶ patch X S x 𝔅 𝒜) (k : ℕ), ∀ π,
      (Carries (C.app π) (fun T => (patchOp X S x (fun i => idRel N _ (S i.2)) 𝒜 T).app ((Functor.pi L').obj ((Functor.pi L).obj π))) fun T => (patchOp X S x 𝔅 𝒜 T).app π) ∧
      (IsTower Q π → Isog (x u ^ k) (C.app π)) := by
  have (i : StageIndex₂) : Nonempty (L i ⋙ L' i ⟶ onComplexes (ind (𝔅 i))) := ⟨0⟩
  obtain ⟨c, h⟩ := Filter.skolem.1 h
  have e (i : StageIndex₂) := ExactFreeChains.chains_ind X (S := S i.2) (A := 𝒜 i.2) (off i) (h𝒜.imp (congrFun · i.2) (congrFun · i.2))
  obtain ⟨C, hC⟩ := patched ae (κ := fun i => Oper N (R i.1) X (S i.2)) (Φ := fun i => chains X (S i.2) (idRel N (R i.1) (S i.2)) (𝒜 i.2))
    (Ψ := fun i => chains X (S i.2) (𝔅 i) (𝒜 i.2)) (F := fun i => ind (𝔅 i)) (τ := fun _ Z => Z.nat _ _) (σ := fun _ Z => Z.nat _ _) e c
  delta patchOp patch
  refine ⟨C, k, fun π => ⟨(hC π).1, fun t => ?_⟩⟩
  obtain ⟨b, hb⟩ := t.within
  exact (hC π).2 u k (h.mono fun i h => h (π i) b (hb i) (t.mod i))

theorem isog_tot_kos {𝒞 : Type*} [Category 𝒞] [Preadditive 𝒞] [Limits.HasBinaryBiproducts 𝒞] (Φ : 𝒞 ⥤ ArtinAllFields.OperatorCalculus.Cx A) [Φ.Additive] {Z Z' : Kos ι 𝒞} (f : Z ⟶ Z') {u : A}
    (h : Isog u ((tot Φ).map f.1)) : Isog (u ^ 6 ^ Fintype.card ι) ((tot Φ).map (kos.map f)) := by
  have c {X Y : CochainComplex 𝒞 ℤ} {f : X ⟶ Y} {a b} {v : A} (e : a ≫ f = f ≫ b) (h : Isog v ((tot Φ).map f)) :
      Isog (v ^ 6) ((tot Φ).map (CochainComplex.mappingCone.map a b f f e)) :=
    have s := ((CommSq.mk e).map (tot Φ)).w
    isog_congr _ _ (((AsCone.std_hom e).tot Φ).iso s).symm (isog_cone s h h)
  have (l : List ι) : Isog (u ^ 6 ^ l.length) ((tot Φ).map ((Kos.cones l).map f).1) := by
    induction l with
    | nil => rw [List.length_nil, pow_zero, pow_one]; exact h
    | cons k l ih => rw [List.length_cons, pow_succ, pow_mul]; exact c (((Kos.cones l).map f).2 k) ih
  rw [← Finset.card_univ, ← Finset.length_toList]
  exact this _

theorem isog_sharp {Φ : Rep.{0} A G ⥤ ArtinAllFields.OperatorCalculus.Cx A} {F : Rep.{0} A H ⥤ Rep.{0} A G} {F' : Rep.{0} A G ⥤ Rep.{0} A G} [Φ.Additive] [F.Additive] [F'.Additive]
    {V V' : RepCochainComplex A H} {f : V ⟶ V'} {u : A} {k : ℕ} (h : Isog (u ^ k) ((tot (F ⋙ F' ⋙ Φ)).map f)) (U : ι → (onComplexes F' ⟶ onComplexes F')) (c) (s : ι → A) :
    Isog (u ^ (k * 6 ^ Fintype.card ι)) ((tot Φ).map ((Kos.ofNat U c s ⋙ kos).map ((onComplexes F).map f))) := by
  rw [pow_mul]; exact isog_tot_kos Φ ((Kos.ofNat U c s).map ((onComplexes F).map f)) h

theorem isog_dvd {u v : A} {Y Y' : ArtinAllFields.OperatorCalculus.Cx A} {f : Y ⟶ Y'} (h : Isog u f) (d : u ∣ v) : Isog v f := by
  obtain ⟨c, rfl⟩ := d
  simpa using isog_comp h (v := c) (g := 𝟙 _) ⟨c • 𝟙 _, ⟨.ofEq (by simp)⟩, ⟨.ofEq (by simp)⟩⟩

theorem isog_patch (ae : FactorsThroughGerm x) {K : Type} [Field K] [NumberField K] (X : Side p K) (S : ℕ → Set (Pl K)) (𝔅 : ∀ i : StageIndex₂, Set (GA K N × H × R i.1))
    (𝒜 : ℕ → Set (Pos K)) {V V' : ∀ i : StageIndex₂, RepCochainComplex (R i.1) H} (f : V ⟶ V')
    (u : StageRingProduct R) (k : ℕ) (h : ∀ᶠ i : StageIndex₂ in StageUltrafilter₃, Isog (u i ^ k) ((tot (chains X (S i.2) (𝔅 i) (𝒜 i.2))).map (f i))) :
    Isog (x u ^ k) ((patch X S x 𝔅 𝒜).map f) := by
  have (L : ∀ i : StageIndex₂, RepCochainComplex (R i.1) H ⥤ ArtinAllFields.OperatorCalculus.Cx (R i.1)) (h : ∀ᶠ i : StageIndex₂ in StageUltrafilter₃, Isog (u i ^ k) ((L i).map (f i))) : Isog (x u ^ k) ((Functor.pi L ⋙ patchingFunctor x).map f) := by
    rw [← map_pow]; exact ae.map_isog (f := (Functor.pi L).map f) h
  exact this _ h

variable {E : ArtinSoluble.ImagQuad p} {F : Fld E} (D : Num F) {S : F.Lev} [∀ j, Algebra ℤ_[p] (R j)]
  {y : Datum N (StageRingProduct R) S} (ok : y.Ok) {𝒜 : ℕ → Set (Pos D.K)} {B : Blk N M D.K}
include ok

theorem isMod_chart : ∀ᶠ i : StageIndex₂ in StageUltrafilter₃, IsMod (D.lev S i.2) (D.chartMod y i) := (D.isChart ok).mono fun i h =>
  have := ok.ring i.1
  isMod_mono (h.isMod D.X.odd) fun _ m => ((D.lev_diff S i.2).ge m).1

theorem isTower_empty {Q : Set (Pl D.K)} (z : Q = ∅) (δ : ∀ i : StageIndex₂, Fin 0 → (Af D.K)ˣ →* (R i.1)ˣ) : IsTower Q fun i => one.obj (ps D.X Q (δ i)) :=
  ⟨⟨0, fun _ => within_one _⟩, fun i => isMod_one (isMod_ps D.X (Set.finite_empty.subset z.le) (ok.ring i.1).nil fun k => k.elim0)⟩

theorem chart_stage (nb : y.Numbered) : ∃ k : ℕ, ∀ᶠ i : StageIndex₂ in StageUltrafilter₃,
    ∃ f : chartComplex p N (fun v : Tame S => D.gen v i.2) (y.at_ i).poly (fun v a => y.s v a i) ⟶ one.obj (ps D.X (D.lev S i.2 \ wild p _) (D.stageCharacter₂ y i)), IsIsogenyQuasiIsoUpToScalar (y.disc i ^ k) f := by
  obtain ⟨k, h⟩ := chart_ps (p := p) (K := D.K) N (Fintype.card (Tame S))
  refine ⟨k, ((D.isChart ok).and (D.isChr ok)).mono fun i ⟨ch, cr⟩ => ?_⟩
  have := ok.ring i.1
  have ϖ (v : Tame S) (a) : (D.stageCharacter₂ y i a (D.gen v i.2).ϖ).val = (y.δ a v.φ).val i := congrArg Units.val ((cr a).ϖ v)
  have h := h D.X _ _ _ _ _ le_rfl ch (D.stageCharacter₂ y i) (D.isNilpotent_chrs_sub_one ok i) fun v a => by
    rw [ϖ, (cr a).τ v]
    refine (congrFun (nb.τ v a) i).trans ?_
    simp [Datum.poly, Datum.map, Polynomial.eval_finsetSum]
  have s : (fun v a => y.s v a i) = fun v : Tame S => esym fun a => (D.stageCharacter₂ y i a (D.gen v i.2).ϖ).val := by
    funext v a; simp only [ϖ, nb.s, esym, Finset.sum_apply, Finset.prod_apply]
  have d : y.disc i = Sh.disc fun (v : Tame S) a => (D.stageCharacter₂ y i a (D.gen v i.2).ϖ).val := by
    simp only [ϖ, Datum.disc, Sh.disc, Finset.prod_apply, Pi.sub_apply]
  rw [s, d, D.lev_diff]; exact h

variable (h𝒜 : 𝒜 = ⊥ ∨ 𝒜 = ⊤) (le : B.V ⊆ wild p _)
include h𝒜 le

theorem stage (nb : y.Numbered) : ∃ k : ℕ, ∀ᶠ i : StageIndex₂ in StageUltrafilter₃,
    ∃ c : onComplexes (par D.X (wild p _) (D.stageCharacter₂ y i) B) ⋙ Kos.ofNat (D.symAt y i) (D.symAt_comm y i) (fun a => y.s a.1 a.2 i) ⋙ kos ⟶ onComplexes (par D.X (D.lev S i.2) (D.stageCharacter₂ y i) B),
      ∀ (V : RepCochainComplex (R i.1) (GA D.K M)) b, Within b V → (∀ k, IsMod B.V (V.X k)) →
        Isog (y.disc i ^ k) ((tot (chains D.X (D.lev S i.2) (idRel N (R i.1) (D.lev S i.2)) (𝒜 i.2))).map (c.app V)) := by
  obtain ⟨k, h⟩ := chart_stage D ok nb
  refine ⟨k * (4 * (Finset.univ : Finset (Tame S × Fin N)).toList.length + 4), (h.and ((D.isChart ok).and (isMod_chart D ok))).mono fun i hi => ?_⟩
  obtain ⟨q, ch, md⟩ := hi
  have := ok.ring i.1
  have c := D.isChar ok i
  have sub : D.lev S i.2 \ wild p _ ⊆ D.lev S i.2 := fun _ m => m.1
  have w : D.lev S i.2 \ (D.lev S i.2 \ wild p _) = wild p _ := sdiff_sdiff_eq_self c.lev.wild
  obtain ⟨e, -⟩ := par_split D.X c.lev.finite c.nil c.smooth sub (le.trans w.ge)
  rw [w] at e
  rw [pow_mul]
  exact exists_nat (isEx_id D.X c.lev (A := 𝒜 i.2) (h𝒜.imp (congrFun · i.2) (congrFun · i.2))) md (isMod_mono (isMod_ps D.X (c.lev.finite.subset sub) c.nil (smooth c sub)) sub)
    (fun a : Tame S × Fin N => chartT p N _ _ a.1 a.2) (fun a => y.s a.1 a.2 i) q (fun _ _ => ch.comm D.X.odd _ _ _ _) e (isMod_wild D.X c le) (D.symAt_comm y i)

attribute [local irreducible] patch patchOp in
set_option maxHeartbeats 600000 in
theorem compare (ae : FactorsThroughGerm x) (nb : y.Numbered) : ∃ (c : D.blkWild y B ⋙ D.sharp y ⋙ D.cx S x 𝒜 ⟶ D.bcx x 𝒜 y B) (k : ℕ), ∀ π,
    (Carries (c.app π) (fun T : D.Ops N S R => (D.op x 𝒜 T).app ((D.sharp y).obj ((D.blkWild y B).obj π))) fun T => (D.blockPatchedOperator x 𝒜 T y B).app π) ∧
      (IsTower B.V π → Isog (x y.disc ^ k) (c.app π)) := by
  obtain ⟨k, h⟩ := stage D ok h𝒜 le nb
  have := patched_ind ae D.X (D.lev S) (fun i => parRel D.X (D.lev S i.2) (D.stageCharacter₂ y i) B) h𝒜 (fun i => ExactFreeChains.off_par D.X (D.stageCharacter₂ y i) B) (u := y.disc) (k := k) (Q := B.V)
    (L := fun i => onComplexes (par D.X (wild p _) (D.stageCharacter₂ y i) B)) (L' := fun i => Kos.ofNat (D.symAt y i) (D.symAt_comm y i) (fun a => y.s a.1 a.2 i) ⋙ kos) h
  delta Num.blockPatchedOperator Num.op Num.bcx Num.cx Num.sharp Num.blkWild
  exact this

theorem blockComplex_map_isogeny (ae : FactorsThroughGerm x) {π π' : Tower M D.K R} (h : IsTower B.V π) (h' : IsTower B.V π') {f : π ⟶ π'} {u : StageRingProduct R} (q : ∀ᶠ i in StageUltrafilter₃, IsIsogenyQuasiIsoUpToScalar (u i) (f i)) :
    ∃ k : ℕ, Isog (x u ^ k) ((D.bcx x 𝒜 y B).map f) ∧ Isog (x u ^ k) ((D.blkWild y B ⋙ D.sharp y ⋙ D.cx S x 𝒜).map f) := by
  obtain ⟨k, q⟩ : ∃ k : ℕ, ∀ᶠ i : StageIndex₂ in StageUltrafilter₃, ∀ (Φ : Rep.{0} (R i.1) (GA D.K M) ⥤ ArtinAllFields.OperatorCalculus.Cx (R i.1)) [Φ.Additive], IsEx B.V Φ → Isog (u i ^ k) ((tot Φ).map (f i)) := by
    obtain ⟨b, hb⟩ := h.within
    obtain ⟨b', hb'⟩ := h'.within
    exact ⟨4 * (b + b') + 4, q.mono fun i q Φ _ e => e.isog (fun k l => hb i k (by omega)) (fun k l => hb' i k (by omega)) (fun k => ⟨h.mod i k, h'.mod i k⟩) q⟩
  have := ok.ring
  have a (m) : 𝒜 m = ∅ ∨ 𝒜 m = .univ := h𝒜.imp (congrFun · m) (congrFun · m)
  have inv (m) : B.Inv D.X (𝒜 m) := by obtain rfl | rfl := h𝒜; exacts [fun _ _ _ _ _ _ m => False.elim m, fun _ _ _ _ _ _ _ => trivial]
  refine ⟨k * 6 ^ Fintype.card (Tame S × Fin N), isog_dvd (u := x u ^ k) ?_ (pow_dvd_pow _ (Nat.le_mul_of_pos_right _ (by positivity))), ?_⟩
  · exact isog_patch ae D.X _ _ 𝒜 f u k (q.mono fun i q => q _ (isEx_par D.X (D.isChar ok i) (le.trans (D.isLev S _).wild) (ExactFreeChains.isSupp_of D.X (a _)) (inv _)))
  have cmp {𝒞 𝒟 : Type 1} [Category.{0} 𝒞] [Category.{0} 𝒟] {F : 𝒞 ⥤ 𝒟} {F' : 𝒟 ⥤ 𝒟} {Φ : 𝒟 ⥤ ArtinAllFields.OperatorCalculus.Cx A} {V V' : 𝒞} {f : V ⟶ V'} {v : A}
    (h : Isog v (Φ.map (F'.map (F.map f)))) : Isog v ((F ⋙ F' ⋙ Φ).map f) := h
  refine cmp (isog_patch ae D.X _ _ 𝒜 _ u _ ((q.and (isMod_chart D ok)).mono fun i q => ?_))
  exact isog_sharp (q.1 _ (isEx_wild D.X (D.isChar ok i) le (isEx_right (isEx_id D.X (D.isLev S i.2) (a i.2)) q.2))) (D.symAt y i) (D.symAt_comm y i) fun a => y.s a.1 a.2 i

end ArtinAllFields.EF.Sh.ChartFlagComparison
