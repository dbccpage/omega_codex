import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.PerfectComplexes.RieszProjector
import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.ProductFormula
import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Exchange.Join.CharacterPartDefs
noncomputable section
open scoped Classical
namespace ArtinAllFields.EF.RankInduction₂.Purity₃.ArcLemmas.ArcSiteLemmas
open CategoryTheory IsLocalRing _root_.ArtinAllFields.OperatorCalculus Sh Sh.OperatorProjectors Polynomial
open HomologicalComplex (homologyMap)
variable {A B C : Type} {κ Ω : Type*} [CommRing A] [CommRing B] [CommRing C] {Y : ArtinAllFields.OperatorCalculus.Cx A} {u : A} {r : ℤ → ℕ} {φ : A →+* C} {i j : ℤ}

theorem homology_congr {a b : Y ⟶ Y} (h : a.f i = b.f i) : homologyMap a i = homologyMap b i := by
  have : HomologicalComplex.cyclesMap a i = HomologicalComplex.cyclesMap b i := by simp [← cancel_mono (Y.iCycles i), h]
  simp [← cancel_epi (Y.homologyπ i), this]

theorem exists_test (be : Betti u Y r) (un : IsUnit (φ u)) (i) : ∃ ℓ : End Y →ₗ[A] (Fin (r i) → A) →ₗ[A] Fin (r i) → A, ∀ a b : Y ⟶ Y, ℓ a = ℓ b → hm φ i a = hm φ i b := by
  obtain ⟨k, E, e, m⟩ := PerfectComplexOperators.exists_finite be {i}
  obtain ⟨s, t, m⟩ := m i (by simp)
  refine ⟨ModuleCat.homLinearEquiv.toLinearMap ∘ₗ Linear.leftComp A _ t ∘ₗ Linear.rightComp A _ s ∘ₗ (⟨⟨fun b => b.f i, fun _ _ => rfl⟩, fun _ _ => rfl⟩ : End Y →ₗ[A] _),
    fun a b eq => LinearMap.ext fun h => ?_⟩
  have : t ≫ a.f i ≫ s = t ≫ b.f i ≫ s := ModuleCat.hom_ext eq
  have : (E ≫ a ≫ E).f i = (E ≫ b ≫ E).f i := by simp [m, reassoc_of% this]
  have : hm φ i (E ≫ a ≫ E) = hm φ i (E ≫ b ≫ E) := congrArg ModuleCat.Hom.hom (homology_congr (Y := (tens φ).cx.obj Y) (congrArg (tens φ).F.map this))
  have e : Htpy E (u ^ k • 𝟙 Y) := Mod.htpy_iff.2 (by simpa using e)
  have e (h) : hm φ i E h = φ (u ^ k) • h := LinearMap.congr_fun ((homologyMapAt_eq_of_homotopic φ i e).trans (hr_algebraMap₂ φ i (u ^ k))) h
  simpa only [homologyMapAt_comp, e, map_smul, map_pow, (un.pow k).smul_left_cancel] using LinearMap.congr_fun this h

theorem exists_comb (be : Betti u Y r) (un : IsUnit (φ u)) {T : Ω → End Y} {𝔐 : Set Ω} {z : End Y} (wk : ∀ n : ℕ, PerfectComplexOperators.InWeakClosure₂ A (T '' 𝔐) (z ^ n)) (Q : C[X]) (Δ : Finset ℤ) :
    ∃ e : Ω →₀ C, (∀ a ∈ e.support, a ∈ 𝔐) ∧ ∀ i ∈ Δ, ∑ a ∈ e.support, e a • hr φ i Y (T a) = aeval (hr φ i Y z) Q := by
  choose ℓ h using exists_test be un
  let M := Submodule.span C ((fun a (i : Δ) => hr φ i Y (T a)) '' 𝔐)
  have sp (b) (m : b ∈ Submodule.span A (T '' 𝔐)) : (fun i : Δ => hr φ i Y b) ∈ M := by
    induction m using Submodule.span_induction with
    | mem _ m => obtain ⟨a, m, rfl⟩ := m; exact Submodule.subset_span ⟨a, m, rfl⟩
    | zero => simp only [map_zero]; exact M.zero_mem
    | add _ _ _ _ a b => simp only [map_add]; exact M.add_mem a b
    | smul c _ _ a => simp only [Algebra.smul_def, map_mul, hr_algebraMap₂]; exact M.smul_mem (φ c) a
  have pw (n : ℕ) : (fun i : Δ => hr φ i Y (z ^ n)) ∈ M := by
    obtain ⟨b, m, e⟩ := wk n (LinearMap.pi fun i : Δ => ℓ i)
    convert sp b m using 1
    exact funext fun i => (h i _ _ (congrFun e i)).symm
  obtain ⟨e, s, k⟩ := (Finsupp.mem_span_image_iff_linearCombination C).1 (M.sum_mem (t := .range (Q.natDegree + 1)) fun n _ => M.smul_mem (Q.coeff n) (pw n))
  exact ⟨e, s, fun i m => by simpa [Finsupp.linearCombination_apply, Finsupp.sum, aeval_eq_sum_range] using congrFun k ⟨i, m⟩⟩

theorem act_apply (Z : Ex.OrdinaryComplexParts C Ω) (e x) : (homologyMap (Z.act e) i).hom x = ∑ a ∈ e.support, e a • (homologyMap (Z.op a) i).hom x := by
  have (T : Ω → End Z.X) : hAlg i Z.X (∑ a ∈ e.support, e a • T a) x = ∑ a ∈ e.support, e a • hAlg i Z.X (T a) x := by simp
  exact this Z.op

structure Single (X : Ex.OrdinaryComplexParts C Ω) (𝔐 : Set Ω) (θ : Ω → C) (j : ℤ) (J : Ideal C) : Prop where
  off : ∀ i ≠ j, ∃ z, Ex.Unital 𝔐 θ z ∧ homologyMap (X.act z) i = 0
  top : ∃ (z : _) (c : X.X.homology j), Ex.Unital 𝔐 θ z ∧ (∀ r : C, r • c = 0 ↔ r ∈ J) ∧ (∀ x, ∃ r : C, (homologyMap (X.act z) j).hom x = r • c) ∧
    ∀ T ∈ 𝔐, (homologyMap (X.act z) j).hom ((homologyMap (X.op T) j).hom c) = θ T • c

variable [ArtinSoluble.CA.IsCNL B] {f : A →+* B} {g : B →+* C}

def Thin (f : A →+* B) (z : End Y) (j : ℤ) (g : B →+* C) : Prop := ∀ m : Summand f z, ∀ i ≠ j, ((tens g).cx.obj m.P).ExactAt i

theorem exists_off {z : End Y} {I t} (df : Defines f (maximalIdeal B) z j I t) (be : Betti u Y r) (un : IsUnit (g (f u))) (th : Thin f z j g) (ne : i ≠ j) :
    ∃ V : B[X], V.Monic ∧ ∀ q, Mod.Drazin V q → ∀ h, aeval (hm (g.comp f) i z) ((q * X).map g) h = 0 := by
  obtain ⟨m, -⟩ := ArtinAllFields.OperatorCalculus.exists_summand (df _ (residue B) ⟨1, (pow_one _).trans (Ideal.map_quotient_self _)⟩).1.riesz
  obtain ⟨V, mo, k⟩ := Sh.OperatorProjectors.exists_monic i (be.coeff (hat f)) ((hat f).cx.map z)
  obtain ⟨E, e⟩ : Sh.OperatorProjectors.Eqv (fun _ : Unit => hm g i ((hat f).cx.map z)) fun _ => hm (g.comp f) i z :=
    (eqv_compl g i (be.coeff (tens f)) un fun _ => (tens f).cx.map z).symm.trans (eqv_nat i (Tot.tens_comp f g).some fun _ => z)
  refine ⟨V, mo, fun q d => E.surjective.forall.2 fun h => (aeval_map E.toLinearMap (e ()) _ h).symm.trans ?_⟩
  exact (congrArg E (drazin_kill g m (k g un) d h ((ModuleCat.subsingleton_of_isZero (th m i ne).isZero_homology).elim _ _))).trans E.map_zero

theorem single [IsLocalRing C] {z : End Y} {I t} (df : Defines f (maximalIdeal B) z j I t) (be : Betti u Y r) (un : IsUnit (g (f u))) (th : Thin f z j g)
    (le : I.map g ≤ maximalIdeal C) {T : Ω → End Y} {𝔐 : Set Ω} (wk : ∀ n : ℕ, PerfectComplexOperators.InWeakClosure₂ A (T '' 𝔐) (z ^ n)) {Z : ArtinAllFields.OperatorCalculus.Cx C} {U : Ω → (Z ⟶ Z)}
    (eqv : ∀ i, Sh.OperatorProjectors.Eqv (fun a => hm (g.comp f) i (T a)) fun a => (homologyMap (U a) i).hom) : Single ⟨Z, U⟩ 𝔐 (fun a => g (t (T a))) j (I.map g) := by
  choose E hE using eqv
  obtain ⟨v, V, hv, mo, cut⟩ := exists_cut (fun a : Y ⟶ Y => a) z df be
  have key (i) (ne : i ≠ j) : ∃ e, homologyMap (Ex.OrdinaryComplexParts.act ⟨Z, U⟩ e) i = 0 ∧ ∃ c : Z.homology j, Ex.Unital 𝔐 (fun a => g (t (T a))) e ∧ (∀ r : C, r • c = 0 ↔ r ∈ I.map g) ∧
      (∀ x, ∃ r : C, (homologyMap (Ex.OrdinaryComplexParts.act ⟨Z, U⟩ e) j).hom x = r • c) ∧
      ∀ a ∈ 𝔐, (homologyMap (Ex.OrdinaryComplexParts.act ⟨Z, U⟩ e) j).hom ((homologyMap (U a) j).hom c) = g (t (T a)) • c := by
    obtain ⟨V', mo', off⟩ := exists_off df be un th ne
    obtain ⟨q, d⟩ := Mod.drazin_of_monic (mo.mul mo')
    have dv {P} (dv : P ∣ V * V') : Mod.Drazin P q := ⟨dv.trans d.1, fun y => (d.2 y).of_isCoprime_of_dvd_left dv⟩
    obtain ⟨c, ct⟩ := cut q (dv (dvd_mul_right ..)) C g un
    replace off := off q (dv (dvd_mul_left ..))
    generalize q * X = Q at ct off
    obtain ⟨e, s, k⟩ := exists_comb (φ := g.comp f) be un wk (Q.map g) {i, j}
    replace k (n) (m : n ∈ ({i, j} : Finset ℤ)) (h) : aeval (hm (g.comp f) n z) (Q.map g) h = ∑ a ∈ e.support, e a • hm (g.comp f) n (T a) h :=
      (LinearMap.congr_fun (k n m) h).symm.trans (LinearMap.sum_apply ..)
    have ac (n) (m : n ∈ ({i, j} : Finset ℤ)) (h) : (homologyMap (Ex.OrdinaryComplexParts.act ⟨Z, U⟩ e) n).hom (E n h) = E n (aeval (hm (g.comp f) n z) (Q.map g) h) := by
      simp only [k n m, map_sum, map_smul, hE]; exact act_apply ⟨Z, U⟩ ..
    have val (a) : aeval (hm (g.comp f) j z) (Q.map g) (hm (g.comp f) j (T a) c) = g (t (T a)) • c := by
      have := fun b => ct.val (.ι B b)
      simp only [act_ι, hv] at this
      exact this _
    refine ⟨e, ModuleCat.hom_ext (LinearMap.ext ((E i).surjective.forall.2 fun h => (ac i (by simp) h).trans (by rw [off]; exact map_zero _))), E j c, ⟨s, ?_⟩, fun r => ?_,
      (E j).surjective.forall.2 fun h => (ct.span h).imp fun r e => by rw [ac j (by simp), e, map_smul], fun a _ => by rw [← hE, ac j (by simp), val, map_smul]⟩
    · obtain ⟨ζ, a, b⟩ := ct.eigen
      have := congrArg (aeval (hm (g.comp f) j z) (Q.map g)) (k j (by simp) c)
      simp only [ct.fix ζ c a b, map_sum, map_smul, val, smul_smul, ← Finset.sum_smul] at this
      exact isUnit_of_mem_nonunits_one_sub_self _ (le ((ct.ann _).1 (by rw [sub_smul, one_smul, sub_eq_zero]; exact this)))
    · rw [← map_smul, LinearEquiv.map_eq_zero_iff, ct.ann]
  exact ⟨fun i ne => (key i ne).imp fun _ ⟨a, _, b, _⟩ => ⟨b, a⟩, (key (j + 1) (by omega)).imp fun _ h => h.2⟩

theorem ends_face {p N m m' : ℕ} [Fact p.Prime] {E : ArtinSoluble.ImagQuad p} {F : Fld E} (D : Sh.Num F) {S : F.Lev} {R : ℕ → Type} [∀ j, CommRing (R j)] [∀ j, Algebra ℤ_[p] (R j)]
    [IsLocalRing A] [IsNoetherianRing A] [IsLocalRing C] [NeZero m] [NeZero m'] (hN : m + m' = N) {y : Datum N (StageRingProduct R) S} {x : StageRingProduct R →+* A} (ok : y.Ok) (full : S.Full)
    (l : Pat.IsLim Pat.StageUltrafilter₃ x) (nb : y.Numbered) (φ : A →+* C) (un : IsUnit (φ (p * x y.disc)))
    (con : ∀ J, S.Contributes (y.torChr (((residue C).comp φ).comp x)) J → ∃ b, J = faceFam S _ m b) (b : Bool) :
    ∃ u r, IsUnit (φ u) ∧ Betti u (D.patchedFlagComplex x (D.supp (S.ends (endsAt m b) N)) y) r ∧ ∀ i,
      Sh.OperatorProjectors.Eqv (fun T => hm φ i (D.patchedOperatorEnd x (D.supp (S.ends (endsAt m b) N)) T y)) fun T => (homologyMap (D.patchedOperatorEnd (φ.comp x) (D.faces m m' S {b}) T y) i).hom := by
  subst hN
  obtain ⟨u, ne, h⟩ := Sh.exists_edge ok full l nb ((residue C).comp φ) (un.map (residue C)).ne_zero con
  have un := (residue_ne_zero_iff_isUnit _).1 ne
  have ak := D.akin (u := u) ok full l (D.supp_isSupp (S.ends (endsAt m b) (m + m'))) (D.faces_isSupp (n := m) (n' := m') {b}) fun k I f c => by
    obtain ⟨c, e⟩ := h.idle _ (D.isFamily_fam f k) c
    rw [D.mem_faces f e, D.mem_supp_iff f k (CyclicPatchedModules.isSupport_ends _), e]; exact D.faceFam_mem b c
  obtain ⟨r, be⟩ := (h.face D b).2.2.1
  refine ⟨u, r, un, ak.1 _ be, fun i => (ak.2 φ i un).trans ?_⟩
  have {V} (U : D.Ops (m + m') S R → (V ⟶ V)) : Sh.OperatorProjectors.Eqv (fun T => hm φ i ((patchingFunctor x).map (U T))) fun T => (homologyMap ((patchingFunctor (φ.comp x)).map (U T)) i).hom :=
    eqv_nat i (nonempty_patF_comp_tens_iso x φ).some U
  unfold Sh.Num.patchedOperatorEnd Sh.Num.patchedFlagComplex
  exact this _

end ArtinAllFields.EF.RankInduction₂.Purity₃.ArcLemmas.ArcSiteLemmas
