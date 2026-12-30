import Gln.ArtinConjecture.AllFields.EveryField.Analysis.Riesz.Fitting
import Gln.ArtinConjecture.AllFields.EveryField.Analysis.Riesz.Resolvent
import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.TotalComplex
noncomputable section
namespace ArtinAllFields.EF.An.RieszTheory
open CategoryTheory HomologicalComplex Sh Function
open ArtinAllFields.OperatorCalculus (Htpy RankAt tens piMap)
variable {B A Q : Type} [CommRing B] [CommRing A] [CommRing Q]

abbrev hm {Y Y' : ArtinAllFields.OperatorCalculus.Cx Q} (f : Y ⟶ Y') (d : ℤ) : Y.homology d →ₗ[Q] Y'.homology d := (homologyMap f d).hom

theorem homologyMap_smul₅ {Y Y' : ArtinAllFields.OperatorCalculus.Cx Q} (a : Q) (f : Y ⟶ Y') (d : ℤ) : homologyMap (a • f) d = a • homologyMap f d := ShortComplex.homologyMap_smul ((shortComplexFunctor _ _ d).map f) a

theorem sc_of {X Y : ModuleCat.{0} Q} {f : X ⟶ Y} {a b} (h : a ≫ f = f ≫ b) : Semiconj f.hom a.hom b.hom := fun v => congr($(h).hom v)

theorem exact_of {S : ShortComplex (ModuleCat.{0} Q)} : S.Exact → Exact S.f.hom S.g.hom := (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact S).1

theorem exists_htpy {Y : ArtinAllFields.OperatorCalculus.Cx B} {U : Y ⟶ Y} {I r i} (h : ArtinAllFields.OperatorCalculus.RieszCalculus.HasRankModIdealHomotopy I r U i) : ∃ V, Htpy U V ∧ ArtinAllFields.OperatorCalculus.RieszCalculus.HasRankModuloIdeal I r (V.f i) := by
  obtain ⟨_, ⟨a, b, rfl⟩, h⟩ := h
  obtain ⟨H, rfl, rfl⟩ : ∃ H : ∀ j k, Y.X j ⟶ Y.X k, H _ _ = a ∧ H _ _ = b := ⟨update (update 0 i (update 0 (i - 1) a)) (i + 1) (update 0 i b), by simp, by simp⟩
  refine ⟨U + Homotopy.nullHomotopicMap' fun j k _ => -H j k, ⟨(Homotopy.ofEq (add_zero U).symm).trans ((Homotopy.refl U).add (Homotopy.nullHomotopy' _).symm)⟩, h.of_eq ?_⟩
  rw [add_f_apply, Homotopy.nullHomotopicMap'_f (k₂ := i - 1) (k₀ := i + 1) (by simp) (by simp), Preadditive.neg_comp, Preadditive.comp_neg]; abel

theorem isUnit_pi {I : Type} {B M : I → Type} [∀ i, CommRing (B i)] [∀ i, AddCommGroup (M i)] [∀ i, Module (B i) (M i)] {q : ∀ i, B i} (h : ∀ i, IsNilpotent (q i))
    (e : Module.End (∀ i, B i) (∀ i, M i)) : IsUnit (1 - q • e) := by
  classical
  choose n z using h
  have o (i v) : (1 - (q • e) ^ n i) v i = v i := by simp [smul_pow, z]
  have loc (e : Module.End (∀ i, B i) (∀ i, M i)) {v w : ∀ i, M i} {i} (h : v i = w i) : e v i = e w i := by
    have : (Pi.single i 1 : ∀ i, B i) • v = (Pi.single i 1 : ∀ i, B i) • w := funext fun j => by obtain rfl | ne := eq_or_ne j i <;> simp [*]
    simpa using congr(e $this i)
  refine (Module.End.isUnit_iff _).2 ⟨fun v w h => funext fun i => ?_, fun v => ⟨fun i => (∑ k ∈ .range (n i), (q • e) ^ k) v i, funext fun i => ?_⟩⟩
  · rw [← o i v, ← o i w, ← geom_sum_mul_neg, Module.End.mul_apply, h]; rfl
  · rw [← o i v, ← mul_neg_geom_sum]; exact loc _ rfl

variable [IsArtinianRing Q]

theorem fit_hm_of_fit {Y : ArtinAllFields.OperatorCalculus.Cx Q} {V : Y ⟶ Y} {d : ℤ} (a : Fit (V.f (d - 1)).hom) (b : Fit (V.f d).hom) (c : Fit (V.f (d + 1)).hom) : Fit (hm V d) :=
  .coker (exact_of ((ShortComplex.mk _ _ (Y.toCycles_comp_homologyπ (d - 1) d)).exact_of_g_is_cokernel (Y.homologyIsCokernel _ _ (by simp))))
    (sc_of (by simp [← cancel_mono (Y.iCycles d)])) (sc_of (homologyπ_naturality V d).symm) ((ModuleCat.epi_iff_surjective (Y.homologyπ d)).1 inferInstance) a <|
  .ker (exact_of ((ShortComplex.mk _ _ (Y.iCycles_d d (d + 1))).exact_of_f_is_kernel (Y.cyclesIsKernel _ _ (by simp))))
    (sc_of (cyclesMap_i V d)) (sc_of (V.comm _ _)) ((ModuleCat.mono_iff_injective (Y.iCycles d)).1 inferInstance) b c

variable [IsLocalRing A] [IsNoetherianRing A] [IsLocalRing Q] (f : A →+* Q)

section
variable {x : B →+* A} {q c : B} (nu : ¬ IsUnit (x q)) (un : IsUnit (f (x c)))
include nu un

open PowerSeries in
theorem fit_baseChange_sub_smul [Algebra B Q] (hx : algebraMap B Q = f.comp x) {M : Type} [AddCommGroup M] [Module B M] {r} (s : M →ₗ[B] Fin r → B) (t : _ →ₗ[B] M) {e : Module.End B M}
    (jac : IsUnit (1 - q • e)) : Fit ((c • 1 - q • (t ∘ₗ s + c • e)).baseChange Q) := by
  obtain ⟨n, h, d⟩ := exists_res (E := Module.End B M) (Submodule.fg_range (LinearMap.llcomp B _ _ _ t ∘ₗ LinearMap.lcomp B (Fin r → B) s)) (k := t ∘ₗ s) ⟨.id, rfl⟩
    (by rintro e _ ⟨a, rfl⟩; exact ⟨s ∘ₗ e ∘ₗ t ∘ₗ a, rfl⟩) c q jac
  obtain ⟨G, g⟩ := jac.exists_left_inv
  have eq : c • LinearMap.id = G ∘ₗ (c • 1 - q • (t ∘ₗ s + c • e)) + (q • G ∘ₗ t) ∘ₗ s := LinearMap.ext fun v => by
    have := congr($g v)
    simp at this ⊢
    linear_combination (norm := module) c • this.symm
  generalize t ∘ₗ s + c • e = U at *
  have cm : Commute (c • 1 - q • U) U := ((Commute.one_left U).smul_left c).sub_left ((Commute.refl U).smul_left q)
  generalize c • 1 - q • U = V at *
  obtain ⟨ρ, hρ⟩ : ∃ ρ : Module.End B M →+* Module.End Q (TensorProduct B Q M), ∀ e, ρ e = e.baseChange Q := ⟨(Module.End.baseChangeHom B Q M).toRingHom, fun _ => rfl⟩
  obtain ⟨m, dv⟩ := dvd_X_pow f (c := x c ^ n) nu (by rw [map_pow]; exact un.pow n) (h.map x)
  replace d := (d.map (algebraMap B Q) ρ fun b => by rw [hρ]; ext; simp).trans (d' := PowerSeries.X ^ m) (by simpa [hx, PowerSeries.map_comp] using dv)
  rw [RingHom.map_sub, map_mul, map_C, map_C, map_X] at d
  obtain ⟨a, l, r⟩ := d.pow (cm.map ρ)
  rw [hρ] at l r
  refine .of_pow l r ((Submodule.fg_range ((q • G ∘ₗ t).baseChange Q)).of_le fun v (z : _ = _) => (Submodule.smul_mem_iff_of_isUnit _ un).1 ⟨s.baseChange Q v, ?_⟩)
  have := congr($(eq).baseChange Q v)
  rw [← f.comp_apply, ← hx]
  simpa [LinearMap.baseChange_comp, z] using this.symm

theorem fit_hm_tens_of_rankAt {Y : ArtinAllFields.OperatorCalculus.Cx B} (jac : ∀ i (e : Module.End B (Y.X i)), IsUnit (1 - q • e)) {U : Y ⟶ Y} (h : ∀ i, ∃ r, RankAt (Ideal.Quotient.mk (.span {c})) U i r) (d) :
    Fit (f (x c) • 1 - f (x q) • hm ((tens (f.comp x)).cx.map U) d ^ 3) := by
  choose r h using h
  have md (i) : ArtinAllFields.OperatorCalculus.RieszCalculus.HasRankModIdealHomotopy (.span {c}) (r i) U i := by
    obtain ⟨a, u, m⟩ := ArtinAllFields.OperatorCalculus.RieszCalculus.rankAt_iff.1 (h i)
    obtain ⟨b, e⟩ := Ideal.Quotient.mk_surjective.exists.1 u.exists_left_inv
    rw [Ideal.mk_ker] at m
    exact ((m.smul b).add (r' := 0) (g := (1 - b * a) • U) (.hasRankModIdealHomotopy_of_rankModIdeal (.of_mem (Submodule.smul_mem_smul (Ideal.Quotient.eq.1 e.symm) trivial)))).of_eq (by module)
  choose V ht sm using fun i => exists_htpy (md i)
  have key {W : Y ⟶ Y} {i r} (h : ArtinAllFields.OperatorCalculus.RieszCalculus.HasRankModuloIdeal (.span {c}) r (W.f i)) : Fit (((tens (f.comp x)).cx.map (c • 𝟙 _ - q • W)).f i).hom := by
    obtain ⟨s, t, m⟩ := h
    rw [Submodule.ideal_span_singleton_smul] at m
    obtain ⟨e, -, m⟩ := m
    let _ := (f.comp x).toAlgebra
    have := fit_baseChange_sub_smul f nu un rfl s.hom t.hom (jac i e.hom)
    rwa [show t.hom ∘ₗ s.hom + c • e.hom = (W.f i).hom from congr($(add_eq_of_eq_sub' m).hom)] at this
  have := fit_hm_of_fit (key (W := V (d - 1) ≫ V d ≫ V (d + 1)) ((sm (d - 1)).post _)) (key (((sm d).post _).pre _)) (key (((sm (d + 1)).pre _).pre _))
  generalize tens (f.comp x) = C at this ⊢
  have e (i) : homologyMap (C.cx.map (V i)) d = homologyMap (C.cx.map U) d := ((C.F.mapHomotopy (ht i).some).homologyMap_eq d).symm
  simp only [hm, Functor.map_sub, C.coeffComplex_map_smul, Functor.map_comp, CategoryTheory.Functor.map_id, homologyMap_sub, homologyMap_smul₅, homologyMap_comp, homologyMap_id, e] at this
  exact this
end

theorem fit_hm_patF_of_rankAt {p : ℕ} {R : ℕ → Type} [∀ j, CommRing (R j)] (nl : ∀ j, IsNilpotent (p : R j)) {x : StageRingProduct R →+* A} (ae : FactorsThroughGerm x) (nu : ¬ IsUnit (p : A)) (un : IsUnit (p : Q))
    {c : StageRingProduct R} {b : ℕ} (dv : c ∣ p ^ b) {Y : ∀ i : StageIndex₂, ArtinAllFields.OperatorCalculus.Cx (R i.1)} (U : Y ⟶ Y)
    {r : ℤ → ℕ} (h : ∀ᶠ i : StageIndex₂ in StageUltrafilter₃, ∀ t, RankAt (Ideal.Quotient.mk (.span {(p : R i.1) ^ b})) (U i) t (r t)) (d) :
    Fit (f (x c) • 1 - (p : Q) • hm ((patchingFunctor (f.comp x)).map U) d ^ 3) := by
  obtain ⟨u, o, k⟩ := ae.exists_ind h
  have e := patF_map_smul (f.comp x) u U
  rw [f.comp_apply, o, f.map_one, one_smul] at e
  have jac (t) : ∀ e : Module.End (StageRingProduct R) ((ArtinAllFields.OperatorCalculus.pi Y).X t), IsUnit (1 - (p : StageRingProduct R) • e) := isUnit_pi (B := fun i : StageIndex₂ => R i.1) (M := fun i => (Y i).X t) (q := (p : StageRingProduct R)) fun i => nl i.1
  have key (W : Y ⟶ Y) (h : ∀ t, RankAt (Ideal.Quotient.mk (.span {c})) (piMap W) t (r t)) : Fit (f (x c) • 1 - (p : Q) • hm ((patchingFunctor (f.comp x)).map W) d ^ 3) := by
    have := fit_hm_tens_of_rankAt f (x := x) (q := (p : StageRingProduct R)) (c := c) (by rwa [map_natCast]) (isUnit_of_dvd_unit (map_dvd (f.comp x) dv) (by rw [map_pow, map_natCast]; exact un.pow b)) jac (⟨_, h ·⟩) d
    rw [map_natCast x, map_natCast f] at this
    have tr (P : ∀ Z : ArtinAllFields.OperatorCalculus.Cx Q, (Z ⟶ Z) → Prop) : P _ ((tens (f.comp x)).cx.map (piMap W)) → P _ ((patchingFunctor (f.comp x)).map W) := id
    exact tr (fun _ W => Fit (f (x c) • 1 - (p : Q) • hm W d ^ 3)) this
  rw [← e]
  refine key _ fun t => ?_
  refine ArtinAllFields.OperatorCalculus.rankAt_piMap (u := 1) (by simp) (Submodule.fg_span_singleton c) Ideal.mk_ker.ge fun i _ => ?_
  obtain z | k := k i
  · rw [z, zero_smul]; exact ArtinAllFields.OperatorCalculus.RieszCalculus.HasRankModIdealHomotopy.rankAt (.hasRankModIdealHomotopy_of_rankModIdeal .zero)
  have le : Ideal.span {(p : R i.1) ^ b} ≤ (Ideal.span {c}).map (Pi.evalRingHom _ i) :=
    (Ideal.span_singleton_le_iff_mem _).2 (Ideal.mem_map_of_mem (Pi.evalRingHom _ i) (Ideal.mem_span_singleton.2 dv))
  exact ((k t).smul _).of_ker (fun a z => congrArg (Ideal.Quotient.factor le) z) fun _ u => u.map (Ideal.Quotient.factor le)

end ArtinAllFields.EF.An.RieszTheory
