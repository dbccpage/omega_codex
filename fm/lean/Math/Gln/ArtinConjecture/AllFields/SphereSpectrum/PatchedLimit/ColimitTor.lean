import Gln.ArtinConjecture.AllFields.SphereSpectrum.PatchedLimit.ComplexColimit
import Gln.ArtinConjecture.AllFields.SphereSpectrum.PatchedLimit.FlatCoefficients
import Gln.ArtinConjecture.AllFields.Lifts.WordSequenceDefs
import Gln.ArtinConjecture.AllFields.RigidSpaces.Summand
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace ArtinAllFields.SphereSpectrum.Lim.ComplexColimit
open CategoryTheory ArtinSoluble Iwasawa IsLocalRing Ch TensorProduct
open ArtinAllFields.SphereSpectrum.Pat (DGModule LinearComplexDiagram cycles)
variable {R S : Type} [CommRing R] [CommRing S] {P : OperatorCalculus.Cx R} [∀ n, Module.Free R (P.X n)] {a : ℕ} {I : Ideal R}

variable (P a I) in
structure Resolves : Prop where
  above : ∀ n > -(a : ℤ), Subsingleton (P.X n)
  exact : ∀ n ≠ -(a : ℤ), P.ExactAt n
  top : ∀ n n' : ℤ, n = -a - 1 → n' = -a → ∃ ε : P.X n' →ₗ[R] R ⧸ I, Function.Surjective ε ∧ Function.Exact (P.d n n').hom ε

theorem exists_res (K : ChainComplex (ModuleCat.{0} S) ℕ) {Z} (ε : K.X 0 ⟶ Z) (su : Function.Surjective ε) (e : Function.Exact (K.d 1 0) ε)
    (h : ∀ n, K.ExactAt (n + 1)) : ∃ π : K ⟶ (ChainComplex.single₀ _).obj Z, QuasiIso π := by
  have w : K.d 1 0 ≫ ε = 0 := by ext x; exact e.apply_apply_eq_zero x
  refine ⟨(ChainComplex.toSingle₀Equiv _ _).symm ⟨ε, w⟩, ⟨fun n => ?_⟩⟩
  cases n
  · rw [ChainComplex.quasiIsoAt₀_iff, ShortComplex.quasiIso_iff_of_zeros' _ (K.shape 0 0 (by simp)) rfl rfl,
      ShortComplex.ShortExact.moduleCat_exact_iff_function_exact, ModuleCat.epi_iff_surjective]
    rw [← ChainComplex.toSingle₀Equiv_symm_apply_f_zero ε w] at e su
    exact ⟨e, su⟩
  · exact (quasiIsoAt_iff_exactAt' _ _ (ChainComplex.exactAt_succ_single_obj ..)).2 (h _)

theorem cls_map {K : ChainComplex (ModuleCat.{0} S) ℕ} {M M'} (μ : M ⟶ M') (s : S) {i z z'} {h : (tn M K).homology i} (c : GammaSpaceModel.Cell.Cls _ z h)
    (e : z' = (s • μ.hom).rTensor (K.X i) z) :
    GammaSpaceModel.Cell.Cls (tn M' K) z' (HomologicalComplex.homologyMap ((NatTrans.mapHomologicalComplex ((MonoidalCategory.tensoringLeft _).map μ) _).app K) i (s • h)) := by
  obtain ⟨w, rfl, rfl⟩ := c
  rw [e, LinearMap.rTensor_smul, LinearMap.smul_apply, ← map_smul]
  exact GammaSpaceModel.Cell.Cls.map ((NatTrans.mapHomologicalComplex ((MonoidalCategory.tensoringLeft _).map μ) _).app K) ⟨s • w, map_smul _ s w, map_smul _ s w⟩

theorem Resolves.tor (h : Resolves P a I) {g : R →+* S} (fl : g.Flat) (i : ℕ) :
    ∃ e : ∀ M, Tr.tor M (I.map g) i ≅ (tn M (cut ((OperatorCalculus.tens g).cx.obj P) a)).homology i, ∀ {M M'} (μ : M ⟶ M'), ((Tor _ i).map μ).app (.of S (S ⧸ I.map g)) =
      (e M).hom ≫ HomologicalComplex.homologyMap ((NatTrans.mapHomologicalComplex ((MonoidalCategory.tensoringLeft _).map μ) _).app _) i ≫ (e M').inv := by
  let _ := g.toAlgebra
  obtain ⟨ε, su, e⟩ := h.top (-a - (1 : ℕ)) (-a - (0 : ℕ)) rfl (sub_zero _)
  let q := (Algebra.TensorProduct.quotIdealMapEquivTensorQuot S I).symm.toLinearEquiv
  obtain ⟨π, hπ⟩ := exists_res (cut ((OperatorCalculus.tens g).cx.obj P) a) (Z := .of S (S ⧸ I.map g)) (ModuleCat.ofHom (q.toLinearMap ∘ₗ ε.baseChange S))
    (q.surjective.comp (ε.lTensor_surjective S su)) ((lTensor_exact S e su).comp_injective _ q.injective q.map_zero) fun n =>
      (HomologicalComplex.exactAt_iff' _ (n + 2) _ n (by simp) (by simp)).2
        ((((OperatorCalculus.tens g).cx.obj P).exactAt_iff' (-a - (n + 2 : ℕ)) (-a - (n + 1 : ℕ)) (-a - n) (by simp; omega) (by simp; omega)).1
          (OperatorCalculus.OperatorSummand.exactAt_tens fl (h.exact _ (by omega))))
  let K : ProjectiveResolution (ModuleCat.of S (S ⧸ I.map g)) :=
    { complex := _, π := π, projective n := ModuleCat.projective_of_free (exists_basis g (Module.Free.chooseBasis R (P.X (-a - n)))).choose }
  exact ⟨fun M => K.isoLeftDerivedObj ((MonoidalCategory.tensoringLeft _).obj M) i, fun μ => K.leftDerived_app_eq _ i⟩

variable {p n j k : ℕ} [Fact p.Prime] {α κ κ' Γ A : Type} [Field κ] [CharP κ p] [PerfectRing κ p] [CommGroup Γ] [TopologicalSpace Γ] [IsFiniteZpModule p Γ]

local instance pComplete_witt : PComplete p (WittVector p κ) := by
  first | exact ⟨WittVector.isAdicCompleteIdealSpanP⟩ | constructor

theorem flat_of_injective_discreteValuationRing [IsDomain R] [IsDiscreteValuationRing R] [IsDomain S] {f : R →+* S} (h : Function.Injective f) : f.Flat := by
  let _ := f.toAlgebra
  have := (faithfulSMul_iff_algebraMap_injective R S).2 h
  exact inferInstanceAs (Module.Flat R S)

theorem flat_stalk [Field κ'] [CharP κ' p] [PerfectRing κ' p] (ι : κ →+* κ') : (mapCoeff Γ (WittVector.map (p := p) ι)).Flat := by
  have : IsLocalHom (WittVector.map (p := p) ι) := ⟨fun a h => WittVector.isUnit_of_coeff_zero_ne_zero a (by simpa using (h.map WittVector.constantCoeff).ne_zero)⟩
  exact flat_mapCoeff (WittVector.irreducible p).1 (flat_of_injective_discreteValuationRing (WittVector.map_injective ι ι.injective))

theorem isTrunc_map [NeZero j] {σ : κ →+* κ} (h : Function.Bijective σ) : Tr.IsTrunc ((TruncatedWittQuotient.mk p j κ).comp (WittVector.map σ)) p j := by
  let e := RingEquiv.ofBijective (WittVector.map (p := p) σ) ⟨WittVector.map_injective σ h.1, WittVector.map_surjective σ h.2⟩
  refine ⟨WittVector.irreducible p, NeZero.pos j, Ideal.Quotient.mk_surjective.comp e.surjective, Ideal.ext fun x => (Ideal.Quotient.eq_zero_iff_dvd _ (e x)).trans ?_⟩
  rw [Ideal.mem_span_singleton, ← map_dvd_iff e (b := x), map_pow, map_natCast]

theorem isLayers [∀ n, Module.Finite R (P.X n)] (res : Resolves P a I) {g : R →+* GaloisLifts.Stalk p κ Γ} (fl : g.Flat) [CommRing A] [Algebra (ZMod (p ^ j)) A]
    {φ : WittVector p κ →+* A} (hφ : Tr.IsTrunc φ p j) {β : κˣ →* A} (hβ : ∀ b, β (b ^ p ^ (n - k)) = φ (Tr.teich p κ b))
    {G : Grid Γ ((ℕ × ℕ) × SingleObj (GammaSpaceModel.Lat α (p ^ k)))} {ν : GammaSpaceModel.Lat α (p ^ n) →* Γ} {Λ} (F : G.Fills ν Λ) {f : R →+* Iwasawa A Γ} {E : LinearComplexDiagram A _}
    (T : Tens G (.id _) ((OperatorCalculus.tens f).cx.obj P) E) (hf : ∀ x, f x = mapCoeff Γ φ (g x)) (X : GammaSpaceModel.Ladders α p κ n)
    (H : ∀ E', Pat.IsColim ((E.cx (p ^ j) β).comap byLev) E' → Pat.HasHomology X k E') : GaloisLifts.IsLayers X j k ν Λ (I.map g) := by
  choose M hM using fun c => GammaSpaceModel.Lim.exists_isFunctions φ (Λ c)
  choose e m using fun c => Tr.IwasawaLayers.exists_model (hM c)
  choose u hu using fun c c' (h : c ≤ c') => exists_incl (m c) (m c') (F.anti h)
  choose r hr bal using fun c l => exists_infl (m c) G (pt _ l c) (F.kills l c)
  have mp {l l' c c'} (h : l ≤ l') (h' : c ≤ c') (t x) : G.map (arr h h' (GammaSpaceModel.Lat.norm α _ _ t)) (G.q _ x) = G.q _ (ν t * x) := by
    rw [← mul_one (G.q _ x), G.map_mul, F.one, ← map_mul, mul_comm]
  obtain ⟨E', C, π, cmp, nat⟩ := exists_cmp T (p ^ j) β g res.above r (fun c l x v => by rw [hf, bal])
    (fun c l l' h v => (m c).inj (funext fun x => by rw [hr, hr]; exact congrArg v (by simpa only [map_one, one_mul] using mp h le_rfl 1 x)))
    (fun c x => by
      obtain ⟨U, hL, hU⟩ := ((m c).range _).1 ⟨x, rfl⟩
      obtain ⟨l, hl⟩ := F.ker c U hL
      have : (e c x).FactorsThrough (G.q (pt _ l c)) := fun s t h => by
        rw [← hU (s / t) (hl _ (by rw [map_div]; exact div_eq_one.2 h)) t, div_mul_cancel]
      exact ⟨l, _, (m c).inj (funext fun t => (hr ..).trans (this.extend_apply 0 t))⟩)
    fun c l => let ⟨l', w, h⟩ := F.range l c; ⟨l', w.le.1, fun v z => funext fun x =>
      let ⟨t, ht⟩ := h x; (congrArg v ht).trans ((hr c l v t).symm.trans (by rw [z, map_zero]; rfl))⟩
  choose h su ker hn using H E' C
  refine ⟨{ obj := M, map f := u _ _ f.le, map_id c := by ext x; exact (m c).inj (hu ..)
            map_comp _ _ := by ext x; exact (m _).inj ((hu ..).trans ((hu ..).trans (hu ..)).symm) }, a,
    fun c => GammaSpaceModel.Lim.isFunctions_congr hφ ⟨hφ.1, hφ.2, Ideal.Quotient.mk_surjective, Ideal.mk_ker⟩ (hM c),
    fun f x y k => (m _).inj ((hu _ _ f.le x).symm.trans ((congrArg _ k).trans (hu ..))),
    fun c i lt => subsingleton_of_forall_eq 0 ((su i c).forall.2 fun x => ?_), fun i => ?_⟩
  · rw [show x = 0 from Subtype.ext ((cmp c).low i (by omega) _ x.2.1), map_zero]
  choose q hq using fun c => (cmp c).equiv (E'.isDG _) (h (i + a) c) (su _ c) (ker _ c)
  obtain ⟨τ, hτ⟩ := res.tor fl i
  refine ⟨fun c => (q c).trans (τ (M c)).symm.toLinearEquiv.toAddEquiv, fun {c c'} le t b => (su _ c).forall.2 fun x => ?_⟩
  have N := nat le (GammaSpaceModel.Lat.norm α _ _ t) (b ^ p ^ (n - k)) ((algebraMap _ (GaloisLifts.Stalk p κ Γ) (Tr.teich p κ b) * of _ (ν t)) • (u c c' le).hom)
    (fun l v => (m c').inj (funext fun x => by rw [hr, LinearMap.smul_apply, mul_smul, (m c').alg, (m c').of, hu, hr, hβ, ← mp le_rfl le]; rfl)) i x
  generalize algebraMap _ (GaloisLifts.Stalk p κ Γ) (Tr.teich p κ b) * of _ (ν t) = s at N ⊢
  generalize GammaSpaceModel.Lat.norm α (p ^ k) (p ^ n) t = t, b ^ p ^ (n - k) = b at N ⊢
  obtain ⟨y, hy⟩ : ∃ y : cycles _ (i + a : ℕ), E'.map (i := ((c, .star _), .star _)) (j := ((c', .star _), .star _)) ((homOfLE le, t), b) x.1 = y.1 :=
    ⟨⟨_, (E'.isHom _).deg x.2.1, ((E'.isHom _).comm _).trans ((congrArg _ x.2.2).trans (map_zero _))⟩, rfl⟩
  rw [hn _ c c' le t b x y hy]
  show (τ _).inv (q c' (h _ c' y)) = ((Tor _ i).map (u c c' le)).app (.of _ (_ ⧸ I.map g)) (s • (τ _).inv (q c (h _ c x)))
  rw [hτ, ← map_smul, ModuleCat.comp_apply, ModuleCat.comp_apply]
  erw [(τ (M c)).inv_hom_id_apply]
  refine congrArg (τ _).inv ((hq c' y).unique ?_)
  rw [hy] at N
  exact cls_map (u c c' le) s (hq c x) N

end ArtinAllFields.SphereSpectrum.Lim.ComplexColimit
