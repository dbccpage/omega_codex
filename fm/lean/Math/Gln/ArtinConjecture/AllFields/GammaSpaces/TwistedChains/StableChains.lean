import Gln.ArtinConjecture.AllFields.GammaSpaces.TwistedChains.PermutationModules
import Gln.ArtinConjecture.AllFields.GammaSpaces.TateEquivalence.Defs
import Gln.ArtinConjecture.AllFields.GammaSpaces.StableChains.Basis
import Gln.ArtinConjecture.AllFields.GammaSpaces.StableHomology.ChangeOfRing
open CategoryTheory Limits HomologicalComplex Simplicial Opposite
noncomputable section
namespace ArtinAllFields.GammaSpaceModel.Twist

variable {R R' R'' A : Type} [CommRing R] [CommRing R'] [CommRing R''] [CommGroup A] {r : R →+* R'} {𝒞 𝒟 : Type*} [Category* 𝒞] [Category* 𝒟]

def IsPerm (F : 𝒞 ⥤ ModuleChainComplex R) : Prop := ∀ n, ∃ (G : 𝒞 ⥤ Type) (b : ∀ X, Module.Basis (G.obj X) R ((F.obj X).X n)),
  ∀ {X Y} (f : X ⟶ Y) s, (F.map f).f n (b X s) = b Y (G.map f s)

theorem IsPerm.comp {F : 𝒞 ⥤ ModuleChainComplex R} (h : IsPerm F) (K : 𝒟 ⥤ 𝒞) : IsPerm (K ⋙ F) := fun n =>
  have ⟨G, b, h⟩ := h n
  ⟨K ⋙ G, fun _ => b _, fun _ => h _⟩

variable (A 𝒞) in
abbrev ev : (SingleObj A ⥤ 𝒞) ⥤ 𝒞 where
  obj X := X.obj (.star A)
  map f := f.app _

def actEnd (F : 𝒞 ⥤ ModuleChainComplex R) : A →* End (ev A 𝒞 ⋙ F) where
  toFun a := ⟨fun X => F.map (X.map (X := .star A) (Y := .star A) a),
    fun _ _ f => ((Functor.whiskerRight f F).naturality (X := .star A) (Y := .star A) a).symm⟩
  map_one' := NatTrans.ext (funext fun X => (X ⋙ F).map_id _)
  map_mul' a b := NatTrans.ext (funext fun X => (X ⋙ F).map_comp (X := .star A) (Y := .star A) (Z := .star A) b a)

theorem IsPerm.permAt {F : 𝒞 ⥤ ModuleChainComplex R} (h : IsPerm F) (X : SingleObj A ⥤ 𝒞) : PermAt (actEnd F) X := fun n =>
  have ⟨G, b, h⟩ := h n
  ⟨G.obj (X.obj (.star A)),
    { smul a s := G.map (X.map (X := .star A) (Y := .star A) a) s
      one_smul s := ConcreteCategory.congr_hom ((X ⋙ G).map_id _) s
      mul_smul a b s := ConcreteCategory.congr_hom ((X ⋙ G).map_comp (X := .star A) (Y := .star A) (Z := .star A) b a) s }, b _, fun _ => h _⟩

abbrev cv (χ : A →* R) : (SingleObj A ⥤ ModuleChainComplex R) ⥤ ModuleChainComplex R := pack R _ _ ⋙ (coinv χ).mapHomologicalComplex _

theorem isCo_mkQ (χ : A →* R) (V : SingleObj A ⥤ ModuleCat.{0} R) :
    IsCo (fun (a : A) x => V.map (X := .star A) (Y := .star A) a x) χ (coinvRel χ V).mkQ :=
  ⟨fun a x => (Submodule.Quotient.eq _).2 (Submodule.subset_span ⟨(a, x), rfl⟩), by rw [(Submodule.mkQ_surjective _).range_eq, Submodule.span_univ],
    fun N _ _ g hg => ⟨Submodule.liftQ _ g (Submodule.span_le.2 (Set.range_subset_iff.2 fun x =>
      (map_sub g _ _).trans (sub_eq_zero.2 ((hg _ _).trans (map_smul g _ _).symm)))), fun _ => rfl⟩⟩

def coinvariantsMk₂ (χ : A →* R) (F : 𝒞 ⥤ ModuleChainComplex R) : Coinv (.id R) (ev A 𝒞 ⋙ F) (each _ F ⋙ cv χ) (actEnd F) χ where
  app X := ⟨fun n => (coinvRel χ (((pack R _ _).obj (X ⋙ F)).X n)).mkQ, fun _ _ _ => rfl⟩
  nat _ _ _ := rfl
  isCo X n := isCo_mkQ χ (((pack R _ _).obj (X ⋙ F)).X n)

theorem quasiIso_twisted_coinvariants {χ : A →* R} (hχ : Tr.Faithful χ) {C D : SingleObj A ⥤ ModuleChainComplex R} (hC : IsPerm C) (hD : IsPerm D) (f : C ⟶ D)
    (h : QuasiIso (f.app (.star A))) : QuasiIso ((cv χ).map f) :=
  (coinvariantsMk₂ χ (𝟭 _)).quasiIso hχ (X := C) (Y := D) (hC.permAt (𝟭 _)) (hD.permAt (𝟭 _)) f h

def ComplexFunctorBaseChange.coinv {F : 𝒞 ⥤ ModuleChainComplex R} {F' : 𝒞 ⥤ ModuleChainComplex R'} {G} {χ : A →* R'} (β : ComplexFunctorBaseChange r F F') (π : Coinv (.id R') (ev A 𝒞 ⋙ F') G (actEnd F') χ) :
    Coinv r (ev A 𝒞 ⋙ F) G (actEnd F) χ where
  app X := ⟨fun n => ((π.app X).f n).comp ((β.app _).f n), fun i j x => ((π.app X).comm i j _).trans (congrArg ((π.app X).f j) ((β.app _).comm i j x))⟩
  nat {_ Y} f n x := (π.nat f n _).trans (congrArg ((π.app Y).f n) (β.nat _ n x))
  isCo X n := (π.isCo X n).isCoinvariants_of_baseChange_comp (β.isBC _ n) (fun _ => LinearMap.isLinear _) fun _ => β.nat _ n

variable (R) in
theorem isPermutation_chains : IsPerm (ch R) := fun n =>
  ⟨⟨fun X => BarCell (X _⦋n⦌) n, fun f => ↾BarCell.map (f.app _), fun _ => rfl, fun _ _ => rfl⟩, fun X => stableChainBasis R X (op ⦋n⦌), fun {X Y} f s =>
    (congrArg (((stableSimplicialChains R).map f).app (op ⦋n⦌)) (stableChainBasis_apply R (X := X) (n := op ⦋n⦌) s)).trans ((map_app_stableChainMk R (n := op ⦋n⦌) f s).trans (stableChainBasis_apply R _).symm)⟩

theorem isBaseChange_linear_coefficients (r : R →+* R') (X : GammaSet₂) : IsBC (linCoef r X) := by
  refine ⟨fun a => a.elim, eq_top_mono (Submodule.span_mono (Set.range_subset_iff.2 fun x => ⟨_, linCoef_linMk r x⟩)) (span_linMk R' X),
    fun N _ _ g _ => ?_⟩
  let l := linDesc R' (fun x => g (linMk R x)) fun x => by rw [linMk_rel, map_add]
  exact ⟨l, LinearMap.congr_fun (f := l.comp (linCoef r X)) (g := g) (lin_ext (by simp [l]))⟩

def stableChainsBaseChange (r : R →+* R') : ComplexFunctorBaseChange r (ch R) (ch R') where
  app X := ⟨fun n => linCoef r ((flatResolution.obj X) _⦋n⦌), fun i j x => (linCoef_d r X i j x).symm⟩
  nat f _ x := (linCoef_map r ((flatResolution.map f).app _) x).symm
  isBC X n := isBaseChange_linear_coefficients r ((flatResolution.obj X) _⦋n⦌)

def twistedChainsMkSelf (χ : A →* R) : Coinv (.id R) (ev A GSp ⋙ ch R) (tch χ) (actEnd _) χ := coinvariantsMk₂ χ (ch R)

def twistedChainsMk (r : R →+* R') (χ : A →* R') : Coinv r (ev A GSp ⋙ ch R) (tch χ) (actEnd _) χ := (stableChainsBaseChange r).coinv (twistedChainsMkSelf χ)

theorem twistedChainsMk_baseChange (r : R →+* R') (s : R' →+* R'') (t : R →+* R'') (e : ∀ x, s (r x) = t x) (χ : A →* R'') (X n x) :
    ((twistedChainsMk s χ).app X).f n ((((stableChainsBaseChange r).whisker (ev A GSp)).app X).f n x) = ((twistedChainsMk t χ).app X).f n x := by
  have h (X : GammaSet₂) : scomp e (linCoef s X) (linCoef r X) = linCoef t X := lin_ext (by simp)
  have aux {F : GSp ⥤ _} {F' F'' G} (a : ComplexFunctorBaseChange r F F') (b : ComplexFunctorBaseChange s F' F'') (c : ComplexFunctorBaseChange t F F'') (π : Coinv (.id _) _ G (actEnd F'') χ)
      (h : ∀ X, scomp e ((b.app X).f n) ((a.app X).f n) = (c.app X).f n) (x) :
      ((b.coinv π).app X).f n (((a.whisker (ev A GSp)).app X).f n x) = ((c.coinv π).app X).f n x :=
    congrArg ((π.app X).f n) (LinearMap.congr_fun (h _) x)
  exact aux (stableChainsBaseChange r) (stableChainsBaseChange s) (stableChainsBaseChange t) (twistedChainsMkSelf χ) (fun X => h ((flatResolution.obj X) _⦋n⦌)) x

variable {χ : A →* R} {χ' : A →* R'} {X Y : SingleObj A ⥤ GSp}

theorem free_twistedChains (hχ : Tr.Faithful χ) (X : SingleObj A ⥤ GSp) (n : ℕ) : Module.Free R (((tch χ).obj X).X n) :=
  ((isPermutation_chains R).permAt X).free hχ ((twistedChainsMkSelf χ).isCo X n)

theorem quasiIso_twistedChains_map (r : R →+* R') (hχ : Tr.Faithful χ') {f : X ⟶ Y} (h : IsEqv R (f.app (.star A))) : QuasiIso ((tch χ').map f) :=
  (twistedChainsMk r χ').quasiIso hχ ((isPermutation_chains R).permAt X) ((isPermutation_chains R).permAt Y) f h

theorem exists_twistedChains_baseChange (r : R →+* R') (e : ∀ a, r (χ a) = χ' a) : ∃ ρ : ComplexFunctorBaseChange r (tch χ) (tch χ'),
    ∀ X n x, (ρ.app X).f n (((twistedChainsMk (Int.castRingHom R) χ).app X).f n x) = ((twistedChainsMk (Int.castRingHom R') χ').app X).f n x :=
  Uni.factor _ _ r (by simp) e

theorem PermAt.free_self {F : 𝒞 ⥤ ModuleChainComplex R} {T : A →* End F} {X : 𝒞} (h : PermAt T X) (n) : Module.Free R ((F.obj X).X n) :=
  have ⟨_, _, b, _⟩ := h n
  .of_basis b

section red
variable (hχ : Tr.Faithful χ) (r : R →+* R') (e : ∀ a, r (χ a) = χ' a) {m : ℕ} (hr : Function.Surjective r)
  (hk : RingHom.ker r = Ideal.span {(m : R)})
include hχ e hr hk

theorem quasiIsoMod_twistedChains_map_iff (f : X ⟶ Y) : (SMap.of ((tch χ).map f)).QuasiIsoMod m ↔ QuasiIso ((tch χ').map f) := by
  obtain ⟨ρ, -⟩ := exists_twistedChains_baseChange r e
  have h (X) := (ρ.app X).isRed (ρ.isBC X) (free_twistedChains hχ X) hr hk
  generalize tch χ = F at *
  generalize tch χ' = G at *
  exact (SMap.quasiIsoMod_iff_quasiIso_reduction (.of (F.map f)) (.of (G.map f)) (h X) (h Y) (ρ.nat f)).trans (SMap.semilinear_quasiIso_of_iff _)

theorem quasiIsoMod_twistedChainsMk_iff (s : ZMod m →+* R') (X) : ((twistedChainsMk (Int.castRingHom R) χ).app X).QuasiIsoMod m ↔ ((twistedChainsMk s χ').app X).IsSemilinearQuasiIso := by
  obtain ⟨ρ, hρ⟩ := exists_twistedChains_baseChange r e
  exact SMap.quasiIsoMod_iff_quasiIso_reduction _ _ (SMap.isRed _ (((stableChainsBaseChange (Int.castRingHom (ZMod m))).whisker (ev A GSp)).isBC X) ((isPermutation_chains ℤ).permAt X).free_self
    ZMod.intCast_surjective (ZMod.ker_intCastRingHom m)) ((ρ.app X).isRed (ρ.isBC X) (free_twistedChains hχ X) hr hk)
    fun n x => (twistedChainsMk_baseChange _ _ _ (by simp) _ _ _ _).trans (hρ X n x).symm
end red

theorem isSMulRegular_of_free [IsDomain R] {m : ℕ} (hm : (m : R) ≠ 0) (M : ModuleCat.{0} R) (_ : Module.Free R M) : IsSMulRegular M m :=
  fun x y e => smul_right_injective M hm (by simpa [Nat.cast_smul_eq_nsmul] using e)

theorem faithful_map (hχ : Tr.Faithful χ) (r : R →+* R') (e : ∀ a, r (χ a) = χ' a) : Tr.Faithful χ' :=
  fun a ha => by simpa [e] using (hχ a ha).map r

theorem faithful_coe (κ : Type) [Field κ] : Tr.Faithful (Units.coeHom κ) := fun a ha => by simpa [sub_eq_zero] using ha

variable {p : ℕ} [Fact p.Prime] {κ : Type} [Field κ] [CharP κ p] [PerfectRing κ p] {χ : κˣ →* R} {X Y : SingleObj κˣ ⥤ GSp}

theorem isSMulRegular_twistedChains (X : SingleObj κˣ ⥤ GSp) (n) : IsSMulRegular (((tch (Tr.teich p κ)).obj X).X n) p :=
  isSMulRegular_of_free (WittVector.p_nonzero p κ) _ (free_twistedChains Tr.faithful_teich X n)

theorem quasiIso_teich (hχ : IsTeich p χ) {f : X ⟶ Y} (h : QuasiIso ((tch (Units.coeHom κ)).map f)) : QuasiIso ((tch χ).map f) := by
  obtain ⟨⟨j, hj⟩, φ, hφ⟩ := hχ
  have t := Tr.faithful_teich (p := p) (κ := κ)
  obtain ⟨Q, _, q, ψ, hq, hk, hψ⟩ : ∃ (Q : Type) (_ : CommRing Q) (q : WittVector p κ →+* Q) (ψ : Q →+* R), Function.Surjective q ∧
      RingHom.ker q = Ideal.span {((p ^ j : ℕ) : WittVector p κ)} ∧ ∀ x, ψ (q x) = φ x :=
    ⟨_, _, Ideal.Quotient.mk (Ideal.span {((p ^ j : ℕ) : WittVector p κ)}), Ideal.Quotient.lift _ φ fun a ha => by
      obtain ⟨b, rfl⟩ := Ideal.mem_span_singleton.1 ha
      simp [hj], Ideal.Quotient.mk_surjective, Ideal.mk_ker, fun _ => rfl⟩
  obtain ⟨ω, e⟩ : ∃ ω : κˣ →* Q, ∀ a, q (Tr.teich p κ a) = ω a := ⟨q.toMonoidHom.comp (Tr.teich p κ), fun _ => rfl⟩
  obtain ⟨ρ, -⟩ := exists_twistedChains_baseChange (χ := ω) (χ' := χ) ψ fun a => by rw [← e, hψ, hφ]
  exact ρ.quasiIso f (free_twistedChains (faithful_map t q e) X) (free_twistedChains (faithful_map t q e) Y) <| (quasiIsoMod_twistedChains_map_iff t q e hq hk f).1 <|
    ((quasiIsoMod_twistedChains_map_iff (χ' := Units.coeHom κ) t WittVector.constantCoeff (fun _ => rfl) (WittVector.constantCoeff_surjective p)
      WittVector.ker_constantCoeff f).2 h).pow (isSMulRegular_twistedChains X) (isSMulRegular_twistedChains Y) j

variable {I : Type} [SmallCategory I] {X : KSp κ I}

theorem of_isMod (h : IsMod p X) (s : ZMod p →+* κ) (i : I) : ((twistedChainsMk s (Units.coeHom κ)).app ((Functor.curry.obj X).obj i)).IsSemilinearQuasiIso := by
  refine (twistedChainsMk s _).qi ((isPermutation_chains _).permAt _) ?_
  have := h.add i
  unfold H at this
  generalize ch (ZMod p) = F at *
  exact this

theorem of_isMod_pow (h : IsMod p X) (j : ℕ) (φ : WittVector p κ →+* R) (hφ : Function.Surjective φ)
    (hk : RingHom.ker φ = Ideal.span {(p : WittVector p κ) ^ j}) (hχ : ∀ a, φ (Tr.teich p κ a) = χ a) (s : ZMod (p ^ j) →+* R) (i : I) :
    ((twistedChainsMk s χ).app ((Functor.curry.obj X).obj i)).IsSemilinearQuasiIso :=
  (quasiIsoMod_twistedChainsMk_iff Tr.faithful_teich φ hχ hφ (by rwa [Nat.cast_pow]) s _).1 <|
    ((quasiIsoMod_twistedChainsMk_iff (χ' := Units.coeHom κ) (Tr.faithful_teich (p := p)) WittVector.constantCoeff (fun _ => rfl) (WittVector.constantCoeff_surjective p)
      WittVector.ker_constantCoeff (ZMod.castHom dvd_rfl κ) _).2 (of_isMod h _ i)).pow
      (fun n => isSMulRegular_of_free (NeZero.ne _) _ (((isPermutation_chains ℤ).permAt _).free_self n)) (isSMulRegular_twistedChains _) j

end ArtinAllFields.GammaSpaceModel.Twist
