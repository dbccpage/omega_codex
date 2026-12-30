import Gln.ArtinConjecture.AllFields.EveryField.Automorphy.TrivialZeros.GreenLemma.Coordinates.ZariskiDensity
import Gln.ForMathlib.Compatibility.MemLp
import Gln.ArtinConjecture.AllFields.EveryField.Automorphy.TrivialZeros.GreenLemma.Coordinates.BaseChange
import Gln.ArtinConjecture.AllFields.EveryField.Automorphy.TrivialZeros.GenericTwists.IntegralCoordinates
import Gln.ArtinConjecture.AllFields.EveryField.Automorphy.TrivialZeros.GreenLemma.Defs
import Gln.ArtinConjecture.AllFields.EveryField.Automorphy.TrivialZeros.GreenLemma.Coordinates.LinearForms
import Gln.ArtinConjecture.AllFields.EveryField.Companions.HyperplaneJets
noncomputable section
namespace ArtinAllFields.EF.LocalAtP.TrivialZeros₂.GreenLemma.ThickeningCoordinates
open ArtinSoluble Gal RankInduction₂ Filter
open MC (𝕆)
open scoped Classical TensorProduct MC An

theorem exists_push {Λ B A A' T ι : Type} [CommRing Λ] [CommRing B] [CommRing A] [CommRing A'] [CommRing T] [Algebra Λ B] [Algebra Λ A] [Fintype ι] (b : Module.Basis ι Λ B)
    {g : B →+* A'} {φ : A →+* A'} (F : L.Rep.Minors.Frames φ 1 fun i => g (b i)) (c : ∀ a, φ (algebraMap Λ A a) = g (algebraMap Λ B a)) (i : B →+* T) (w : A →+* T)
    (d : ∀ a, w (algebraMap Λ A a) = i (algebraMap Λ B a)) : ∃ t : A' →+* T, (∀ x, t (g x) = i x) ∧ ∀ x, t (φ x) = w x := by
  have ex {T : Type} [CommRing T] {i : B →+* T} {w : A →+* T} (d : ∀ a, w (algebraMap Λ A a) = i (algebraMap Λ B a)) : ∃ τ : B ⊗[Λ] A →+* T, ∀ x y, τ (x ⊗ₜ y) = i x * w y :=
    letI := (i.comp (algebraMap Λ B)).toAlgebra
    ⟨(Algebra.TensorProduct.productMap (R := Λ) ⟨i, fun _ => rfl⟩ ⟨w, d⟩).toRingHom, fun _ _ => rfl⟩
  obtain ⟨⟨σ, s⟩, τ, t⟩ := And.intro (ex c) (ex d)
  let e := RingEquiv.ofBijective σ ⟨(injective_iff_map_eq_zero σ).2 fun x z => by
    obtain ⟨r, k⟩ := TensorProduct.eq_repr_basis_left b x
    rw [Finsupp.sum_fintype _ _ (by simp)] at k
    simp [← k, F.indep r (by simpa [← k, s] using z)], fun y => (F.span y).elim fun r k => ⟨∑ i, b i ⊗ₜ r i, by simpa [s] using k.symm⟩⟩
  have k (x y) : τ (e.symm (g x * φ y)) = i x * w y := by rw [← s, ← t]; exact congrArg τ (e.symm_apply_apply _)
  exact ⟨τ.comp e.symm.toRingHom, fun x => by simpa using k x 1, fun y => by simpa using k 1 y⟩

section
variable {O T T' Q I ι : Type} [CommRing O] {E : Scal O} {R : ArtinLocalAlgebra E.κ} [CommRing T] [CommRing T'] [CommRing Q] [Fintype ι] {φ : T →+* T'} {n d d' : T'} {s : T} {r : ι → T} {β : ι → T'}

theorem exists_coord' {l : Filter I} [l.NeBot] (j : 𝕆 E.Λ →+* T) (v : I → T →+* 𝕆 E.Λ) (vj : ∀ χ a, v χ (j a) = a) (gen : ∀ a ≠ 0, ∀ᶠ χ in l, v χ a ≠ 0) (q : T →+* Q)
    (un : ∀ a ≠ 0, IsUnit (q a)) (S : AddSubmonoid Q) {𝓖 : Set (I → E.W)} {F : I → R ⊗[E.κ] E.W} (mem : OrdinaryEigenvalueData.CoordinatesMem (.span E.κ 𝓖) F)
    (h𝓖 : ∀ F ∈ 𝓖, ∃ a a', a' ≠ 0 ∧ (∀ x, ∀ y ≠ 0, ∃ t ∈ S, t * q (j (algebraMap E.Λ _ y) * a') = q (j x * a)) ∧
      ∀ᶠ χ in l, F χ = 1 ⊗ₜ (algebraMap _ (FractionRing (𝕆 E.Λ)) (v χ a) * Ring.inverse (algebraMap _ (FractionRing (𝕆 E.Λ)) (v χ a')))) {b : ι → R} (li : LinearIndependent E.Λ b)
    (e : ∀ᶠ χ in l, ∃ V : T' →+* R ⊗[E.κ] E.W, F χ * V d = V n ∧ (∀ x, V (φ x) = GenericTwists.inW R (v χ x)) ∧ ∀ i, V (β i) = b i ⊗ₜ 1)
    (hs : φ s = d * d') (hr : n * d' = ∑ i, β i * φ (r i)) (i) : ∃ t ∈ S, t * q s = q (r i) := by
  have := local𝕆 (Λ := E.Λ)
  have : Module.FaithfullyFlat E.Λ (𝕆 E.Λ) := .of_flat_of_isLocalHom
  have inj := IsFractionRing.injective (𝕆 E.Λ) (FractionRing (𝕆 E.Λ))
  refine exists_coord (Λ := E.Λ) (κ := E.κ) (L := FractionRing (𝕆 E.Λ)) (l := l) (FaithfulSMul.algebraMap_injective _ _) (fun a => j (algebraMap _ _ a))
    (fun χ => (algebraMap _ _).comp (v χ)) (fun χ a => by rw [RingHom.comp_apply, vj, ← IsScalarTower.algebraMap_apply])
    (fun a n => (gen a n).mono fun _ => (map_ne_zero_iff _ inj).2) q un S (𝓖 := 𝓖) (fun F m => ?_) mem li (e.mono ?_) i
  · obtain ⟨a, a', x, y, z⟩ := h𝓖 F m
    exact ⟨a, a', x, fun _ => y _, z⟩
  rintro χ ⟨V, x, y, z⟩
  have : F χ * V (φ s) = ∑ i, V (β i * φ (r i)) := by rw [← map_sum, ← hr, hs, V.map_mul, V.map_mul, ← x, mul_assoc]
  simp only [V.map_mul, y, z, GenericTwists.inW_eq_tmul, Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul] at this
  exact this

theorem sum_coord (q : T' →+* Q) (hs : φ s = d * d') (hr : n * d' = ∑ i, β i * φ (r i)) (u : IsUnit (q (φ s))) {t : ι → Q} (h : ∀ i, t i * q (φ s) = q (φ (r i))) :
    (∑ i, q (β i) * t i) * q d = q n := (isUnit_of_dvd_unit (map_dvd q (Dvd.intro_left _ hs.symm)) u).mul_left_inj.1 <| by
  rw [mul_assoc, ← map_mul, ← map_mul, ← hs, hr]; simp [Finset.sum_mul, mul_assoc, h]
end

variable {p : ℕ} [Fact p.Prime] {O : Type} [CommRing O] [IsScal p O]

theorem exists_ev {G B : Type} [CommGroup G] [TopologicalSpace G] [IsFiniteZpModule p G] {E : Scal O} {R : ArtinLocalAlgebra E.κ} [CommRing B] [CA.IsCNL B] [PComplete p B] [Algebra E.Λ B]
    [Module.Finite E.Λ B] [Module.Free E.Λ B] [IsLocalHom (algebraMap E.Λ B)] (i : B →+* R) (comm : ∀ a, i (algebraMap E.Λ B a) = algebraMap E.Λ R a) {χ : G →* E.Λˣ} (h : IsSmallCharacter χ) :
    ∃ V : MC.𝔸 B G →+* R ⊗[E.κ] E.W, (∀ θ, integ (i ∘ meas θ) (fun g => algebraMap E.Λ R (χ g)) = V θ) ∧ (∀ a, V (algebraMap (𝕆 B) _ (algebraMap B _ a)) = i a ⊗ₜ 1) ∧
      ∀ θ, V (MC.measureRingMap (algebraMap E.Λ B) θ) = GenericTwists.inW R (MC.evAt χ θ) := by
  have F := frames𝕆 (Module.Free.chooseBasis E.Λ B)
  obtain ⟨t, t1, t2⟩ := exists_push _ F (map_alg _) ((algebraMap R (R ⊗[E.κ] E.W)).comp i) (GenericTwists.inW R) fun a => by rw [GenericTwists.inW_algebraMap, ← comm]; rfl
  have := local𝕆 (Λ := B)
  have := local𝕆 (Λ := E.Λ)
  obtain ⟨_, _, al⟩ : ∃ (_ : Algebra E.Λ (𝕆 B)) (_ : IsLocalHom (algebraMap E.Λ (𝕆 B))), ∀ a, algebraMap E.Λ (𝕆 B) a = algebraMap B _ (algebraMap E.Λ B a) :=
    ⟨((algebraMap B (𝕆 B)).comp (algebraMap E.Λ B)).toAlgebra, RingHom.isLocalHom_comp (algebraMap B (𝕆 B)) (algebraMap E.Λ B), fun _ => rfl⟩
  have co (y : 𝕆 B) : HasCoeff (t y) fun k => i (y.coeff k) := by
    obtain ⟨r, e⟩ := F.span y
    rw [one_mul] at e
    have : (t y, fun k => i (y.coeff k)) = ∑ j, i (Module.Free.chooseBasis E.Λ B j) • (GenericTwists.inW R (r j), fun k => algebraMap E.Λ R ((r j).coeff k)) := by
      simp only [Prod.smul_mk, ← prod_mk_sum]
      refine congrArg₂ Prod.mk ?_ (funext fun k => by rw [e, coeff_comb]; simp [comm])
      rw [e, map_sum]; exact Finset.sum_congr rfl fun j _ => by rw [map_mul, t1, t2]; simp [GenericTwists.inW_eq_tmul, TensorProduct.smul_tmul']
    rw [HasCoeff, this]
    exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨r j, rfl⟩)
  refine ⟨t.comp (ArtinAllFields.Pt.ofChr (.id _) ((Units.map (algebraMap E.Λ (𝕆 B)).toMonoidHom).comp χ)), fun θ => ?_, fun a => ?_, fun θ => ?_⟩
  · let I : B →ₐ[E.Λ] R := ⟨i, comm⟩
    refine GenericTwists.integ_eq (co _) (Submodule.fg_range I.toLinearMap) fun e k => ?_
    let l : 𝕆 B →ₗ[E.Λ] B := ⟨⟨MC.𝕆.coeff k, (MC.𝕆.isLinear_coeff k).map_add⟩, fun a y => by simp only [Algebra.smul_def, al, GenericTwists.coeff_mul, RingHom.id_apply]⟩
    refine (h.riemann (I.toLinearMap ∘ₗ l) e θ).mono fun U m => ?_
    simp only [← Algebra.smul_def, Function.comp_apply, meas, MC.co, QuotientGroup.out_eq']
    exact Submodule.smul_mono le_rfl (LinearMap.range_comp_le_range _ _) m
  · rw [RingHom.comp_apply, ArtinAllFields.Pt.ofChr_algebraMap]; exact t1 a
  · rw [← t2, RingHom.comp_apply, MC.measureRingMap, ArtinAllFields.Pt.ofChr_mapCoeff]
    exact congrArg t (RingHom.congr_fun (ArtinAllFields.Pt.ofChr_eq (MC.𝕆.map (algebraMap E.Λ B)) ((h.map (algebraMap E.Λ (𝕆 B))).small p)
      (y := (MC.𝕆.map (algebraMap E.Λ B)).comp (MC.evAt χ)) (fun a => by rw [RingHom.comp_apply, MC.evAt, ArtinAllFields.Pt.ofChr_algebraMap]; rfl) fun g => by
        rw [RingHom.comp_apply, MC.evAt, ArtinAllFields.Pt.ofChr_of _ ((h.map (algebraMap E.Λ (𝕆 E.Λ))).small p)]; exact (map_alg _ _).trans (al _).symm) θ).symm

variable {D : Setting p} {A : D.Cls} {S : D.K.Lev} {C : Companions₂.CompleteFieldOverPadicComplex p} [CharZero C] [Algebra O C] {k : Kind O D} {u : DistinguishedWildPrimes D} (σ : Site k u)

theorem generic_ne {e : Iwasawa O σ.𝒯.G} (n : e ≠ 0) : ∀ᶠ χ in σ.generic, IsSmallCharacter χ ∧ ArtinAllFields.Pt.ofChr (.id O) χ e ≠ 0 := mem_iInf_of_mem e (mem_iInf_of_mem n (mem_principal_self _))

theorem generic_neBot : σ.generic.NeBot := (hasBasis_biInf_principal' (p := (· ≠ (0 : Iwasawa O σ.𝒯.G))) (s := fun e => {χ | Line.IsSmall χ ∧ ArtinAllFields.Pt.ofChr (.id O) χ e ≠ 0})
  (fun a x b y => ⟨a * b, mul_ne_zero x y, by simp +contextual, by simp +contextual⟩) ⟨1, one_ne_zero⟩).neBot_iff.2 fun n => exists_small_character_ne_zero n

include p in
theorem faithful (Λ : Type) [CommRing Λ] [IsDomain Λ] [CharZero Λ] [Algebra O Λ] : FaithfulSMul O Λ :=
  (faithfulSMul_iff_algebraMap_injective O Λ).2 <| (RingHom.injective_iff_ker_eq_bot _).2 <| not_not.1 fun n => by
    simpa [NeZero.ne] using (IsLocalRing.eq_maximalIdeal ((RingHom.ker_isPrime (algebraMap O Λ)).isMaximal n)).ge (IsScal.p_mem (p := p))

variable (O) in
include p in
theorem principal (Λ : Type) [CommRing Λ] [IsDomain Λ] [CA.IsCNL Λ] [Algebra O Λ] [Module.Finite O Λ] [IsIntegrallyClosed Λ] : IsPrincipalIdealRing Λ :=
  have := Ring.DimensionLEOne.of_isIntegral O Λ
  have : IsDedekindDomain Λ := {}
  ((tfae_of_isNoetherianRing_of_isLocalRing_of_isDomain Λ).out 3 1).1 this

theorem generic_evAt {Λ : Type} [CommRing Λ] [IsDomain Λ] [CharZero Λ] [CA.IsCNL Λ] [PComplete p Λ] [Algebra O Λ] [Module.Finite O Λ] [IsLocalHom (algebraMap O Λ)]
    {θ : MC.𝔸 Λ σ.𝒯.G} (n : θ ≠ 0) : ∀ᶠ χ in σ.generic, MC.evAt ((Units.map (algebraMap O Λ).toMonoidHom).comp χ) θ ≠ 0 := by
  have := faithful (O := O) Λ
  have := local𝕆 (Λ := Λ)
  obtain ⟨a, n, x⟩ := exists_below (O := Λ) (A := 𝕆 Λ) (fun a n => (not_forall.1 (mt ext𝕆 n)).elim fun k h => ⟨(MC.𝕆.isLinear_coeff k).mk' _, by rwa [coeff_zero] at h⟩) n
  obtain ⟨b, n, y⟩ := exists_below (O := O) (A := Λ) (fun a n => not_forall.1 (mt (Module.forall_dual_apply_eq_zero_iff O a).1 n)) n
  exact (generic_ne σ n).mono fun χ h => x _ (h.1.map _) (y χ h.1 h.2)

variable {N : Num O C} {R : ArtinLocalAlgebra N.E.κ} (o : Order (p := p) N R)

theorem thick : Thick (algebraMap N.Λ o.B) o.res := by
  refine ⟨fun a => Subtype.ext ?_, (Ideal.FG.isNilpotent_iff_le_nilradical (IsNoetherian.noetherian _)).2 fun a z => (IsNilpotent.map_iff o.inj).1 ?_⟩
  · rw [← o.res_eq, o.comm]; exact R.r.commutes a.1
  have := IsArtinianRing.of_finite N.E.κ R
  exact Ring.KrullDimLE.isNilpotent_iff_mem_maximalIdeal.2 fun u => (u.map R.r).ne_zero ((o.res_eq a).trans (congrArg Subtype.val (RingHom.mem_ker.1 z)))

theorem exists_basis' {E : Scal O} {R : ArtinLocalAlgebra E.κ} {B : Type} [CommRing B] [Algebra E.Λ B] [Module.Finite E.Λ B] [IsPrincipalIdealRing E.Λ] (i : B →+* R)
    (comm : ∀ a, i (algebraMap E.Λ B a) = algebraMap E.Λ R a) (inj : Function.Injective i) : ∃ (n : ℕ) (b : Module.Basis (Fin n) E.Λ B), LinearIndependent E.Λ fun j => i (b j) := by
  let I := (⟨i, comm⟩ : B →ₐ[E.Λ] R).toLinearMap
  have := Module.IsTorsionFree.trans_faithfulSMul E.Λ E.κ R
  have : Module.IsTorsionFree E.Λ B := Function.Injective.moduleIsTorsionFree I inj I.map_smul
  exact ⟨_, Module.finBasis E.Λ B, (Module.Basis.linearIndependent _).map_injOn I inj.injOn⟩

theorem exists_basis : ∃ (n : ℕ) (b : Module.Basis (Fin n) N.Λ o.B), LinearIndependent N.E.Λ fun j => o.i (b j) :=
  have := principal O N.Λ
  exists_basis' (E := N.E) o.i o.comm o.inj

theorem isUnit_toQ (x) : IsUnit (o.toQ σ x) ↔ σ.𝒯.E.spec (MC.𝕆.map o.res) x ≠ 0 := by
  obtain ⟨n, b, -⟩ := exists_basis o
  exact (thick o).laurent.edge σ.𝒯.E (frames𝕆 b) x

theorem generic_ev : ∀ᶠ χ in σ.generic, ∃ V : MC.𝔸 o.B σ.𝒯.G →+* R ⊗[N.E.κ] N.E.W, (∀ θ, o.ev χ θ = V θ) ∧ (∀ a, V (algebraMap (𝕆 o.B) _ (algebraMap o.B _ a)) = o.i a ⊗ₜ 1) ∧
    ∀ θ, V (MC.measureRingMap (algebraMap N.Λ o.B) θ) = GenericTwists.inW (E := N.E) R (MC.evAt ((Units.map (algebraMap O N.Λ).toMonoidHom).comp χ) θ) := by
  obtain ⟨n, b, -⟩ := exists_basis o
  have := Module.Free.of_basis b
  filter_upwards [generic_ne σ one_ne_zero] with χ h
  obtain ⟨V, x, y, z⟩ := exists_ev (E := N.E) (R := R) (B := o.B) o.i o.comm (h.1.map (algebraMap O N.Λ))
  refine ⟨V, fun θ => ?_, y, z⟩
  rw [← x, Order.ev]
  exact congrArg _ (funext fun g => rfl)

omit [Fact p.Prime] [IsScal p O] in
theorem isUnit_inW_iff_ne_zero {E : Scal O} {R : ArtinLocalAlgebra E.κ} (a) : IsUnit (GenericTwists.inW R a) ↔ a ≠ 0 := by
  have := Module.IsTorsionFree.trans_faithfulSMul E.Λ E.κ R
  refine ⟨fun u z => ?_, fun n => (((map_ne_zero_iff _ (IsFractionRing.injective _ (FractionRing (𝕆 E.Λ)))).2 n).isUnit.map
    (Algebra.TensorProduct.includeRight (R := E.Λ) (A := E.κ))).map (Algebra.TensorProduct.includeRight (R := E.κ) (A := R))⟩
  rw [z, map_zero] at u
  have := subsingleton_of_zero_eq_one (isUnit_zero_iff.1 u)
  exact one_ne_zero (GenericTwists.eq_zero_of_indep (E := E) (r := fun _ : Unit => (1 : R)) (a := fun _ => 1) (linearIndependent_unique_iff.2 one_ne_zero) (this.elim _ _) ())

variable {σ} [Fact (7 ≤ p)] {B : Bases O A} (𝔈 : L.Loc.Curve p) {P : Pt S N B} {i : Fin D.N} {b : ℤ} (c : Test σ P i b)

theorem good_one : c.IsGood 𝔈 1 1 := by
  let _ := NormedAlgebra.restrictScalars ℚ_[p] (PadicAlgCl p) C
  have : (σ.𝒯.far 𝔈 k.t C c.m).NeBot := ⟨fun z => one_ne_zero (Companions₂.Torus.eqOn_of_far (𝔈 := 𝔈) (Companions₂.Torus.holOn_const (1 : C)) (Companions₂.Torus.holOn_const 0) (by rw [z]; exact eventually_bot) c.γ.mem_hyp)⟩
  refine ⟨one_ne_zero, 1, 1, fun _ => 1, fun _ => 1, ⟨0, 0, L.Bdry.over_one⟩, ⟨0, 0, L.Bdry.over_one⟩, one_ne_zero, rfl, Companions₂.Torus.holOn_const _, Companions₂.Torus.holOn_const _,
    by simp [c.γ.jet_const], dvd_rfl, .inr one_ne_zero, ?_, .of_forall fun _ => rfl⟩
  exact ((Companions₂.Torus.far_near.eventually (σ.𝒯.E.val_one (C := C) P.point)).mono fun _ h => h.trans_ne one_ne_zero).frequently

theorem good_smul {a a'} (h : c.IsGood 𝔈 a a') (x : 𝕆 N.Λ) {y : 𝕆 N.Λ} (n : P.ι y ≠ 0) : c.IsGood 𝔈 (algebraMap _ _ x * a) (algebraMap _ _ y * a') := by
  let _ := NormedAlgebra.restrictScalars ℚ_[p] (PadicAlgCl p) C
  obtain ⟨a0, e, e', f, f', o, o', e0, eq, h, h', j, dv, ce, fr, ev⟩ := h
  have y0 : algebraMap _ (σ.𝒯.E.𝔸 (𝕆 N.Λ)) y ≠ 0 := (map_ne_zero_iff _ (FaithfulSMul.algebraMap_injective _ _)).2 fun z => n (z ▸ map_zero _)
  have val (x : 𝕆 N.Λ) {e : σ.𝒯.E.𝔸 (𝕆 N.Λ)} (o : e.IsOver) : (algebraMap _ _ x * e).IsOver ∧
      ∀ᶠ z in σ.𝒯.far 𝔈 k.t C c.m, σ.𝒯.E.val P.ι (algebraMap _ _ x * e) z.2 = P.ι x * σ.𝒯.E.val P.ι e z.2 := by
    rw [IsScalarTower.algebraMap_apply _ (Iwasawa (𝕆 N.Λ) σ.𝒯.G)]
    refine ⟨(L.Bdry.isOver_algebraMap _).mul o, ?_⟩
    filter_upwards [Companions₂.Torus.far_near.eventually ((σ.𝒯.E.val_mul (C := C) P.point (L.Bdry.isOver_algebraMap (algebraMap _ _ x)) o).and (σ.𝒯.E.val_algebraMap P.point))] with z h
    rw [h.1, h.2, L.ev_algebraMap]
  have u := n.isUnit.map (PowerSeries.C (R := C))
  refine ⟨mul_ne_zero y0 a0, _, _, (fun _ => P.ι x) * f, (fun _ => P.ι y) * f', (val x o).1, (val y o').1, mul_ne_zero y0 e0,
    by linear_combination algebraMap _ (σ.𝒯.E.𝔸 (𝕆 N.Λ)) x * algebraMap _ (σ.𝒯.E.𝔸 (𝕆 N.Λ)) y * eq, (Companions₂.Torus.holOn_const _).mul h, (Companions₂.Torus.holOn_const _).mul h', ?_⟩
  rw [c.γ.jet_mul (Companions₂.Torus.holOn_const _) h, c.γ.jet_mul (Companions₂.Torus.holOn_const _) h', c.γ.jet_const (P.ι y)]
  refine ⟨mul_ne_zero u.ne_zero j, u.mul_left_dvd.2 (dv.mul_left _), ce.imp_right (mul_ne_zero n), fr.mp ((val y o').2.mono fun _ q r => q.trans_ne (mul_ne_zero n r)), ?_⟩
  filter_upwards [ev, (val x o).2, (val y o').2] with z q r s
  rw [r, s, Pi.mul_apply, Pi.mul_apply]; linear_combination P.ι x * P.ι y * q

end ArtinAllFields.EF.LocalAtP.TrivialZeros₂.GreenLemma.ThickeningCoordinates
