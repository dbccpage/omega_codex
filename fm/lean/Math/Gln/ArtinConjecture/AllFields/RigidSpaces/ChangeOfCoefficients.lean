import Gln.ArtinConjecture.AllFields.RigidSpaces.ChangeOfCoefficients.Basic
import Gln.ArtinConjecture.AllFields.RigidSpaces.Riesz
namespace ArtinAllFields.OperatorCalculus
open CategoryTheory Polynomial

section
variable {A A' A'' R : Type} [CommRing A] [CommRing A'] [CommRing A''] [CommRing R] {φ : A →+* A'} {x : A' →+* R}
  {Y Y₁ Y₂ : Cx A} {Y' : Cx A'} {Y'' : Cx A''} {z : End Y} {i : ℤ} {r : ℕ}

theorem Coeff.rankAt (C : Coeff φ) {f : Y ⟶ Y₁} (h : RankAt (x.comp φ) f i r) : RankAt x (C.cx.map f) i r := by
  obtain ⟨h, u, a, b, s, t, k⟩ := h
  have := CoefficientChange.map_mem (CoefficientChange.hom C) (I := RingHom.ker (x.comp φ)) (J := RingHom.ker x) (fun _ h => h) k
  rw [CoefficientChange.hom_defect] at this
  exact (CoefficientChange.rankAt_iff (CoefficientChange.free C r)).2 ⟨φ h, u, C.F.map a, C.F.map b, C.F.map s, C.F.map t, this⟩

theorem Coeff.coeffComplex_map_smul (C : Coeff φ) (a : A) (f : Y ⟶ Y₁) : C.cx.map (a • f) = φ a • C.cx.map f :=
  HomologicalComplex.hom_ext _ _ fun i => C.smul a (f.f i)

theorem Coeff.weakKer (C : Coeff φ) {f : Y₁ ⟶ Y} {g : Y ⟶ Y₂} (h : WeakKer f g) : WeakKer (C.cx.map f) (C.cx.map g) := by
  obtain ⟨V, p, h0, h1⟩ := CoefficientChange.exists_fibre C g
  obtain ⟨l, ⟨hl⟩⟩ := h V p h0
  intro W k hk
  obtain ⟨m, rfl⟩ := h1 W k hk
  refine ⟨m ≫ C.cx.map l, ?_⟩
  rw [Category.assoc, ← C.cx.map_comp]
  exact ⟨(C.F.mapHomotopy hl).compLeft m⟩

def Coeff.lift (C : Coeff φ) (Y : Cx A) : Lift φ Y (C.cx.obj Y) := ⟨C, .refl _⟩

theorem Coeff.lift_map (C : Coeff φ) (f : End Y) : (C.lift Y).map f = C.cx.map f := rfl

namespace Lift
variable (L : Lift φ Y Y')

theorem map_smul (a : A) (f : End Y) : L.map (a • f) = φ a • L.map f := by
  have this (f : Y ⟶ Y) : L.e.inv ≫ L.C.cx.map (a • f) ≫ L.e.hom = φ a • (L.e.inv ≫ L.C.cx.map f ≫ L.e.hom) := by
    rw [L.C.coeffComplex_map_smul, Linear.smul_comp, Linear.comp_smul]
  exact this f

theorem map_aeval (f : End Y) (Q : A[X]) : L.map (aeval f Q) = aeval (L.map f) (Q.map φ) :=
  map_aeval_eq_aeval_map (RingHom.ext fun a => by
    simp only [RingHom.comp_apply, Algebra.algebraMap_eq_smul_one, L.map_smul, map_one]) Q f

theorem rankAt (h : RankAt (x.comp φ) z i r) : RankAt x (L.map z) i r := ((L.C.rankAt h).postcomp L.e.hom).precomp L.e.inv

theorem rankAt_pow {n : ℕ} (h : RankAt (x.comp φ) (z ^ n : End Y) i r) : RankAt x (L.map z ^ n : End Y') i r := by
  rw [← map_pow]; exact L.rankAt h

theorem splitAt (h : SplitAt (x.comp φ) z i r) : SplitAt x (L.map z) i r := by
  obtain ⟨⟨m, hm⟩, Q, u, k⟩ := h
  refine ⟨⟨m, L.rankAt_pow hm⟩, Q.map φ, by simpa using u, ?_⟩
  rw [← map_pow, ← L.map_aeval, ← map_mul]; exact L.rankAt k

theorem riesz (h : Riesz (x.comp φ) z) : Riesz x (L.map z) := fun i => (h i).imp fun _ => L.splitAt

theorem sharp (h : Sharp (x.comp φ) z) : Sharp x (L.map z) := fun i => L.splitAt (h i)

theorem nil (h : Nil (x.comp φ) z) : Nil x (L.map z) := fun i => (h i).imp fun _ => L.rankAt_pow

theorem cuts (h : Cuts (x.comp φ) z i) : Cuts x (L.map z) i :=
  ⟨L.riesz h.riesz, fun k hk => (h.above k hk).imp fun _ => L.rankAt_pow, h.one.imp fun _ => L.rankAt_pow⟩

theorem exists_comp {ψ : A' →+* A''} (M : Lift ψ Y' Y'') : ∃ N : Lift (ψ.comp φ) Y Y'', ∀ f, N.map f = M.map (L.map f) := by
  refine ⟨⟨L.C.comp M.C, M.C.cx.mapIso L.e ≪≫ M.e⟩, fun (f : Y ⟶ Y) => ?_⟩
  change (M.e.inv ≫ M.C.cx.map L.e.inv) ≫ M.C.cx.map (L.C.cx.map f) ≫ M.C.cx.map L.e.hom ≫ M.e.hom =
    M.e.inv ≫ M.C.cx.map (L.e.inv ≫ L.C.cx.map f ≫ L.e.hom) ≫ M.e.hom
  simp only [Functor.map_comp, Category.assoc]

theorem exists_of_iso (e : Y ≅ Y₁) : ∃ L : Lift (.id A) Y Y₁, ∀ f, L.map f = e.inv ≫ f ≫ e.hom :=
  ⟨⟨{ F := 𝟭 _, smul _ _ := rfl, unit := ⟨.refl _⟩ }, e⟩, fun _ => rfl⟩

theorem exists_of_basis (η : ∀ i, Y.X i →ₛₗ[φ] Y'.X i) (d : ∀ i j y, η j ((Y.d i j).hom y) = (Y'.d i j).hom (η i y))
    (h : ∀ i, ∃ (ι : Type) (b : Module.Basis ι A (Y.X i)) (b' : Module.Basis ι A' (Y'.X i)), ∀ k, η i (b k) = b' k) :
    ∃ L : Lift φ Y Y', L.C = tens φ ∧ ∀ f f', L.map f = f' ↔ ∀ i y, η i ((f.f i).hom y) = (f'.f i).hom (η i y) := by
  choose ι b b' h using h
  refine CoefficientChange.exists_lift η d (fun i => top_unique ((b' i).span_eq.ge.trans (Submodule.span_mono ?_))) fun i P g => ?_
  · rintro _ ⟨k, rfl⟩; exact ⟨_, h i k⟩
  have : ((b' i).constr A' fun k => g (b i k)).comp (η i) = g := (b i).ext fun k => by simp [h]
  exact ⟨(b' i).constr A' fun k => g (b i k), LinearMap.congr_fun this⟩

end Lift
end

variable {I J B R : Type} {A : I → Type} {A' : J → Type} [∀ i, CommRing (A i)] [∀ j, CommRing (A' j)] [CommRing B] [CommRing R]
  {Y Y₁ Y₂ : ∀ i, Cx (A i)} {Y' : ∀ j, Cx (A' j)}

theorem piMap_id : piMap (fun i => 𝟙 (Y i)) = 𝟙 (pi Y) := rfl

theorem piMap_comp (f : ∀ i, Y i ⟶ Y₁ i) (g : ∀ i, Y₁ i ⟶ Y₂ i) : piMap (fun i => f i ≫ g i) = piMap f ≫ piMap g := rfl

theorem piMap_add (f g : ∀ i, Y i ⟶ Y₁ i) : piMap (fun i => f i + g i) = piMap f + piMap g := rfl

theorem piMap_smul (a : ∀ i, A i) (f : ∀ i, Y i ⟶ Y₁ i) : piMap (fun i => a i • f i) = a • piMap f := rfl

theorem piMap_surjective : Function.Surjective (piMap (Y := Y) (Y' := Y₁)) := by
  intro f
  choose g hg using fun n => (CoefficientChange.piHom_bijective (fun i => (Y i).X n) fun i => (Y₁ i).X n).2 (f.f n)
  have this (n m) : (fun i => g n i ≫ (Y₁ i).d n m) = fun i => (Y i).d n m ≫ g m i := (CoefficientChange.piHom_bijective _ _).1 (by
    have := f.comm n m
    rw [← hg, ← hg] at this
    exact this)
  exact ⟨fun i => ⟨fun n => g n i, fun n m _ => congrFun (this n m) i⟩, HomologicalComplex.hom_ext _ _ hg⟩

theorem piEnd_aeval (z : ∀ i, End (Y i)) (Q : (∀ i, A i)[X]) :
    aeval (piEnd Y z) Q = piEnd Y fun i => aeval (z i) (Q.map (Pi.evalRingHom A i)) := by
  induction Q using Polynomial.induction_on' with
  | add P Q hP hQ => simp only [map_add, Polynomial.map_add, hP, hQ]; rfl
  | monomial n a => simp only [map_monomial, aeval_monomial, ← map_pow]; rfl

theorem htpy_piMap {f g : ∀ i, Y i ⟶ Y₁ i} (h : ∀ i, Htpy (f i) (g i)) : Htpy (piMap f) (piMap g) := by
  have h i := (h i).some
  exact ⟨{ hom n m := CoefficientChange.piHom _ _ fun i => (h i).hom n m
           zero n m k := ModuleCat.hom_ext (LinearMap.ext fun y => funext fun i => congr($((h i).zero n m k).hom (y i)))
           comm n := ModuleCat.hom_ext (LinearMap.ext fun y => funext fun i => congr($((h i).comm n).hom (y i))) }⟩

theorem CoefficientChange.exists_factors (W : Cx (∀ i, A i)) : ∃ (V : ∀ i, Cx (A i)) (p : W ⟶ pi V),
    ∀ n (M : ∀ i, ModuleCat.{0} (A i)), Function.Bijective fun g : ∀ i, (V i).X n ⟶ M i => p.f n ≫ CoefficientChange.piHom _ _ g :=
  ⟨fun i => (tens (Pi.evalRingHom A i)).cx.obj W, ⟨fun n => CoefficientChange.unit (W.X n), fun _ _ _ => rfl⟩, fun n => CoefficientChange.unit_bijective (W.X n)⟩

theorem weakKer_piMap {f : ∀ i, Y₁ i ⟶ Y i} {g : ∀ i, Y i ⟶ Y₂ i} (h : ∀ i, WeakKer (f i) (g i)) :
    WeakKer (piMap f) (piMap g) := by
  rintro W k ⟨H⟩
  obtain ⟨V, p, bij⟩ := CoefficientChange.exists_factors W
  obtain ⟨k, rfl⟩ : ∃ l : ∀ i, V i ⟶ Y i, p ≫ piMap l = k := by
    choose l hl using fun n => (bij n fun i => (Y i).X n).2 (k.f n)
    have this (n m) : (fun i => l n i ≫ (Y i).d n m) = fun i => (V i).d n m ≫ l m i := (bij _ _).1 (by
      have := k.comm n m
      rw [← hl, ← hl] at this
      exact this.trans (p.comm_assoc n m (CoefficientChange.piHom _ _ (l m))).symm)
    exact ⟨fun i => ⟨fun n => l n i, fun n m _ => congrFun (this n m) i⟩, HomologicalComplex.hom_ext _ _ hl⟩
  choose a ha using fun n m => (bij n fun i => (Y₂ i).X m).2 (H.hom n m)
  have h0 (n m) (r : ¬(ComplexShape.up ℤ).Rel m n) : a n m = 0 := (bij _ _).1 ((ha n m).trans (H.zero n m r))
  have h1 (n) : (fun i => (k i ≫ g i).f n) = fun i => dNext n (a · · i) + prevD n (a · · i) + 0 := (bij _ _).1 (by
    have e1 : dNext n H.hom = p.f n ≫ CoefficientChange.piHom _ _ fun i => dNext n (a · · i) :=
      congr(W.d n _ ≫ $(ha ((ComplexShape.up ℤ).next n) n)).symm.trans (p.comm_assoc n _ (CoefficientChange.piHom _ _ (a _ n))).symm
    have e2 : prevD n H.hom = p.f n ≫ CoefficientChange.piHom _ _ fun i => prevD n (a · · i) :=
      congr($(ha n ((ComplexShape.up ℤ).prev n)) ≫ (pi Y₂).d _ n).symm
    have := H.comm n
    rw [e1, e2] at this
    exact this)
  choose l hl using fun i => h i _ (k i) ⟨⟨(a · · i), fun n m r => congrFun (h0 n m r) i, fun n => congrFun (h1 n) i⟩⟩
  exact ⟨p ≫ piMap l, ⟨(htpy_piMap hl).some.compLeft p⟩⟩

theorem rankAt_piMap {x : (∀ i, A i) →+* R} {f : ∀ i, Y i ⟶ Y₁ i} {u : ∀ i, A i} (hu : IsUnit (x u)) {𝔞 : Ideal (∀ i, A i)} (fg : 𝔞.FG)
    (le : 𝔞 ≤ RingHom.ker x) {n : ℤ} {r : ℕ} (h : ∀ i, u i ≠ 0 → RankAt (Ideal.Quotient.mk (𝔞.map (Pi.evalRingHom A i))) (f i) n r) :
    RankAt x (piMap f) n r := by
  have this (i) : ∃ (a : (Y i).X n ⟶ (Y₁ i).X (n - 1)) (b : (Y i).X (n + 1) ⟶ (Y₁ i).X n) (s : (Y i).X n ⟶ .of (A i) (Fin r → A i)) (t : _),
      u i • (f i).f n - a ≫ (Y₁ i).d _ _ - (Y i).d _ _ ≫ b - s ≫ t ∈
        𝔞.map (Pi.evalRingHom A i) • (⊤ : Submodule (A i) ((Y i).X n ⟶ (Y₁ i).X n)) := by
    by_cases e : u i = 0
    · exact ⟨0, 0, 0, 0, by simp [e]⟩
    obtain ⟨c, hc, a, b, s, t, k⟩ := h i e
    obtain ⟨v, hv⟩ := hc.dvd (a := Ideal.Quotient.mk _ (u i))
    obtain ⟨v, rfl⟩ := Ideal.Quotient.mk_surjective v
    rw [← map_mul, Ideal.Quotient.eq] at hv
    rw [Ideal.mk_ker] at k
    refine ⟨v • a, v • b, v • s, t, ?_⟩
    convert add_mem (Submodule.smul_mem _ v k) (Submodule.smul_mem_smul hv (Submodule.mem_top (x := (f i).f n))) using 1
    simp only [Linear.smul_comp, Linear.comp_smul]
    module
  choose a b s t k using this
  exact CoefficientChange.rankAt_pi_iff.2 ⟨u, hu, a, b, s, t, Submodule.smul_mono_left le (CoefficientChange.pi_mem fg _ k)⟩

variable (Y) in
theorem Lift.exists_eval (i : I) : ∃ L : Lift (Pi.evalRingHom A i) (pi Y) (Y i), ∀ f, L.map (piEnd Y f) = f i := by
  classical
  have key (n) (P : ModuleCat.{0} (A i)) (g : (∀ i, (Y i).X n) →ₛₗ[Pi.evalRingHom A i] P) :
      ∃ k : (Y i).X n →ₗ[A i] P, ∀ y, k (y i) = g y := by
    have k (a : A i) (v : ∀ i, (Y i).X n) : g (Pi.single i (a • v i)) = a • g v := by
      have : Pi.single i (a • v i) = (Pi.single i a : ∀ i, A i) • v := by
        ext j; rcases eq_or_ne j i with rfl | h <;> simp [*]
      simp [this, g.map_smulₛₗ]
    exact ⟨⟨⟨fun m => g (Pi.single i m), by simp [Pi.single_add]⟩, fun a m => by simpa using k a (Pi.single i m)⟩,
      fun v => by simpa using k 1 v⟩
  obtain ⟨L, -, h⟩ := CoefficientChange.exists_lift (φ := Pi.evalRingHom A i) (Y := pi Y) (Y' := Y i)
    (fun _ => ⟨⟨fun y => y i, fun _ _ => rfl⟩, fun _ _ => rfl⟩) (fun _ _ _ => rfl)
    (fun n => top_unique fun y _ => Submodule.subset_span (Function.surjective_eval (β := fun i => (Y i).X n) i y)) key
  exact ⟨L, fun f => (h _ _).2 fun _ _ => rfl⟩

theorem Lift.exists_toPi {Z : Cx B} {φ : ∀ i, B →+* A i} (L : ∀ i, Lift (φ i) Z (Y i)) :
    ∃ M : Lift (RingHom.pi φ) Z (pi Y), ∀ f, M.map f = piEnd Y fun i => (L i).map f := by
  let C : Coeff (RingHom.pi φ) :=
    { F := Functor.pi' (fun i => (L i).C.F) ⋙ piMod
      additive := ⟨fun {_ _ f g} => congrArg (CoefficientChange.piHom _ _) (funext fun i => (L i).C.F.map_add (f := f) (g := g))⟩
      smul a f := congrArg (CoefficientChange.piHom _ _) (funext fun i => (L i).C.smul a f)
      unit := ⟨piMod.mapIso (Pi.isoMk fun i => (L i).C.unit.some)⟩ }
  exact ⟨⟨C, piMap fun i => (L i).e.hom, piMap fun i => (L i).e.inv, congrArg piMap (funext fun i => (L i).e.hom_inv_id),
    congrArg piMap (funext fun i => (L i).e.inv_hom_id)⟩, fun _ => rfl⟩

theorem Lift.exists_const (I : Type) (Z : Cx B) :
    ∃ L : Lift (Pi.constRingHom I B) Z (pi fun _ : I => Z), ∀ f, L.map f = piEnd _ fun _ => f := by
  obtain ⟨L, hL⟩ := Lift.exists_of_iso (.refl Z)
  obtain ⟨M, hM⟩ := Lift.exists_toPi fun _ : I => L
  exact ⟨M, fun f => (hM f).trans (congrArg _ (funext fun _ => hL f))⟩

theorem Lift.exists_pi (σ : J → I) {φ : ∀ j, A (σ j) →+* A' j} (L : ∀ j, Lift (φ j) (Y (σ j)) (Y' j)) :
    ∃ M : Lift (RingHom.pi fun j => (φ j).comp (Pi.evalRingHom A (σ j))) (pi Y) (pi Y'),
      ∀ f, M.map (piEnd Y f) = piEnd Y' fun j => (L j).map (f (σ j)) := by
  choose E hE using Lift.exists_eval Y
  choose N hN using fun j => (E (σ j)).exists_comp (L j)
  obtain ⟨M, hM⟩ := Lift.exists_toPi N
  exact ⟨M, fun f => by simp only [hM, hN, hE]⟩

variable {C : I → Type} [∀ i, CommRing (C i)] {φ : ∀ i, A i →+* C i} {x : (∀ i, A i) →+* R} {y : (∀ i, C i) →+* R}

variable (φ x y) in
structure Descends : Prop where
  surj : ∀ i, Function.Surjective (φ i)
  eq : ∀ a, x a = y fun i => φ i (a i)
  fg : ∃ 𝔞 : Ideal (∀ i, A i), 𝔞.FG ∧ 𝔞 ≤ RingHom.ker x ∧ ∀ i, RingHom.ker (φ i) ≤ 𝔞.map (Pi.evalRingHom A i)

theorem Descends.rankAt (D : Descends φ x y) [∀ i n, Module.Projective (A i) ((Y i).X n)] {f : ∀ i, Y i ⟶ Y₁ i} {n : ℤ} {r : ℕ}
    (h : RankAt y (piMap fun i => (tens (φ i)).cx.map (f i)) n r) : RankAt x (piMap f) n r := by
  obtain ⟨c, u, a, b, s, t, k⟩ := CoefficientChange.rankAt_pi_iff.1 h
  obtain ⟨𝔞, fg, le, ker⟩ := D.fg
  let Φ := RingHom.pi fun i => (φ i).comp (Pi.evalRingHom A i)
  have sΦ : Function.Surjective Φ := Function.Surjective.piMap D.surj
  obtain ⟨c, rfl⟩ := sΦ c
  choose a' ha using fun i => CoefficientChange.tens_surjective (D.surj i) (a i)
  choose b' hb using fun i => CoefficientChange.tens_surjective (D.surj i) (b i)
  choose s' hs using fun i => CoefficientChange.tens_surjective (D.surj i) (s i ≫ (CoefficientChange.free (tens (φ i)) r).inv)
  choose t' ht using fun i => CoefficientChange.tens_surjective (D.surj i) ((CoefficientChange.free (tens (φ i)) r).hom ≫ t i)
  let g : (∀ i, (Y i).X n ⟶ (Y₁ i).X n) →ₛₗ[Φ] ∀ i, (tens (φ i)).F.obj ((Y i).X n) ⟶ (tens (φ i)).F.obj ((Y₁ i).X n) :=
    ⟨⟨fun v i => CoefficientChange.hom (tens (φ i)) (v i), fun v w => funext fun i => map_add _ (v i) (w i)⟩,
      fun a v => funext fun i => (tens (φ i)).smul (a i) (v i)⟩
  refine CoefficientChange.rankAt_pi_iff.2 ⟨c, by rw [D.eq]; exact u, a', b', s', t', CoefficientChange.mem_of_map g (J := RingHom.ker y)
    (sΦ.forall.2 fun a ha => ⟨a, (D.eq a).trans ha, rfl⟩) (Function.Surjective.piMap fun i => CoefficientChange.tens_surjective (D.surj i))
    (fun m hm => ?_) (Set.mem_of_eq_of_mem (funext fun i => ?_) k)⟩
  · exact Submodule.smul_mono_left le (CoefficientChange.pi_mem fg _ fun i => CoefficientChange.mem_of_range (fg.map _) _ fun v =>
      Submodule.smul_mono_left (ker i) (CoefficientChange.tens_ker (D.surj i) _ (congrFun hm i) v))
  have : (tens (φ i)).F.map (s' i) ≫ (tens (φ i)).F.map (t' i) = s i ≫ t i := by
    rw [hs, ht]; exact congrArg (s i ≫ ·) ((CoefficientChange.free (tens (φ i)) r).inv_hom_id_assoc (t i))
  refine (CoefficientChange.hom_defect (tens (φ i)) ..).trans ?_
  rw [this, ha, hb]; rfl

theorem Descends.riesz (D : Descends φ x y) [∀ i n, Module.Projective (A i) ((Y i).X n)] {Z : ∀ i, Cx (C i)}
    (L : ∀ i, Lift (φ i) (Y i) (Z i)) (hL : ∀ i, (L i).C = tens (φ i)) {z : ∀ i, End (Y i)}
    (h : Riesz y (piEnd Z fun i => (L i).map (z i))) : Riesz x (piEnd Y z) := by
  have key (f : ∀ i, End (Y i)) {n r} (h : RankAt y (piEnd Z fun i => (L i).map (f i)) n r) : RankAt x (piEnd Y f) n r := by
    have e (i) (f : Y i ⟶ Y i) : (L i).e.hom ≫ ((L i).e.inv ≫ (L i).C.cx.map f ≫ (L i).e.hom) ≫ (L i).e.inv = (L i).C.cx.map f := by simp
    have := (congrArg (fun g => RankAt y (piMap g) n r) (funext fun i => e i (f i))).mp
      ((h.postcomp (piMap fun i => (L i).e.inv)).precomp (piMap fun i => (L i).e.hom))
    exact D.rankAt ((congrArg (fun E : ∀ i, Coeff (φ i) => RankAt y (piMap fun i => (E i).cx.map (f i)) n r) (funext hL)).mp this)
  let Φ := RingHom.pi fun i => (φ i).comp (Pi.evalRingHom A i)
  obtain ⟨M, hM⟩ : ∃ M : Lift Φ (pi Y) (pi Z), ∀ f, M.map (piEnd Y f) = piEnd Z fun i => (L i).map (f i) := Lift.exists_pi id L
  replace key (f : End (pi Y)) {n r} (h : RankAt y (M.map f) n r) : RankAt x f n r := by
    obtain ⟨f, rfl⟩ : ∃ g, piEnd Y g = f := piMap_surjective f
    exact key f (hM f ▸ h)
  rw [← hM] at h
  intro n
  obtain ⟨m, ⟨r, hr⟩, Q, u, k⟩ := h n
  obtain ⟨Q, rfl⟩ := map_surjective Φ (Function.Surjective.piMap D.surj) Q
  rw [coeff_map] at u
  exact ⟨m, ⟨r, key _ (by rwa [map_pow])⟩, Q, by rw [D.eq]; exact u, key _ (by rwa [map_mul, map_pow, M.map_aeval])⟩

end ArtinAllFields.OperatorCalculus
