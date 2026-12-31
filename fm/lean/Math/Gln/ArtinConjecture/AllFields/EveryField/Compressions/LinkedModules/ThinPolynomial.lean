import Gln.ArtinConjecture.AllFields.EveryField.Compressions.LinkedModules.Linkage.Defs
import Gln.ArtinConjecture.AllFields.EveryField.Compressions.LinkedModules.Linkage.FrameComplexes
import Gln.ArtinConjecture.AllFields.EveryField.Compressions.JetComparison.GermDescent
import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Purity.Clear
noncomputable section
namespace ArtinAllFields.EF.Rat.LinkedModules
open Gal RankInduction₂ RankInduction₂.Purity₃ RankInduction₂.Purity₃.TowerConstituents IsLocalRing ModuleLinkage
open Pat (OO)
open ModuleAnnihilators (evA)
variable {p : ℕ} [Fact p.Prime] {W : Type} [CommRing W] [IsScal p W] [Algebra ℤ_[p] W] {D : Setting p} {A : D.Cls} {n b : ℕ} {S : D.K.Lev} {𝔱 : ComplexChoices W D}
  {𝔞 : LevelAlphabet 𝔱 S} {𝔶 𝔷 𝔮 : Ideal (𝒰 (OO W) D.K n)}
seal Frame.cx Frame.op rep ComplexChoices.crit ComplexChoices.comp Frame.ord

namespace ModuleLinkage
variable {U R K L L' : Type} [CommRing U] [CommRing R] [Field K]

theorem exists_gen {J : Ideal U} [J.IsPrime] (f : U →+* R) (l : J ≤ RingHom.ker f) (u : ∀ a ∉ J, IsUnit (f a)) : ∃ ψ : _ →+* R, ψ.comp (gen J) = f :=
  ⟨IsLocalization.lift (M := nonZeroDivisors _) (g := Ideal.Quotient.lift J f l) (by
    rintro ⟨⟨a⟩, m⟩; exact u a fun h => nonZeroDivisors.ne_zero m (Ideal.Quotient.eq_zero_iff_mem.2 h)), by rw [gen, ← RingHom.comp_assoc, IsLocalization.lift_comp]; rfl⟩

theorem exists_field (Y : Ideal U) [Y.IsPrime] (ch : CharZero (FractionRing (U ⧸ Y))) : ∃ (K : Type) (_ : Field K) (_ : CharZero K) (s : U →+* K), RingHom.ker s = Y ∧
    ∀ (R : Type) [CommRing R] [IsLocalRing R] (x : U →+* R) (m : ℕ), (maximalIdeal R).comap x = Y → Y ^ m ≤ RingHom.ker x →
      ∃ J ≤ maximalIdeal R, J ^ m = ⊥ ∧ ∃ ψ : K →+* R ⧸ J, ψ.comp s = (Ideal.Quotient.mk J).comp x :=
  ⟨FractionRing (U ⧸ Y), inferInstance, ch, gen Y, ker_gen Y, fun _ _ _ x m e l => ⟨Y.map x, Ideal.map_le_of_le_comap e.ge, by rwa [← Ideal.map_pow, Ideal.map_eq_bot_iff_le_ker],
    exists_gen _ (fun _ m => Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_map_of_mem x m)) fun a m => IsUnit.map (x := x a) (Ideal.Quotient.mk _) (by_contra fun n => m (e.le n))⟩⟩

theorem thin_of {O : Type*} [Ring O] {Y : ArtinAllFields.OperatorCalculus.Cx R} {j} {c : Vec Y j} {ρ : O →+* CategoryTheory.End Y} {o : L → O} {val : O → R} (k : ∀ T, coef c (ρ T) = val T) {P : Subring O}
    (ra : ∀ T ∈ P, ρ T ∈ (evA R fun l => ρ (o l)).range) {x : U →+* R} {f : Pol U L} {v} (hv : v = form c fun l => ρ (o l))
    (h : ∃ α β, ∀ y z, v (y * mp x f * z) = v (y * α) * v (β * z)) : ((f.coeff.mapDomain (FreeMonoid.lift o)).sum fun T a => x a * val T) = v (mp x f) ∧
      Thin P val ((f.coeff.mapDomain (FreeMonoid.lift o)).mapRange x x.map_zero) := by
  have e {y z y' z'} (a : (evA R fun l => ρ (o l)) y' = ρ y) (b : (evA R fun l => ρ (o l)) z' = ρ z) :
      ((f.coeff.mapDomain (FreeMonoid.lift o)).sum fun T a => x a * val (y * T * z)) = v (y' * mp x f * z') := by
    rw [Finsupp.sum_mapDomain_index (by simp) (by simp [add_mul]), sum_eq ρ o k, hv]
    exact congrArg (coef c) (by rw [AlgHom.toLinearMap_apply, map_mul, map_mul, a, b, ModuleAnnihilators.evalAlgHom_apply₃, ev_mp]; rfl)
  have one : (evA R fun l => ρ (o l)) 1 = ρ 1 := by rw [map_one, map_one]
  refine ⟨by simpa only [one_mul, mul_one] using e one one, fun y hy z hz => ?_⟩
  obtain ⟨⟨_, a⟩, _, b⟩ := And.intro (ra y hy) (ra z hz)
  obtain ⟨α, β, h⟩ := h
  simp only [Finsupp.sum_mapRange_index, zero_mul, implies_true]
  rw [e a b, e one one, e a one, e one b, h, h, h, h]; ring

def units (s : U →+* K) (θ : L → K) (𝔷 : Ideal U) [𝔷.IsPrime] : Submonoid (Pol K L) := ((𝔷.primeCompl.map s).comap (ev s θ)).map (mp s)

theorem exists_unit {s : U →+* K} {θ : L ⊕ L' → K} {𝔷 : Ideal U} [𝔷.IsPrime] {θ' : L → _} (sp : ∀ l, IsFractionSpecialization s (gen 𝔷) (θ (.inl l)) (θ' l)) {M : GeometricPointModule K (L ⊕ L')}
    (h : ¬ (left M (M.g.comp s)).ker ≤ kerOf (gen 𝔷) θ') : ∃ f ∈ units s θ 𝔷, f ∈ M.ker := by
  obtain ⟨f, m, ne⟩ := SetLike.not_le_iff_exists.1 h
  obtain ⟨a, c, n, -, e, e'⟩ := IsFractionSpecialization.ev (g := s) (s := gen 𝔷) (fun r => .of r) sp f
  refine ⟨_, ⟨ev (.id U) (fun l => X U (.inl l)) (algebraMap U _ c * f), ⟨a, fun z => mul_ne_zero n ne (e'.trans (ThetaCoefficients.gen_eq_zero.2 z)), ?_⟩, rfl⟩, ?_⟩
  · rw [ev_ev, map_mul, ev_C]; simp only [ev_X]; exact e.symm
  · rw [RingHom.mem_ker, ev_mp, ev_ev]; simp only [ev_X]; exact Ideal.mul_mem_left _ _ m

theorem rels {T : Type} [CommRing T] (d : T →+* U) (s : U →+* K) {x : U →+* R} {O : Type*} [Ring O] {Y : ArtinAllFields.OperatorCalculus.Cx R} {j} {c : Vec Y j} {ρ : O →+* CategoryTheory.End Y}
    (o : L ⊕ L' → O) {val : O → R} (k : ∀ T, coef c (ρ T) = val T) (t : L' → T) (sc : ∀ h, X R (.inr h) - algebraMap _ _ (x.comp d (t h)) ∈ ann (form c fun l => ρ (o l))) :
    ∃ E : Set (Pol U (L ⊕ L')), (∀ f ∈ E, mp x f ∈ ann (form c fun l => ρ (o l))) ∧ (∀ h, X K (.inr h) - algebraMap _ _ (s.comp d (t h)) ∈ (TwoSidedIdeal.span (mp s '' E)).asIdeal) ∧
      ∀ M : GeometricPointModule K _, (TwoSidedIdeal.span (mp s '' E)).asIdeal ≤ M.ker → ∀ f : Pol T L,
        (∀ y z, ((y * f * z).coeff.sum fun w a => x.comp d a * val (FreeMonoid.lift (fun l => o (.inl l)) w)) = 0) → f ∈ (left M ((M.g.comp s).comp d)).ker := by
  have mem {f} (m : mp x f ∈ ann (form c fun l => ρ (o l))) : mp s f ∈ (TwoSidedIdeal.span (mp s '' {f | mp x f ∈ ann (form c fun l => ρ (o l))})).asIdeal :=
    TwoSidedIdeal.subset_span ⟨f, m, rfl⟩
  refine ⟨{f | mp x f ∈ ann (form c fun l => ρ (o l))}, fun _ => id, fun h => ?_, fun M le f z => ?_⟩
  · have e {R : Type} [CommRing R] (x : U →+* R) : mp x (X U (.inr h : L ⊕ L') - algebraMap U _ (d (t h))) = X R (.inr h) - algebraMap R _ (x.comp d (t h)) := by
      rw [map_sub, mp, ev_X, ev_C]; rfl
    rw [← e]; exact mem (by rw [e]; exact sc h)
  · have := le (mem (f := ev d (fun l => X U (.inl l)) f) (by
      simp only [mp, ev_ev, ev_X]
      refine mem_ann _ t sc fun y y' => Eq.trans (show coef c (ev _ _ _) = _ from ?_) (z y y')
      have := sum_eq ρ (fun l => o (.inl l)) k (x.comp d) (y * f * y') 1 1
      simp only [map_one, one_mul, mul_one] at this
      simp only [this, ev_ev, ev_X, RingHom.id_comp]))
    simpa only [RingHom.mem_ker, ev_mp, ev_ev, ev_X] using this

theorem support_mem {O : Type*} [Ring O] {o : L → O} {P : Subring O} (h : ∀ l, o l ∈ P) (f : FreeMonoid L →₀ U) : ∀ T ∈ (f.mapDomain (FreeMonoid.lift o)).support, T ∈ P := fun T m => by
  obtain ⟨w, rfl⟩ := Finsupp.mem_range_of_mapDomain_ne_zero (Finsupp.mem_support_iff.1 m)
  exact FreeMonoid.recOn w P.one_mem fun l w ih => by rw [map_mul]; exact P.mul_mem (h l) ih

theorem sum_char {O : Type*} [Ring O] {B : Type} [Ring B] [Algebra R B] {v : B →ₗ[R] R} (ρ : O →+* B) (o : L → O) {val : O → R} (k : ∀ T, v (ρ T) = val T) (r : R →+* K)
    (one : r (val 1) = 1) (mul : ∀ l T, r (val (T * o l)) = r (val T) * r (val (o l))) {g : U →+* R} {f : Pol U L} :
    r (f.coeff.sum fun w a => g a * val (FreeMonoid.lift o w)) = ev (r.comp g) (fun l => r (val (o l))) f := by
  have := sum_eq ρ o k g f 1 1
  simp only [map_one, one_mul, mul_one] at this
  rw [this, ← ev_mp, ← char_eq ρ o k r one mul, ModuleAnnihilators.evalAlgHom_apply₃, ev_mp]; rfl

variable (G : 𝔞.Generic A 𝔶 b)
include G

theorem frac (l) : ∃ a, ∃ c ∉ hecke ((blk D b).locus 𝔶 S), (𝔱.fr n S).Th (hecke (Cond.locus {} 𝔶 S)) (𝔞.op n l) a c :=
  have r := G.toReady
  have := TowerConstituents.noeth r
  r.line.defAt (Z := 𝔞.set n) (deep r) (nice r).prime (nice r).ge (Set.forall_mem_range.2 (𝔞.letter n))
    ((JetComparison.inner r.unob).smooth r.base r.level r.unob (r.unob.at_of_std std) rfl).1 (ops_mem 𝔞 (.inl l))

theorem exists_line (g : 𝕋 (OO W) D.K n →+* K) (k : RingHom.ker g = hecke ((blk D b).locus 𝔶 S)) : ∃ e val, (𝔱.fr n S).CutsOutRankOneEigenmodule ((𝔱.fr n S).ord 𝔱.𝔫) g e val ∧
    (∀ T ∈ e.support, T ∈ (𝔱.fr n S).polys ∅) ∧ ∀ {l a c}, (𝔱.fr n S).Th (hecke (Cond.locus {} 𝔶 S)) (𝔞.op n l) a c → g c * val (𝔞.op n l) = g a := by
  obtain ⟨_, -, e, su, o⟩ := G.lineY
  obtain ⟨φ, rfl⟩ := exists_gen g k.ge fun a m => .mk0 _ fun z => m (k.le z)
  exact ⟨_, _, o.map φ, fun T m => su T (Finsupp.support_mapRange m), fun {l _ _} h => (φ.map_mul _ _).symm.trans (congrArg φ
    (ThetaCoefficients.th_mono (Z := 𝔞.set n) (deep G.toReady) G.line G.lineY (Ideal.comap_mono (JetComparison.sheet_le G.unob)) (Set.forall_mem_range.2 (𝔞.letter n)) (ops_mem 𝔞 (.inl l)) h))⟩

theorem val_mem_iff [IsLocalRing R] {g : 𝕋 (OO W) D.K n →+* R} {val} (k : (maximalIdeal R).comap g = hecke ((blk D b).locus 𝔶 S)) (h : IsComp 𝔱 n b S (𝔞.set n) g val)
    (f : Pol (𝕋 (OO W) D.K n) 𝔞.L) : (f.coeff.sum fun w a => g a * val (FreeMonoid.lift (𝔞.op n) w)) ∈ maximalIdeal R ↔ f ∈ 𝔞.P 𝔶 ((blk D b).locus 𝔶 S) := by
  rw [← ker_residue] at k
  have inn := JetComparison.inner (b := b) G.unob
  have := inn.prime
  obtain ⟨e, θ, o, su, th⟩ := exists_line G ((residue R).comp g) k
  obtain rfl := ThetaCoefficients.unique o su h.ord
  obtain ⟨c, v, -⟩ := exists_vec h.on.choose_spec.2
  have kg := ker_gen ((blk D b).locus 𝔶 S)
  rw [← residue_eq_zero_iff, sum_char _ (𝔞.op n) v (residue R) (ThetaCoefficients.val_one o.has) fun l => ModuleLinkage.val_mul 𝔞 o su (.inl l)]
  refine SetLike.ext_iff.1 (IsFractionSpecialization.kerOf_eq (f := (residue R).comp g) (f' := (gen ((blk D b).locus 𝔶 S)).comp (data (OO W) D.K n).toRingHom) (g := (residue R).comp g)
    (fun r => .of r) (fun l => ?_) (k.trans (congrArg hecke kg.symm)) fun _ => Ne.isUnit) f
  obtain ⟨a, c, m, t⟩ := frac G l
  exact ⟨a, c, fun z => m (kg.le z), .all _, th t, (fine inn.toNice (inn.ge.trans kg.ge) kg.le).spec G.toReady (thU t)⟩

end ModuleLinkage

theorem LinkedAt.linked {M} (h : LinkedAt 𝔞 𝔶 b M) : Linked 𝔞 𝔶 b M := by
  obtain ⟨o, R, _, _, g, val, k, ⟨m, z⟩, c, h⟩ := h
  exact ⟨o, m, fun f K => h f (K R g val k z c)⟩

theorem apart_of_at (G : 𝔞.Generic A 𝔶 b) (N : Nice ((blk D b).locus 𝔶 S) 𝔷 𝔶) (h : ∀ M, LinkedAt 𝔞 𝔶 b M → ¬ Meets 𝔞 𝔶 M 𝔷) (l : 𝔮 ≤ 𝔷) :
    Apart 𝔱 n b S (𝔞.set n) ((blk D b).locus 𝔶 S) 𝔮 := fun m => by
  have inn := JetComparison.inner (b := b) G.unob
  have r := G.toReady
  have := inn.prime
  have := N.prime
  obtain ⟨K, _, _, s, ks, lift⟩ := exists_field ((blk D b).locus 𝔶 S) (charZero_gen inn.char)
  obtain ⟨e, θ, o, su, th⟩ := exists_line G (s.comp (data (OO W) D.K n).toRingHom) (congrArg hecke ks)
  have sp (l) : IsFractionSpecialization s (gen 𝔷) (θ (𝔞.op n l)) (𝔞.val 𝔶 (gen 𝔷) l) := by
    obtain ⟨a, c, m, t⟩ := frac G l
    rw [mul_left_cancel₀ (fun z => m (ks.le z)) ((th t).trans ((fine inn.toNice (inn.ge.trans ks.ge) ks.le).spec r (thU t)).symm)]
    exact val_specialization_of_ker_le r { N with ge := inn.ge.trans N.ge } (.id _) (s := s) (s' := gen 𝔷) (inn.ge.trans ks.ge) (ks.le.trans (N.ge.trans (ker_gen _).ge)) (ker_gen _).le l
  have fx : fixed (OO W) n b S ≤ hecke ((blk D b).locus 𝔶 S) := RankInduction₂.Purity₃.fixed_le.trans (Ideal.comap_mono (G.unob.nice (G.unob.at_of_std JetComparison.std_blk)).ge)
  obtain ⟨_, ⟨f, ⟨t, ht, eq⟩, rfl⟩, H⟩ := generic 𝔞 (g := s.comp (data (OO W) D.K n).toRingHom) (fx.trans (congrArg hecke ks).ge) (deep r) G.fits o su
    (units s (fun l => θ (𝔞.ops n l)) 𝔷)
  refine ⟨(f ^ (m + 1)).coeff.mapDomain (FreeMonoid.lift (𝔞.ops n)), t ^ (m + 1), fun z => ht (this.mem_of_pow_mem _ (l z)), support_mem (ops_mem 𝔞) _, fun R _ _ x val pt ke C => ?_⟩
  have := C.pt.art
  have un {a} (n : a ∉ (blk D b).locus 𝔶 S) : IsUnit (x a) := by_contra fun z => n (pt.le z)
  obtain ⟨J, le, nil, ψ, eψ⟩ := lift R x m pt ke
  obtain ⟨e', su', o'⟩ := C.on
  obtain ⟨c, k, pr⟩ := exists_vec o'
  obtain ⟨_, ⟨q, rfl⟩, pr⟩ := pr _ fun T m => mem_range 𝔞 _ _ T (su' T m)
  obtain ⟨E, rel, sc, kill⟩ := ModuleLinkage.rels (data (OO W) D.K n).toRingHom s (x := x) (𝔞.ops n) k (fun h => (uT _ _ n).rev h.1.1 h.2) (scal 𝔞 k o'.1)
  have cu := H _ sc fun M l oc => exists_unit sp <| h (left M (M.g.comp s))
    ⟨⟨(RingHom.ker_comp_of_injective _ M.g.injective).trans ks, oc _ (RingHom.comp_assoc ..).symm⟩, R, _, _, x.comp (data (OO W) D.K n).toRingHom, val, congrArg hecke pt,
      ⟨m, (x.map_pow _ _).symm.trans (ke (Ideal.pow_mem_pow (Ideal.mem_comap.1 (fx (Ideal.mem_sup_right (Ideal.mem_span_singleton_self _)))) m))⟩, C, kill M l⟩
  obtain ⟨_, fin⟩ := 𝔱.isFin (deep r) G.fits _ (.tail _ (.head _))
  obtain ⟨⟨_, be⟩, -⟩ := perf (x.comp (data (OO W) D.K n).toRingHom) (deep r) fin
  obtain ⟨one, thin⟩ := cu.thin be (map_natCast x p ▸ un inn.char) rel le nil eψ
    (fun _ _ ψ φ e => ⟨_, _, lies (𝔞.ops n) (by rw [← RingHom.comp_assoc, e, RingHom.comp_assoc]), lies (𝔞.ops n) rfl⟩) (fun ψ e => by
      have o := o.map ψ
      rw [← RingHom.comp_assoc, e, RingHom.comp_assoc] at o
      have su := fun T m => su T (Finsupp.support_mapRange (hf := ψ.map_zero) m)
      have u := ThetaCoefficients.unique o su C.ord
      rw [← u] at o
      rw [show (fun l => ψ (θ (𝔞.ops n l))) = _ from funext fun l => congrFun u.symm _]
      exact char_eq _ (𝔞.ops n) k (residue R) (ThetaCoefficients.val_one o.has) (ModuleLinkage.val_mul 𝔞 o su)) pr eq.symm (un fun z => ht (N.ge z))
  exact (thin_of k (mem_range 𝔞 _ _) rfl thin).imp_left fun e => by rwa [e]

theorem apart_of (G : 𝔞.Generic A 𝔶 b) (N : Nice ((blk D b).locus 𝔶 S) 𝔷 𝔶) (h : ∀ M, Linked 𝔞 𝔶 b M → ¬ Meets 𝔞 𝔶 M 𝔷) (l : 𝔮 ≤ 𝔷) :
    Apart 𝔱 n b S (𝔞.set n) ((blk D b).locus 𝔶 S) 𝔮 := apart_of_at G N (fun M k => h M k.linked) l

end ArtinAllFields.EF.Rat.LinkedModules
