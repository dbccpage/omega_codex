import Gln.ArtinConjecture.AllFields.Complexes.KroneckerClass.Euler
import Gln.ArtinConjecture.AllFields.Complexes.KroneckerClass.RestrictionOfScalars
import Gln.ArtinConjecture.AllFields.Complexes.KroneckerClass.Basic
import Gln.ArtinConjecture.AllFields.Complexes.KroneckerClass.Affine.DirectSum
import Gln.ArtinConjecture.AllFields.Complexes.KroneckerClass.Affine.Monic.TorusCycle
set_option linter.unusedSectionVars false
noncomputable section
namespace ArtinAllFields.SphereSpectrum.PerfectRings.AdelicHalfLine
open ArtinSoluble.Z.K (Af Pl cob CMTypeData Witt)
open ArtinSoluble.Z.K.Ad (boxGrp mem_box)
open Kron
variable {E k Z J J' : Type} [Field E] [NumberField E] [Field k] [AddCommGroup Z] [TopologicalSpace Z] [IsTopologicalAddGroup Z]
  [Fintype J] [DecidableEq J] [Fintype J'] [DecidableEq J'] {p n : ℕ}

def cos (B : AddSubgroup Z) (y : Z) : Set Z := (· - y) ⁻¹' B

lemma cos_tr {B : AddSubgroup Z} {a y y' : Z} (h : y' - (a + y) ∈ B) : (a + ·) '' cos B y = cos B y' := by
  ext z
  rw [Set.image_add_left]
  show -a + z - y ∈ B ↔ z - y' ∈ B
  rw [← add_mem_cancel_right (y := z - y') h, show -a + z - y = z - y' + (y' - (a + y)) by abel]

lemma test_cos {B : AddSubgroup Z} (h : IsTest .univ (B : Set Z)) (y) : IsTest .univ (cos B y) :=
  AffineCocycles.test_preimage (Homeomorph.subRight y).isHomeomorph (Set.subset_univ _) h

lemma tor_zero {G : Type} [AddCommGroup G] (e : G →+ Z) (c : List G → Set Z → k) (g : List G → Z → k) (d : ∀ s, IsDist .univ (c s))
    {B : AddSubgroup Z} (tB : IsTest .univ (B : Set Z)) {U} (tU : IsTest .univ U) (hU : ∀ y ∈ U, cos B y ⊆ U)
    (hg : ∀ a y y' s, y' - (e a + y) ∈ B → g (List.map (a + ·) s) y' = g s y)
    (hc : ∀ y a b s, c (a :: b :: s) (cos B y) = cob (g · y) (a :: b :: s))
    (t : Fin (n + 1) → G) (ht : ∀ i, (e (t i) + ·) '' U = U) : MonicAffineCocycles.tor (c · U) t = 0 := by
  have := QuotientAddGroup.discreteTopology tB.isOpen
  have mem (y z) : z ∈ cos B y ↔ (z : Z ⧸ B) = y := QuotientAddGroup.eq_iff_sub_mem.symm
  obtain ⟨S, hS⟩ : ∃ S : Finset (Z ⧸ B), ∀ y : Z, (y : Z ⧸ B) ∈ S ↔ y ∈ U :=
    ⟨(tU.compact.image (QuotientAddGroup.continuous_mk (N := B))).finite_of_discrete.toFinset, fun y =>
      (Set.Finite.mem_toFinset _).trans ⟨fun ⟨z, m, h⟩ => hU z m ((mem _ _).2 h.symm), fun h => ⟨y, h, rfl⟩⟩⟩
  have sum (s) : c s U = ∑ q ∈ S, c s (cos B q.out) := by
    rw [← (d s).biUnion (fun q _ => test_cos tB _) fun q _ q' _ h => Set.disjoint_left.2 fun z a b => h ?_]
    · congr 1; ext z; simp [mem, hS]
    · simpa using ((mem _ _).1 a).symm.trans ((mem _ _).1 b)
  let H : AddSubmonoid G := ⟨⟨{a | ∀ y, e a + y ∈ U ↔ y ∈ U}, fun a b y => by rw [map_add, add_assoc, a, b]⟩, by simp⟩
  have mH (i) : t i ∈ H := fun y => by
    conv_lhs => rw [← ht i]
    exact (add_right_injective _).mem_set_image
  have cs (f : List G → Z ⧸ B → k) (s) : cob (fun s => ∑ q ∈ S, f s q) s = ∑ q ∈ S, cob (f · q) s := by
    induction s generalizing f with
    | nil => simp [cob]
    | cons x s ih => simp only [cob, ih, Finset.sum_sub_distrib]
  refine (MonicAffineCocycles.tor_map _ H.subtype fun i => ⟨t i, mH i⟩).trans (Eq.trans (kuhn_congr fun s l _ => ?_)
    (MonicAffineCocycles.tor_cob (h := fun s : List H => ∑ q ∈ S, g (s.map H.subtype) q.out) (fun a s => ?_) fun i => ⟨t i, mH i⟩))
  · rw [← RestrictionOfScalars.cob_map H.subtype fun s => ∑ q ∈ S, g s q.out, cs, sum]
    rcases s with _ | ⟨a, _ | ⟨b, s⟩⟩
    · simp at l
    · simp at l
    · simp only [List.map, hc]
  · refine (Finset.sum_equiv (Equiv.addLeft (e a : Z ⧸ B)) (QuotientAddGroup.mk_surjective.forall.2 fun y => ?_) fun q _ => ?_).symm
    · exact (hS y).trans ((hS _).trans (a.2 y)).symm
    · rw [← hg a q.out ((e a : Z ⧸ B) + q).out _ ((mem _ _).2 (by simp)), List.map_map, List.map_map]; rfl

section
variable {P : Set (Pl E)} {χ : Eˣ →* k} (κ : Kron p 1 P χ)

def tv (a : J → E) : Vx E J := ((1, ⊤), 0, a)

variable (P) in
def tp : (J → E) →+ J → Af E := (ptHom P).comp (.inr _ _)

lemma allowed_translationVertex {V : Type} (f : V → J → E) (s : List V) : (aff J P χ).allowed (s.map fun v => tv (f v)) :=
  List.forall_mem_map.2 fun _ _ => List.forall_mem_map.2 fun _ _ => by simp [tv, along]

lemma translate_tv (a b : J → E) : Prod.map id (((0, a) : Kron.Rat E J) + ·) (tv b) = tv (a + b) := by simp [tv]

def ct (s : List (J → E)) (U : Set (J → Af E)) : k := κ.c J (s.map tv) U

lemma ct_translate (a : J → E) (s) {U} (t : IsTest .univ U) : ct κ (List.map (a + ·) s) ((tp P a + ·) '' U) = ct κ s U := by
  have := (κ.cocycle J).sym _ (.inr ⟨(0, a), rfl⟩) (s.map tv) U (allowed_translationVertex id s) t
  simp only [one_mul, List.map_map, Function.comp_def, translate_tv, ct] at this ⊢
  exact this

lemma cob_ct_eq_zero (s : List (J → E)) {U} (t : IsTest .univ U) : cob (ct κ · U) s = 0 :=
  (RestrictionOfScalars.cob_map tv (κ.c J · U) s).symm.trans ((κ.cocycle J).closed _ U (allowed_translationVertex id s) t)

variable (null : ∀ (a : Unit → E) U, IsTest .univ U → (tp P a + ·) '' U = U → ct κ [0, a] U = 0)
include null

lemma exists_prim {B : AddSubgroup (Unit → Af E)} (tB : IsTest .univ (B : Set (Unit → Af E))) : ∃ m : (Unit → E) → (Unit → Af E) → k,
    (∀ a y y' b, y' - (tp P a + y) ∈ B → m (a + b) y' = m b y) ∧ ∀ a b y, ct κ [a, b] (cos B y) = m b y - m a y := by
  have add (a b c y) : ct κ [b, c] (cos B y) = ct κ [a, c] (cos B y) - ct κ [a, b] (cos B y) := by
    have := cob_ct_eq_zero κ [a, b, c] (test_cos tB y)
    simp only [cob] at this
    linear_combination this
  have tr {a y y'} (h : y' - (tp P a + y) ∈ B) (b c) : ct κ [a + b, a + c] (cos B y') = ct κ [b, c] (cos B y) := by
    rw [← cos_tr h]; exact ct_translate κ a [b, c] (test_cos tB y)
  let C := (tp P).range ⊔ B
  have hC (y y' : Unit → Af E) : (y' : _ ⧸ C) = y ↔ ∃ a, y' - (tp P a + y) ∈ B := by
    simp [QuotientAddGroup.eq_iff_sub_mem, C, AddSubgroup.mem_sup, ← eq_sub_iff_add_eq', sub_add_eq_sub_sub_swap]
  choose o ho using fun y : Unit → Af E => (hC _ y).1 (QuotientAddGroup.out_eq' (y : _ ⧸ C)).symm
  refine ⟨fun a y => ct κ [o y, a] (cos B y), fun a y y' b h => ?_, fun a b y => add _ _ _ _⟩
  have h1 := ho y
  have h2 := ho y'
  rw [(hC y y').2 ⟨a, h⟩] at h2
  generalize (y : _ ⧸ C).out = r at h1 h2
  have h3 : r - (tp P (a + o y - o y') + r) ∈ B := by
    convert sub_mem (add_mem h h1) h2 using 1
    simp only [map_add, map_sub]; abel
  have := null _ _ (test_cos tB r) (cos_tr h3)
  rw [← tr h2, add_zero, add_sub_cancel] at this
  beta_reduce
  rw [← tr h, add (o y') (a + o y), this, sub_zero]

lemma tor_null (e : Unit ⊕ J' ≃ J) {U} (tU : IsTest .univ U) (t : Fin (n + 1) → J → E) (ht : ∀ i, (tp P (t i) + ·) '' U = U) :
    MonicAffineCocycles.tor (ct κ · U) t = 0 := by
  obtain ⟨V, hV, sub⟩ := compact_open_separated_add_right tU.compact tU.isOpen le_rfl
  obtain ⟨N, N0, hN⟩ := (ArtinSoluble.Z.K.Ad.hasBasis_box 0).mem_iff.1 hV
  let B (I : Type) [Fintype I] : AddSubgroup (I → Af E) := boxGrp I .univ (N : E)
  have tB (I : Type) [Fintype I] : IsTest .univ (B I : Set (I → Af E)) :=
    ⟨ArtinSoluble.Z.K.Ad.isCompact_box _ _, (ArtinSoluble.Z.K.Ad.isClopen_box _ _ (Nat.cast_ne_zero.2 N0)).2, Set.subset_univ _⟩
  have mB (y) : y ∈ B J ↔ (AffineCocycles.split e y).1 ∈ B Unit ∧ (AffineCocycles.split e y).2 ∈ B J' :=
    mem_box.trans ((e.surjective.forall.trans Sum.forall).trans (and_congr mem_box mem_box).symm)
  have hU (y) (m : y ∈ U) : cos (B J) y ⊆ U := fun z h => sub ⟨y, m, z - y, hN h, add_sub_cancel _ _⟩
  clear_value B
  obtain ⟨m, m1, m2⟩ := exists_prim κ null (tB Unit)
  obtain ⟨u, h, hh, pr⟩ := κ.prod Unit J' J e
  let w (a : J → E) := (tv (AffineCocycles.split e a).1, tv (AffineCocycles.split e a).2)
  have al (s) : ((aff Unit P χ).prod (aff J' P χ)).allowed (List.map w s) := by
    constructor <;> rw [List.map_map] <;> exact allowed_translationVertex _ s
  let f (s : List (J → E)) (y : J → Af E) := ct κ (s.map fun a => (AffineCocycles.split e a).2) (cos (B J') (AffineCocycles.split e y).2)
  let m' (s : List (J → E)) (y : J → Af E) := s.head?.elim 0 fun a => m (AffineCocycles.split e a).1 (AffineCocycles.split e y).1
  let h' (s) (y : J → Af E) := h (List.map w s) (cos (B Unit) (AffineCocycles.split e y).1 ×ˢ cos (B J') (AffineCocycles.split e y).2)
  refine tor_zero (tp P) _ (fun s y => (u : ℤ) * m' s y * f s y + h' s y) (fun s => (κ.cocycle J).dist _ (allowed_translationVertex id s)) (tB J) tU hU
    (fun a y y' s r => ?_) (fun y a b s => ?_) t ht
  · have r1 : (AffineCocycles.split e y').1 - (tp P (AffineCocycles.split e a).1 + (AffineCocycles.split e y).1) ∈ B Unit := ((mB _).1 r).1
    have r2 : (AffineCocycles.split e y').2 - (tp P (AffineCocycles.split e a).2 + (AffineCocycles.split e y).2) ∈ B J' := ((mB _).1 r).2
    refine congrArg₂ (· + ·) (congrArg₂ (((u : ℤ) : k) * · * ·) ?_ ?_) ?_
    · cases s with
      | nil => rfl
      | cons b s => exact m1 _ _ _ (AffineCocycles.split e b).1 r1
    · refine Eq.trans ?_ (ct_translate κ (AffineCocycles.split e a).2 _ (test_cos (tB J') _))
      simp only [f, cos_tr r2, List.map_map]; rfl
    · have e1 := hh.sym _ (.inl ⟨_, .inr ⟨(0, (AffineCocycles.split e a).1), rfl⟩, rfl⟩) _ _ (al s)
        ((test_cos (tB _) (AffineCocycles.split e y).1).prod (test_cos (tB _) (AffineCocycles.split e y).2))
      have e2 := hh.sym _ (.inr ⟨_, .inr ⟨(0, (AffineCocycles.split e a).2), rfl⟩, rfl⟩)
        (s.map fun b => (tv ((AffineCocycles.split e a).1 + (AffineCocycles.split e b).1), tv (AffineCocycles.split e b).2)) _
        (by constructor <;> rw [List.map_map] <;> exact allowed_translationVertex _ s)
        ((test_cos (tB _) (AffineCocycles.split e y').1).prod (test_cos (tB _) (AffineCocycles.split e y).2))
      have c1 := cos_tr (a := pt P (0, (AffineCocycles.split e a).1)) r1
      have c2 := cos_tr (a := pt P (0, (AffineCocycles.split e a).2)) r2
      simp only [one_mul, Set.prodMap_image_prod, Set.image_id, c1, c2] at e1 e2
      simp only [List.map_map, Function.comp_def, w, Prod.map_apply, translate_tv, id, h'] at e1 e2 ⊢
      exact e2.trans e1
  · have e1 := pr _ _ _ (al (a :: b :: s)) (test_cos (tB _) (AffineCocycles.split e y).1) (test_cos (tB _) (AffineCocycles.split e y).2)
    have hv : sumVertex e ∘ w = tv := funext fun a => Prod.ext (Prod.ext (Units.ext (by simp [w, tv, sumVertex, sumLinearVertex, AffineCocycles.directSumGL_val]))
      (by simp [w, tv, sumVertex, sumLinearVertex])) (Prod.ext ((AffineCocycles.split (R := E) e).symm_apply_apply 0) ((AffineCocycles.split e).symm_apply_apply a))
    have hs : sumVec e '' cos (B Unit) (AffineCocycles.split e y).1 ×ˢ cos (B J') (AffineCocycles.split e y).2 = cos (B J) y :=
      ((AffineCocycles.split (R := Af E) e).image_symm_eq_preimage _).trans (Set.ext fun z => (mB (z - y)).symm)
    rw [List.map_map, hv, hs, RestrictionOfScalars.cob_map] at e1
    rw [ArtinSoluble.Z.K.cob_add]
    refine e1.trans (congrArg₂ (· + ·) ?_ rfl)
    have cl : cob (f · y) (a :: b :: s) = 0 := (RestrictionOfScalars.cob_map _ (ct κ · _) _).symm.trans (cob_ct_eq_zero κ _ (test_cos (tB J') _))
    rw [cob, sub_eq_zero] at cl
    rw [cob]
    simp only [m', List.head?_cons, Option.elim_some]
    rw [ArtinSoluble.Z.K.cob_mul, ← cl, ← sub_mul, ← mul_sub, ← m2]
    simp only [Fintype.card_unit, mul_one, List.map, List.take, List.drop, List.map_map, f, ct, w, Function.comp_def]

lemma not_monic [CharP k p] (j : J) (hn : n ≠ 0) : ¬ IsMonic P p n (κ.c J) ⊤ := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
  rintro ⟨t, U, tU, ht, h⟩
  obtain ⟨a, rfl⟩ : ∃ a : Fin (n + 1) → J → E, t = fun i => (0, a i) :=
    ⟨fun i => (t i).2, funext fun i => Prod.ext (dotProduct_eq_zero _ fun f => (ht i).1.1 f trivial) rfl⟩
  have := tor_null κ null (((Equiv.ofUnique Unit _).sumCongr (.refl _)).trans (Equiv.sumCompl (· = j))) tU a fun i => (ht i).2
  replace this := (kuhn_map _ tv (κ.c J · U)).symm.trans this
  simp only [tv] at this
  simp [← prod_mk_sum, this] at h

omit null in
lemma monic_of_res {K : Type} [Field K] [NumberField K] [Algebra E K] {d} (b : Module.Basis (Fin d) E K)
    (h : IsMonic (above K P) p n ((RestrictionOfScalars.resKron b P χ κ).c J) ⊤) : IsMonic P p n (κ.c (J × Fin d)) ⊤ := by
  obtain ⟨t, U, tU, ht, h⟩ := h
  have top : RestrictionOfScalars.resSub (J := J) b ⊤ = ⊤ := by simp [RestrictionOfScalars.resSub]
  refine ⟨fun i => resRat b (t i), RestrictionOfScalars.hom b P '' U, RestrictionOfScalars.test_image (RestrictionOfScalars.hom b P).toHomeomorph tU,
    fun i => ⟨top ▸ RestrictionOfScalars.along_res b (ht i).1, ?_⟩, ?_⟩
  · simpa only [Set.image_image, map_add, RestrictionOfScalars.hom_pt] using congrArg (RestrictionOfScalars.hom b P '' ·) (ht i).2
  · simpa only [RestrictionOfScalars.resKron, kuhn, List.map_ofFn, Function.comp_def, RestrictionOfScalars.restrictScalarsVertex_eq, top, map_one, RestrictionOfScalars.resRat_coe, map_sum,
      RestrictionOfScalars.resSet_eq b P tU] using h
end

theorem top_ne [hp : Fact p.Prime] [CharP k p] {X : CMTypeData E p} {χ : Eˣ →* Witt p} {f : Witt p →+* k} (q : IsQuad X χ)
    (κ : Kron p 1 X.conn (f.toMonoidHom.comp χ)) : ∃ (a : Unit → E) (U : _), IsTest .univ U ∧
    (pt X.conn (0, a) + ·) '' U = U ∧ κ.c Unit [((1, ⊤), 0), ((1, ⊤), 0, a)] U ≠ 0 := by
  by_contra! null
  obtain ⟨K, _, _, _, ζ, hζ⟩ : ∃ (K : Type) (_ : Field K) (_ : NumberField K) (_ : Algebra E K) (ζ : K), IsPrimitiveRoot ζ p :=
    ⟨CyclotomicField p E, _, IsCyclotomicExtension.numberField {p} E _, inferInstance, _, IsCyclotomicExtension.zeta_spec p E _⟩
  have pos : 0 < Module.finrank E K := Module.finrank_pos
  have := monic_all (J := Unit) (RestrictionOfScalars.resKron (Module.finBasis E K) _ _ κ) X.odd q.isSide (hζ.isUnit_unit hp.out.ne_zero)
    (fun a => by have := map_dvd f (q.eps_one hζ a); rwa [map_natCast, map_sub, map_one] at this) ⊤
  exact not_monic κ null ((), ⟨0, pos⟩) (by simpa using pos.ne') (monic_of_res κ _ this)

end ArtinAllFields.SphereSpectrum.PerfectRings.AdelicHalfLine
