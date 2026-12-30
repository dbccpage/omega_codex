import Gln.AnabelianGeometry.PadicSection.Excision.ClassNumber
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClassGroupTorsion.FrobeniusSemilinear.EffectiveDivisorCount

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.PadicSection.Excision.KatzLang
open AbsoluteGrothendieck.ResiduesAndForms.C.Res (Place)
open AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch (ord deg Dv)
open AbsoluteGrothendieck.ClassGroupPTorsion (Fb)
open AbsoluteGrothendieck.ClassGroupPTorsion.C AbsoluteGrothendieck.CurvePicardCorrespondences
open Finsupp (single)

theorem card_range_inf_ker_le {A B : Type} [AddCommGroup A] [AddCommGroup B] (π : A →+ B)
    (δ : A →+ A) (δ' : B →+ B) (h : ∀ x, δ' (π x) = π (δ x)) [Finite π.ker] :
    Nat.card ↥(π.range ⊓ δ'.ker) ≤ Nat.card δ.ker := by
  have eq : δ'.ker.comap π = π.ker.comap δ := by ext; simp [h]
  have h₁ := AddSubgroup.relIndex_mul_relIndex _ _ _ bot_le (δ'.ker.ker_le_comap π)
  have h₂ := AddSubgroup.relIndex_mul_relIndex _ _ _ bot_le (π.ker.ker_le_comap δ)
  rw [AddSubgroup.relIndex_bot_left, AddSubgroup.relIndex_ker, AddSubgroup.map_comap_eq] at h₁ h₂
  refine Nat.le_of_mul_le_mul_left ?_ (Nat.card_pos (α := π.ker))
  rw [h₁, eq, ← h₂, mul_comm]
  exact Nat.mul_le_mul_right _ (AddSubgroup.card_le_of_le inf_le_right)

variable {p e : ℕ} [Fact p.Prime] {X Y : Cv (Fb p)} {φ : RingAut X.F}

section
variable [Algebra X.F Y.F]

def deck : Gal(Y.F/X.F) →* Equiv.Perm (Place (Fb p) Y.F) :=
  perm.comp (MulSemiringAction.toRingAut _ _)

theorem ord_deck (g : Gal(Y.F/X.F)) (P : Place (Fb p) Y.F) (f : Y.F) :
    ord (deck g P) (g f) = ord P f := ord_perm g.toRingEquiv P f

theorem move_deck (g : Gal(Y.F/X.F)) (D : Dv (Fb p) Y.F) (P : Place (Fb p) Y.F) :
    move g.toRingEquiv D (deck g P) = D P := move_perm g.toRingEquiv D P

theorem ord_norm [FiniteDimensional X.F Y.F] [IsGalois X.F Y.F] (P : Place (Fb p) Y.F) {f : Y.F}
    (hf : f ≠ 0) :
    ord P (algebraMap X.F Y.F (Algebra.norm X.F f)) = ∑ g : Gal(Y.F/X.F), ord (deck g P) f := by
  have (S : Finset Gal(Y.F/X.F)) : ord P (∏ g ∈ S, g f) = ∑ g ∈ S, ord P (g f) := by
    induction S using Finset.cons_induction with
    | empty => exact ord_one P
    | cons g S hg ih =>
      rw [Finset.prod_cons, Finset.sum_cons, ord_mul P (by simpa) (by simp [Finset.prod_eq_zero_iff, hf]), ih]
  rw [Algebra.norm_eq_prod_automorphisms, this]
  exact Fintype.sum_equiv (.inv _) _ _ fun g => by simpa using (ord_deck g⁻¹ P (g f)).symm

variable (X Y) in
def ActsFreely : Prop := ∀ (g : Gal(Y.F/X.F)) (P : Place (Fb p) Y.F), deck g P = P → g = 1

variable [IsScalarTower (Fb p) X.F Y.F]

theorem exists_below (P : Place (Fb p) Y.F) :
    ∃ V : Place (Fb p) X.F, P.1.comap (algebraMap X.F Y.F) = V.1 :=
  exists_place_below_of_surjective_constants (map_constants _) (fun c => ⟨c, (IsScalarTower.algebraMap_apply ..).symm⟩) P

variable (X) in
def below (P : Place (Fb p) Y.F) : Place (Fb p) X.F := (exists_below P).choose

theorem comap_eq_below (P : Place (Fb p) Y.F) : P.1.comap (algebraMap X.F Y.F) = (below X P).1 :=
  (exists_below P).choose_spec

theorem below_surjective : Function.Surjective (below X (Y := Y)) := fun V =>
  (exists_place_over_of_transcendental (map_constants _)
    ((transcendental_algebraMap_iff (algebraMap X.F Y.F).injective).2 trans_X) V).imp
      fun P h => Subtype.ext ((comap_eq_below P).symm.trans h)

theorem below_perm {ψ : RingAut Y.F} (h : ∀ f, ψ (algebraMap X.F Y.F f) = algebraMap X.F Y.F (φ f))
    (P : Place (Fb p) Y.F) : below X (perm ψ P) = perm φ (below X P) :=
  Subtype.ext <| SetLike.ext <| φ.surjective.forall.2 fun f => by
    rw [mem_perm, ← comap_eq_below, ← comap_eq_below, ValuationSubring.mem_comap, ← h, mem_perm]
    rfl

theorem below_deck (g : Gal(Y.F/X.F)) (P : Place (Fb p) Y.F) : below X (deck g P) = below X P :=
  below_perm (φ := 1) (ψ := g.toRingEquiv) g.commutes P

theorem apply_constant (g : Gal(Y.F/X.F)) (c : Fb p) : g (algebraMap _ _ c) = algebraMap _ _ c :=
  (g.restrictScalars (Fb p)).commutes c

variable [FiniteDimensional X.F Y.F] [IsGalois X.F Y.F] (free : ActsFreely X Y)
include free

omit [IsScalarTower (Fb p) X.F Y.F] in
theorem exists_simple_zero (P Q : Place (Fb p) Y.F) : ∃ f : X.F, ord P (algebraMap _ Y.F f) = 1 ∧
    ((∀ g : Gal(Y.F/X.F), deck g Q ≠ P) → ord Q (algebraMap _ Y.F f) = 0) := by
  classical
  obtain ⟨f, hf⟩ := approx (Finset.univ.biUnion fun g : Gal(Y.F/X.F) => {deck g P, deck g Q}) 0
    (single P 1)
  simp only [Pi.zero_apply, sub_zero] at hf
  have hP (g : Gal(Y.F/X.F)) := hf (deck g P) (Finset.mem_biUnion.2 ⟨g, by simp⟩)
  have hQ (g : Gal(Y.F/X.F)) := hf (deck g Q) (Finset.mem_biUnion.2 ⟨g, by simp⟩)
  refine ⟨Algebra.norm X.F f, ?_, fun h => ?_⟩ <;> rw [ord_norm _ (hP 1).1]
  · rw [Fintype.sum_eq_single 1 fun g hg => (hP g).2.trans (Finsupp.single_eq_of_ne (mt (free g P) hg)),
      (hP 1).2]
    simp
  · exact Finset.sum_eq_zero fun g _ => (hQ g).2.trans (Finsupp.single_eq_of_ne (h g))

theorem conorm_apply (D : Dv (Fb p) X.F) (P : Place (Fb p) Y.F) :
    divisorConorm₂ (algebraMap X.F Y.F) D P = D (below X P) := by
  obtain ⟨f, hf, -⟩ := exists_simple_zero free P P
  have ht := isUnif_uniformizer (below X P)
  rw [ord_map_eq_ord_map_unif_mul_ord (comap_eq_below P) ht] at hf
  rw [con_over (comap_eq_below P) ht,
    Int.eq_one_of_mul_eq_one_right (zero_le_one.trans (one_le_ord_map_of_isUnif (comap_eq_below P) ht)) hf, one_mul]

theorem exists_deck_eq {P Q : Place (Fb p) Y.F} (h : below X Q = below X P) :
    ∃ g : Gal(Y.F/X.F), deck g Q = P := by
  obtain ⟨f, hP, hQ⟩ := exists_simple_zero free P Q
  rw [← principalDivisor_apply₂, ← conorm_dv (map_constants _), conorm_apply free] at hP hQ
  simpa [h, hP] using hQ

theorem deg_conorm (D : Dv (Fb p) X.F) :
    deg (divisorConorm₂ (algebraMap X.F Y.F) D) = Module.finrank X.F Y.F * deg D := by
  classical
  obtain ⟨P⟩ := exists_place (k := Fb p) (F := Y.F)
  have value (Q) : placeConorm (algebraMap X.F Y.F) (below X P) Q = single (below X P) 1 (below X Q) := by
    rw [← conorm_apply free, con_single, one_smul]
  rw [deg_con (map_constants _) (below X P), ← IsGalois.card_aut_eq_finrank, deg,
    Finsupp.sum_of_support_subset _ (s := Finset.univ.image fun g : Gal(Y.F/X.F) => deck g P) _ _
      fun _ _ => rfl, Finset.sum_image]
  · simp [value, below_deck]
  · exact fun g _ g' _ h => inv_mul_eq_one.1 (free _ P (by simp [← show deck g P = deck g' P from h]))
  · intro Q hQ
    rw [Finsupp.mem_support_iff, value, Finsupp.single_apply_ne_zero] at hQ
    simpa using exists_deck_eq free hQ.1.symm

theorem finite_ker_pull : Finite (pull (algebraMap X.F Y.F)).ker := by
  choose D hD using fun x : J X => exists_divisorClass_rep x
  choose f h0 hf using fun x : (pull (algebraMap X.F Y.F)).ker =>
    (divisorClass_eq_iff_isDiv_sub_of_rep (rep_pull_divisorConorm (map_constants (algebraMap X.F Y.F)) (hD x))
      (show Rep (0 : J Y) 0 from ⟨zero_mem _, rfl⟩)).1 x.2
  simp only [sub_zero, conorm_apply free] at hf
  choose c _ hc using fun x (g : Gal(Y.F/X.F)) => AbsoluteGrothendieck.ClassGroupPTorsion.pt_const (k := Fb p)
    ((map_ne_zero g).2 (h0 x)) (h0 x) <| (deck g).surjective.forall.2 fun P => by
      rw [ord_deck, ← hf, ← hf, below_deck]
  simp only [Algebra.smul_def] at hc
  have quotient (x) (g : Gal(Y.F/X.F)) : g (f x) / f x = algebraMap _ _ (c x g) := by
    rw [hc, mul_div_cancel_right₀ _ (h0 x)]
  let χ (x) : Gal(Y.F/X.F) →* Y.F :=
    { toFun g := g (f x) / f x
      map_one' := div_self (h0 x)
      map_mul' g g' := by
        rw [AlgEquiv.mul_apply, quotient x g', hc x g', map_mul, apply_constant]
        ring }
  have : Finite (Gal(Y.F/X.F) →* Y.F) := (linearIndependent_monoidHom _ _).finite
  refine .of_injective χ fun x y h => Subtype.ext ?_
  obtain ⟨u, hu⟩ := (IsGalois.mem_range_algebraMap_iff_fixed (F := X.F) (f x / f y)).2 fun g => by
    have : g (f x) / f x = g (f y) / f y := DFunLike.congr_fun h g
    rw [div_eq_div_iff (h0 x) (h0 y)] at this
    rw [map_div₀, div_eq_div_iff ((map_ne_zero g).2 (h0 y)) (h0 y), this, mul_comm]
  refine (divisorClass_eq_iff_isDiv_sub_of_rep (hD x) (hD y)).2 ⟨u, fun h => div_ne_zero (h0 x) (h0 y) (by simp [← hu, h]),
    (below_surjective (Y := Y)).forall.2 fun P => ?_⟩
  rw [Finsupp.sub_apply, hf, hf, ← ord_div P (h0 x) (h0 y), ← hu, ← principalDivisor_apply₂,
    ← conorm_dv (map_constants _), conorm_apply free, principalDivisor_apply₂]

variable [IsCyclic Gal(Y.F/X.F)]

theorem exists_conorm_eq {σ : Gal(Y.F/X.F)} (hσ : ∀ g, g ∈ Subgroup.zpowers σ) {D : Dv (Fb p) Y.F}
    {f : Y.F} (hf : IsDiv Y f (move σ.toRingEquiv D - D)) :
    ∃ (E : Dv (Fb p) X.F) (h : Y.F), h ≠ 0 ∧ divisorConorm₂ (algebraMap X.F Y.F) E = D + dv _ h := by
  have order (P) : ord (deck σ P) f = D P - D (deck σ P) := by
    rw [← hf.2, Finsupp.sub_apply, move_deck]
  obtain ⟨c, hc⟩ := const_of_regular (k := Fb p) (f := algebraMap X.F Y.F (Algebra.norm X.F f))
    fun P => by
      have shift (a : Place (Fb p) Y.F → ℤ) :
          ∑ g : Gal(Y.F/X.F), a (deck σ (deck g P)) = ∑ g : Gal(Y.F/X.F), a (deck g P) :=
        Fintype.sum_equiv (.mulLeft σ) _ _ fun g => by simp
      rw [ord_norm P hf.1, ← shift (ord · f)]
      simp only [order, Finset.sum_sub_distrib, shift D, sub_self, le_refl]
  rw [IsScalarTower.algebraMap_apply (Fb p) X.F Y.F, (algebraMap X.F Y.F).injective.eq_iff] at hc
  have c0 : c ≠ 0 := fun h => hf.1 (by simpa [h] using hc)
  obtain ⟨d, hd⟩ := IsAlgClosed.exists_pow_nat_eq c⁻¹ (Module.finrank_pos (R := X.F) (M := Y.F))
  obtain ⟨h, hh⟩ := groupCohomology.exists_div_of_norm_eq_one hσ (x := d • f) (by
    rw [Algebra.smul_def, map_mul, IsScalarTower.algebraMap_apply (Fb p) X.F Y.F,
      Algebra.norm_algebraMap, hc, ← map_pow, hd, ← map_mul, inv_mul_cancel₀ c0, map_one])
  have step (P) : (D + dv (Fb p) h.1) (deck σ P) = (D + dv (Fb p) h.1) P := by
    have := congrArg (ord (deck σ P)) hh
    rw [ord_div _ h.ne_zero (by simp), ord_deck, ord_smul _ (by rintro rfl; simp at hh), order] at this
    simp only [Finsupp.add_apply, principalDivisor_apply₂]
    omega
  have inverse := Function.surjInv_eq (below_surjective (X := X) (Y := Y))
  refine ⟨(D + dv _ h.1).comapDomain _ (Function.injective_surjInv below_surjective).injOn, h,
    h.ne_zero, Finsupp.ext fun P => ?_⟩
  obtain ⟨g, hg⟩ := exists_deck_eq free (inverse (below X P)).symm
  rw [conorm_apply free, Finsupp.comapDomain_apply, ← hg]
  obtain ⟨n, rfl⟩ : ∃ n : ℕ, σ ^ n = g := mem_powers_iff_mem_zpowers.2 (hσ g)
  clear hg
  induction n with
  | zero => rfl
  | succ n ih => rw [pow_succ', map_mul, Equiv.Perm.mul_apply, step, ih]

theorem finrank_le_card_of_fixed {ψ : RingAut Y.F} (hψ : IsFrobenius e ψ)
    (lift : ∀ f, ψ (algebraMap X.F Y.F f) = algebraMap X.F Y.F (φ f))
    (comm : ∀ (g : Gal(Y.F/X.F)) f, ψ (g f) = g (ψ f)) {P : Place (Fb p) Y.F} (hP : perm ψ P = P) :
    Module.finrank X.F Y.F ≤ Nat.card (subOne φ).ker := by
  obtain ⟨σ, hσ⟩ := IsCyclic.exists_generator (α := Gal(Y.F/X.F))
  have := hψ.finite_ker hP
  have := finite_ker_pull free
  let A := (subOne ψ).ker
  let s : A →+ A := ((subOne σ.toRingEquiv).comp A.subtype).codRestrict A fun x => sub_mem
    ((subOne_pull (a := σ.toRingEquiv.toRingHom) (comm σ) x).trans (by rw [x.2, map_zero])) x.2
  have degree {D E h} (eq : divisorConorm₂ (algebraMap X.F Y.F) E = D + dv (Fb p) h) :
      deg D = Module.finrank X.F Y.F * deg E := by
    rw [← deg_conorm free, eq, deg_add, deg_principal_divisor_eq_zero₃, add_zero]
  have dvd : Module.finrank X.F Y.F ∣ s.range.index := by
    obtain ⟨x, hx⟩ := exists_rep (D := single (deck σ P) 1 - single P 1)
      (by rw [deg_sub, deg_single, deg_single, sub_self])
    have hσP : perm ψ (deck σ P) = deck σ (perm ψ P) :=
      congrArg (perm · P) (show ψ * σ.toRingEquiv = σ.toRingEquiv * ψ from RingEquiv.ext (comm σ))
    have mem : x ∈ A := mem_ker_subOne.2 <| divisorClass_eq_of_rep_of_rep (rep_move ψ hx) (by
      rwa [map_sub, move_single, move_single, hσP, hP])
    obtain ⟨y, hy⟩ := s.range.nsmul_index_mem ⟨x, mem⟩
    obtain ⟨D, hD⟩ := exists_divisorClass_rep y.1
    obtain ⟨f, hf⟩ := (divisorClass_eq_iff_isDiv_sub_of_rep (rep_zsmul hx s.range.index)
      (divisorClass_rep_add (rep_move σ.toRingEquiv hD) (divisorClass_rep_neg hD))).1 (by
        rw [natCast_zsmul, ← sub_eq_add_neg]
        exact (congrArg Subtype.val hy).symm)
    obtain ⟨E, h, -, eq⟩ := exists_conorm_eq free hσ (f := f)
      (D := (s.range.index : ℤ) • single P 1 - D) (by
        convert hf using 1
        rw [map_sub, map_zsmul, move_single, smul_sub, show perm σ.toRingEquiv P = deck σ P from rfl]
        abel)
    have := degree eq
    rw [deg_sub, deg_smul, deg_single, deg_of_rep hD, mul_one, sub_zero] at this
    exact Int.natCast_dvd_natCast.1 ⟨_, this⟩
  rw [AddSubgroup.index_range] at dvd
  refine (Nat.le_of_dvd Nat.card_pos dvd).trans
    (.trans ?_ (card_range_inf_ker_le _ _ _ (subOne_pull lift)))
  have : Finite ↥((pull (algebraMap X.F Y.F)).range ⊓ A) :=
    .of_injective _ (AddSubgroup.inclusion_injective inf_le_right)
  rw [← AddSubgroup.card_map_of_injective A.subtype_injective]
  refine AddSubgroup.card_le_of_le (AddSubgroup.map_le_iff_le_comap.2 fun y hy => ⟨?_, y.2⟩)
  obtain ⟨D, hD⟩ := exists_divisorClass_rep y.1
  obtain ⟨f, hf⟩ := (divisorClass_eq_iff_isDiv_sub_of_rep (rep_move σ.toRingEquiv hD) hD).1
    (sub_eq_zero.1 (congrArg Subtype.val hy))
  obtain ⟨E, h, h0, eq⟩ := exists_conorm_eq free hσ hf
  obtain ⟨x, hx⟩ := exists_rep (D := E)
    (by simpa [deg_of_rep hD, Module.finrank_pos.ne'] using degree eq)
  exact ⟨x, divisorClass_eq_of_rep_of_rep (rep_pull_divisorConorm (map_constants _) hx) (eq ▸ rep_add_principalDivisor hD h0)⟩

theorem finrank_le_card [IsScalarTower (RatFunc (Fb p)) X.F Y.F] (hφ : IsFrobenius e φ)
    {V : Place (Fb p) X.F} (hV : perm φ V = V) (ψ : RingAut Y.F)
    (lift : ∀ f, ψ (algebraMap X.F Y.F f) = algebraMap X.F Y.F (φ f))
    (comm : ∀ (g : Gal(Y.F/X.F)) f, ψ (g f) = g (ψ f)) :
    Module.finrank X.F Y.F ≤ Nat.card (subOne φ).ker := by
  obtain ⟨P, rfl⟩ := below_surjective (Y := Y) V
  obtain ⟨g, hg⟩ := exists_deck_eq free ((below_perm lift P).trans hV)
  have twist (f) : (g.toRingEquiv * ψ) (algebraMap X.F Y.F f) = algebraMap X.F Y.F (φ f) :=
    (congrArg g (lift f)).trans (g.commutes _)
  refine finrank_le_card_of_fixed free ⟨hφ.pos, fun c => ?_, ?_⟩ twist (fun g' f => ?_) (P := P) hg
  · simp only [IsScalarTower.algebraMap_apply (Fb p) X.F Y.F, twist, hφ.const]
  · simp only [IsScalarTower.algebraMap_apply (RatFunc (Fb p)) X.F Y.F, twist, hφ.coord]
  · exact (congrArg g (comm g' f)).trans (DFunLike.congr_fun (IsCyclic.commGroup.mul_comm g g') (ψ f))

end

theorem le_card_of_kummer (hφ : IsFrobenius e φ) {V : Place (Fb p) X.F} (hV : perm φ V = V) {n : ℕ}
    (hn : ¬ p ∣ n) {u h : X.F} (u0 : u ≠ 0) (irr : Irreducible (.X ^ n - .C u : Polynomial X.F))
    (hu : ∀ V : Place (Fb p) X.F, (n : ℤ) ∣ ord V u) (fixed : φ u = u ^ p ^ e * h ^ n) :
    n ≤ Nat.card (subOne φ).ker := by
  have n0 : n ≠ 0 := fun h => hn (h ▸ dvd_zero p)
  have := NeZero.mk n0
  have := Fact.mk irr
  have := NeZero.of_not_dvd (Fb p) hn
  have roots : (primitiveRoots n X.F).Nonempty :=
    have ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot (Fb p) n
    ⟨_, (mem_primitiveRoots (NeZero.pos n)).2 (hζ.map_of_injective (algebraMap _ X.F).injective)⟩
  let E := AdjoinRoot (.X ^ n - .C u : Polynomial X.F)
  have : Polynomial.IsSplittingField X.F E _ := isSplittingField_AdjoinRoot_X_pow_sub_C roots irr
  have : FiniteDimensional X.F E := (AdjoinRoot.powerBasis irr.ne_zero).finite
  have := FiniteDimensional.trans (RatFunc (Fb p)) X.F E
  have := isGalois_of_isSplittingField_X_pow_sub_C roots irr E
  have := isCyclic_of_isSplittingField_X_pow_sub_C roots irr E
  let Y : Cv (Fb p) := { F := E }
  let s : E := .root _
  have hs : s ^ n = algebraMap X.F E u := root_X_pow_sub_C_pow n u
  have s0 : s ≠ 0 := ne_zero_pow n0 (hs ▸ (map_ne_zero _).2 u0)
  have h0 : h ≠ 0 := fun h0 => u0 (by simpa [h0, n0] using fixed)
  have eigen (g : Gal(E/X.F)) : ∃ c : Fb p, g s = algebraMap _ _ c * s := by
    simp only [← div_eq_iff s0]
    refine const_of_algebraic (.of_pow (NeZero.pos n) ?_)
    rw [div_pow, ← map_pow, hs, g.commutes, div_self ((map_ne_zero _).2 u0)]
    exact isAlgebraic_one
  have free : ActsFreely X Y := fun g P hP => by
    obtain ⟨c, hc⟩ := eigen g
    obtain ⟨m, hm⟩ := hu (below X P)
    obtain ⟨t, t0, ht⟩ := exists_ord_eq (below X P) m
    have order : ord P (algebraMap X.F E t) = ord P s := by
      have scale := ord_map_eq_ord_map_unif_mul_ord (comap_eq_below (X := X) P) (isUnif_uniformizer _)
      refine mul_left_cancel₀ (Int.natCast_ne_zero.2 n0) ?_
      rw [← ord_pow P s, hs, scale t, scale u, hm, ht]
      ring
    obtain ⟨d, hd⟩ := ord_value P (f := s) ((map_ne_zero _).2 t0) order (.inr le_rfl)
    set r : E := s - d • algebraMap X.F E t with hr
    have small := ord_add_ge P (f := g r) (g := -r) (n := ord P s + 1)
      (by rwa [map_eq_zero, show ord P (g r) = ord P r by simpa only [hP] using ord_deck g P r])
      (by rwa [neg_eq_zero, ord_neg])
    rw [show g r + -r = (c - 1) • s by
      simp only [hr, Algebra.smul_def, map_sub, map_mul, map_one]
      rw [g.commutes, apply_constant g, hc]
      ring] at small
    obtain rfl : c = 1 := by_contra fun h => by
      simp [ord_smul P (sub_ne_zero.2 h), sub_ne_zero.2 h, s0] at small
    exact AlgEquiv.coe_toAlgHom_injective (AdjoinRoot.algHom_ext (hc.trans (by simp [s])))
  let ψ : E →+* E := AdjoinRoot.lift ((algebraMap X.F E).comp φ.toRingHom)
    (s ^ p ^ e * algebraMap X.F E h) (by
      rw [Polynomial.eval₂_sub, Polynomial.eval₂_X_pow, Polynomial.eval₂_C, mul_pow, pow_right_comm, hs]
      simp [fixed])
  have lift (f) : ψ (algebraMap X.F E f) = algebraMap X.F E (φ f) := AdjoinRoot.lift_of _
  have root : ψ s = s ^ p ^ e * algebraMap X.F E h := AdjoinRoot.lift_root _
  have onto : Function.Surjective ψ := by
    let R : IntermediateField X.F E := ψ.fieldRange.toIntermediateField fun f =>
      ⟨_, (lift (φ.symm f)).trans (by rw [φ.apply_symm_apply])⟩
    obtain ⟨a, b, hab⟩ := Nat.isCoprime_iff_coprime.2
      (((Fact.out : p.Prime).coprime_iff_not_dvd.2 hn).pow_left e)
    have : s ∈ R := by
      rw [← zpow_one s, ← hab, zpow_add₀ s0, zpow_mul', zpow_mul', zpow_natCast, zpow_natCast, hs,
        eq_div_of_mul_eq ((map_ne_zero _).2 h0) root.symm]
      exact mul_mem (zpow_mem (div_mem (show ψ s ∈ R from ⟨s, rfl⟩) (R.algebraMap_mem h)) a)
        (zpow_mem (R.algebraMap_mem u) b)
    exact fun f => Algebra.adjoin_le (S := R.toSubalgebra) (Set.singleton_subset_iff.2 this)
      (AdjoinRoot.adjoinRoot_eq_top.ge Algebra.mem_top)
  refine (finrank_of_isSplittingField_X_pow_sub_C roots irr E).ge.trans
    (finrank_le_card free hφ hV (.ofBijective ψ ⟨ψ.injective, onto⟩) lift fun g => ?_)
  refine DFunLike.congr_fun (f := ψ.comp g.toRingHom) (g := g.toRingHom.comp ψ)
    (AdjoinRoot.ringHom_ext (RingHom.ext fun f => ?_) ?_)
  · change ψ (g (algebraMap X.F E f)) = g (ψ (algebraMap X.F E f))
    rw [g.commutes, lift, g.commutes]
  · obtain ⟨c, hc⟩ := eigen g
    change ψ (g s) = g (ψ s)
    rw [hc, map_mul, root, map_mul, map_pow, hc, g.commutes,
      IsScalarTower.algebraMap_apply (Fb p) X.F E, lift, hφ.const, map_pow, map_pow]
    ring

end MainClauses.AnabelianReciprocity.PadicSection.Excision.KatzLang
