import Gln.ArtinConjecture.GaloisFields.Statements.GaloisFamilies.FamilyAxioms
import Gln.ArtinConjecture.SolubleLayers.ZetaCocycles.RootPowers
import Gln.ArtinConjecture.SolubleLayers.Algebra.Determinants.AbsolutelyIrreducible
namespace ArtinSoluble.L.Fix.FixedPrimeDescent
open Polynomial IsLocalRing
open Z (ofRoots)
variable {R O : Type} [CommRing R] [CommRing O] {f : ℕ} {P Q : R[X]}

def HasPowerRoots (f : ℕ) (P Q : R[X]) : Prop := ∀ (L : Type) [Field L] [IsAlgClosed L] (y : R →+* L),
  ∃ s, P.map y = ofRoots s ∧ Q.map y = ofRoots (s.map (· ^ f))

theorem HasPowerRoots.of {N} (h : ArtinGalois.ReciprocityTheoremAssembly.PowRoots N f P Q) : HasPowerRoots f P Q := fun L _ _ y => by
  obtain ⟨α, a, b⟩ := h L y
  refine ⟨Finset.univ.val.map α, a.trans ?_, b.trans ?_⟩ <;> simp only [ofRoots, Multiset.map_map] <;> rfl

theorem HasPowerRoots.mat {n : Type} [Fintype n] [DecidableEq n] (M : Matrix n n R) : HasPowerRoots f M.charpolyRev (M ^ f).charpolyRev :=
  fun _ _ _ y => ⟨(M.map y).charpoly.roots, by simpa using Z.charpolyRev_pow y M 1, Z.charpolyRev_pow y M f⟩

theorem eval_ofRoots [IsDomain R] {s : Multiset R} {x : R} : (ofRoots s).eval x = 0 ↔ ∃ a ∈ s, 1 = a * x := by
  simp [ofRoots, eval_multiset_prod, sub_eq_zero]

theorem deriv_ofRoots {s : Multiset R} {a x : R} (h : 1 = a * x) :
    (derivative (ofRoots (a ::ₘ s))).eval x = -a * (ofRoots s).eval x := by
  simp [ofRoots, ← h]

theorem gen_pow [NeZero f] (x : Multiplicative (ZMod f)) : ∃ n : ℕ, x = .ofAdd 1 ^ n :=
  ⟨x.toAdd.val, by simp [← ofAdd_nsmul]⟩

theorem char_pow {M : Type} [Monoid M] (η : Multiplicative (ZMod f) →* M) (x) : η x ^ f = 1 := by
  rw [← map_pow, show x ^ f = 1 from Multiplicative.toAdd.injective (by simp), map_one]

theorem char_ext [NeZero f] {M : Type} [Monoid M] {η η' : Multiplicative (ZMod f) →* M} (h : η (.ofAdd 1) = η' (.ofAdd 1)) : η = η' :=
  MonoidHom.ext fun x => by obtain ⟨n, rfl⟩ := gen_pow x; rw [map_pow, map_pow, h]

theorem HasPowerRoots.root [IsDomain R] [NeZero f] (h : HasPowerRoots f P Q) (hQ : Q.eval 1 = 0) (o : O →+* R) (ho : Function.Injective o)
    (mu : Nat.card (Multiplicative (ZMod f) →* Oˣ) = f) : ∃ η : Multiplicative (ZMod f) →* Oˣ, P.eval (o (η (.ofAdd 1))) = 0 := by
  obtain ⟨k, _, _, j, hj⟩ := Z.exists_algClosed R
  obtain ⟨s, a, b⟩ := h k j
  obtain ⟨_, m, e⟩ := (eval_ofRoots (s := s.map (· ^ f)) (x := 1)).1 (by rw [← b, eval_one_map, hQ, map_zero])
  obtain ⟨x, xs, rfl⟩ := Multiset.mem_map.1 m
  let F (η : Multiplicative (ZMod f) →* Oˣ) : rootsOfUnity f k :=
    ⟨_, char_pow ((Units.map (j.comp o).toMonoidHom).comp η) (.ofAdd 1)⟩
  have inj : F.Injective := fun _ _ e => char_ext (Units.ext (ho (hj (congrArg (·.1.1) e))))
  obtain ⟨η, hη⟩ := (inj.bijective_of_nat_card_le ((card_rootsOfUnity k f).trans mu.ge)).2
    (rootsOfUnity.mkOfPowEq x (by simpa using e.symm))⁻¹
  refine ⟨η, hj ?_⟩
  rw [← eval_map_apply, a, map_zero, eval_ofRoots]
  exact ⟨x, xs, (congrArg (·.1.1) (mul_eq_one_iff_eq_inv'.2 hη)).symm⟩

theorem HasPowerRoots.simple (h : HasPowerRoots f P Q) {ζ : R} (hζ : ζ ^ f = 1) (hP : P.eval ζ = 0) (𝔭 : Ideal R) [𝔭.IsPrime]
    (hd : P.derivative.eval ζ ∈ 𝔭) : Q.derivative.eval 1 ∈ 𝔭 := by
  obtain ⟨k, _, _, j, hj⟩ := Z.exists_algClosed (R ⧸ 𝔭)
  obtain ⟨j, hj⟩ : ∃ j : R →+* k, ∀ x, x ∈ 𝔭 ↔ j x = 0 :=
    ⟨j.comp (Ideal.Quotient.mk 𝔭), fun x => ((map_eq_zero_iff j hj).trans Ideal.Quotient.eq_zero_iff_mem).symm⟩
  obtain ⟨s, a, b⟩ := h k j
  obtain ⟨x, m, e⟩ := (eval_ofRoots (s := s) (x := j ζ)).1 (by rw [← a, eval_map_apply, hP, map_zero])
  obtain ⟨s, rfl⟩ := Multiset.exists_cons_of_mem m
  have pw {x : k} (e : 1 = x * j ζ) : 1 = x ^ f * j 1 := by rw [← hζ, map_pow, ← mul_pow, ← e, one_pow]
  rw [hj, ← eval_map_apply, ← derivative_map] at hd ⊢
  rw [a, deriv_ofRoots e] at hd
  obtain ⟨y, m, e'⟩ := eval_ofRoots.1 ((mul_eq_zero.1 hd).resolve_left (neg_ne_zero.2 (left_ne_zero_of_mul_eq_one e.symm)))
  rw [b, Multiset.map_cons, deriv_ofRoots (pw e), eval_ofRoots.2 ⟨_, Multiset.mem_map_of_mem (· ^ f) m, pw e'⟩, mul_zero]

theorem one_sub_ne [IsDomain R] (n : ℕ) : ((1 - X) ^ n : R[X]) ≠ 0 := fun h => by simpa using congrArg (eval 0) h

theorem mult_one_sub [IsDomain R] (n : ℕ) : ((1 - X) ^ n : R[X]).rootMultiplicity 1 = n := by
  classical rw [← count_roots, roots_pow, ← neg_sub, roots_neg, ← C_1, roots_X_sub_C]; simp

theorem factor_root [IsDomain R] {k : Type} [Field k] {j : R →+* k} {n : ℕ} (hQ : Q.map j = (1 - X) ^ n) (dQ : Q.natDegree ≤ n)
    (h : P ∣ Q) (dP : 0 < P.natDegree) : P.map j ≠ 0 ∧ (P.map j).IsRoot 1 := by
  obtain ⟨F, rfl⟩ := h
  rw [Polynomial.map_mul] at hQ
  obtain ⟨a, b⟩ := mul_ne_zero_iff.1 (hQ ▸ one_sub_ne n)
  refine ⟨a, by_contra fun c => ?_⟩
  rw [← neg_sub, ← C_1] at hQ
  rw [← dvd_iff_isRoot, ← (irreducible_X_sub_C (1 : k)).coprime_iff_not_dvd] at c
  have u := natDegree_eq_zero_of_isUnit ((c.neg_left.pow_left (m := n)).isUnit_of_dvd' ⟨_, hQ.symm⟩ dvd_rfl)
  have e := congrArg natDegree hQ
  rw [natDegree_mul a b, natDegree_pow, natDegree_neg, natDegree_X_sub_C] at e
  rw [natDegree_mul (by rintro rfl; simp at a) (by rintro rfl; simp at b)] at dQ
  have := natDegree_map_le (f := j) (p := F)
  omega

theorem separable_congr {k k' : Type} [Field k] [Field k'] (j : R →+* k) (j' : R →+* k') (h : RingHom.ker j' = RingHom.ker j)
    (s : (P.map j).Separable) : (P.map j').Separable := by
  have := RingHom.ker_isPrime j
  have key {k : Type} [Field k] (i : R →+* k) (h : RingHom.ker i = RingHom.ker j) :
      (P.map i).Separable ↔ (P.map (algebraMap R (RingHom.ker j).ResidueField)).Separable := by
    rw [← separable_map (Ideal.ResidueField.lift (RingHom.ker j) i h.ge fun x hx => Ne.isUnit fun e => hx (h.le e)), Polynomial.map_map]
    congr! 2; ext; exact (Ideal.ResidueField.lift_algebraMap _ i h.ge (fun x hx => Ne.isUnit fun e => hx (h.le e)) _).symm
  exact (key j' h).2 ((key j rfl).1 s)

theorem separable_prod {k ι : Type} [Field k] [Fintype ι] {a : ι → k} (i : a.Injective) : (∏ j, (1 - X * C (a j))).Separable := by
  refine Polynomial.separable_prod (fun x y h => ⟨-C (a x - a y)⁻¹ * C (a y), C (a x - a y)⁻¹ * C (a x), ?_⟩) fun x => ⟨1, -X, ?_⟩
  · have := congrArg C (inv_mul_cancel₀ (sub_ne_zero.2 (i.ne h)))
    rw [C_mul, C_sub, C_1] at this
    linear_combination this
  · simp

theorem irreducible_of_spans {G n : Type} [Group G] [Fintype n] [DecidableEq n] [IsLocalRing R] {r : G →* Matrix n n R}
    (h : ArtinGalois.ReciprocityTheoremAssembly.Spans r) : (Det.of r).Irreducible := by
  have spans (U : Submodule (ResidueField R) (Matrix n n (ResidueField R))) (m : ∀ g, (r g).map (residue R) ∈ U) : U = ⊤ :=
    eq_top_iff.2 fun M _ => by
      obtain ⟨M, rfl⟩ := residue_surjective.comp_left.comp_left M
      exact (Submodule.span_le (p := (U.restrictScalars R).comap (Algebra.linearMap R _).mapMatrix)).2
        (Set.range_subset_iff.2 m) (Eq.ge h (Submodule.mem_top (x := Matrix.of M)))
  exact Det.irreducible_iff.2 <| ker_residue (R := R) ▸ Det.irreducibleAt_of_span (Det.map_of _ _)
    (spans _ fun g => Submodule.subset_span ⟨g, trivial, rfl⟩)

structure IsHat (𝔭 : Ideal R) (𝒪 : Type) [CommRing 𝒪] [Algebra R 𝒪] : Prop where
  unit : ∀ a, IsUnit (algebraMap R 𝒪 a) ↔ a ∉ 𝔭
  ring : ∀ (C : Type) [CommRing C] [IsNoetherianRing C] (g : R →+* C) (𝔮 : Ideal C) [𝔮.IsPrime], 𝔮.comap g = 𝔭 →
    ∃ (A : Type) (_ : CommRing A) (_ : IsLocalRing A) (_ : Algebra C A) (_ : Module.Flat C A) (G : 𝒪 →+* A), IsLocalHom G ∧
      (∀ a, G (algebraMap R 𝒪 a) = algebraMap C A (g a)) ∧ ∀ (I : Ideal C) x, algebraMap C A x ∈ I.map (algebraMap C A) → ∃ s ∉ 𝔮, s * x ∈ I

open ArtinGalois.ReciprocityTheoremAssembly in
theorem isHat (hb : HatBasic) [IsNoetherianRing R] (𝔭 : Ideal R) [𝔭.IsPrime] : IsHat 𝔭 (Hat 𝔭) where
  unit := (hb R 𝔭).2.2.1
  ring C _ _ g 𝔮 _ e := by
    obtain ⟨G, ⟨a, b⟩, -⟩ := (hb R 𝔭).2.2.2.2.1 (Hat 𝔮) (hb C 𝔮).1 ((toHat 𝔮).comp g) fun a =>
      ((hb C 𝔮).2.2.1 _).trans (SetLike.ext_iff.1 e a).not
    refine ⟨Hat 𝔮, _, inferInstance, inferInstance, .trans C (Localization.AtPrime 𝔮) _, G, a, b, fun I x h => ?_⟩
    have : Module.FaithfullyFlat (Localization.AtPrime 𝔮) (Hat 𝔮) := .of_flat_of_isLocalHom
    rw [IsScalarTower.algebraMap_eq C (Localization.AtPrime 𝔮) (Hat 𝔮), ← Ideal.map_map, RingHom.comp_apply, ← Ideal.mem_comap,
      Ideal.comap_map_eq_self_of_faithfullyFlat] at h
    exact (IsLocalization.algebraMap_mem_map_algebraMap_iff 𝔮.primeCompl _ _ _).1 h

end ArtinSoluble.L.Fix.FixedPrimeDescent
