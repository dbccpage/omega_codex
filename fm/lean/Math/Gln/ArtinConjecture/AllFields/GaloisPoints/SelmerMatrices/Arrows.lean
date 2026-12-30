import Gln.ArtinConjecture.AllFields.GaloisPoints.SelmerMatrixDefs
import Gln.ArtinConjecture.AllFields.GaloisPoints.SelmerMatrices.TripleProduct
import Gln.ArtinConjecture.AllFields.GaloisPoints.SelmerMatrices.DualNumbers
import Gln.ArtinConjecture.AllFields.GaloisPoints.LocalRelationsReciprocity
noncomputable section
set_option linter.unusedSectionVars false
namespace ArtinAllFields.Gal.Mx
open ArtinSoluble ArtinSoluble.CA IsLocalRing Module Matrix
variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {F : Fld E} {S : F.Lev} {A R ι m m' : Type} [CommRing A] [IsCNL A]
  [Fintype ι] [DecidableEq ι] [CommRing R] [Algebra A R] [Fintype m] [Fintype m']

theorem arrowsBy {ρ : MatRep F.G ι A} (hρ : ρ.IsRep A S.set) {B : Matrix m m A} {Z u} (h : Presents (ρ.H1 A S.set Z) B u) {side}
    (hZ : ∀ w, w ∈ Z ↔ F.prime w ∈ S.primes ∧ up (F.prime w) = side) (ne : Z.Nonempty) : ∃ u s, ArrowsBy S ρ side B u s := by
  let I := {v : F.Prime // v ∈ S.primes ∧ up v = side}
  have o : I := ⟨_, (hZ _).1 ne.some_mem⟩
  have mem (v : I) : v.1.place ∈ Z := by rw [hZ, F.prime_place]; exact v.2
  have st (g : F.G) (z) (hz : z ∈ Z) : g • z ∈ Z := by rwa [hZ, Subgroup.smul_def, F.prime_smul g.2, ← hZ]
  refine ⟨fun g => u (o.1.place, g • o.1.place), fun v => u (v.place, o.1.place), fun R _ _ => ?_⟩
  have H := presAll h R
  simp only [PresAt, map_mulVec] at H
  have sy {x : m → R} (hx : mvec B x = 0) : IsSymbol A (ρ.base R).lin (inertiaOff F.G S.set) Z fun t => mvec (u t) x := H.mapsTo hx
  refine ⟨fun x hx => ⟨(sy hx).cocycle st (mem o), fun v hv e g hg => ?_⟩, fun b s hb => ?_⟩
  · have := (sy hx).cocycle_eq (z' := v.place) st (mem o) (mem ⟨v, hv, e⟩) g
    rwa [show g • v.place = v.place from mem_Dec.1 hg] at this
  refine existsUnique_of_exists_of_unique ?_ ?_
  · obtain ⟨_, a, e⟩ := (isContCocycle_inertiaOff hb).exists_symbol (Z := Z) (v := fun v : I => v.1.place) (fun x => (hρ.base R).cobd x)
      (fun z => ⟨fun hz => let ⟨g, a, e⟩ := F.prime_eq_iff.1 (F.prime_place (F.prime z)).symm; ⟨⟨_, (hZ z).1 hz⟩, ⟨g, a⟩, e⟩,
        by rintro ⟨i, g, rfl⟩; exact st g _ (mem i)⟩)
      (fun i j g e => Subtype.ext (by simpa using (F.prime_eq_iff.2 ⟨g, g.2, e⟩).symm)) (fun v => s v.1)
      fun v d hd => hb.split v.1 v.2.1 v.2.2 d (mem_Dec.2 hd)
    obtain ⟨x, hx, rfl⟩ := H.surjOn a
    dsimp only at e
    refine ⟨(x, s o.1), hx, fun g => ?_, fun v hv k => ?_⟩
    · simp only [e, MatRep.lin_apply, sub_add_cancel]
    · have := e ⟨v, hv, k⟩ o 1
      simp only [one_smul] at this
      simp [this, (isContCocycle_inertiaOff hb).one]
  rintro ⟨x, y⟩ ⟨x', y'⟩ ⟨a1, a2, a3⟩ ⟨b1, b2, b3⟩
  dsimp only at a1 a2 a3 b1 b2 b3
  have k (v : I) := (a3 _ v.2.1 v.2.2).symm.trans (b3 _ v.2.1 v.2.2)
  obtain rfl : y = y' := by simpa [(sy a1).self o.1.place, (sy b1).self o.1.place] using k o
  refine Prod.ext (H.injOn a1 b1 ((sy a1).ext (sy b1) st (mem o) (fun g => add_right_cancel ((a2 g).symm.trans (b2 g)))
    fun z hz => ⟨⟨_, F.mover_mem z⟩, ?_⟩)) rfl
  rw [Subgroup.mk_smul, F.mover_smul]
  exact add_right_cancel (k ⟨_, (hZ z).1 hz⟩)

theorem corner_in (hF : F.F1) (hS : S.L1) (hp : (p : A) ∈ nonunits A) {ρ : MatRep F.G ι R} {b c s s'} (hb : IsArrow A S ρ b s false)
    (hc : IsArrow A S ρ.dual c s' true) (N : Submodule A R) (h1 : ∀ g h, c g ⬝ᵥ b h ∈ N) (h2 : ∀ v g, lc v b c s s' g ∈ N) :
    ∃ e, IsCorner A S b c e ∧ ∀ g, e g ∈ N := by
  obtain ⟨e, a, u, m⟩ := exists_cochain hF hS hp (X := N) (fun g h => ⟨_, h1 g⁻¹ h⟩)
    (.of_injective N.subtype N.injective_subtype (cont_dot ((isContCocycle_inertiaOff hc).cont.comp continuous_fst.inv) ((isContCocycle_inertiaOff hb).cont.comp continuous_snd)))
    (fun g h l => Subtype.ext (by simp only [Submodule.coe_add, row_mul hc, col_mul hb, dotProduct_add]; ring))
    (fun g h o => by simp [(isContCocycle_inertiaOff hb).unr h o, (isContCocycle_inertiaOff hc).unr _ (inv_off o)])
    fun v hv => ⟨fun g => ⟨_, h2 v g⟩, .of_injective N.subtype N.injective_subtype ((lc_cont hb hc v).comp continuous_subtype_val),
      fun g h => Subtype.ext (lc_mul hb hc hv g.2 h.2)⟩
  exact ⟨fun g => e g, ⟨fun g h => congrArg Subtype.val (m g h), a.map N.subtype, fun g o => congrArg Subtype.val (u g o)⟩, fun g => (e g).2⟩

theorem algHom_mvec {R' l : Type} [CommRing R'] [Algebra A R'] (f : R →ₐ[A] R') (M : Matrix l m A) (x i) :
    f (mvec M x i) = mvec M (fun j => f (x j)) i := map_matVec f.toLinearMap M x i

theorem exists_univ (B : Matrix m m A) (B' : Matrix m' m' A) : ∃ (U : Type) (_ : CommRing U) (_ : Algebra A U) (x : m → U) (y : m' → U),
    mvec B x = 0 ∧ mvec B' y = 0 ∧ ∀ (R : Type) [CommRing R] [Algebra A R] (x' : m → R) (y' : m' → R), mvec B x' = 0 → mvec B' y' = 0 →
      ∃ f : U →ₐ[A] R, (fun i => f (x i)) = x' ∧ (fun i => f (y i)) = y' := by
  let X : m ⊕ m' → MvPolynomial (m ⊕ m') A := .X
  let I := Ideal.span (.range (mvec B fun i => X (.inl i)) ∪ .range (mvec B' fun i => X (.inr i)))
  refine ⟨_ ⧸ I, inferInstance, inferInstance, fun i => Ideal.Quotient.mkₐ A I (X (.inl i)), fun i => Ideal.Quotient.mkₐ A I (X (.inr i)),
    funext fun i => (algHom_mvec ..).symm.trans (Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.subset_span (.inl ⟨i, rfl⟩))),
    funext fun i => (algHom_mvec ..).symm.trans (Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.subset_span (.inr ⟨i, rfl⟩))), fun R _ _ x y hx hy => ?_⟩
  have : I ≤ RingHom.ker (MvPolynomial.aeval (R := A) (Sum.elim x y)) :=
    Ideal.span_le.2 (by rintro _ (⟨i, rfl⟩ | ⟨i, rfl⟩) <;> simp [algHom_mvec, X, hx, hy])
  exact ⟨Ideal.Quotient.liftₐ I _ fun _ h => this h, funext fun i => MvPolynomial.aeval_X (Sum.elim x y) (.inl i),
    funext fun i => MvPolynomial.aeval_X (Sum.elim x y) (.inr i)⟩

theorem tripleMatrix {ρ : MatRep F.G ι A} (hρ : ρ.IsRep A S.set) {B : Matrix m m A} {u s} (hF : F.F1) (hS : S.L1)
    (h : ArrowsBy S ρ false B u s) {B' : Matrix m' m' A} {u' s'} (h' : ArrowsBy S ρ.dual true B' u' s') : ∃ P : S.H → Matrix m' m A,
    ∀ (R : Type) [CommRing R] [Algebra A R] (x : m → R) (y : m' → R) e, mvec B x = 0 → mvec B' y = 0 →
      IsCorner A S (fun g => mvec (u g) x) (fun g => mvec (u' g) y) e → ∀ a ∈ S.U,
      triple S (fun g => mvec (u g) x) (fun g => mvec (u' g) y) (fun v => mvec (s v) x) (fun v => mvec (s' v) y) e a = y ⬝ᵥ mvec (P a) x := by
  obtain ⟨U, _, _, x, y, hx, hy, H⟩ := exists_univ B B'
  let L : Matrix m' m A →ₗ[A] U := ⟨⟨fun P => y ⬝ᵥ mvec P x, fun _ _ => by simp [mvec, dotProduct, add_smul, Finset.sum_add_distrib, mul_add]⟩,
    fun _ _ => by simp [mvec, dotProduct, mul_smul, ← Finset.smul_sum]⟩
  have m1 (M' : Matrix ι m' A) (M : Matrix ι m A) : mvec M' y ⬝ᵥ mvec M x ∈ LinearMap.range L := ⟨M'ᵀ * M, by
    show y ⬝ᵥ _ = _
    rw [matVec_mul, ← map_mulVec, dotProduct_mulVec, transpose_map, vecMul_transpose, map_mulVec]⟩
  have m2 (v g) : lc v (fun g => mvec (u g) x) (fun g => mvec (u' g) y) (fun v => mvec (s v) x) (fun v => mvec (s' v) y) g ∈ LinearMap.range L := by
    unfold lc; split_ifs <;> exact m1 _ _
  obtain ⟨e, he, m3⟩ := corner_in hF hS hρ.p_mem ((h U).1 x hx) ((h' U).1 y hy) _ (fun _ _ => m1 _ _) m2
  have K (a) : ∃ P : Matrix m' m A, y ⬝ᵥ mvec P x =
      triple S (fun g => mvec (u g) x) (fun g => mvec (u' g) y) (fun v => mvec (s v) x) (fun v => mvec (s' v) y) e a :=
    LinearMap.mem_range.1 ((LinearMap.range L).sum_mem fun v _ => sub_mem (m3 _) (m2 _ _))
  choose P hP using K
  refine ⟨P, fun R _ _ x' y' e' hx' hy' he' a ha => ?_⟩
  obtain ⟨f, rfl, rfl⟩ := H R x' y' hx' hy'
  rw [← indep (hρ.base R) ((h R).1 _ hx') ((h' R).1 _ hy') he' (e' := fun g => f (e g))
    ⟨fun g h => by simp [he.mul, dotProduct, algHom_mvec], he.cont.map f.toLinearMap, fun g o => by simp [he.unr g o]⟩ ha]
  simpa only [triple, thetaAt, dotProduct, map_sum, _root_.map_sub, apply_ite f, _root_.map_mul, algHom_mvec] using congrArg f (hP a).symm

end ArtinAllFields.Gal.Mx
