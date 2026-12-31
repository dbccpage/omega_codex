import Gln.ArtinConjecture.AllFields.EveryField.Automorphy.CriticalPoints.Support.CriticalComplex
import Gln.ArtinConjecture.AllFields.EveryField.Automorphy.CriticalPoints.Defs
import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Summands.DiagonalBlocks
noncomputable section
namespace ArtinAllFields.EF.LocalAtP.CriticalPoints₂.CriticalSupport
open ArtinSoluble ArtinSoluble.CA Gal RankInduction₂ IsLocalRing Function
open ArtinSoluble.L (PField)
open EveryFieldAutomorphy (Dom IntegerSubring₂)
open Pat (OO)
variable {p n : ℕ} [Fact p.Prime] {D : Setting p} {S : D.K.Lev} {O U W R : Type} [CommRing O] [CommRing R] [CommRing W] [IsScal p W] [Algebra ℤ_[p] W]
attribute [local instance] Fr.completeNoetherianLocal_powerSeries
seal Sh.Num.cx Sh.Num.op Sh.Num.sharp Sh.Num.blkWild

theorem injective {C : Type} [Field C] (J : W →+* C) (h : (p : C) ≠ 0) : Injective J := (RingHom.injective_iff_ker_eq_bot J).2 <| by_contra fun n => h <|
  (map_natCast J p).symm.trans ((eq_maximalIdeal ((RingHom.ker_isPrime J).isMaximal n)).ge IsScal.p_mem)

theorem mem_radical (J : W →+* R) {I : Ideal R} {r : R} (h : ∀ (L : Type) [Field L] [CharZero L] (g : R →+* L), g r ≠ 0 → ∃ c ∈ I, g c ≠ 0) : p * r ∈ I.radical := by
  rw [Ideal.radical_eq_sInf]
  refine Ideal.mem_sInf.2 fun P ⟨le, _⟩ => by_contra fun n => ?_
  rw [← P.algebraMap_residueField_eq_zero, map_mul, map_natCast] at n
  have := (RingHom.charZero_iff (injective ((algebraMap R P.ResidueField).comp J) (left_ne_zero_of_mul n))).1 IsScal.charZero
  obtain ⟨c, m, ne⟩ := h _ _ (right_ne_zero_of_mul n)
  exact ne (P.algebraMap_residueField_eq_zero.2 (le m))

theorem exists_scalars (𝔱 : ComplexChoices W D) {C : Type} [Field C] [CharZero C] (J : W →+* C) (I : PadicAlgCl p →+* C) (h : ∀ u a, J (𝔱.j u a) = I a) :
    ∃ E : PField p, FiniteDimensional ℚ_[p] E ∧ ∃ (O : Type) (_ : CommRing O) (_ : IsDomain O) (ζ : ℤ_[p] →+* O) (j : ∀ u, An.NormalClosureIntegers (𝔱.V.𝒦 u) →+* O) (a : O →+* W) (i : O →+* IntegerSubring₂ E),
      ζ.Finite ∧ (∀ u x, a (j u x) = 𝔱.j u x) ∧ (∀ u x, (i (j u x)).1 = x) ∧ ∀ x, J (a x) = I (i x) := by
  have inj := injective J (NeZero.ne _)
  obtain ⟨E, fd, le⟩ : ∃ E : PField p, FiniteDimensional ℚ_[p] E ∧ ∀ u, An.NormalClosureIntegers (𝔱.V.𝒦 u) ≤ IntegerSubring₂ E :=
    ⟨⨆ u, IntermediateField.normalClosure ℚ_[p] (𝔱.V.𝒦 u) (PadicAlgCl p), inferInstance, fun u _ m => (An.WeightCharacter.mem_OK_iff.1 m).imp_left
      (le_iSup (fun u => IntermediateField.normalClosure ℚ_[p] (𝔱.V.𝒦 u) (PadicAlgCl p)) u ·)⟩
  have fib {T : Type} [CommRing T] (I : T →+* C) : ∃ (O : Type) (_ : CommRing O) (a : O →+* W) (i : O →+* T), Injective i ∧ (∀ x, J (a x) = I (i x)) ∧
      ∀ {Z : Type} [CommRing Z] (f : Z →+* W) (g : Z →+* T), (∀ x, J (f x) = I (g x)) → ∃ j : Z →+* O, ∀ x, a (j x) = f x ∧ i (j x) = g x :=
    ⟨(J.comp (.fst W T)).eqLocus (I.comp (.snd W T)), inferInstance, .comp (.fst W T) (Subring.subtype _), .comp (.snd W T) (Subring.subtype _),
      fun x y e => Subtype.ext (Prod.ext (inj (x.2.trans ((congrArg I e).trans y.2.symm))) e), (·.2), fun f g h => ⟨(f.prod g).codRestrict _ h, fun _ => ⟨rfl, rfl⟩⟩⟩
  obtain ⟨O, _, a, i, inj, e, ex⟩ := fib (I.comp (IntegerSubring₂ E).subtype)
  choose j ha hi using fun u => ex (𝔱.j u) (Subring.inclusion (le u)) (h u)
  have m := An.BlockExistence.mem_V (D.K.prime_place (D.K.prime (D.B.place 1))) (D.place_mem_V.2 (map_one _))
  have u := 𝔱.V.idx.symm ⟨⟨_, D.V_subset m⟩, m⟩
  obtain ⟨ζ, hζ⟩ : ∃ ζ : ℤ_[p] →+* O, i.comp ζ = EveryFieldAutomorphy.DomainFamilyAlgebra.zp E := ⟨(j u).comp ((algebraMap ℤ_[p] (PadicAlgCl p)).codRestrict _ fun a =>
    An.WeightCharacter.mem_OK_iff.2 ⟨IntermediateField.algebraMap_mem _ a.1, (EveryFieldAutomorphy.DomainFamilyAlgebra.zp E a).2.2⟩), RingHom.ext fun _ => hi u _⟩
  have fin {T : Type} [CommRing T] (i : O →+* T) (inj : Injective i) (h : (i.comp ζ).Finite) : ζ.Finite := by
    algebraize [ζ, i, i.comp ζ]
    exact Module.Finite.of_injective (IsScalarTower.toAlgHom ℤ_[p] O T).toLinearMap inj
  exact ⟨E, fd, O, _, inj.isDomain i, ζ, j, a, i, fin i inj (hζ ▸ EveryFieldAutomorphy.DomainFamilyAlgebra.finite_padicInt_integers E), ha, fun u x => congrArg Subtype.val (hi u x), e⟩

theorem frame_co (𝔣 : RankInduction₂.Frame W n S) (k) : 𝔣.ι.comp (Fr.const _) (CriticalCoordinate.of 𝔣.y (.X 𝔣.w) k) - k.dat (uT _ _ n) ∈ rel₀ (OO W) n S := by
  have z {a b : 𝕋 (OO W) D.K n} (h : a = b) : a - b ∈ rel₀ (OO W) n S := by simp [h]
  obtain _ | ⟨v, i, g⟩ | ⟨v, i⟩ | ⟨v, i⟩ := k
  exacts [z ((𝔣.ι_X _).trans (congrArg _ 𝔣.var_w)), 𝔣.δ v g i, z (𝔣.η v i), z (𝔣.s v i)]

theorem frame_small (𝔣 : RankInduction₂.Frame W n S) (k) : CriticalCoordinate.of 𝔣.y (.X 𝔣.w) k - k.base ∈ maximalIdeal _ := fun u => by
  have : Nontrivial (OO 𝔣.Λ) := 𝔣.ι.domain_nontrivial
  refine add_mem (le_maximalIdeal (fun e => by simpa [e] using 𝔣.inj) (frame_co 𝔣 k))
    (CriticalCoordinate.dat_small (P := uT (OO W) D.K n) (fun a => by rw [uT, Rep.dat_co_of]; exact Ser.X_mem a) k) ?_
  generalize 𝔣.ι.comp (Fr.const _) = f
  simpa using u.map f

theorem has_eqn {𝔣 : RankInduction₂.Frame W n S} {𝔫} {τ : 𝔣.Tower 𝔫} {g : _ →+* R} {val r} (h : 𝔣.Has τ g val)
    (e : Eqn (S := S) (g.comp 𝔣.x) ((𝔫.sharp 𝔣.y.st).obj τ) (g ∘ HeckeIndex.val (uT _ _ n)) (Sh.top (n + 1) 𝔫.K) r) : r = 0 := by
  obtain ⟨ei, c, h⟩ := h
  have : Ann (fun a : HeckeIndex S => 𝔣.op τ g (𝔫.hecke _ S _ a.1 a.2)) (g ∘ HeckeIndex.val (uT _ _ n)) (Sh.top (n + 1) 𝔫.K) r := by delta RankInduction₂.Frame.op RankInduction₂.Frame.cx; exact e.1
  exact this.eq_zero (𝔣.exists_opHom τ g) c fun a T => by rw [h, h]; exact (ei ⟨a.1, _⟩ a.1.2 a.2 T).1

theorem mem_family (𝔱 : ComplexChoices W D) (dp : S.IsDeep) {b} (hb : b + D.N ≤ n + 1) {r : 𝕋 (OO W) D.K n} (h : ∀ (L : Type) [Field L] [CharZero L] (g : 𝕋 (OO W) D.K n →+* L),
    Eqn (S := S) (g.comp (𝔱.fr n S).x) ((𝔱.𝔫.sharp (𝔱.fr n S).y.st).obj (𝔱.crit n b S)) (g ∘ HeckeIndex.val (uT _ _ n)) (Sh.top (n + 1) 𝔱.𝔫.K) (g r)) :
    ∃ k : ℕ, ∀ J m, (p * r) ^ k ∈ 𝔱.family n b S J m := by
  simp only [← Ideal.mem_iInf]
  refine mem_radical ((algebraMap (OO W) _).comp (Fr.const W)) fun L _ _ g ne => ?_
  obtain ⟨_, fin⟩ := InductionComplexes.fin_crit 𝔱 dp hb
  obtain ⟨Q, ne, H⟩ := Eqn.spread (x := (𝔱.fr n S).x) (InductionComplexes.frame_datum_valid_of_isDeep _ dp) fin ((ae_lim _).comp _) (h L g) ne
  refine ⟨Q.eval (HeckeIndex.val (uT _ _ n)), ?_, by rwa [MvPolynomial.eval₂_comp]⟩
  simp only [ComplexChoices.family, Ideal.mem_iInf, RingHom.mem_ker, MvPolynomial.eval₂_comp]
  exact fun _ _ R _ _ g pt _ _ _ => pt.has.elim fun _ k => has_eqn k.1 (H g _)

theorem crit_eq (𝔱 : ComplexChoices W D) : letI 𝔣 := 𝔱.fr (2 * D.b) S
    𝔱.crit (2 * D.b) 0 S = (𝔱.𝔫.blkWild 𝔣.y.st 𝔱.V.blk).obj (test 𝔱.V 𝔣.y (fun u => (algebraMap W _).comp (𝔱.j u)) (.X 𝔣.w)) := by
  have s (k : Fin D.N) : (sh 0 k : Fin (2 * D.b + 1)) = k := by simp [sh]
  have r (i) : 𝔱.roots (2 * D.b) 0 S i = fun u k => algebraMap (𝔱.fr (2 * D.b) S).Λ _ (roots 𝔱.V (𝔱.fr (2 * D.b) S).y u k) := by
    have (A : Type) [CommRing A] [IsLocalRing A] [Algebra ℤ_[p] A] (y : Sh.Datum D.N A S) := map_roots 𝔱.V y (algebraMap A (Sh.TruncatedStageRing A i.1)) rfl (y.st.at_ i) fun _ _ _ => rfl
    simp only [this]; simp only [ComplexChoices.roots, roots, s]
  have a (A : Type) [CommRing A] [IsLocalRing A] [Algebra W A] (j) : algebraMap W (Sh.TruncatedStageRing A j) = (algebraMap A _).comp (algebraMap W A) := rfl
  rw [ComplexChoices.crit, InductionComplexes.onBlock_eq 𝔱 (zero_add _).le]
  delta test An.Block.blk
  simp only [r, a, RingHom.comp_assoc]; rfl

theorem rel₀_le (𝔱 : ComplexChoices W D) (b J m) : rel₀ (OO W) n S ≤ 𝔱.family n b S J m := by
  simp only [ComplexChoices.family, le_iInf_iff]; exact fun _ _ _ _ h _ _ _ => le_sup_left.trans h.ker

theorem rev_datOf [Nontrivial R] (π : Par D.K n R) (P : EveryFieldAutomorphy.Sol D.K n R) (v i) : (datOf π P).rev v i = (P.x (frob v.1)).charpolyRev.coeff i := by
  have : (datOf π P).Q v = (P.x (frob v.1) - 1).charpoly := (Summands₂.mon_charpoly _).eq_poly
  rw [Dat.rev, this, ← (Matrix.scalar _).map_one, Matrix.charpoly_sub_scalar, ← Matrix.reverse_charpoly]
  simp [Polynomial.comp_assoc, Polynomial.reverse]

theorem small_datOf [IsLocalRing R] {π : Par D.K n R} {P : EveryFieldAutomorphy.Sol D.K n R} (h : ∀ a, ¬ IsUnit (π.co a)) (sol : EveryFieldAutomorphy.IsSol S P) : ∀ a, (datOf π P).co a ∈ maximalIdeal R
  | .par a => h a
  | .η v i => sol.η_res v i
  | .a v i => by
    have : (P.x (frob v.1) - 1).map (residue R) = 0 := Matrix.ext fun i k => (residue_eq_zero_iff _).2 (sol.rep.res _ i k)
    change (P.x (frob v.1) - 1).charpoly.coeff i ∈ _
    rw [← residue_eq_zero_iff, ← Polynomial.coeff_map, ← Matrix.charpoly_map, this, Matrix.charpoly_zero]; simp [i.2.ne]

theorem roots_mark {𝔫} (V : An.Block D 𝔫) {E : PField p} {B : Dom E} [Algebra ℤ_[p] B] {π : Par D.K (2 * D.b) B} {m} (mk : IsMarked π m) {y : Sh.Datum D.N B S}
    (e : ∀ (v : WildPrime D.K) i (g : Dec v.1), y.δ i (S.loc v.1.place g.1) = π.δ v g i) (b : B.Pt) (al : ∀ z : ℤ_[p]ˣ, b.f (algebraMap ℤ_[p] B z) = EveryFieldAutomorphy.toQ z) (u i) :
    b.f (roots V y u i) * m (V.idx u) i b = p ^ 0 * V.q u ^ (V.𝒱.hw i + i.rev) := by
  obtain ⟨g, hg⟩ : ∃ g : Dec (V.idx u).1.1, g.1 = frob (V.idx u).1.1 := ⟨⟨_, (Sh.FixedFieldPlaces.isFrob_frob _).mem_D⟩, rfl⟩
  let f := b.f.toMonoidHom.comp (Units.coeHom B)
  have h : f (y.δ i (S.loc (V.idx u).1.1.place g.1) ^ cond (V.s u) (1 : ℤ) (-1)) = f (Units.map (algebraMap ℤ_[p] B).toMonoidHom (D.K.ε g.1 ^ D.h i)) * m (V.idx u) i b := by
    convert mk.mark _ g i b hg using 1
    · rw [← e, V.s_eq, LocusDeterminant.loc_eq, LocusDeterminant.loc_eq]; cases up (V.idx u).1.1 <;> simp [f]
    · rw [map_zpow, map_zpow, ← al]; rfl
  rw [roots, An.Places.ordRoots, map_mul, map_pow, map_natCast, ← hg, mul_assoc]
  rw [show ∀ x : Bˣ, b.f x = f x from fun _ => rfl, map_mul, mul_assoc, ← h, ← map_mul, inv_mul_cancel]; simp

theorem phi_or (dp : S.IsDeep) {𝔫} (V : An.Block D 𝔫) {E : PField p} {B : Dom E} [Algebra ℤ_[p] B] {π : Par D.K (2 * D.b) B} {m} (mk : IsMarked π m) {P} {y : Sh.Datum D.N B S} (sm : y.Small)
    (e : ∀ k, CriticalCoordinate.of y π.w k = k.dat (datOf π P)) (b : B.Pt) (al : ∀ z : ℤ_[p]ˣ, b.f (algebraMap ℤ_[p] B z) = EveryFieldAutomorphy.toQ z) (j : ∀ u, An.NormalClosureIntegers (V.𝒦 u) →+* B) (hj : ∀ u a, b.f (j u a) = a) (d) :
    (V.Φ S (b.f π.w) (m · · b)).SupportContains (fun v => π.δ v) P b.f ∨ ∃ r ≠ 0, Eqn (S := S) ((b.f.comp (std B)).comp (Sh.lim B)) (tow V y j π.w) (b.f ∘ HeckeIndex.val (datOf π P)) d r := by
  have ok := sm.ok dp B.p_nonunit
  have rev (v i) : b.f ((datOf π P).rev v i) = ((P.map b.f).x (frob v.1)).charpolyRev.coeff i := by
    refine (Fr.map_rev b.f (fun i => ?_) i).trans (rev_datOf (π.map b.f) _ v i)
    simp only [datOf]
    rw [← Polynomial.coeff_map, ← Matrix.charpoly_map, ← RingHom.mapMatrix_apply, map_sub, map_one]; rfl
  obtain ⟨c, fin⟩ := test_fin V y j π.w ok
  obtain ⟨_, be⟩ := fin.betti ok ((ae_lim B).comp (b.f.comp (std B))) (.inl rfl)
  refine (eigen_or be (NeZero.ne _) hecke_comm (b.f ∘ HeckeIndex.val (datOf π P)) d).imp ?_ (.imp fun _ => .imp_right .mk)
  rintro ⟨x, ne, h⟩
  obtain ⟨c, dv⟩ := roots_dvd V y
  refine ⟨⟨E, B, b, b.f.comp (std B), fun a => congrArg b.f (std_const a), j, hj, y, sm, fun v g i => congrArg b.f (e (.δ v.1 i g)), ?_⟩, π.w, 0, c, roots V y, rfl,
    fun u i => ⟨dv u i, roots_mark V mk (fun v i g => e (.δ v i g)) b al u i⟩, d, x, ne, fun v n i => ?_⟩
  · rintro v ⟨_, _⟩ ⟨⟩ i
    exact ⟨congrArg b.f (e (.η v i)), (congrArg b.f (e (.s v i))).trans (by simp [CriticalCoordinate.dat, rev])⟩
  · exact (h (⟨v, n⟩, i)).trans (congrArg (· • x) (rev _ i))

variable [CommRing U] [IsCNL U] [Finite (ResidueField U)] [Algebra ℤ_[p] U] {c : O →+* U} {y : Sh.Datum D.N U S} {w : U} (un : IsUniv c y w) (dp : S.IsDeep)
include un dp

theorem exists_pow_mem_family (𝔱 : ComplexChoices W D) (j : ∀ u, An.NormalClosureIntegers (𝔱.V.𝒦 u) →+* O) (a : O →+* W) (ha : ∀ u x, a (j u x) = 𝔱.j u x) {Q : MvPolynomial (HeckeIndex S) U}
    (H : ∀ {R : Type} [CommRing R] (f : U →+* R) t, Eqn (f.comp ((std U).comp (Sh.lim U))) (tow 𝔱.V y (fun u => c.comp (j u)) w) t (Sh.top D.N 𝔱.𝔫.K) (Q.eval₂ f t)) :
    ∃ (G : U →+* 𝕋 (OO W) D.K (2 * D.b)) (k : ℕ), (∀ x, G (c x) = algebraMap (OO W) _ (Fr.const W (a x))) ∧ (∀ k, G (CriticalCoordinate.of y w k) - k.dat (uT _ _ _) ∈ rel₀ (OO W) _ S) ∧
      ∀ J m, (p * Q.eval₂ G (HeckeIndex.val (uT _ _ _))) ^ k ∈ 𝔱.family (2 * D.b) 0 S J m := by
  simp only [exists_and_left]
  refine .imp (fun G => .imp_right (.imp_right (mem_family 𝔱 dp (zero_add _).le))) ?_
  rw [crit_eq]
  generalize 𝔱.fr (2 * D.b) S = 𝔣
  have hp : ¬ IsUnit (p : 𝔣.Λ) := fun h => IsScal.p_mem (O := W) (by simpa using h.map MvPowerSeries.constantCoeff)
  obtain ⟨φ, _, sc, co⟩ := un.ex hp ((algebraMap W _).comp a) _ (frame_small 𝔣) fun v i => by
    simp only [CriticalCoordinate.of, LocusDeterminant.loc_eq]
    exact ⟨by simp, (LocusDeterminant.isCont hp ((Units.coeHom _).comp (𝔣.y.δ i)) (𝔣.small.δ i)).comp (map_continuous ((S.incl v.1).comp (LocusDeterminant.ab v.1))),
      fun g t => congrArg Units.val (𝔣.tors i _ ((S.incl v.1).toMonoidHom.isOfFinOrder (LocusDeterminant.cl_eq g ▸ t.2)))⟩
  refine ⟨(𝔣.ι.comp (Fr.const _)).comp φ, fun x => ?_, fun k => by rw [RingHom.comp_apply, co]; exact frame_co 𝔣 k, fun L _ _ g => ?_⟩
  · rw [RingHom.comp_apply, sc]; exact 𝔣.scalar fun _ => a x
  have e (u) : φ.comp (c.comp (j u)) = (algebraMap W _).comp (𝔱.j u) := RingHom.ext fun x => by simp [sc, ha]
  have := (tow_change 𝔱.V y (fun u => c.comp (j u)) w (un.small.ok dp un.p_mem) hp φ 𝔣.small co (g.comp 𝔣.ι)).1 (H _ (g ∘ HeckeIndex.val (uT _ _ _)))
  rw [funext e] at this
  rw [MvPolynomial.eval₂_comp_left, RankInduction₂.Frame.x]
  simpa only [RingHom.comp_assoc] using this

theorem to_dom {𝔫} (V : An.Block D 𝔫) {E : PField p} {B : Dom E} {π : Par D.K (2 * D.b) B} {m} (mk : IsMarked π m) {P} (sol : EveryFieldAutomorphy.IsSol S P) (b : B.Pt)
    (j : ∀ u, An.NormalClosureIntegers (V.𝒦 u) →+* O) (i : O →+* IntegerSubring₂ E) (hi : ∀ u x, (i (j u x)).1 = x) (no : ¬ (V.Φ S (b.f π.w) (m · · b)).SupportContains (fun v => π.δ v) P b.f) (d) :
    ∃ (ψ : U →+* B) (Q : MvPolynomial (HeckeIndex S) U), (∀ x, ψ (c x) = algebraMap _ _ (i x)) ∧ (∀ k, ψ (CriticalCoordinate.of y w k) = k.dat (datOf π P)) ∧ Q.eval₂ ψ (HeckeIndex.val (datOf π P)) ≠ 0 ∧
      ∀ {R : Type} [CommRing R] (f : U →+* R) t, Eqn (f.comp ((std U).comp (Sh.lim U))) (tow V y (fun u => c.comp (j u)) w) t d (Q.eval₂ f t) := by
  obtain ⟨_, al⟩ : ∃ _ : Algebra ℤ_[p] B, ∀ z : ℤ_[p]ˣ, b.f (algebraMap ℤ_[p] B z) = EveryFieldAutomorphy.toQ z := ⟨((algebraMap _ B).comp (EveryFieldAutomorphy.DomainFamilyAlgebra.zp E)).toAlgebra, fun z => b.lin (EveryFieldAutomorphy.DomainFamilyAlgebra.zp E z)⟩
  obtain ⟨ψ, _, sc, co⟩ := un.ex B.p_nonunit ((algebraMap _ B).comp i) _ (CriticalCoordinate.dat_small (small_datOf mk.small sol)) mk.chr
  have sm : (y.map ψ).Small := ⟨fun i h => by simpa only [map_sub, map_one] using! map_nonunit ψ _ (un.small.δ i h), fun v i => map_nonunit ψ _ (un.small.η v i)⟩
  have e (k) : ψ (CriticalCoordinate.of y w k) = CriticalCoordinate.of (y.map ψ) π.w k := by cases k; exacts [co _, rfl, rfl, rfl]
  have ok := un.small.ok dp un.p_mem
  obtain ⟨r, ne, h⟩ := (phi_or dp V mk sm (fun k => (e k).symm.trans (co k)) b al (fun u => ψ.comp (c.comp (j u))) (fun u x => by simp [sc, b.lin, hi]) d).resolve_left no
  replace h := (tow_change V y (fun u => c.comp (j u)) w ok B.p_nonunit ψ sm e _).2 h
  obtain ⟨_, fin⟩ := test_fin V y (fun u => c.comp (j u)) w ok
  obtain ⟨Q, ne, H⟩ := Eqn.spread ok fin ((ae_lim U).comp (std U)) h ne
  rw [show (b.f.comp (std B)).comp ((Fr.const B).comp ψ) = b.f.comp ψ from RingHom.ext fun _ => congrArg b.f (std_const _), ← MvPolynomial.eval₂_comp_left] at ne
  exact ⟨ψ, Q, sc, co, ne_zero_of_map ne, H⟩

end ArtinAllFields.EF.LocalAtP.CriticalPoints₂.CriticalSupport
