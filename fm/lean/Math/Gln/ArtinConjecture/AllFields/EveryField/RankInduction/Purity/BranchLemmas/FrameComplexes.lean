import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Purity.BranchLemmas.UniversalDeformation
import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Purity.BranchLemmas.EigenlineToBranch
import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Purity.BranchLemmas.SummandHeckeData
import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Purity.ThetaValues
import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Purity.ThetaDeformationDefs
import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Branches.Loci
import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Exchange.GaloisLoci
import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Exchange.Join.Basic
import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Exchange.Join.OrderingAction
import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Exchange.Join.FlatLinePoint
import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Exchange.Join.ThetaValues
noncomputable section
set_option linter.unusedSectionVars false
namespace ArtinAllFields.EF.RankInduction₂.Purity₃.BranchLemmas
open CategoryTheory IsLocalRing Gal
open Pat (OO ultraLimitHom StageIndex₂)
open HomologicalComplex (homologyMap)
open scoped Polynomial
variable {R K κ : Type} [CommRing R] [Field K] [Field κ] {Ω : Type*} [Ring Ω]

def eigs (P : Subring Ω) (v : Ω →+ R) (v' : Ω →+ K) : Subring (R × K) where
  carrier := {x | ∃ U ∈ P, ∀ T, v (T * U) = x.1 * v T ∧ v' (T * U) = x.2 * v' T}
  zero_mem' := ⟨0, by simp⟩
  one_mem' := ⟨1, by simp⟩
  neg_mem' := fun ⟨U, m, h⟩ => ⟨-U, neg_mem m, by simp [h]⟩
  add_mem' := fun ⟨U, m, h⟩ ⟨V, m', k⟩ => ⟨U + V, add_mem m m', by simp [h, k, mul_add, add_mul]⟩
  mul_mem' := fun ⟨U, m, h⟩ ⟨V, m', k⟩ => ⟨V * U, mul_mem m' m, by simp [h, k, ← mul_assoc]⟩

theorem eigs_eval {T : Type} [CommRing T] {P : Subring Ω} {v : Ω →+ R} {v' : Ω →+ K} (o : v 1 = 1) (o' : v' 1 = 1) {g : T →+* R} {g' : T →+* K} {x y}
    (h : ∀ t, (g t, g' t) ∈ eigs P v v') (k : (x, y) ∈ eigs P v v') (Q : T[X]) : ∃ U ∈ P, v U = Q.eval₂ g x ∧ v' U = Q.eval₂ g' y := by
  obtain ⟨U, m, e⟩ := (eigs P v v').sum_mem (t := .range (Q.natDegree + 1)) fun i _ => mul_mem (h (Q.coeff i)) (pow_mem k i)
  exact ⟨U, m, by simpa [o, o', Prod.fst_sum, Prod.snd_sum, Polynomial.eval₂_eq_sum_range] using e 1⟩

theorem closure_comm {Y : ArtinAllFields.OperatorCalculus.Cx R} {op : Ω → (Y ⟶ Y)} (hom : ∃ f : Ω →+* End Y, ⇑f = op) {s : Set Ω} {H} (h : ∀ U ∈ s, ArtinAllFields.OperatorCalculus.Htpy (op (U * H)) (op (H * U)))
    {U} (m : U ∈ Subring.closure s) (j) : homologyMap (op (U * H - H * U)) j = 0 := by
  obtain ⟨f, rfl⟩ := hom
  let F : End Y →+* End (Y.homology j) := .mk' ⟨⟨fun f => homologyMap f j, HomologicalComplex.homologyMap_id ..⟩, fun _ _ => HomologicalComplex.homologyMap_comp ..⟩
    fun _ _ => HomologicalComplex.homologyMap_add ..
  have := (Subring.closure_le (t := (Subring.centralizer {F.comp f H}).comap (F.comp f))).2 (by
    rintro U m _ rfl
    rw [← map_mul, ← map_mul]
    exact (h U m).some.symm.homologyMap_eq j) m _ rfl
  change F.comp f _ = 0
  rw [map_sub, map_mul, map_mul, this, sub_self]

theorem exists_gen {J : Ideal R} [J.IsPrime] (g : R →+* K) (e : RingHom.ker g = J) : ∃ σ : FractionRing (R ⧸ J) →+* K, σ.comp (gen J) = g := by
  subst e
  exact ⟨IsFractionRing.lift g.kerLift_injective, RingHom.ext fun _ => IsFractionRing.lift_algebraMap g.kerLift_injective _⟩

theorem gen_zero {J : Ideal R} {a} : gen J a = 0 ↔ a ∈ J := SetLike.ext_iff.1 (TowerConstituents.ker_gen J) a

theorem gen_frac {J : Ideal R} [J.IsPrime] (x : FractionRing (R ⧸ J)) : ∃ a, ∃ b ∉ J, gen J b * x = gen J a := by
  obtain ⟨⟨a, b, h⟩, e⟩ := IsLocalization.surj (nonZeroDivisors (R ⧸ J)) x
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective a
  obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective b
  exact ⟨a, b, fun m => nonZeroDivisors.ne_zero h (Ideal.Quotient.eq_zero_iff_mem.2 m), (mul_comm _ _).trans e⟩

open Polynomial in
theorem simple_root [CharZero K] {g : R →+* K} {x} (h : g.IsIntegralElem x) : ∃ P : R[X], P.eval₂ g x = 0 ∧ P.derivative.eval₂ g x ≠ 0 := by
  obtain ⟨P, m, r⟩ := h
  by_contra! z
  have (n : ℕ) : (derivative^[n] P).eval₂ g x = 0 := by
    induction n with
    | zero => exact r
    | succ n ih => rw [Function.iterate_succ_apply', z _ ih]
  have := this P.natDegree
  rw [eq_C_of_natDegree_le_zero ((natDegree_iterate_derivative P _).trans (Nat.sub_self _).le), eval₂_C, coeff_iterate_derivative, zero_add, m.coeff_natDegree] at this
  simp at this

open Polynomial in
theorem factor_eq {k} {A B A' B' : R[X]} (m : Summands₂.Mon k B) (m' : Summands₂.Mon k B') (s : (A * B).Separable) (e : A * B = A' * B') (n : ∀ i, (B'.coeff i - B.coeff i) ^ 2 = 0) : B = B' := by
  nontriviality R
  obtain ⟨a, b, h⟩ := s.isCoprime
  have := ((Commute.all b _).isNilpotent_mul_left ((Polynomial.isNilpotent_iff (P := B' - B)).2 fun i => ⟨2, by simpa using n i⟩)).isUnit_one_add
  exact eq_of_monic_of_dvd_of_natDegree_le m'.monic m.monic (this.dvd_mul_left.1 ⟨a * A' + b * B, by linear_combination a * e - B * h⟩)
    (natDegree_le_natDegree (by rw [m.degree, m'.degree]))

variable {p : ℕ} [Fact p.Prime] {W : Type} [CommRing W] [IsScal p W] [Algebra ℤ_[p] W] {D : Setting p} {A : D.Cls} {n b : ℕ} {S : D.K.Lev} {𝔱 : ComplexChoices W D}
  {𝔶 𝔭 Y : Ideal (𝒰 (OO W) D.K n)} {𝔞 : LevelAlphabet 𝔱 S} {𝔫 : Sh.Num D.K}

section
variable {C : Cut n} {𝔣 : Frame W C.k' S} {Z : Set (𝔣.Ops 𝔫)} {J} (h : 𝔣.HasTheta Z J) {P : Ideal (C.𝕋₃ (OO W) D.K)} (l : C.prod ⊥ J ≤ P)
include h

theorem gen_iota {f : C.𝕋₃ (OO W) D.K →+* R} (k : C.prod ⊥ J ≤ RingHom.ker f) (E : Subring R) (m₀ : ∀ r, f (C.in₀ _ _ r) ∈ E)
    (m₂ : ∀ v i, v.1 ∈ S.primes → f (C.in₂ _ _ (Ser.X _ (.a v i))) ∈ E) (a) : f (C.in₂ _ _ (𝔣.ι a)) ∈ E := by
  obtain ⟨e, he⟩ := 𝔣.exists_equiv
  rw [he]; exact gen_frame k h.w_mem ((le_sup_of_le_left le_sup_left).trans h.rels_le) 𝔣.mem E m₀ m₂ _

include l
theorem sum_finite : letI := (C.in₀ (OO W) D.K).toRingHom.toAlgebra; Algebra.FiniteType (𝕋 (OO W) D.K n) (_ ⧸ P) := by
  let := (C.in₀ (OO W) D.K).toRingHom.toAlgebra
  let := ((Ideal.Quotient.mk J).comp 𝔣.ι).toAlgebra
  have k := l.trans (Ideal.mk_ker (I := P)).ge
  obtain ⟨s, sp⟩ := h.finite.1
  obtain ⟨j, hj⟩ : ∃ j : _ ⧸ J →+* _ ⧸ P, ∀ r, j (Ideal.Quotient.mk J r) = Ideal.Quotient.mk P (C.in₂ _ _ r) :=
    ⟨Ideal.Quotient.lift J ((Ideal.Quotient.mk P).comp (C.in₂ _ _).toRingHom) fun _ => other k, fun _ => rfl⟩
  let t := j '' s ∪ .image2 (fun (v : TamePrime D.K) i => Ideal.Quotient.mk P (C.in₂ _ _ (Ser.X _ (.a v i)))) (Subtype.val ⁻¹' (S.primes : Set D.K.Prime)) .univ
  let E := Algebra.adjoin (𝕋 (OO W) D.K n) t
  refine ⟨Subalgebra.fg_def.2 ⟨t, (s.finite_toSet.image _).union (.image2 _ (S.primes.finite_toSet.preimage Subtype.val_injective.injOn) Set.finite_univ),
    Algebra.eq_top_iff.2 (Ideal.Quotient.mk_surjective.forall.2 (gen_all k h.w_mem E.toSubring E.algebraMap_mem fun r => ?_))⟩⟩
  obtain ⟨c, -, e⟩ := Submodule.mem_span_finset.1 (sp.ge (x := Ideal.Quotient.mk J r) trivial)
  rw [← hj, ← e, map_sum]
  refine Subring.sum_mem _ fun x m => ?_
  rw [show c x • x = Ideal.Quotient.mk J (𝔣.ι (c x)) * x from rfl, map_mul, hj]
  exact Subring.mul_mem _ (gen_iota h k E.toSubring E.algebraMap_mem (fun v i m => Algebra.subset_adjoin (.inr ⟨v, m, i, trivial, rfl⟩)) _) (Algebra.subset_adjoin (.inl ⟨x, m, rfl⟩))

theorem sum_rigid [CharZero κ] (y : IsBase A 𝔶) (hS : D.IsLevel A.set S) {ρ : C.𝕋₃ (OO W) D.K →+* κ} (k₀ : ∀ r, ρ (C.in₀ _ _ r) = 0 → r ∈ hecke 𝔶)
    (k₂ : ∀ r, ρ (C.in₂ _ _ r) = 0 → r ∈ J) : letI := (C.in₀ (OO W) D.K).toRingHom.toAlgebra; Rigid (𝕋 (OO W) D.K n) ρ P := by
  suffices ∀ (R : Type) [CommRing R] (f g : _ →+* R), (∀ r, f (C.in₀ (OO W) D.K r) = g (C.in₀ _ _ r)) → C.prod ⊥ J ≤ RingHom.ker f → C.prod ⊥ J ≤ RingHom.ker g →
      (∀ x, ρ x ≠ 0 → IsUnit (f x)) → (∀ x, (g x - f x) ^ 2 = 0) → ∀ x, f x = g x by
    let _ := (C.in₀ (OO W) D.K).toRingHom.toAlgebra
    exact fun R _ _ f g a b => this R f.toRingHom g.toRingHom (fun r => (f.commutes r).trans (g.commutes r).symm) (l.trans a) (l.trans b)
  intro R _ f g e a b u sq
  have k : C.prod ⊥ J ≤ RingHom.ker (f.prod g) := fun x m => Prod.ext (a m) (b m)
  have e' := gen_iota h k ((RingHom.fst R R).eqLocus (.snd R R)) e fun v i m => by
    have s := exists_disc y hS m (f := f.comp (C.in₀ _ _).toRingHom) fun r n => u _ (mt (k₀ r) n)
    rw [Q_eq a] at s
    have q := Q_eq b v
    rw [← show f.comp (C.in₀ _ _).toRingHom = g.comp (C.in₀ _ _).toRingHom from RingHom.ext e, Q_eq a] at q
    have := congrArg (·.coeff i) (factor_eq (Summands₂.mon_Q _ v) (Summands₂.mon_Q _ v) s q fun i => by simp only [Summands₂.Q_map, Polynomial.coeff_map]; exact sq _)
    simp only [Dat.Q, Polynomial.coeff_add, Summands₂.coeff_poly, add_right_inj] at this
    exact this
  refine gen_all k h.w_mem ((RingHom.fst R R).eqLocus (.snd R R)) e fun r => ?_
  have := h.line.prime
  have := TowerConstituents.charZero_gen h.line.char
  obtain ⟨Q, rt, si⟩ := simple_root (g := (gen J).comp 𝔣.ι) (x := gen J r) ((h.finite.to_isIntegral (Ideal.Quotient.mk J r)).imp fun Q h => by
    rwa [← Polynomial.hom_eval₂, gen_zero, ← Ideal.Quotient.eq_zero_iff_mem, Polynomial.hom_eval₂])
  simp only [← Polynomial.hom_eval₂, Ne, gen_zero] at rt si
  have ev (f' : _ →+* R) (e : ∀ a, f (C.in₂ _ _ (𝔣.ι a)) = f' (C.in₂ (OO W) D.K (𝔣.ι a))) (Q : Polynomial _) :
      (Q.map ((f.comp (C.in₂ _ _).toRingHom).comp 𝔣.ι)).eval (f' (C.in₂ _ _ r)) = f' (C.in₂ _ _ (Q.eval₂ 𝔣.ι r)) := by
    rw [Polynomial.eval_map, show (f.comp (C.in₂ _ _).toRingHom).comp 𝔣.ι = (f'.comp (C.in₂ _ _).toRingHom).comp 𝔣.ι from RingHom.ext e]
    exact (Q.hom_eval₂ 𝔣.ι (f'.comp (C.in₂ _ _).toRingHom) r).symm
  exact root_eq ((ev f (fun _ => rfl) Q).trans (other a rt)) ((ev g e' Q).trans (other b rt))
    (by rw [Polynomial.derivative_map]; exact (ev f (fun _ => rfl) _).symm ▸ u _ (mt (k₂ _) si)) (sq _)
end

variable {𝔣 : Frame W n S} {Z : Set (𝔣.Ops 𝔫)} {τ : 𝔣.Tower 𝔫} {g : 𝕋 (OO W) D.K n →+* R} {J : Ideal (𝕋 (OO W) D.K n)} {U V : 𝔣.Ops 𝔫} {val : 𝔣.Ops 𝔫 → R}

theorem op_smul (a : Sh.StageRingProduct (Sh.TruncatedStageRing 𝔣.Λ)) (e : ∀ i, U i = a i • V i) : 𝔣.op τ g U = g (𝔣.x a) • 𝔣.op τ g V := by
  obtain rfl : U = _ := funext e
  exact NatTrans.congr_app (show 𝔫.op (g.comp 𝔣.x) ⊥ (fun i => a i • V i) = g.comp 𝔣.x a • 𝔫.op (g.comp 𝔣.x) ⊥ V by apply Sh.patchOp_smul) _

theorem op_htpy (e : ∀ᶠ i in Pat.StageUltrafilter₃, ((U - V) i).Null) : ArtinAllFields.OperatorCalculus.Htpy (𝔣.op τ g U) (𝔣.op τ g V) := by
  apply Sh.patchOp_htpy
  exacts [InductionComplexes.frame_ae 𝔣 g, e]

seal Sh.Num.cx Sh.Num.op Sh.Num.sharp

def sys (dp : S.IsDeep) (h : ∃ c, 𝔫.IsFin 𝔣.y.st (p ^ c) τ) : Sys (𝕋 (OO W) D.K n) (𝔣.Ops 𝔫) p where
  X := 𝔣.cx τ
  op := 𝔣.op τ
  hom := 𝔣.exists_opHom τ
  iso := 𝔣.exists_iso τ
  min g up := by
    obtain ⟨⟨u, hu, r, be⟩, bd, -⟩ := 𝔣.isFin_cxR dp h.choose_spec (g.comp 𝔣.ι) up
    obtain ⟨P, f, h⟩ := be.exists_minimal hu bd
    exact ⟨P, fun i => (f i).1, fun i => (f i).2.1, h⟩

theorem polys_comm (hZ : ∀ T ∈ Z, 𝔣.IsLetter T) (m : U ∈ 𝔣.polys Z) (v i j) : homologyMap (𝔣.op τ g (U * 𝔫.hecke _ S _ v i - 𝔫.hecke _ S _ v i * U)) j = 0 := by
  refine closure_comm (𝔣.exists_opHom τ g) ?_ m j
  rintro U (m | ⟨v', k, rfl⟩ | ⟨a, e⟩)
  · exact op_htpy ((hZ U m).comm v i)
  · exact 𝔣.hecke_comm ..
  · exact ⟨.ofEq (congrArg _ (funext fun k => by simp [e]))⟩

def valAdd (h : 𝔣.Has τ g val) : 𝔣.Ops 𝔫 →+ R := .mk' val fun x y => by
  obtain ⟨⟨c, e⟩, f, k⟩ := And.intro h.2 (𝔣.exists_opHom τ g)
  rw [← e, ← e, ← e, ← k, map_add]; exact c.ℓ.map_add _ _

theorem val_one (h : 𝔣.Has τ g val) : val 1 = 1 := by
  obtain ⟨⟨c, e⟩, f, k⟩ := And.intro h.2 (𝔣.exists_opHom τ g)
  rw [← e, ← k, map_one]; exact c.one

theorem val_smul (h : 𝔣.Has τ g val) (a : Sh.StageRingProduct (Sh.TruncatedStageRing 𝔣.Λ)) (T : 𝔣.Ops 𝔫) : val (T * fun i => a i • 1) = g (𝔣.x a) * val T := by
  obtain ⟨c, e⟩ := h.2
  rw [← e, ← e, op_smul (V := T) a (by simp)]; exact c.ℓ.map_smul _ _

theorem exists_op (H : 𝔣.HasTheta Z J) [IsLocalRing R] [IsArtinianRing R] (h : 𝔣.Has τ g val) (rel : rel₀ _ n S ≤ RingHom.ker g) (le : J ≤ (maximalIdeal R).comap g)
    {f x} (hf : f ∈ 𝔣.polys Z) (e : ∀ T, val (T * f) = x * val T) (Q : Polynomial _) :
    ∃ U ∈ 𝔣.polys Z, val U = Q.eval₂ g x ∧ 𝔣.theta J U = Q.eval₂ (gen J) (𝔣.theta J f) := by
  have := H.line.prime
  obtain ⟨θ, hθ⟩ := H.line.exists_hom H.letter
  have h' := H.line.line.choose_spec.2.has
  let v := (valAdd h).comp (𝔣.polys Z).subtype.toAddMonoidHom
  have mk {x y} (U) (m : U ∈ 𝔣.polys Z) (a : ∀ T, val (T * U) = x * val T) (b : ∀ T, 𝔣.theta J (T * U) = y * 𝔣.theta J T) : (x, y) ∈ eigs ⊤ v θ.toAddMonoidHom :=
    ⟨⟨U, m⟩, trivial, fun T => ⟨a T.1, show θ _ = y * θ T by rw [hθ, hθ]; exact b T.1⟩⟩
  obtain ⟨U, -, a, b⟩ := eigs_eval (P := ⊤) (v := v) (v' := θ.toAddMonoidHom) (val_one h) θ.map_one (g := g) (g' := gen J) (x := x) (y := θ ⟨f, hf⟩) (fun t => by
    obtain ⟨k, nil⟩ := (isArtinianRing_iff_isNilpotent_maximalIdeal R).1 ‹_›
    obtain ⟨s, m, d⟩ := 𝔣.generates H.finite (k + 1) t
    rw [(RingHom.sub_mem_ker_iff g).1 (sup_le rel ((Ideal.pow_le_pow_right k.le_succ).trans ((Ideal.pow_right_mono le k).trans ((Ideal.le_comap_pow g k).trans (Ideal.comap_mono nil.le)))) d),
      (RingHom.sub_mem_ker_iff (gen J)).1 (gen_zero.2 (sup_le ((le_sup_of_le_left le_sup_left).trans H.rels_le) (Ideal.pow_le_self k.succ_ne_zero) d))]
    refine (Subring.closure_le (t := (eigs ⊤ v θ.toAddMonoidHom).comap (g.prod (gen J)))).2 ?_ m
    rintro _ (⟨a, rfl⟩ | ⟨u, hu, i, rfl⟩)
    · obtain ⟨a, rfl⟩ : ∃ z, Sh.lim 𝔣.Λ z = a := (Sh.Tot.ultralimit_surjective (A := 𝔣.Λ) a).elim fun z e => ⟨_, (Sh.lim_red 𝔣.Λ z).trans e⟩
      exact mk _ (Subring.subset_closure (.inr (.inr ⟨a, rfl⟩))) (val_smul h a) (val_smul h' a)
    · exact mk _ (Subring.subset_closure (.inr (.inl ⟨u.1, i, rfl⟩))) (fun T => (h.1 u hu i T).1) fun T => (h'.1 u hu i T).1)
    ⟨⟨f, hf⟩, trivial, fun T => ⟨e T.1, (θ.map_mul _ _).trans (mul_comm _ _)⟩⟩ Q
  exact ⟨U.1, U.2, a, (hθ U).symm.trans (b.trans (by rw [hθ]))⟩

theorem rat_iff {T : Type} [CommRing T] (f : T →+* R) (Y : Ideal R) [Y.IsPrime] : ∃ σ : FractionRing (T ⧸ Y.comap f) →+* FractionRing (R ⧸ Y),
    ∀ x a b, (∀ a' b', gen _ b' * x = gen _ a' → a * f b' - f a' * b ∈ Y) ↔ gen Y b * σ x = gen Y a := by
  obtain ⟨σ, e⟩ := exists_gen (J := Y.comap f) ((gen Y).comp f) (by rw [← RingHom.comap_ker, TowerConstituents.ker_gen])
  simp only [RingHom.ext_iff, RingHom.comp_apply] at e
  refine ⟨σ, fun x a b => ?_⟩
  simp only [← gen_zero (J := Y), map_sub, map_mul, ← e]
  refine ⟨fun h => ?_, fun h a' b' k => by rw [← h, ← k, map_mul]; ring⟩
  obtain ⟨a', b', n, k⟩ := gen_frac x
  have := h _ _ k
  rw [← k, map_mul] at this
  exact mul_left_cancel₀ ((map_ne_zero σ).2 (mt gen_zero.1 n)) (by linear_combination -this)

theorem letters : ∀ T ∈ 𝔞.set n, (𝔱.fr n S).IsLetter T := Set.forall_mem_range.2 (𝔞.letter n)

section
variable (r : Ready 𝔱 A 𝔶 S)
include r
variable (𝔞) in
theorem hasTheta : (𝔱.fr n S).HasTheta (𝔞.set n) (hecke (Cond.locus {} 𝔶 S)) := ⟨TowerConstituents.deep r, letters, r.line, _, (TowerConstituents.nice r).prime, (TowerConstituents.nice r).ge, rfl⟩

theorem nice_sheet {𝔠 : Cond D.K} (s : 𝔠.Std n b) : Nice (Cond.locus {} 𝔶 S) (𝔠.locus 𝔶 S) 𝔶 := by
  have N := Branches₂.nice r.unob s
  refine { N with ge := locus_mono (Ideal.span_le.2 fun x (h : Cond.Eqn _ _ _ x) => ?_) le_rfl r.unob r.unob Branches₂.std_sheet.valid (r.unob.at_of_std s) }
  induction h with
  | w => exact Cond.Eqn.mem .w
  | tri v g i k h => exact Cond.Eqn.mem (.tri v g i k h)
  | chr v g i => exact Cond.Eqn.mem (.chr v g i)
  | tors v g j h => exact Cond.Eqn.mem (.tors v g j h)
  | cut v g i k h => simp [Across] at h
  | _ => contradiction

theorem defAtU (N : Nice (Cond.locus {} 𝔶 S) 𝔭 𝔶) {U} (m : U ∈ (𝔱.fr n S).polys (𝔞.set n)) : DefAt ((𝔱.fr n S).ThU (Cond.locus {} 𝔶 S) U) 𝔭 :=
  (r.line.defAtU (TowerConstituents.deep r) (TowerConstituents.nice r).prime (TowerConstituents.nice r).ge letters (r.unob.regAt (r.unob.at_of_std Branches₂.std_sheet) N) m).2

variable (N : Nice (Cond.locus {} 𝔶 S) 𝔭 𝔶) {s : 𝒰 (OO W) D.K n →+* κ} (k : RingHom.ker s = 𝔭) {θ θ' : (𝔱.fr n S).Ops 𝔱.𝔫 → κ} (h : 𝔞.IsTheta 𝔶 s θ)
include N k h

theorem theta_eq (h' : 𝔞.IsTheta 𝔶 s θ') (U) (m : U ∈ (𝔱.fr n S).polys (𝔞.set n)) : θ' U = θ U :=
  have ⟨_, _, n, t⟩ := defAtU r N m
  mul_left_cancel₀ (fun z => n (k.le z)) ((h' U m _ _ t).trans (h U m _ _ t).symm)

theorem theta_mul (U) (m : U ∈ (𝔱.fr n S).polys (𝔞.set n)) (V) (m' : V ∈ (𝔱.fr n S).polys (𝔞.set n)) : θ (U * V) = θ U * θ V := by
  obtain ⟨a, c, n₁, t⟩ := defAtU r N m
  obtain ⟨a', c', n₂, t'⟩ := defAtU r N m'
  have := (TowerConstituents.nice r).prime
  obtain ⟨σ, e⟩ : ∃ σ : (𝔱.fr n S).polys (𝔞.set n) →+* _, ∀ U a c, (𝔱.fr n S).ThU (Cond.locus {} 𝔶 S) U.1 a c ↔ gen (Cond.locus {} 𝔶 S) c * σ U = gen _ a := by
    obtain ⟨σ, e⟩ := rat_iff (data (OO W) D.K n).toRingHom (Cond.locus {} 𝔶 S)
    obtain ⟨θ, k⟩ := r.line.exists_hom (letters (𝔞 := 𝔞))
    exact ⟨σ.comp θ, fun U a c => by simp only [Frame.ThU, Frame.Th, ← k]; exact e _ a c⟩
  have := h _ (Subring.mul_mem _ m m') (a * a') (c * c') ((e (⟨U, m⟩ * ⟨V, m'⟩) _ _).2 (by
    rw [map_mul, map_mul, map_mul, mul_mul_mul_comm, (e ⟨U, m⟩ _ _).1 t, (e ⟨V, m'⟩ _ _).1 t']))
  refine mul_left_cancel₀ (fun z => N.prime.mul_notMem n₁ n₂ (k.le z)) (this.trans ?_)
  rw [map_mul, map_mul, mul_mul_mul_comm, h U m _ _ t, h V m' _ _ t']
end

variable (G : 𝔞.Generic A 𝔶 b)
include G

theorem inner {I} (l : I ≤ (blk D b).locus 𝔶 S) : Inner I ((blk D b).locus 𝔶 S) 𝔶 := by
  have h := inner_diag (b := b) G.base G.level G.unob 1
  rw [Ex.blk_one G.fits] at h
  have a := G.unob.at_of_std (𝔠 := (blk D b).diag) (b := b) ⟨fun _ _ _ => rfl, nofun⟩
  have le : (blk D b).locus 𝔶 S ≤ (blk D b).diag.locus 𝔶 S := locus_mono (le_sup_left.trans FlaggedLoci.diag_ideal.ge) le_rfl G.unob G.unob (Branches₂.std_blk b).valid a
  exact ⟨{ Branches₂.nice G.unob (Branches₂.std_blk b) with ge := l }, fun m => h.char (le m), fun j m => h.t j (le m),
    fun v i k lt e => (h.rigid v i k lt fun g => le (e g)).imp_right (.imp fun _ n m => n (le m))⟩

theorem hasThetaY : (𝔱.fr n S).HasTheta (𝔞.set n) (hecke ((blk D b).locus 𝔶 S)) :=
  have N := nice_sheet G.toReady (Branches₂.std_blk b)
  ⟨TowerConstituents.deep G.toReady, letters, G.lineY, _, N.prime, (TowerConstituents.nice G.toReady).ge.trans N.ge, rfl⟩

theorem exists_val {L : Type} [CommRing L] [IsDomain L] {γ : 𝒰 (OO W) D.K n →+* L} (germ : LocalRingUniversalProperty.IsGerm ((blk D b).locus 𝔶 S) 𝔭 γ) (N : Nice (Cond.locus {} 𝔶 S) 𝔭 𝔶)
    {s : _ →+* κ} {ε : L →+* κ} (hε : ∀ a, ε (γ a) = s a) {θ} (h : 𝔞.IsTheta 𝔶 s θ) {f} (m : f ∈ (𝔱.fr n S).polys (𝔞.set n)) : ∃ y, ε y = θ f ∧ ∀ Q : Polynomial _,
    Q.eval₂ (γ.comp (data (OO W) D.K n).toRingHom) y = 0 ↔ Q.eval₂ (gen _) ((𝔱.fr n S).theta (hecke ((blk D b).locus 𝔶 S)) f) = 0 := by
  have r := G.toReady
  have Y := nice_sheet r (Branches₂.std_blk b)
  have := TowerConstituents.noeth r
  have := G.lineY.prime
  have z {a} : γ a = 0 ↔ a ∈ (blk D b).locus 𝔶 S := ⟨fun h => sat_le Y.prime le_rfl germ.le (germ.ker.1 h), germ.zero⟩
  obtain ⟨a, c, nc, t⟩ := defAtU r N m
  obtain ⟨a', c', nc', t'⟩ := r.line.defAt (TowerConstituents.deep r) (TowerConstituents.nice r).prime (TowerConstituents.nice r).ge letters ((inner G Y.ge).smooth r.base r.level r.unob (r.unob.at_of_std Branches₂.std_sheet) rfl).1 m
  have u := germ.unit.2 nc
  obtain ⟨y, e⟩ := u.dvd (a := γ a)
  refine ⟨y, (u.map ε).mul_left_cancel (by rw [← map_mul, ← e, hε, hε, h f m _ _ t]), fun Q => ?_⟩
  have k := germ.zero (Y.ge (t _ _ t'))
  rw [map_sub, map_mul, map_mul, e] at k
  rw [root_iff (gen _) (mt gen_zero.1 nc') (r.line.th_mono (TowerConstituents.deep r) (TowerConstituents.nice r).prime (TowerConstituents.nice r).ge letters G.lineY (Ideal.comap_mono Y.ge) m t'), gen_zero]
  exact (root_iff (γ.comp (data (OO W) D.K n).toRingHom) (a := a') (b := c') (mt z.1 nc')
    (show γ (data _ _ n c') * y = γ (data _ _ n a') from u.mul_left_cancel (by linear_combination k)) Q).trans z
end ArtinAllFields.EF.RankInduction₂.Purity₃.BranchLemmas
