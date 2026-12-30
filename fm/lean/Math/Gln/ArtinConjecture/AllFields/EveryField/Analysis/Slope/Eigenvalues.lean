import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Complexes.PrincipalSeriesTriangle
import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.Multiplicities.Semicontinuity
import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.Weights.Nakayama
import Gln.ArtinConjecture.AllFields.EveryField.Automorphy.DomainFamilies
noncomputable section
set_option linter.unusedSectionVars false
open scoped Classical
namespace ArtinAllFields.EF.An.SmallSlope
open CategoryTheory HomologicalComplex CochainComplex Sh RankInduction₂.InductionComplexes _root_.ArtinAllFields.Cx
variable {L ι : Type} [Field L] {t : ι → L}

theorem exists_eigen {H : Type} [AddCommGroup H] [Module L H] [FiniteDimensional L H] {T : ι → Module.End L H} (c : ∀ a b, Commute (T a) (T b)) (o : WeightEigenvalues.OccursInSubquotient T t) :
    ∃ v ≠ 0, ∀ a, T a v = t a • v := by
  obtain ⟨P, v, n, h⟩ := o
  have cm (a b v) : T a (T b v) = T b (T a v) := LinearMap.congr_fun (c a b) v
  have ne : HomotopyMultiplicities.eig T t ≠ ⊥ := fun z => by
    have := HomotopyMultiplicities.eig_exact (t := t) (T' := fun a => P.mapQ P (T a) (h a).1) (T'' := T) (α := P.mkQ) (β := 0) (by simp) c (fun _ _ => rfl) (by simp)
    rw [z, finrank_bot, Nat.le_zero, Submodule.finrank_eq_zero, Submodule.eq_bot_iff] at this
    exact n ((Submodule.Quotient.mk_eq_zero P).1 (this _ (HomotopyMultiplicities.mem_eig.2 fun a => ⟨1, (Submodule.Quotient.mk_eq_zero P).2 (h a).2⟩)))
  obtain ⟨Q, le, ⟨ne, st⟩, min⟩ := exists_minimal_le_of_wellFoundedLT (fun Q : Submodule L H => Q ≠ ⊥ ∧ ∀ a, ∀ v ∈ Q, T a v ∈ Q) _ ⟨ne, fun a => HomotopyMultiplicities.map_mem (T a) (cm a)⟩
  obtain ⟨v, m, v0⟩ := Q.ne_bot_iff.1 ne
  refine ⟨v, v0, fun a => sub_eq_zero.1 (min (y := Q ⊓ (T a - t a • 1).ker) ⟨fun z => v0 ?_, fun b w k => ⟨st b w k.1, ?_⟩⟩ inf_le_left m).2⟩
  · obtain ⟨k, e⟩ := HomotopyMultiplicities.mem_eig.1 (le m) a
    clear v0
    induction k generalizing v with
    | zero => exact e
    | succ k ih => exact z.le ⟨m, ih _ (Q.sub_mem (st a v m) (Q.smul_mem (t a) m)) e⟩
  · simpa [cm b a] using congrArg (T b) (LinearMap.mem_ker.1 k.2)

section
variable {A B C : ArtinAllFields.OperatorCalculus.Cx L} {a : ι → (A ⟶ A)} {b : ι → (B ⟶ B)}

variable (t a) in
structure Has : Prop where out : ∃ k, WeightEigenvalues.OccursInSubquotient (fun i => (homologyMap (a i) k).hom) t

theorem htpy_ap {a b} {f : A ⟶ B} (h : ArtinAllFields.OperatorCalculus.Htpy (a ≫ f) (f ≫ b)) (k v) : (homologyMap f k).hom ((homologyMap a k).hom v) = (homologyMap b k).hom ((homologyMap f k).hom v) := by
  have := h.some.homologyMap_eq k
  rw [homologyMap_comp, homologyMap_comp] at this
  exact congr(($this).hom v)

theorem Has.eqv : Has t b → Eqv a b → Has t a := fun ⟨k, o⟩ ⟨e, h, _⟩ =>
  ⟨k, o.of_surjective ((ModuleCat.epi_iff_surjective (homologyMap e.hom k)).1 inferInstance) fun i => htpy_ap (h i) k⟩

theorem has_iff (e : Eqv a b) : Has t a ↔ Has t b := ⟨(·.eqv e.symm), (·.eqv e)⟩

theorem eqv_comp {κ : Type*} {a' : κ → (A ⟶ A)} {b' : κ → (B ⟶ B)} (e : Eqv a' b') (T : ι → κ) (ha : ∀ i, a' (T i) = a i) (hb : ∀ i, b' (T i) = b i) : Eqv a b := by
  rw [← funext ha, ← funext hb]; exact e.imp fun _ h => ⟨fun _ => h.1 _, fun _ => h.2 _⟩

theorem Has.tri : Has t b → Tri a a b → Has t a := fun ⟨k, o⟩ ⟨_, g, c, h⟩ =>
  have ⟨d, e, _, x, _⟩ := h k
  (o.exact (β := d.hom) (T'' := fun i => (homologyMap (a i) _).hom) (fun v => (x v).1) (fun i => htpy_ap (c i).2 k) fun i v => congr(($(e i)).hom v)).elim (⟨_, ·⟩) (⟨_, ·⟩)

theorem Has.of {k} {v : A.homology k} (n : v ≠ 0) (h : ∀ i, (homologyMap (a i) k).hom v = t i • v) : Has t a := ⟨k, ⊥, v, n, fun i => by simp [h]⟩

theorem Has.eigen {u r} (o : Has t a) (h : Betti u A r) (hu : u ≠ 0) (c : ∀ i j, a i ≫ a j = a j ≫ a i) : ∃ (k : ℤ) (v : A.homology k), v ≠ 0 ∧ ∀ i, (homologyMap (a i) k).hom v = t i • v :=
  o.1.imp fun k =>
    have := (HomotopyMultiplicities.finite_homology h hu k).1
    exists_eigen fun i j => congrArg ModuleCat.Hom.hom (HomotopyMultiplicities.Comm.map c (homologyFunctor _ _ k) j i)
end

theorem app_comm {𝒞 𝒟 : Type*} [Category 𝒞] [Category 𝒟] {Φ : 𝒞 ⥤ 𝒟} {a b : End Φ} (h : a * b = b * a) (Z) : b.app Z ≫ a.app Z = a.app Z ≫ b.app Z := NatTrans.congr_app h Z

variable {p N M : ℕ} [Fact p.Prime]

theorem order_dvd {E : ArtinSoluble.L.PField p} {B : EveryFieldAutomorphy.Dom E} (b : B.Pt) {l a : B} {c : ℕ} (d : l ∣ (p : B) ^ c) (lt : ‖b.f a‖ < ‖b.f l‖) : ∃ (m : ℕ) (r : B), b.f (a ^ m) = b.f (p * l ^ m * r) := by
  have pos := (norm_nonneg _).trans_lt lt
  have p0 := NeZero.ne (p : PadicAlgCl p)
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (norm_pos_iff.2 p0) ((div_lt_one pos).2 lt)
  have int := EveryFieldAutomorphy.DomainFamilyAlgebra.integral E (x := (b.f a / b.f l) ^ n / p) (by rw [norm_div, norm_pow, norm_div]; exact div_le_one_of_le₀ hn.le (norm_nonneg _))
  have key {B K : Type} [CommRing B] [Nontrivial B] [CommRing K] [Algebra B K] {l a : B} {t : K} (int : IsIntegral B t) (e : algebraMap B K a = p * algebraMap B K l * t)
      {c : ℕ} (d : p * l ∣ (p : B) ^ c) : ∃ (m : ℕ) (r : B), algebraMap B K (a ^ m) = algebraMap B K (p * l ^ m * r) := by
    let s := c * (minpoly B t).natDegree
    have (i : Fin (minpoly B t).natDegree) : ∃ r, algebraMap B K r = p ^ s * t ^ i.1 := by
      obtain ⟨r, h⟩ := pow_dvd_pow_of_dvd_of_le d i.2.le
      refine ⟨a ^ i.1 * r, ?_⟩
      rw [← map_natCast (algebraMap B K), ← map_pow, pow_mul, h]; simp only [map_mul, map_pow, map_natCast, e]; ring
    choose r hr using this
    obtain ⟨v, hv⟩ := (Submodule.mem_span_range_iff_exists_fun _).1 (int.mem_span_pow (y := t ^ (s + 1)) ⟨.X ^ (s + 1), by simp⟩)
    refine ⟨s + 1, ∑ i, v i * r i, ?_⟩
    simp only [Algebra.smul_def] at hv
    simp only [map_mul, map_sum, hr, mul_left_comm _ ((p : K) ^ s), ← Finset.mul_sum, hv, map_pow, e, map_natCast]; ring
  obtain ⟨m, r, h⟩ := @key B _ _ _ _ b.f.toAlgebra (l ^ n) (a ^ n) _ (letI := b.f.toAlgebra; int.map_of_comp_eq (algebraMap _ B) (.id _) (RingHom.ext b.lin))
    (by have := norm_pos_iff.1 pos; simp only [RingHom.algebraMap_toAlgebra, RingHom.id_apply, map_pow, div_pow]; field_simp) (c * n + 1)
    (by rw [pow_succ', pow_mul]; exact mul_dvd_mul_left _ (pow_dvd_pow_of_dvd d n))
  exact ⟨n * m, r, by rwa [pow_mul, pow_mul]⟩

variable {E : ArtinSoluble.ImagQuad p} {F : Fld E} {D : Sh.Num F} {S : F.Lev} {R R' : ℕ → Type} [∀ j, CommRing (R j)] [∀ j, CommRing (R' j)]
  [∀ j, Algebra ℤ_[p] (R j)] [∀ j, Algebra ℤ_[p] (R' j)] {x : StageRingProduct R →+* L} {y : Datum N (StageRingProduct R) S} {B : Sh.Blk N M D.K} {T : ι → D.Ops N S R} {α β : Tower M D.K R}

variable (t x y B T α) in
structure EigensystemOccurs₃ : Prop where out : Has t (ops x y T ((D.blkWild y B).obj α))

theorem EigensystemOccurs₃.cone (f : ∀ i, α i ⟶ α i) (o : EigensystemOccurs₃ t x y B T fun i => mappingCone (f i)) : EigensystemOccurs₃ t x y B T α :=
  ⟨o.1.tri ((triangle_of_mappingCone T _ (sharp_cone D y ((D.blkWild y B).map (X := α) (Y := α) f)).some).congr .refl .refl
    (ops_iso y T fun i => (mappingCone.mapHomologicalComplexIso (f i) (par D.X (wild p _) (D.stageCharacter₂ y i) B)).symm))⟩

theorem EigensystemOccurs₃.cones {κ : Type} (Z : ∀ i : StageIndex₂, Kos κ (Rep.{0} (R i.1) (GA D.K M))) (l) (o : EigensystemOccurs₃ t x y B T fun i => ((Kos.cones l).obj (Z i)).C) : EigensystemOccurs₃ t x y B T fun i => (Z i).C := by
  induction l with
  | nil => exact o
  | cons a l ih => exact ih (.cone (fun i => ((Kos.cones l).obj (Z i)).U a) o)

variable (x y B α) in
def Eig (θ : F.Prime → ℕ → L) : Prop := ∃ (n : ℤ) (h : ((D.cx S x ⊥).obj ((D.sharp y).obj ((D.blkWild y B).obj α))).homology n), h ≠ 0 ∧ ∀ v ∉ S.primes, ∀ i,
  (homologyMap ((D.op x ⊥ (D.hecke N S _ v i)).app ((D.sharp y).obj ((D.blkWild y B).obj α))) n).hom h = θ v i • h

variable [CharZero L] (ok : y.Ok)
include ok

theorem map_ok [st : ∀ j, IsSt p (R' j)] (φ : ∀ i : StageIndex₂, R i.1 →+* R' i.1) : (y.map (sqMap φ)).Ok := by
  refine ⟨ok.deep, st, fun i => ?_⟩
  have l {a} (h : ¬ IsUnit a) : ¬ IsUnit (φ i a) := (FixedFieldPlaces.nil_iff (st _) _).1 (((FixedFieldPlaces.nil_iff (ok.ring _) _).2 h).map _)
  exact ⟨fun k h => by have := l ((ok.small i).δ k h); rwa [map_sub, map_one] at this, fun v k => l ((ok.small i).η v k)⟩

variable (le : B.V ⊆ wild p _)
include le

theorem oc_iff_of_qIsog (ae : FactorsThroughGerm x) (a : IsTower B.V α) (b : IsTower B.V β) (c : ℕ) (q : ∀ i, ∃ f : α i ⟶ β i, IsIsogenyQuasiIsoUpToScalar ((p : R i.1) ^ c) f) : EigensystemOccurs₃ t x y B T α ↔ EigensystemOccurs₃ t x y B T β := by
  choose f q using q
  obtain ⟨k, -, h⟩ := D.blockComplex_isogeny ok ae (.inl rfl) le a b (f := f) (u := p ^ c) (.of_forall q)
  have : Eqv (ops x y T ((D.blkWild y B).obj α)) (ops x y T ((D.blkWild y B).obj β)) :=
    .of (h.isHomotopyEquivalence_of_isog_of_isUnit (by rw [map_pow, map_natCast]; exact ((NeZero.ne (p : L)).isUnit.pow _).pow _)) (ops_map y T _)
  exact ⟨fun o => ⟨o.1.eqv this.symm⟩, fun o => ⟨o.1.eqv this⟩⟩

variable (a : IsTower B.V α) {c : ℕ} (sl : IsSlope p B.V (p ^ c) α)
include a sl

theorem oc_iff_oc_baseChange [∀ j, IsSt p (R' j)] {φ} {x' : StageRingProduct R' →+* L} (ae : FactorsThroughGerm x') (e : x = x'.comp (sqMap φ)) {α' : Tower M D.K R'} (b : ∀ i, Nonempty (ComplexBaseChangeData (φ i) (α i) (α' i))) :
    EigensystemOccurs₃ t x y B T α ↔ EigensystemOccurs₃ t x' (y.map (sqMap φ)) B (fun i => D.push S φ (T i)) α' := by
  have := eqv_change ok (NeZero.ne (p : L)).isUnit ae e (V' := (D.blkWild (y.map (sqMap φ)) B).obj α') ⟨c, .blk B α c le a sl⟩ fun i => D.nonempty_baseChange_blkWild φ ok le a i (b i).some
  have : Eqv (ops x' (y.map (sqMap φ)) (fun i => D.push S φ (T i)) ((D.blkWild (y.map (sqMap φ)) B).obj α')) (ops x y T ((D.blkWild y B).obj α)) :=
    eqv_comp this T (fun _ => by delta ops; rfl) fun _ => by delta ops _root_.id; rfl
  exact ⟨fun o => ⟨o.1.eqv this⟩, fun o => ⟨o.1.eqv this.symm⟩⟩

theorem eig_iff (ae : FactorsThroughGerm x) {θ} : Eig x y B α θ ↔ EigensystemOccurs₃ (ι := {v // v ∉ S.primes} × ℕ) (fun i => θ i.1 i.2) x y B (fun i => D.hecke N S _ i.1 i.2) α := by
  obtain ⟨r, h⟩ := (Num.IsFin.blk (y := y) B α c le a sl).betti ok ae (.inl rfl)
  have cm (v i w j) : D.op x ⊥ (D.hecke N S R v i) * D.op x ⊥ (D.hecke N S R w j) = D.op x ⊥ (D.hecke N S R w j) * D.op x ⊥ (D.hecke N S R v i) := by
    have m (a b : D.Ops N S R) : D.op x ⊥ (a * b) = D.op x ⊥ a * D.op x ⊥ b := patchOp_mul ..
    rw [← m, ← m]
    exact congrArg _ (funext fun k => Oper.hecke_comm _ (D.isLev S k.2) ..)
  have key {A : ArtinAllFields.OperatorCalculus.Cx L} (h : Betti ((p ^ c : ℕ) : L) A r) (a : F.Prime → ℕ → (A ⟶ A)) (cm : ∀ v i w j, a w j ≫ a v i = a v i ≫ a w j) :
      (∃ (n : ℤ) (h : A.homology n), h ≠ 0 ∧ ∀ v ∉ S.primes, ∀ i, (homologyMap (a v i) n).hom h = θ v i • h) ↔ Has (ι := {v // v ∉ S.primes} × ℕ) (fun i => θ i.1 i.2) fun i => a i.1 i.2 :=
    ⟨fun ⟨_, _, n, e⟩ => .of n fun i => e _ i.1.2 _, fun o => have ⟨k, w, n, e⟩ := o.eigen h (NeZero.ne _) fun _ _ => cm ..; ⟨k, w, n, fun v m i => e (⟨v, m⟩, i)⟩⟩
  refine .trans ?_ ⟨EigensystemOccurs₃.mk, EigensystemOccurs₃.out⟩
  delta Eig ops
  exact key h (fun v i => (D.op x ⊥ (D.hecke N S R v i)).app ((D.sharp y).obj ((D.blkWild y B).obj α))) fun v i w j => app_comm (cm v i w j) _

end ArtinAllFields.EF.An.SmallSlope
