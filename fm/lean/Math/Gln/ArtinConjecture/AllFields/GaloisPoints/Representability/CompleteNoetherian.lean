import Gln.ArtinConjecture.AllFields.GaloisPoints.Defs
import Gln.ArtinConjecture.AllFields.GaloisPoints.ZariskiTangent
import Gln.ArtinConjecture.AllFields.GaloisPoints.GroupIdentities
import Gln.ArtinConjecture.SolubleLayers.SelmerGroups.Cochains.Continuity
import Gln.ArtinConjecture.SolubleLayers.Algebra.CompleteLocalRings.CompleteNoetherian
noncomputable section
namespace ArtinAllFields.Gal
open ArtinSoluble ArtinSoluble.CA IsLocalRing Filter Topology
variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {F : Fld E} {n : ℕ} {b : Frame F} {S T : F.Lev}
  {A A' R R' : Type} [CommRing A] [CommRing A'] [CommRing R] [CommRing R'] {P : GPt F n R}

section
variable [Algebra A R] [Algebra A' R'] (φ : A →+* A') (hφ : Ring.jacobson A ≤ (Ring.jacobson A').comap φ) (f : R →+* R')
  (hf : ∀ a, f (algebraMap A R a) = algebraMap A' R' (φ a))
include hφ hf
theorem Univ.cont_map {X : Type} [TopologicalSpace X] {h : X → R} (c : IsCont A h) : IsCont A' fun x => f (h x) := by
  let _ := φ.toAlgebra
  let _ := ((algebraMap A' R').comp φ).toAlgebra
  have : IsScalarTower A A' R' := .of_algebraMap_eq' rfl
  exact (c.map (AlgHom.toLinearMap (⟨f, hf⟩ : R →ₐ[A] R'))).extend hφ
theorem IsFlagged.map (h : IsFlagged S A P) : IsFlagged S A' (P.map f) where
  one := by simp [h.one]
  mul g k := by simp only [GPt.map, h.mul, map_groupMul]
  cont_y i k := Univ.cont_map φ hφ f hf (h.cont_y i k)
  cont_e j := Univ.cont_map φ hφ f hf (h.cont_e j)
  unr g m := by simp [h.unr g m]
  uni v := ⟨fun i k o => by simp [(h.uni v).1 i k o], fun i => by simp [(h.uni v).2]⟩
  k_tame v w := by simp [h.k_tame v w]
  tri v w g m i k o := by simp [h.tri v w g m i k o]
  tors v w g m := ⟨by simp [(h.tors v w g m).1], funext fun j => by simp [(h.tors v w g m).2]⟩
theorem IsPt.map (h : IsPt b S A P) : IsPt b S A' (P.map f) where
  toIsFlagged := h.1.map φ hφ f hf
  chart w d := by simp [GPt.map, h.chart w d, Matrix.map_add, map_orderPolyShift]
  η_zero w d := funext fun i => by simp [h.η_zero w d]
end

namespace Univ
theorem ext_coord {P Q : GPt F n R} (h : ∀ c, P.coord c = Q.coord c) : P = Q := congrArg GPt.ofCoord (funext h)
theorem map_comp (f : R →+* R') (g : R' →+* A) : P.map (g.comp f) = (P.map f).map g := rfl
theorem map_o (f : R →+* R') (c) : f ((b.o n R).coord c) = (b.o n R').coord c := by
  cases c <;> simp [GPt.coord, Frame.o, Matrix.one_apply]
theorem o_mem (B : Subring R) (c) : (b.o n R).coord c ∈ B := map_o (b := b) B.subtype c ▸ Subtype.prop _

theorem nil_map (h : IsNilPt b S P) (f : R →+* R') : IsNilPt b S (P.map f) :=
  ⟨h.1.map (.id _) le_rfl f (by simp), by simpa using h.2.map f, fun c => by simpa [map_o] using (h.3 c).map f⟩

theorem nil_o (h : IsNilpotent (p : R)) : IsNilPt b S (b.o n R) := by
  have u (v) : IsUni (!up v) ((b.o n R).k v) := by
    refine ⟨fun i k o => if_neg ?_, fun i => if_pos (.inl rfl)⟩
    revert o; cases up v <;> simp [Out] <;> grind
  have l (v g) : (b.o n R).loc v g = 1 := (u v).uconj_one _
  refine ⟨⟨⟨rfl, fun _ _ => (one_groupMul _ _).symm, fun i k => .const ((1 : Mat n R) i k), fun _ => .const (0 : R), fun _ _ => rfl, u,
    fun v w => ?_, fun v _ g _ i k o => ?_, by simp [GPt.δ, l]⟩, by simp [Frame.o, orderPolyShift], fun _ _ => rfl⟩, h, by simp⟩
  · ext; simp [Frame.o, w, Matrix.one_apply]
  · rw [l]; exact Matrix.one_apply_ne (by rintro rfl; simp [Out] at o)

theorem pt_of_sep [Algebra A R] {ι : Type} {B : ι → Type} [∀ i, CommRing (B i)] {_ : ∀ i, Algebra A' (B i)} (f : ∀ i, R →+* B i)
    (s : ∀ x y, (∀ i, f i x = f i y) → x = y) (h : ∀ i, IsPt b S A' (P.map (f i)))
    (c : ∀ u : F.G → R, (∀ i, IsCont A' fun g => f i (u g)) → IsCont A u) : IsPt b S A P := by
  have sm (x y : Mat n R) (e : ∀ i, x.map (f i) = y.map (f i)) : x = y := Matrix.ext fun a k => s _ _ fun i => congrFun₂ (e i) a k
  have se (x y : El n R) (e : ∀ i, x.map (f i) = y.map (f i)) : x = y :=
    El.ext (sm _ _ fun i => congrArg El.y (e i)) (funext fun j => s _ _ fun i => congrFun (congrArg El.e (e i)) j)
  exact
  { one := se _ _ fun i => by simpa using (h i).one
    mul g k := se _ _ fun i => ((h i).mul g k).trans (map_groupMul ..).symm
    cont_y a k := c _ fun i => (h i).cont_y a k
    cont_e j := c _ fun i => (h i).cont_e j
    unr g m := se _ _ fun i => by simpa using (h i).unr g m
    uni v := ⟨fun a k o => s _ _ fun i => by simpa using ((h i).uni v).1 a k o, fun a => s _ _ fun i => by simpa using ((h i).uni v).2 a⟩
    k_tame v w := sm _ _ fun i => by simpa using (h i).k_tame v w
    tri v w g m a k o := s _ _ fun i => by simpa using (h i).tri v w g m a k o
    tors v w g m := ⟨fun a => s _ _ fun i => by simpa using ((h i).tors v w g m).1 a,
      funext fun j => s _ _ fun i => by simpa using congrFun ((h i).tors v w g m).2 j⟩
    chart w d := sm _ _ fun i => by simpa [GPt.map, Matrix.map_add, map_orderPolyShift] using (h i).chart w d
    η_zero w d := funext fun a => s _ _ fun i => by simpa using congrFun ((h i).η_zero w d) a }

def hom [Algebra A R] (h : IsFlagged S A P) : F.G →* TriangularMonoid P.t := ⟨⟨fun g => TriangularMonoid.of _ (P.x g), h.one⟩, h.mul⟩
theorem mem_ker [Algebra A R] (h : IsFlagged S A P) {g} : g ∈ (hom h).ker ↔ P.x g = 1 := .rfl
theorem coe_ker [Algebra A R] (h : IsFlagged S A P) :
    ((hom h).ker : Set F.G) = (⋂ i, ⋂ k, {g | (P.x g).y i k = (1 : Mat n R) i k}) ∩ ⋂ j, {g | (P.x g).e j = 0} := by
  ext g
  rw [SetLike.mem_coe, mem_ker]
  simp [El.ext_iff, ← Matrix.ext_iff, funext_iff]

theorem eq_bot_of_le_sq {I : Ideal R} {m : ℕ} (h : I ^ m ≤ ⊥) (l : I ≤ I * I) : I = ⊥ :=
  IsIdempotentElem.eq_zero_of_isNilpotent (le_antisymm Ideal.mul_le_left l) ⟨m, le_bot_iff.1 h⟩

theorem eq_one_of_pow (h : IsNilPt b S P) {g : F.G} {m : ℕ} (hm : ¬ p ∣ m) (e : P.x (g ^ m) = 1) : P.x g = 1 := by
  have u : IsUnit (m : R) := by
    obtain ⟨a, ha⟩ := h.nil_p
    have := ((((Fact.out : p.Prime).coprime_iff_not_dvd).2 hm).cast (R := R)).pow_left (m := a)
    rwa [ha, isCoprime_zero_left] at this
  have y1 : (P.x g).y = 1 := by
    obtain ⟨d, hd⟩ : ∃ d, (P.x g).y = 1 + d := ⟨_, (add_sub_cancel _ _).symm⟩
    let I : Ideal R := .span (Set.range fun a : _ × _ => d a.1 a.2)
    have dI (i k) : d i k ∈ I := Ideal.subset_span ⟨(i, k), rfl⟩
    have K (m : ℕ) : ∃ c : Mat n R, (P.x (g ^ m)).y = 1 + c ∧ ∀ i k, c i k - m * d i k ∈ I * I := by
      induction m with
      | zero => exact ⟨0, by simp [h.one], by simp⟩
      | succ m ih =>
        obtain ⟨c, e, H⟩ := ih
        refine ⟨c + d + triangularAlgebraMul P.t c d, by simp only [pow_succ, h.mul, groupMul_y_eq_algebraMul, e, hd, orderMul_add, add_orderMul, one_orderMul, orderMul_one]; abel, fun i k => ?_⟩
        have : triangularAlgebraMul P.t c d i k ∈ I * I := Ideal.sum_mem (t := .univ) _ fun a _ => Ideal.mul_mem_mul (I.mul_mem_left (cst P.t i a k)
          ((Submodule.sub_mem_iff_left I (I.mul_mem_left m (dI i a))).1 (Ideal.mul_le_left (H i a)))) (dI a k)
        convert add_mem (H i k) this using 1
        simp; ring
    obtain ⟨c, e', H⟩ := K m
    obtain rfl : c = 0 := by simpa [e] using e'
    obtain ⟨r, hr⟩ := Ideal.exists_pow_le_of_le_radical_of_fg (I := I) (J := ⊥) (Ideal.span_le.2 (Set.range_subset_iff.2 fun a =>
      show IsNilpotent _ by simpa [GPt.coord, Frame.o, hd] using h.nil (.y g a.1 a.2))) (Submodule.fg_span (Set.finite_range _))
    have := eq_bot_of_le_sq hr (Ideal.span_le.2 (Set.range_subset_iff.2 fun a => by
      simpa [Ideal.unit_mul_mem_iff_mem _ u] using H a.1 a.2))
    rw [hd, add_eq_left]
    exact Matrix.ext fun i k => this.le (dI i k)
  refine El.ext y1 (funext fun j => ?_)
  have K (m : ℕ) : (P.x (g ^ m)).y = 1 ∧ ∃ c, (P.x (g ^ m)).e j = (m + P.t j * c) * (P.x g).e j := by
    induction m with
    | zero => exact ⟨by simp [h.one], 0, by simp [h.one]⟩
    | succ m ih =>
      obtain ⟨e, c, H⟩ := ih
      refine ⟨by simp [pow_succ, h.mul, e, y1], c - (P.x (g ^ m)).e j, ?_⟩
      simp [pow_succ, h.mul, e, y1, groupLaw₂, defect_one, H]; ring
  obtain ⟨-, c, H⟩ := K m
  have t : IsNilpotent (P.t j) := by simpa [GPt.coord, Frame.o] using h.nil (.t j)
  rw [e] at H
  exact (((Commute.all _ c).isNilpotent_mul_right t).isUnit_add_left_of_commute u (.all _ _)).mul_right_eq_zero.1 H.symm

theorem galPExt (h : IsNilPt b S P) : IsGalPExt p F.G ((hom h.1.1).ker.map F.G.subtype) := by
  have o : IsOpen ((hom h.1.1).ker : Set F.G) := by
    rw [coe_ker]
    exact (isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite fun k => (isCont_int_iff.1 (h.cont_y i k)).isOpen_fiber _).inter
      (isOpen_iInter_of_finite fun j => (isCont_int_iff.1 (h.cont_e j)).isOpen_fiber _)
  have := Subgroup.quotient_finite_of_isOpen _ o
  obtain ⟨a, m, hm, e⟩ := Nat.exists_eq_pow_mul_and_not_dvd (Subgroup.index_ne_zero_of_finite (H := (hom h.1.1).ker)) p (Fact.out : p.Prime).ne_one
  refine ⟨F.K.isOpen.isOpenMap_subtype_val _ o, Subgroup.map_subtype_le _, ?_, a, fun g hg => ⟨⟨g, hg⟩ ^ p ^ a, eq_one_of_pow h hm ?_, rfl⟩⟩
  · rintro g hg _ ⟨u, hu, rfl⟩
    exact ⟨_, (hom h.1.1).normal_ker.conj_mem u hu ⟨g, hg⟩, rfl⟩
  · rw [← pow_mul, ← e]; exact (hom h.1.1).ker.pow_index_mem _

theorem ev_mem {α : Type} (a : α) : ∀ᶠ s : Finset α in atTop, a ∈ s := by simpa only [Finset.singleton_subset_iff] using (eventually_ge_atTop {a}).mono fun (s : Finset α) h => show {a} ⊆ s from h

theorem coord_mem [Algebra A R] (h : IsPt b S A P) {B : Set R} (h0 : 0 ∈ B) (h1 : 1 ∈ B) (t : ∀ j, P.t j ∈ B) (y : ∀ i k g, (P.x g).y i k ∈ B)
    (e : ∀ j g, (P.x g).e j ∈ B) (k : ∀ v ∈ S.primes, ∀ i k, P.k v i k ∈ B) (η : ∀ v ∈ S.primes, ∀ i, P.η v i ∈ B) : ∀ c, P.coord c ∈ B
  | .t _ => t _
  | .y .. => y ..
  | .e .. => e ..
  | .k v i l => by
    by_cases w : Wild v
    · exact k v (S.mem_primes.2 (S.isLevel.2 w)) i l
    · rw [GPt.coord, h.k_tame v w, Matrix.one_apply]; split_ifs <;> assumption
  | .η v i => by
    by_cases w : v.place ∈ S
    · exact η v (S.mem_primes.2 w) i
    · rwa [GPt.coord, h.η_zero v fun a => w a.2]

variable (n b S) in
theorem exists_coords : ∃ C : Finset (Coord F n), ∀ (R : Type) [CommRing R] (P : GPt F n R), IsNilPt b S P →
    ∀ B : Subring R, (∀ c ∈ C, P.coord c ∈ B) → ∀ c, P.coord c ∈ B := by
  obtain ⟨s, hs, H⟩ := exists_generators (K := F.K) S.isLevel.1
  let s' : Set F.G := Subtype.val ⁻¹' (s : Set (𝔾 p))
  have fs : s'.Finite := s.finite_toSet.preimage Subtype.val_injective.injOn
  have : ∀ᶠ C : Finset (Coord F n) in atTop, (∀ j, .t j ∈ C) ∧ (∀ g ∈ s' ∪ s'⁻¹, (∀ i k, .y g i k ∈ C) ∧ ∀ j, .e g j ∈ C) ∧
      (∀ v ∈ S.primes, ∀ i k, .k v i k ∈ C) ∧ ∀ v ∈ S.primes, ∀ i, .η v i ∈ C := by
    simp only [eventually_and, (fs.union fs.inv).eventually_all, eventually_all_finset, eventually_all (ι := Fin _), ev_mem, implies_true, and_self]
  obtain ⟨C, t, x, k, η⟩ := this.exists
  refine ⟨C, fun R _ P h B hB => ?_⟩
  let M : Submonoid F.G :=
    { carrier := {g | ∃ y : El n B, y.map B.subtype = P.x g}
      one_mem' := ⟨1, by rw [h.one, El.map_one]⟩
      mul_mem' := fun ⟨y, a⟩ ⟨z, c⟩ => ⟨groupLaw₂ (fun j => ⟨_, hB _ (t j)⟩) y z, by rw [map_groupMul, a, c, h.mul]; rfl⟩ }
  have l : (Subgroup.closure s').toSubmonoid ≤ M := by
    rw [Subgroup.closure_toSubmonoid, Submonoid.closure_le]
    exact fun g m => ⟨⟨.of fun i k => ⟨_, hB _ ((x g m).1 i k)⟩, fun j => ⟨_, hB _ ((x g m).2 j)⟩⟩, rfl⟩
  have e : Subgroup.closure s' ⊔ (hom h.1.1).ker = ⊤ := by
    apply Subgroup.map_injective F.G.subtype_injective
    rw [Subgroup.map_sup, MonoidHom.map_closure, ← MonoidHom.range_eq_map, Subgroup.range_subtype,
      show F.G.subtype '' s' = s from Set.image_preimage_eq_of_subset fun g m => ⟨⟨g, hs g m⟩, rfl⟩]
    exact H ⟨_, (galPExt h).isOpen⟩ (galPExt h) fun w hw g m => ⟨⟨g, m.2⟩, h.unr _ ⟨w, hw, m.1⟩, rfl⟩
  have all (g) : g ∈ M := by
    obtain ⟨a, ha, c, hc, rfl⟩ := Subgroup.mem_sup_of_normal_right.1 (e.ge (Subgroup.mem_top g))
    exact M.mul_mem (l ha) ⟨1, by rw [(mem_ker _).1 hc, El.map_one]⟩
  refine coord_mem h.1 B.zero_mem B.one_mem (fun j => hB _ (t j)) (fun i k g => ?_) (fun j g => ?_)
    (fun v m i l => hB _ (k v m i l)) fun v m i => hB _ (η v m i)
  all_goals obtain ⟨y, e⟩ := all g; rw [← e]
  exacts [(y.y i k).2, (y.e j).2]

theorem poly_mem {σ : Type} (h : IsNilpotent (p : R)) (f : MvPolynomial σ ℤ_[p] →+* R) (B : Subring R) (hB : ∀ c, f (.X c) ∈ B) (q) : f q ∈ B := by
  induction q using MvPolynomial.induction_on with
  | C a =>
    obtain ⟨m, hm⟩ := h
    obtain ⟨c, e⟩ := Ideal.mem_span_singleton.1 (a.appr_spec m)
    rw [sub_eq_iff_eq_add.1 e]; simp [hm]
  | add _ _ a c => rw [map_add]; exact add_mem a c
  | mul_X _ _ a => rw [map_mul]; exact mul_mem a (hB _)

theorem integral_of_nil [Algebra A R] {x : R} (h : IsNilpotent x) : IsIntegral A x :=
  let ⟨m, e⟩ := h; ⟨.X ^ m, Polynomial.monic_X_pow m, by simp [e]⟩

theorem exists_finite (h : IsNilPt b S P) : ∃ B : Subring R, Finite B ∧ ∀ c, P.coord c ∈ B := by
  obtain ⟨C, H⟩ := exists_coords n b S
  refine ⟨(Algebra.adjoin ℤ (P.coord '' C)).toSubring, ?_, H R P h _ fun c m => Algebra.subset_adjoin ⟨c, m, rfl⟩⟩
  have := Algebra.finite_adjoin_of_finite_of_isIntegral (R := ℤ) (C.finite_toSet.image P.coord) (Set.forall_mem_image.2 fun c _ => by
    simpa using (integral_of_nil (A := ℤ) (h.nil c)).add (o_mem (b := b) (integralClosure ℤ R).toSubring c))
  obtain ⟨m, e⟩ := h.nil_p
  exact Module.finite_of_fg_torsion (Algebra.adjoin ℤ (P.coord '' C)) fun x =>
    ⟨⟨p ^ m, by simp [(Fact.out : p.Prime).ne_zero]⟩, Subtype.ext (by simp [e])⟩

theorem nil_quot {ι : Type} [Finite ι] {B : ι → Type} [∀ i, CommRing (B i)] (f : ∀ i, R →+* B i) (K : Ideal R)
    (hK : ∀ x, x ∈ K ↔ ∀ i, f i x = 0) (h : ∀ i, IsNilPt b S (P.map (f i))) : IsNilPt b S (P.map (Ideal.Quotient.mk K)) := by
  have key (R : Type) [CommRing R] (P : GPt F n R) (f : ∀ i, R →+* B i) (s : ∀ x y, (∀ i, f i x = f i y) → x = y)
      (h : ∀ i, IsNilPt b S (P.map (f i))) : IsNilPt b S P := by
    have N (x) (h : ∀ i, IsNilpotent (f i x)) : IsNilpotent x := by
      choose m e using h
      obtain ⟨M, hM⟩ := Finite.exists_le m
      exact ⟨M, s _ _ fun i => by simpa using pow_eq_zero_of_le (hM i) (e i)⟩
    refine ⟨pt_of_sep f s (fun i => (h i).1) fun u c => ?_, N _ fun i => by simpa using (h i).2, fun c => N _ fun i => by simpa [map_o] using (h i).3 c⟩
    exact isCont_int_iff.2 ((IsLocallyConstant.iff_eventually_eq _).2 fun g =>
      (eventually_all.2 fun i => (isCont_int_iff.1 (c i)).eventually_eq g).mono fun _ => s _ _)
  refine key _ _ (fun i => Ideal.Quotient.lift K (f i) fun x m => (hK x).1 m i) ?_ h
  rintro ⟨x⟩ ⟨y⟩ e
  exact Ideal.Quotient.eq.2 ((hK _).2 fun i => by rw [map_sub, sub_eq_zero]; exact e i)

section pro
variable (p) {B : Type} [CommRing B] [Algebra ℤ_[p] B] (𝒥 : Set (Ideal B))
def proj (J : 𝒥) : Build.pro p 𝒥 →+* B ⧸ J.1 := ⟨⟨⟨fun y => y.1 J, rfl⟩, fun _ _ => rfl⟩, rfl, fun _ _ => rfl⟩

theorem pro_top (Q : GPt F n B) (h : ∀ J ∈ 𝒥, Finite (B ⧸ J) ∧ IsNilPt b S (Q.map (Ideal.Quotient.mk J))) :
    ∃ _ : TopologicalSpace (Build.pro p 𝒥), IsTopologicalRing (Build.pro p 𝒥) ∧ CompactSpace (Build.pro p 𝒥) ∧ T2Space (Build.pro p 𝒥) ∧
      ∀ y, ∀ U ∈ 𝓝 y, ∃ K : Ideal (Build.pro p 𝒥), IsNilPt b S ((Q.map (Build.toPro p 𝒥)).map (Ideal.Quotient.mk K)) ∧
        (∃ q, Build.toPro p 𝒥 q - y ∈ K) ∧ ∀ z, z - y ∈ K → z ∈ U := by
  classical
  let _ (J : 𝒥) : TopologicalSpace (B ⧸ J.1) := ⊥
  have (J : 𝒥) : DiscreteTopology (B ⧸ J.1) := ⟨rfl⟩
  have (J : 𝒥) := (h J J.2).1
  have c : IsClosed (Build.pro p 𝒥 : Set (∀ J : 𝒥, B ⧸ J.1)) := isClosed_of_closure_subset fun y m s => by
    obtain ⟨z, a, c⟩ := mem_closure_iff.1 m _ (isOpen_set_pi (s := fun J => {y J})
      (s.finite_toSet.preimage (f := (Subtype.val : 𝒥 → _)) Subtype.val_injective.injOn) fun _ _ => isOpen_discrete _) fun _ _ => rfl
    exact (c s).imp fun f e J m => (a J m).symm.trans (e J m)
  refine ⟨inferInstance, inferInstanceAs (IsTopologicalRing (Build.pro p 𝒥).toSubring), isCompact_iff_compactSpace.1 c.isCompact, inferInstance, fun y U m => ?_⟩
  obtain ⟨V, m, l⟩ := (mem_nhds_induced Subtype.val y U).1 m
  rw [nhds_pi] at m
  obtain ⟨s, t, ht, l'⟩ := Filter.mem_pi'.1 m
  have hK (x) : x ∈ (⨅ J : s, RingHom.ker (proj p 𝒥 J.1)) ↔ ∀ J : s, proj p 𝒥 J.1 x = 0 := Submodule.mem_iInf _
  refine ⟨_, nil_quot (fun J : s => proj p 𝒥 J.1) _ hK fun J => (h J.1 J.1.2).2, ?_, fun z m => l (l' fun J hJ => ?_)⟩
  · exact (y.2 (s.image Subtype.val)).imp fun q e => (hK _).2 fun J => sub_eq_zero.2 (e J.1 (Finset.mem_image_of_mem _ J.2)).symm
  · rw [show z.1 J = y.1 J from sub_eq_zero.1 ((hK _).1 m ⟨J, hJ⟩)]; exact mem_of_mem_nhds (ht J)
end pro

unseal Y upt in
theorem exists_hom (h : IsNilPt b S P) : ∃ f : Y n b S →+* R, (upt n b S).map f = P := by
  obtain ⟨m, e⟩ := h.nil_p
  obtain ⟨f, hf⟩ : ∃ f : MvPolynomial (Coord F n) ℤ_[p] →+* R, ∀ c, f (.X c) = P.coord c :=
    ⟨MvPolynomial.eval₂Hom ((ZMod.castHom (ringChar.dvd (R := R) (x := p ^ m) (by simpa using e)) R).comp (PadicInt.toZModPow m)) P.coord, by simp⟩
  have eq : (GPt.ofCoord MvPolynomial.X).map f = P := ext_coord (by simp [hf])
  obtain ⟨B, _, hB⟩ := exists_finite h
  have i : RingHom.ker f ∈ Build.ideals n b S := by
    refine ⟨.of_injective (fun x => (⟨f.kerLift x, ?_⟩ : B)) fun _ _ e => f.kerLift_injective (congrArg Subtype.val e),
      nil_quot (P := .ofCoord MvPolynomial.X) (fun _ : Unit => f) (RingHom.ker f) (by simp) fun _ => eq ▸ h⟩
    obtain ⟨q⟩ := x
    exact poly_mem h.nil_p f B (by simpa [hf] using hB) q
  exact ⟨f.kerLift.comp (proj p _ ⟨_, i⟩), eq⟩

variable (b P) in
def oIdeal : Ideal R := .span (insert (p : R) (Set.range fun c => P.coord c - (b.o n R).coord c))
theorem oIdeal_le {I : Ideal R} : oIdeal b P ≤ I ↔ (p : R) ∈ I ∧ ∀ c, P.coord c - (b.o n R).coord c ∈ I := by
  simp [oIdeal, Ideal.span_le, Set.insert_subset_iff, Set.range_subset_iff]
theorem oIdeal_map (f : R →+* R') : (oIdeal b P).map f = oIdeal b (P.map f) :=
  eq_of_forall_ge_iff fun I => by simp [Ideal.map_le_iff_le_comap, oIdeal_le, map_o]
theorem pow_le_ker (g : (oIdeal b P).FG) {f : R →+* R'} (h : IsNilPt b S (P.map f)) : ∃ m : ℕ, oIdeal b P ^ m ≤ RingHom.ker f := by
  refine Ideal.exists_pow_le_of_le_radical_of_fg ?_ g
  rw [RingHom.ker, ← Ideal.comap_radical, ← Ideal.map_le_iff_le_comap, oIdeal_map]
  exact oIdeal_le.2 ⟨h.2, h.3⟩

variable (b S P) in
structure Good : Prop where
  noeth : IsNoetherianRing R
  complete : IsAdicComplete (oIdeal b P) R
  nat : ∀ y : R, ∃ a : Fin p, y - (a.1 : R) ∈ oIdeal b P
  sep : ∀ y : R, (∀ K, IsNilPt b S (P.map (Ideal.Quotient.mk K)) → y ∈ K) → y = 0

theorem good_of_top (f : MvPolynomial (Coord F n) ℤ_[p] →+* R) (hf : ∀ c, P.coord c = f (.X c))
    (h : ∃ _ : TopologicalSpace R, IsTopologicalRing R ∧ CompactSpace R ∧ T2Space R ∧ ∀ y, ∀ U ∈ 𝓝 y, ∃ K : Ideal R,
      IsNilPt b S (P.map (Ideal.Quotient.mk K)) ∧ (∃ q, f q - y ∈ K) ∧ ∀ z, z - y ∈ K → z ∈ U)
    (ne : oIdeal b P ≠ ⊤) : Good b S P ∧ (oIdeal b P).IsMaximal := by
  obtain ⟨_, _, _, _, h⟩ := h
  obtain ⟨C, hC⟩ := exists_coords n b S
  let I : Ideal R := .span (insert (p : R) ((fun c => P.coord c - (b.o n R).coord c) '' C))
  have fg : I.FG := Submodule.fg_span ((C.finite_toSet.image _).insert _)
  have pI : (p : R) ∈ I := Ideal.subset_span (.inl rfl)
  have le : I ≤ oIdeal b P := Ideal.span_mono (Set.insert_subset_insert (Set.image_subset_range _ _))
  have cl {J : Ideal R} (g : J.FG) (a : R) : IsClosed {y | y - a ∈ J} := (Ideal.isCompact_of_fg g).isClosed.preimage (continuous_sub_right a)
  have : Nontrivial (R ⧸ I) := Ideal.Quotient.nontrivial_iff.2 (ne_top_of_le_ne_top ne le)
  have : CharP (R ⧸ I) p := (CharP.charP_iff_prime_eq_zero Fact.out).2 (Ideal.Quotient.eq_zero_iff_mem.2 pI)
  let ι : ZMod p →+* R ⧸ I := ZMod.castHom dvd_rfl _
  let B : Subring R := ι.range.comap (Ideal.Quotient.mk I)
  have hB (y) : y ∈ B ↔ ∃ a : Fin p, y - (a.1 : R) ∈ I := by
    simp only [← Ideal.Quotient.eq, map_natCast]
    exact ⟨fun ⟨a, e⟩ => ⟨⟨a.val, a.val_lt⟩, by rw [← e, ← map_natCast ι, ZMod.natCast_zmod_val]⟩, fun ⟨a, e⟩ => ⟨a.1, by rw [e, map_natCast]⟩⟩
  have all (y) : y ∈ B := by
    have c : IsClosed (B : Set R) := by
      convert isClosed_iUnion_of_finite fun a : Fin p => cl fg (a.1 : R) using 1
      ext y; simp [hB]
    by_contra m
    obtain ⟨K, N, ⟨q, hq⟩, H⟩ := h y _ (c.compl_mem_nhds m)
    have := hC _ _ N (B.map (Ideal.Quotient.mk K)) fun c m => ⟨P.coord c, by
      simpa using B.add_mem (x := P.coord c - (b.o n R).coord c) ⟨0, (map_zero ι).trans
        (Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.subset_span (.inr ⟨c, m, rfl⟩))).symm⟩ (o_mem (b := b) B c), by simp⟩
    obtain ⟨z, hz, e⟩ := poly_mem N.nil_p ((Ideal.Quotient.mk K).comp f) (B.map (Ideal.Quotient.mk K)) (fun c => by
      simpa only [GPt.coord_map, hf, RingHom.comp_apply] using this c) q
    exact H z (Ideal.Quotient.eq.1 (e.trans (Ideal.Quotient.eq.2 hq))) hz
  have su : Function.Surjective ι := by rintro ⟨y⟩; exact all y
  have mx : I.IsMaximal := Ideal.Quotient.maximal_of_isField _ ((RingEquiv.ofBijective ι ⟨ι.injective, su⟩).symm.toMulEquiv.isField (Field.toIsField _))
  have e : I = oIdeal b P := mx.eq_of_le ne le
  have sep (y : R) (H : ∀ K, IsNilPt b S (P.map (Ideal.Quotient.mk K)) → y ∈ K) : y = 0 := by
    by_contra m
    obtain ⟨K, N, -, l⟩ := h y _ (compl_singleton_mem_nhds m)
    exact l 0 (by simpa using H K N) rfl
  have co : IsAdicComplete I R :=
    { haus' := fun y H => sep y fun K N => by
        obtain ⟨m, l⟩ := pow_le_ker (e ▸ fg) N
        rw [← e, Ideal.mk_ker] at l
        exact l (by simpa [SModEq.zero] using H m)
      prec' := fun u H => by
        simp only [SModEq.sub_mem, smul_eq_mul, Ideal.mul_top] at H ⊢
        obtain ⟨y, m⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed (fun m => {y | y - u m ∈ I ^ m})
          (fun m y a => by simpa using Ideal.sub_mem _ (Ideal.pow_le_pow_right m.le_succ a) (H m.le_succ)) (fun m => ⟨u m, by simp⟩)
          (cl (Submodule.FG.pow fg 0) _).isCompact fun m => cl (Submodule.FG.pow fg m) _
        exact ⟨y, fun k => sub_mem_comm_iff.1 (Set.mem_iInter.1 m k)⟩ }
  have := isNoetherianRing_of_surjective _ _ ι su
  exact ⟨⟨isNoetherianRing_of_isAdicComplete (I := I) fg, e ▸ co, fun y => e ▸ (hB y).1 (all y), sep⟩, e ▸ mx⟩

unseal Y upt in
variable (n b S) in
theorem good : Good b S (upt n b S) ∧ (oIdeal b (upt n b S)).IsMaximal := by
  refine good_of_top (Build.toPro p (Build.ideals n b S)) (congrFun (GPt.coord_ofCoord _))
    (pro_top p (Build.ideals n b S) (.ofCoord MvPolynomial.X) fun _ h => h) ?_
  obtain ⟨f, e⟩ := exists_hom (nil_o (n := n) (b := b) (S := S) (R := ZMod p) (by simp))
  refine ne_top_of_le_ne_top (RingHom.ker_ne_top f) ?_
  rw [RingHom.ker, ← Ideal.map_le_iff_le_comap, oIdeal_map, e, oIdeal_le]
  simp

end Univ
end ArtinAllFields.Gal
