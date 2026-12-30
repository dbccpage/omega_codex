import Gln.ArtinConjecture.AllFieldsProofs.PatchedComplexes.ChartPrincipalSeries.Defs
import Gln.ArtinConjecture.AllFieldsProofs.PatchedComplexes.ChartLocalOperators.Basic
import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.ParabolicInduction.CompactSection
import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.FixedField.Basic
import Gln.ArtinConjecture.AllFields.Assembly.PrincipalSeries.AdelicMatrices
import Gln.ArtinConjecture.AllFields.Complexes.OrdinaryChains.Stages.LocalSymbol
set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
noncomputable section
open scoped Classical
namespace ArtinAllFieldsProofs.PrincipalSeriesSurjectivity
open CategoryTheory _root_.ArtinAllFields.EF.Sh _root_.ArtinAllFields.Cx _root_.ArtinAllFields.Cx.Lc _root_.ArtinAllFieldsProofs.ChartPrincipalSeriesMap Topology

variable {p N : ℕ} [Fact p.Prime] {K R ι : Type} [Fintype ι] [Field K] [NumberField K] [CommRing R] [Algebra ℤ_[p] R]
  {g : ι → Gen K} {η : ι → Polynomial R} {I : Ideal R} (X : Side p K)

abbrev U (p : ℕ) (g : ι → Gen K) (j : ι) : Subgroup ((g j).w.adicCompletion K)ˣ :=
  (ArtinAllFields.Loc.units _).map (powMonoidHom (p ^ depth p (g j).w))

theorem mem_iwahoriLevel_iff_localMatrix {x : GA K N} : x ∈ iwQ p N g ↔ ∀ j, evG (g j).w x ∈ ArtinAllFields.Loc.iwahoriSubgroupWithDiagonal (Fin N) (U p g j) := by
  simp only [iwQ, Subgroup.mem_iInf]; rfl

theorem finite_primeSet : (pQ g).Finite := Set.finite_range _

theorem notP (h : IsChart p g η I) (j : ι) : (g j).w ∉ X.P := fun m => (h.valid j).tame (X.nonempty.2.subset m)

theorem inter_P (h : IsChart p g η I) : X.P ∩ pQ g = ∅ :=
  Set.eq_empty_of_forall_notMem fun v ⟨a, j, e⟩ => notP X h j (by rw [show (g j).w = v from e]; exact a)

theorem tame (h : IsChart p g η I) (j : ι) : ArtinAllFields.Loc.IsTame (U p g j) := (ArtinAllFieldsProofs.ChartLocalHeckeOperators.deep h j).toIsTame

def Up (g : ι → Gen K) (b : GA K N) : Prop := ∀ j, (evG (g j).w b).val.BlockTriangular id

theorem Up.mul {a b : GA K N} (ha : Up g a) (hb : Up g b) : Up g (a * b) := fun j => by
  rw [map_mul, Units.val_mul]; exact (ha j).mul (hb j)

theorem Up.inv {a : GA K N} (ha : Up g a) : Up g a⁻¹ := fun j => by
  have := (evG (g j).w a).invertible
  rw [map_inv, Matrix.coe_units_inv]; exact Matrix.blockTriangular_inv_of_blockTriangular (ha j)

theorem up_of_mem_bor {a : GA K N} (ha : a ∈ BorelIwasawa.borel₂ N K) : Up g a := fun _ _ _ l => congrArg (ev _) (ha l) |>.trans (map_zero _)

theorem up_of_tri {b : GA K N} {t} (h : X.IsTri (part (pQ g) b) t) : Up g b := fun j i k (l : k < i) => by
  have e := (congrArg (ev (g j).w) (h i k l.le)).trans ((Par.ev_nat i k).trans (if_neg l.ne'))
  have m : (g j).w ∈ pQ g := ⟨j, rfl⟩
  have : evG (g j).w (part (pQ g) b) = evG (g j).w b := by rw [evalGL_part, if_pos m]
  exact (congrArg (fun z : GL (Fin N) _ => z.val i k) this).symm.trans e

theorem exists_tri {b : GA K N} (hb : Up g b) : ∃ t, X.IsTri (part (pQ g) b) t := by
  have : part (pQ g) b ∈ BorelIwasawa.borel₂ N K := fun i j l => ArtinSoluble.Z.K.Ad.ev_ext fun v => by
    change (evG v (part (pQ g) b)).val i j = ev v 0
    rw [evalGL_part, map_zero]
    split_ifs with m
    · obtain ⟨k, rfl⟩ := m; exact hb k l
    · exact Matrix.one_apply_ne (Ne.symm (ne_of_lt l))
  obtain ⟨_, t, k⟩ := Par.exists_tri X (B := Par.noBlk N K) Set.finite_empty (Par.borel_le_parabolic this)
  exact ⟨t, Par.noBlk_tri.1 k⟩

theorem tri_mul {a b : GA K N} {s t : Fin N → (Af K)ˣ} (h : X.IsTri a s) (h' : X.IsTri b t) : X.IsTri (a * b) (s * t) :=
  Par.noBlk_tri.1 (by simpa using Par.tri_mul (Par.noBlk_tri (g := (1 : GA K 0)).2 h) (Par.noBlk_tri (g := (1 : GA K 0)).2 h'))

theorem tri_unique {a : GA K N} {s t : Fin N → (Af K)ˣ} (h : X.IsTri a s) (h' : X.IsTri a t) : s = t :=
  (Par.tri_unique (Par.noBlk_tri (g := (1 : GA K 0)).2 h) (Par.noBlk_tri (g := (1 : GA K 0)).2 h')).2

theorem tri_diag {b : GA K N} {t} (h : X.IsTri (part (pQ g) b) t) (hg : IsChart p g η I) (j : ι) (i : Fin N) :
    (evU (g j).w (t i)).val = (evG (g j).w b).val i i := by
  have e := (congrArg (ev (g j).w) (h i i le_rfl)).trans ((Par.ev_nat i i).trans (if_pos rfl))
  have : evG (g j).w (part (pQ g) b) = evG (g j).w b := by rw [evalGL_part, if_pos ⟨j, rfl⟩]
  rw [← this]
  refine Eq.trans ?_ e.symm
  simp [Par.nv, notP X hg j]

def wtB (δ : Fin N → (Af K)ˣ →* Rˣ) (g : ι → Gen K) (b : GA K N) : R :=
  if h : ∃ t, X.IsTri (part (pQ g) b) t then (X.wt (pQ g) δ h.choose : R) else 0

variable {δ : Fin N → (Af K)ˣ →* Rˣ}

theorem borelWeight_eq_of_isTriangular {b : GA K N} {t} (h : X.IsTri (part (pQ g) b) t) : wtB X δ g b = (X.wt (pQ g) δ t : R) := by
  have e : ∃ t, X.IsTri (part (pQ g) b) t := ⟨t, h⟩
  rw [wtB, dif_pos e, tri_unique X e.choose_spec h]

theorem borelWeight_mul {a b : GA K N} (ha : Up g a) (hb : Up g b) : wtB X δ g (a * b) = wtB X δ g a * wtB X δ g b := by
  obtain ⟨s, hs⟩ := exists_tri X ha
  obtain ⟨t, ht⟩ := exists_tri X hb
  have := tri_mul X hs ht
  rw [← map_mul] at this
  rw [borelWeight_eq_of_isTriangular X hs, borelWeight_eq_of_isTriangular X ht, borelWeight_eq_of_isTriangular X this, map_mul, Units.val_mul]

theorem up_one : Up g (1 : GA K N) := fun j => by rw [map_one]; exact Matrix.blockTriangular_one

theorem borelWeight_one : wtB X δ g (1 : GA K N) = 1 := by
  have : X.IsTri (part (pQ g) (1 : GA K N)) 1 := by rw [map_one]; exact Par.noBlk_tri.1 (Par.tri_one)
  rw [borelWeight_eq_of_isTriangular X this, map_one, Units.val_one]

theorem pow_one_of_mem (hp : (p : R) ∈ I) {a : R} (ha : a - 1 ∈ I) : ∀ k : ℕ, a ^ p ^ k - 1 ∈ I ^ (k + 1)
  | 0 => by simpa using ha
  | k + 1 => by
    have ih := pow_one_of_mem hp ha k
    set b := a ^ p ^ k
    rw [pow_succ p, pow_mul, show b ^ p - 1 = (∑ i ∈ Finset.range p, b ^ i) * (b - 1) from (geom_sum_mul b p).symm, pow_succ' I]
    refine Ideal.mul_mem_mul ?_ ih
    have : b - 1 ∈ I := Ideal.pow_le_self k.succ_ne_zero ih
    have e : ∑ i ∈ Finset.range p, b ^ i = ∑ i ∈ Finset.range p, (b ^ i - 1) + p := by simp [Finset.sum_sub_distrib]
    rw [e]
    refine add_mem (sum_mem fun i _ => ?_) hp
    rw [← geom_sum_mul b i]; exact I.mul_mem_left _ this

theorem pow_eq_one (h : IsChart p g η I) {a : Rˣ} (ha : (a : R) - 1 ∈ I) (j : ι) : a ^ p ^ depth p (g j).w = 1 := by
  refine Units.ext (sub_eq_zero.1 ?_)
  have := Ideal.pow_le_pow_right (Nat.le_succ _) (pow_one_of_mem h.p_mem ha (depth p (g j).w))
  rw [h.deep j, Ideal.mem_bot] at this
  simpa using this

theorem absNorm_one (h : IsChart p g η I) (j : ι) : (Ideal.absNorm (g j).w.asIdeal : R) = 1 := by
  set n := Ideal.absNorm (g j).w.asIdeal
  have n1 : 1 ≤ n := Nat.one_le_iff_ne_zero.2 (EpsilonCharacter.absNorm_ne _)
  have d : p ^ depth p (g j).w ∣ n - 1 := (pow_dvd_pow p (Nat.div_le_self _ 2)).trans pow_padicValNat_dvd
  have z : ((n - 1 : ℕ) : R) = 0 := by
    obtain ⟨c, e⟩ := d
    have := Ideal.pow_mem_pow h.p_mem (depth p (g j).w)
    rw [h.deep j, Ideal.mem_bot] at this
    rw [e, Nat.cast_mul, Nat.cast_pow, this, zero_mul]
  rw [Nat.cast_sub n1, Nat.cast_one, sub_eq_zero] at z
  exact z

theorem delta_unit (h : IsChart p g η I) (hd : ∀ i a, (δ i a : R) - 1 ∈ I) (j : ι) {x : (Af K)ˣ}
    (hx : evU (g j).w x ∈ U p g j) (i : Fin N) : δ i (part {(g j).w} x) = 1 := by
  obtain ⟨y, -, e⟩ := hx
  obtain ⟨z, rfl⟩ := ArtinAllFields.StageFunctoriality.evalUnits_surjective (g j).w y
  have : part {(g j).w} x = part {(g j).w} z ^ p ^ depth p (g j).w := idele_ext fun v => by
    rw [map_pow, evalUnits_part, evalUnits_part]
    split_ifs with m
    · rw [Set.mem_singleton_iff] at m; subst m; exact e.symm
    · simp
  rw [this, map_pow, pow_eq_one h (hd i _) j]

theorem valued_one_of_unit {v : Pl K} {x : (Af K)ˣ} (hx : evU v x ∈ ArtinAllFields.Loc.units (v.adicCompletion K)) :
    IsSUnit ∅ (part {v} x) := fun w _ => by
  rw [valuation_part]
  split_ifs with m
  · rw [Set.mem_singleton_iff] at m; subst m
    have h1 : ‖ev w x.val‖ = 1 := hx
    exact Valued.toNormedField.norm_le_one_iff.1 h1.le |>.antisymm (not_lt.1 fun c => absurd (Valued.toNormedField.norm_lt_one_iff.2 c) h1.ge.not_gt)
  · rfl

theorem eps_Q (h : IsChart p g η I) {x : (Af K)ˣ} : eps p X.P R (part (pQ g) x) = 1 := by
  simp only [eps, MonoidHom.comp_apply, part_part, inter_P X h, part_empty, map_one]

theorem wt_unit (h : IsChart p g η I) (hd : ∀ i a, (δ i a : R) - 1 ∈ I) {t : Fin N → (Af K)ˣ}
    (ht : ∀ j i, evU (g j).w (t i) ∈ U p g j) : X.wt (pQ g) δ t = 1 := by
  have one (j : ι) (i : Fin N) : δ i (part {(g j).w} (t i)) * eps p X.Pᶜ R (part {(g j).w} (t i)) ^ i.rev.1 = 1 := by
    have u : IsSUnit (wild p K) (part {(g j).w} (t i)) := fun v _ => valued_one_of_unit (by
      obtain ⟨y, hy, e⟩ := ht j i
      rw [← e]; exact pow_mem hy _) v id
    have : eps p X.Pᶜ R (part {(g j).w} (t i)) = 1 := by
      have := eps_unit (R := R) X.Pᶜ (wild p K) (le_refl (wild p K)) u X.totallyComplex
      rwa [part_part, Set.inter_eq_right.2 (Set.singleton_subset_iff.2 (show (g j).w ∈ (wild p K)ᶜ from (h.valid j).tame))] at this
    rw [delta_unit h hd j (ht j i), this, one_pow, one_mul]
  simp only [Side.wt, MonoidHom.finsetProd_apply, MonoidHom.comp_apply, Pi.evalMonoidHom_apply, MonoidHom.inv_apply,
    MonoidHom.mul_apply, MonoidHom.pow_apply, eps_Q X h, one_pow, mul_one]
  refine Finset.prod_eq_one fun i _ => inv_eq_one.2 ?_
  rw [← FixedFieldPlaces.prod_part (finite_primeSet (g := g)) (a := t i), map_prod, map_prod, ← Finset.prod_pow, ← Finset.prod_mul_distrib]
  refine Finset.prod_eq_one fun v hv => ?_
  obtain ⟨j, rfl⟩ := (Set.Finite.mem_toFinset _).1 hv
  exact one j i

end ArtinAllFieldsProofs.PrincipalSeriesSurjectivity
