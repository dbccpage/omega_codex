import Gln.GaussianModel.ArthurParameters.Tower.ExternalProduct
import Gln.GaussianModel.ArthurParameters.Tower.Additivity
import Gln.GaussianModel.ArthurParameters.Tower.DegreeSlice

namespace ArthurParameters.Tower

open CategoryTheory Limits RamanujanBound Variety Axes Pairing Descent Spectator Function
open scoped ENNReal

noncomputable section

set_option linter.unusedSectionVars false

def extra (q : ℕ) : (ℕ → ℝ) →ₗ[ℝ] ℝ := ∑ s ∈ .range (q + 1), ((-1) ^ s * (q + 1).choose (s + 1) : ℝ) • LinearMap.proj s

theorem extra_eq {q : ℕ} {p : ℕ → ℝ} (h : (fwdDiff 1)^[q + 1] p 0 = 0) : extra q (fun s => p (s + 1)) = p 0 := by
  rw [fwdDiff_iter_eq_sum_shift, Finset.sum_range_succ'] at h
  have : (-1) ^ q * extra q (fun s => p (s + 1)) = ∑ s ∈ .range (q + 1), ((-1 : ℤ) ^ (q + 1 - (s + 1)) * (q + 1).choose (s + 1)) • p (0 + (s + 1) • 1) := by
    rw [extra, LinearMap.sum_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun s m => ?_
    obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le' (Finset.mem_range_succ_iff.1 m)
    obtain e | e := neg_one_pow_eq_or ℝ s <;> simp [pow_add, e, mul_assoc]
  rw [← this] at h
  exact mul_left_cancel₀ (a := (-1) ^ q) (by simp) (by simpa [pow_succ, add_neg_eq_zero] using h)

@[simp] theorem extra_const (q : ℕ) (x : ℝ) : extra q (fun _ => x) = x := extra_eq (p := fun _ => x) (by
  rw [iterate_succ_apply, fwdDiff_const, iterate_fixed (fwdDiff_const ..)])

section

variable {G B σ : Type} [AddCommGroup G] [DecidableEq G] [Ring B] [SetLike σ B] [AddSubgroupClass σ B] {𝒜 : G → σ} [GradedRing 𝒜] {r : ℕ} {𝔸 : Axes 𝒜 r}
  {R : Type} [Ring R] [BigLength R] {E : 𝔸.Large R} {x : Subring.center B} {g : G}

theorem off_twist (h : Off x E) (g) : Off x ((𝔸.twist R g).obj E) := by
  obtain ⟨K, rfl⟩ := E.exists_Q
  exact (off_Q fun i => Serre.Within.map (h K (.refl _) i) (GrMod.twistF 𝒜 _ g) fun M h => Faint.of_maps (ι := Unit) (fun _ => h)
    (fun _ => (Tot.untwist M _).toLinearMap) fun t z => (z ()).imp fun n z => (Tot.untwist M _).injective (by simpa using z)).of_iso ((𝔸.twistQ R g).app K).symm

theorem isIso_twist (h : IsIso ((𝔸.toTwist R x g).app E)) (a) : IsIso ((𝔸.toTwist R x g).app ((𝔸.twist R a).obj E)) :=
  IsIso.of_isIso_fac_right ((𝔸.toTwist_twist R x E (add_comm a g)).trans (𝔸.twist_map_toTwist R x E rfl).symm)

theorem extra_twist {q : ℕ} (t : Fin (q + 1) → Subring.center B) (mem : ∀ l, (t l).1 ∈ 𝒜 g) (nz : 𝔸.NoZero (.range fun l => (t l).1)) {f : 𝔸.Large R → ℝ}
    (add : ∀ {A B C}, IsExt A B C → isFin _ A → isFin _ C → f B = f A + f C) (fin : isFin _ E) :
    extra q (fun s => f ((𝔸.twist R ((s + 1) • g)).obj E)) = f E := by
  have zero {A} (z : IsZero A) : f A = 0 := by simpa using add (.id_zero A z) (.of_isZero z) (.of_isZero z)
  have iso {A A'} (h : isFin _ A) (e : A ≅ A') : f A' = f A := by
    have z := isZero_zero (𝔸.Large R)
    rw [add ((IsExt.id_zero A z).iso₂ e) h (.of_isZero z), zero z, add_zero]
  have key (S : Finset (Fin (q + 1))) : ∃ K, isFin _ K ∧ (∀ l ∈ S, Large.Nil (.of (t l) (mem l)) K) ∧
      ∀ s : ℕ, f ((𝔸.twist R (s • g)).obj K) = (fwdDiff 1)^[S.card] (fun s : ℕ => f ((𝔸.twist R (s • g)).obj E)) s := by
    induction S using Finset.cons_induction with
    | empty => exact ⟨E, fin, by simp, fun _ => rfl⟩
    | cons l S n ih =>
    obtain ⟨K, fin, nil, e⟩ := ih
    obtain ⟨C, p, tri⟩ := IsTri.cone (K.times (t l) g)
    have fin' := tri.isExt.fin₃ fin (KeepsFin.fin fin)
    refine ⟨C, fin', Finset.forall_mem_cons .. |>.2 ⟨.cone (n := 1) tri (pow_one _) (one_smul ..), fun j m => .ext tri.isExt.rot (nil j m).twist (nil j m).shift⟩, fun s => ?_⟩
    rw [Finset.card_cons, iterate_succ_apply', fwdDiff, ← e, ← e,
      add ((tri.isExt.map (𝔸.twist R (s • g))).iso₂ ((𝔸.twistAdd R _ _ _ (succ_nsmul' g s).symm).app K)) (KeepsFin.fin fin) (KeepsFin.fin fin'), add_sub_cancel_left]
  obtain ⟨K, -, nil, e⟩ := key .univ
  refine (extra_eq (p := fun s => f ((𝔸.twist R (s • g)).obj E)) ?_).trans (iso fin (by rw [zero_smul]; exact ((𝔸.twistZero R).app E).symm))
  simpa only [Finset.card_univ, Fintype.card_fin] using (e 0).symm.trans
    (zero (Functor.map_isZero _ (Large.isZero_of_nil nz (Set.forall_mem_range.2 fun l => ⟨_, rfl, nil l (Finset.mem_univ l)⟩))))

end

variable {k : Type} [Field k] {q : ℕ} {X P : Variety k}

variable (X q) in
structure Segre extends Coords X where
  label : Fin (r + 1) → Fin (q + 1)
  cover (i l) : ∃ j, S.val j = S.val i ∧ label j = l

theorem exists_segre (c : Coords X) (q) : ∃ s : Segre q X, s.S.deg = c.S.deg := by
  have : NeZero (c.r * q + q + c.r) := ⟨by have := c.pos.1; omega⟩
  let e : Fin (c.r * q + q + c.r + 1) ≃ Fin (c.r + 1) × Fin (q + 1) := Fintype.equivOfCardEq (by simp; ring)
  exact ⟨⟨⟨_, ⟨_, fun i => c.S.val (e i).1, fun _ => c.S.mem _, c.S.irr_le.trans (Ideal.radical_mono (Ideal.span_mono
    (Set.range_subset_iff.2 fun i => ⟨e.symm (i, 0), by simp⟩)))⟩, c.polarises⟩, fun i => (e i).2, fun i l => ⟨e.symm ((e i).1, l), by simp⟩⟩, rfl⟩

theorem polarises_base : (base k q).Polarises (1 : ℤ) := (ordinary_space k _).polarises

abbrev central (𝒜 : X.Alg) (a : X.A) : Subring.center 𝒜.B := ⟨algebraMap _ _ a, Subring.mem_center_iff.2 fun y => (Algebra.commutes a y).symm⟩

variable (𝒜 : X.Alg) (𝔅 : (base k q).Alg)

def toBox : (box 𝒜 (selfAlg (base k q))).B →+* (box 𝒜 𝔅).B := boxMap (.id k 𝒜.B) (IsScalarTower.toAlgHom k (base k q).A 𝔅.B)

theorem toBox_inl (x) : toBox 𝒜 𝔅 (inl _ _ x) = inl 𝒜 𝔅 x := boxMap_inl ..

theorem toBox_inr (y) : toBox 𝒜 𝔅 (inr _ _ y) = inr 𝒜 𝔅 (algebraMap (base k q).A _ y) := boxMap_inr ..

theorem toBox_fst (a) : toBox 𝒜 𝔅 (algebraMap _ _ ((X.fst (base k q)).ring a)) = algebraMap _ _ ((X.fst (base k q)).ring a) := by
  rw [algebraMap_fst, algebraMap_fst, toBox_inl]

theorem toBox_baseCoordinate (l : Fin (q + 1)) : toBox 𝒜 𝔅 (algebraMap _ _ (elementT X l)) = algebraMap _ _ (elementT X l) := by rw [elementT, algebraMap_snd, algebraMap_snd, toBox_inr]; rfl

theorem toBox_commute (z y) : Commute (toBox 𝒜 𝔅 z) (inr 𝒜 𝔅 y) := box_induction' (fun _ _ x _ a _ => by
  rw [map_mul, toBox_inl, toBox_inr]; exact (inl_commute ..).mul_left ((Algebra.commute_algebraMap_left ..).map _)) (fun _ _ a b => map_add (toBox 𝒜 𝔅) .. ▸ a.add_left b) z

namespace Segre

variable (c : Segre q X)

abbrev coords : Coords (X.prod (base k q)) where
  r := c.r
  pos := c.pos
  S := ⟨(c.S.deg, (1 : ℤ)), fun i => (X.fst _).ring (c.S.val i) * elementT X (c.label i), fun i =>
    (X.prod _).mul_mem ((X.fst _).map_mem (c.S.mem i)) ((X.snd (base k q)).map_mem (MvPolynomial.isWeightedHomogeneous_X k (fun _ => (1 : ℤ)) (c.label i)))
      (Prod.fst_add_snd ((c.S.deg, 1) : X.G × ℤ)), by
      rw [Ideal.radical_eq_sInf]
      refine le_sInf fun p ⟨le, prime⟩ => by_contra fun n => ?_
      obtain ⟨l, hl⟩ : ∃ l, elementT X l ∉ p := by contrapose! n; exact irr_le_span_baseCoordinate.trans (Ideal.span_le.2 (Set.range_subset_iff.2 n))
      refine n ((X.fst _).irr_le.trans (prime.radical_le_iff.2 (Ideal.map_le_iff_le_comap.2 (c.S.irr_le.trans
        ((prime.comap _).radical_le_iff.2 (Ideal.span_le.2 (Set.range_subset_iff.2 fun i => ?_)))))))
      obtain ⟨j, e, rfl⟩ := c.cover i l
      exact e ▸ (prime.mem_or_mem (le (Ideal.subset_span ⟨j, rfl⟩))).resolve_right hl⟩
  polarises := c.polarises.prod polarises_base

abbrev big := c.coords.axes (box 𝒜 𝔅)

abbrev acts : Acts 𝔅 (c.big 𝒜 (selfAlg _)) (c.big 𝒜 𝔅) where
  ring := toBox 𝒜 𝔅
  mem g z h := box_induction h (fun x a y b => by rw [map_mul, toBox_inl, toBox_inr]; exact box_mem a (𝔅.algebraMap_mem b))
    fun _ _ a b => map_add (toBox 𝒜 𝔅) .. ▸ add_mem a b
  h_eq := rfl
  ring_x i := by simp only [map_mul, toBox_fst, toBox_baseCoordinate]
  τ := AddMonoidHom.inr X.G ℤ
  β := inr 𝒜 𝔅
  β_mem := inr_mem
  comm := toBox_commute 𝒜 𝔅
  divides i := ⟨c.label i, central _ ((X.fst _).ring (c.S.val i)), (box 𝒜 (selfAlg (base k q))).algebraMap_mem (Mod.mem_of_eq (X.prod (base k q)).O
    (g := (X.fst (base k q)).deg c.S.deg) ((X.fst (base k q)).map_mem (c.S.mem i)) (Prod.ext (sub_zero _).symm (sub_self (1 : ℤ)).symm)), (map_mul ..).trans (congrArg₂ _ (toBox_fst ..).symm (algebraMap_snd _))⟩

abbrev fibred : Fibred (c.axes 𝒜) (c.big 𝒜 (selfAlg _)) where
  deg := (X.fst _).deg
  ring := (inl 𝒜 (selfAlg (base k q))).toRingHom
  mem _ _ := inl_mem
  central _ h := box_central (fun x => Commute.map (Subring.mem_center_iff.1 h x) _) fun _ => (inl_commute ..).symm
  divides i := ⟨i, _, (map_mul ..).trans (congrArg (· * _) (algebraMap_fst _))⟩

variable {𝔅} (R : Type) [Ring R] [BigLength R] (W : Bundle 𝔅)

def push : (c.big 𝒜 𝔅).Large R ⥤ (c.axes 𝒜).Large R := (c.acts 𝒜 𝔅).times R W ⋙ (c.fibred 𝒜).image R

instance : (c.push 𝒜 R W).CommShift ℤ := inferInstanceAs ((_ ⋙ _).CommShift ℤ)

instance : (c.push 𝒜 R W).IsTriangulated := inferInstanceAs ((c.acts 𝒜 𝔅).times R W ⋙ (c.fibred 𝒜).image R).IsTriangulated

instance : KeepsFin (c.push 𝒜 R W) :=
  ⟨fun h => ((c.fibred 𝒜).exists_esize_le.choose_spec R _).trans_lt (ENNReal.mul_lt_top (by simp) (KeepsFin.fin (F := (c.acts 𝒜 𝔅).times R W) h))⟩

variable {𝒜 R} {E : (c.big 𝒜 𝔅).Large R}

theorem cen_central (a : X.A) : (c.fibred 𝒜).cen (central 𝒜 a) = central _ ((X.fst _).ring a) := Subtype.ext (algebraMap_fst a).symm

theorem push_twist (s : X.Form) (E : (c.big 𝒜 𝔅).Large R) :
    Nonempty ((c.push 𝒜 R W).obj (((c.big 𝒜 𝔅).twist R ((X.fst _).deg s.deg)).obj E) ≅ ((c.axes 𝒜).twist R s.deg).obj ((c.push 𝒜 R W).obj E)) ∧
    (IsIso (((c.big 𝒜 𝔅).toTwist R (central _ ((X.fst _).ring s.val)) ((X.fst _).deg s.deg)).app E) →
      IsIso (((c.axes 𝒜).toTwist R (central 𝒜 s.val) s.deg).app ((c.push 𝒜 R W).obj E))) := by
  obtain ⟨⟨i⟩, h⟩ := (c.acts 𝒜 𝔅).times_twist W (x := central _ ((X.fst _).ring s.val)) (y := central _ ((X.fst _).ring s.val))
    (Alg.algebraMap_mem _ ((X.fst _).map_mem s.mem)) (toBox_fst 𝒜 𝔅 s.val) E
  obtain ⟨⟨j⟩, h'⟩ := (c.fibred 𝒜).image_twist (x := central 𝒜 s.val) (𝒜.algebraMap_mem s.mem) (((c.acts 𝒜 𝔅).times R W).obj E)
  rw [cen_central] at h'
  exact ⟨⟨((c.fibred 𝒜).image R).mapIso i ≪≫ j⟩, h' ∘ h⟩

theorem off_push (s : X.Form) (h : Off (central _ ((X.fst _).ring s.val)) E) : Off (central 𝒜 s.val) ((c.push 𝒜 R W).obj E) := by
  refine (c.fibred 𝒜).off_image (x := central 𝒜 s.val) (𝒜.algebraMap_mem s.mem) ?_
  rw [cen_central]
  exact (c.acts 𝒜 𝔅).off_times W (x := central _ ((X.fst _).ring s.val)) (Alg.algebraMap_mem _ ((X.fst _).map_mem s.mem)) (toBox_fst 𝒜 𝔅 s.val)
    (fun z m => box_central (fun x => toBox_inl 𝒜 𝔅 x ▸ Commute.map (Subring.mem_center_iff.1 m _) (toBox 𝒜 𝔅)) fun y => (toBox_commute 𝒜 𝔅 z y).symm) h

theorem isExt_push {U V W : Bundle 𝔅} (h : U.IsExt V W) (E) : IsExt ((c.push 𝒜 R U).obj E) ((c.push 𝒜 R V).obj E) ((c.push 𝒜 R W).obj E) :=
  ((c.acts 𝒜 𝔅).isExt h E).map ((c.fibred 𝒜).image R)

variable (𝔅) in
theorem exists_sum_abs_cls_push_le_mul_norm [Algebra P.A 𝒜.B] [IsNoetherianRing P.A] {s : (c.axes 𝒜).Setting P} {J V} {𝒞 : Type} [BooleanAlgebra 𝒞] (e : s.ColourSections J 𝒞)
    (v : s.Admits J V) (n : ℕ) : ∃ C : ℕ, ∀ (R : Type) [Ring R] [BigLength R] (E : (c.big 𝒜 𝔅).Mod R) {ι : Type} [Fintype ι] {A : ι → 𝒞} {w : ι → Bundle 𝔅 →₀ ℝ},
    Pairwise (Disjoint on A) → (∀ i, IsBoundedBundleCombination n (w i)) → ∑ i, |Finsupp.linearCombination ℝ (fun W => s.cls e V ((c.push 𝒜 R W).obj E.obj) (A i)) (w i)| ≤ C * ‖E‖ := by
  obtain ⟨C₁, S, h₁⟩ := (c.acts 𝒜 𝔅).exists_mass_Q_le n
  obtain ⟨C₂, h₂⟩ := exists_sum_mass_le e v
  obtain ⟨C₃, h₃⟩ := (c.fibred 𝒜).exists_esize_le
  obtain ⟨C₄, h₄⟩ := (c.acts 𝒜 𝔅).exists_brick_le S
  refine ⟨n * (C₁ * (C₂ * (C₃ * C₄))), fun R _ _ E ι _ A w d cheap => ?_⟩
  let m (i) := ∑ g ∈ S, mass e V (A i) (((c.fibred 𝒜).image R).obj (((c.acts 𝒜 𝔅).brick R g).obj E.obj))
  have one i W (h : W ∈ (w i).support) : ENNReal.ofReal |s.cls e V ((c.push 𝒜 R W).obj E.obj) (A i)| ≤ Fintype.card W.ι * (C₁ * m i) := by
    have hm := (isMass_mass (R := R) e v (A i)).comap ((c.fibred 𝒜).image R)
    obtain ⟨K, hK⟩ := E.obj.exists_Q
    refine (abs_le_mass e v (KeepsFin.fin E.2) _).trans ((hm.congr ((model ..).on (eqToIso hK.symm))).trans_le
      ((h₁ R hm W ((cheap i).degrees W h).1 ((cheap i).degrees W h).2 K).trans_eq ?_))
    rw [hK, mul_left_comm]
  have all i : ENNReal.ofReal |Finsupp.linearCombination ℝ (fun W => s.cls e V ((c.push 𝒜 R W).obj E.obj) (A i)) (w i)| ≤ n * (C₁ * m i) := by
    grw [Finsupp.linearCombination_apply, Finsupp.sum, Finset.abs_sum_le_sum_abs, ← ENNReal.ofReal_natCast n, ← (cheap i).cost, Finsupp.sum,
      ENNReal.ofReal_sum_of_nonneg fun _ _ => by positivity, ENNReal.ofReal_sum_of_nonneg fun _ _ => by positivity, Finset.sum_mul]
    refine Finset.sum_le_sum fun W h => ?_
    grw [smul_eq_mul, abs_mul, ENNReal.ofReal_mul (abs_nonneg _), ENNReal.ofReal_mul (abs_nonneg _), one i W h, ENNReal.ofReal_natCast, mul_assoc]
  have sum : ∑ i, m i ≤ C₂ * (C₃ * (C₄ * esize E.obj)) := by
    grw [← h₄, Finset.mul_sum, Finset.mul_sum]
    exact Finset.sum_comm.trans_le (Finset.sum_le_sum fun g _ => (h₂ R _ d).trans (by grw [h₃]))
  rw [← ENNReal.ofReal_le_ofReal_iff (mul_nonneg (by positivity) (FinPart.norm_nonneg E)), ENNReal.ofReal_sum_of_nonneg fun _ _ => abs_nonneg _,
    ENNReal.ofReal_mul (by positivity), FinPart.ofReal_norm, ENNReal.ofReal_natCast]
  grw [Finset.sum_le_sum fun i _ => all i, ← Finset.mul_sum, ← Finset.mul_sum, sum]
  simp [mul_assoc]

end Segre

end

end ArthurParameters.Tower
