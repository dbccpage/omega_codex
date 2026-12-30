import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Blocks.HerrComplex.InertiaGenerator
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Blocks.AnnulusPeriods
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Blocks.FiniteComplex
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Blocks.Divisor
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Blocks.AcyclicCircles
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Blocks.WeilReciprocity
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Blocks.ConeExponentials
open Filter Topology
open scoped Matrix
noncomputable section
namespace ArtinSoluble.L.Blk
open FrobeniusEquationRadii BlockSummands
variable {p : ℕ} [Fact p.Prime] {K : PField p} [FiniteDimensional ℚ_[p] K] [HasQuad K] {K' : PField p}
  {R S n m : Type} [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m] {s : ℝ} {t : Bool}

section
variable [NormedCommRing R] [Algebra (Unr p) R] [Coef p R] [NormedCommRing S] [Algebra (Unr p) S] [Coef p S]
  {ρ : ContinuousWeilRep K R n} {x : Coh ρ} {f : R →+* S}

theorem pos_add (j : ℤ) : pos ρ (s + j) t = pos ρ s (t ^^ j.bodd) :=
  (Equiv.addLeft j).iInf_congr fun k => iInf_congr_Prop (by cases t <;> cases h : j.bodd <;> simp [h]) fun _ => by simp [add_assoc]

theorem Cut.eq_zero (h : Cut ρ s) {Φ : weil K} (hΦ : IsFrob Φ) (k : ∀ j ∈ Set.Ico 0 (deg Φ.1), x ∈ inertiaTrivialClasses (about (s + j)) ρ) : x = 0 :=
  BlockSummands.eq_zero h fun j => (exists_rep hΦ j).elim fun _ hw => inertiaTrivialClasses_le (fits_ann rfl) (k _ hw)
theorem Cut.exists_pieces (h : Cut ρ s) {Φ : weil K} (hΦ : IsFrob Φ) (c : ∀ j : ℤ, InertiaCocycles (about (s + j)) ρ) :
    ∃ z ∈ Z1 ρ, ∀ j ∈ Set.Ico 0 (deg Φ.1), inertiaRestrict₂ _ z - (c j).1 ∈ LinearMap.range (inertiaCoboundary₃ _ ρ) := BlockSummands.exists_pieces h hΦ c

theorem Cut.isCompl (h : Cut ρ s) : IsCompl (pos ρ s true) (pos ρ s false) := by
  refine ⟨Submodule.disjoint_def.2 fun x a b => BlockSummands.eq_zero h fun j => j.bodd.dichotomy.elim (mem_pos.1 b j) (mem_pos.1 a j),
    codisjoint_iff_le_sup.2 fun y _ => ?_⟩
  have one : IsPeriod 1 ρ ρ := fun w i k => by simp [Matrix.one_apply]
  obtain ⟨x, hx⟩ := exists_lift h one (· = false) (fun _ _ c hc => ⟨c, hc, by simp⟩) y
  rw [show one.mul x = x by obtain ⟨z, hz, rfl⟩ := x.exists_cls; simp [one.mul_cls hz]] at hx
  exact sub_sub_cancel x y ▸ Submodule.sub_mem_sup (mem_pos.2 fun j e => (hx j).2 (by simp [e])) (mem_pos.2 fun j => (hx j).1)

theorem Over.map_pos {ρ' : ContinuousWeilRep K S n} (h : Over f ρ ρ') {M e : ℝ} (b : ∀ x, ‖f x‖ ≤ M * ‖x‖ ^ (p : ℝ) ^ e) (hx : x ∈ pos ρ s t) :
    h.map x ∈ pos ρ' (s + e) t := mem_pos.2 fun j hj => by
  obtain ⟨z, hz, rfl⟩ := x.exists_cls
  obtain ⟨y, hy⟩ := (cls_mem_dies_iff_exists_primitive hz).1 (mem_pos.1 hx j hj)
  obtain ⟨F, cF, hF⟩ := Ann.exists_map (J := ann s j) (J' := ann (s + e) j) h.hom b
    fun r (_ : s + e + j - 1 / 2 ≤ r ∧ r ≤ s + e + j + 1 / 2) => by ivl
  rw [h.map_cls hz, cls_mem_dies_iff_exists_primitive (h.mem hz)]
  refine ⟨fun i => F (y i), funext₂ fun g i => ?_⟩
  have : F (twI _ ρ g y i) = twI _ ρ' g (fun i => F (y i)) i :=
    periodRestrict_denseRange.induction_on y (isClosed_eq (by fun_prop) (by fun_prop)) fun x => by
      rw [inertiaTwist_eq_op, op_periodRestrict]; simp only [periodRestrict_apply, hF]; simp [twI, annulusTwist_apply, tw_apply, h.eq]
  simpa [inertiaCoboundary_apply, this, inertiaRestrict_eq, periodRestrict_apply, hF] using congrArg F (congrFun₂ hy g i)
theorem IsPeriod.mul_pos {ρ' : ContinuousWeilRep K R m} {X} (h : IsPeriod X ρ ρ') (hx : x ∈ pos ρ s t) : h.mul x ∈ pos ρ' s t :=
  mem_pos.2 fun j e => period_mul_mem_dies h (mem_pos.1 hx j e)
theorem Conj.pull_pos {ρ' : ContinuousWeilRep K' R n} {w} (h : Conj w ρ ρ') (hx : x ∈ pos ρ s t) : h.pull x ∈ pos ρ' s (t ^^ (deg w).bodd) := mem_pos.2 fun j hj => by
  obtain ⟨z, hz, rfl⟩ := x.exists_cls
  obtain ⟨y, hy⟩ := (cls_mem_dies_iff_exists_primitive hz).1 (mem_pos.1 hx (j + deg w) (by simp [hj]))
  have f : ∀ r ∈ ann s j, r + deg w ∈ ann s (j + deg w) := fun r (_ : s + j - 1 / 2 ≤ r ∧ r ≤ s + j + 1 / 2) => by ivl
  rw [h.pull_cls hz, cls_mem_dies_iff_exists_primitive (h.mem hz)]
  refine ⟨fun i => Ann.mor w f (y i), funext₂ fun g i => ?_⟩
  obtain ⟨g', e⟩ : ∃ g' : inertia K, ofI g' = ⟨_, h.conj_mem (ofI g)⟩ := ⟨⟨_, mem_inertia.2 ⟨h.conj_mem (ofI g), by simp⟩⟩, rfl⟩
  have := congrArg (Ann.mor w f) (congrFun₂ hy g' i)
  simp only [inertiaCoboundary_apply, twI, inertiaRestrict_eq, e, annulusTwist_apply, Pi.sub_apply, h.eq] at this ⊢
  simpa [periodRestrict_apply, Ann.mor_mor, ← mul_assoc] using this

omit [HasQuad K] in
theorem BlockSummands.lift_of_surjective (hp : p ≠ 2) {ρ' : ContinuousWeilRep K R m} {X J} (h : IsPeriod X ρ ρ') (u : Function.Surjective (X.map (Per.res J)).mulVec)
    {c} (hc : c ∈ InertiaCocycles J ρ') : ∃ z ∈ InertiaCocycles J ρ, ∀ g, X.map (Per.res J) *ᵥ z g = c g := by
  obtain ⟨γ, G⟩ := HerrComplex.exists_gen K hp
  obtain ⟨b, hb⟩ := u.exists.1 (Tate.exists_eq_inertiaCoboundary J ρ' Tate.isClosed_inertia le_rfl hc)
  obtain ⟨d, hd, rfl⟩ : ∃ d ∈ HerrComplex.CyclotomicQuotientCocycles J ρ', d + inertiaCoboundary₃ J ρ' (X.map (Per.res J) *ᵥ b) = c :=
    ⟨_, ⟨sub_mem hc (inertiaCoboundary_mem_inertiaCocycles _), fun g e => sub_eq_zero.2 (hb g ⟨⟨g.2.2, e⟩, g.2⟩)⟩, sub_add_cancel _ _⟩
  obtain ⟨x, hx, e⟩ : ∃ x ∈ Tate.D J ρ, X.map (Per.res J) *ᵥ x = d γ := by
    open Tilt Tate Ann in
    obtain ⟨x, e⟩ := u (d γ)
    have : CompactSpace ↥(cycKer p ⊓ inertia K) := isCompact_iff_compactSpace.1 (isCompact_cycKer.inter_right Tate.isClosed_inertia)
    obtain ⟨μ⟩ := haar R J (inf_le_left (a := cycKer p) (b := inertia K)) one_lt_two
    have ct : Continuous fun g : ↥(cycKer p ⊓ inertia K) => twI J ρ ⟨g.1, g.2.2⟩ x := continuous_inertiaTwist ρ (by fun_prop) continuous_const
    refine ⟨_, fun g hg => μ.mean_act ct (twI J ρ g) (twI J ρ g).2 ⟨g.1, ⟨g.2.2, hg⟩, g.2⟩ (inertiaTwist_smul ρ g) fun v => inertiaTwist_mul ρ g ⟨v.1, v.2.2⟩ x,
      (μ.mean_linear ct (X.map (Per.res J)).mulVecLin (continuous_const.matrix_mulVec continuous_id) (map_smul _)).symm.trans
        ((congrArg μ.mean (funext fun g => ?_)).trans (μ.mean_const _))⟩
    rw [Matrix.mulVecLin_apply, period_mulVec_inertiaTwist h, e]; exact HerrComplex.CyclotomicQuotientCocycles.mem hd γ _ g.2.1.2
  obtain ⟨z, hz, rfl⟩ := G.exists_cocycle hx
  obtain rfl := G.ext (c := fun g => X.map (Per.res J) *ᵥ z g) ⟨continuous_const.matrix_mulVec hz.1.1,
    fun v w => by simp only [hz.1.2, Matrix.mulVec_add, period_mulVec_inertiaTwist h]⟩ hd.1 (fun g e => by simp [HerrComplex.CyclotomicQuotientCocycles.zero hz g e, HerrComplex.CyclotomicQuotientCocycles.zero hd g e]) e
  exact ⟨_, add_mem hz.1 (inertiaCoboundary_mem_inertiaCocycles b), fun g => by simp only [Pi.add_apply, Matrix.mulVec_add, period_mulVec_inertiaCoboundary h]⟩

theorem Cut.mul_surjective (hp : p ≠ 2) {ρ' : ContinuousWeilRep K R m} (h : Cut ρ s) (h' : Cut ρ' s) {Y : Matrix m n R}
    (a : IsPeriod (Y.map (algebraMap R _)) ρ ρ') (b : Function.Surjective Y.mulVec) : Function.Surjective a.mul := fun y => by
  obtain ⟨Y', e⟩ := Matrix.mulVec_surjective_iff_exists_right_inverse.1 b
  exact (exists_lift h a (fun _ => True) (fun j _ _ => BlockSummands.lift_of_surjective hp a (Matrix.mulVec_surjective_iff_exists_right_inverse.2
    ⟨Y'.map (algebraMap R _), by simpa [Function.comp_def] using congrArg (·.map (algebraMap R (Ann p R (ann s j)))) e⟩)) y).imp
    fun x k => sub_eq_zero.1 (BlockSummands.eq_zero h' fun j => (k j).1 trivial)
theorem Cut.mul_injective {k : Type} [Fintype k] [DecidableEq k] {ρ₁ : ContinuousWeilRep K R m} {ρ₂ : ContinuousWeilRep K R k} (h : Cut ρ₂ s)
    {X : Matrix n m R} {Y : Matrix k n R} (a : IsPeriod (X.map (algebraMap R _)) ρ₁ ρ) (b : IsPeriod (Y.map (algebraMap R _)) ρ ρ₂)
    (i : Function.Injective X.mulVec) (e : Function.Exact X.mulVec Y.mulVec) (s : Function.Surjective Y.mulVec) :
    Function.Injective a.mul := (injective_iff_map_eq_zero _).2 fun x hx => by
  obtain ⟨Y', hY⟩ := Matrix.mulVec_surjective_iff_exists_right_inverse.1 s
  have YX : Y * X = 0 := Matrix.ext_iff_mulVec.2 fun v => by simpa using e.apply_apply_eq_zero v
  obtain ⟨X', hX⟩ : ∃ X' : Matrix m n R, X * X' = 1 - Y' * Y := by
    have : Y * (1 - Y' * Y) = 0 := by simp [Matrix.mul_sub, ← Matrix.mul_assoc, hY]
    choose v hv using fun j => (e fun i => (1 - Y' * Y : Matrix n n R) i j).1 (funext fun i => congrFun₂ this i j)
    exact ⟨.of fun i j => v j i, Matrix.ext fun i j => congrFun (hv j) i⟩
  have XX : X' * X = 1 := Matrix.ext_iff_mulVec.2 fun v => i (by
    rw [Matrix.mulVec_mulVec, ← Matrix.mul_assoc, hX]; simp [Matrix.sub_mul, Matrix.mul_assoc, YX])
  obtain ⟨z, hz, rfl⟩ := x.exists_cls
  obtain ⟨u, hu⟩ := (cls_eq_zero (a.mem hz)).1 ((a.mul_cls hz).symm.trans hx)
  have : Y.map (algebraMap R _) *ᵥ u = 0 := cob_inj h (funext fun w => by
    rw [cob_apply, ← tw_mulVec b, ← Matrix.mulVec_sub, ← cob_apply, hu, Matrix.mulVec_mulVec, ← Matrix.map_mul, YX]; simp)
  obtain ⟨v, rfl⟩ : ∃ v, X.map (algebraMap R _) *ᵥ v = u := ⟨X'.map (algebraMap R _) *ᵥ u, by
    rw [Matrix.mulVec_mulVec, ← Matrix.map_mul, hX, Matrix.map_sub _ (map_sub _), Matrix.sub_mulVec, Matrix.map_mul, ← Matrix.mulVec_mulVec, this]; simp⟩
  refine (cls_eq_zero hz).2 ⟨v, funext fun w => ?_⟩
  have := congrArg (X'.map (algebraMap R (Per p R))).mulVec (congrFun hu w)
  simp only [cob_apply, ← tw_mulVec a, ← Matrix.mulVec_sub, Matrix.mulVec_mulVec, ← Matrix.map_mul, XX] at this
  simpa [cob_apply] using this

theorem Cut.cup {ρ' : ContinuousWeilRep K R m} (h : Cut ρ s) (h' : Cut ρ' s) (χ : ContinuousWeilRep K R Unit) {Q : Matrix n m R}
    (hQ : ∀ w, (ρ w)ᵀ * Q * ρ' w = χ w () () • Q) {c c'} (hc : c ∈ Z1 ρ) (hc' : c' ∈ Z1 ρ') (a : cls ρ c ∈ pos ρ s t)
    (a' : cls ρ' c' ∈ pos ρ' s !t) : ∃ b : weil K → Unit → Per p R, Continuous b ∧
      ∀ v w, (b v + tw χ v (b w) - b (v * w)) () = ∑ i, ∑ j, Q i j • (c v i * tw ρ' v (c' w) j) :=
  (BlockSummands.cup h h' χ hQ hc hc' a a').imp fun _ h => ⟨h.1, fun v w => congrFun (h.2 v w) ()⟩

theorem InertiaSubgroupWithElement.exists_split (hp : p ≠ 2) (U : InertiaSubgroupWithElement K) : ∃ c : ℕ, ∀ (R n : Type) [NormedCommRing R] [Algebra (Unr p) R] [Coef p R]
    [Fintype n] [DecidableEq n] (ρ : ContinuousWeilRep K R n) (T : R), U.Near c T ρ → ∀ M : Model ρ,
    (∃ Y : Matrix (Fin M.a) (Fin M.b) R, Y * M.d₀ = 1) ∧ ∃ X : Matrix (Fin M.b) (Fin M.c) R, M.d₁ * X = M.e := by
  refine (U.exists_cut hp).imp fun c cut R n _ _ _ _ _ ρ T h M => ⟨BlockSummands.exists_left_inv _ fun I hI v hv => ?_, M.top (.refl ρ) (.inr ⟨_, cut R n ρ T h 0⟩)⟩
  have := Coef.complete p (R := R)
  obtain ⟨_, ρ', o, k⟩ := near_quot h I hI.ne_top
  obtain ⟨e⟩ := M.h0 o
  exact congrArg Subtype.val (e.map_eq_zero_iff.1 (Subtype.ext (cob_inj (cut _ n ρ' _ k) ((e ⟨v, hv⟩).2.trans (cob ρ').map_zero.symm))))

theorem InertiaSubgroupWithElement.exists_split_model (hp : p ≠ 2) (U : InertiaSubgroupWithElement K) : ∃ c : ℕ, ∀ (R n : Type) [NormedCommRing R] [Algebra (Unr p) R] [Coef p R]
    [Fintype n] [DecidableEq n] (ρ : ContinuousWeilRep K R n) (T : R), U.Near c T ρ →
    ∃ (N : ℕ) (g : Fin N → Coh ρ) (e : Matrix (Fin N) (Fin N) R), e * e = e ∧
      ∀ (S : Type) [NormedCommRing S] [Algebra (Unr p) S] [Coef p S] (f : R →+* S) (ρ') (h : Over f ρ ρ'),
        Submodule.span S (Set.range (h.map ∘ g)) = ⊤ ∧ ∀ a : Fin N → S, ∑ i, a i • h.map (g i) = 0 ↔ e.map f *ᵥ a = 0 := by
  refine (U.exists_split hp).imp fun c sp R n _ _ _ _ _ ρ T h => ?_
  obtain ⟨M⟩ := nonempty_model hp ρ
  obtain ⟨⟨Y, hY⟩, X, hX⟩ := sp R n ρ T h M
  obtain ⟨P, Z, dP, Pd, hP⟩ : ∃ (P : Matrix (Fin M.b) (Fin M.b) R) (Z : Matrix (Fin M.a) (Fin M.b) R),
      M.d₁ * P = 0 ∧ P * M.d₀ = 0 ∧ P + M.d₀ * Z + X * M.d₁ = 1 :=
    ⟨1 - X * M.d₁ - M.d₀ * (Y * (1 - X * M.d₁)), Y * (1 - X * M.d₁), by simp [Matrix.mul_sub, ← Matrix.mul_assoc, hX, M.e_d, M.d_d],
      by simp [Matrix.sub_mul, Matrix.mul_assoc, hY, M.d_d], by abel⟩
  have PP : P * P * P = P * P := by
    have := congrArg (P * · * P) hP
    simpa [mul_add, add_mul, ← Matrix.mul_assoc P M.d₀, Pd, Matrix.mul_assoc P (X * M.d₁), Matrix.mul_assoc X, dP] using this
  let z {S : Type} [CommRing S] (f : R →+* S) : (Fin M.b → S) →ₗ[S] LinearMap.ker (M.d₁.map f).mulVecLin :=
    (P.map f).mulVecLin.codRestrict _ fun v => by simp [← Matrix.map_mul, dP]
  have hz {S : Type} [CommRing S] (f : R →+* S) (v) : (z f v).1 = P.map f *ᵥ v := rfl
  refine ⟨M.b, fun i => M.κ (.refl ρ) (z _ (Pi.single i 1)), P * P, by rw [← mul_assoc, PP, PP], fun S _ _ _ f ρ' o => ?_⟩
  have sum (a : Fin M.b → S) : ∑ i, a i • o.map (M.κ (.refl ρ) (z _ (Pi.single i 1))) = M.κ o (z f a) := by
    conv_rhs => rw [pi_eq_sum_univ' a]
    simp only [map_sum, map_smul]
    exact Finset.sum_congr rfl fun i _ => congrArg _ (M.map_κ _ o o rfl _ _ fun j => by rw [hz, hz]; simp)
  have fix (x : LinearMap.ker (M.d₁.map f).mulVecLin) : M.κ o x = M.κ o (z f x) := by
    rw [← sub_eq_zero, ← map_sub, M.κ_eq_zero]
    have := congrArg (·.map f *ᵥ x.1) hP
    simp only [Matrix.map_add _ (map_add f), Matrix.map_mul, Matrix.add_mulVec, ← Matrix.mulVec_mulVec, show M.d₁.map f *ᵥ x.1 = 0 from x.2] at this
    exact ⟨Z.map f *ᵥ x.1, by simpa [hz, eq_sub_iff_add_eq'] using this⟩
  refine ⟨eq_top_iff.2 fun x _ => ?_, fun a => ?_⟩
  · obtain ⟨x, rfl⟩ := M.surj o x
    exact (Submodule.mem_span_range_iff_exists_fun S).2 ⟨x.1, (sum _).trans (fix x).symm⟩
  rw [sum, Matrix.map_mul, ← Matrix.mulVec_mulVec]
  refine ⟨fun k => ?_, fun k => by rw [fix, show z f (z f a) = 0 from Subtype.ext k, map_zero]⟩
  obtain ⟨y, hy⟩ := (M.κ_eq_zero o _).1 k
  rw [← hz f a, ← hy, Matrix.mulVec_mulVec, ← Matrix.map_mul, Pd]; simp
end

variable [NormedCommRing R] [NormedAlgebra (PadicAlgCl p) R] [NormOneClass R] [IsUltrametricDist R] [CompleteSpace R]
  (F : Frame K) (hp : p ≠ 2) {δ δ' : Kˣ →ₜ* Rˣ}
include hp

theorem Frame.isUnit_ann {σ : Emb p K} {j : ℤ} (h : j.bodd = side σ) : IsUnit (Per.res (ann 0 j) (F.ell R σ)) :=
  F.isUnit_ell hp σ fun w (k : (0 + j - 1 / 2 : ℝ) ≤ _ ∧ _ ≤ (0 + j + 1 / 2 : ℝ)) => by
    obtain rfl : j = deg (F.pt σ * w.1) := by apply le_antisymm <;> rw [← Int.lt_add_one_iff] <;> rify <;> linarith
    rw [deg_mul, bodd_deg, side_eq (F.gal_pt σ)] at h; simp at h

theorem Frame.exp_mem_pos {σ : Emb p K} (h : Pos δ σ) : F.exp δ σ ∈ pos (ofChar δ) 0 (side σ) := mem_pos.2 fun j hj => by
  classical
  obtain ⟨k, -, w⟩ := h
  obtain ⟨u, c, pol, e⟩ := F.exists_isPolar hp w
  have hc := F.isPolar_mem hp pol
  obtain ⟨η, hη⟩ : ∃ η : Kˣ →ₜ* Rˣ, ∀ v, (η v : R) = δ v * algebraMap _ R (σ v ^ k)⁻¹ :=
    ⟨δ * (emb R σ ^ k)⁻¹, fun v => show δ v * (((emb R σ ^ k) v)⁻¹ : Rˣ).1 = _ by
      rw [ContinuousMonoidHom.pow_apply, ← map_pow, ← map_inv, emb_apply]; simp⟩
  have a : IsPeriod (.of fun _ _ => F.ell R σ ^ k) (ofChar δ) (ofChar η) := by
    simpa [Pi.single_apply] using F.isPeriod (k := Pi.single σ k) (δ' := δ) (δ := η) fun v => by rw [hη, mul_assoc, ← map_mul]; simp [Pi.single_apply]
  refine mem_dies_of_period_mul_mem a ((Matrix.isUnit_iff_isUnit_det _).2 (by simpa using (F.isUnit_ann (R := R) hp hj).pow k)) ?_
  rw [← one_smul R (F.exp δ σ), ← e, ← F.cls_isPolar hp w pol, a.mul_cls hc, (cls_eq_zero (a.mem hc)).2
    ⟨fun _ => u, funext₂ fun v _ => by simpa [cob_apply, tw_apply, hη, Matrix.mulVec, dotProduct] using (pol v).symm⟩]
  exact zero_mem _

theorem Frame.mul_bijOn {ρ ρ' : ContinuousWeilRep K R n} {X} (h : IsPeriod X ρ ρ') (c : Cut ρ 0) (c' : Cut ρ' 0) {N : ℕ}
    (d : X.det ∣ ∏ σ ∈ cmType K !t, F.ell R σ ^ N) : Set.BijOn h.mul (pos ρ 0 t) (pos ρ' 0 t) := by
  have u (j : ℤ) (e : j.bodd ≠ t) : IsUnit (X.map (Per.res (ann 0 j))) := by
    rw [Matrix.isUnit_iff_isUnit_det, ← AlgHom.mapMatrix_apply, ← AlgHom.map_det]
    refine isUnit_of_dvd_unit (map_dvd _ d) ?_
    simp only [map_prod, map_pow]
    exact IsUnit.prod_iff.2 fun σ k => (F.isUnit_ann hp ((Bool.eq_not.2 e).trans (Eq.symm (by simpa [cmType] using k)))).pow N
  refine ⟨fun _ => h.mul_pos, fun x hx y hy e => sub_eq_zero.1 (BlockSummands.eq_zero c fun j => ?_), fun y hy => ?_⟩
  · by_cases k : j.bodd = t
    exacts [mem_pos.1 (sub_mem hx hy) j k, mem_dies_of_period_mul_mem h (u j k) (by simp [e])]
  obtain ⟨x, hx⟩ := exists_lift c h (· ≠ t) (fun j e _ => lift_of_unit h (u j e)) y
  have m : x ∈ pos ρ 0 t := mem_pos.2 fun j e => (hx j).2 (not_not.2 e)
  exact ⟨x, m, sub_eq_zero.1 (BlockSummands.eq_zero c' fun j => (em _).elim (mem_pos.1 (sub_mem (h.mul_pos m) hy) j) (hx j).1)⟩

end ArtinSoluble.L.Blk
