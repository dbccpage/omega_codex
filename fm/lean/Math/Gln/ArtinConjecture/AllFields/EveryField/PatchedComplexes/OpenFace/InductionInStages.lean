import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.FaceDefs
import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.OpenFace.TwistedFunctionSpaces
noncomputable section
open scoped Classical
open Matrix Function Topology Filter
set_option linter.unusedSectionVars false
namespace ArtinAllFields.EF.Sh.Face
open Ch _root_.ArtinAllFields.Cx Lc
variable {p N M n n' : ℕ} [Fact p.Prime] {K R W : Type} [Field K] [NumberField K] [CommRing R] [Algebra ℤ_[p] R] [AddCommGroup W] [Module R W]
  {X : Side p K} {S : Set (Pl K)} {δ : Fin (n + n') → (Af K)ˣ →* Rˣ}

namespace InductionInStages₄
variable {w : Fin n × Fin n' → Af K} {m : LeviGroup n n' (Af K)} {t : Fin n → (Af K)ˣ} {t' : Fin n' → (Af K)ˣ}

theorem levi_val : (levi m).val = (fromBlocks m.1.val 0 0 m.2.val).submatrix finSumFinEquiv.symm finSumFinEquiv.symm := rfl

theorem par_val : (rad true w * levi m).val = (fromBlocks m.1.val (mat w * m.2.val) 0 m.2.val).submatrix finSumFinEquiv.symm finSumFinEquiv.symm :=
  (EF.Op.tri_mul 1 (m.1.val, m.2.val) (mat w) 0).trans (by simp; rfl)

theorem levi_leviPart : levi (pm S m) = part S (levi m) := by
  refine Units.ext (Matrix.ext fun i j => ?_)
  induction i using Fin.addCases <;> induction j using Fin.addCases <;> simp [levi_val, pm, val_part, one_apply] <;>
    exact fun e => absurd e (by simp [Fin.ext_iff]; omega)

theorem levi_cont : Continuous (levi : LeviGroup n n' (Af K) → _) := continuous_of_val <| by simp only [levi_val]; fun_prop

variable (X) in
def Shape (H : Pl K → Fin N → Prop) (b : GA K N) (t : Fin N → (Af K)ˣ) : Prop :=
  ∀ v, (∀ i, H v i → ev v (t i).val = 1) ∧ ∀ i j, j ≤ i → ¬ (H v i ∧ H v j) → ev v (b.val i j) = ev v ((X.nat (Cx.diag t)).val i j)

theorem tri_iff {b : GA K N} {t} : X.IsTri b t ↔ Shape X (fun _ _ => False) b t :=
  ⟨fun h _ => ⟨nofun, fun i j l _ => by rw [h i j l]⟩, fun h i j l => ArtinSoluble.Z.K.Ad.ev_ext fun v => (h v).2 i j l (·.1)⟩

theorem blk_iff {B : Sh.Blk N M K} {b g t} : B.IsTri X b g t ↔ part B.V g = g ∧
    (∀ v ∈ B.V, ∀ i j, ev v (b.val (B.idx v i) (B.idx v j)) = ev v (g.val i j)) ∧ Shape X (fun v i => B.Has v i) b t :=
  ⟨fun h => ⟨h.1, h.2, fun v => ⟨h.3 v, h.4 v⟩⟩, fun ⟨a, b, c⟩ => ⟨a, b, fun v => (c v).1, fun v => (c v).2⟩⟩

theorem shape_append {H} : Shape X H (rad true w * levi m) (Fin.append t t') ↔
    Shape X (fun v i => H v (i.castAdd n')) m.1 t ∧ Shape X (fun v i => H v (i.natAdd n)) m.2 t' := by
  have lt (i : Fin n) (j : Fin n') : i.castAdd n' < j.natAdd n := by simp [Fin.lt_def]; omega
  simp only [Shape, ← forall_and (α := Pl K)]
  refine forall_congr' fun v => ?_
  rw [and_and_and_comm, par_val]
  simp [Fin.forall_fin_add, nat_diag, val_diag, diagonal_apply, fun i j => (lt i j).ne', fun i j => (lt i j).not_ge,
    (Fin.strictMono_castAdd n').le_iff_le]

theorem Shape.dec {H} {b : GA K (n + n')} {t} (h : Shape X H b t) (k : ∀ v i j, ¬ (H v (.natAdd n i) ∧ H v (.castAdd n' j))) :
    ∃ w m, b = rad true w * levi m := by
  obtain ⟨A, B, C, D, e⟩ : ∃ A B C D, b.val = (fromBlocks A B C D).submatrix finSumFinEquiv.symm finSumFinEquiv.symm :=
    ⟨_, _, _, _, by rw [fromBlocks_toBlocks (b.val.submatrix finSumFinEquiv finSumFinEquiv)]; simp⟩
  obtain rfl : C = 0 := Matrix.ext fun i j => ArtinSoluble.Z.K.Ad.ev_ext fun v => by
    have lt : j.castAdd n' < i.natAdd n := by simp [Fin.lt_def]; omega
    simpa [e, nat_diag, val_diag, lt.ne'] using (h v).2 _ _ lt.le (k v i j)
  obtain ⟨⟨A, rfl⟩, D, rfl⟩ := isUnit_fromBlocks_zero₂₁.1 ((isUnit_submatrix_equiv _ _).1 (e ▸ b.isUnit))
  exact ⟨mat.symm (B * D⁻¹.val), (A, D), Units.ext (by rw [par_val, e, mat.apply_symm_apply, Matrix.mul_assoc, D.inv_mul, Matrix.mul_one])⟩

theorem exists_append {Y : Type} {P : (Fin (n + n') → Y) → Prop} : (∃ t, P t) ↔ ∃ t t', P (Fin.append t t') :=
  (Fin.appendEquiv n n').surjective.exists.trans Prod.exists

variable (X) in
theorem side_le (lev : IsLev p S) : X.P ⊆ S := by obtain ⟨_, _, -, -, e⟩ := X.quad; rw [e]; exact fun _ h => lev.wild h.1

theorem wt_append (lev : IsLev p S) : X.wt S δ (Fin.append t t') =
    eps p X.P R (∏ i, t i) ^ n' * X.wt S (fstChar p δ) t * (X.wt S (δ ∘ Fin.natAdd n) t' / eps p X.P R (∏ i, t' i) ^ n) := by
  have e (x) : eps p .univ R x = eps p X.P R x * eps p X.Pᶜ R x := by simp only [eps, MonoidHom.comp_apply, ← map_mul, part_mul_compl, part_univ]
  rw [BorelIwasawa.wt_apply, BorelIwasawa.wt_apply, BorelIwasawa.wt_apply, Fin.prod_univ_add, map_prod, map_prod, ← Finset.prod_pow, ← Finset.prod_pow,
    ← Finset.prod_mul_distrib, ← Finset.prod_div_distrib]
  refine congrArg₂ _ ?_ ?_ <;> refine Finset.prod_congr rfl fun i _ => Additive.ofMul.injective ?_
  on_goal 1 => rw [show (i.castAdd n').rev.1 = i.rev.1 + n' by simp; omega]
  on_goal 2 => rw [show (i.natAdd n).rev.1 = i.rev.1 by simp; omega]
  all_goals
    simp only [Fin.append_left, Fin.append_right, Fin.val_castAdd, Fin.val_natAdd, fstChar, Function.comp_apply, MonoidHom.mul_apply,
      MonoidHom.pow_apply, e, eps_part X.P, Set.inter_eq_left.2 (side_le X lev), ofMul_mul, ofMul_inv, ofMul_div, ofMul_pow]
    module

variable (R X) in
def cw : LeviGroup n n' (Af K) →* Rˣ := (eps p X.P R).comp (X.cls.comp (.snd _ _) ^ n / X.cls.comp (.fst _ _) ^ n')
theorem leviWeight_apply : cw R X m = eps p X.P R (X.cls m.2) ^ n / eps p X.P R (X.cls m.1) ^ n' := by simp [cw]

theorem isStep_of [NeZero n] [NeZero n'] (lev : IsLev p S) (nil : IsNilpotent (p : R)) {π : Submodule R (GA K (n + n') → W)}
    {π₁ : Submodule R (GA K n → W)} {π₂ : Submodule R (GA K n' → W)} {T T₁ T₂} (c : Cuts S π T) (c₁ : Cuts S π₁ T₁) (c₂ : Cuts S π₂ T₂)
    (dec : ∀ b A, T b A → ∃ w m, b = rad true w * levi m)
    (iff : ∀ w m A, T (rad true w * levi m) A ↔ ∃ A₁ A₂, T₁ m.1 A₁ ∧ T₂ m.2 A₂ ∧ A = cw R X m • (A₁ * A₂)) : IsStep X S π (pair π₁ π₂) := by
  suffices ∀ f : GA K (n + n') → W, (∀ a, f (part S a) = f a) → (∀ᶠ x in 𝓝 1, ∀ a, f (x * a) = f a) → (f ∈ π ↔ f ∈ ind X S (pair π₁ π₂)) by
    refine ⟨lev, nil, NeZero.ne _, NeZero.ne _, Submodule.ext fun f => and_congr_left fun h => forall_congr' fun x =>
      this _ (by simp [part_part]) ?_⟩
    have t : Tendsto (x * part S · * x⁻¹) (𝓝 1) (𝓝 1) := ((continuous_const.mul (continuous_part S)).mul continuous_const).tendsto' _ _ (by simp)
    exact (t.eventually h.2.1).mono fun y e a => by simpa [mul_assoc] using e (x * part S a)
  intro f h sm
  let g (a) (m : LeviGroup n n' (Af K)) := cw R X m • f (a * levi m)
  have gp (a m) : g a (pm S m) = g a m := by
    simp only [g, levi_leviPart, mul_part h]
    simp [leviWeight_apply, pm, cls_part, eps_part, Set.inter_eq_left.2 (side_le X lev)]
  have gs (a) : ∀ᶠ x in 𝓝 1, ∀ m, g a (x * m) = g a m := by
    have t : Tendsto (fun x : LeviGroup n n' (Af K) => a * levi x * a⁻¹) (𝓝 1) (𝓝 1) :=
      ((continuous_const.mul levi_cont).mul continuous_const).tendsto' _ _ (by simp)
    have l : IsLocallyConstant (cw R X (n := n) (n' := n')) := (eps_smooth X.P nil).comp_continuous
      ((((continuous_cls X).comp continuous_snd).pow n).div' (((continuous_cls X).comp continuous_fst).pow n'))
    filter_upwards [t.eventually sm, l.eventually_eq 1] with x e e' m
    simpa [g, e', mul_assoc] using e (a * levi m)
  have m₁ (a y) := c₁.mem (fun x => g a (x, y)) (fun x => by rw [← gp, ← gp a (x, y)]; simp [pm, part_part]) <|
    ((Continuous.prodMk_left (1 : GA K n')).tendsto 1 |>.eventually (gs a)).mono fun _ e x => by simpa using e (x, y)
  have m₂ (a x) := c₂.mem (fun y => g a (x, y)) (fun y => by rw [← gp, ← gp a (x, y)]; simp [pm, part_part]) <|
    ((Continuous.prodMk_right (1 : GA K n)).tendsto 1 |>.eventually (gs a)).mono fun _ e y => by simpa using e (x, y)
  have : f ∈ ind X S (pair π₁ π₂) ↔ ∀ a, (∀ w, f (a * rad true w) = f a) ∧ (∀ y, (fun x => g a (x, y)) ∈ π₁) ∧ ∀ x, (fun y => g a (x, y)) ∈ π₂ :=
    forall_congr' fun a => by simp only [mul_part h]; rfl
  simp only [this, m₁, m₂, c.mem f h sm]
  refine ⟨fun k a => ?_, fun k b A i a => ?_⟩
  · have key (m x : LeviGroup n n' (Af K)) {A₁ A₂} (i : T₁ m.1 A₁) (j : T₂ m.2 A₂) : A₁ (A₂ (g a (x * m))) = g a x := by
      have := k _ _ ((iff 0 m _).2 ⟨_, _, i, j, rfl⟩) (a * levi x)
      rw [show rad true (0 : Fin n × Fin n' → Af K) = 1 from Units.ext (radMat_zero _), one_mul] at this
      simp only [g, ← this]; simp [mul_assoc, mul_smul]
    exact ⟨fun w => by simpa using k _ _ ((iff w 1 _).2 ⟨_, _, c₁.one, c₂.one, rfl⟩) a,
      fun y b A i x => by simpa using key (b, 1) (x, y) i c₂.one, fun x b A i y => by simpa using key (1, b) (x, y) c₁.one i⟩
  obtain ⟨w, m, rfl⟩ := dec b A i
  obtain ⟨A₁, A₂, l, j, rfl⟩ := (iff ..).1 i
  have := (k (a * rad true w)).2.1 1 _ _ l 1
  rw [← (k _).2.2 (1 * m.1) _ _ j 1] at this
  simpa [g, Prod.mk_one_one, (k a).1, mul_assoc] using this

end InductionInStages₄
open InductionInStages₄
variable {B : Sh.Blk (n + n') M K} (c : IsChar p S δ)
include c

theorem isChar_factors (tc : NumberField.IsTotallyComplex K := by totally_complex) : IsChar p S (fstChar p δ) ∧ IsChar p S (δ ∘ Fin.natAdd n) :=
  ⟨⟨c.lev, c.nil, fun _ => (((eps_smooth .univ c.nil tc).comp_continuous (continuous_part S)).comp (· ^ n')).mul (c.smooth _)⟩,
    c.lev, c.nil, fun _ => c.smooth _⟩

variable [NeZero n] [NeZero n']

theorem isStep_flagged_pair : IsStep X S (X.principalSeriesAt W S δ) (pair (X.principalSeriesAt W S (fstChar p δ)) (X.principalSeriesAt W S (δ ∘ Fin.natAdd n))) := by
  refine isStep_of c.lev c.nil cuts_flagged_isTri cuts_flagged_isTri cuts_flagged_isTri (fun b A ⟨t, i, _⟩ => (tri_iff.1 i).dec (by simp)) fun w m A => ?_
  have iff (t t') : X.IsTri (rad true w * levi m) (Fin.append t t') ↔ X.IsTri m.1 t ∧ X.IsTri m.2 t' := by simp only [tri_iff, shape_append]
  simp only [exists_append, iff]
  refine ⟨fun ⟨t, t', ⟨i, j⟩, e⟩ => ⟨_, _, ⟨t, i, rfl⟩, ⟨t', j, rfl⟩, e.trans ?_⟩, fun ⟨_, _, ⟨t, i, a⟩, ⟨t', j, b⟩, e⟩ => ⟨t, t', ⟨i, j⟩, e.trans ?_⟩⟩
  on_goal 2 => rw [a, b]
  all_goals
    rw [smul_mul_smul_comm, smul_smul, mul_one]
    refine congrArg (fun x : Rˣ => x • (1 : Module.End R W)) (Additive.ofMul.injective ?_)
    simp only [wt_append c.lev, leviWeight_apply, BorelIwasawa.cls_tri X i, BorelIwasawa.cls_tri X j, ofMul_mul, ofMul_inv, ofMul_div]; abel

theorem isStep_fstRep {B' : Sh.Blk n M K} (hV : B.V = B'.V) (ho : ∀ v ∈ B.V, B.o v = B'.o v) (le : B.V ⊆ S) (V : Rep.{0} R (GA K M)) :
    IsStep X S (indSub (parRel X S δ B) V) (pair (indSub (parRel X S (fstChar p δ) B') (fstRep X n' V)) (X.principalSeriesAt V S (δ ∘ Fin.natAdd n))) := by
  have h₁ (v) (i : Fin n) : B.Has v (i.castAdd n') ↔ B'.Has v i := by simp +contextual [Blk.Has, ← hV, ho]
  have h₂ (v) (i : Fin n') : ¬ B.Has v (i.natAdd n) := fun ⟨m, _, (_ : n + i < _)⟩ => by have := ho v m; have := B'.le v; omega
  refine isStep_of c.lev c.nil (cuts_par c.lev.finite le V) (cuts_par c.lev.finite (hV ▸ le) (fstRep X n' V)) cuts_flagged_isTri
    (fun b A ⟨g, t, i, _⟩ => (blk_iff.1 i).2.2.dec fun _ _ _ h => h₂ _ _ h.1) fun w m A => ?_
  have idx (v) (h : v ∈ B.V) (i) : B.idx v i = (B'.idx v i).castAdd n' := by simp [Blk.idx, ho v h]
  have iff (g t t') : B.IsTri X (rad true w * levi m) g (Fin.append t t') ↔ B'.IsTri X m.1 g t ∧ X.IsTri m.2 t' := by
    simp only [tri_iff, blk_iff, shape_append, h₁, h₂, ← hV, and_assoc, par_val]
    exact and_congr_right' (and_congr_left' (forall₂_congr fun v h => by simp [idx v h]))
  simp only [exists_append, iff]
  refine ⟨fun ⟨g, t, t', ⟨i, j⟩, e⟩ => ⟨_, _, ⟨g, t, i, rfl⟩, ⟨t', j, rfl⟩, e.trans ?_⟩,
    fun ⟨_, _, ⟨g, t, i, a⟩, ⟨t', j, b⟩, e⟩ => ⟨g, t, t', ⟨i, j⟩, e.trans ?_⟩⟩
  on_goal 2 => rw [a, b]
  all_goals
    rw [smul_mul_smul_comm, smul_smul, mul_one, fstRho_apply, smul_smul]
    refine congrArg (fun x : Rˣ => x • V.ρ g) (Additive.ofMul.injective ?_)
    simp only [wt_append c.lev, leviWeight_apply, blk_cls i, BorelIwasawa.cls_tri X j, nu_left hV ho (c.lev.finite.subset le) (hV ▸ i.at_ : part B.V g = g), map_mul, mul_pow,
      ofMul_mul, ofMul_inv, ofMul_div]
    abel

theorem isStep_left {B' : Sh.Blk n M K} (hV : B.V = B'.V) (ho : ∀ v ∈ B.V, B.o v = B'.o v) (le : B.V ⊆ S) (V : Rep.{0} R (GA K M)) :
    IsStep X S (indSub (parRel X S δ B) V) (pair (twSub X S n' (indSub (parRel X S (δ ∘ Fin.castAdd n') B') V)) (X.principalSeriesAt V S (δ ∘ Fin.natAdd n))) := by
  rw [twSub_par _ c.nil]; exact isStep_fstRep c hV ho le V

theorem isStep_right {B' : Sh.Blk n' M K} (hV : B.V = B'.V) (ho : ∀ v ∈ B.V, B.o v = n + B'.o v) (le : B.V ⊆ S) (V : Rep.{0} R (GA K M)) :
    IsStep X S (indSub (parRel X S δ B) V) (pair (X.principalSeriesAt V S (fstChar p δ)) (indSub (parRel X S (δ ∘ Fin.natAdd n) B') V)) := by
  have h₁ (v) (i : Fin n) : ¬ B.Has v (i.castAdd n') := fun ⟨m, (_ : _ ≤ i.1), _⟩ => by have := ho v m; omega
  have h₂ (v) (i : Fin n') : B.Has v (i.natAdd n) ↔ B'.Has v i := by simp +contextual [Blk.Has, ← hV, ho, add_assoc]
  refine isStep_of c.lev c.nil (cuts_par c.lev.finite le V) cuts_flagged_isTri (cuts_par c.lev.finite (hV ▸ le) V)
    (fun b A ⟨g, t, i, _⟩ => (blk_iff.1 i).2.2.dec fun _ _ _ h => h₁ _ _ h.2) fun w m A => ?_
  have idx (v) (h : v ∈ B.V) (i) : B.idx v i = (B'.idx v i).natAdd n := by simp [Blk.idx, ho v h, add_assoc]
  have iff (g t t') : B.IsTri X (rad true w * levi m) g (Fin.append t t') ↔ B'.IsTri X m.2 g t' ∧ X.IsTri m.1 t := by
    simp only [tri_iff, blk_iff, shape_append, h₁, h₂, ← hV, and_assoc, par_val]
    exact and_congr_right' (and_congr (forall₂_congr fun v h => by simp [idx v h]) and_comm)
  simp only [exists_append, iff]
  refine ⟨fun ⟨g, t, t', ⟨j, i⟩, e⟩ => ⟨_, _, ⟨t, i, rfl⟩, ⟨g, t', j, rfl⟩, e.trans ?_⟩,
    fun ⟨_, _, ⟨t, i, a⟩, ⟨g, t', j, b⟩, e⟩ => ⟨g, t, t', ⟨j, i⟩, e.trans ?_⟩⟩
  on_goal 2 => rw [a, b]
  all_goals
    rw [smul_mul_smul_comm, smul_smul, one_mul]
    refine congrArg (fun x : Rˣ => x • V.ρ g) (Additive.ofMul.injective ?_)
    simp only [wt_append c.lev, leviWeight_apply, blk_cls j, BorelIwasawa.cls_tri X i, nu_right hV ho (c.lev.finite.subset le) (hV ▸ j.at_ : part B.V g = g), map_mul, mul_pow,
      ofMul_mul, ofMul_inv, ofMul_div]
    abel

end ArtinAllFields.EF.Sh.Face
