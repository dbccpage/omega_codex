import Gln.ArtinConjecture.AllFields.EveryField.BlockStep.BasicTestDefs
import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.OpenFace.InductionInStages
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open scoped Classical
namespace ArtinAllFieldsProofs.StageKoszulMapReduction
open CategoryTheory _root_.ArtinAllFields.Cx ArtinAllFields.Cx.Lc ArtinAllFields.EF.Sh ArtinAllFields.EF.Sh.Face ArtinAllFields.EF.Sh.Face.InductionInStages₄ ArtinAllFields.EF.BlockStep₂
variable {p N M n : ℕ} [Fact p.Prime] {K : Type} [Field K] [NumberField K] {X : Side p K}

omit [Fact p.Prime] in
theorem tri_unique {B : Blk N M K} {b : GA K N} {g g' : GA K M} {t t' : Fin N → (Af K)ˣ} (h : B.IsTri X b g t) (h' : B.IsTri X b g' t') : t = t' := by
  funext i
  refine idele_ext fun v => Units.ext ?_
  by_cases m : B.Has v i
  · rw [val_evalUnits, val_evalUnits, h.one v i m, h'.one v i m]
  · have e := (h.tri v i i le_rfl (fun k => m k.1)).symm.trans (h'.tri v i i le_rfl (fun k => m k.1))
    rw [nat_diag, nat_diag, val_diag, val_diag, Matrix.diagonal_apply_eq, Matrix.diagonal_apply_eq, ← val_evalUnits, ← val_evalUnits] at e
    by_cases hv : v ∈ X.P
    · simp [hv] at e
      exact e
    · simp [hv] at e
      exact e

theorem tri_part {S : Set (Pl K)} {B : Blk N M K} {b : GA K N} {g : GA K M} {t : Fin N → (Af K)ˣ} (le : B.V ⊆ S) (h : B.IsTri X (part S b) g t) :
    (fun j => part S (t j)) = t := by
  have h2 := blk_part le h
  rw [part_part, Set.inter_self] at h2
  exact tri_unique h2 h

variable {R : Type} [CommRing R] [Algebra ℤ_[p] R]

theorem cuts_tor {S : Set (Pl K)} (fin : S.Finite) {B : Blk N M K} {δ : Fin N → (Af K)ˣ →* Rˣ} (ι : Fin n → Fin N) (le : B.V ⊆ S) (V : Rep.{0} R (GroupTimesTorus n M K)) :
    Cuts S (indSub (torRel X S δ B ι) V) fun b A => ∃ g t, B.IsTri X b g t ∧
      A = ((X.wt S δ t)⁻¹ * nu R X B g) • V.ρ (g, fun j => part S (t (ι j))) := by
  have mem {b g t} (i : B.IsTri X b g t) : (b, (g, fun j => part S (t (ι j))), ((X.wt S δ t)⁻¹ * nu R X B g).val) ∈ torRel X S δ B ι :=
    ⟨⟨_, blk_part le i, by rw [BorelIwasawa.wt_part]; rfl⟩, _, blk_part le i, rfl⟩
  refine ⟨⟨1, 1, blk_one, by simp [nu]; exact (map_one V.ρ).symm⟩, fun f h sm => ⟨?_, fun k => ⟨?_, sm, _, isCompact_cong (p := 1), fun a n => ?_⟩⟩⟩
  · rintro k b _ ⟨g, t, i, rfl⟩
    exact k.1 _ (mem i)
  · rintro ⟨b, ⟨g, tt⟩, r⟩ ⟨⟨t, i, e⟩, t', i', et⟩ a
    obtain rfl := tri_unique i' i
    have tp : (fun j => part S (t' (ι j))) = t' ∘ ι := funext fun j => congrFun (tri_part le i') (ι j)
    simp only at e et
    rw [e, et, ← tp, ← mul_part h]
    exact k _ _ ⟨_, t', i', rfl⟩ a
  obtain ⟨b, m, c⟩ := BorelIwasawa.iwasawa a
  obtain ⟨g, t, i⟩ := exists_isTri_of_mem_bor X (fin.subset le) m
  exact (n _ (mem i) c).elim

variable (X) in
def torRho (k : ℕ) {W : Type} [AddCommGroup W] [Module R W] (ρ : Representation R (GroupTimesTorus n M K) W) : Representation R (GroupTimesTorus n M K) W where
  toFun g := eps p .univ R (X.cls g.1) ^ k • ρ g
  map_one' := by simp
  map_mul' _ _ := by simp only [Prod.fst_mul, map_mul, mul_pow, smul_mul_smul_comm]

theorem torRho_apply (k : ℕ) {W : Type} [AddCommGroup W] [Module R W] (ρ : Representation R (GroupTimesTorus n M K) W) (g) :
    torRho X k ρ g = eps p .univ R (X.cls g.1) ^ k • ρ g := rfl

variable (X) in
abbrev torRep (k : ℕ) (V : Rep.{0} R (GroupTimesTorus n M K)) : Rep.{0} R (GroupTimesTorus n M K) := .of (torRho X k V.ρ)

theorem isStep_tor [NeZero n] {S : Set (Pl K)} {δ : Fin (n + 1) → (Af K)ˣ →* Rˣ} (c : IsChar p S δ) {B : Blk (n + 1) M K} {B' : Blk n M K}
    (hV : B.V = B'.V) (ho : ∀ v ∈ B.V, B.o v = B'.o v) (le : B.V ⊆ S) (V : Rep.{0} R (GroupTimesTorus n M K)) :
    IsStep X S (indSub (torRel X S δ B Fin.castSucc) V)
      (pair (indSub (torRel X S (fstChar p δ) B' id) (torRep X 1 V)) (X.principalSeriesAt V S (δ ∘ Fin.natAdd n))) := by
  have h₁ (v) (i : Fin n) : B.Has v (i.castAdd 1) ↔ B'.Has v i := by simp +contextual [Blk.Has, ← hV, ho]
  have h₂ (v) (i : Fin 1) : ¬ B.Has v (i.natAdd n) := fun ⟨m, _, (_ : n + i < _)⟩ => by have := ho v m; have := B'.le v; omega
  refine isStep_of c.lev c.nil (cuts_tor c.lev.finite Fin.castSucc le V) (cuts_tor c.lev.finite id (hV ▸ le) (torRep X 1 V)) cuts_flagged_isTri
    (fun b A ⟨g, t, i, _⟩ => (blk_iff.1 i).2.2.dec fun _ _ _ h => h₂ _ _ h.1) fun w m A => ?_
  have idx (v) (h : v ∈ B.V) (i) : B.idx v i = (B'.idx v i).castAdd 1 := by simp [Blk.idx, ho v h]
  have iff (g t t') : B.IsTri X (rad true w * ArtinAllFields.EF.Op.levi m) g (Fin.append t t') ↔ B'.IsTri X m.1 g t ∧ X.IsTri m.2 t' := by
    simp only [tri_iff, blk_iff, shape_append, h₁, h₂, ← hV, and_assoc, par_val]
    exact and_congr_right' (and_congr_left' (forall₂_congr fun v h => by simp [idx v h]))
  simp only [exists_append, iff]
  refine ⟨fun ⟨g, t, t', ⟨i, j⟩, e⟩ => ⟨_, _, ⟨g, t, i, rfl⟩, ⟨t', j, rfl⟩, e.trans ?_⟩,
    fun ⟨_, _, ⟨g, t, i, a⟩, ⟨t', j, b⟩, e⟩ => ⟨g, t, t', ⟨i, j⟩, e.trans ?_⟩⟩
  on_goal 2 => rw [a, b]
  all_goals
    have ap : (fun j : Fin n => part S (Fin.append t t' (Fin.castSucc j))) = fun j => part S (id t j) := funext fun j => by
      simp only [id]; exact congrArg _ (Fin.append_left t t' j)
    rw [ap, smul_mul_smul_comm, smul_smul, mul_one, torRho_apply, smul_smul]
    refine congrArg (fun x : Rˣ => x • V.ρ (g, fun j => part S (id t j))) (Additive.ofMul.injective ?_)
    simp only [wt_append c.lev, leviWeight_apply, blk_cls i, BorelIwasawa.cls_tri X j, nu_left hV ho (c.lev.finite.subset le) (hV ▸ i.at_ : part B.V g = g), map_mul, mul_pow,
      ofMul_mul, ofMul_inv, ofMul_div]
    abel

theorem twSub_tor {S : Set (Pl K)} (nil : IsNilpotent (p : R)) {N : ℕ} (δ : Fin N → (Af K)ˣ →* Rˣ) (B : Blk N M K) (ι : Fin n → Fin N) (k : ℕ)
    (V : Rep.{0} R (GroupTimesTorus n M K)) :
    twSub X S k (indSub (torRel X S δ B ι) V) = indSub (torRel X S (fun i => eps p .univ R ^ k * δ i) B ι) (torRep X k V) := by
  refine Submodule.ext fun f => mem_twSub.trans ?_
  have all (δ : Fin N → _ →* Rˣ) (P : _ → Prop) : (∀ b ∈ torRel X S δ B ι, P b) ↔
      ∀ b g t, B.IsTri X (part S b) g t → P (b, (g, t ∘ ι), ((X.wt S δ t)⁻¹ * nu R X B g).val) := by
    refine ⟨fun h b g t i => h _ ⟨⟨t, i, rfl⟩, t, i, rfl⟩, ?_⟩
    rintro h ⟨b, ⟨g, tt⟩, r⟩ ⟨⟨t, i, e⟩, t', i', et⟩
    obtain rfl := tri_unique i' i
    dsimp only at e et
    rw [e, et]; exact h b g t' i'
  refine and_congr ?_ (and_congr (smooth_tw nil).symm ?_)
  · rw [all, all]
    refine forall₅_congr fun b g t i a => ?_
    have : eps p S R (X.cls b) = eps p .univ R (X.cls g) * eps p S R (∏ i, t i) := by
      have : part S g = g := ga_ext fun v => (evalGL_part ..).trans <| ite_eq_left_iff.2 fun n => by
        by_cases m : v ∈ B.V
        · refine Units.ext (Matrix.ext fun x y => .trans ?_ (i.block v m x y))
          simp [ev_entry, n, Matrix.one_apply, (idx_mono v).injective.eq_iff]
        · rw [← i.at_, evalGL_part, if_neg m]
      rw [← this, cls_part, InductionInStages₄.eps_part, Set.univ_inter, ← map_mul, ← blk_cls i, cls_part, InductionInStages₄.eps_part, Set.inter_self]
    simp only [← Units.smul_def, torRho_apply, LinearMap.smul_apply, LinearMap.map_smul_of_tower, ← inv_smul_eq_iff, smul_smul]
    refine Eq.congr_left (congrArg (fun x : Rˣ => x • V.ρ (g, t ∘ ι) (f (a * b))) (Additive.ofMul.injective ?_))
    rw [wt_tw (k := k)]
    simp only [map_mul, this, mul_pow, ofMul_mul, ofMul_inv]; abel
  · simp only [all, smul_eq_zero_iff_eq]

theorem isStep_left_tor [NeZero n] {S : Set (Pl K)} {δ : Fin (n + 1) → (Af K)ˣ →* Rˣ} (c : IsChar p S δ) {B : Blk (n + 1) M K} {B' : Blk n M K}
    (hV : B.V = B'.V) (ho : ∀ v ∈ B.V, B.o v = B'.o v) (le : B.V ⊆ S) (V : Rep.{0} R (GroupTimesTorus n M K)) :
    IsStep X S (indSub (torRel X S δ B Fin.castSucc) V)
      (pair (twSub X S 1 (indSub (torRel X S (Fin.init δ) B' id) V)) (X.principalSeriesAt V S (δ ∘ Fin.natAdd n))) := by
  rw [twSub_tor c.nil]; exact isStep_tor c hV ho le V

end ArtinAllFieldsProofs.StageKoszulMapReduction
