import Gln.Functoriality.SmallRank.PadicGroups.WhittakerFunctionals.TwistedGeometricLemma
import Gln.Functoriality.SmallRank.PadicGroups.Exponents.GeneralLinear
import Gln.Functoriality.SmallRank.PadicGroups.WhittakerFunctionals.Statement
open NumberField IsDedekindDomain Matrix MeasureTheory Filter Topology
open scoped Pointwise
set_option linter.unusedSectionVars false
noncomputable section
namespace WhittakerFunctionals
open SymplecticTransfer SymplecticTransfer.GeometricLemmaDoubleCoset SymplecticTransfer.G2 SymplecticTransfer.G1 SymplecticTransfer.G4 AdelicSymplecticBasics
section
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
  [LocallyCompactSpace G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] {P V : Subgroup G}
theorem doubleCoset_eq_of_mem₂ {x w : G} (h : x ∈ (P : Set G) * {w} * (V : Set G)) :
    (P : Set G) * {x} * (V : Set G) = (P : Set G) * {w} * (V : Set G) := by
  obtain ⟨a, ha, b, hb, rfl⟩ := mem_Z.1 h
  ext g; simp only [mem_Z]
  constructor
  · rintro ⟨c, hc, d, hd, rfl⟩
    exact ⟨_, P.mul_mem hc ha, _, V.mul_mem hb hd, by group⟩
  · rintro ⟨c, hc, d, hd, rfl⟩
    exact ⟨_, P.mul_mem hc (P.inv_mem ha), _, V.mul_mem (V.inv_mem hb) hd, by group⟩
theorem self_mem_doubleCoset₂ (w : G) : w ∈ (P : Set G) * {w} * (V : Set G) := mem_Z.2 ⟨1, P.one_mem, 1, V.one_mem, by simp⟩
theorem Cells.congr {N} {w w' : Fin N → G} (c : Cells P V w)
    (h : ∀ j, w' j ∈ (P : Set G) * {w j} * (V : Set G)) : Cells P V w' := by
  refine ⟨fun i j e m => c.ne i j e ?_, fun g => by simpa only [doubleCoset_eq_of_mem₂ (h _)] using c.cov g,
    fun j => by simpa only [OO, doubleCoset_eq_of_mem₂ (h _)] using c.op j⟩
  rw [← doubleCoset_eq_of_mem₂ (h j), ← doubleCoset_eq_of_mem₂ m, doubleCoset_eq_of_mem₂ (h i)]; exact self_mem_doubleCoset₂ _
end
variable {F : Type} [Field F] [NumberField F] {n : ℕ} {v : Pl F}
def IsMonomialMatrix (w : GL (Fin n) (Fv F v)) (π : Equiv.Perm (Fin n)) (ε : Fin n → Fv F v) : Prop :=
  (∀ a, ε a ≠ 0) ∧ ∀ a b, w.val a b = if b = π a then ε a else 0
theorem IsMonomialMatrix.conj {w : GL (Fin n) (Fv F v)} {π ε} (h : IsMonomialMatrix w π ε) (g : GL (Fin n) (Fv F v)) (a b) :
    (w * g * w⁻¹).val a b = ε a * g.val (π a) (π b) * (ε b)⁻¹ := by
  have e : (w * g * w⁻¹).val * w.val = w.val * g.val := congrArg Units.val (inv_mul_cancel_right (w * g) w)
  have := congrFun (congrFun e a) (π b)
  simp only [mul_apply (M := (w * g * w⁻¹).val), mul_apply (M := w.val), h.2] at this
  rw [eq_mul_inv_iff_mul_eq₀ (h.1 b)]
  simpa using this
abbrev BlockParabolic₂ (𝔣 : Fam n v) : Subgroup (GL (Fin n) (Fv F v)) := (parabolicSp v (lm 𝔣)).comap siegelLeviHom₂
abbrev UpperUnipotentGroup (n : ℕ) (v : Pl F) : Subgroup (GL (Fin n) (Fv F v)) := unitriangularSubgroup (Fin n) (Fv F v)
variable {𝔣 : Fam n v}
theorem mem_blockParabolic_iff {p} : p ∈ BlockParabolic₂ 𝔣 ↔ ∀ a b, 𝔣.β.blk b < 𝔣.β.blk a → p.val a b = 0 :=
  ⟨fun h => (blockParabolic_of_siegelLevi_mem_parabolicSp h).1, fun h => let ⟨_, hl⟩ := Blocks.exists_hasLeviComponent h; siegelLevi_mem_parabolicSp_of_blockParabolic hl⟩
def mu0 (n : ℕ) : Fin n → ℤ := fun i => -(i : ℤ)
theorem strictAnti_regularWeight : StrictAnti (mu0 n) := fun a b h => by simpa [mu0] using h
theorem upperUnipotentGroup_eq_comap_siegelLevi : UpperUnipotentGroup n v = (localUnipotentRadicalSp v (mu0 n)).comap siegelLeviHom₂ := by
  ext u; exact ((isUnitriangular_iff_radical strictAnti_regularWeight).trans mem_unipotentRadicalGL.symm).trans siegelLevi_mem_unipotentRadical_iff_radGL.symm
theorem borel_dec {g : GL (Fin n) (Fv F v)} (h : mS g ∈ parabolicSp v (mu0 n)) : ∃ t, ∃ u ∈ UpperUnipotentGroup n v, g = dg t * u := by
  have h1 : ∀ a b, b < a → g.val a b = 0 := fun a b c => mem_parabolicSp.1 h (.inl a) (.inl b) (strictAnti_regularWeight c)
  have h2 : ∀ a, g.val a a ≠ 0 := by
    have := (Matrix.isUnits_det_units g).ne_zero
    rw [det_of_isUpperTriangular (M := g.val) fun a b c => h1 a b c, Finset.prod_ne_zero_iff] at this
    exact fun a => this a (Finset.mem_univ a)
  refine ⟨fun a => Units.mk0 _ (h2 a), (dg fun a => Units.mk0 _ (h2 a))⁻¹ * g, fun a b c => ?_, by simp⟩
  rw [← diagonalGL_inv₃, Units.val_mul, diagonalGL_val, diagonal_mul]
  rcases c.eq_or_lt with rfl | c
  · simp [h2]
  · simp [h1 a b c, one_apply_ne c.ne']
theorem cells_GL (bru : LeviBruhatDecomposition v n) (𝔣 : Fam n v) : ∃ (N : ℕ) (w : Fin N → GL (Fin n) (Fv F v)),
    Cells (BlockParabolic₂ 𝔣) (UpperUnipotentGroup n v) w ∧ ∀ j, ∃ π ε, IsMonomialMatrix (w j) π ε := by
  obtain ⟨N, w0, hw, hne, hcov, hop⟩ := bru (fun _ => 1) (lm 𝔣) (mu0 n)
  choose w ew using fun j => (mem_leviSp_one_iff_exists_mSH _).1 (w0 j).2
  have mw : ∀ j, ∃ π ε, IsMonomialMatrix (w j) π ε := fun j => by
    obtain ⟨π, ε, sp⟩ := SPerm.sp (hw j)
    rw [← ew] at sp
    have k : ∀ a, ∃ b, π (.inl a) = .inl b := fun a => by
      rcases e : π (.inl a) with b | b
      · exact ⟨b, rfl⟩
      · have := sp.2 (.inl a) (.inr b)
        rw [if_pos e.symm] at this
        exact (sp.ne _ this.symm).elim
    choose p hp using k
    have pi : Function.Injective p := fun a b e => Sum.inl_injective (π.injective (by rw [hp, hp, e]))
    refine ⟨Equiv.ofBijective p pi.bijective_of_finite, fun a => ε (.inl a), fun a => sp.ne _, fun a b => ?_⟩
    have := sp.2 (.inl a) (.inl b)
    rw [hp] at this
    simpa [siegelLevi_val] using this
  let e : GL (Fin n) (Fv F v) → leviSp v (n := n) (fun _ => 1) := fun x => ⟨siegelLeviHom₂ x, (mem_leviSp_one_iff_exists_mSH _).2 ⟨x, rfl⟩⟩
  have he : Continuous e := isClosedEmbedding_mSH.continuous.subtype_mk _
  have hZ : ∀ j x, x ∈ (BlockParabolic₂ 𝔣 : Set _) * {w j} * (UpperUnipotentGroup n v : Set (GL (Fin n) (Fv F v))) ↔
      e x ∈ (((parabolicSp v (lm 𝔣)).subgroupOf (leviSp v fun _ => 1) : Subgroup _) : Set (leviSp v fun _ => 1)) * {w0 j} *
        (((parabolicSp v (mu0 n)).subgroupOf (leviSp v fun _ => 1) : Subgroup _) : Set (leviSp v fun _ => 1)) := fun j x => by
    simp only [mem_doubleCoset_iff_exists_mul₂]
    constructor
    · rintro ⟨p, hp, q, hq, rfl⟩
      rw [upperUnipotentGroup_eq_comap_siegelLevi] at hq
      exact ⟨e p, hp, e q, uSp_le _ hq, Subtype.ext (by simp [e, ← ew, siegelLevi_mul])⟩
    · rintro ⟨p, hp, q, hq, h⟩
      obtain ⟨p', ep⟩ := (mem_leviSp_one_iff_exists_mSH _).1 p.2
      obtain ⟨q', eq⟩ := (mem_leviSp_one_iff_exists_mSH _).1 q.2
      obtain ⟨t, u, hu, rfl⟩ := borel_dec (g := q') (show siegelLeviHom₂ q' ∈ parabolicSp v _ from eq ▸ hq)
      obtain ⟨π, ε, m⟩ := mw j
      refine ⟨p' * (w j * dg t * (w j)⁻¹), mul_mem (show siegelLeviHom₂ p' ∈ parabolicSp v _ from ep ▸ hp)
        (mem_blockParabolic_iff.2 fun a b c => ?_), u, hu, ?_⟩
      · rw [m.conj, diagonalGL_val, diagonal_apply_ne _ (π.injective.ne (by rintro rfl; simp at c))]; simp
      · have : x = p' * w j * (dg t * u) :=
          isClosedEmbedding_mSH.injective (by simpa [e, ← ew, ← ep, ← eq, siegelLevi_mul] using congrArg Subtype.val h)
        rw [this]; group
  refine ⟨N, w, ⟨fun i j c h => hne i j c ?_, fun g => ?_, fun j => ?_⟩, mw⟩
  · have := (hZ j _).1 h
    rwa [show e (w i) = w0 i from Subtype.ext (ew i)] at this
  · obtain ⟨j, hj⟩ := hcov (e g); exact ⟨j, (hZ j g).2 hj⟩
  · convert (hop j).preimage he using 1
    ext x; simp only [OO, Set.mem_preimage, Set.mem_iUnion, hZ]
def key (β : Blocks n) (a : Fin n) : ℤ ×ₗ Fin n := toLex (-(β.blk a : ℤ), a)
def pi0 (β : Blocks n) : Equiv.Perm (Fin n) := (Tuple.sort (key β)).symm
theorem pi0_lt (β : Blocks n) (a b) : pi0 β a < pi0 β b ↔ β.blk b < β.blk a ∨ β.blk a = β.blk b ∧ a < b := by
  have : StrictMono (key β ∘ Tuple.sort (key β)) := (Tuple.monotone_sort _).strictMono_of_injective
    ((show Function.Injective (key β) from fun a b e => congrArg (fun x => (ofLex x).2) e).comp (Equiv.injective _))
  rw [← this.lt_iff_lt]
  simp [pi0, key, Prod.Lex.toLex_lt_toLex, Fin.ext_iff]
def blockPermutationMatrix₃ (β : Blocks n) (v : Pl F) : GL (Fin n) (Fv F v) :=
  ⟨(pi0 β).permMatrix _, (pi0 β)⁻¹.permMatrix _, by rw [← permMatrix_mul]; simp, by rw [← permMatrix_mul]; simp⟩
theorem MW_wQ_pi0 (β : Blocks n) : IsMonomialMatrix (blockPermutationMatrix₃ β v) (pi0 β) fun _ => 1 := ⟨fun _ => one_ne_zero, fun a b => by
  simp [blockPermutationMatrix₃, Equiv.Perm.permMatrix, PEquiv.toMatrix_apply, eq_comm]⟩
theorem wQ_conj_val_eq_pi0 (β : Blocks n) (g : GL (Fin n) (Fv F v)) (a b) :
    (blockPermutationMatrix₃ β v * g * (blockPermutationMatrix₃ β v)⁻¹).val a b = g.val (pi0 β a) (pi0 β b) := by simp [(MW_wQ_pi0 β).conj]
def tv {i j : Fin n} (h : i ≠ j) (c : Fv F v) : GL (Fin n) (Fv F v) :=
  ⟨transvection i j c, transvection i j (-c), by rw [transvection_mul_transvection_same _ _ h]; simp,
    by rw [transvection_mul_transvection_same _ _ h]; simp⟩
theorem transvectionGL_val_apply {i j : Fin n} (h : i ≠ j) (c : Fv F v) (a b) :
    (tv h c).val a b = (1 : Matrix _ _ (Fv F v)) a b + if i = a ∧ j = b then c else 0 := by
  simp [tv, transvection, single_apply]
theorem good_or_bad {w : GL (Fin n) (Fv F v)} {π ε} (h : IsMonomialMatrix w π ε) (c : Fv F v) : w * (blockPermutationMatrix₃ 𝔣.β v)⁻¹ ∈ BlockParabolic₂ 𝔣 ∨
    ∃ r ∈ UpperUnipotentGroup n v, 𝔣.β.HasLeviComponent (fun _ => 1) (w * r * w⁻¹) ∧ supA r.val = c := by
  by_cases H : ∃ i j, i ⋖ j ∧ 𝔣.β.blk (π.symm i) < 𝔣.β.blk (π.symm j)
  · obtain ⟨i, j, hc, hb⟩ := H
    refine .inr ⟨tv hc.ne c, fun a b e => ?_, Blocks.hasLeviComponent_one_iff.2 (mem_unipotentRadicalGL.2 fun a b e => ?_), ?_⟩
    · rw [transvectionGL_val_apply, if_neg, add_zero]; rintro ⟨rfl, rfl⟩; exact hc.lt.not_ge e
    · rw [h.conj, transvectionGL_val_apply, if_neg, add_zero]
      · by_cases e : a = b
        · subst e; simp [h.1]
        · simp [one_apply_ne e, one_apply_ne (π.injective.ne e)]
      · rintro ⟨rfl, rfl⟩
        simp only [Equiv.symm_apply_apply, neg_le_neg_iff, Nat.cast_le, Fin.val_fin_le] at hb e
        exact hb.not_ge e
    · unfold supA
      rw [Finset.sum_eq_single i, Finset.sum_eq_single j]
      · simp [hc, transvectionGL_val_apply, one_apply_ne hc.ne]
      · intro b _ e; split_ifs with k
        · simp [transvectionGL_val_apply, one_apply_ne k.ne, e.symm]
        · rfl
      · simp
      · intro a _ e
        refine Finset.sum_eq_zero fun b _ => ?_
        split_ifs with k
        · simp [transvectionGL_val_apply, one_apply_ne k.ne, e.symm]
        · rfl
      · simp
  · push Not at H
    have a1 : Antitone (𝔣.β.blk ∘ π.symm) := (antitone_iff_forall_covBy _).2 fun _ _ k => H _ _ k
    have a2 : Antitone (𝔣.β.blk ∘ (pi0 𝔣.β).symm) := antitone_iff_forall_lt.2 fun a b k => by
      have := (pi0_lt 𝔣.β ((pi0 𝔣.β).symm a) ((pi0 𝔣.β).symm b)).1 (by simpa using k)
      exact this.elim le_of_lt fun x => x.1.ge
    have e := Tuple.unique_antitone a1 a2
    refine .inl (mem_blockParabolic_iff.2 fun a b k => ?_)
    have e1 : (w * (blockPermutationMatrix₃ 𝔣.β v)⁻¹).val * (blockPermutationMatrix₃ 𝔣.β v).val = w.val := congrArg Units.val (inv_mul_cancel_right w _)
    have := congrFun (congrFun e1 a) (pi0 𝔣.β b)
    simp only [mul_apply (M := (w * (blockPermutationMatrix₃ 𝔣.β v)⁻¹).val), (MW_wQ_pi0 _).2, h.2] at this
    rw [if_neg fun x => k.ne (by have := congrFun e (π a); nth_rw 2 [← x] at this; simpa using this.symm)] at this
    simpa using this
end WhittakerFunctionals
