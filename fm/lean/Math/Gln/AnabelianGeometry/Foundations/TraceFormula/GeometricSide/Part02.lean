import Gln.AnabelianGeometry.Foundations.Statements.BaseChange.NormAndCharacters
import Gln.AnabelianGeometry.Foundations.TraceFormula.OrbitalIntegrals.Part03
noncomputable section
open Classical Polynomial Matrix
namespace PadicSections.G.FunctionFieldLanglands.ConstantExtensionBaseChange
open OrbitSumCombinatorics
variable {ka K : Type} [Field ka] [Field K] [Algebra ka K] {k : ℕ}

def LocalCongruenceSubgroup (k : ℕ) (V : P ka K) (N : ℤ) : Subgroup (GL (Fin k) K) :=
  have h1 : Cong V N (1 : GL (Fin k) K) := ⟨one_mem _, fun t _ i j => by simp⟩
  { carrier := {g | Cong V N g}
    one_mem' := h1
    mul_mem' := fun ha hb => by simpa using cong_mul_inv ha (cong_mul_inv h1 hb)
    inv_mem' := fun ha => by simpa using cong_mul_inv h1 ha }

theorem cong_iff_mem_localCongruenceSubgroup {V : P ka K} {N} {g : GL (Fin k) K} : Cong V N g ↔ g ∈ LocalCongruenceSubgroup k V N := Iff.rfl

variable {X : Ce ka K}
theorem mem_jn_iff_kn {N'} {h : ExtendedMatrixFamily X k} : h ∈ LevelSubgroup₇ X k N' ↔ IsInPrincipalCongruenceLevel N' h := by
  have : {h : ExtendedMatrixFamily X k | IsInPrincipalCongruenceLevel N' h} = Subgroup.pi Set.univ fun V => LocalCongruenceSubgroup k V (N' V) := Set.ext fun h => ⟨fun a V _ => a V, fun a V => a V trivial⟩
  rw [LevelSubgroup₇, this, Subgroup.closure_eq, ← SetLike.mem_coe, ← this]; rfl

theorem exists_place_map_ov_iff_finite_fibers (h0 : E0) (hX : X.IsValidConstantExtension) : ∃ b : P X.kb X.L → P ka K, (∀ x V, liesOverPlace₄ X x V ↔ b V = x) ∧ ∀ x, {V | b V = x}.Finite := by
  obtain ⟨-, h1, -, -, -, h2, h3⟩ := h0 ka K X ℚ 1 hX le_rfl
  choose b hb hu using fun V => (h2 V).1
  have : ∀ x V, liesOverPlace₄ X x V ↔ b V = x := fun x V => ⟨fun h => (hu V x h).symm, fun h => h ▸ hb V⟩
  refine ⟨b, this, fun x => ?_⟩
  simp only [← this]
  exact Set.finite_of_ncard_ne_zero (by rw [(h3 x).1]; exact Nat.gcd_ne_zero_left (by omega))

theorem geometricSide_lemma_two : E0 → ClosureApproximationDescent → TwistedClassNorms → LevelQuotientProductEquiv := by
  intro h0 hB _ ka K _ _ _ X Om _ _ k hX hk N N' hN hP
  obtain ⟨b, hb, hf⟩ := exists_place_map_ov_iff_finite_fibers h0 hX
  choose c hc using fun u x => (hB ka K X ℚ k hX hk x (N x) (hN x)).2.1 u
  have key : ∀ u x (d : G X k), (c u x : G X k ⧸ Kb X x (N x)) = d ↔ ∀ V, liesOverPlace₄ X x V → Cong V (N x) (d⁻¹ * u V) := fun u x d => by
    rw [eq_comm, QuotientGroup.eq, mem_kb_iff_cong]
    refine forall₂_congr fun V hV => ?_
    rw [cong_iff_mem_localCongruenceSubgroup, cong_iff_mem_localCongruenceSubgroup, ← mul_mem_cancel_right (cong_iff_mem_localCongruenceSubgroup.1 (hc u x V hV))]
    simp [mul_assoc]
  have k2 : ∀ u v : ExtendedMatrixFamily X k, u⁻¹ * v ∈ LevelSubgroup₇ X k N' ↔ ∀ x, (c v x : G X k ⧸ Kb X x (N x)) = c u x := fun u v => by
    have : ∀ x V, liesOverPlace₄ X x V → (Cong V (N x) ((c u x)⁻¹ * v V) ↔ Cong V (N' V) ((u⁻¹ * v) V)) := fun x V hV => by
      rw [hP x V hV, cong_iff_mem_localCongruenceSubgroup, cong_iff_mem_localCongruenceSubgroup, ← mul_mem_cancel_left (inv_mem (cong_iff_mem_localCongruenceSubgroup.1 (hc u x V hV)))]
      simp [mul_assoc]
    simp only [key, mem_jn_iff_kn]
    exact ⟨fun h x V hV => (this x V hV).2 (h V), fun h V => (this _ V ((hb _ V).2 rfl)).1 (h _ V ((hb _ V).2 rfl))⟩
  let f : ExtendedMatrixFamily X k ⧸ LevelSubgroup₇ X k N' → ∀ x : P ka K, G X k ⧸ Kb X x (N x) :=
    Quotient.lift (fun u x => (c u x : G X k ⧸ Kb X x (N x))) fun u v h => funext fun x => ((k2 u v).1 (QuotientGroup.leftRel_apply.1 h) x).symm
  refine ⟨Equiv.ofBijective f ⟨fun u v => ?_, fun y => ⟨(QuotientGroup.mk fun V => (y (b V)).out), funext fun x => ?_⟩⟩, fun u => ⟨key u, ?_⟩⟩
  · induction u using QuotientGroup.induction_on
    induction v using QuotientGroup.induction_on
    exact fun h => QuotientGroup.eq.2 ((k2 _ _).2 fun x => (congrFun h x).symm)
  · rw [← (y x).out_eq']
    refine (key _ x _).2 fun V hV => ?_
    obtain rfl := (hb _ _).1 hV
    rw [inv_mul_cancel]; exact one_mem (LocalCongruenceSubgroup k V _)
  · show _ ↔ {x | (c u x : G X k ⧸ Kb X x (N x)) ≠ (1 : G X k)}.Finite
    simp only [Ne, key, inv_one, one_mul]
    refine ⟨fun h => ((h.image b).union N.support.finite_toSet).subset fun x hx => ?_, fun h => (h.biUnion fun x _ => hf x).subset fun V hV => ?_⟩
    · by_contra hn
      simp only [Set.mem_union, not_or, Finset.mem_coe, Finsupp.notMem_support_iff] at hn
      refine hx fun V hV => hn.2 ▸ cong_zero_of_mem_Kx₂ ?_
      by_contra h'
      exact hn.1 ⟨V, h', (hb _ _).1 hV⟩
    · exact Set.mem_biUnion (x := b V) (fun h' => hV (h' V ((hb _ _).2 rfl)).1) rfl
end PadicSections.G.FunctionFieldLanglands.ConstantExtensionBaseChange
