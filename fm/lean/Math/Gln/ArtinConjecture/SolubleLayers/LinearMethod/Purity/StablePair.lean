import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Purity.StableLifts.PairRank
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Purity.CoefficientLists
import Gln.ArtinConjecture.SolubleLayers.TwistPolynomials.Basic
namespace ArtinSoluble.L.Purity₂.Lines
open PreBlocks StableLifts
open ArtinSoluble.G (ev)
set_option linter.unusedSectionVars false
variable {k Γ ι ιω κ E : Type} [Field k] [CharZero k] [Group Γ] [AddCommGroup E] [Module k E] {B : Blocks k Γ} {N L L' K₁ : Subgroup Γ} (Λ : Lines B)
  [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] [Fintype ιω] [DecidableEq ιω]

structure Represents (L : Subgroup Γ) (w : ι → B.S) : Prop where
  mem : ∀ i, w i ∈ Λ.Q
  inj : ∀ i j, w i ∈ orb L (w j) → i = j
  surj : ∀ s ∈ Λ.Q, ∃ i, s ∈ orb L (w i)

structure Shows (L : Subgroup Γ) (w : ι → B.S) (f : B.Pt → k) (x : Bool → B.Pt) (a : Bool → Finset ι → k) : Prop extends Λ.Represents L w where
  eq : ∀ b, ∃ c ≠ 0, ∀ t, f (x b + ∑ i, t i • Λ.unit L (w i)) = c * ev (a b) t

variable {Λ} {w : ι → B.S} {w' : κ → B.S} {wω : ιω → B.S} {π : κ → ι} {πω : κ → ιω} {f F : B.Pt → k} {x : Bool → B.Pt}
  {a : Bool → Finset ι → k} {A : Bool → Finset κ → k} {r r' : ℕ} {G : B.Mat}

theorem Represents.sum_apply (h : Λ.Represents L w) (t : ι → k) (u : B.X → E) {r i} (o : B.slot r ∈ orb L (w i)) : (∑ i, t i • cut (orb L (w i)) u) r = t i • u r := by
  rw [Finset.sum_apply, Fintype.sum_eq_single i fun b n => by simp [show B.slot r ∉ orb L (w b) from fun o' => n (h.inj _ _ (orb_subset o (orb_symm o')))]]
  simp [o]

theorem Represents.sum_cut (h : Λ.Represents L w) (h' : Λ.Represents N w') (le : N ≤ L) (hπ : ∀ j, w' j ∈ orb L (w (π j))) (t : ι → k) (u : B.X → E) :
    ∑ i, t i • cut (orb L (w i)) u = ∑ j, t (π j) • cut (orb N (w' j)) u := funext fun r => by
  by_cases m : B.slot r ∈ Λ.Q
  · obtain ⟨j, o⟩ := h'.surj _ m
    rw [h'.sum_apply _ u o, h.sum_apply t u (orb_subset (hπ j) (orb_mono le o))]
  · have : ∀ (L : Subgroup Γ), ∀ s ∈ Λ.Q, B.slot r ∉ orb L s := fun _ _ i o => m ((sat_lines Λ).orb i o)
    simp [this _ _ (h.mem _), this _ _ (h'.mem _)]

theorem Represents.sum_unit (h : Λ.Represents L w) (h' : Λ.Represents N w') (le : N ≤ L) (hπ : ∀ j, w' j ∈ orb L (w (π j))) (t : ι → k) :
    ∑ i, t i • Λ.unit L (w i) = ∑ j, t (π j) • Λ.unit N (w' j) := by simp only [unit_eq, h.sum_cut h' le hπ]

theorem Represents.card (h : Λ.Represents N w') (ga : Galois N ⊤) (le : N ≤ L) {s} (m : s ∈ Λ.Q) :
    (N ⊔ L ⊓ MulAction.stabilizer Γ s).relIndex L = Nat.card {j // w' j ∈ orb L s} := by
  have : N.Normal := ⟨fun n i g => ga.2 g trivial n i⟩
  choose j o using fun g : L => h.surj _ (Λ.smul_mem g s m)
  refine Nat.card_congr ((Quotient.congrRight fun g l => ?_).trans (Setoid.quotientKerEquivOfSurjective
    (fun g : L => (⟨j g, orb_subset ⟨g.1, g.2, rfl⟩ (orb_mono le (orb_symm (o g)))⟩ : {j // w' j ∈ orb L s}))
      fun ⟨i, g, k, e⟩ => ⟨⟨g, k⟩, Subtype.ext (h.inj i _ (e ▸ o ⟨g, k⟩)).symm⟩))
  have : j g = j l ↔ (g⁻¹ * l).1 • s ∈ orb N s := by
    rw [← orb_smul ga g.1, smul_smul, Subgroup.coe_mul, Subgroup.coe_inv, mul_inv_cancel_left, orb_eq (o g)]
    exact ⟨fun e => e ▸ o l, fun k => h.inj _ _ (orb_subset (o l) (orb_symm k))⟩
  rw [QuotientGroup.leftRel_apply, Setoid.ker_def, Subtype.mk.injEq, this, Subgroup.mem_subgroupOf, Subgroup.mem_sup_of_normal_left]
  generalize g⁻¹ * l = u
  exact ⟨fun ⟨n, i, z, k, e⟩ => ⟨n, i, by rw [← e, mul_smul, show z • s = s from k.2]⟩,
    fun ⟨n, i, e⟩ => ⟨n, i, n⁻¹ * u, ⟨L.mul_mem (L.inv_mem (le i)) u.2, by simp [mul_smul, ← e]⟩, by simp⟩⟩

theorem Shows.iff (h : Λ.Shows L w f x a) (b) (g : Matrix ι ι k) :
    (∀ t : ι → k, f (x b + ∑ i, t i • Λ.unit L (w i)) = f (x b) * (1 + Matrix.diagonal t * g).det) ↔ ∀ J, a b J = a b ∅ * Charts.pminor g J := by
  obtain ⟨c, c0, e⟩ := h.eq b
  have z : f (x b) = c * a b ∅ := by simpa [ArtinSoluble.G.ev_at_zero] using e 0
  have : ∀ t, a b ∅ * ev (Charts.pminor g) t = ev (fun J => a b ∅ * Charts.pminor g J) t := by simp [ev, Finset.mul_sum, mul_assoc]
  simp only [e, z, mul_assoc, mul_right_inj' c0, ← ArtinSoluble.G.ev_pminor, this]
  exact ⟨fun h => congrFun (ArtinSoluble.G.ev_injective h), fun h t => congrArg (ev · t) (funext h)⟩

theorem Shows.ne (h : Λ.Shows L w f x a) {b} (n : a b ∅ ≠ 0) : f (x b) ≠ 0 := fun z => (h.eq b).elim fun c e => by simpa [z, e.1, ArtinSoluble.G.ev_at_zero, n] using e.2 0

theorem visible [IsAlgClosed k] (seen : Seen r π πω a A) (hf : B.IsForm ⊤ 1 f) (ga : Galois N ⊤) (le : N ≤ K₁) (hx : ∀ b, Inv (⊤ : Subgroup Γ) (x b)) (on : B.VanishesOutsideSlots Λ.Qᶜ (x true - x false))
    (h : Λ.Shows ⊤ w f x a) (h' : Λ.Shows N w' F x A) (hω : Λ.Represents K₁ wω) (hπ : ∀ j, w' j ∈ orb (⊤ : Subgroup Γ) (w (π j))) (hπω : ∀ j, w' j ∈ orb K₁ (wω (πω j)))
    (ρ : Fin r → B.X) (cov : ∀ a, x true a ≠ x false a → ∃ i, a ∈ orb (⊤ : Subgroup Γ) (ρ i)) (meet : ∀ s ∉ Λ.Q, ∃ i, s ∈ orb (⊤ : Subgroup Γ) (B.slot (ρ i))) :
    Λ.Visible N K₁ f F := by
  obtain ⟨c, c0, e⟩ := h.eq true
  choose C C0 e' using h'.eq
  have dm := sum_smul_unit_mem_dirs (L := ⊤) Λ h.mem
  refine ⟨have ⟨i, j, n⟩ := seen.nontrivial; ⟨_, h.mem j, _, h.mem i, mt (h.inj i j) n⟩, ?_, fun s m => ?_, fun s m s' m' => ?_, ?_⟩
  · obtain ⟨t, y, P, z, n, eP⟩ := seen.simple
    refine ⟨_, (hx true).add (dirs_le_pts (dm t)), by rw [e, z, mul_zero], _, .C (C true) * P, dirs_le_pts (dm y), (sat_lines Λ).on (dm y), by simp [C0, n], fun u => ?_⟩
    rw [Polynomial.eval_C_mul, ← eP, ← e', add_assoc]
    exact congrArg (fun d => F (x true + d)) (.trans (by simp [add_smul, mul_smul, Finset.sum_add_distrib, Finset.smul_sum]) (h.1.sum_unit h'.1 le_top hπ (t + u • y)))
  · obtain ⟨i, o⟩ := hω.surj s m
    let S : Finset κ := {j | πω j = i}
    let P := fun b => ∑ J ∈ S.powerset, Polynomial.monomial J.card (C b * A b J)
    have eP : ∀ b u, (P b).eval u = C b * ev (A b) fun j => if πω j = i then u else 0 := fun b u => by
      simp only [P, Polynomial.eval_finset_sum]
      rw [← Fintype.sum_extend_by_zero]
      simp [ev, Finset.prod_ite_zero, Finset.mul_sum, Finset.subset_iff, S, mul_assoc]
    refine ⟨x, P, fun b => (hx b).mono le_top, on, fun b u => ?_, (Polynomial.isCoprime_iff_aeval_ne_zero_of_isAlgClosed k k _ _).2 fun u => ?_, ?_⟩
    · rw [eP, ← e', ← hω.sum_unit h'.1 le hπω fun j => if j = i then u else 0]; simp [Lines.unit, orb_eq o]
    · simpa [eP, C0, or_comm] using seen.free i u
    rw [h'.1.card ga le m, Nat.subtype_card S fun j => by
      rw [orb_eq o, Finset.mem_filter_univ]; exact ⟨fun e => e ▸ hπω j, fun k => hω.inj _ _ (orb_subset k (orb_symm (hπω j)))⟩]
    refine Polynomial.natDegree_eq_of_le_of_coeff_ne_zero (Polynomial.natDegree_sum_le_of_forall_le _ _ fun J m =>
      (Polynomial.natDegree_monomial_le _).trans (Finset.card_le_card (Finset.mem_powerset.1 m))) ?_
    rw [Polynomial.finset_sum_coeff, Finset.sum_eq_single_of_mem S (Finset.mem_powerset_self S) fun J m n => ?_, Polynomial.coeff_monomial_same]
    · exact mul_ne_zero (C0 _) (seen.top i)
    · rw [Polynomial.coeff_monomial, if_neg fun e => n (Finset.eq_of_subset_of_card_le (Finset.mem_powerset.1 m) (Eq.ge e))]
  · have val : ∀ S : Finset ι, f (x true + ∑ i ∈ S, Λ.unit ⊤ (w i)) = c * ∑ J ∈ S.powerset, a true J := fun S => by
      rw [← Fintype.sum_extend_by_zero S.powerset]
      simpa [ev, Finset.prod_ite_zero, Finset.subset_iff] using e fun i => if i ∈ S then 1 else 0
    have p1 : ∀ (u : Finset ι → k) i, ∑ J ∈ Finset.powerset {i}, u J = u ∅ + u {i} := fun u i => by simpa using Finset.sum_powerset_insert (Finset.notMem_empty i) u
    have two : ∀ i j, i ≠ j → B.Coupled ⊤ f (w i) (w j) := fun i j n => by
      refine ⟨_, _, _, hx true, col_inv (unit_col Λ ⊤ (w i)), col_inv (unit_col Λ ⊤ (w j)), (unit_col Λ _ _).on, (unit_col Λ _ _).on,
        fun z => seen.coupled i j n (mul_left_cancel₀ (pow_ne_zero 2 c0) ?_)⟩
      have v0 := val ∅
      have v1 := fun i => val {i}
      have v2 := val {i, j}
      simp only [Finset.sum_pair n, Finset.sum_powerset_insert (Finset.notMem_singleton.2 n), p1, Finset.sum_singleton, Finset.powerset_empty, Finset.sum_empty, add_zero, insert_empty_eq] at v0 v1 v2
      rw [mix, add_assoc, v0, v2, v1, v1] at z; linear_combination z
    obtain ⟨i, o⟩ := h.surj s m
    obtain ⟨j, o'⟩ := h.surj s' m'
    rw [Coupled, orb_eq o, orb_eq o']
    have := seen.nontrivial
    rcases eq_or_ne i j with rfl | n
    exacts [(exists_ne i).elim fun l n => hf.trans (two l i n).symm (two l i n), two i j n]
  · have q := Fintype.equivFin ι
    refine ⟨x, r, _, ρ, w ∘ q.symm, fun b => ⟨hx b, h.ne (seen.a_ne b)⟩, cov, meet, fun _ => h.mem _, fun g hg =>
      (seen.rank (fun b => (g b).submatrix q q) fun b => (h.iff b _).1 fun t => ?_).trans ?_⟩
    · have := hg b (t ∘ q.symm)
      rw [← q.sum_comp, ← Matrix.det_submatrix_equiv_self q] at this
      simp only [Function.comp_apply, q.symm_apply_apply] at this
      rw [this]; congr 2; ext; simp [Matrix.one_apply]
    · exact (Matrix.rank_submatrix (g false - g true) q q).trans_le (by simpa using Matrix.rank_mul_le_left (g true - g false) (-1 : Matrix (Fin _) (Fin (Fintype.card ι)) k))

theorem stablePair {F : Subgroup Γ → (Γ → kˣ) → B.Pt → k} (t : B.Tower N ⊤ 1 F) (hx : ∀ b, Inv (⊤ : Subgroup Γ) (x b)) (ne : ∀ b, F N 1 (x b) ≠ 0)
    (st : B.Stable N G) (l : ∀ L, N ≤ L → Reach ⊤ L → B.Lifts L 1 .univ (F L 1) (x true) G) (le : N ≤ L') (le' : L' ≤ L) (re : Reach ⊤ L) (re' : Reach ⊤ L') (ga : Galois L' ⊤)
    (h : Λ.Shows L w (F L 1) x a) (h' : Λ.Shows L' w' (F L' 1) x A) (hπ : ∀ j, w' j ∈ orb L (w (π j)))
    {Δ : Set (Equiv.Perm κ)} (hΔ : ∀ δ ∈ Δ, ∃ g : Γ, ∀ j, g • w' j ∈ orb L' (w' (δ j))) (ρ : Fin r → B.X) (ρ' : Fin r' → B.X)
    (cov : ∀ a, x true a ≠ x false a → ∃ i, a ∈ orb L (ρ i)) (cov' : ∀ a, x true a ≠ x false a → ∃ i, a ∈ orb L' (ρ' i)) : StablePair r r' π Δ a A := by
  have eG : Eqv N ⊤ G := fun g _ s e φ a b => st.tr g s e a.mem φ (col_inv a) b
  obtain ⟨R, eR, mv⟩ := move eG t.galois (T := .univ) (fun _ _ => .rfl) (WreathDefect.top t) (hx true) (hx false) (fun _ n => (n trivial).elim) (ne _) (ne _) (l N le_rfl t.reach)
  let H : Bool → B.Mat := fun b => cond b G fun s => (G s).compl₂ R
  have lH : ∀ b {M}, N ≤ M → Reach ⊤ M → B.Lifts M 1 .univ (F M 1) (x b) (loc N (H b)) := fun b M le re => by
    suffices k : B.Lifts M 1 .univ (F M 1) (x true) (loc N G) by cases b; exacts [(mv M le).2 _ (form t le re) k, k]
    intro n s φ e ok
    rw [l M le re n s φ e ok]; congr 4; ext i j
    nth_rw 1 [← cut_compl (T := orb N (s i)) (u := e i)]
    rw [map_add, LinearMap.add_apply, st.loc _ (cut (orb N (s i))ᶜ (e i)) (B.cols_mul _ _ (ok i).2.2.mem) _
      (cut_inv ((col_inv (ok i).2.2).mono le) fun _ m _ => (smul_mem_orb m).not) ((row_inv (ok j).2.1).mono le)
        fun r n => cut_out r (by simp at n; simp [n, mem_orb_self]), add_zero]; rfl
  have := (form t le re').finite
  have := (form t (le.trans le') re).finite
  refine ⟨fun b => lineMatrix₂ Λ (loc N (H b)) L w, fun b => lineMatrix₂ Λ (loc N (H b)) L' w',
    (StableLifts.rank_le Λ (mv L (le.trans le')).1 ρ (fun a n => cov a n.symm) w).trans_eq (Fintype.card_fin r),
    (StableLifts.rank_le Λ (mv L' le).1 ρ' (fun a n => cov' a n.symm) w').trans_eq (Fintype.card_fin r'), fun b => ?_⟩
  have eH : Eqv N ⊤ (H b) := by cases b; exacts [eR, eG]
  have un : ∀ {M}, N ≤ M → ∀ s, loc N (H b) s (Λ.unit M s) = H b s (Λ.unit N s) := fun le s => by simp [loc, unit_eq, cut_cut (orb_mono le)]
  have eq : ∀ (g : Γ) s φ, Inv N φ → H b (g • s) (Λ.unit N (g • s)) (tr g φ) = H b s (Λ.unit N s) φ := fun g s φ i => by
    rw [← eH g trivial s _ φ (unit_col Λ N s) i, unit_eq, unit_eq, ← cut_tr t.galois, (inv_slope (L := ⊤) Λ).tr_eq trivial]
  have same : ∀ {M s s'}, N ≤ M → s' ∈ orb M s → ∀ u : B.S, H b s' (Λ.unit N s') (cut (orb M u) 1) = H b s (Λ.unit N s) (cut (orb M u) 1) := by
    rintro M s _ le ⟨g, m, rfl⟩ u
    rw [← eq g s _ ((row_inv (one_row M u)).mono le), (row_inv (one_row M u)).tr_eq m]
  refine ⟨fun j q => ?_, fun δ m => ?_, (h.iff b _).1 (lifts_lines Λ (lH b (le.trans le') re) fun _ => trivial), (h'.iff b _).1 (lifts_lines Λ (lH b le re') fun _ => trivial)⟩
  · simp only [lineMatrix₂, Matrix.of_apply, un le, un (le.trans le')]
    rw [← same (le.trans le') (hπ j), ← map_sum]
    exact congrArg _ (by simpa [Finset.sum_filter] using (h.1.sum_cut h'.1 le' hπ (fun i => if i = q then 1 else 0) (1 : B.X → k)).symm)
  · obtain ⟨g, o⟩ := hΔ δ m
    ext i j
    simp only [lineMatrix₂, Matrix.of_apply, Matrix.submatrix_apply, un le]
    rw [← same le (o i), ← orb_eq (o j), ← eq g (w' i) _ ((row_inv (one_row L' _)).mono le), ← cut_tr ga]; rfl

end ArtinSoluble.L.Purity₂.Lines
