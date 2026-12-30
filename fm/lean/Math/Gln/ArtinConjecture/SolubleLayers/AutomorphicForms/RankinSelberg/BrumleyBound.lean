import Gln.ArtinConjecture.SolubleLayers.AutomorphicForms.RankinSelberg.EntireFamilies
import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.OperationsExistence.Main
import Gln.ArtinConjecture.GaloisFields.LFunctions.RankinSelbergConvexity.Main
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.StrongMultiplicityOne.LocalParameterMatching
namespace ArtinSoluble.X.A12.BrumleyBound
open Complex Filter NumberField ArtinGalois ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.Par
set_option linter.unusedSectionVars false
variable {F : Type} [Field F] [NumberField F] [IsCMField F] {r : LocalCorrespondence.Rec}

theorem ofForm_near {f g : RamanujanSelberg.Form F} {φ} (hf : IsNormalizedForm f) (hg : IsNormalizedForm g) (h : Pair.Near f g) (o : OfForm r f φ) : OfForm r g φ := by
  have e := ArtinGaloisProofs.sameFam.near_n f g hf.1 hg.1 h
  have s : ∀ᶠ v in cofinite, ∀ a, RamanujanSelberg.Sat v f.φ a → RamanujanSelberg.Sat v g.φ a := (ArtinGaloisProofs.sameFam.near_sat f g hf.1 hg.1 h).mono fun v ⟨b, x, y⟩ a z => (show b = a from ArtinGaloisProofs.WeakTransferDataEquality.sat_unique f.cusp.ne x z) ▸ y
  clear h hf hg
  cases f; cases g; cases e
  obtain ⟨n, π, ψ, ⟨a, b, c⟩, d⟩ := o
  exact ⟨n, π, ψ, ⟨a, b, (c.and s).mono fun _ h => h.1.imp fun a => And.imp_left (h.2 a)⟩, d⟩

theorem near_refl (f : RamanujanSelberg.Form F) : Pair.Near f f := .of_forall fun _ _ _ => rfl
theorem near_symm {f g : RamanujanSelberg.Form F} (h : Pair.Near f g) : Pair.Near g f := Eventually.mono h fun _ h m k => (h m k).symm

variable (F r) in
structure Data (R : ℕ) where
  h : Fin 2 → RamanujanSelberg.Form F
  η : Fin 2 → Fin 2 → Fam F
  E : Fin 2 → Fin 2 → ℂ → ℂ
  (t q : ℝ)
  normalizedAndRankLe : ∀ i, IsNormalizedForm (h i) ∧ (h i).n ≤ R
  rs : ∀ i j, IsRankinSelbergFamily r (h i) (h j) (η i j) ∧ IsFin (η i j) (fun s => (s - 1) ^ δ (h i) (h j)) (E i j)
  same : Pair.Near (h 0) (h 1) → ∀ i j, E i j = E 0 1
  two : 2 ≤ q
  ht : |t| ≤ q
  le : ∀ i, AutomorphicAnalyticInputs.cond (h i) ≤ q
instance {R} : Sized (Data F r R) := ⟨Data.q, Data.two⟩

theorem low {a ε} (L : LocalCorrespondence.IsLocalLanglandsData a ε r) (l1 : EulerFactorUniformBound) (ht : HarcosThornerConvexityBound) (aux : BaseChangeLemmaOfInputs.Aux) (cj : BaseChangeLemmaOfInputs.Conj) (core : BaseChangeLemmaOfInputs.Core) (R) : Low .univ fun x : Data F r R => x.E 0 1 (1 + x.t * I) := by
  have c1 := ArtinGaloisProofs.a12_ht.cond_one_le (F := F)
  have cc : ∀ (x : Data F r R) i j, AutomorphicAnalyticInputs.cond (x.h i) * AutomorphicAnalyticInputs.cond (x.h j) ∈ Set.Icc 1 (x.q ^ 2) := fun x i j =>
    ⟨one_le_mul_of_one_le_of_one_le (c1 _) (c1 _), by nlinarith [c1 (x.h i), c1 (x.h j), x.le i, x.le j]⟩
  have T : ∀ i j, Tame fun x : Data F r R => x.E i j := fun i j => by
    obtain ⟨C, h⟩ := ht a ε r L F R
    obtain ⟨c, h⟩ := h 1 one_pos
    obtain ⟨D, k⟩ := l1 a ε r L F R
    obtain ⟨d, k⟩ := k 3 (by norm_num)
    obtain ⟨n, u, v⟩ := ((absorb c 1 (2 + 2)).and ((tendsto_add_atTop_nat 2).eventually (absorb d (D * 3) (2 + 2)))).exists
    refine ⟨fun x => (x.rs i j).2.1, n + 2, fun x s re q (hq : x.q ≤ q) le => ?_⟩
    have q2 := x.two.trans hq
    have h := h _ _ _ _ (x.normalizedAndRankLe i).1 (x.normalizedAndRankLe j).1 (x.normalizedAndRankLe i).2 (x.normalizedAndRankLe j).2 (x.rs i j).1 (x.rs i j).2 s
    have k := k _ _ _ _ (x.normalizedAndRankLe i).1 (x.normalizedAndRankLe j).1 (x.normalizedAndRankLe i).2 (x.normalizedAndRankLe j).2 (x.rs i j).1 (x.rs i j).2 s (by linarith)
    have lo := fun {y} => one_le_mul_of_one_le_of_one_le (b := y) (cc x i j).1
    have hi := fun {y : ℝ} (h : y ≤ 2 + q) p => mul_le_mul ((cc x i j).2.trans (pow_le_pow_left₀ (by linarith [x.two]) hq 2)) (show y ≤ q ^ 2 by nlinarith) p (sq_nonneg q)
    rw [← pow_add] at hi
    have := norm_nonneg (s - 1)
    rcases le_total s.re 2 with w | w
    · exact (k w).trans (v q q2 _ (lo (by linarith)) (hi (by linarith) (by linarith)))
    refine (h (by linarith)).trans ?_
    rw [max_eq_right (by linarith), mul_zero, zero_add, mul_right_comm, pow_add]
    refine mul_le_mul (u q q2 _ (lo (by linarith)) (hi (by linarith) (by linarith))) ?_ (by positivity) (by positivity)
    have := norm_sub_norm_le s 1
    rw [norm_one] at this
    unfold δ; split <;> nlinarith
  have ser : Ser (fun (x : Data F r R) s => (s - 1) ^ 2 * (s - 1 + x.t * I) ^ δ (x.h 0) (x.h 1) * (s - 1 - x.t * I) ^ δ (x.h 1) (x.h 0))
      fun x s => x.E 0 0 s * x.E 1 1 s * (x.E 0 1 (s + x.t * I) * x.E 1 0 (s + (-x.t : ℝ) * I)) := by
    obtain ⟨C, h⟩ := aux a ε r L F R
    obtain ⟨c, h⟩ := h 3 (by norm_num)
    choose b H N b0 N2 Nle b1 df bd sm eq using fun x : Data F r R => h x.h x.η x.E x.t x.normalizedAndRankLe x.rs
    obtain ⟨n, u, v⟩ := ((absorb c C 2).and (absorb c (C * 3) 2)).exists
    exact ⟨H, n, ⟨df, n, fun x s re q hq _ => (bd x s (by linarith)).trans ((v _ x.two _ (cc x 0 1).1 (cc x 0 1).2).trans (pow_le_pow_left₀ (zero_le_two.trans x.two) hq n))⟩,
      fun x => ⟨b x, N x, b0 x, N2 x, (Nle x).trans (u _ x.two _ (cc x 0 1).1 (cc x 0 1).2), b1 x, fun s re => ⟨sm x s re, by
        simpa only [show ∀ f : RamanujanSelberg.Form F, δ f f = 1 from fun f => if_pos (near_refl f), mul_assoc, ofReal_neg, neg_mul, ← sub_eq_add_neg] using eq x s re⟩⟩⟩
  have cj : ∀ x : Data F r R, ‖x.E 1 0 (1 + -(x.t * I))‖ = ‖x.E 0 1 (1 + x.t * I)‖ := fun x => by
    simpa using congrArg norm (cj a ε r L F _ _ _ _ _ _ (x.normalizedAndRankLe 0).1 (x.normalizedAndRankLe 1).1 (x.rs 0 1).1 (x.rs 1 0).1 (x.rs 0 1).2 (x.rs 1 0).2 (1 + x.t * I))
  have t0 : ∀ x : Data F r R, |0| ≤ Sized.Q x := fun x => abs_zero.trans_le (zero_le_two.trans x.two)
  have tp : ∀ x : Data F r R, |x.t| ≤ Sized.Q x := Data.ht
  have tm : ∀ x : Data F r R, |-x.t| ≤ Sized.Q x := by simpa using tp
  have Tp := (T 0 1).shift tp
  have Tm := (T 1 0).shift tm
  have TG := ((T 0 0).mul (T 1 1)).mul (Tp.mul Tm)
  set e := fun x : Data F r R => x.E 0 1 (1 + x.t * I)
  let S := {x : Data F r R | Pair.Near (x.h 0) (x.h 1)}
  have d1 : ∀ x ∈ S, δ (x.h 0) (x.h 1) = 1 ∧ δ (x.h 1) (x.h 0) = 1 := fun x m => ⟨if_pos m, if_pos (near_symm m)⟩
  have v2 := fun S => Van.mul (S := S) (ε := e) t0 (Tp.one (by simp [e])) (Tm.one (by simp [e, cj]))
  have w2 := fun S => Van.mul t0 ((T 0 0).mul (T 1 1)).zero (v2 S)
  have far : Low Sᶜ e := ser.low (k := 2) (l := 0) core (by norm_num) 0 1 (by simpa using t0) (by simp)
    (fun x (m : ¬ Pair.Near _ _) s => by simp [δ, m, mt near_symm m]) (fun _ => by simpa using w2 Sᶜ) TG
  have zero : Low {x ∈ S | x.t = 0} e := ser.low (l := 0) core le_rfl 0 1 (by simpa using t0) (by simp) (fun x m s => by simp [d1 x m.1, m.2]; ring) (fun _ => by
    have := fun i => (T i i).one (S := {x ∈ S | x.t = 0}) (ε := e) (t := fun _ => 0) fun x m => by simp [e, x.same m.1 i i, m.2]
    simpa using ((this 0).mul t0 (this 1)).mul t0 (v2 _)) TG
  obtain ⟨l, small⟩ := (T 0 1).near (S := S) tp (Eventually.mono zero fun n h x m => (h { x with t := 0, ht := t0 x } ⟨m, rfl⟩).trans_eq (by simp [e, Sized.Q]))
  have big : Low {x ∈ S | 1 ≤ Sized.Q x ^ l * |x.t|} e := by
    have : ∀ j, (![0, 0, -1, 1] j, Finset.card {l | ![(0 : ℤ), 0, -1, 1] l = ![0, 0, -1, 1] j}) ∈ [((0 : ℤ), 2), (-1, 1), (1, 1)] := by decide
    simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at this
    refine ser.low (l := l) core le_rfl ![0, 0, -1, 1] Data.t (fun j x => le_trans (by fin_cases j <;> simp) (tp x)) (fun _ => And.right)
      (fun x m s => by simp [d1 x m.1, Fin.prod_univ_four]; ring) (fun j => ?_) TG
    obtain h | h | h := this j <;> rw [h.2, h.1] <;> simp only [Int.cast_zero, Int.cast_neg, Int.cast_one, zero_mul, neg_mul, one_mul]
    · exact w2 _
    · exact (((T 0 0).one fun x m => by simpa [x.same m.1 0 0, x.same m.1 1 0] using cj x).mul tm (T 1 1).zero).mul tm (Tp.mul Tm).zero
    · exact (((T 0 0).one fun x m => by rw [x.same m.1 0 0]).mul tp (T 1 1).zero).mul tp (Tp.mul Tm).zero
  filter_upwards [far, small, big] with n a b c x _
  exact (em (x ∈ S)).elim (fun m => (le_total _ _).elim (b x ⟨m, ·⟩) (c x ⟨m, ·⟩)) (a x)

theorem _root_.ArtinSoluble.X.A12.brumley_lower_bound : BaseChangeLemmaOfInputs.CBr := by
  intro tree l1 ht aux cj core a ε r L F _ _ _ R
  obtain ⟨n, k⟩ := Eventually.exists (low (F := F) L l1 ht aux cj core R)
  refine ⟨n, (2 ^ n)⁻¹, by positivity, fun f g η E hf hg fR gR rs fin t => ?_⟩
  have nd : ∀ i, IsNormalizedForm (![f, g] i) ∧ (![f, g] i).n ≤ R := Fin.forall_fin_two.2 ⟨⟨hf, fR⟩, hg, gR⟩
  have : ∀ i j : Fin 2, ∃ η E', (IsRankinSelbergFamily r (![f, g] i) (![f, g] j) η ∧ IsFin η (fun s => (s - 1) ^ δ (![f, g] i) (![f, g] j)) E') ∧ (Pair.Near f g ∨ i = 0 ∧ j = 1 → E' = E) := fun i j => by
    obtain (h | ⟨rfl, rfl⟩) | h := em (Pair.Near f g ∨ i = 0 ∧ j = 1)
    · have nr : ∀ i j, Pair.Near (![f, g] i) (![f, g] j) := by simp [near_refl, h, near_symm h]
      obtain ⟨φ, ψ, ψ', a, b, c⟩ := rs
      exact ⟨η, E, ⟨⟨φ, ψ, ψ', ofForm_near hf (nd i).1 (nr 0 i) a, ofForm_near hg (nd j).1 (nr 1 j) b, c⟩, by simpa only [δ, h, nr] using fin⟩, fun _ => rfl⟩
    · exact ⟨η, E, ⟨rs, fin⟩, fun _ => rfl⟩
    have par : ∀ i, ∃ φ, OfForm r (![f, g] i) φ := have ⟨φ, ψ, _, a, b, _⟩ := rs; Fin.forall_fin_two.2 ⟨⟨φ, a⟩, ψ, b⟩
    choose φ hφ using par
    obtain ⟨ψ, dual⟩ := ArtinGaloisProofs.LocalParameterResInd.ex_dual (φ j)
    obtain ⟨θ, ten⟩ := ArtinGaloisProofs.LocalParameterResInd.exists_tensor_family₃ (φ i) ψ
    have rs' : IsRankinSelbergFamily r (![f, g] i) (![f, g] j) θ := ⟨_, _, ψ, hφ i, hφ j, dual, ten⟩
    have ex := tree.rankinSelbergFinitePart₂ a ε r L F _ _ θ (nd i).1.1 (nd j).1.1 rs'
    have far : ¬ Pair.Near f g := mt .inl h
    obtain rfl | ⟨rfl, rfl⟩ : i = j ∨ i = 1 ∧ j = 0 := by have := mt Or.inr h; omega
    · exact ⟨θ, (ex.2 0 ((ArtinGaloisProofs.a12_ht.tw_zero _ _).2 (near_refl _))).imp fun _ k => ⟨⟨rs', by simpa [δ, near_refl] using k.1⟩, h.elim⟩⟩
    refine ⟨θ, (ex.1 fun u (tw : AutomorphicAnalyticInputs.Tw g f u) => ?_).imp fun _ k => ⟨⟨rs', by simpa [δ, mt near_symm far, Pi.one_def] using k.1⟩, h.elim⟩⟩
    obtain ⟨E', fin', -, ne⟩ := (tree.rankinSelbergFinitePart₂ a ε r L F f g η hf.1 hg.1 rs).2 (-u) (Eventually.mono tw fun v e m k => by
      have : (0 : ℝ) < RamanujanSelberg.q v := by have := NumberField.HeightOneSpectrum.one_lt_absNorm v; unfold RamanujanSelberg.q; positivity
      simp [e m k, cpow_neg, this.ne'])
    exact ne (1 + (-u : ℝ) * I) (by simp) (by simpa [δ, far] using ArtinGaloisProofs.a12_ht.fin_unique (ArtinGaloisProofs.a12_ht.exists_frobs tree) fin' fin (by fun_prop) (by fun_prop) (1 + (-u : ℝ) * I))
  choose η E' rs eq using this
  have f1 := ArtinGaloisProofs.a12_ht.cond_one_le f
  have g1 := ArtinGaloisProofs.a12_ht.cond_one_le g
  have := mul_le_mul_of_nonneg_right (one_le_mul_of_one_le_of_one_le f1 g1) (abs_nonneg t)
  have := abs_nonneg t
  rw [Real.rpow_neg (by positivity), Real.rpow_natCast, ← mul_inv, ← mul_pow, inv_le_iff_one_le_mul₀' (by positivity), ← eq 0 1 (.inr ⟨rfl, rfl⟩)]
  exact k ⟨![f, g], η, E', t, 2 * (AutomorphicAnalyticInputs.cond f * AutomorphicAnalyticInputs.cond g * (1 + |t|)), nd, rs, fun h i j => (eq i j (.inl h)).trans (eq 0 1 (.inl h)).symm,
    by nlinarith, by nlinarith, fun i => by fin_cases i <;> simp <;> nlinarith⟩ trivial

end ArtinSoluble.X.A12.BrumleyBound
