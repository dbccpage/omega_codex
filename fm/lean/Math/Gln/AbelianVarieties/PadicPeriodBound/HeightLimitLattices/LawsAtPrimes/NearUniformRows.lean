import Gln.AbelianVarieties.PadicPeriodBound.HeightLimitLattices.LawsAtPrimes.LimitLaws
import Gln.AbelianVarieties.PadicPeriodBound.HeightLimitLattices.LawsAtPrimes.NearUniformTestFunctions

open Filter Topology Matrix Fintype NumberField
open scoped NNReal Kronecker
noncomputable section
namespace HeightLimitLattices
open AbcFoundations HCone
universe u v
namespace Ba
open Setup Reg
variable {R Kd : Type} [Fintype R] [DecidableEq R] [Fintype Kd] {S : Setup R Kd} {A : Arith}

def lStar (j) (a : Fin (S.J j)) : Lens (S.Hat j) (ZMod (S.N j * S.P₀ j)) :=
  ⟨fun ω => ω.2.2 a, fun ω y => (ω.1, ω.2.1, Function.update ω.2.2 a y), fun _ _ => by simp, fun _ _ => by simp⟩
theorem small {j} (P : S.Pm j) {M : ℕ} (h : S.P₀ j ^ 2 ≤ M) : (2 * P.1.1 / M : ℝ) ≤ 4 / S.P₀ j := by
  have a : (3 : ℝ) ≤ S.P₀ j := by exact_mod_cast S.P₀_ge j
  have b : (P.1.1 : ℝ) ≤ 2 * S.P₀ j := by exact_mod_cast (S.MemDyadicInterval j P.1 P.2).2
  have c : (S.P₀ j : ℝ) ^ 2 ≤ M := by exact_mod_cast h
  rw [div_le_div_iff₀ (by nlinarith) (by linarith)]
  nlinarith
theorem N_ge (j) : S.P₀ j ^ 2 ≤ S.N j := let ⟨_, h⟩ := S.N_le; (h j).1
instance {j} (P : S.Pm j) : Fact P.1.1.Prime := ⟨P.1.2⟩
theorem testNearUniform_column {j} (P : S.Pm j) (c) : IsNearUniformOnTestFunctions (4 / S.P₀ j) fun ω : S.Hat j => (Setup.col ω c : ZMod P.1.1) := by
  classical
  rcases c with c | c
  · let l : Lens (S.Hat j) (Fin (S.M j c.1)) :=
      ⟨fun ω => ω.1.2 c, fun ω y => ((ω.1.1, Function.update ω.1.2 c y), ω.2), fun _ _ => by simp, fun _ _ => by simp⟩
    exact l.one fun ω => by simpa [l, Setup.col] using (testNearUniform_natCast_fin _ P.1.1).mono (small P (S.M_ge j c.1).1)
  · let l : Lens (S.Hat j) (Fin (S.N j)) :=
      ⟨fun ω => ω.2.1 c, fun ω y => (ω.1, Function.update ω.2.1 c y, ω.2.2), fun _ _ => by simp, fun _ _ => by simp⟩
    exact l.one fun ω => by simpa [l, Setup.col] using (testNearUniform_natCast_fin _ P.1.1).mono (small P (N_ge j))
theorem testNearUniform_star {G : ∀ j, S.Hat j → ℤ} (hG : Setup.Star G) {j} (P : S.Pm j) : ∃ a, ∀ (ω : S.Hat j) (x : ZMod P.1.1),
    IsNearUniformOnTestFunctions (4 / S.P₀ j) fun y => (G j ((lStar j a).set ω y) : ZMod P.1.1) + x := by
  obtain ⟨a, h⟩ := hG j
  refine ⟨a, fun ω x => ?_⟩
  have := ((testNearUniform_zmod_val _ P.1.1).mono (small P ((N_ge j).trans (Nat.le_mul_of_pos_right _
    (show 0 < S.P₀ j by have := S.P₀_ge j; omega))))).post
      (Equiv.addRight ((G j (ω.1, ω.2.1, Function.update ω.2.2 a 0) : ZMod P.1.1) + x))
  convert this using 2 with y
  rw [h]
  simp [lStar, add_assoc]

def GridAt (S : Setup R Kd) (A : Arith) (j : ℕ) (η : ℝ) : Prop := ∀ (P : S.Pm j) (E₀ : S.Hat j → ZMod P.1.1)
  (E : S.V j → S.Hat j → ZMod P.1.1) (a : ℝ) (V₁ : Set (S.V j)) (c : (S.V j → ZMod P.1.1) → S.V j → ZMod P.1.1),
  (∀ x : S.V j → ZMod P.1.1, IsNearUniformOnTestFunctions (8 / S.P₀ j) (E₀ + ∑ v, x v • E v)) →
  (∀ v, E v = 0 ∨ ∀ x : S.V j → ZMod P.1.1, IsNearUniformOnTestFunctions (8 / S.P₀ j) fun ω => ((E₀ + ∑ v, x v • E v) ω, E v ω)) →
  (∀ x, ∀ v ∉ V₁, c x v = 0) → (∀ x x', (∀ v ∉ V₁, x v = x' v) → c x = c x') →
  let J : (S.σ j → S.V j → ZMod P.1.1) → (A.res P).M.Sub (S.σ j) := fun x =>
    (HarderNarasimhan.directSumSub fun s => ((A.res P).F ((S.ν j).par (Setoid.ker (E₀ + ∑ v, x s v • E v)))).step a).comap
      (evM (S.T j) fun s v => ((x s v).val : Kbar P))
  ValLat.d1 (J (ptM _)) (J fun s => ptM _ s + c (ptM _ s)) ≤ η * card (S.σ j)

theorem fewClasses_linear (G l x) : HasFewClasses S.reg.most (fun i => S.LevelLogScale i.1) (lin (S := S) G l x) := ⟨2, .of_forall fun i => ⟨i.2.1.1.1, by
  have a := S.P₀_ge i.1
  have b := S.MemDyadicInterval i.1 _ i.2.1.2
  change _ ≤ ((2 : ℕ) : ℝ) * Real.log _
  rw [← Real.log_pow]
  exact Real.log_le_log (by exact_mod_cast (by omega)) (by exact_mod_cast (by nlinarith)), fun ω => by
  classical
  let f := fun ω => (G i.1 ω : ZMod i.2.1.1.1) + l i.1 i.2.1 ⬝ᵥ Setup.row (x i) ω
  exact ⟨Finset.univ.image (Function.invFun f), Finset.card_image_le.trans (ZMod.card _).le, fun ω' _ =>
    ⟨_, Finset.mem_image_of_mem _ (Finset.mem_univ (f ω')), Function.invFun_eq (f := f) ⟨ω', rfl⟩⟩⟩⟩⟩
def kb (P : Nat.Primes) : ZMod P.1 →+* Kbar P := ZMod.castHom dvd_rfl _
theorem cast_val_eq_algClosure_map {j} (P : S.Pm j) (x : ZMod P.1.1) : (x.val : Kbar P.1) = kb P x := by
  rw [ZMod.natCast_val]; rfl

theorem grid {Z : Zero A S.reg} (B : Bar Z) (hu : ∀ j P, IsUnit (ev S j P)) (hN : MonomialMatrixLimitStatement)
    (hg : ∀ η > 0, ∀ᶠ j in (S.U : Filter ℕ), GridAt S A j η) (G l) (hG : Setup.Star G) (t : S.reg.OperatorFamilyAtPrimes) (ht : ∀ j P, IsUnit (t j P))
    (V₁ : ∀ j, Set (S.V j)) (c : ∀ j (P : S.Pm j), (S.V j → ZMod P.1.1) → S.V j → ZMod P.1.1)
    (h₁ : ∀ j P x, ∀ v ∉ V₁ j, c j P x v = 0) (h₂ : ∀ j P x x', (∀ v ∉ V₁ j, x v = x' v) → c j P x = c j P x')
    (he : ∀ j P, ev S j P * t j P = evM (S.T j) fun s v => ptM _ s v + kb P (c j P (ptM _ s) v)) :
    B.act 1 t (ptB B (lin G l fun i => ptM _ i.2.2)) = ptB B (lin G l fun i => ptM _ i.2.2 + c i.1 i.2.1 (ptM _ i.2.2)) := by
  have u := isUnitAtPrimes_mul (isUnitAtPrimes_mul (.of_forall hu) (.of_forall ht)) (isUnitAtPrimes_evalInverse hu)
  refine conj B hu (.of_forall ht) (B.par_near _ _ _ u (tight_of_small hN (fewClasses_linear _ _ _)) (tight_of_small hN (fewClasses_linear _ _ _))
    fun ε hε => (hg ε hε).mono fun j h P a => (d1_conj (hu j P) (ht j P) _ _).trans ?_)
  let E : S.V j → S.Hat j → ZMod P.1.1 := fun v ω => l j P v.1 * Setup.col ω v.2
  have eE : ∀ x : S.V j → ZMod P.1.1, ((fun ω => (G j ω : ZMod P.1.1)) + ∑ v, x v • E v) =
      fun ω => (G j ω : ZMod P.1.1) + l j P ⬝ᵥ Setup.row x ω := fun x => funext fun ω => by
    simp only [Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, E, dotProduct, Setup.row, Finset.mul_sum]
    rw [Fintype.sum_prod_type]
    simp only [mul_left_comm]
  obtain ⟨b, hb⟩ := testNearUniform_star hG P
  have p : (0 : ℝ) ≤ 4 / S.P₀ j := by positivity
  have q : (8 / S.P₀ j : ℝ) = 4 / S.P₀ j + 4 / S.P₀ j := by ring
  have := h P (fun ω => G j ω) E (a / S.sc j) (V₁ j) (c j P)
    (fun x => by rw [eE]; exact ((lStar j b).one fun ω => hb ω (l j P ⬝ᵥ Setup.row x ω)).mono (by linarith))
    (fun v => by
      by_cases z : l j P v.1 = 0
      · exact .inl (funext fun ω => by simp [E, z])
      · refine .inr fun x => ?_
        rw [eE, q]
        exact (lStar j b).pair (fun ω => hb ω (l j P ⬝ᵥ Setup.row x ω)) ((testNearUniform_column P v.2).post (Equiv.mulLeft₀ _ z)) fun _ _ => rfl)
    (h₁ j P) (h₂ j P)
  have kp : ∀ (s : S.σ j) v, kb P (ptM _ s v) = ptM _ s v := fun s v => map_natCast _ _
  simp only [eE, cast_val_eq_algClosure_map, Pi.add_apply, map_add, kp] at this
  rw [he]
  simp only [Fil.smul_step (sc_ne j)]
  exact this

theorem testNearUniform_of_det_ne_zero {j} (P : S.Pm j) (s : S.σ j) (e : R → Fin (S.J j))
    (h : (Matrix.of fun r r' => ptM (ZMod P.1.1) s (r, .inr (e r'))).det ≠ 0) :
    IsNearUniformOnTestFunctions (S.J j * (4 / S.P₀ j)) fun ω : S.Hat j => (toId (S := S) ⟨j, P, s⟩ ω, ω.2.2) := by
  let m : Matrix R (Fin (S.J j)) (ZMod P.1.1) := Matrix.of fun r c => ptM _ s (r, .inr c)
  have sj : Function.Surjective m.mulVecLin.toAddMonoidHom := fun y => by
    obtain ⟨x, hx⟩ := mulVec_surjective_iff_isUnit.2 ((isUnit_iff_isUnit_det _).2 h.isUnit) y
    refine ⟨∑ r, Pi.single (e r) (x r), ?_⟩
    rw [map_sum]
    refine Eq.trans (funext fun r => ?_) hx
    rw [Finset.sum_apply]
    exact Finset.sum_congr rfl fun r' _ => dotProduct_single (m r) (x r') (e r')
  let l : Lens (S.Hat j) (Fin (S.J j) → Fin (S.N j)) := ⟨fun ω => ω.2.1, fun ω y => (ω.1, y, ω.2.2), fun _ _ => rfl, fun _ _ => rfl⟩
  let l' : Lens (S.Hat j) (S.Ω j × (Fin (S.J j) → ZMod (S.N j * S.P₀ j))) :=
    ⟨fun ω => (ω.1, ω.2.2), fun ω y => (y.1, ω.2.1, y.2), fun _ _ => rfl, fun _ _ => rfl⟩
  have a := l.pair (φ := fun ω => Setup.row (ptM (ZMod P.1.1) s) ω) (ψ := fun ω => (ω.1, ω.2.2)) (ε := S.J j * (4 / S.P₀ j))
    (fun ω => by
      have := ((testNearUniform_pi ((testNearUniform_natCast_fin _ P.1.1).mono (small P (N_ge j))) (S.J j)).comp (testNearUniform_of_surjective_hom _ sj)).post
        (Equiv.addLeft fun r => ∑ c, ptM _ s (r, .inl c) * (((ω.1.2 c : ℕ)) : ZMod P.1.1))
      rw [add_zero] at this
      convert this using 2 with y
      funext r
      simp [Setup.row, l, Setup.col, m, mulVec, dotProduct, Fintype.sum_sum_type])
    (l'.one fun _ => testNearUniform_equiv (Equiv.refl _)) fun _ _ => rfl
  rw [add_zero] at a
  exact a.post (Equiv.prodAssoc _ _ _).symm

open Classical in
theorem unif (hT : MonomialMatrixTauStatement) (hP : ∀ j, S.T j ≤ S.P₀ j) (hJ : Tendsto (fun j => (S.J j : ℝ) / S.LevelLogScale j) S.U (𝓝 0))
    (hf : Tendsto (fun j => (card R * (card (S.V j)).factorial : ℝ) / (S.T j + 1)) S.U (𝓝 0)) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ i in S.reg.most, IsNearUniform ε fun ω => (toId i ω, ω.2.2) := by
  refine mem_generate_of_mem (squeeze_zero' (.of_forall fun _ => by positivity) ?_ hf)
  filter_upwards [(S.J_top.mono_left S.le).eventually_ge_atTop (card R),
    hJ.eventually (ge_mem_nhds (show 0 < ε / 4 by positivity))] with j a b
  obtain ⟨e⟩ : Nonempty (R ↪ Fin (S.J j)) := Function.Embedding.nonempty_of_card_le (by simpa using a)
  have p : (0 : ℝ) < S.P₀ j := by have := S.P₀_ge j; positivity
  have l : S.J j * (4 / S.P₀ j : ℝ) ≤ ε := by
    have := (div_le_div_of_nonneg_left (Nat.cast_nonneg (S.J j)) (levelLogScale_pos j) (Real.log_le_self p.le)).trans b
    rw [show S.J j * (4 / S.P₀ j : ℝ) = 4 * (S.J j / S.P₀ j) by ring]
    linarith
  have c := fun P : S.Pm j => count (F := ZMod P.1.1) (S.T j) (fun q : R × R => ((q.1, .inr (e q.2)) : S.V j))
    (fun q q' h => by simpa [Prod.ext_iff] using h) fun x hx y hy h => by
      have := (S.MemDyadicInterval j P.1 P.2).1
      have := hP j
      exact Nat.ModEq.eq_of_lt_of_lt ((ZMod.natCast_eq_natCast_iff _ _ _).1 h) (by omega) (by omega)
  have d : ((S.T j : ℝ) + 1) ^ card (S.V j) ≤ (card (S.V j)).factorial * card (S.σ j) := by
    exact_mod_cast (hT.2 (S.V j) (S.T j)).card_le.2
  have : Nonempty (S.Pm j) := (S.Pm_ne j).to_subtype
  rw [div_le_div_iff₀ (by exact_mod_cast card_pos) (by positivity), Finset.card_filter, Fintype.sum_prod_type,
    card_prod (S.reg.Pm j)]
  simp only [← Finset.card_filter]
  push_cast
  rw [Finset.sum_mul]
  refine (Finset.sum_le_card_nsmul _ _ (card R * ((card (S.V j)).factorial * card (S.σ j)) : ℝ) fun P _ => ?_).trans
    (le_of_eq (by
      rw [nsmul_eq_mul, Finset.card_univ]
      exact (by intros; ring : ∀ a b c d : ℝ, a * (b * (c * d)) = b * c * (a * d)) _ _ _ _))
  refine le_trans (mul_le_mul_of_nonneg_right (Nat.cast_le.2 (Finset.card_le_card fun s hs => ?_)) (by positivity))
    ((c P).trans (mul_le_mul_of_nonneg_left d (Nat.cast_nonneg _)))
  rw [Finset.mem_filter] at hs
  exact (@Finset.mem_filter _ _ (_) _ _).2 ⟨hs.1, not_not.1 fun h => hs.2 ((testNearUniform_of_det_ne_zero P s e h).mono l).nu⟩

end Ba
end HeightLimitLattices
