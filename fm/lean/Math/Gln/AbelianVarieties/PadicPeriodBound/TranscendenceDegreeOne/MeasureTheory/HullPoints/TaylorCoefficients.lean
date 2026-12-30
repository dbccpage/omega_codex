import Gln.AbelianVarieties.PadicPeriodBound.JetModuleSystems.Levels.ScalesMostPlaces
import Gln.AbelianVarieties.PadicPeriodBound.JetModuleSystems.SubstitutionMatrices.TaylorCoefficients
import Gln.AbelianVarieties.PadicPeriodBound.JetModuleSystems.JetSums.Laws

open Filter Topology Matrix Fintype NumberField
open scoped NNReal Kronecker
noncomputable section
namespace TranscendenceDegreeOne.E
open AbcFoundations HCone HeightLimitLattices PeriodBoundConeSystems Classical JetModuleSystems JetModuleSystems.S
open JetTheory (NameSampleSpace Ren coord iv nm FZ Loc Indep finsetBoxSum variableMap₂ FunOf pair FixX IndepF)
open MumfordTateTateForms.AS (hd)
open MumfordTateTateForms.N (mx)
open PeriodBoundJetGap (Fld)
section
open JetTheory FiniteVariables MvPolynomial Vl U
variable {V σ : Type} [Fintype V] [Fintype σ] {K : ℕ}
theorem unif_emb {σ' R : Type} [Fintype σ'] [Fintype R] [AddCommGroup R] {E : σ → NameSampleSpace → R} {i i'} (u : @JetTheory.Unif _ i fun ω α => E α ω) {e : σ' → σ}
    (h : Function.Injective e) : @JetTheory.Unif _ i' fun ω α => E (e α) ω :=
  u.comp (balanced_hom (LinearMap.funLeft ℤ R e).toAddMonoidHom (LinearMap.funLeft_surjective_of_injective ℤ R e h))
def mb (V : Type) [Fintype V] (K : ℕ) : Finset (V → ℕ) := piFinset fun _ => Finset.range (K + 1)
theorem mem_exponentBox_iff {m : V → ℕ} : m ∈ mb V K ↔ ∀ v, m v < K + 1 := by simp only [mb, mem_piFinset, Finset.mem_range]
def monomialBoxEquiv : mb V K ≃ (V → Fin (K + 1)) := ⟨fun m v => ⟨m.1 v, mem_exponentBox_iff.1 m.2 v⟩, fun c => ⟨fun v => c v, mem_exponentBox_iff.2 fun v => (c v).2⟩, fun _ => rfl, fun _ => rfl⟩
theorem isLowerSet_exponentBox : IsLowerSet (mb V K : Set (V → ℕ)) := fun _ _ l h => mem_exponentBox_iff.2 fun v => (l v).trans_lt (mem_exponentBox_iff.1 h v)
theorem tay_hat {A : Arith} {w : ℕ} (𝒮 : PrimeJetSystems A w) {q : Nat.Primes} (q7 : 7 ≤ q.1) {t : ℝ} (a T : ℝ) {d : σ → ℕ} (hw : ∀ p, d p ≤ w) (wK : w ≤ K)
    {G : NameSampleSpace → σ → MvPolynomial V ℤ} (l : Loc G) (g : ∀ ω p u, (G ω p).degreeOf u ≤ K) {E : Bk σ V K → NameSampleSpace → ZMod (q.1 ^ w)} {i}
    (u : @JetTheory.Unif _ i fun ω y => E y ω) (h : pr (fun ω => ∃ y, E y ω ≠ (G ω y.1).coeff (mon y.2)) ≤ t⁻¹ ^ 4) (s : V → ℤ) :
    ∃ E', Hat t E' (fun (y : σ × (V → Fin w)) ω => eval s (hd (mon y.2) (G ω y.1))) ∧ zs 𝒮 q t a T (fun y => d y.1 - ∑ v, (y.2 v : ℕ)) E' =
      finsetBoxSum Finset.univ fun p => zs 𝒮 q t a T (fun α : mb V K => d p - ∑ v, α.1 v) fun α ω => tay (fun m => E (p, monomialBoxEquiv m) ω) s α := by
  have Z := depthJetSum_laws (𝒮 q q7).1 (a := a) (b := T)
  obtain ⟨u₁, i₁⟩ := (unif_pi_iff (E := fun p ω (m : mb V K) => E (p, monomialBoxEquiv m) ω)).1
    (unif_equiv (unif_emb u ((Equiv.refl σ).prodCongr monomialBoxEquiv).injective (i' := inferInstance)) (Equiv.curry _ _ _))
  let F (y : σ × mb V K) ω := tay (fun m => E (y.1, monomialBoxEquiv m) ω) s y.2
  have uF : ∀ {i}, @JetTheory.Unif _ i fun ω y => F y ω := unif_equiv ((unif_pi_iff (E := fun p ω => tay (fun m => E (p, monomialBoxEquiv m) ω) s)).2
    ⟨fun p => unif_inst (Z.jet _ 0 s s isLowerSet_exponentBox (unif_inst (u₁ p)) (Nat.zero_le _)).1, indepF_mono i₁ fun p => funOf_comp _ (tay · s)⟩) (Equiv.curry _ _ _).symm
  let e : σ × (V → Fin w) ↪ σ × mb V K := ⟨fun y => (y.1, ⟨fun v => y.2 v, mem_exponentBox_iff.2 fun v => by have := (y.2 v).2; omega⟩), fun _ _ z =>
    Prod.ext (congrArg Prod.fst z :) (funext fun v => Fin.ext (congrArg (·.2.1 v) z))⟩
  refine ⟨F ∘ e, ⟨unif_emb (uF (i := inferInstance)) e.2, fun y => ⟨l.comp fun G => eval s (hd (mon y.2) (G y.1)),
    le_trans (Vars.prob_mono₄ fun ω n => by_contra fun z => n ?_) h⟩⟩, ?_⟩
  · simp only [not_exists, not_not, JetTheory.rs] at z ⊢
    rw [eval_hasseDeriv_eq_sum_box (e := fun _ => K + 1) fun v => Nat.lt_succ_of_le (g _ _ _), Int.cast_sum]
    exact Fintype.sum_equiv monomialBoxEquiv _ _ fun m => by simp only [z]; rw [mul_comm]; push_cast; rfl
  simp only [zs, dif_pos q7, ← smul_finsetBoxSum]
  refine congrArg _ ((jetSum_comp_embedding _ uF e (d := fun y => d y.1 - ∑ v, y.2.1 v) fun y n => ⟨(y.1, fun v => ⟨y.2.1 v, ?_⟩), rfl⟩).symm.trans
    ((jetSum_eq_boxF_fibers _ uF Prod.fst _ _ fun _ _ => Finset.mem_univ _).trans (finsetBoxSum_congr₃ fun p _ => (jetSum_comp_embedding _ uF ⟨_, Prod.mk_right_injective p⟩ fun y n =>
      ⟨y.2, Prod.ext (by_contra fun z => n (if_neg (Ne.symm z))) rfl⟩).trans (congrArg₂ _ (funext fun _ => if_pos rfl) rfl))))
  have := Finset.single_le_sum (f := y.2.1) (fun _ _ => Nat.zero_le _) (Finset.mem_univ v)
  have := hw y.1
  omega

end
variable {A : Arith}
section
variable {w : ℕ} (𝒮 : U.PrimeJetSystems A w) {b : Base} {q : ℕ → Nat.Primes} {t : ℕ → ℝ} (h : U.IsLogPrimeScale b q t) {σ : Type} [Fintype σ] (d : σ → ℕ)
include h
theorem dist_jointHat_le (ε : ℝ) (e : 0 < ε) : ∀ᶠ j in (b.U : Filter ℕ), ∀ a T E V, U.Hat (t j) E V → dist (U.zs 𝒮 (q j) (t j) a T d E) (zm 𝒮 (q j) (t j) a T d V) ≤ ε ∧
    dist (finsetBoxSum Finset.univ fun α => U.zh 𝒮 (q j) (t j) a T (d α) (V α)) (zm 𝒮 (q j) (t j) a T d V) ≤ ε :=
  ((U.atomSumsOnJointHats_holds 𝒮 b q t σ d h).2 (ε / 2) (by positivity)).mono fun j k a T E V u => by
    have x : ∃ E, U.Hat (t j) E V := ⟨E, u⟩
    rw [zm, dif_pos x]
    exact ⟨(dist_triangle_left _ _ _).trans (by linarith [k a T E V u, k a T _ V x.choose_spec]), by linarith [k a T _ V x.choose_spec]⟩
theorem tight_jointHat {ι : ExponentialSizeIndexSets b} (a T : ℕ → ℝ) (V : ∀ j, ι.ι j → σ → NameSampleSpace → ℤ) : Tight (fun j => A.res (q j)) fun j y => zm 𝒮 (q j) (t j) (a j) (T j) d (V j y) := fun ε e => by
  obtain ⟨C, k⟩ := (U.atomSumsOnJointHats_holds 𝒮 b q t σ d h).1
  refine ⟨⟨(|C| + 1) / ε, by positivity⟩, k.mono fun j k y => ?_⟩
  beta_reduce
  unfold zm
  split_ifs with x
  · refine le_of_mul_le_mul_left (((k _ _ _ x.choose_spec.1).2 _).trans ?_) (show 0 < (|C| + 1) / ε by positivity)
    exact le_of_le_of_eq (by linarith [le_abs_self C]) (div_mul_cancel₀ _ e.ne').symm
  · exact ((congrArg _ (Fil.within_zero.mono (NNReal.coe_nonneg _)).clip_eq_self).trans (dist_self _)).trans_le e.le
end

end TranscendenceDegreeOne.E
