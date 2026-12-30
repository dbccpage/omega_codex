import Gln.ArtinConjecture.AllFields.EveryField.Analysis.Series.AffinoidPoints
noncomputable section
set_option linter.unusedSectionVars false
open scoped Classical Polynomial Matrix
namespace ArtinAllFields.EF.An.RatioSeries
open ArtinSoluble ArtinSoluble.L ArtinSoluble.L.Loc Filter Topology CritCl
variable {p N : ℕ} [Fact p.Prime] {K : PField p} [FiniteDimensional ℚ_[p] K] [NeZero N] {s : Bool} {𝒱 : Weight N} {S : Finset (Emb p K)}
  {y y' : Mats K N} {w w' t : ℂ_[p]} {f : Crit K s 𝒱}

def Lam0 (y : Mats K N) : Prop := Lam y ∧ ∀ σ, y σ 0 0 = 0

theorem Lam0.zero : Lam0 (0 : Mats K N) := ⟨.zero, fun _ => rfl⟩
theorem Lam0.add (h : Lam0 y) (k : Lam0 y') : Lam0 (y + y') := ⟨h.1.add k.1, fun σ => by simp [h.2, k.2]⟩
theorem Lam0.smul (h : Lam0 y) (k : ‖t‖ ≤ 1) : Lam0 (t • y) := ⟨h.1.smul k, fun σ => by simp [h.2]⟩

variable (f w y) in
def Van : Prop := ∀ ω : AffinoidPoint K N, ω.w = w → ω.y = 1 + y → f ω = 0

theorem line (hp : 2 < p) (hw : ‖w‖ ≤ 1) (hw' : ‖w'‖ ≤ 1) (hy : Lam0 y) (hy' : Lam0 y')
    (z : ∀ᶠ n : ℕ in atTop, Van (y + (p : ℂ_[p]) ^ n • y') (w + (p : ℂ_[p]) ^ n * w') f) (ht : ‖t‖ ≤ 1) : Van (y + t • y') (w + t * w') f := by
  have (t : {t : ℂ_[p] // ‖t‖ ≤ 1}) : ∃ ω : AffinoidPoint K N, ω.w = w + t.1 * w' ∧ ω.y = 1 + (y + t.1 • y') :=
    ⟨(hy.1.add (hy'.1.smul t.2)).pt (norm_add_le_of_le₉ hw (nmul t.2 hw')), rfl, rfl⟩
  choose γ γw γy using this
  intro ω e1 e2
  obtain rfl : ω = γ ⟨t, ht⟩ := AffinoidPoint.ext (by rw [e1, γw]) (by rw [e2, γy])
  refine tate_zero (fun t h => f (γ ⟨t, h⟩)) (fun _ _ => crit_le f _) (fun ε pos => ?_) (z.mono fun n h => h _ (γw _) (γy _)) t ht
  obtain ⟨g, hg, -, l⟩ := approx f pos
  let T : Subring ({t : ℂ_[p] // ‖t‖ ≤ 1} → ℂ_[p]) := (Pi.ringHom fun t : {t : ℂ_[p] // ‖t‖ ≤ 1} => Polynomial.evalRingHom t.1).range
  suffices (fun t => g (γ t)) ∈ T from this.imp fun F e t h => by rw [show F.eval t = _ from congrFun e ⟨t, h⟩]; exact l _
  have cst (c : ℂ_[p]) : (fun _ => c) ∈ T := ⟨.C c, funext fun _ => Polynomial.eval_C⟩
  have aff (a b : ℂ_[p]) : (fun t => a + t.1 * b) ∈ T := T.add_mem (cst a) (T.mul_mem (x := (·.1)) ⟨.X, funext fun _ => Polynomial.eval_X⟩ (cst b))
  clear_value T
  have Y (σ i j) : (fun t => (γ t).y σ i j) ∈ T := by simp only [γy]; exact T.add_mem (cst ((1 : Mats K N) σ i j)) (aff (y σ i j) (y' σ i j))
  have one (t σ) : (γ t).y σ 0 0 = 1 := by simp [γy, hy.2, hy'.2]
  have pw1 (ω : AffinoidPoint K N) : pw ω.w 1 = 1 := by simpa [sub_eq_zero] using norm_weightPow_sub_one_le (t := 1) hp ω.le (by simp)
  refine ind (P := fun g => (fun t => g (γ t)) ∈ T) hg (fun n u m _ => ?_) T.zero_mem (fun _ _ => T.add_mem) fun Q a h => T.mul_mem (x := fun t => Q.aeval (γ t).w) ?_ h
  · convert T.mul_mem (T.mul_mem (T.prod_mem (t := .univ) fun σ _ => T.prod_mem (t := .univ) fun i _ => T.pow_mem (Y σ i 0) (m σ i)) (tensorHighestVector_mem_subring 𝒱 T Y u))
      (cst ((p : ℂ_[p]) ^ n)⁻¹) using 1
    ext t
    simp only [gen_eq u m, gen_zero_eq_weightPow_mul, cc, one, Finset.prod_const_one, pw1, div_eq_mul_inv, inv_one, mul_one, one_mul, Pi.mul_apply, Finset.prod_apply, Pi.pow_apply]
  · simp only [γw, Polynomial.aeval_eq_sum_range, Algebra.smul_def]
    rw [← Finset.sum_fn]
    exact T.sum_mem fun i _ => T.mul_mem (cst _) (T.pow_mem (aff w w') i)

theorem isUnit_near {F : Type} [NormedField F] [IsUltrametricDist F] {x : Matrix (Fin N) (Fin N) F} {r : ℝ} (r0 : 0 < r) (r1 : r < 1) (h : ∀ i j, ‖x i j‖ ≤ r) :
    IsUnit (1 + x) := by
  rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, Ne, ← Matrix.exists_mulVec_eq_zero_iff]
  rintro ⟨v, ne, e⟩
  rw [Matrix.add_mulVec, Matrix.one_mulVec] at e
  have : ‖x *ᵥ v‖ ≤ r * ‖v‖ := (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i =>
    IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (s := .univ) (f := fun j => x i j * v j) (by positivity) fun j _ => norm_mul_le_of_le (h i j) (norm_le_pi_norm v j)
  rw [eq_neg_of_add_eq_zero_right e, norm_neg] at this
  exact (mul_lt_of_lt_one_left (norm_pos_iff.2 ne) r1).not_ge this

theorem mats_add (x x' : Matrix (Fin N) (Fin N) K) : mats (x + x') = mats x + mats x' := funext fun σ => (embIn ℂ_[p] σ).mapMatrix.map_add x x'

theorem eq_zero' [HasQuad K] (hp : 2 < p) (a j h : ℕ)
    (z : ∀ (n : ℕ) (ω : AffinoidPoint K N), ∀ x ∈ lev K N h, ω.w = (a + p ^ j * n : ℕ) → ω.y = mats x.val → f ω = 0) : f = 0 := by
  let L : AddSubmonoid (Mats K N) :=
    { carrier := {y | (∃ x, mats x = y) ∧ ∀ σ i j, ‖y σ i j‖ ≤ (p : ℝ)⁻¹ ^ (h + 1)}
      zero_mem' := ⟨⟨0, funext fun σ => (embIn ℂ_[p] σ).mapMatrix.map_zero⟩, by simp⟩
      add_mem' := by rintro _ _ ⟨⟨x, rfl⟩, a⟩ ⟨⟨x', rfl⟩, b⟩; exact ⟨⟨_, mats_add x x'⟩, fun σ i j => norm_add_le_of_le₉ (a σ i j) (b σ i j)⟩ }
  let Good (y : Mats K N) : Prop := Lam0 y ∧ ∀ w, ‖w‖ ≤ 1 → ∀ x ∈ L, Lam0 x → Van (y + x) w f
  have G0 : Good 0 := by
    refine ⟨.zero, ?_⟩
    rintro w hw _ ⟨⟨x, rfl⟩, b⟩ lam
    have b' (i j) : ‖x i j‖ ≤ (p : ℝ)⁻¹ ^ (h + 1) := (norm_embedding₂ K.val _).ge.trans (b K.val i j)
    obtain ⟨u, hu⟩ := isUnit_near (F := K) (inv_prime_pow_pos₂ p _) (inv_prime_pow_succ_lt_one p h) b'
    have na : ‖(a : ℂ_[p])‖ ≤ 1 := IsUltrametricDist.norm_natCast_le_one _ _
    have := line (f := f) hp na norm_one.le lam .zero (eventually_atTop.2 ⟨j, fun n le ω e1 e2 => z (p ^ (n - j)) ω u (mem_lev.2 ?_) ?_ ?_⟩) (norm_sub_le_of_le₅ hw na)
    · simpa using this
    · rwa [hu, add_sub_cancel_left]
    · rw [e1, pow_mul_pow_sub _ le]; simp
    · rw [e2, hu, mats_add, smul_zero, add_zero, show mats (1 : Matrix (Fin N) (Fin N) K) = 1 from funext fun σ => (embIn ℂ_[p] σ).mapMatrix.map_one]
  let Dir : AddSubmonoid (Mats K N) :=
    { carrier := {b | ∀ t : ℂ_[p], ‖t‖ ≤ 1 → ∀ y, Good y → Good (y + t • b)}
      zero_mem' := fun t _ y h => by rwa [smul_zero, add_zero]
      add_mem' := fun a b t ht y h => by rw [smul_add, ← add_assoc]; exact b t ht _ (a t ht _ h) }
  have DL (b) (m : b ∈ L) (l : Lam0 b) : b ∈ Dir := fun t ht y g => ⟨g.1.add (l.smul ht), fun w hw x mx lx => by
    have := line (f := f) (w' := 0) hp hw (by simp) (g.1.add lx) l (.of_forall fun n => ?_) ht
    · rwa [mul_zero, add_zero, add_right_comm] at this
    rw [mul_zero, add_zero, add_assoc]
    exact g.2 w hw _ (L.add_mem mx (by rw [← Nat.cast_pow, Nat.cast_smul_eq_nsmul]; exact L.nsmul_mem m _)) (lx.add (l.smul (norm_prime_pow_le_one p n)))⟩
  let E (i j : Fin N) : (Emb p K → ℂ_[p]) →ₗ[ℂ_[p]] Mats K N := (p : ℂ_[p]) ^ (h + 1) • (Matrix.singleLinearMap ℂ_[p] i j).compLeft _
  have hE (i j c σ a b) : E i j c σ a b = (p : ℂ_[p]) ^ (h + 1) * if i = a ∧ j = b then c σ else 0 := rfl
  clear_value E
  have DE (i j) (ne : ¬(i = 0 ∧ j = 0)) (c) (m : c ∈ small K) : E i j c ∈ Dir := by
    induction m using Submodule.span_induction with
    | zero => rw [map_zero]; exact Dir.zero_mem
    | add _ _ _ _ a b => rw [map_add]; exact Dir.add_mem a b
    | smul a c _ k => intro t ht; rw [show a • c = a.1 • c from rfl, map_smul, smul_smul]; exact k _ (nmul ht a.2)
    | mem c k =>
      have m : c ∈ small K := Submodule.subset_span k
      have le (σ a b) : ‖E i j c σ a b‖ ≤ (p : ℝ)⁻¹ ^ (h + 1) := by
        rw [hE]; exact nmul (norm_prime_pow_padicComplex₂ _).le (by split_ifs; exacts [(norm_small m σ).le, by simp])
      refine DL _ ⟨?_, le⟩ ⟨⟨fun σ a b => (le σ a b).trans (inv_prime_pow_le_one₂ p _), fun a => ?_⟩, fun σ => by rw [hE, if_neg ne, mul_zero]⟩
      · obtain ⟨z, -, rfl⟩ := k
        refine ⟨.of fun a b => (p : K) ^ (h + 1) * if i = a ∧ j = b then z else 0, ?_⟩
        ext σ a b
        simp only [hE, mats, Matrix.map_apply, Matrix.of_apply, map_mul, map_pow, map_natCast, apply_ite (embIn ℂ_[p] σ), map_zero]
      · simp only [hE]
        exact WeightCharacter.small_smul (norm_prime_pow_le_one p _) (by split_ifs; exacts [m, (small K).zero_mem])
  obtain ⟨k, sm⟩ := exists_small K
  have all (y : Mats K N) (l : Lam0 y) (w) (hw : ‖w‖ ≤ 1) : Van y w f := by
    have D : (p : ℂ_[p]) ^ (h + 1 + k) • y ∈ Dir := by
      rw [show (p : ℂ_[p]) ^ (h + 1 + k) • y = ∑ i, ∑ j, E i j fun σ => (p : ℂ_[p]) ^ k * y σ i j by
        ext σ a b; simp [Matrix.sum_apply, hE, ite_and, pow_add _ (h + 1), mul_assoc]]
      refine Dir.sum_mem fun i _ => Dir.sum_mem fun j _ => ?_
      by_cases c : i = 0 ∧ j = 0
      · simp only [c, l.2, mul_zero, ← Pi.zero_def, map_zero]; exact Dir.zero_mem
      · exact DE i j c _ (sm _ fun σ => nmul (norm_prime_pow_padicComplex₂ k).le (l.1.le σ i j))
    have := line (f := f) (w' := 0) hp hw (by simp) .zero l (eventually_atTop.2 ⟨h + 1 + k, fun n le => ?_⟩) norm_one.le
    · simpa using this
    simpa [smul_smul, pow_sub_mul_pow _ le] using (D _ (norm_prime_pow_le_one p (n - (h + 1 + k))) 0 G0).2 w hw 0 L.zero_mem .zero
  ext ω
  have y0 (σ) := (y_spec ω σ).1
  have l : Lam0 ((fun σ => .of fun i j => ω.y σ i j / ω.y σ 0 0) - 1 : Mats K N) :=
    ⟨⟨fun σ i j => norm_sub_le_of_le₅ (div_le ω σ i j) (none_le i j), cc_small ω⟩, by simp [y0]⟩
  rw [Crit.apply_mul hp f (ω := l.1.pt ω.le) (ω' := ω) (b := fun σ => .diagonal fun _ => ω.y σ 0 0) (fun _ => Matrix.blockTriangular_diagonal _) rfl
    (by ext σ i j; simp [Lam.pt, y0]), all _ l _ ω.le (l.1.pt ω.le) rfl rfl, mul_zero, Crit.zero_apply]
end ArtinAllFields.EF.An.RatioSeries
