import Gln.AbelianVarieties.PadicPeriodBound.JetModuleSystems.Parts.Part05

open Filter Matrix Fintype
open scoped NNReal Kronecker
noncomputable section
namespace JetModuleSystems.U
open AbcFoundations HCone HeightLimitLattices HeightLimitLattices.Gr FiniteLengthSystem JetTheory Classical
open PeriodBoundJetGap.Gap (WOn)
namespace Cu
open FiniteVariables
theorem uf {Γ : Type} {i i' : Fintype Γ} {E : NameSampleSpace → Γ} (h : @JetTheory.Unif Γ i E) : @JetTheory.Unif Γ i' E := by convert h
theorem unif_res {R σ σ' : Type} [CommRing R] {i : Fintype (σ → R)} {i' : Fintype (σ' → R)} {E : NameSampleSpace → σ → R} (h : JetTheory.Unif E) {e : σ' → σ}
    (k : Function.Injective e) : JetTheory.Unif fun ω a => E ω (e a) :=
  h.comp (balanced_hom (LinearMap.funLeft R R e).toAddMonoidHom k.surjective_comp_right)
variable {τ μ : Type} [Fintype τ] [Fintype μ] {𝓜 : Finset (τ → ℕ)} {𝓝 : Finset (μ → ℕ)}
theorem term {R : Type} [CommRing R] {v : τ} {x : ℤ} {α m : τ → ℕ} (l : m v ≤ 1)
    (h : ∏ u, ((m u).choose (α u) : R) * ((Pi.single v x : τ → ℤ) u : R) ^ (m u - α u) ≠ 0) : m = α ∨ α v = 0 ∧ m = Function.update α v 1 := by
  have k : ∀ u, α u ≤ m u ∧ (u ≠ v → m u ≤ α u) := fun u =>
    ⟨by_contra fun n => h (Finset.prod_eq_zero (Finset.mem_univ u) (by simp [Nat.choose_eq_zero_of_lt (not_le.1 n)])),
      fun e => by_contra fun n => h (Finset.prod_eq_zero (Finset.mem_univ u) (by simp [e, Nat.sub_ne_zero_of_lt (not_le.1 n)]))⟩
  have := (k v).1
  by_cases e : m v = α v
  · exact .inl (funext fun u => if n : u = v then n ▸ e else le_antisymm ((k u).2 n) (k u).1)
  · exact .inr ⟨by omega, Function.eq_update_iff.2 ⟨by omega, fun u n => le_antisymm ((k u).2 n) (k u).1⟩⟩
theorem tay0 {R : Type} [CommRing R] {v : τ} (l : ∀ m ∈ 𝓜, m v ≤ 1) (H : 𝓜 → R) (x : ℤ) {α : 𝓜} (n : ¬(α.1 v = 0 ∧ Function.update α.1 v 1 ∈ 𝓜)) :
    tay H (Pi.single v x) α = H α := by
  rw [tay, Fintype.sum_eq_single α fun m e => by_contra fun z => (term (l _ m.2) (left_ne_zero_of_mul z)).elim (fun k => e (Subtype.ext k))
    fun k => n ⟨k.1, k.2 ▸ m.2⟩]
  simp
theorem tay1 {R : Type} [CommRing R] {v : τ} (l : ∀ m ∈ 𝓜, m v ≤ 1) (H : 𝓜 → R) (x : ℤ) {α α' : 𝓜} (n : α.1 v = 0) (n' : α'.1 = Function.update α.1 v 1) :
    tay H (Pi.single v x) α = H α + x * H α' := by
  rw [tay, Fintype.sum_eq_add α α' (fun e => by have := congrFun n' v; simp [← e, n] at this) fun m e => by_contra fun z =>
    (term (l _ m.2) (left_ne_zero_of_mul z)).elim (fun k => e.1 (Subtype.ext k)) fun k => e.2 (Subtype.ext (k.2.trans n'.symm)),
    Fintype.prod_eq_single (f := fun u => ((α'.1 u).choose (α.1 u) : R) * _) v fun u e => by simp [n', e]]
  simp [n, n']

variable {p w : ℕ} [Fact p.Prime] [NeZero p] {W : ResData p} {𝒥 : Jets W w (1 / 8) (AbuttingWindows p)} {a b ε : ℝ} {ν i j : ℕ}
omit [NeZero p] in
theorem ch (h : ν < p) (c : ℕ) (c0 : 0 < c) (l : c ≤ ν) : (c : AlgebraicClosure (ZMod p)) ≠ 0 := fun e =>
  Nat.not_dvd_of_pos_of_lt c0 (l.trans_lt h) ((CharP.cast_eq_zero_iff _ p c).1 e)
variable (T : OneLevelFiltrationLaws W) (Z : ZtLaws 𝒥 a b) (lo : IsLowerSet (𝓜 : Set (τ → ℕ))) {G : NameSampleSpace → 𝓜 → ZMod (p ^ w)} (u : JetTheory.Unif G) (jw : j ≤ w)
include Z lo u jw
theorem norm_polyJetSum_sq_le (s) : nrm (zj 𝒥 a b j G s) ^ 2 ≤ (j * (card τ + 1) ^ (j - 1) : ℕ) * Real.log p :=
  (Z.nrm_le _ _ (uf (Z.jet G j s s lo u jw).1)).1.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.2 (dep_le j)) (Real.log_natCast_nonneg p))
include T
theorem polyJetSum_moduleCurveBound_of_line (h : ν < p) (L : ∀ s v, LineIntervalCondition (fun x => zj 𝒥 a b j G (Function.update s v x)) ν i ε) {r : ℝ} (r0 : 0 < r) :
    Cv2 (zj 𝒥 a b j G) ν i (2 * card τ * ε + 32 * ((j * (card τ + 1) ^ (j - 1) : ℕ) * Real.log p) / r) r := fun m m' θ η bj tw => by
  obtain ⟨c, hc⟩ := res2 T (R := ⟨r / 4, by positivity⟩) (ch h) (fun s s' e => (Z.jet G j s s' lo u jw).2.2 fun v =>
    (algebraMap (ZMod p) (AlgebraicClosure (ZMod p))).injective (by simpa using e v)) L (fun s =>
    ((Z.nrm_le _ _ (uf (Z.jet G j s s lo u jw).1)).2.2.2 _ (show (0 : ℝ) < r / 4 by positivity)).trans (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (norm_polyJetSum_sq_le Z lo u jw s) zero_le_four) (NNReal.coe_nonneg _))) m m' θ η bj tw
  have u' := (Z.jet G j c c lo u jw).1
  obtain ⟨g, hg⟩ := conj' u'.1 u.1 (sameLaw_of_unif u' u)
  have e : ∀ s, g • zj 𝒥 a b j G (s + c) = zj 𝒥 a b j G s := fun s => by
    rw [(Z.jet G j s c lo u jw).2.1]
    exact (Z.eqv _ _ g (uf (Z.jet _ j s s lo u' jw).1)).trans (congrArg (zj 𝒥 a b j · s) hg)
  rw [← familyDist_renaming_smul T bj g] at hc
  simp only [e] at hc
  generalize (_ * Real.log p) = B at hc ⊢
  exact hc.trans_eq (show _ + 2 * (4 * B / (r / 4)) + 4 * (r / 4) * _ = _ by rw [div_div_eq_mul_div]; ring)
theorem polyJetSum_line_of_multilinear (h : ν < p) (e0 : 0 ≤ ε) (L : ∀ j ≤ w, ∀ E E' : NameSampleSpace → ZMod (p ^ w), JetTheory.Unif (pair E E') →
    LineIntervalCondition (fun s => zt 𝒥 a b ![j, j - 1] ![fun ω => E ω + s * E' ω, E']) ν i ε) (s v) (l : ∀ m ∈ 𝓜, m v ≤ 1) :
    LineIntervalCondition (fun x => zj 𝒥 a b j G (Function.update s v x)) ν i (((card τ + 1) ^ w : ℕ) * ε) := by
  obtain ⟨S, c, k⟩ := few τ w
  have u' := (Z.jet G j (Function.update s v 0) s lo u jw).1
  have e : ∀ x, zj 𝒥 a b j G (Function.update s v x) = _ := fun x =>
    ((congrArg _ (funext fun y => by by_cases n : y = v <;> simp [n])).trans (Z.jet G j (Pi.single v x) (Function.update s v 0) lo u jw).2.1).trans
      (Z.fib (fun α : 𝓜 => Function.update α.1 v 0) S _ _ (uf (Z.jet _ j _ s lo u' jw).1) fun α n => k _
        ((Finset.sum_le_sum (g := α.1) fun y _ => by by_cases n : y = v <;> simp [n]).trans (by omega)))
  simp only [e]
  clear e
  obtain ⟨H, hH⟩ : ∃ H : NameSampleSpace → _, ∀ ω, tay (G ω) (Function.update s v 0) = H ω := ⟨_, fun _ => rfl⟩
  simp only [hH] at u' ⊢
  intro B _ _ _ N y hN
  refine (familyDist_finsetBoxSum_le T (th_bij (ch h) y N) S _ _ fun β _ => ?_).trans (mul_le_mul_of_nonneg_right (Nat.cast_le.2 c) e0)
  by_cases q : ∃ α α' : 𝓜, α.1 = β ∧ α.1 v = 0 ∧ α'.1 = Function.update α.1 v 1
  · obtain ⟨α, α', rfl, n, n'⟩ := q
    have ne : α ≠ α' := fun e => by have := congrFun n' v; simp [← e, n] at this
    have f0 : Function.update α.1 v 0 = α.1 := Function.update_eq_self_iff.2 n.symm
    let e : Fin 2 ↪ {γ : 𝓜 // Function.update γ.1 v 0 = α.1} := ⟨![⟨α, f0⟩, ⟨α', by rw [n', Function.update_idem, f0]⟩],
      injective_pair_iff_ne.2 fun x => ne (congrArg Subtype.val x)⟩
    have E : ∀ x : ℤ, zt 𝒥 a b (fun γ : {γ : 𝓜 // Function.update γ.1 v 0 = α.1} => j - ∑ u, γ.1.1 u) (fun γ ω => tay (H ω) (Pi.single v x) γ.1) =
        zt 𝒥 a b ![j - ∑ u, α.1 u, j - ∑ u, α.1 u - 1] ![fun ω => H ω α + x * H ω α', fun ω => H ω α'] := fun x => by
      rw [Z.sub e _ _ (unif_res (Z.jet _ j _ s lo u' jw).1 Subtype.val_injective) fun γ _ => ?_]
      · congr 1 <;> funext r <;> fin_cases r
        · rfl
        · have := Finset.sum_update_of_mem (Finset.mem_univ v) α.1
          change j - ∑ u, α'.1 u = j - ∑ u, α.1 u - 1
          rw [n', this, ← congrArg (∑ u, · u) f0, this]; omega
        · exact funext fun ω => tay1 l _ x n n'
        · exact funext fun ω => tay0 l _ x fun k => by have : α'.1 v = 0 := k.1; simp [n'] at this
      · have g := γ.2
        rcases Nat.le_one_iff_eq_zero_or_eq_one.1 (l _ γ.1.2) with t | t
        · exact ⟨0, Subtype.ext (Subtype.ext (g.symm.trans (Function.update_eq_self_iff.2 t.symm)))⟩
        · exact ⟨1, Subtype.ext (Subtype.ext (n'.trans ((congrArg (Function.update · v 1) g.symm).trans ((Function.update_idem ..).trans (Function.update_eq_self_iff.2 t.symm)))))⟩
    refine le_of_eq_of_le (congrArg₂ (DD _) (funext fun x => by convert E _) (funext fun x => by convert E _)) ?_
    exact L _ (by omega) _ _ (unif_equiv (unif_res (i' := inferInstance) u' (injective_pair_iff_ne.2 ne)) (finTwoArrowEquiv _)) B N y hN
  · have E : ∀ (x : ℤ) (γ : {γ : 𝓜 // Function.update γ.1 v 0 = β}) ω, tay (H ω) (Pi.single v x) γ.1 = H ω γ.1 := fun x γ ω =>
      tay0 l _ x fun k => q ⟨γ.1, ⟨_, k.2⟩, (Function.update_eq_self_iff.2 k.1.symm).symm.trans γ.2, k.1, rfl⟩
    simp only [E]
    exact (matrixDistance_const T (th_bij (ch h) y N) _).trans_le e0
end Cu

end JetModuleSystems.U
