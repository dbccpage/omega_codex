import Gln.AbelianVarieties.PadicPeriodBound.JetModuleSystems.JetLines.Multilinear

open Filter Matrix Fintype
open scoped NNReal Kronecker
noncomputable section
namespace JetModuleSystems.U
open AbcFoundations HCone HeightLimitLattices HeightLimitLattices.Gr FiniteLengthSystem JetTheory Classical
open PeriodBoundJetGap.Gap (WOn)
namespace Cu
open FiniteVariables
variable {τ μ : Type} [Fintype τ] [Fintype μ] {𝓜 : Finset (τ → ℕ)} {𝓝 : Finset (μ → ℕ)}
variable {p w : ℕ} [Fact p.Prime] [NeZero p] {W : ResData p} {𝒥 : Jets W w (1 / 8) (AbuttingWindows p)} {a b ε : ℝ} {ν i j : ℕ}
variable (T : OneLevelFiltrationLaws W) (Z : ZtLaws 𝒥 a b) (lo : IsLowerSet (𝓜 : Set (τ → ℕ))) {G : NameSampleSpace → 𝓜 → ZMod (p ^ w)} (jw : j ≤ w)
section
variable (lo' : IsLowerSet (𝓝 : Set (μ → ℕ))) {v : μ → τ} {k : μ → ℕ} (k0 : ∀ u, k u ≠ 0) {r : 𝓝 → 𝓜} (hr : ∀ I, (r I).1 = wt v k I) {σ : 𝓜 → 𝓝}
  (hσ : ∀ α, r (σ α) = α) (hd : ∀ α, j - ∑ u, (σ α).1 u = j - ∑ u, α.1 u)
include Z lo jw lo' k0 hr hσ hd
theorem pr_eq {F : NameSampleSpace → 𝓝 → ZMod (p ^ w)} (u : JetTheory.Unif F) (e : ∀ ω, G ω = fun m => ∑ I with r I = m, F ω I) (s : τ → ℤ) :
    prZ G (zj 𝒥 a b j F fun u => s (v u) ^ k u) = zj 𝒥 a b j G s := by
  obtain ⟨u', t⟩ := Z.tri (fun I : 𝓝 => j - ∑ u, I.1 u) _ (fun I => if σ (r I) = I then 1 + ((Finset.univ.sup fun α : 𝓜 => ∑ x, α.1 x) - ∑ x, (r I).1 x) else 0) 1
    (fun I I' => if σ (r I) = I ∧ I' ≠ I then (YY v k _ s I').coeff (fs (r I)) else 0) (uf (Z.jet F j (fun u => s (v u) ^ k u) 0 lo' u jw).1)
    (fun _ => (Nat.sub_le _ _).trans jw) fun I I' n => by
      obtain ⟨⟨c, c'⟩, n⟩ := ite_ne_right_iff.1 n
      obtain ⟨g, g'⟩ : ∑ u, I'.1 u ≤ ∑ x, (r I).1 x ∧ (r I).1 ≤ wt v k I' := (parts_lemma81 v k k0 s I').1 _ (MvPolynomial.mem_support_iff.2 n)
      refine ⟨?_, .inl (by have := hd (r I); rw [c] at this; omega)⟩
      rw [if_pos c]
      split_ifs with q
      · rw [← hr] at g'
        obtain ⟨-, x, l⟩ := Pi.lt_def.1 (lt_of_le_of_ne g' fun e => c' (by rw [← q, ← Subtype.ext e, c]))
        have := Finset.sum_lt_sum (fun x _ => g' x) ⟨x, Finset.mem_univ _, l⟩
        have : ∑ x, (r I').1 x ≤ _ := Finset.le_sup (f := fun α : 𝓜 => ∑ x, α.1 x) (Finset.mem_univ (r I'))
        omega
      · omega
  rw [zj, ← t]
  refine (show ∀ E : 𝓝 → NameSampleSpace → _, JetTheory.Unif (fun ω α => E α ω) → (∀ α ω, E (σ α) ω = tay (G ω) s α) →
    prZ G (zt 𝒥 a b (fun I : 𝓝 => j - ∑ u, I.1 u) E) = zj 𝒥 a b j G s from fun E u' f => ?_) _ (uf u') fun α ω => ?_
  swap
  · have := (parts_lemma81 (R := ZMod (p ^ w)) v k k0 s (σ α)).2
    rw [← hr, hσ] at this
    rw [eq_comm, e, tay_push v k lo lo' r hr, ← Finset.add_sum_erase _ _ (Finset.mem_univ (σ α)), this, ← Finset.filter_ne', Finset.sum_filter]
    simp [hσ]
  rw [Z.proj _ E (fun I => σ (r I) = I) G (uf u') (fun I c ω ω' q => by rw [← c, f, f, q]) ((unif_pair_iff.1 (unif_equiv u'
    (Equiv.piEquivPiSubtypeProd (fun I => σ (r I) = I) _))).2.2.symm.mono (fun _ _ q => q) fun ω ω' q => tay_inj lo (s := s) (funext fun α => by
      rw [← f, ← f]; exact congrFun q ⟨σ α, congrArg σ (hσ α)⟩)),
    Z.sub ⟨σ, Function.LeftInverse.injective hσ⟩ _ _ (uf u') fun I n => by exact ⟨r I, by_contra fun q => n (if_neg q)⟩]
  exact congrArg₂ _ (funext fun α => (if_pos (congrArg σ (hσ α))).trans (hd α)) (funext fun α => funext (f α))
include T
theorem parts_lemma70 (u : JetTheory.Unif G) {D ν' : ℕ} {R : ℝ} (hk : ∀ u, k u ≤ D) (l : card μ * (ν' * D) ≤ ν)
    (h : ∀ F : NameSampleSpace → 𝓝 → ZMod (p ^ w), JetTheory.Unif F → Cv2 (zj 𝒥 a b j F) ν' i ε R) : Cv2 (zj 𝒥 a b j G) ν i ε R := fun m m' θ η bj tw => by
  obtain ⟨I, hI⟩ := u.1
  obtain ⟨Y, J, d, uY, hJ⟩ := exists_fresh (𝓝 → ZMod (p ^ w)) I
  replace hJ := dependsOn_of_is hJ
  let Φ : (𝓜 → ZMod (p ^ w)) × (𝓝 → ZMod (p ^ w)) →+ (𝓝 → ZMod (p ^ w)) := .mk' (fun x I => x.2 I + if σ (r I) = I then x.1 (r I) - ∑ I' with r I' = r I, x.2 I' else 0)
    fun x y => funext fun I => by simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply, Finset.sum_add_distrib]; split_ifs <;> ring
  have uF := (unif_pair_iff.2 ⟨u, uY, indep_of_disjoint hI hJ d⟩).comp (balanced_hom Φ fun F => ⟨(fun m => ∑ I with r I = m, F I, F), funext fun I => by simp [Φ]⟩)
  have e := pr_eq Z lo jw lo' k0 hr hσ hd (G := G) uF fun ω => funext fun m => by
    simp only [Φ, Function.comp, AddMonoidHom.mk'_apply, Finset.sum_add_distrib]
    rw [Finset.sum_eq_single_of_mem (f := fun I => ite _ _ _) (σ m) (by simp [hσ]) fun I c n => if_neg (by rw [(Finset.mem_filter.1 c).2]; exact n.symm)]
    simp [hσ]
  have f := fun s => And.intro ((Z.nrm_le (fun I : 𝓝 => j - ∑ u, I.1 u) _ (uf (Z.jet _ j s s lo' uF jw).1)).2.2.1.2.mono (Z' := pair G Y)
    fun ω ω' q => congrArg (fun x => tay (Φ x) s) q) (norm_polyJetSum_sq_le Z lo' uF jw s)
  simp only [← e]
  exact (familyDist_proj_le T bj d hI hJ (fun _ => f _) fun _ => f _).trans (h _ uF (pull m v k) (pull m' v k) θ η bj (tw_pull v hk l tw))
end
include T Z lo jw
theorem cv_one (u : JetTheory.Unif G) {D n ν' c : ℕ} {R : ℝ} (hD : ∀ m ∈ 𝓜, ∀ v, m v < 2 ^ n) (hn : 2 ^ n ≤ D) (hc : c = card τ * (w + n)) (l : c * (ν' * D) ≤ ν)
    (h : ν' < p) (e0 : 0 ≤ ε) (L : ∀ j ≤ w, ∀ E E' : NameSampleSpace → ZMod (p ^ w), JetTheory.Unif (pair E E') →
    LineIntervalCondition (fun s => zt 𝒥 a b ![j, j - 1] ![fun ω => E ω + s * E' ω, E']) ν' i ε) (R0 : 0 < R) :
    Cv2 (zj 𝒥 a b j G) ν i (2 * c * (((c + 1) ^ w : ℕ) * ε) + 32 * ((j * (c + 1) ^ (j - 1) : ℕ) * Real.log p) / R) R := by
  obtain rfl : c = card (τ × (Fin w ⊕ Fin n)) := by simp [hc]
  let 𝓝 := (piFinset fun _ : τ × (Fin w ⊕ Fin n) => Finset.range 2).filter fun I => wt Prod.fst (fun u => kw w n u.2) I ∈ 𝓜
  have mem : ∀ I, I ∈ 𝓝 ↔ (∀ u, I u < 2) ∧ wt Prod.fst (fun u => kw w n u.2) I ∈ 𝓜 := fun I => by simp only [𝓝, Finset.mem_filter, mem_piFinset, Finset.mem_range]
  have lo' : IsLowerSet (𝓝 : Set (_ → ℕ)) := fun I I' q k => (mem _).2 ⟨fun u => (q u).trans_lt (((mem _).1 k).1 u),
    lo (Finset.sum_le_sum fun u _ x => Nat.mul_le_mul_right _ (q u)) ((mem _).1 k).2⟩
  choose d d₁ d₂ d₃ using fun (α : 𝓜) v => digits w n _ (hD _ α.2 v)
  have e : ∀ α : 𝓜, wt Prod.fst (fun u => kw w n u.2) (fun u => d α u.1 u.2) = α := fun α => funext fun x => by
    simp only [wt, Finset.sum_apply, Fintype.sum_prod_type_right, Pi.smul_apply, Pi.single_apply, smul_eq_mul, mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, if_true, d₂]
  have k0 : ∀ u, kw w n u ≠ 0 := by rintro (u | u) <;> simp [kw]
  refine parts_lemma70 T Z lo jw lo' (fun u => k0 u.2) (r := fun I => ⟨_, ((mem _).1 I.2).2⟩) (fun _ => rfl)
    (σ := fun α => ⟨_, (mem _).2 ⟨fun u => d₁ α u.1 u.2, e α ▸ α.2⟩⟩) (fun α => Subtype.ext (e α)) (fun α => ?_) u (fun u => le_trans ?_ hn) l fun F uF =>
    polyJetSum_moduleCurveBound_of_line T Z lo' uF jw h (fun s v => by convert polyJetSum_line_of_multilinear T Z lo' uF jw h e0 L s v fun m k => Nat.le_of_lt_succ (((mem _).1 k).1 v)) R0
  · simp only [Fintype.sum_prod_type (f := fun u : τ × _ => d α u.1 u.2)]
    have x : ∑ x, ∑ y, d α x y ≤ ∑ x, α.1 x := Finset.sum_le_sum fun x _ => (Finset.sum_le_sum fun y _ =>
      Nat.le_mul_of_pos_right _ (Nat.pos_of_ne_zero (k0 y))).trans_eq (d₂ α x)
    by_cases q : ∀ x, α.1 x ≤ w
    · have : ∑ x, α.1 x ≤ ∑ x, ∑ y, d α x y := Finset.sum_le_sum fun x _ => (min_eq_left (q x)).ge.trans (d₃ α x)
      omega
    · obtain ⟨y, q⟩ := not_forall.1 q
      have := (d₃ α y).trans (Finset.single_le_sum (f := fun x => ∑ y, d α x y) (fun _ _ => Nat.zero_le _) (Finset.mem_univ y))
      omega
  · obtain ⟨-, u | u⟩ := u
    exacts [Nat.one_le_two_pow, Nat.pow_le_pow_right two_pos u.2.le]
end Cu

end JetModuleSystems.U
