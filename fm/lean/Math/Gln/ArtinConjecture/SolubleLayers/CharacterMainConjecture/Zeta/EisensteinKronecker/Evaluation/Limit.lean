import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.Zeta.EisensteinKronecker.Evaluation.Staircases

noncomputable section
namespace ArtinSoluble.C.Zeta.EisensteinKronecker.Evaluation₆
open Z.K Filter Topology
open scoped List Nat
variable {p : ℕ} [hp : Fact p.Prime] {d : ℕ}

theorem norm_nat (n : ℕ) : ‖(n : ℂ_[p])‖ = ‖(n : ℚ_[p])‖ := by rw [← map_natCast (algebraMap ℚ_[p] ℂ_[p]), norm_algebraMap']

theorem norm_p_lt : ‖(p : ℂ_[p])‖ < 1 := (norm_nat p).trans_lt Padic.norm_p_lt_one

theorem p_ne : (p : ℂ_[p]) ≠ 0 := Nat.cast_ne_zero.2 hp.out.ne_zero

theorem norm_dvd {a b : ℕ} (h : a ∣ b) : ‖(b : ℂ_[p])‖ ≤ ‖(a : ℂ_[p])‖ := by
  obtain ⟨c, rfl⟩ := h
  rw [Nat.cast_mul, norm_mul]; exact mul_le_of_le_one_right (norm_nonneg _) (IsUltrametricDist.norm_natCast_le_one _ _)

theorem fact_zero : Tendsto (fun j : ℕ => (j ! : ℂ_[p])) atTop (𝓝 0) := Metric.tendsto_atTop.2 fun ε h => by
  obtain ⟨k, e⟩ := exists_pow_lt_of_lt_one h (norm_p_lt (p := p))
  refine ⟨p ^ k, fun j l => ?_⟩
  rw [dist_zero_right]; exact (norm_dvd (Nat.dvd_factorial (pow_pos hp.out.pos _) l)).trans_lt (by simpa)

def HasLog (x L : ℂ_[p]) : Prop := Tendsto (fun j : ℕ => (x ^ (j !) - 1) / (j ! : ℂ_[p])) atTop (𝓝 L)

theorem HasLog.mul {x y L M : ℂ_[p]} (h : HasLog x L) (k : HasLog y M) : HasLog (x * y) (L + M) := by
  have := (h.add k).add ((Tendsto.mul h k).mul fact_zero)
  rw [mul_zero, add_zero] at this
  exact this.congr fun j => by have := j.factorial_ne_zero; field_simp; ring

theorem HasLog.prod {x L : Fin d → ℂ_[p]} (h : ∀ σ, HasLog (x σ) (L σ)) (a : Fin d → ℕ) : HasLog (∏ σ, x σ ^ a σ) (∑ σ, a σ • L σ) := by
  have (σ : Fin d) (n : ℕ) : HasLog (x σ ^ n) (n • L σ) := by
    induction n with
    | zero => simp [HasLog]
    | succ n ih => rw [pow_succ, succ_nsmul]; exact ih.mul (h σ)
  induction (Finset.univ : Finset (Fin d)) using Finset.cons_induction with
  | empty => simp [HasLog]
  | cons σ s _ ih => rw [Finset.prod_cons, Finset.sum_cons]; exact (this _ _).mul ih

def wt (a : Fin d → ℕ) (j : ℕ) : Fin d →₀ ℕ := Finsupp.equivFunOnFinite.symm fun σ => (a σ + 1) * (j !) - 1

theorem wt_succ (a : Fin d → ℕ) (j σ) : wt a j σ + 1 = (a σ + 1) * j ! := Nat.sub_add_cancel (Nat.mul_pos (Nat.succ_pos _) j.factorial_pos)

def Lim (F : (Fin d →₀ ℕ) → ℂ_[p]) (P : ℂ_[p]) : Prop := ∀ a, Tendsto (fun j => F (wt a j)) atTop (𝓝 P)

theorem lim_coord (σ : Fin d) : Lim (fun m => ((m σ + 1 : ℕ) : ℂ_[p])) 0 := fun a => by
  simpa only [wt_succ, Nat.cast_mul, mul_zero] using fact_zero.const_mul ((a σ + 1 : ℕ) : ℂ_[p])

def Res (s : Finset (Fin d)) (F : (Fin d →₀ ℕ) → ℂ_[p]) (P : ℂ_[p]) : Prop := Lim (fun m => (∏ σ ∈ s, ((m σ + 1 : ℕ) : ℂ_[p])) * F m) P

variable (p) in
def Cv (s : Finset (Fin d)) : AddSubgroup ((Fin d →₀ ℕ) → ℂ_[p]) :=
  .ofSub {F | ∃ P, Res s F P} ⟨0, 0, fun _ => by simp⟩ fun _ ⟨P, h⟩ _ ⟨Q, k⟩ =>
    ⟨P - Q, fun a => ((h a).sub (k a)).congr fun _ => by simp; ring⟩

theorem cv_mono {s t : Finset (Fin d)} (le : s ⊆ t) : Cv p s ≤ Cv p t := fun _ ⟨_, h⟩ =>
  ⟨_, fun a => ((tendsto_finset_prod (t \ s) fun σ _ => lim_coord σ a).mul (h a)).congr fun _ => by
    simp only [← mul_assoc, Finset.prod_sdiff le]⟩

def chi (x : Fin d → ℂ_[p]) (m : Fin d →₀ ℕ) : ℂ_[p] := ∏ σ, x σ ^ (m σ + 1)

theorem chi_wt (x : Fin d → ℂ_[p]) (a j) : chi x (wt a j) = (∏ σ, x σ ^ (a σ + 1)) ^ j ! := by
  simp only [chi, wt_succ, pow_mul, Finset.prod_pow]

theorem chi_mem {x L : Fin d → ℂ_[p]} (l : ∀ σ, HasLog (x σ) (L σ)) {s F} : F ∈ Cv p s → chi x * F ∈ Cv p s := fun ⟨P, h⟩ => ⟨P, fun a => by
  have := ((Tendsto.mul (HasLog.prod l fun σ => a σ + 1) fact_zero).add_const 1).mul (h a)
  rw [mul_zero, zero_add, one_mul] at this
  exact this.congr fun j => by simp [j.factorial_ne_zero, chi_wt, mul_left_comm]⟩

theorem stair_lim {x L : Fin d → Fin d → ℂ_[p]} (l : ∀ i σ, HasLog (x i σ) (L i σ)) {f : List (Fin d) → List (Fin d) → _}
    (H : ∀ J, J <+ .finRange d → ∀ s, f J s ∈ Cv p s.toFinset ∧ cob (f J) s = alt (fun i t => chi (x i) * f t s - f t s) J) {r}
    (hr : Res .univ (f [] (.finRange d)) r) :
    Lim (f (.finRange d) []) (((Fin.revPerm (n := d)).sign : ℤ) * r * (Matrix.of L).det) := by
  choose! P hP using fun J h s => show ∃ P, Res s.toFinset (f J s) P from (H J h s).1
  have step (J) (hJ : J <+ .finRange d) (σ t) (nd : (σ :: t).Nodup) : P J t = alt (fun i K => L i σ * P K (σ :: t)) J := by
    rw [List.nodup_cons] at nd
    obtain ⟨sl, hs⟩ := exists_hom (fun (F : (Fin d →₀ ℕ) → ℂ_[p]) (z : ℂ_[p]) => ∃ c, ∀ b : ℕ, Tendsto (fun j =>
      (∏ τ ∈ (σ :: t).toFinset, ((wt (Pi.single σ b) j τ + 1 : ℕ) : ℂ_[p])) * F (wt (Pi.single σ b) j) / (j ! : ℂ_[p])) atTop (𝓝 (c + b * z)))
      (fun z => by
        simp only [Pi.zero_apply, mul_zero, zero_div, tendsto_const_nhds_iff]
        exact ⟨fun ⟨c, h⟩ => by simpa using (h 1).symm.trans (h 0), by simp +contextual⟩)
      fun ⟨c, h⟩ ⟨c', k⟩ => ⟨c - c', fun b => by convert (h b).sub (k b) using 2 <;> (try rw [Pi.sub_apply]) <;> ring⟩
    have face {τ F Q} (m : τ ∈ (σ :: t).toFinset) (h : Res ((σ :: t).toFinset.erase τ) F Q) : sl F = if τ = σ then Q else 0 := by
      refine hs _ _ ⟨Q, fun b => ?_⟩
      convert (h (Pi.single σ b)).const_mul (((Pi.single σ b : Fin d → ℕ) τ + 1 : ℕ) : ℂ_[p]) using 2 with j
      · rw [← Finset.mul_prod_erase _ _ m, wt_succ, Nat.cast_mul, div_eq_iff (by simp [Nat.factorial_ne_zero])]; ring
      · split_ifs with e <;> simp [e]; ring
    have z : cob (fun t => f J (σ :: t)) t ∈ sl.ker := cob_mem fun s le len => by
      obtain ⟨τ, m, n⟩ : ∃ τ ∈ t, τ ∉ s := by
        by_contra! c
        have := (nd.2.subperm c).length_le; omega
      have ne : τ ≠ σ := by grind
      obtain ⟨Q, h⟩ := cv_mono (t := (σ :: t).toFinset.erase τ) (by intro a; simp; grind) (H J hJ (σ :: s)).1
      exact (face (by simp [m]) h).trans (if_neg ne)
    have := congrArg sl (H J hJ (σ :: t)).2
    rw [cob_cons, map_sub, z, sub_zero, face (τ := σ) (Q := P J t) (by simp) (by simpa [nd.1] using hP J hJ t), if_pos rfl, map_alt] at this
    refine this.trans (alt_congr fun i K le _ => hs _ _ ⟨(∑ τ, L i τ) * P K (σ :: t), fun b => ?_⟩)
    convert Tendsto.mul (HasLog.prod (l i) fun τ => (Pi.single σ b : Fin d → ℕ) τ + 1) (hP K (le.trans hJ) (σ :: t) (Pi.single σ b)) using 2
    · simp only [Pi.sub_apply, Pi.mul_apply, chi_wt]; ring
    · simp [add_mul, Finset.sum_add_distrib, Pi.single_apply]; ring
  have det (n) (i σ : Fin n → Fin d) (t) (hJ : .ofFn i <+ .finRange d) (nd : ((List.ofFn σ).reverse ++ t).Nodup) :
      P (.ofFn i) t = ((Matrix.of L).submatrix i σ).det * P [] ((List.ofFn σ).reverse ++ t) := by
    induction n generalizing t with
    | zero => simp
    | succ n ih =>
      rw [List.ofFn_succ (f := σ), List.reverse_cons, List.append_assoc, List.singleton_append] at nd ⊢
      rw [step _ hJ _ _ nd.of_append_right, alt_ofFn, Matrix.det_succ_column_zero, Finset.sum_mul]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [ih _ _ _ ((ofFn_sublist _ _).trans hJ) nd]
      simp [mul_assoc, Function.comp_def]
  have := det d id Fin.revPerm []
  rw [List.ofFn_id, List.append_nil, show (List.ofFn (Fin.revPerm (n := d))).reverse = .finRange d by
    rw [List.reverse_eq_iff, List.finRange_reverse, List.ofFn_eq_map]; rfl, Matrix.det_permute'] at this
  rw [mul_right_comm, tendsto_nhds_unique (hr 0) ((List.toFinset_finRange d ▸ hP [] (by simp) (.finRange d)) 0),
    ← this (.refl _) (List.nodup_finRange d)]
  simpa [Res] using hP _ (.refl _) []

end ArtinSoluble.C.Zeta.EisensteinKronecker.Evaluation₆
