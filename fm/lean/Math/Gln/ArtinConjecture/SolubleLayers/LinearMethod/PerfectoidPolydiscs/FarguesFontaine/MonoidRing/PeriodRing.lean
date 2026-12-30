import Gln.ArtinConjecture.SolubleLayers.LinearMethod.PerfectoidPolydiscs.FarguesFontaine.MonoidRing.GaussSeminormsDigitSums
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.PerfectoidPolydiscs.FarguesFontaine.MonoidRing.Completion
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.PerfectoidPolydiscs.FarguesFontaine.Defs
noncomputable section
open Filter Topology
namespace ArtinSoluble.L.BerkovichSpaces.Far.GaussMonoidRing
open C.Rec (Unif)
open C.Rec.LF (O)
variable {p : ℕ} [hp : Fact p.Prime] {K : Type} [NormedField K] [NormedAlgebra ℚ_[p] K] [FiniteDimensional ℚ_[p] K] [IsUltrametricDist K]
  (U : Unif p K) {T : Type} [NormedField T] [IsUltrametricDist T] [CharP T p] [PerfectRing T p] (ρ : O K →+* O T)
local notation "ν" => nu U ρ

theorem nu_frob (ψ : T →+* T) {L : ℝ} (hψ : ∀ x, ‖ψ x‖ = ‖x‖ ^ L.exp) (fix : ∀ o, ψ (ρ o) = ρ o) {f : R K T →ₐ[K] R K T} (hf : ∀ c, f (tm c) = tm (ψ c)) (t x) :
    ν t (f x) ≤ ν (t + L) x := le_nu fun b h => by
  obtain ⟨g, hg⟩ : ∃ g : O T →+* O T, ∀ x, g x = ψ x :=
    ⟨ψ.restrict (O T) (O T) fun x h => (hψ x).trans_le (Real.rpow_le_one (norm_nonneg _) h L.exp_pos.le), fun _ => rfl⟩
  have fix : ∀ o, g (ρ o) = ρ o := fun o => Subtype.ext ((hg _).trans (fix o))
  induction h with
  | add _ _ a b => rw [map_add]; exact (nu_add _ _).trans (max_le_max a b)
  | gen k c n y hy =>
    have m := map_mem ρ g ρ fix hy
    rw [map_mul, map_smul, hf, show f (ι y) = ι (lift sc (br.comp g.toMonoidHom) y) from ind y (by simp [hf, hg]) (by simp +contextual)]
    refine ((HasTermwiseBound.gen k (ψ c) n _ m).le t).trans ?_
    simp [wt, hψ, add_comm t, Real.exp_add, Real.rpow_mul]

theorem nu_rel (t) (c : T) (y) (h : lift ρ (.id _) y = 0) : ν t (tm c * ι y) ≤ ‖U.π‖ * ‖c‖ ^ Real.exp t := by
  simpa [wt, mul_comm] using (HasTermwiseBound.gen (U := U) (ρ := ρ) 1 c 1 y (by simp [mem_J, h])).le t

theorem nu_teichmuller_add_sub_le (t) (x y : T) : ν t (tm (x + y) - tm x - tm y) ≤ ‖U.π‖ * max (‖x‖ ^ Real.exp t) (‖y‖ ^ Real.exp t) := by
  wlog h : ‖y‖ ≤ ‖x‖ generalizing x y
  · rw [add_comm, sub_right_comm, max_comm]; exact this y x (le_of_not_ge h)
  obtain ⟨a, rfl⟩ : ∃ a : O T, x * a = y := ⟨⟨y / x, C.Rec.LF.mem_O.2 (by rw [norm_div]; exact div_le_one_of_le₀ h (norm_nonneg _))⟩,
    mul_div_cancel_of_imp' fun e => by simpa [e] using h⟩
  refine le_trans ?_ ((nu_rel U ρ t x (br (1 + a) - 1 - br a) (by simp)).trans (by gcongr; exact le_max_left _ _))
  rw [← mul_one_add]; simp [mul_sub]

variable {U ρ} (X : SeminormFamilyCompletion (sem U ρ))

theorem N_j (t x) : X.N t (X.j x) = ν t x := X.N_j t x

theorem denseRange_dig : DenseRange fun x : {x : R K T // IsDigitSum U x} => X.j x := Dense.of_closure (X.dense.mono (Set.range_subset_iff.2 fun x => by
  obtain ⟨D, h1, h2⟩ := approx U ρ x
  exact mem_closure_of_tendsto (X.tendsto (fun n => X.j (D n)) _ (by simpa only [← map_sub, N_j] using h2)) (.of_forall fun n => ⟨⟨_, h1 n⟩, rfl⟩)))

theorem N_mul (t x y) : X.N t (x * y) = X.N t x * X.N t y := by
  have := X.cont t
  refine (denseRange_dig X).induction_on₂ (isClosed_eq (by fun_prop) (by fun_prop)) (fun x y => ?_) x y
  simp only [← X.j.map_mul, N_j]
  obtain ⟨_, _, a, -, h⟩ := x.2.lead ρ t
  obtain ⟨_, _, b, k, -⟩ := y.2.lead ρ t
  exact nu_mul_le.antisymm (by rw [a, b]; exact h _ _ (wt_cont _ _) k)

theorem N_max {a b t} (h : t ∈ Set.Icc a b) (x) : X.N t x ≤ max (X.N a x) (X.N b x) := by
  refine (denseRange_dig X).induction_on x (isClosed_le (X.cont t) ((X.cont a).max (X.cont b))) fun x => ?_
  obtain ⟨k, c, e, le, -⟩ := x.2.lead ρ t
  simp only [N_j, e]
  refine le_max_iff.2 ((le_total ‖c‖ 1).imp ?_ ?_) <;> refine fun l => le_trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg k)) (le _)
  exacts [Real.rpow_le_rpow_of_exponent_ge' (norm_nonneg _) l a.exp_pos.le (Real.exp_le_exp.2 h.1), Real.rpow_le_rpow_of_exponent_le l (Real.exp_le_exp.2 h.2)]

theorem N_zero {s x} (h : X.N s x = 0) : x = 0 := by
  suffices ∀ t, X.N t x = 0 from tendsto_nhds_unique (X.tendsto (fun _ => 0) x (by simp [this])) tendsto_const_nhds
  intro t
  obtain ⟨n, hn⟩ := exists_nat_gt (s.exp / t.exp)
  have n0 : (0 : ℝ) < n := lt_trans (by positivity) hn
  rw [div_lt_iff₀ t.exp_pos] at hn
  obtain ⟨u, hu⟩ : ∃ u : ℝ, u.exp = ((n + 1) * t.exp - s.exp) / n := ⟨_, Real.exp_log (div_pos (by linarith [t.exp_pos]) n0)⟩
  have : X.N t x ^ (n + 1) ≤ X.N s x * X.N u x ^ n := by
    refine (denseRange_dig X).induction_on x (isClosed_le ((X.cont t).pow _) ((X.cont s).mul ((X.cont u).pow _))) fun x => ?_
    obtain ⟨k, c, e, le, -⟩ := x.2.lead ρ t
    simp only [N_j, e]
    refine le_of_eq_of_le ?_ (mul_le_mul (le s) (pow_le_pow_left₀ (wt_nonneg ..) (le u) n) (pow_nonneg (wt_nonneg ..) _) nu_nonneg)
    simp only [wt, mul_pow, ← Real.rpow_mul_natCast (norm_nonneg c)]
    rw [show t.exp * (n + 1 : ℕ) = s.exp + u.exp * n by rw [hu]; push_cast; field_simp; ring, Real.rpow_add' (norm_nonneg _) (by positivity)]; ring
  rw [h, zero_mul] at this
  exact eq_zero_of_pow_eq_zero (this.antisymm (by positivity))

variable (U)
theorem pow_r (r : O K →+* T) (o) : r o ^ p ^ U.f = r o := by
  obtain ⟨d, h⟩ := ϖ_dvd U ((C.Rec.LF.residue_eq_zero (o ^ p ^ U.f - o)).1 (by rw [map_sub, map_pow, pow_res, sub_self]))
  have z := ((mem_J r).1 (ϖ_mem U r (by simp))).eq_zero
  rw [lift_sc] at z; simpa [z, sub_eq_zero] using congrArg r h

theorem exists_frob : ∃ φ : X.B ≃+* X.B, (∀ k : K, φ (X.j (algebraMap _ _ k)) = X.j (algebraMap _ _ k)) ∧ (∀ x, φ (X.j (tm x)) = X.j (tm (x ^ p ^ U.f))) ∧
    ∀ t w, X.N t (φ w) = X.N (t + Real.log (p ^ U.f)) w := by
  obtain ⟨ψ, hψ⟩ : ∃ ψ : T ≃+* T, ∀ x, x ^ p ^ U.f = ψ x := ⟨iterateFrobeniusEquiv T p U.f, fun _ => rfl⟩
  have nm : ∀ x, ‖ψ x‖ = ‖x‖ ^ (Real.log (p ^ U.f)).exp := fun x => by
    rw [Real.exp_log (by have := hp.out.pos; positivity), ← hψ, norm_pow]; norm_cast
  generalize Real.log _ = L at *
  have fix : ∀ o, ψ (ρ o) = ρ o := fun o => (hψ _).symm.trans (pow_r U ((O T).subtype.comp ρ) o)
  obtain ⟨f, hf⟩ := exists_hom (K := K) ((tm (K := K)).comp ψ.toMonoidHom)
  obtain ⟨g, hg⟩ := exists_hom (K := K) ((tm (K := K)).comp ψ.symm.toMonoidHom)
  have inv : ∀ x, f (g x) = x ∧ g (f x) = x := fun x => by obtain ⟨n, k, a, rfl⟩ := exists_sum x; simp [hf, hg]
  have l1 := nu_frob U ρ ψ.toRingHom nm fix hf
  have l2 := nu_frob U ρ ψ.symm.toRingHom (L := -L) (ψ.surjective.forall.2 fun x => by simp [nm, Real.exp_neg]) (fun o => ψ.symm_apply_eq.2 (fix o).symm) hg
  obtain ⟨F, cF, hF⟩ := X.endo f.toRingHom _ l1
  obtain ⟨G, cG, hG⟩ := X.endo g.toRingHom _ l2
  refine ⟨.ofBijective F (Function.bijective_iff_has_inverse.2 ⟨G, fun x => ?_, fun x => ?_⟩), fun k => (hF _).trans (by simp), fun x => (hF _).trans (by simp [hf, ← hψ]),
    fun t x => show X.N t (F x) = _ from ?_⟩
  · exact X.dense.induction_on x (isClosed_eq (cG.comp cF) continuous_id) (by simp [hF, hG, inv])
  · exact X.dense.induction_on x (isClosed_eq (cF.comp cG) continuous_id) (by simp [hF, hG, inv])
  refine X.dense.induction_on x (isClosed_eq ((X.cont _).comp cF) (X.cont _)) fun x => ?_
  rw [hF, N_j, N_j]; exact (l1 t x).antisymm (by simpa [inv] using l2 (t + L) (f x))

set_option maxHeartbeats 800000 in
theorem exists_per (r : O K →+* T) : ∃ P : Per U r, ∀ (Ω : Type) [NormedField Ω] [IsUltrametricDist Ω] [CompleteSpace Ω] (σ : K →+* Ω) (m : T →* Ω) (t : ℝ),
    (∀ k, ‖σ k‖ = ‖k‖) → (∀ x, ‖m x‖ = ‖x‖ ^ t.exp) → (∀ x y, ‖x‖ ≤ 1 → ‖y‖ ≤ 1 → ‖m (x + y) - m x - m y‖ ≤ ‖U.π‖) → (∀ a, ‖m (r a) - σ a‖ ≤ ‖U.π‖) →
      ∃ l : P.B →+* Ω, (∀ k, l (algebraMap K _ k) = σ k) ∧ (∀ x, l (P.tm x) = m x) ∧ ∀ w, ‖l w‖ ≤ P.N t w := by
  obtain ⟨ρ, hρ⟩ : ∃ ρ : O K →+* O T, ∀ o, ρ o = r o := ⟨r.codRestrict (O T) fun o => C.Rec.LF.norm_le_of_pow_eq (two_le U) (pow_r U r o), fun _ => rfl⟩
  obtain ⟨X⟩ := nonempty_completion₂ (sem U ρ) fun _ => nu_add
  obtain ⟨_, alg⟩ : ∃ _ : Algebra K X.B, ∀ k, algebraMap K _ k = X.j (algebraMap K _ k) := ⟨(X.j.comp (algebraMap K _)).toAlgebra, fun _ => rfl⟩
  have sm : ∀ (k : K) x, k • X.j x = X.j (k • x) := by simp [Algebra.smul_def, alg]
  have nt : ∀ t x, nu U ρ t (tm x) = ‖x‖ ^ t.exp := fun t x => by simpa [wt] using nu_mon U ρ t 1 x
  obtain ⟨N, hN⟩ : ∃ N : ℝ → AbsoluteValue X.B ℝ, ∀ t, ⇑(N t) = X.N t :=
    ⟨fun t => ⟨⟨X.N t, N_mul X t⟩, apply_nonneg (X.N t), fun x => ⟨N_zero X, fun h => h ▸ map_zero (X.N t)⟩, map_add_le_add (X.N t)⟩, fun _ => rfl⟩
  obtain ⟨τ, hτ⟩ : ∃ τ : T →*₀ X.B, ∀ x, τ x = X.j (tm x) := ⟨⟨⟨fun x => X.j (tm x), N_zero X (s := 0) (by simp [N_j, nt])⟩, by simp, by simp⟩, fun _ => rfl⟩
  obtain ⟨φ, φ1, φ2, φ3⟩ := exists_frob U X
  refine ⟨⟨X.B, N, ?_, ?_, τ, ?_, ?_, ?_, ?_, ?_, ?_, .ofRingEquiv (f := φ) (by simp only [alg, φ1, implies_true]), ?_, ?_⟩, ?_⟩ <;>
    simp only [hN, hτ, alg, sm, ← map_sum X.j, ← map_sub X.j, N_j, nt, nu_mon U ρ, implies_true]
  · exact X.na
  · exact fun t k => by simpa [wt, Algebra.smul_def] using nu_mon U ρ t k 1
  · exact nu_teichmuller_add_sub_le U ρ
  · exact fun t a => by 
      have := nu_rel U ρ t 1 (br (ρ a) - sc a) (by simp)
      rw [RingHom.map_sub, lift_bracket, lift_sc] at this; simpa [hρ] using this
  · exact fun t s c i => orth U ρ t c
  · intro w a b ε e0
    have := X.cont a; have := X.cont b
    obtain ⟨⟨_, s, c, rfl⟩, h⟩ := (denseRange_dig X).mem_nhds ((Continuous.tendsto' (f := fun x => max (X.N a (w - x)) (X.N b (w - x))) (by fun_prop) w 0 (by simp)).eventually_le_const e0)
    exact ⟨s, c, fun t ht => (N_max X ht _).trans h⟩
  · exact X.complete
  · exact φ2
  · exact φ3
  intro Ω _ _ _ σ m t h1 h2 h3 h4
  obtain ⟨_, rfl⟩ : ∃ _ : Algebra K Ω, algebraMap K Ω = σ := ⟨σ.toAlgebra, rfl⟩
  obtain ⟨f, hf⟩ := exists_hom (K := K) m
  refine (X.univ Ω f.toRingHom t fun x => le_nu fun b h => show ‖f x‖ ≤ _ from ?_).imp fun l h => ⟨by simp [h.1], by simp [h.1, hf], h.2⟩
  induction h with
  | add _ _ a b => rw [map_add]; exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le_max a b)
  | gen k c n y hy =>
    rw [map_mul, show f (ι y) = ev (m.comp (O T).subtype.toMonoidHom) y from ind y (by simp [hf]) (by simp +contextual)]
    exact norm_mul_le_of_le (by simp [Algebra.smul_def, hf, h1, h2, wt]) (le_pow ρ (NormedField.toAbsoluteValue Ω) IsUltrametricDist.norm_add_le_max h1
      (m.comp (O T).subtype.toMonoidHom) (by simpa using h2 0) (fun a => (h2 a).trans_le (Real.rpow_le_one (norm_nonneg _) a.2 t.exp_pos.le))
      (fun x y => h3 x y x.2 y.2) (fun o => by have := h4 o; rwa [← hρ] at this) n y hy)

end ArtinSoluble.L.BerkovichSpaces.Far.GaussMonoidRing
