import Gln.AutomorphicForms.UnramifiedPlaces.PotentialAutomorphy.Assembly.Statements
import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.PotentialAutomorphy.Basic

open NumberField IsDedekindDomain Filter Topology Complex RamanujanSelberg
open scoped Classical ComplexConjugate

noncomputable section
namespace UnramifiedPlaces.PotentialAutomorphy
open GeneralLinearForms GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.LanglandsGroupStatements GeneralLinearForms.Descent

theorem Hyp.mono {a n} {T T' : Form ℚ → Prop} (h : Hyp a n T) (le : ∀ f, Eigen f → T' f → T f) : Hyp a n T' :=
  Filter.Eventually.mono h fun _ ⟨C, hC⟩ => ⟨C, fun f β e t r => hC f β e (le f e t) r⟩

theorem Sharp.growth {a n k C β} {θ : ℝ} (h : Sharp a n k C β) (hθ : 1 < θ) : GeneralLinearForms.Arcs.Growth a n θ k C β := by
  obtain ⟨Λ, L, h1, h2, h3, h4⟩ := h
  refine ⟨Λ, L, h1, h2, h3, fun s hs => ?_⟩
  obtain ⟨s', a1, a2, a3⟩ := h4 s hs
  refine ⟨s', ⟨?_, a1.le, a2⟩, a3⟩
  have k0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  rw [a1, hs]
  nlinarith

theorem gen_zero (b : Multiset ℂ) : Gen 0 b := fun _ _ _ κ h0 _ h => (h0 (funext fun i => by simpa using h i)).elim

theorem exists_cuspidal_satake_of_eigen (U : Main.Unramified ℚ) (f : Form ℚ) (e : Eigen f) {w : Pl ℚ} {b} (hb : Sat w f.φ b) :
    ∃ S, w ∉ S ∧ IsUnimodularCuspidalOff S (FunctorialLifts₂.sat f) ∧ HasRank₃ f.n (FunctorialLifts₂.sat f) ∧ FunctorialLifts₂.sat f w = b := by
  have p : Par f (eventually_cofinite.1 e).toFinset (FunctorialLifts₂.sat f) := fun v hv => FunctorialLifts₂.HasSatakeParameterAt.sat (by simpa [FunctorialLifts₂.HasSatakeParameterAt] using hv)
  have hw : w ∉ (eventually_cofinite.1 e).toFinset := by simpa using ⟨b, hb⟩
  exact ⟨_, hw, ⟨⟨f, p⟩, fun v hv => U f v _ (p v hv)⟩, (ev_notMem _).mono fun v hv => (p v hv).1,
    Main.Top.satake_uniqueness ℚ f w _ _ (p w hw) hb⟩

section
variable {R : Cls} (U : Main.Unramified ℚ) (P : Pre R) (A : AllAlg R) (ch : Chars R) (tw : Twists R) (co : PositiveUpperDirichletMeanCongr) (rig : Rigid)
include U P A tw co rig

theorem step {r h h' : ℕ} (hr : 1 ≤ r) {v₀ w v₂ : Pl ℚ} (n1 : v₀ ≠ w) (n2 : v₀ ≠ v₂) (n3 : v₂ ≠ w)
    (seed : ∀ S (c : Sys ℚ), w ∉ S → IsUnimodularCuspidalOff S c → HasRank₃ (r + 1) c → Gen h' (c w) → ∃ γ, R ℚ γ ∧ Irr γ ∧ HasRank₃ (r + 1) γ ∧ HasPositiveUpperDirichletMean fun v => tr γ v * conj (tr c v))
    (ih : ∀ f : Form ℚ, f.n = r → Eigen f → (2 ≤ r → Special h v₀ w f) → R ℚ (FunctorialLifts₂.sat f))
    (π : Form ℚ) (hn : π.n = r + 1) (e : Eigen π) (sp : Special h' v₂ w π) : R ℚ (FunctorialLifts₂.sat π) := by
  obtain ⟨ty, b, hb, g⟩ := sp
  obtain ⟨S, hw, cu, rk, eb⟩ := exists_cuspidal_satake_of_eigen U π e hb
  rw [hn] at rk
  obtain ⟨γ, rγ, ir, kγ, cγ⟩ := seed S _ hw cu rk (eb ▸ g)
  obtain ⟨S₀, H⟩ := rig U r hr h v₀ w v₂ π n1 n2 n3 hn e ⟨ty, b, hb, gen_zero b⟩
  obtain ⟨T, le, a, off, eq, hy⟩ := tw (r + 1) (Nat.le_add_left 1 r) γ S₀ rγ kγ
  have h1 := (hy r (Or.inr ⟨r.lt_succ_self, ir⟩)).mono (T' := fun f => f.n = r ∧ (2 ≤ r → Special h v₀ w f)) fun f ef t => ⟨t.1, ih f t.1 ef t.2⟩
  have bd : Bd fun v => tr γ v * conj (tr (FunctorialLifts₂.sat π) v) := Pair.bounded_mul_conj ((auxiliary_assembly_step_holds ℚ).tm _ ((A ℚ).tm _ rγ)) ((auxiliary_assembly_step_holds ℚ).tm _ cu.tm)
  have h2 := co _ (fun v => tr (systemOfFunctions (r + 1) a) v * conj (tr (FunctorialLifts₂.sat π) v)) bd (eq.mono fun v hv => by simp only [tr, hv]) cγ
  exact P.congr ℚ _ _ rγ (eq.symm.trans (H T le a off h1 h2))

include ch

theorem special (pl : St_places) (seed : ∀ n ≥ 2, Seed R n) : ∀ n ≥ 1, ∃ (h : ℕ) (u w : Pl ℚ), u ≠ w ∧ ∀ f : Form ℚ, f.n = n → Eigen f → Special h u w f → R ℚ (FunctorialLifts₂.sat f) := by
  obtain ⟨u₀, u₁, w, a1, a2, a3, iw⟩ := pl
  have key : ∀ r : ℕ, ∃ (h : ℕ) (u u' : Pl ℚ), u ≠ u' ∧ u ≠ w ∧ u' ≠ w ∧ ∀ f : Form ℚ, f.n = r + 1 → Eigen f → (2 ≤ r + 1 → Special h u w f) → R ℚ (FunctorialLifts₂.sat f) := by
    intro r
    induction r with
    | zero => exact ⟨0, u₀, u₁, a1, a2, a3, fun f hn e _ => ch.1 f hn e⟩
    | succ r ih =>
      obtain ⟨h, u, u', b1, b2, b3, ih⟩ := ih
      obtain ⟨h', hs⟩ := seed (r + 1 + 1) (by omega)
      exact ⟨h', u', u, b1.symm, b3, b2, fun f hn e sp =>
        step U P A tw co rig (Nat.le_add_left 1 r) b2 b1 b3 (fun S c => hs w S c iw) ih f hn e (sp (by omega))⟩
  intro n hn
  obtain ⟨r, rfl⟩ : ∃ r, n = r + 1 := ⟨n - 1, by omega⟩
  obtain ⟨h, u, -, -, b2, -, H⟩ := key r
  exact ⟨h, u, w, b2, fun f hn e sp => H f hn e fun _ => sp⟩

theorem automorphic (pl : St_places) (seed : ∀ n ≥ 2, Seed R n) (cv : Conv) (γ : Sys ℚ) (hγ : R ℚ γ) : IsWeaklyAutomorphic γ := by
  obtain ⟨n, hn⟩ := (A ℚ).tm γ hγ
  have rk : HasRank₃ n γ := hn.mono fun _ h => h.1
  rcases n.eq_zero_or_pos with rfl | pos
  · have z : IsWeaklyAutomorphic (0 : Sys ℚ) := ⟨∅, 0, by simp, by simp⟩
    exact z.congr (rk.mono fun v hv => (Multiset.card_eq_zero.1 hv).symm)
  obtain ⟨m, lt, H⟩ := cv U n pos
  obtain ⟨h, u, w, ne, sp⟩ := special U P A ch tw co rig pl seed m (by omega)
  obtain ⟨S₀, H⟩ := H h u w ne
  obtain ⟨T, le, a, off, eq, hy⟩ := tw n pos γ S₀ hγ rk
  refine (H T le a off fun θ hθ => ?_).congr eq
  exact Filter.Eventually.mono (hy m (Or.inl lt)) fun k ⟨C, hC⟩ => ⟨C, fun f β fn e s r => (hC f β e ⟨fn, sp f fn e s⟩ r).2.growth hθ⟩
end

structure Leaves : Prop where
  width : St_width
  moment : St_moment
  limit : St_limit
  generic : St_generic
  good : St_good
  compactGroupFewEigenvalues₂ : CompactGroupFewEigenvalues
  simple : St_simple
  law : St_law
  alg : St_alg
  chars : St_chars
  dir : St_dir
  corr : PositiveUpperDirichletMeanCongr
  pot : WeaklyAutomorphicIsPotential
  places : St_places
  empty : St_empty
  both : St_both
  count : St_count
  es : EichlerShimuraStatement₂
  fam : St_fam
  dim : St_dim
  down : St_down
  high : St_high
  fields : St_fields
  two : St_two
  twists : St_twists

end UnramifiedPlaces.PotentialAutomorphy
