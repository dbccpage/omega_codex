import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.MetabelianUnipotent.Jets.CoefficientFunction

noncomputable section
namespace ProPGrothendieck.HyperbolicCurves
open Filter Asymptotics NormedSpace PowerSeries ProPGrothendieck.SenTheoryCharts ProPGrothendieck.SeriesGrowthTranscendence ProPGrothendieck.PadicSimpsonCocycles ProPGrothendieck.SurfaceActionWeightCriterion AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal
open scoped Matrix Pointwise
section
variable {p : ℕ} [Fact p.Prime] {X : ClosedCurveField p} {Y : ClosedProPSurfaceGroup p} (S : NodalCurveWithGroup p Y.Q Y.g) {h r : ℕ} {x : Ix h → Y.Q} (fr : Y.IsSurfaceSystemOf ⊤ x) {A : Cu X Y.Q} (i : Ix h) (e : Fin r → Ix h)
  {V : A.P} {j : ℕ} {l : Y.Q → ℂ_[p]} (hl : IsBoundedHom ⊤ l)
variable (jl : LeadingCoefficientEstimate) (jm : VanishingOrderRises) (b9 : B9) (tg : A.IsProPGroupOfCurve₂) (nc : ∀ V, ¬ A.IsCuspPlace V) (en : EnumeratesComplementOfPair₂ i e) (x0 : l (x i) ≠ 0) {G : X.Ω} (lw : A.Lw ⊤ G) (rg : ∀ W, A.IsRegularAtPlace ⊤ G W) (hG : ∀ W, A.bz 1 l W = X.ev W G)
  {𝒱 : Set A.P} (cv : ∀ W, ∃ V ∈ 𝒱, A.AreConjugatePlaces₂ ⊤ V W)
def subspaceFamilySections {P C I : Type} [Field C] (R : Subring (P → C)) (G : P → Submodule C ((I → C) × C)) : Submodule R ((I → R) × R) where
  carrier := {y | ∀ q, (fun k => (y.1 k).1 q, y.2.1 q) ∈ G q}
  zero_mem' := fun q => (G q).zero_mem
  add_mem' := fun a b q => (G q).add_mem (a q) (b q)
  smul_mem' := fun c _ a q => (G q).smul_mem (c.1 q) (a q)
variable (V j l) in
def jetCoeffGraphOverRing : Submodule (identityComponentFunctions₂ l) ((Fin r → identityComponentFunctions₂ l) × identityComponentFunctions₂ l) := subspaceFamilySections _ fun q => jetCoeffGraph S fr i e V j q.1.2
include hl jl jm
theorem exists_place_jetCoeffGraphOverRing_nontrivial (H : Submodule (identityComponentFunctions₂ l) (Fin r → identityComponentFunctions₂ l)) (σ : A.P → Prop) (ex : ∃ j V, σ V ∧ (∀ n ≤ j, isJetCoefficient V 1 l n 0) ∧ ∃ v ∈ H, (v, 0) ∉ jetCoeffGraphOverRing S fr i e V j l) :
    ∃ j V, σ V ∧ (∀ n ≤ j, isJetCoefficient V 1 l n 0) ∧ (∀ v ∈ H, ∃ μ, (v, μ) ∈ jetCoeffGraphOverRing S fr i e V j l) ∧ ∃ v ∈ H, (v, 0) ∉ jetCoeffGraphOverRing S fr i e V j l := by
  classical
  obtain ⟨V, s, a, b⟩ := Nat.find_spec ex
  refine ⟨_, V, s, a, fun w y => ?_, b⟩
  have c : ∀ n < Nat.find ex, (w, 0) ∈ jetCoeffGraphOverRing S fr i e V n l := fun n lt => not_not.1 fun d => Nat.find_min ex lt ⟨V, s, fun k f => a k (f.trans lt.le), w, y, d⟩
  obtain ⟨ν, n1, n2⟩ := exists_jetCoefficient_mem_identityComponentFunctions S fr i e hl jl jm a w fun q n lt => (c n lt q).2
  exact ⟨⟨ν, n1⟩, fun q => ⟨fun n lt => (c n lt q).2, n2 q⟩⟩
include b9 tg nc x0 lw rg hG en cv
theorem eq_zero_of_mem_jetCoeffGraphOverRing (v : Fin r → identityComponentFunctions₂ l) (o : ∀ j, ∀ V ∈ 𝒱, (∀ n ≤ j, isJetCoefficient V 1 l n 0) → (v, 0) ∈ jetCoeffGraphOverRing S fr i e V j l) : v = 0 := funext fun k => by
  obtain ⟨pt, γ, hpt, gi, -, g2⟩ := exists_injective_germ_hom_at_one hl
  have xm : (.X, id) ∈ k2T p := ⟨⟨(p : ℝ)⁻¹, fun k => by rw [coeff_X]; split_ifs with o <;> simp [o]⟩, fun z _ => mp_X z⟩
  have w : ∀ z, ‖z‖ < (p : ℝ)⁻¹ → z * (v k).1 (pt z) = 0 := fun z y => mul_eq_zero.2 (or_iff_not_imp_left.2 fun z0 => congrFun (coords_eq_zero_of_isJetCoefficient_zero S fr i e hl jl jm b9 tg nc en x0 lw rg hG cv (pt z)
    (by rwa [(hpt z y).1]) (by rwa [(hpt z y).1]) (by rw [(hpt z y).1]; exact (hpt z y).2) (fun k => (v k).1 (pt z)) fun V a j b => (o j V a b (pt z)).2) k)
  have : .X * γ (v k) = 0 := seriesOnDisc_fst_eq (mul_mem xm (g2 (v k))) (k2T p).zero_mem w
  exact gi (((mul_eq_zero.1 this).resolve_left X_ne_zero).trans (map_zero γ).symm)
theorem exists_jet_flag_ordered_places (τ : A.P → Prop) : ∃ (t : Fin r → {t : A.P × ℕ // t.1 ∈ 𝒱 ∧ ∀ n ≤ t.2, isJetCoefficient t.1 1 l n 0}) (B : Fin r → Fin r → identityComponentFunctions₂ l) (μ : Fin r → identityComponentFunctions₂ l), ∀ n, μ n ≠ 0 ∧
      (∀ q : identityComponentPoints₂ l, (fun k => (B n k).1 q, (μ n).1 q) ∈ jetCoeffGraph S fr i e (t n).1.1 (t n).1.2 q.1.2) ∧ (∀ m > n, ∀ q : identityComponentPoints₂ l, (fun k => (B m k).1 q, 0) ∈ jetCoeffGraph S fr i e (t n).1.1 (t n).1.2 q.1.2) ∧
      (τ (t n).1.1 → ∀ m ≥ n, ∀ V ∈ 𝒱, ¬ τ V → ∀ j, (∀ n ≤ j, isJetCoefficient V 1 l n 0) → ∀ q : identityComponentPoints₂ l, (fun k => (B m k).1 q, 0) ∈ jetCoeffGraph S fr i e V j q.1.2) := by
  obtain ⟨_, γ, -, gi, -⟩ := exists_injective_germ_hom_at_one hl
  have := gi.isDomain γ
  obtain ⟨K, hK⟩ : ∃ K : Submodule (identityComponentFunctions₂ l) (Fin r → identityComponentFunctions₂ l), ∀ v, v ∈ K ↔ ∀ V ∈ 𝒱, ¬ τ V → ∀ j, (∀ n ≤ j, isJetCoefficient V 1 l n 0) → (v, 0) ∈ jetCoeffGraphOverRing S fr i e V j l :=
    ⟨⨅ V ∈ 𝒱, ⨅ _ : ¬ τ V, ⨅ j, ⨅ _ : ∀ n ≤ j, isJetCoefficient V 1 l n 0, (jetCoeffGraphOverRing S fr i e V j l).comap (.inl _ _ _), fun v => by simp only [Submodule.mem_iInf, Submodule.mem_comap, LinearMap.inl_apply]⟩
  obtain ⟨Γ, hΓ⟩ : ∃ Γ : {t : A.P × ℕ // t.1 ∈ 𝒱 ∧ ∀ n ≤ t.2, isJetCoefficient t.1 1 l n 0} → Submodule (identityComponentFunctions₂ l) ((Fin r → identityComponentFunctions₂ l) × identityComponentFunctions₂ l), ∀ t v μ, (v, μ) ∈ Γ t ↔ (v, μ) ∈ jetCoeffGraphOverRing S fr i e t.1.1 t.1.2 l ∧ (τ t.1.1 → v ∈ K) :=
    ⟨fun t => jetCoeffGraphOverRing S fr i e t.1.1 t.1.2 l ⊓ ⨅ _ : τ t.1.1, K.comap (.fst _ _ _), fun t v μ => by simp only [Submodule.mem_inf, Submodule.mem_iInf, Submodule.mem_comap, LinearMap.fst_apply]⟩
  obtain ⟨t, B, μ, H⟩ := exists_triangular_flag_of_graphs Γ (fun H n => by
    simp only [hΓ]
    by_cases k : H ≤ K
    · obtain ⟨j, V, m, a, b, v, c, d⟩ := exists_place_jetCoeffGraphOverRing_nontrivial S fr i e hl jl jm H (· ∈ 𝒱) (by_contra fun o => n (eq_bot_iff.2 fun v m =>
        eq_zero_of_mem_jetCoeffGraphOverRing S fr i e hl jl jm b9 tg nc en x0 lw rg hG cv v fun j V a b => by_contra fun c => o ⟨j, V, a, b, v, m, c⟩))
      exact ⟨⟨(V, j), m, a⟩, fun w y => (b w y).imp fun _ o => ⟨o, fun _ => k y⟩, v, c, fun y => d y.1⟩
    · obtain ⟨j, V, m, a, b, v, c, d⟩ := exists_place_jetCoeffGraphOverRing_nontrivial S fr i e hl jl jm H (fun V => V ∈ 𝒱 ∧ ¬ τ V) (by_contra fun o => k fun v m => (hK v).2 fun V a b j c => by_contra fun d => o ⟨j, V, ⟨a, b⟩, c, v, m, d⟩)
      exact ⟨⟨(V, j), m.1, a⟩, fun w y => (b w y).imp fun _ o => ⟨o, fun y => (m.2 y).elim⟩, v, c, fun y => d y.1⟩) r ⊤ (by rw [rank_top, rank_fin_fun])
  simp only [hΓ, hK] at H
  refine ⟨t, B, μ, fun n => ⟨(H n).2.1, (H n).2.2.1.1, fun m y => ((H n).2.2.2 m y).1, fun o m y => ?_⟩⟩
  rcases y.eq_or_lt with rfl | y
  exacts [(H n).2.2.1.2 o, ((H n).2.2.2 m y).2 o]
end
end ProPGrothendieck.HyperbolicCurves
