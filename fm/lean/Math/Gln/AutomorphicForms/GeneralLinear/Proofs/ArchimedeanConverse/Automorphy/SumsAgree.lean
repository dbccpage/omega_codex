import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanConverse.Summability.MirabolicDecomposition
import Gln.AutomorphicForms.GeneralLinear.Proofs.ConverseTheoremPreliminaries.Matrices.LongWeylElement
import Gln.AutomorphicForms.GeneralLinear.Proofs.ConverseTheoremPreliminaries.Matrices.RealComponent

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical

noncomputable section
namespace GeneralLinearForms.Proofs₂.AutomorphySumsAgree
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.WhittakerRays GeneralLinearForms.EigenvectorFromZeros GeneralLinearForms.ArchimedeanConverse
open GeneralLinearForms.Proofs₂.LongWeylElement (invTranspose_mul₁₁ invTranspose_invTranspose₉ invTranspose_blockEmbed)
open GeneralLinearForms.Proofs₂.DualWhittakerFunction (localComponent_invTranspose localComponent_longWeylElement archComponent_invTranspose archComponent_longWeylElement)
open GeneralLinearForms.Proofs₂.BandIdentitySeriesBounds (localComponent_adelicBlockEmbed₂ archComponent_adelicBlockEmbed)

theorem swap {ι Y : Type} (m₀ : Y →₀ ℂ) (f : Y → ι → ℂ) (hs : ∀ y, Summable (f y)) :
    (m₀.sum fun y c => c * ∑' i, f y i) = ∑' i, m₀.sum fun y c => c * f y i := by
  unfold Finsupp.sum
  rw [Summable.tsum_finsetSum fun y _ => (hs y).mul_left _]
  simp_rw [tsum_mul_left]

variable {k : Type} [Field k] [NumberField k] {m : ℕ}

theorem split [IsTotallyReal k] {S : Finset (Pl k)} {u u' : Pl k} {a : Sys k} {sh shT ω : G k (m + 1) → ℂ} (hS : Spl S u u' a sh shT ω)
    (w : (k →+* ℂ) → GL (Fin (m + 1)) ℝ → ℂ) {X X₁ X₂ : G k (m + 1)} (e0 : glInfiniteComponent X = glInfiniteComponent X₁)
    (e1 : ∀ v ∉ insert u (insert u' S), gv v X = gv v X₁) (e2 : gv u X = gv u X₂) (e3 : gv u' X = gv u' X₂) :
    WhittakerProduct₂ w sh X = WhittakerProduct₂ w shT X₁ * ω X₂ := by
  unfold ArchimedeanConverse.WhittakerProduct₂
  rw [hS.mul, hS.hT.dep X X₁ e1, hS.dep X X₂ e2 e3, Finset.prod_congr rfl fun τ _ => by rw [GeneralLinearForms.Proofs₂.WhittakerSuperdiagonal.gr_eq τ e0]]
  ring

theorem tA [IsTotallyReal k] {S : Finset (Pl k)} {u u' : Pl k} {a : Sys k} {sh shT ω : G k (m + 1) → ℂ} (hS : Spl S u u' a sh shT ω)
    (w : (k →+* ℂ) → GL (Fin (m + 1)) ℝ → ℂ) {a₁ : G k m → ℂ} (ha : ∀ g h, (∀ v ∈ S, gv v g = gv v h) → a₁ g = a₁ h) {z h t x₀ : G k m}
    (c0 : glInfiniteComponent z = glInfiniteComponent h) (c1 : ∀ v ∉ insert u (insert u' S), gv v z = gv v h) (c2 : gv u z = gv u t) (c3 : gv u' z = gv u' t)
    (c4 : ∀ v ∈ S, gv v z = gv v x₀) (g : G k m) :
    rs (WhittakerProduct₂ w sh) a₁ (g * z) = WhittakerProduct₂ w shT (uh g * uh h) * (a₁ (g * x₀) * ω (uh (g * t))) := by
  unfold rs
  rw [split hS w (X := up m.le_succ (g * z)) (X₁ := uh g * uh h) (X₂ := uh (g * t)) (by simp only [map_mul, archComponent_adelicBlockEmbed, c0])
    (fun v hv => by simp only [map_mul, localComponent_adelicBlockEmbed₂, c1 v hv]) (by simp only [map_mul, localComponent_adelicBlockEmbed₂, c2]) (by simp only [map_mul, localComponent_adelicBlockEmbed₂, c3]),
    ha (g * z) (g * x₀) fun v hv => by simp only [map_mul, c4 v hv]]
  ring

theorem tB [IsTotallyReal k] (hW : InverseTransposeLongWeylRules) {S : Finset (Pl k)} {u u' : Pl k} {a : Sys k} {sh shT ω : G k (m + 1) → ℂ} (hS : Spl S u u' a sh shT ω)
    (w : (k →+* ℂ) → GL (Fin (m + 1)) ℝ → ℂ) {b₁ : G k m → ℂ} (hb : ∀ g h, (∀ v ∈ S, gv v g = gv v h) → b₁ g = b₁ h) {z h t x₀ : G k m}
    (c0 : glInfiniteComponent z = glInfiniteComponent h) (c1 : ∀ v ∉ insert u (insert u' S), gv v z = gv v h) (c2 : gv u z = gv u t) (c3 : gv u' z = gv u' t)
    (c4 : ∀ v ∈ S, gv v z = gv v x₀) (g : G k m) :
    rs (du (WhittakerProduct₂ w sh)) b₁ (g * transposeInverse₃ z) = WhittakerProduct₂ w shT (wl (m + 1) * transposeInverse₃ (uh g) * uh h) * (b₁ (g * transposeInverse₃ x₀) * du ω (uh (g * transposeInverse₃ t))) := by
  unfold rs du
  rw [split hS w (X := wl (m + 1) * transposeInverse₃ (up m.le_succ (g * transposeInverse₃ z))) (X₁ := wl (m + 1) * transposeInverse₃ (uh g) * uh h) (X₂ := wl (m + 1) * transposeInverse₃ (uh (g * transposeInverse₃ t)))
    (by simp only [map_mul, invTranspose_mul₁₁, invTranspose_blockEmbed, invTranspose_invTranspose₉, archComponent_adelicBlockEmbed, archComponent_invTranspose hW, archComponent_longWeylElement hW, c0, mul_assoc])
    (fun v hv => by simp only [map_mul, invTranspose_mul₁₁, invTranspose_blockEmbed, invTranspose_invTranspose₉, localComponent_adelicBlockEmbed₂, localComponent_invTranspose hW, localComponent_longWeylElement hW, c1 v hv, mul_assoc])
    (by simp only [map_mul, invTranspose_mul₁₁, invTranspose_blockEmbed, invTranspose_invTranspose₉, localComponent_adelicBlockEmbed₂, localComponent_invTranspose hW, localComponent_longWeylElement hW, c2])
    (by simp only [map_mul, invTranspose_mul₁₁, invTranspose_blockEmbed, invTranspose_invTranspose₉, localComponent_adelicBlockEmbed₂, localComponent_invTranspose hW, localComponent_longWeylElement hW, c3]),
    hb (g * transposeInverse₃ z) (g * transposeInverse₃ x₀) fun v hv => by simp only [map_mul, localComponent_invTranspose hW, c4 v hv]]
  ring

theorem main : ConverseTheoremPreliminaries.St_base → ConverseTheoremPreliminaries.InverseTransposeLongWeylRules → ConverseTheoremPreliminaries.UnfoldingNonnegative → ConverseTheoremPreliminaries.St_L1 → ArchimedeanConverse.WhittakerRestrictionGauge₂ → ArchimedeanConverse.VanishingTranslateCombination := by
  intro hb hW hU hL hgg k _ _ _ _ m S u u' a sh shT ω a₁ b₁ m₀ x₀ w hUn hu hu' hS ha hbb hw hm x0 H h
  obtain ⟨g1, g2, g3, g4⟩ := hgg k m S a sh w a₁ b₁ hUn hS.hs hw ha hbb
  obtain ⟨h', i0, i1⟩ := (hb.cmp k m).ex (glInfiniteComponent h) (fun v => if v ∈ insert u (insert u' S) then gv v x₀ else gv v h) (by
    filter_upwards [(hb.cmp k m).ae h, (insert u (insert u' S)).finite_toSet.compl_mem_cofinite] with v h1 h2
    rw [if_neg (by simpa using h2)]; exact h1)
  have c0 : ∀ y ∈ m₀.support, glInfiniteComponent (h' * y) = glInfiniteComponent h := fun y hy => by rw [map_mul, i0, (hm y hy).1, mul_one]
  have nu : ∀ {v}, v ∉ insert u (insert u' S) → v ∉ (↑({u, u'} : Finset (Pl k)) : Set (Pl k)) := fun {v} hv e => hv (by
    simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff, Set.mem_singleton_iff] at e
    rcases e with e | e <;> simp [e])
  have c1 : ∀ y ∈ m₀.support, ∀ v ∉ insert u (insert u' S), gv v (h' * y) = gv v h := fun y hy v hv => by
    rw [map_mul, i1, if_neg hv, (hm y hy).2 v (nu hv), mul_one]
  have cT : ∀ y, ∀ v ∈ insert u (insert u' S), gv v (h' * y) = gv v (x₀ * y) := fun y v hv => by rw [map_mul, map_mul, i1, if_pos hv]
  have c4 : ∀ y ∈ m₀.support, ∀ v ∈ S, gv v (h' * y) = gv v x₀ := fun y hy v hv => by
    rw [map_mul, i1, if_pos (by simp [hv]), (hm y hy).2 v (fun e => by
      simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff, Set.mem_singleton_iff] at e
      rcases e with e | e
      · exact hu (e ▸ hv)
      · exact hu' (e ▸ hv)), mul_one]
  have A : uw (aT a₁ ω m₀ x₀) (WhittakerProduct₂ w shT) (uh h) = m₀.sum fun y c => c * sumOverUnipotentCosets (rs (WhittakerProduct₂ w sh) a₁) (h' * y) := by
    unfold sumOverUnipotentCosets
    rw [swap m₀ _ fun y => GeneralLinearForms.Proofs₂.SecondSeriesSummability.sumAll hb hL hU 1 _ g1 g2 (h' * y)]
    unfold uw sumOverUnipotentCosets
    refine tsum_congr fun γ => ?_
    unfold aT
    simp only [rs, mul_one]
    rw [Finsupp.mul_sum, Finsupp.mul_sum]
    refine Finsupp.sum_congr fun y hy => ?_
    have := tA hS w ha.dep (c0 y hy) (c1 y hy) (cT y u (by simp)) (cT y u' (by simp)) (c4 y hy) (rat γ.out)
    unfold rs at this
    rw [this, mul_assoc (rat γ.out) x₀ y]
    ring
  have B : ub (bT b₁ ω m₀ x₀) (WhittakerProduct₂ w shT) (uh h) = m₀.sum fun y c => c * sumOverUnipotentCosets (rs (du (WhittakerProduct₂ w sh)) b₁) (transposeInverse₃ (h' * y)) := by
    unfold sumOverUnipotentCosets
    rw [swap m₀ _ fun y => GeneralLinearForms.Proofs₂.SecondSeriesSummability.sumAll hb hL hU (-1) _ g3 g4 (transposeInverse₃ (h' * y))]
    unfold ub sumOverUnipotentCosets
    refine tsum_congr fun γ => ?_
    unfold bT
    simp only [rs, mul_one]
    rw [Finsupp.mul_sum, Finsupp.mul_sum]
    refine Finsupp.sum_congr fun y hy => ?_
    have := tB hW hS w hbb.dep (c0 y hy) (c1 y hy) (cT y u (by simp)) (cT y u' (by simp)) (c4 y hy) (rat γ.out)
    unfold rs at this
    rw [this]
    show du (fun x => ArchimedeanConverse.WhittakerProduct₂ w shT (x * uh h)) (uh (rat γ.out)) * _ = _
    unfold du
    ring
  have H' := H h'
  unfold DD at H'
  rw [A, B, ← sub_eq_zero, ← H']
  unfold Finsupp.sum
  rw [← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun y _ => by ring

end GeneralLinearForms.Proofs₂.AutomorphySumsAgree
