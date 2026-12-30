import Gln.Functoriality.SmallRank.AutomorphicForms.GL2BaseChangeAutomorphy.InductionStatement
import Gln.Functoriality.SmallRank.LFunctions.GammaFactors.Main
import Gln.Functoriality.SmallRank.AutomorphicForms.QuadraticInduction.NonSplitPlaces
import Gln.Functoriality.SmallRank.AutomorphicForms.AutomorphicInduction.GenericClasses
import Gln.Functoriality.SmallRank.AutomorphicForms.CyclicBaseChange.UnitaryTwists
import Gln.Functoriality.SmallRank.AutomorphicForms.QuadraticInduction.FunctionalEquation
import Gln.Functoriality.SmallRank.RealGroups.ArchimedeanTransfer.GammaQuotient
import Gln.Functoriality.SmallRank.LFunctions.TateThesis.HeckeCharacters
import Gln.Functoriality.SmallRank.AutomorphicForms.GL2BaseChangeAutomorphy.TateIntegralConvergence
section
open NumberField Filter
open scoped Classical
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace CyclicBaseChange.E.DegreeOneGammaFactors
open AutomorphicRepresentationsGL hiding IsCusp SCusp blk WBC
open AdelicSymplecticBasics (Fv)
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement AutomorphicTensorProduct BaseChangeAndInduction
open LocalHarmonicAnalysis.LinkedSegments (Cl cl supp Cu dm IsGenericClass)
variable {k : Fld} [NumberField k]
theorem gam_le (I : AutomorphicTensorProduct.In) (ν : Hecke k) (w : AutomorphicTensorProduct.Pl k) {χ : Chr (ptV k w)} (c : Continuous χ) {P Pd ε}
    (H : AutomorphicRepresentationsGL.HasPairLAndEpsilonFactors (ν.cusp.loc w) (ch χ).out.2 (ψv w) P Pd ε) (s : ℂ) :
    gam (ch (lch ν w)) (ch χ) (ψv w) s = ε s * evq w P s / evq w Pd (1 - s) := by
  obtain ⟨g, gn, G, -⟩ := I.glob k 1 ν.cusp w one_pos
  have d : 0 < dm (ch χ) := by rw [dim_charClass c]; exact one_pos
  obtain ⟨og, oe⟩ := out_good d
  have o0 : 0 < (ch χ).out.1 := oe ▸ d
  have gen : Generic (ch χ).out.2 (ψv w) := (generic_class_iff_generic og).1 (by rw [LocalHarmonicAnalysis.LinkedSegments.cl_out]; exact (cuspidal_charClass c).gp G)
  have L := gamLE (ptV k w) 1 _ (ν.cusp.loc w) (ch χ).out.2 (ψv w) one_pos o0 G g og gn gen
  have e : LocalHarmonicAnalysis.LinkedSegments.cl (x := ptV k w) (ν.cusp.loc w) = ch (lch ν w) := BaseChangeAndInduction.QuadraticCharacterInduction.localComponentClass_hecke₂ ν w
  have h := L.2.1
  rw [LocalHarmonicAnalysis.LinkedSegments.cl_out, e] at h
  rw [h]
  exact L.1 P Pd ε H s
theorem gam_pi (I : AutomorphicTensorProduct.In) (ν : Hecke k) (w : AutomorphicTensorProduct.Pl k) {n : ℕ} (hn : 0 < n) (π : Cusp k (Fin n)) {P Pd ε}
    (J : AutomorphicRepresentationsGL.HasPairLAndEpsilonFactors (ν.cusp.loc w) (π.loc w) (ψv w) P Pd ε) {b₁ b₂ : Cl (ptV k w)} (hs : supp (localComponentClass π w) = {b₁, b₂}) :
    MeromorphicEq (fun s => ε s * evq w P s / evq w Pd (1 - s)) fun s =>
      gam (ch (lch ν w)) b₁ (ψv w) s * gam (ch (lch ν w)) b₂ (ψv w) s := by
  obtain ⟨g, gn, G, -⟩ := I.glob k 1 ν.cusp w one_pos
  obtain ⟨g', gn', -⟩ := I.glob k n π w hn
  have L := gamLE (ptV k w) 1 n (ν.cusp.loc w) (π.loc w) (ψv w) one_pos hn G g g' gn gn'
  have h := L.2.2
  have e1 : supp (LocalHarmonicAnalysis.LinkedSegments.cl (x := ptV k w) (ν.cusp.loc w)) = {ch (lch ν w)} := BaseChangeAndInduction.QuadraticCharacterInduction.supp_hecke ν w
  have e2 : supp (LocalHarmonicAnalysis.LinkedSegments.cl (x := ptV k w) (π.loc w)) = {b₁, b₂} := hs
  rw [e1, e2] at h
  filter_upwards [h] with s hs'
  refine (L.1 P Pd ε J s).symm.trans ?_
  rw [hs']
  simp [multisetGammaFactor, Multiset.insert_eq_cons]
theorem nu_congr {x : Pt} {z z' : ℂ} (h : ((SymplecticTransfer.qv x.v : ℝ) : ℂ) ^ (-z) = ((SymplecticTransfer.qv x.v : ℝ) : ℂ) ^ (-z')) : nu x z = nu x z' :=
  MonoidHom.ext fun a => Units.ext (by rw [BaseChangeAndInduction.QuadraticCharacterInduction.nu_apply, BaseChangeAndInduction.QuadraticCharacterInduction.nu_apply, h])
theorem localChar_eq_unramifiedChar (χ : IdeleGroup₃ k →* ℂˣ) (w : AutomorphicTensorProduct.Pl k) (h : ∀ x : (Fv k w)ˣ, ‖x.val‖ = 1 → χ (localIdeleEmbedding₂ w x) = 1) {z : ℂ}
    (hz : ((SymplecticTransfer.qv w : ℝ) : ℂ) ^ (-z) = χ (localIdeleEmbedding₂ w (SymplecticTransfer.unif w))) : lc1 χ w = nu _ z := by
  obtain ⟨z', e⟩ := BaseChangeAndInduction.Ai.unr_nu (χ := lc1 χ w) (fun u hu => h u hu)
  rw [e]
  refine nu_congr ?_
  have a := BaseChangeAndInduction.QuadraticCharacterInduction.nu_unif (x := ptV k w) z'
  rw [← e] at a
  exact a.symm.trans hz.symm
theorem pair_cases {x y p q : ℂ} (h : x ::ₘ ({y} : Multiset ℂ) = p ::ₘ ({q} : Multiset ℂ)) : (x = p ∧ y = q) ∨ (x = q ∧ y = p) := by
  by_cases e : x = p
  · subst e
    exact Or.inl ⟨rfl, Multiset.singleton_inj.1 ((Multiset.cons_inj_right _).1 h)⟩
  · right
    have hq : x ∈ p ::ₘ ({q} : Multiset ℂ) := h ▸ Multiset.mem_cons_self _ _
    have hx : x = q := by simpa [e] using hq
    subst hx
    have h' : x ::ₘ ({y} : Multiset ℂ) = x ::ₘ ({p} : Multiset ℂ) :=
      h.trans (by rw [← Multiset.cons_zero, ← Multiset.cons_zero, Multiset.cons_swap])
    exact ⟨rfl, Multiset.singleton_inj.1 ((Multiset.cons_inj_right _).1 h')⟩
theorem continuous_localChar_of_unramified (χ : IdeleGroup₃ k →* ℂˣ) (w : AutomorphicTensorProduct.Pl k) (h : ∀ x : (Fv k w)ˣ, ‖x.val‖ = 1 → χ (localIdeleEmbedding₂ w x) = 1) : Continuous (lc1 χ w) := by
  obtain ⟨z, e⟩ := BaseChangeAndInduction.Ai.unr_nu (χ := lc1 χ w) (fun u hu => h u hu)
  rw [e]; exact nu_cont z
theorem gam_mono (I : AutomorphicTensorProduct.In) (ν : Hecke k) (w : AutomorphicTensorProduct.Pl k) {χ : Chr (ptV k w)} (c : Continuous χ) {P Pd ε}
    (H : AutomorphicRepresentationsGL.HasPairLAndEpsilonFactors (ν.cusp.loc w) (ch χ).out.2 (ψv w) P Pd ε) : LocalHarmonicAnalysis.Ja.Mono w ε := by
  obtain ⟨g, gn, G, -⟩ := I.glob k 1 ν.cusp w one_pos
  have d : 0 < dm (ch χ) := by rw [dim_charClass c]; exact one_pos
  obtain ⟨og, oe⟩ := out_good d
  have gen : Generic (ch χ).out.2 (ψv w) := (generic_class_iff_generic og).1 (by rw [LocalHarmonicAnalysis.LinkedSegments.cl_out]; exact (cuspidal_charClass c).gp G)
  exact LocalHarmonicAnalysis.Ja.mono_LE g og G.1 G.2 gn gen H
theorem supp_localComponentClass_of_notMem (I : AutomorphicTensorProduct.In) (D : Dat k) (w : AutomorphicTensorProduct.Pl k) (hw : w ∉ D.Sig) :
    supp (localComponentClass D.π.f w) = {ch (lc1 D.C.χ₁ w), ch (lc1 D.C.χ₂ w)} := by
  obtain ⟨sp, sa⟩ := D.sph w hw
  have s : (D.π.f.loc w).Sph := sp _ (Multiset.mem_singleton_self _)
  obtain ⟨-, Z, e1, e2⟩ := (I.glob k _ D.π.f w D.π.2).2.2.2.2.2.2.2.2.2.1 s
  have sa' : sat (D.π.f.loc w) = {(D.C.χ₁ (localIdeleEmbedding₂ w (SymplecticTransfer.unif w)) : ℂ), (D.C.χ₂ (localIdeleEmbedding₂ w (SymplecticTransfer.unif w)) : ℂ)} := by
    simpa [satI] using sa
  rw [sa'] at e1
  have c : Multiset.card Z = 2 := by
    have := congrArg Multiset.card e1
    simpa using this.symm
  obtain ⟨a, b, rfl⟩ := Multiset.card_eq_two.1 c
  have u1 := fun x hx => (D.C.unr w x hx).1
  have u2 := fun x hx => (D.C.unr w x hx).2
  simp only [Multiset.insert_eq_cons, Multiset.map_cons, Multiset.map_singleton] at e1 e2
  rw [e2]
  simp only [Multiset.insert_eq_cons]
  rcases pair_cases e1 with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [localChar_eq_unramifiedChar _ w u1 h1.symm, localChar_eq_unramifiedChar _ w u2 h2.symm]
  · rw [localChar_eq_unramifiedChar _ w u1 h1.symm, localChar_eq_unramifiedChar _ w u2 h2.symm, ← Multiset.cons_zero, ← Multiset.cons_zero, Multiset.cons_swap]
theorem exists_supp_localComponentClass_eq_half_shift (D : Dat k) (w : AutomorphicTensorProduct.Pl k) (hw : w ∈ D.Sig) : ∃ z : ℂ, lc1 D.C.χ₁ w = nu _ z ∧ lc1 D.C.χ₂ w = nu _ z ∧
    supp (localComponentClass D.π.f w) = {ch (nu _ (z + 1 / 2)), ch (nu _ (z - 1 / 2))} := by
  obtain ⟨e, z, -, hq, hs⟩ := D.st w hw
  refine ⟨z, localChar_eq_unramifiedChar _ w (fun x hx => (D.C.unr w x hx).1) (by rw [hq]), localChar_eq_unramifiedChar _ w (fun x hx => (D.C.unr w x hx).2) (by rw [hq, e]), ?_⟩
  simpa [isobaricSupport] using hs
theorem gam_shift (I : AutomorphicTensorProduct.In) (ν : Hecke k) (w : AutomorphicTensorProduct.Pl k) (z t : ℂ) :
    MeromorphicEq (gam (ch (lch ν w)) (ch (nu _ (z + t))) (ψv w)) fun s => gam (ch (lch ν w)) (ch (nu _ z)) (ψv w) (s + t) := by
  obtain ⟨-, -, G, -⟩ := I.glob k 1 ν.cusp w one_pos
  have ca : Continuous (lch ν w) := Hecke.loc_cont ν w
  have cb : Continuous (nu (ptV k w) z) := nu_cont z
  have O := gamOps (ptV k w) (ψv w) (ch (lch ν w)) (ch (nu _ z)) G (by rw [dim_charClass ca]; exact one_pos) (by rw [dim_charClass cb]; exact one_pos)
    ((cuspidal_charClass ca).gp G) ((cuspidal_charClass cb).gp G)
  have e : tw (nu (ptV k w) t) (ch (nu _ z)) = ch (nu _ (z + t)) := by rw [twist_charClass, add_comm, nu_add]
  have h := (O.2.1 (nu _ t) (nu_cont t)).symm
  rw [e] at h
  exact h.trans (O.2.2.1 t)
theorem loc_id (I : AutomorphicTensorProduct.In) (lc : CharacterLocalFactors) (D : Dat k) (ν : Hecke k) (w : AutomorphicTensorProduct.Pl k) (hw : w ∈ D.Sig → ¬ ν.Unr w) {P₀ Pd₀ ε₀}
    (J : AutomorphicRepresentationsGL.HasPairLAndEpsilonFactors (ν.cusp.loc w) (D.π.f.loc w) (ψv w) P₀ Pd₀ ε₀) {P Pd ε P' Pd' ε'}
    (H : AutomorphicRepresentationsGL.HasPairLAndEpsilonFactors (ν.cusp.loc w) (ch (lc1 D.C.χ₁ w)).out.2 (ψv w) P Pd ε)
    (H' : AutomorphicRepresentationsGL.HasPairLAndEpsilonFactors (ν.cusp.loc w) (ch (lc1 D.C.χ₂ w)).out.2 (ψv w) P' Pd' ε') :
    MeromorphicEq (fun s => ε₀ s * evq w P₀ s / evq w Pd₀ (1 - s)) fun s =>
      (ε s * evq w P s / evq w Pd (1 - s)) * (ε' s * evq w P' s / evq w Pd' (1 - s)) := by
  have u1 := fun x hx => (D.C.unr w x hx).1
  have u2 := fun x hx => (D.C.unr w x hx).2
  have c1 := continuous_localChar_of_unramified _ w u1
  have c2 := continuous_localChar_of_unramified _ w u2
  have R : ∀ s, (ε s * evq w P s / evq w Pd (1 - s)) * (ε' s * evq w P' s / evq w Pd' (1 - s)) =
      gam (ch (lch ν w)) (ch (lc1 D.C.χ₁ w)) (ψv w) s * gam (ch (lch ν w)) (ch (lc1 D.C.χ₂ w)) (ψv w) s := fun s => by
    rw [gam_le I ν w c1 H, gam_le I ν w c2 H']
  simp only [R]
  by_cases m : w ∈ D.Sig
  · obtain ⟨z, e1, e2, hs⟩ := exists_supp_localComponentClass_eq_half_shift D w m
    have h := gam_pi I ν w D.π.2 D.π.f J hs
    have r := hw m
    have ru : ∃ u : (Fv k w)ˣ, ‖u.val‖ = 1 ∧ (lc1 D.C.χ₁ w) u * ν.loc w u ≠ 1 := by
      simp only [Hecke.Unr, not_forall] at r
      obtain ⟨u, hu, hn⟩ := r
      refine ⟨u, hu, ?_⟩
      have : (lc1 D.C.χ₁ w) u = 1 := u1 u hu
      rwa [this, one_mul]
    obtain ⟨p1, p2⟩ := (lc k w (lc1 D.C.χ₁ w) ν c1).2 P Pd ε H |>.2 ru
    subst p1 p2
    obtain ⟨c, f, c0, hm⟩ := gam_mono I ν w c1 H
    have g1 : ∀ s, gam (ch (lch ν w)) (ch (nu _ z)) (ψv w) s = c * (SymplecticTransfer.qv w : ℂ) ^ (-(f * s)) := fun s => by
      rw [← e1, gam_le I ν w c1 H, hm]
      simp [evq]
    have q0 : (SymplecticTransfer.qv w : ℂ) ≠ 0 := by exact_mod_cast (SymplecticTransfer.residueCard_pos₃ w).ne'
    have h1 := gam_shift I ν w z (1 / 2)
    have h2 := gam_shift I ν w z (-(1 / 2))
    filter_upwards [h, h1, h2] with s a1 a2 a3
    rw [a1, a2, sub_eq_add_neg z, a3, e1, e2, g1, g1, g1]
    have : -((f : ℂ) * (s + -(1 / 2))) = -(f * s) + (f : ℂ) / 2 := by ring
    have t : -((f : ℂ) * (s + 1 / 2)) = -(f * s) + -((f : ℂ) / 2) := by ring
    rw [this, t, Complex.cpow_add _ _ q0, Complex.cpow_add _ _ q0, Complex.cpow_neg _ ((f : ℂ) / 2)]
    have : (SymplecticTransfer.qv w : ℂ) ^ ((f : ℂ) / 2) ≠ 0 := by simp [Complex.cpow_eq_zero_iff, q0]
    field_simp
  · exact gam_pi I ν w D.π.2 D.π.f J (supp_localComponentClass_of_notMem I D w m)
end CyclicBaseChange.E.DegreeOneGammaFactors
end
end
section
open NumberField Filter
open scoped Classical
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace CyclicBaseChange.E.LocalFactorPoleOrder
open DirichletSeriesPositivity BaseChangeAndInduction.Ar UnitaryConverseTheorem.SolubleBaseChangeInduction.CyclicInfinitesimalCharacter AutomorphicRepresentationsGL
def GammaPoleCount₂ (M : Multiset ℂ) (t : ℂ) : ℤ := (M.map fun y => pole (t + y)).sum
theorem pole_nn (y : ℂ) : 0 ≤ pole y := by unfold pole; split_ifs <;> norm_num
theorem pole_ne {y : ℂ} (h : pole y ≠ 0) : pole y = 1 ∧ ∃ n : ℕ, y = -n := by
  unfold pole at h ⊢
  split_ifs at h ⊢ with c
  · exact ⟨rfl, c⟩
  · exact absurd rfl h
theorem pole_nat (n : ℕ) : pole (-(n : ℂ)) = 1 := by unfold pole; rw [if_pos ⟨n, rfl⟩]
theorem Qz_nonneg (M : Multiset ℂ) (t : ℂ) : 0 ≤ GammaPoleCount₂ M t := by
  refine Multiset.sum_nonneg fun a ha => ?_
  obtain ⟨y, -, rfl⟩ := Multiset.mem_map.1 ha
  exact pole_nn _
theorem Qz_cons_eq_pole_add (x : ℂ) (M : Multiset ℂ) (t : ℂ) : GammaPoleCount₂ (x ::ₘ M) t = pole (t + x) + GammaPoleCount₂ M t := by simp [GammaPoleCount₂]
theorem gammaPoleCount_eq_zero_of_re_pos {M : Multiset ℂ} {t : ℂ} (h : ∀ y ∈ M, 0 < (t + y).re) : GammaPoleCount₂ M t = 0 := by
  refine Multiset.sum_eq_zero fun a ha => ?_
  obtain ⟨y, hy, rfl⟩ := Multiset.mem_map.1 ha
  exact pole_of_pos (h y hy)
theorem exists_sum_eq_add_nat_of_gammaPoleCount_le : ∀ (k : ℕ) (M M' : Multiset ℂ), Multiset.card M = k → Multiset.card M' = k → (∀ t, GammaPoleCount₂ M t ≤ GammaPoleCount₂ M' t) →
    ∃ D : ℕ, M.sum = M'.sum + D ∧ (D = 0 → M = M') := by
  intro k
  induction k with
  | zero =>
    intro M M' a b _
    rw [Multiset.card_eq_zero.1 a, Multiset.card_eq_zero.1 b]
    exact ⟨0, by simp, fun _ => rfl⟩
  | succ k ih =>
    intro M M' a b h
    have ne : M.toFinset.Nonempty := by
      rw [Multiset.toFinset_nonempty]; intro e; simp [e] at a
    obtain ⟨x₀, hx₀, hmin⟩ := M.toFinset.exists_min_image (fun x => x.re) ne
    have hx : x₀ ∈ M := Multiset.mem_toFinset.1 hx₀
    obtain ⟨M₁, rfl⟩ := Multiset.exists_cons_of_mem hx
    have h0 := h (-x₀)
    rw [Qz_cons_eq_pole_add, neg_add_cancel, show pole 0 = 1 by simpa using pole_nat 0] at h0
    have h1 : GammaPoleCount₂ M' (-x₀) ≠ 0 := by have := Qz_nonneg M₁ (-x₀); omega
    obtain ⟨y₀, hy, hp⟩ : ∃ y₀ ∈ M', pole (-x₀ + y₀) ≠ 0 := by
      by_contra c
      simp only [not_exists, not_and, not_not] at c
      exact h1 (Multiset.sum_eq_zero fun a ha => by
        obtain ⟨y, hy, rfl⟩ := Multiset.mem_map.1 ha
        exact c y hy)
    obtain ⟨-, n, hn⟩ := pole_ne hp
    have xy : x₀ = y₀ + n := by linear_combination -hn
    obtain ⟨M₂, rfl⟩ := Multiset.exists_cons_of_mem hy
    have key : ∀ t, GammaPoleCount₂ M₁ t ≤ GammaPoleCount₂ M₂ t := fun t => by
      have ht := h t
      rw [Qz_cons_eq_pole_add, Qz_cons_eq_pole_add] at ht
      by_cases p : pole (t + y₀) = 0
      · have := pole_nn (t + x₀)
        omega
      · obtain ⟨p1, m, hm⟩ := pole_ne p
        by_cases q : pole (t + x₀) = 0
        · have z : GammaPoleCount₂ M₁ t = 0 := gammaPoleCount_eq_zero_of_re_pos fun y hy' => by
            have e : t + x₀ = (n : ℂ) - m := by rw [xy]; linear_combination hm
            have nm : m < n := by
              by_contra c
              have c' : n ≤ m := not_lt.1 c
              have : t + x₀ = -((m - n : ℕ) : ℂ) := by rw [e, Nat.cast_sub c']; ring
              rw [this, pole_nat] at q
              exact absurd q one_ne_zero
            have r : (t + x₀).re = (n : ℝ) - m := by rw [e]; simp
            have hl := hmin y (Multiset.mem_toFinset.2 (Multiset.mem_cons_of_mem hy'))
            have : (m : ℝ) < n := by exact_mod_cast nm
            simp only [Complex.add_re] at r ⊢
            linarith
          rw [z]; exact Qz_nonneg _ _
        · have q1 := (pole_ne q).1
          omega
    obtain ⟨D, e, d⟩ := ih M₁ M₂ (by simpa using a) (by simpa using b) key
    refine ⟨D + n, ?_, fun z => ?_⟩
    · simp only [Multiset.sum_cons, e, xy]; push_cast; ring
    · have d0 : D = 0 := by omega
      have n0 : n = 0 := by omega
      rw [d d0, xy, n0]; simp
def yw (x : ℤ × ℂ) : ℂ := (x.1.natAbs : ℂ) / 2 - x.2
def oG (Z : Multiset (ℤ × ℂ)) (τ : ℂ) : ℤ := (Z.map fun x => pole (τ + yv x) - pole (1 - τ - x.2 + (x.1.natAbs : ℂ) / 2)).sum
def HasBoundedParameters (Z : Multiset (ℤ × ℂ)) : Prop := ∀ x ∈ Z, |x.2.re| < 1 ∧ 2 ≤ x.1.natAbs
theorem yv_re_pos {x : ℤ × ℂ} (h : |x.2.re| < 1 ∧ 2 ≤ x.1.natAbs) : 0 < (yv x).re := by
  have a := abs_lt.1 h.1
  have b : (2 : ℝ) ≤ x.1.natAbs := by exact_mod_cast h.2
  have e : (yv x).re = x.2.re + (x.1.natAbs : ℝ) / 2 := by
    simp only [yv, Complex.add_re, Complex.div_ofNat_re, Complex.natCast_re]
  rw [e]; linarith [a.1]
theorem yw_re_pos {x : ℤ × ℂ} (h : |x.2.re| < 1 ∧ 2 ≤ x.1.natAbs) : 0 < (yw x).re := by
  have a := abs_lt.1 h.1
  have b : (2 : ℝ) ≤ x.1.natAbs := by exact_mod_cast h.2
  have e : (yw x).re = (x.1.natAbs : ℝ) / 2 - x.2.re := by
    simp only [yw, Complex.sub_re, Complex.div_ofNat_re, Complex.natCast_re]
  rw [e]; linarith [a.2]
theorem multiset_sum_map_neg_int {α : Type} (f : α → ℤ) (M : Multiset α) : (M.map fun x => -f x).sum = -(M.map f).sum := by
  induction M using Multiset.induction_on with
  | empty => simp
  | cons a M ih => simp [ih]; ring
theorem oG_eq_Qz_of_re_neg {Z} (hZ : HasBoundedParameters Z) {τ : ℂ} (h : τ.re < 0) : oG Z τ = GammaPoleCount₂ (Z.map yv) τ := by
  unfold oG GammaPoleCount₂
  rw [Multiset.map_map]
  refine congrArg _ (Multiset.map_congr rfl fun x hx => ?_)
  have := yw_re_pos (hZ x hx)
  have e : 1 - τ - x.2 + (x.1.natAbs : ℂ) / 2 = 1 - τ + yw x := by simp only [yw]; ring
  rw [e, pole_of_pos (y := 1 - τ + yw x) (by simp only [Complex.add_re, Complex.sub_re, Complex.one_re]; linarith), sub_zero]
  rfl
theorem oG_eq_neg_Qz_of_one_lt_re {Z} (hZ : HasBoundedParameters Z) {τ : ℂ} (h : 1 < τ.re) : oG Z τ = -GammaPoleCount₂ (Z.map yw) (1 - τ) := by
  unfold oG GammaPoleCount₂
  rw [Multiset.map_map, ← multiset_sum_map_neg_int]
  refine congrArg _ (Multiset.map_congr rfl fun x hx => ?_)
  have := yv_re_pos (hZ x hx)
  rw [pole_of_pos (y := τ + yv x) (by simp only [Complex.add_re]; linarith), zero_sub]
  simp only [Function.comp, yw]
  congr 2; ring
theorem exists_sum_eq_add_nat_of_order_le_of_re_neg {X Y : Multiset (ℤ × ℂ)} (bX : HasBoundedParameters X) (bY : HasBoundedParameters Y) (cd : Multiset.card X = Multiset.card Y)
    (H : ∀ τ : ℂ, τ.re < 0 → oG X τ ≤ oG Y τ) :
    ∃ D : ℕ, (X.map yv).sum = (Y.map yv).sum + D ∧ (D = 0 → X.map yv = Y.map yv) := by
  refine exists_sum_eq_add_nat_of_gammaPoleCount_le _ _ _ rfl (by simp [cd]) fun t => ?_
  by_cases h : t.re < 0
  · rw [← oG_eq_Qz_of_re_neg bX h, ← oG_eq_Qz_of_re_neg bY h]; exact H t h
  · have p : ∀ {Z}, HasBoundedParameters Z → GammaPoleCount₂ (Z.map yv) t = 0 := fun {Z} b => gammaPoleCount_eq_zero_of_re_pos fun y hy => by
      obtain ⟨x, hx, rfl⟩ := Multiset.mem_map.1 hy
      have := yv_re_pos (b x hx)
      simp only [Complex.add_re]; linarith [not_lt.1 h]
    rw [p bX, p bY]
theorem exists_sum_eq_add_nat_of_order_le_of_one_lt_re {X Y : Multiset (ℤ × ℂ)} (bX : HasBoundedParameters X) (bY : HasBoundedParameters Y) (cd : Multiset.card X = Multiset.card Y)
    (H : ∀ τ : ℂ, 1 < τ.re → oG Y τ ≤ oG X τ) : ∃ D : ℕ, (X.map yw).sum = (Y.map yw).sum + D := by
  obtain ⟨D, e, -⟩ := exists_sum_eq_add_nat_of_gammaPoleCount_le _ (X.map yw) (Y.map yw) rfl (by simp [cd]) fun t => by
    by_cases h : t.re < 0
    · have h' : 1 < (1 - t).re := by simp; linarith
      have := H (1 - t) h'
      rw [oG_eq_neg_Qz_of_one_lt_re bX h', oG_eq_neg_Qz_of_one_lt_re bY h', sub_sub_cancel] at this
      linarith
    · have p : ∀ {Z}, HasBoundedParameters Z → GammaPoleCount₂ (Z.map yw) t = 0 := fun {Z} b => gammaPoleCount_eq_zero_of_re_pos fun y hy => by
        obtain ⟨x, hx, rfl⟩ := Multiset.mem_map.1 hy
        have := yw_re_pos (b x hx)
        simp only [Complex.add_re]; linarith [not_lt.1 h]
      rw [p bX, p bY]
  exact ⟨D, e⟩
section sums
variable {ι : Type} [Fintype ι]
theorem sum_map_shiftedParameters (a : ι → ℤ) (t : ι → ℝ) (Z : ι → Multiset (ℤ × ℂ)) (F f : ℤ × ℂ → ℂ) (e : ι → ℂ)
    (h : ∀ j, ∀ x ∈ Z j, F (x.1 + 2 * a j, x.2 + t j * Complex.I) = f x + e j) :
    ((shT a t Z).map F).sum = ∑ j, (((Z j).map f).sum + Multiset.card (Z j) * e j) := by
  simp only [shT]
  rw [← Multiset.coe_mapAddMonoidHom, map_sum, ← Multiset.coe_sumAddMonoidHom, map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Multiset.coe_sumAddMonoidHom, Multiset.coe_mapAddMonoidHom, Multiset.map_map]
  have e2 : (Z j).map (F ∘ fun x : ℤ × ℂ => (x.1 + 2 * a j, x.2 + (t j : ℂ) * Complex.I)) = (Z j).map fun x => f x + e j :=
    Multiset.map_congr rfl fun x hx => h j x hx
  rw [e2, Multiset.sum_map_add]
  simp
def pf (x : ℤ × ℂ) : ℂ := x.2 + (x.1 : ℂ) / 2
def qf (x : ℤ × ℂ) : ℂ := x.2 - (x.1 : ℂ) / 2
def DoubleMultisetSum (f : ℤ × ℂ → ℂ) (Z : ι → Multiset (ℤ × ℂ)) : ℂ := ∑ j, ((Z j).map f).sum
theorem sum_neg (f : ℤ × ℂ → ℂ) (M : Multiset (ℤ × ℂ)) : (M.map fun x => -f x).sum = -(M.map f).sum := by
  induction M using Multiset.induction_on with
  | empty => simp
  | cons a M ih => simp [ih]; ring
theorem sum_map_shiftedParameters_eq_add (a : ι → ℤ) (t : ι → ℝ) (Z : ι → Multiset (ℤ × ℂ)) (F f : ℤ × ℂ → ℂ) (e : ι → ℂ)
    (h : ∀ j, ∀ x ∈ Z j, F (x.1 + 2 * a j, x.2 + t j * Complex.I) = f x + e j) :
    ((shT a t Z).map F).sum = DoubleMultisetSum f Z + ∑ j, Multiset.card (Z j) * e j := by
  rw [sum_map_shiftedParameters a t Z F f e h, Finset.sum_add_distrib]; rfl
theorem hasBoundedParameters_shiftedParameters {X : ι → Multiset (ℤ × ℂ)} {B : ℕ} (hX : ∀ i, ∀ x ∈ X i, |x.2.re| < 1) {a : ι → ℤ} (t : ι → ℝ)
    (hb : ∀ j, ∀ x ∈ X j, x.1.natAbs ≤ B) (ha : ∀ j, (B : ℤ) + 2 ≤ |a j|) : HasBoundedParameters (shT a t X) := fun x hx => by
  obtain ⟨j, -, hw⟩ := Multiset.mem_sum.1 hx
  obtain ⟨y, hy, rfl⟩ := Multiset.mem_map.1 hw
  refine ⟨by simpa using hX j y hy, ?_⟩
  have h1 := hb j y hy
  have h2 := ha j
  rw [Int.abs_eq_natAbs] at h2
  show 2 ≤ (y.1 + 2 * a j).natAbs
  omega
theorem card_shiftedParameters_congr {X Y : ι → Multiset (ℤ × ℂ)} (cd : ∀ i, Multiset.card (X i) = Multiset.card (Y i)) (a : ι → ℤ) (t : ι → ℝ) :
    Multiset.card (shT a t X) = Multiset.card (shT a t Y) := by
  simp [shT, cd]
theorem infinitesimalCharacter_eq_of_order_le (X Y : ι → Multiset (ℤ × ℂ)) (hX : ∀ i, ∀ x ∈ X i, |x.2.re| < 1) (hY : ∀ i, ∀ x ∈ Y i, |x.2.re| < 1)
    (cd : ∀ i, Multiset.card (X i) = Multiset.card (Y i))
    (H : ∀ a : ι → ℤ, ((∀ j, ((gammaWeightBound X Y : ℕ) : ℤ) + 2 ≤ a j) ∨ (∀ j, ((gammaWeightBound X Y : ℕ) : ℤ) + 2 ≤ -a j)) → ∃ t,
      (∀ τ : ℂ, τ.re < 0 → oG (shT a t X) τ ≤ oG (shT a t Y) τ) ∧ ∀ τ : ℂ, 1 < τ.re → oG (shT a t Y) τ ≤ oG (shT a t X) τ) (i : ι) :
    pz (X i) = pz (Y i) ∧ antiholomorphicExponents (X i) = antiholomorphicExponents (Y i) := by
  set L := gammaWeightBound X Y with hLdef
  let e := Fintype.equivFin ι
  let c : ι → ℕ := fun j => (L + 2) * ((e j : ℕ) + 1)
  have hLc : ∀ j, L + 2 ≤ c j := fun j => Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
  have hL : ∀ j x, x ∈ X j ∨ x ∈ Y j → x.1.natAbs ≤ 2 * c j := fun j x h => by
    have := natAbs_weight_le_bound (i := j) h
    have := hLc j
    omega
  have hz : ∀ j x, x ∈ X j ∨ x ∈ Y j → |x.2.re| < 1 := fun j x h => h.elim (hX j x) (hY j x)
  have hl : ∀ j x, x ∈ X j ∨ x ∈ Y j → |(x.1 : ℝ)| ≤ L := fun j x h => by
    have h1 := natAbs_weight_le_bound (i := j) h
    have : |x.1| ≤ (L : ℤ) := by rw [Int.abs_eq_natAbs]; exact_mod_cast h1
    exact_mod_cast this
  have hc : ∀ i j, i ≠ j → 2 * (((L : ℝ) + 2) / 2) ≤ |((c i : ℕ) : ℝ) - (c j : ℕ)| := fun i j hij => by
    have d : ((e i : ℕ) : ℤ) - (e j : ℕ) ≠ 0 := fun h => hij (e.injective (Fin.ext (by omega)))
    have h1 := Int.one_le_abs d
    have h2 : ((L : ℤ) + 2) ≤ |((c i : ℕ) : ℤ) - (c j : ℕ)| := by
      rw [show ((c i : ℕ) : ℤ) - (c j : ℕ) = ((L : ℤ) + 2) * (((e i : ℕ) : ℤ) - (e j : ℕ)) by
        simp only [c]; push_cast; ring, abs_mul, abs_of_pos (by positivity : (0 : ℤ) < L + 2)]
      nlinarith
    have h3 : ((L : ℝ) + 2) ≤ |((c i : ℕ) : ℝ) - (c j : ℕ)| := by exact_mod_cast h2
    linarith
  obtain ⟨t1, a1, a2⟩ := H (fun j => (c j : ℤ)) (.inl fun j => by exact_mod_cast hLc j)
  obtain ⟨t2, b1, b2⟩ := H (fun j => -(c j : ℤ)) (.inr fun j => by rw [neg_neg]; exact_mod_cast hLc j)
  have sp : ∀ j : ι, ((L : ℤ) + 2) ≤ |((c j : ℕ) : ℤ)| := fun j => by
    rw [abs_of_nonneg (by positivity)]; exact_mod_cast hLc j
  have sn : ∀ j : ι, ((L : ℤ) + 2) ≤ |-((c j : ℕ) : ℤ)| := fun j => by rw [abs_neg]; exact sp j
  have lX : ∀ j, ∀ x ∈ X j, x.1.natAbs ≤ L := fun j x h => natAbs_weight_le_bound (.inl h)
  have lY : ∀ j, ∀ x ∈ Y j, x.1.natAbs ≤ L := fun j x h => natAbs_weight_le_bound (.inr h)
  have bXp := hasBoundedParameters_shiftedParameters hX t1 lX sp
  have bYp := hasBoundedParameters_shiftedParameters hY t1 lY sp
  have bXn := hasBoundedParameters_shiftedParameters hX t2 lX sn
  have bYn := hasBoundedParameters_shiftedParameters hY t2 lY sn
  have cp := card_shiftedParameters_congr cd (fun j => (c j : ℤ)) t1
  have cn := card_shiftedParameters_congr cd (fun j => -(c j : ℤ)) t2
  obtain ⟨D1, e1, z1⟩ := exists_sum_eq_add_nat_of_order_le_of_re_neg bXp bYp cp a1
  obtain ⟨D3, e3⟩ := exists_sum_eq_add_nat_of_order_le_of_one_lt_re bXp bYp cp a2
  obtain ⟨D2, e2, z2⟩ := exists_sum_eq_add_nat_of_order_le_of_re_neg bXn bYn cn b1
  obtain ⟨D4, e4⟩ := exists_sum_eq_add_nat_of_order_le_of_one_lt_re bXn bYn cn b2
  have vp : ∀ (Z : ι → Multiset (ℤ × ℂ)) (t : ι → ℝ), (∀ j, ∀ x ∈ Z j, x.1.natAbs ≤ 2 * c j) →
      ((shT (fun j => (c j : ℤ)) t Z).map yv).sum = DoubleMultisetSum pf Z + ∑ j, Multiset.card (Z j) * ((c j : ℂ) + t j * Complex.I) := fun Z t h =>
    sum_map_shiftedParameters_eq_add _ t Z yv pf _ fun j x hx => by
      rw [yv_add_snd (x.1 + 2 * (c j : ℤ), x.2), gammaShift_add_two_mul₂ x (c j) (h j x hx)]; simp only [pf]; ring
  have vn : ∀ (Z : ι → Multiset (ℤ × ℂ)) (t : ι → ℝ), (∀ j, ∀ x ∈ Z j, x.1.natAbs ≤ 2 * c j) →
      ((shT (fun j => -(c j : ℤ)) t Z).map yv).sum = DoubleMultisetSum qf Z + ∑ j, Multiset.card (Z j) * ((c j : ℂ) + t j * Complex.I) := fun Z t h =>
    sum_map_shiftedParameters_eq_add _ t Z yv qf _ fun j x hx => by
      rw [yv_add_snd (x.1 + 2 * (-(c j : ℤ)), x.2), gammaShift_sub_two_mul₂ x (c j) (h j x hx)]; simp only [qf]; ring
  have ywv : ∀ (l : ℤ) (z : ℂ), yw (l, z) = yv (l, -z) := fun l z => by simp only [yw, yv]; ring
  have wp : ∀ (Z : ι → Multiset (ℤ × ℂ)) (t : ι → ℝ), (∀ j, ∀ x ∈ Z j, x.1.natAbs ≤ 2 * c j) →
      ((shT (fun j => (c j : ℤ)) t Z).map yw).sum = DoubleMultisetSum (fun x => -qf x) Z + ∑ j, Multiset.card (Z j) * ((c j : ℂ) - t j * Complex.I) := fun Z t h =>
    sum_map_shiftedParameters_eq_add _ t Z yw _ _ fun j x hx => by
      rw [ywv, show yv (x.1 + 2 * (c j : ℤ), -(x.2 + t j * Complex.I)) = yv ((x.1, -(x.2 + t j * Complex.I)).1 + 2 * (c j : ℤ), (x.1, -(x.2 + t j * Complex.I)).2) from rfl,
        gammaShift_add_two_mul₂ (x.1, -(x.2 + t j * Complex.I)) (c j) (h j x hx)]; simp only [qf]; ring
  have wn : ∀ (Z : ι → Multiset (ℤ × ℂ)) (t : ι → ℝ), (∀ j, ∀ x ∈ Z j, x.1.natAbs ≤ 2 * c j) →
      ((shT (fun j => -(c j : ℤ)) t Z).map yw).sum = DoubleMultisetSum (fun x => -pf x) Z + ∑ j, Multiset.card (Z j) * ((c j : ℂ) - t j * Complex.I) := fun Z t h =>
    sum_map_shiftedParameters_eq_add _ t Z yw _ _ fun j x hx => by
      rw [ywv, show yv (x.1 + 2 * (-(c j : ℤ)), -(x.2 + t j * Complex.I)) = yv ((x.1, -(x.2 + t j * Complex.I)).1 + 2 * (-(c j : ℤ)), (x.1, -(x.2 + t j * Complex.I)).2) from rfl,
        gammaShift_sub_two_mul₂ (x.1, -(x.2 + t j * Complex.I)) (c j) (h j x hx)]; simp only [pf]; ring
  have sg : ∀ (f : ℤ × ℂ → ℂ) (Z : ι → Multiset (ℤ × ℂ)), DoubleMultisetSum (fun x => -f x) Z = -DoubleMultisetSum f Z := fun f Z => by
    simp only [DoubleMultisetSum, sum_neg, Finset.sum_neg_distrib]
  have hXc : ∀ j, ∀ x ∈ X j, x.1.natAbs ≤ 2 * c j := fun j x h => hL j x (.inl h)
  have hYc : ∀ j, ∀ x ∈ Y j, x.1.natAbs ≤ 2 * c j := fun j x h => hL j x (.inr h)
  rw [vp X t1 hXc, vp Y t1 hYc] at e1
  rw [vn X t2 hXc, vn Y t2 hYc] at e2
  rw [wp X t1 hXc, wp Y t1 hYc, sg, sg] at e3
  rw [wn X t2 hXc, wn Y t2 hYc, sg, sg] at e4
  simp only [cd] at e1 e2 e3 e4
  have d14 : ((D1 + D4 : ℕ) : ℂ) = 0 := by push_cast; linear_combination -e1 - e4
  have d23 : ((D2 + D3 : ℕ) : ℂ) = 0 := by push_cast; linear_combination -e2 - e3
  have d14' : D1 + D4 = 0 := by exact_mod_cast d14
  have d23' : D2 + D3 = 0 := by exact_mod_cast d23
  have Hp := z1 (by omega)
  have Hn := z2 (by omega)
  refine ⟨helperT (fun j => (c j : ℤ)) t1 (fun j => (c j : ℝ)) (fun x => x.2 + (x.1 : ℂ) / 2) (((L : ℝ) + 2) / 2)
    (fun j x h => by simpa using gammaShift_add_two_mul₂ x (c j) (hL j x h)) (fun j x h => ?_) hc Hp i,
    helperT (fun j => -(c j : ℤ)) t2 (fun j => (c j : ℝ)) (fun x => x.2 - (x.1 : ℂ) / 2) (((L : ℝ) + 2) / 2)
    (fun j x h => by simpa using gammaShift_sub_two_mul₂ x (c j) (hL j x h)) (fun j x h => ?_) hc Hn i⟩
  · have a := abs_lt.1 (hz j x h); have b := abs_le.1 (hl j x h)
    simp only [Complex.add_re, Complex.div_ofNat_re, Complex.intCast_re]
    rw [abs_lt]; constructor <;> linarith
  · have a := abs_lt.1 (hz j x h); have b := abs_le.1 (hl j x h)
    simp only [Complex.sub_re, Complex.div_ofNat_re, Complex.intCast_re]
    rw [abs_lt]; constructor <;> linarith
end sums
end CyclicBaseChange.E.LocalFactorPoleOrder
end
end
section
open NumberField Filter
open scoped Classical
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace CyclicBaseChange.E.DegreeOneGammaFactors
open AutomorphicRepresentationsGL hiding IsCusp SCusp blk WBC
open AdelicSymplecticBasics (Fv)
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement AutomorphicTensorProduct BaseChangeAndInduction
open TwistedEulerPolynomials
open LocalHarmonicAnalysis.LinkedSegments (Cl supp Cu dm IsGenericClass)
variable {k : Fld} [NumberField k]
def DualLocalFactorProduct (Pd : Fin 2 → AutomorphicTensorProduct.Pl k → Polynomial ℂ) (T : Finset (AutomorphicTensorProduct.Pl k)) (s : ℂ) : ℂ := ∏ w ∈ T, ∏ i, evq w (Pd i w) (1 - s)
def FiniteEpsilonPolynomialProduct (P : Fin 2 → AutomorphicTensorProduct.Pl k → Polynomial ℂ) (ε : Fin 2 → AutomorphicTensorProduct.Pl k → ℂ → ℂ) (T : Finset (AutomorphicTensorProduct.Pl k)) (s : ℂ) : ℂ :=
  ∏ w ∈ T, ∏ i, ε i w s * evq w (P i w) s
def ComplexGammaFactorProduct (l : Fin 2 → CP k → ℤ) (t : Fin 2 → CP k → ℝ) (l' : CP k → ℤ) (r' : CP k → ℝ) (s : ℂ) : ℂ :=
  ∏ w, ∏ i, gC (l i w + l' w) ((t i w + r' w) * Complex.I) s
theorem mem2 (I : AutomorphicTensorProduct.In) (π : CF k) (hr : π.rk ≠ 1) (u : π.f.Unitary) (ν : Hecke k) (hν : UH ν) (T : Finset (AutomorphicTensorProduct.Pl k))
    (hs : ∀ v ∉ T, (π.f.loc v).Sph) (hu : ∀ v ∉ T, ν.Unr v) :
    ∃ E : ℂ → ℂ, Differentiable ℂ E ∧ RankinSelbergTheory.Poly E ∧ ∀ s : ℂ, 1 < s.re → HasProd (fun v : {v // v ∉ T} =>
      (eM (sat (π.f.loc v.1)) (ν.loc v.1 (SymplecticTransfer.unif v.1)) ((SymplecticTransfer.qv v.1 : ℂ) ^ (-s)))⁻¹) (E s) := by
  have su : ν.cusp.Unitary := ν.unitary_iff.2 hν
  have sA : RankinSelbergTheory.Sat π.f T (UnitarityOfLifts.sa I.glob π) := fun v hv => (UnitarityOfLifts.sa_spec I.glob π v (hs v hv)).1
  have sB : RankinSelbergTheory.Sat ν.cusp T (fun v _ => (ν.loc v (SymplecticTransfer.unif v) : ℂ)) := fun v hv =>
    ((LocalCoefficients.BaseChangeRankOne.one_loc ν v).hecke (Hecke.loc_cont ν v) _).2 ⟨hu v hv, rfl⟩
  obtain ⟨E, d, p, h, -⟩ := (I.part k π.rk 1 π.f ν.cusp T _ _ π.2 one_pos u su sA sB).1 fun t ⟨e, _⟩ => hr e
  refine ⟨E, d, p, fun s h1 => ?_⟩
  have e : (fun v : {v // v ∉ T} => (eM (sat (π.f.loc v.1)) (ν.loc v.1 (SymplecticTransfer.unif v.1)) ((SymplecticTransfer.qv v.1 : ℂ) ^ (-s)))⁻¹) =
      fun v : {v // v ∉ T} => (RankinSelbergTheory.eul (UnitarityOfLifts.sa I.glob π v.1) (fun _ : Fin 1 => (ν.loc v.1 (SymplecticTransfer.unif v.1) : ℂ)) ((SymplecticTransfer.qv v.1 : ℂ) ^ (-s)))⁻¹ :=
    funext fun v => by rw [(UnitarityOfLifts.sa_spec I.glob π v.1 (hs v.1 v.2)).2, eulerFactor_multiset_eq]
  rw [e]; exact h s h1
theorem ev_unr (I : AutomorphicTensorProduct.In) (π : CF k) (ν : Hecke k) {v : AutomorphicTensorProduct.Pl k} (s : (π.f.loc v).Sph) (hu : ν.Unr v) {P Pd ε}
    (J : AutomorphicRepresentationsGL.HasPairLAndEpsilonFactors (ν.cusp.loc v) (π.f.loc v) (ψv v) P Pd ε) (x : ℂ) :
    P.eval x = eM (sat (π.f.loc v)) (ν.loc v (SymplecticTransfer.unif v)) x ∧
      Pd.eval x = eM ((sat (π.f.loc v)).map (·⁻¹)) ((ν.loc v (SymplecticTransfer.unif v) : ℂ))⁻¹ x := by
  obtain ⟨g, gn, G, -⟩ := I.glob k 1 ν.cusp v one_pos
  obtain ⟨g', gn', -⟩ := I.glob k _ π.f v π.2
  obtain ⟨⟨α, a, e⟩, -⟩ := (I.glob k _ π.f v π.2).2.2.2.2.2.2.2.2.2.1 s
  have hB : HeckeM (ν.cusp.loc v) (fun _ : Fin 1 => (ν.loc v (SymplecticTransfer.unif v) : ℂ)) :=
    ((LocalCoefficients.BaseChangeRankOne.one_loc ν v).hecke (Hecke.loc_cont ν v) _).2 ⟨hu, rfl⟩
  obtain ⟨p1, p2, -⟩ := RankinSelbergTheory.le_unr one_pos π.2 g g' hB a G.1 G.2 gn gn' J
  have e2 : (ms α).map (·⁻¹) = ms (fun i => (α i)⁻¹) := by simp [ms, Function.comp_def]
  rw [p1, p2, e, e2, RankinSelbergTheory.rankinSelbergEulerPolynomial_eval, RankinSelbergTheory.rankinSelbergEulerPolynomial_eval, eulerFactor_multiset_eq, eulerFactor_multiset_eq, RankinSelbergTheory.eul_comm]
  refine ⟨rfl, ?_⟩
  rw [RankinSelbergTheory.eul_comm]
  rfl
theorem differentiable_localPolynomialEval (w : AutomorphicTensorProduct.Pl k) (P : Polynomial ℂ) : Differentiable ℂ (evq w P) := fun s => by
  have q0 : (SymplecticTransfer.qv w : ℂ) ≠ 0 := by exact_mod_cast (SymplecticTransfer.residueCard_pos₃ w).ne'
  exact (P.differentiable _).comp s (DifferentiableAt.const_cpow differentiableAt_id.neg (Or.inl q0))
theorem part_id {g : AutomorphicTensorProduct.Pl k → ℂ} {a e : ℂ} (T : Finset (AutomorphicTensorProduct.Pl k)) (h : HasProd (fun w => (g w)⁻¹) a) (h0 : ∀ w ∈ T, g w ≠ 0)
    (he : HasProd (fun v : {v // v ∉ T} => (g v.1)⁻¹) e) : e = a * ∏ w ∈ T, g w := by
  have := BaseChangeAndInduction.Ai.hasProd_compl T (x := fun w => (g w)⁻¹) (fun i hi => inv_ne_zero (h0 i hi)) h
  simpa using he.unique this
theorem nz1 (I : AutomorphicTensorProduct.In) (ν : Hecke k) (w : AutomorphicTensorProduct.Pl k) {χ : Chr (ptV k w)} (c : Continuous χ) {P Pd ε}
    (H : AutomorphicRepresentationsGL.HasPairLAndEpsilonFactors (ν.cusp.loc w) (ch χ).out.2 (ψv w) P Pd ε) :
    ∀ᶠ s in codiscrete ℂ, ε s * evq w P s ≠ 0 ∧ evq w Pd (1 - s) ≠ 0 := by
  obtain ⟨c', f, c0, hm⟩ := gam_mono I ν w c H
  have q0 : (SymplecticTransfer.qv w : ℂ) ≠ 0 := by exact_mod_cast (SymplecticTransfer.residueCard_pos₃ w).ne'
  have o := LocalHarmonicAnalysis.WhittakerTypeLFactors.LE.one H
  have a1 : ∀ᶠ s in codiscrete ℂ, evq w P s ≠ 0 := (BaseChangeAndInduction.G.isMeromorphicNowhereLocallyZero_evalQPow (x := ptV k w) o.1).ne
  have a2 : ∀ᶠ s in codiscrete ℂ, evq w Pd (1 - s) ≠ 0 := ((BaseChangeAndInduction.G.isMeromorphicNowhereLocallyZero_evalQPow (x := ptV k w) o.2).refl 1).ne
  filter_upwards [a1, a2] with s b1 b2
  refine ⟨mul_ne_zero ?_ b1, b2⟩
  rw [hm]
  exact mul_ne_zero c0 (by simp [Complex.cpow_eq_zero_iff, q0])
theorem ind1 [IsTotallyComplex k] (χ : Hecke k) {e t l r} (hi : AtInf χ e t l r) :
    RankinSelbergTheory.Ind χ.cusp 0 0 (fun w _ => l w) (fun w _ => (r w : ℂ) * Complex.I) := by
  obtain ⟨E, iE, pE⟩ := BaseChangeAndInduction.Ar.ex_ind LocalHarmonicAnalysis.locAll.2.1 χ.cusp
  have h : ∀ w i, E w i = (l w, (r w : ℂ) * Complex.I) := fun w i => by
    have a := pE w
    rw [Hecke.complexParam_cusp_eq LocalHarmonicAnalysis.locAll.2.1 χ w (l w) (r w * Complex.I) (hi.2 w)] at a
    have : E w i ∈ ({(l w, (r w : ℂ) * Complex.I)} : Multiset (ℤ × ℂ)) := by
      rw [a]; exact Multiset.mem_map_of_mem _ (Finset.mem_univ i)
    exact Multiset.mem_singleton.1 this
  simpa only [h] using iE
theorem arch_eq [IsTotallyComplex k] (M : TotallyRealFunctoriality.MbX) (D : Dat k) (ν : Hecke k) (su : ν.cusp.Unitary) {e' t' l' r'} (hA : AtInf ν e' t' l' r')
    {a b : ℂ → ℂ} (h : RankinSelbergTheory.Gam ν.cusp D.π.f a b) : MeromorphicEq (fun s => a s / b s) (ComplexGammaFactorProduct D.l D.t l' r') := by
  obtain ⟨A, iA, pA⟩ := BaseChangeAndInduction.Ar.ex_ind LocalHarmonicAnalysis.locAll.2.1 D.π.f
  have hs := M k 1 _ ν.cusp D.π.f _ _ _ _ _ _ _ _ a b one_pos D.π.2 su D.uni (ind1 ν hA) iA h
  refine MeromorphicEq.trans hs (MeromorphicEq.of_eq fun s => ?_)
  haveI : IsEmpty (RP k) := ⟨fun w => absurd w.2 (InfinitePlace.not_isReal_iff_isComplex.2 (IsTotallyComplex.isComplex w.1))⟩
  simp only [TotallyRealFunctoriality.gP, ComplexGammaFactorProduct, Finset.univ_eq_empty, Finset.prod_empty, one_mul, Fin.prod_univ_one]
  refine Finset.prod_congr rfl fun w _ => ?_
  have e : ∀ g : ℤ × ℂ → ℂ, ∏ j, g (A w j) = ((D.π.f.parC w).map g).prod := fun g => by
    rw [pA, Multiset.map_map]; rfl
  rw [e fun p => gC (l' w + p.1) ((r' w : ℂ) * Complex.I + p.2) s, D.par w]
  simp only [Multiset.insert_eq_cons, Multiset.map_cons, Multiset.map_singleton, Multiset.prod_cons, Multiset.prod_singleton,
    Fin.prod_univ_two]
  congr 1 <;> (rw [add_comm (l' w)]; congr 1; push_cast; ring)
end CyclicBaseChange.E.DegreeOneGammaFactors
end
end
section
open NumberField Filter Topology
open scoped Classical
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace CyclicBaseChange.E.DegreeOneGammaFactors
open AutomorphicRepresentationsGL hiding IsCusp SCusp blk WBC
open AdelicSymplecticBasics (Fv)
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement AutomorphicTensorProduct BaseChangeAndInduction
open TwistedEulerPolynomials
open LocalHarmonicAnalysis.LinkedSegments (Cl supp Cu dm IsGenericClass)
variable {k : Fld} [NumberField k]
theorem twisted_functional_equation_localFactorProduct [IsTotallyComplex k] (I : AutomorphicTensorProduct.In) (M : TotallyRealFunctoriality.MbX) (lc : CharacterLocalFactors) (D : Dat k) (ν : Hecke k) (hν : UH ν)
    (hS : ∀ v ∈ D.Sig, ¬ ν.Unr v) {e' t' l' r'} (hA : AtInf ν e' t' l' r') {P Pd : Fin 2 → AutomorphicTensorProduct.Pl k → Polynomial ℂ}
    {ε : Fin 2 → AutomorphicTensorProduct.Pl k → ℂ → ℂ}
    (HL : ∀ w, AutomorphicRepresentationsGL.HasPairLAndEpsilonFactors (ν.cusp.loc w) (ch (lc1 D.C.χ₁ w)).out.2 (ψv w) (P 0 w) (Pd 0 w) (ε 0 w) ∧
      AutomorphicRepresentationsGL.HasPairLAndEpsilonFactors (ν.cusp.loc w) (ch (lc1 D.C.χ₂ w)).out.2 (ψv w) (P 1 w) (Pd 1 w) (ε 1 w)) :
    ∀ᶠ T in atTop, UnC T ν.χ ∧ ∃ E E', ContinuesPartialLProduct T (D.C.χ₁ * ν.χ) (D.C.χ₂ * ν.χ) E ∧ ContinuesPartialLProduct T (D.C.χ₂ * ν.χ)⁻¹ (D.C.χ₁ * ν.χ)⁻¹ E' ∧
      ∀ᶠ s in codiscrete ℂ, ComplexGammaFactorProduct D.l D.t l' r' s * FiniteEpsilonPolynomialProduct P ε T s ≠ 0 ∧ DualLocalFactorProduct Pd T s ≠ 0 ∧
        E s * DualLocalFactorProduct Pd T s = ComplexGammaFactorProduct D.l D.t l' r' s * FiniteEpsilonPolynomialProduct P ε T s * E' (1 - s) := by
  have rk1 : D.π.rk ≠ 1 := by rw [D.two]; norm_num
  have su : ν.cusp.Unitary := ν.unitary_iff.2 hν
  have u := D.uni
  obtain ⟨a, b, hab⟩ := I.fe k 1 _ ν.cusp D.π.f one_pos D.π.2 su u
  have hG := hab _ _ su u (RankinSelbergTheory.WhittakerModels.same_self _) (RankinSelbergTheory.WhittakerModels.same_self _)
  obtain ⟨P₀, Pd₀, ε₀, J⟩ := AutomorphicTensorProduct.Ar.exists_jpss_factors I ν.cusp D.π.f one_pos D.π.2
  obtain ⟨f, fd, F, df, pf, dfd, pfd, hp, fe, hF, hc⟩ := TotallyRealFunctoriality.ks one_pos D.π.2 rk1.symm su u hG J
  have ram : {v : AutomorphicTensorProduct.Pl k | ¬ ν.Unr v}.Finite := by
    have := UnitarityOfLifts.glob_sph I.glob (cf ν.cusp one_pos)
    refine (Filter.eventually_cofinite.1 this).subset fun v hv h => hv ((sph_unr ν).1 h)
  filter_upwards [eventually_ge_atTop (D.Sig ∪ ram.toFinset ∪ F)] with T hT
  have nS : ∀ v ∉ T, v ∉ D.Sig := fun v hv m => hv (hT (by simp [m]))
  have nF : ∀ v ∉ T, v ∉ F := fun v hv m => hv (hT (by simp [m]))
  have nR : ∀ v ∉ T, ν.Unr v := fun v hv => by
    by_contra h
    exact hv (hT (by simp [h]))
  have sph : ∀ v ∉ T, (D.π.f.loc v).Sph := fun v hv => (D.sph v (nS v hv)).1 _ (Multiset.mem_singleton_self _)
  have sat2 : ∀ v ∉ T, sat (D.π.f.loc v) = {(D.C.χ₁ (localIdeleEmbedding₂ v (SymplecticTransfer.unif v)) : ℂ), (D.C.χ₂ (localIdeleEmbedding₂ v (SymplecticTransfer.unif v)) : ℂ)} := fun v hv => by
    simpa [satI] using (D.sph v (nS v hv)).2
  have sd := fun v hv => AutomorphicTensorProduct.sat_dual I.glob I.exp D.π.2 u (sph v hv)
  obtain ⟨E, d, p, h⟩ := mem2 I D.π rk1 u ν hν T sph nR
  obtain ⟨E', d', p', h'⟩ := mem2 I (cf D.π.f.dual D.π.2) rk1 u.dual (ν.pow (-1)) (UH_pow_neg_one hν) T (fun v hv => (sd v hv).1)
    (fun v hv => (unr_inv ν v).2 (nR v hv))
  have nzE : ∀ (w : AutomorphicTensorProduct.Pl k) (s : ℂ), 2 ≤ s.re → evq w (P₀ w) s ≠ 0 ∧ evq w (Pd₀ w) s ≠ 0 := fun w s hs =>
    (I.exp k 1 ν.cusp w one_pos su).2.1 _ D.π.f _ _ _ D.π.2 u (J w) s (by linarith)
  have hE : E = fun s => f s * ∏ w ∈ T, evq w (P₀ w) s := by
    refine RankinSelbergTheory.C4.ext_lR d (df.mul (Differentiable.fun_finsetProd fun w _ => differentiable_localPolynomialEval w _)) (LocalHarmonicAnalysis.MirabolicRankinSelberg.ev_lR.2 ⟨2, fun s hs => ?_⟩)
    have hs' : (2 : ℝ) ≤ s.re := hs.le
    refine part_id (g := fun w => evq w (P₀ w) s) T (hp s hs').1 (fun w _ => (nzE w s hs').1) ?_
    have e : (fun v : {v // v ∉ T} => (evq v.1 (P₀ v.1) s)⁻¹) = fun v : {v // v ∉ T} =>
        (eM (sat (D.π.f.loc v.1)) (ν.loc v.1 (SymplecticTransfer.unif v.1)) ((SymplecticTransfer.qv v.1 : ℂ) ^ (-s)))⁻¹ := funext fun v => by
      rw [evq, (ev_unr I D.π ν (sph _ v.2) (nR _ v.2) (J v.1) _).1]
    rw [e]; exact h s (by linarith)
  have hE' : E' = fun s => fd s * ∏ w ∈ T, evq w (Pd₀ w) s := by
    refine RankinSelbergTheory.C4.ext_lR d' (dfd.mul (Differentiable.fun_finsetProd fun w _ => differentiable_localPolynomialEval w _)) (LocalHarmonicAnalysis.MirabolicRankinSelberg.ev_lR.2 ⟨2, fun s hs => ?_⟩)
    have hs' : (2 : ℝ) ≤ s.re := hs.le
    refine part_id (g := fun w => evq w (Pd₀ w) s) T (hp s hs').2 (fun w _ => (nzE w s hs').2) ?_
    have e : (fun v : {v // v ∉ T} => (evq v.1 (Pd₀ v.1) s)⁻¹) = fun v : {v // v ∉ T} =>
        (eM (sat (D.π.f.dual.loc v.1)) ((ν.pow (-1)).loc v.1 (SymplecticTransfer.unif v.1)) ((SymplecticTransfer.qv v.1 : ℂ) ^ (-s)))⁻¹ := funext fun v => by
      rw [evq, (ev_unr I D.π ν (sph _ v.2) (nR _ v.2) (J v.1) _).2, (sd _ v.2).2, loc_inv, Units.val_inv_eq_inv_val]
    rw [e]; exact h' s (by linarith)
  refine ⟨⟨ν.cont, hν, fun v hv x hx => ?_⟩, E, E', ⟨d, p, fun s h1 => ?_⟩, ⟨d', p', fun s h1 => ?_⟩, ?_⟩
  · have := nR v hv x hx
    rwa [Hecke.loc_apply] at this
  · convert h s h1 using 2 with v
    rw [sat2 v.1 v.2, eM_pair, Hecke.loc_apply]
    simp [mul_assoc]
  · convert h' s h1 using 2 with v
    show _ = (eM (sat (D.π.f.dual.loc v.1)) _ _)⁻¹
    rw [(sd _ v.2).2, sat2 v.1 v.2, loc_inv, Hecke.loc_apply]
    simp only [Units.val_inv_eq_inv_val]
    rw [eM_dual]
    simp only [MonoidHom.inv_apply, MonoidHom.mul_apply, Units.val_inv_eq_inv_val, Units.val_mul]
  · have c1 := fun w => continuous_localChar_of_unramified D.C.χ₁ w fun x hx => (D.C.unr w x hx).1
    have c2 := fun w => continuous_localChar_of_unramified D.C.χ₂ w fun x hx => (D.C.unr w x hx).2
    have hw : ∀ᶠ s in codiscrete ℂ, ∀ w ∈ T, ((ε 0 w s * evq w (P 0 w) s ≠ 0 ∧ evq w (Pd 0 w) (1 - s) ≠ 0) ∧
        (ε 1 w s * evq w (P 1 w) s ≠ 0 ∧ evq w (Pd 1 w) (1 - s) ≠ 0)) ∧ evq w (Pd₀ w) (1 - s) ≠ 0 ∧
        ε₀ w s * evq w (P₀ w) s / evq w (Pd₀ w) (1 - s) = (ε 0 w s * evq w (P 0 w) s / evq w (Pd 0 w) (1 - s)) *
          (ε 1 w s * evq w (P 1 w) s / evq w (Pd 1 w) (1 - s)) := (Filter.eventually_all_finset T).2 fun w _ => by
      have a0 : ∀ᶠ s in codiscrete ℂ, evq w (Pd₀ w) (1 - s) ≠ 0 :=
        ((BaseChangeAndInduction.G.isMeromorphicNowhereLocallyZero_evalQPow (x := ptV k w) (LocalHarmonicAnalysis.WhittakerTypeLFactors.LE.one (J w)).2).refl 1).ne
      filter_upwards [nz1 I ν w (c1 w) (HL w).1, nz1 I ν w (c2 w) (HL w).2, a0,
        loc_id I lc D ν w (hS w) (J w) (HL w).1 (HL w).2] with s b1 b2 b3 b4
      exact ⟨⟨b1, b2⟩, b3, b4⟩
    filter_upwards [hw, arch_eq M D ν su hA hG, AutomorphicTensorProduct.Ar.gam_ne hG, (AutomorphicTensorProduct.Ar.meromorphic_gammaFactor_ratio hG).ne] with s h1 h2 h3 h4
    have G0 : ComplexGammaFactorProduct D.l D.t l' r' s ≠ 0 := h2 ▸ h4
    have B0 : FiniteEpsilonPolynomialProduct P ε T s ≠ 0 := Finset.prod_ne_zero_iff.2 fun w m => by
      rw [Fin.prod_univ_two]; exact mul_ne_zero (h1 w m).1.1.1 (h1 w m).1.2.1
    have A0 : DualLocalFactorProduct Pd T s ≠ 0 := Finset.prod_ne_zero_iff.2 fun w m => by
      rw [Fin.prod_univ_two]; exact mul_ne_zero (h1 w m).1.1.2 (h1 w m).1.2.2
    have pd0 : (∏ w ∈ T, evq w (Pd₀ w) (1 - s)) ≠ 0 := Finset.prod_ne_zero_iff.2 fun w m => (h1 w m).2.1
    refine ⟨mul_ne_zero G0 B0, A0, ?_⟩
    have hfin : (∏ᶠ w, ε₀ w s) = ∏ w ∈ T, ε₀ w s := finprod_eq_prod_of_mulSupport_subset _ fun w hw => by
      by_contra c
      exact hw (hF w (nF w c) s)
    have fe1 := fe (1 - s)
    simp only [sub_sub_cancel] at fe1
    rw [hfin] at fe1
    have key : (∏ w ∈ T, ε₀ w s) * (∏ w ∈ T, evq w (P₀ w) s) * DualLocalFactorProduct Pd T s = FiniteEpsilonPolynomialProduct P ε T s * ∏ w ∈ T, evq w (Pd₀ w) (1 - s) := by
      have e : (∏ w ∈ T, ε₀ w s) * (∏ w ∈ T, evq w (P₀ w) s) / (∏ w ∈ T, evq w (Pd₀ w) (1 - s)) = FiniteEpsilonPolynomialProduct P ε T s / DualLocalFactorProduct Pd T s := by
        rw [← Finset.prod_mul_distrib, ← Finset.prod_div_distrib, FiniteEpsilonPolynomialProduct, DualLocalFactorProduct, ← Finset.prod_div_distrib]
        refine Finset.prod_congr rfl fun w m => ?_
        rw [(h1 w m).2.2, Fin.prod_univ_two, Fin.prod_univ_two, div_mul_div_comm]
      exact (div_eq_div_iff pd0 A0).1 e
    have hGb : ComplexGammaFactorProduct D.l D.t l' r' s * b s = a s := by rw [← h2]; field_simp
    refine mul_left_cancel₀ h3 ?_
    rw [hE, hE']
    simp only
    linear_combination ((∏ w ∈ T, evq w (P₀ w) s) * DualLocalFactorProduct Pd T s) * fe1 + (a s * fd (1 - s)) * key -
      (fd (1 - s) * FiniteEpsilonPolynomialProduct P ε T s * ∏ w ∈ T, evq w (Pd₀ w) (1 - s)) * hGb
end CyclicBaseChange.E.DegreeOneGammaFactors
end
end
section
open NumberField Filter
open scoped Classical
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace CyclicBaseChange.E.LocalFactorPoleOrder
open AutomorphicRepresentationsGL hiding IsCusp SCusp blk WBC
open AdelicSymplecticBasics (Fv)
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement AutomorphicTensorProduct BaseChangeAndInduction
open TwistedEulerPolynomials DegreeOneGammaFactors
open BaseChangeAndInduction.Ar UnitaryConverseTheorem.SolubleBaseChangeInduction.CyclicInfinitesimalCharacter
variable {k : Fld} [NumberField k]
def cX (X : Multiset (ℤ × ℂ)) : ℂ := (X.map fun x => Complex.I ^ x.1.natAbs).prod
theorem multiset_constant_ne_zero (X : Multiset (ℤ × ℂ)) : cX X ≠ 0 := Multiset.prod_ne_zero fun h => by
  obtain ⟨x, -, e⟩ := Multiset.mem_map.1 h
  exact pow_ne_zero _ Complex.I_ne_zero e
def gM (X : Multiset (ℤ × ℂ)) (s : ℂ) : ℂ := (X.map fun x => gC x.1 x.2 s).prod
theorem gM_eq (X : Multiset (ℤ × ℂ)) (s : ℂ) : gM X s = cX X * Ar.gR X s := by
  simp only [gM, cX, Ar.gR, gC, mul_div_assoc, Multiset.prod_map_mul]
theorem gM_add (X Y : Multiset (ℤ × ℂ)) (s : ℂ) : gM (X + Y) s = gM X s * gM Y s := by simp [gM]
theorem shiftedParameters_add {ι : Type} [Fintype ι] (a : ι → ℤ) (t : ι → ℝ) (X Y : ι → Multiset (ℤ × ℂ)) :
    shT a t (fun i => X i + Y i) = shT a t X + shT a t Y := by
  simp only [shT, Multiset.map_add, Finset.sum_add_distrib]
theorem gammaProduct_shiftedParameters {ι : Type} [Fintype ι] (a : ι → ℤ) (t : ι → ℝ) (Y : ι → Multiset (ℤ × ℂ)) (s : ℂ) :
    gM (shT a t Y) s = ∏ w, ((Y w).map fun x => gC (x.1 + 2 * a w) (x.2 + t w * Complex.I) s).prod := by
  simp only [gM, shT]
  rw [← Multiset.coe_mapAddMonoidHom, map_sum, Multiset.prod_sum]
  refine Finset.prod_congr rfl fun w _ => ?_
  rw [Multiset.coe_mapAddMonoidHom, Multiset.map_map]
  rfl
theorem arch_c [IsTotallyComplex k] (M : TotallyRealFunctoriality.MbX) (π : CF k) (u : π.f.Unitary) (ν : Hecke k) (su : ν.cusp.Unitary) (a : CP k → ℤ) (t : CP k → ℝ)
    (hA : AtInf ν 0 0 (fun w => 2 * a w) t) {x y : ℂ → ℂ} (h : RankinSelbergTheory.Gam ν.cusp π.f x y) :
    MeromorphicEq (fun s => x s / y s) (gM (shT a t fun w => π.f.parC w)) := by
  obtain ⟨A, iA, pA⟩ := BaseChangeAndInduction.Ar.ex_ind LocalHarmonicAnalysis.locAll.2.1 π.f
  have hs := M k 1 _ ν.cusp π.f _ _ _ _ _ _ _ _ x y one_pos π.2 su u (ind1 ν hA) iA h
  refine MeromorphicEq.trans hs (MeromorphicEq.of_eq fun s => ?_)
  haveI : IsEmpty (RP k) := ⟨fun w => absurd w.2 (InfinitePlace.not_isReal_iff_isComplex.2 (IsTotallyComplex.isComplex w.1))⟩
  simp only [TotallyRealFunctoriality.gP, Finset.univ_eq_empty, Finset.prod_empty, one_mul, Fin.prod_univ_one]
  rw [gammaProduct_shiftedParameters]
  refine Finset.prod_congr rfl fun w _ => ?_
  have e : ∀ g : ℤ × ℂ → ℂ, ∏ j, g (A w j) = ((π.f.parC w).map g).prod := fun g => by
    rw [pA, Multiset.map_map]; rfl
  rw [e fun p => gC (2 * a w + p.1) ((t w : ℂ) * Complex.I + p.2) s]
  refine congrArg _ (Multiset.map_congr rfl fun p _ => ?_)
  rw [add_comm (2 * a w), add_comm ((t w : ℂ) * Complex.I)]
def TwistedEulerFactor (ν : Hecke k) (B : Isob k) (v : AutomorphicTensorProduct.Pl k) (s : ℂ) : ℂ := eM (satI B v) (ν.loc v (SymplecticTransfer.unif v)) ((SymplecticTransfer.qv v : ℂ) ^ (-s))
def Eu' (ν : Hecke k) (B : Isob k) (v : AutomorphicTensorProduct.Pl k) (s : ℂ) : ℂ :=
  eM ((satI B v).map (·⁻¹)) ((ν.loc v (SymplecticTransfer.unif v) : ℂ))⁻¹ ((SymplecticTransfer.qv v : ℂ) ^ (-s))
def Gd (ν : Hecke k) (a : CP k → ℤ) (t : CP k → ℝ) (T : Finset (AutomorphicTensorProduct.Pl k)) (B : Isob k) : Prop :=
  ∃ N D N' U Y : ℂ → ℂ, Differentiable ℂ N ∧ Differentiable ℂ N' ∧ Differentiable ℂ U ∧ Differentiable ℂ Y ∧ BaseChangeAndInduction.SupportCharacterSeparation.Ent D ∧
    (∃ x₀ : ℝ, ∀ s : ℂ, x₀ < s.re → (∃ e, HasProd (fun v : {v // v ∉ T} => (TwistedEulerFactor ν B v.1 s)⁻¹) e ∧ N s = D s * e) ∧
      ∃ e', HasProd (fun v : {v // v ∉ T} => (Eu' ν B v.1 s)⁻¹) e' ∧ N' s = D (1 - s) * e') ∧
    (∀ s : ℂ, 1 ≤ s.re → U s ≠ 0) ∧ (∀ s : ℂ, s.re ≤ 0 → Y s ≠ 0) ∧
    MeromorphicEq (fun s => N s * Y s) fun s => gM (shT a t (complexPlaceParameters B)) s * U s * N' (1 - s)
theorem twistedPartialLFunctionData_zero (ν : Hecke k) (a t T) : Gd ν a t T (0 : Isob k) := by
  have e1 : ∀ v s, TwistedEulerFactor ν (0 : Isob k) v s = 1 := fun v s => by simp [TwistedEulerFactor, satI, eM]
  have e2 : ∀ v s, Eu' ν (0 : Isob k) v s = 1 := fun v s => by simp [Eu', satI, eM]
  have e3 : ∀ s, gM (shT a t (complexPlaceParameters (0 : Isob k))) s = 1 := fun s => by simp [gM, shT, complexPlaceParameters]
  refine ⟨fun _ => 1, fun _ => 1, fun _ => 1, fun _ => 1, fun _ => 1, differentiable_const _, differentiable_const _,
    differentiable_const _, differentiable_const _, ⟨differentiable_const _, fun h => one_ne_zero (congrFun h 0)⟩, ⟨0, fun s _ =>
      ⟨⟨1, by simpa [e1] using hasProd_one, by simp⟩, ⟨1, by simpa [e2] using hasProd_one, by simp⟩⟩⟩,
    fun _ _ => one_ne_zero, fun _ _ => one_ne_zero, MeromorphicEq.of_eq fun s => by simp [e3]⟩
theorem twistedPartialLFunctionData_add {ν : Hecke k} {a t T} {B C : Isob k} (h : Gd ν a t T B) (h' : Gd ν a t T C) : Gd ν a t T (B + C) := by
  obtain ⟨N, D, N', U, Y, dN, dN', dU, dY, eD, ⟨x, hx⟩, hU, hY, fe⟩ := h
  obtain ⟨M, E, M', V, Z, dM, dM', dV, dZ, eE, ⟨x', hx'⟩, hV, hZ, fe'⟩ := h'
  have s1 : ∀ v, satI (B + C) v = satI B v + satI C v := fun v => by simp [satI]
  have e1 : ∀ v s, TwistedEulerFactor ν (B + C) v s = TwistedEulerFactor ν B v s * TwistedEulerFactor ν C v s := fun v s => by simp only [TwistedEulerFactor, s1, eM_add]
  have e2 : ∀ v s, Eu' ν (B + C) v s = Eu' ν B v s * Eu' ν C v s := fun v s => by simp only [Eu', s1, Multiset.map_add, eM_add]
  have e3 : ∀ s, gM (shT a t (complexPlaceParameters (B + C))) s = gM (shT a t (complexPlaceParameters B)) s * gM (shT a t (complexPlaceParameters C)) s := fun s => by
    rw [← gM_add, ← shiftedParameters_add]
    congr 2
    funext w
    simp [complexPlaceParameters]
  refine ⟨fun s => N s * M s, fun s => D s * E s, fun s => N' s * M' s, fun s => U s * V s, fun s => Y s * Z s, dN.mul dM, dN'.mul dM',
    dU.mul dV, dY.mul dZ, eD.mul eE, ⟨max x x', fun s hs => ?_⟩, fun s hs => mul_ne_zero (hU s hs) (hV s hs),
    fun s hs => mul_ne_zero (hY s hs) (hZ s hs), ?_⟩
  · obtain ⟨⟨a₁, b₁, c₁⟩, a₂, b₂, c₂⟩ := hx s (lt_of_le_of_lt (le_max_left _ _) hs)
    obtain ⟨⟨a₃, b₃, c₃⟩, a₄, b₄, c₄⟩ := hx' s (lt_of_le_of_lt (le_max_right _ _) hs)
    refine ⟨⟨a₁ * a₃, ?_, by beta_reduce; rw [c₁, c₃]; ring⟩, a₂ * a₄, ?_, by beta_reduce; rw [c₂, c₄]; ring⟩
    · simpa only [e1, mul_inv] using b₁.mul b₃
    · simpa only [e2, mul_inv] using b₂.mul b₄
  · refine (MeromorphicEq.of_eq fun s => ?_).trans ((MeromorphicEq.mul fe fe').trans (MeromorphicEq.of_eq fun s => ?_))
    · ring
    · rw [e3]; ring
theorem mono_d {w : AutomorphicTensorProduct.Pl k} {ε : ℂ → ℂ} (h : LocalHarmonicAnalysis.Ja.Mono w ε) : Differentiable ℂ ε ∧ ∀ s, ε s ≠ 0 := by
  obtain ⟨c, f, c0, hm⟩ := h
  have q0 : (SymplecticTransfer.qv w : ℂ) ≠ 0 := by exact_mod_cast (SymplecticTransfer.residueCard_pos₃ w).ne'
  have e : ε = fun s => c * (SymplecticTransfer.qv w : ℂ) ^ (-((f : ℂ) * s)) := funext hm
  refine ⟨?_, fun s => ?_⟩
  · rw [e]
    exact fun s => (DifferentiableAt.const_cpow (by fun_prop) (Or.inl q0)).const_mul c
  · rw [hm]
    exact mul_ne_zero c0 (by simp [Complex.cpow_eq_zero_iff, q0])
theorem gd1 [IsTotallyComplex k] (I : AutomorphicTensorProduct.In) (M : TotallyRealFunctoriality.MbX) (ν : Hecke k) (hν : UH ν) (a : CP k → ℤ) (t : CP k → ℝ)
    (hA : AtInf ν 0 0 (fun w => 2 * a w) t) (π : CF k) (u : π.f.Unitary) : ∀ᶠ T in atTop, Gd ν a t T {π} := by
  have su : ν.cusp.Unitary := ν.unitary_iff.2 hν
  obtain ⟨x, y, hab⟩ := I.fe k 1 _ ν.cusp π.f one_pos π.2 su u
  have hG := hab _ _ su u (RankinSelbergTheory.WhittakerModels.same_self _) (RankinSelbergTheory.WhittakerModels.same_self _)
  obtain ⟨P₀, Pd₀, ε₀, J⟩ := AutomorphicTensorProduct.Ar.exists_jpss_factors I ν.cusp π.f one_pos π.2
  obtain ⟨f, g, Q, df, dg, dQ, Q0, ⟨x₁, l1⟩, ⟨x₂, l2⟩, fe⟩ := hG.2.2.2.2 P₀ Pd₀ ε₀ J
  obtain ⟨F, hF, -⟩ := BaseChangeAndInduction.CuspFormLocalComponents₂.eps_fin RankinSelbergTheory.Main.sha one_pos π.2 J
  have ram : {v : AutomorphicTensorProduct.Pl k | ¬ ν.Unr v}.Finite := by
    have := UnitarityOfLifts.glob_sph I.glob (cf ν.cusp one_pos)
    refine (Filter.eventually_cofinite.1 this).subset fun v hv h => hv ((sph_unr ν).1 h)
  have spf := Filter.eventually_cofinite.1 (UnitarityOfLifts.glob_sph I.glob π)
  filter_upwards [eventually_ge_atTop (ram.toFinset ∪ spf.toFinset ∪ F)] with T hT
  have nR : ∀ v ∉ T, ν.Unr v := fun v hv => by
    by_contra h
    exact hv (hT (by simp [h]))
  have sph : ∀ v ∉ T, (π.f.loc v).Sph := fun v hv => by
    by_contra h
    exact hv (hT (by simp [h]))
  have nF : ∀ v ∉ T, v ∉ F := fun v hv m => hv (hT (by simp [m]))
  have mono : ∀ w, LocalHarmonicAnalysis.Ja.Mono w (ε₀ w) := fun w => by
    obtain ⟨g₁, gn, G, -⟩ := I.glob k 1 ν.cusp w one_pos
    obtain ⟨g₂, gn', -⟩ := I.glob k _ π.f w π.2
    exact LocalHarmonicAnalysis.Ja.mono_LE g₁ g₂ G.1 G.2 gn gn' (J w)
  have nz : ∀ (w : AutomorphicTensorProduct.Pl k) (s : ℂ), 1 ≤ s.re → evq w (P₀ w) s ≠ 0 ∧ evq w (Pd₀ w) s ≠ 0 := fun w s hs =>
    (I.exp k 1 ν.cusp w one_pos su).2.1 _ π.f _ _ _ π.2 u (J w) s hs
  have sat1 : ∀ v, satI ({π} : Isob k) v = sat (π.f.loc v) := fun v => by simp [satI]
  have pc1 : (complexPlaceParameters ({π} : Isob k)) = fun w => π.f.parC w := funext fun w => by simp [complexPlaceParameters]
  refine ⟨fun s => f s * ∏ w ∈ T, evq w (P₀ w) s, Q, fun s => g s * ∏ w ∈ T, evq w (Pd₀ w) s, fun s => ∏ w ∈ T, ε₀ w s * evq w (P₀ w) s,
    fun s => ∏ w ∈ T, evq w (Pd₀ w) (1 - s), df.mul (Differentiable.fun_finsetProd fun w _ => differentiable_localPolynomialEval w _),
    dg.mul (Differentiable.fun_finsetProd fun w _ => differentiable_localPolynomialEval w _),
    Differentiable.fun_finsetProd fun w _ => (mono_d (mono w)).1.mul (differentiable_localPolynomialEval w _),
    Differentiable.fun_finsetProd fun w _ => (differentiable_localPolynomialEval w _).comp (by fun_prop), ⟨dQ, Q0⟩, ⟨max (max x₁ x₂) 1, fun s hs => ?_⟩,
    fun s hs => Finset.prod_ne_zero_iff.2 fun w _ => mul_ne_zero ((mono_d (mono w)).2 s) (nz w s hs).1,
    fun s hs => Finset.prod_ne_zero_iff.2 fun w _ => (nz w (1 - s) (by simp; linarith)).2, ?_⟩
  · have h1 : x₁ < s.re := lt_of_le_of_lt ((le_max_left _ _).trans (le_max_left _ _)) hs
    have h2 : x₂ < s.re := lt_of_le_of_lt ((le_max_right _ _).trans (le_max_left _ _)) hs
    have h3 : 1 ≤ s.re := ((le_max_right _ _).trans_lt hs).le
    obtain ⟨a₁, b₁, c₁⟩ := l1 s h1
    obtain ⟨a₂, b₂, c₂⟩ := l2 s h2
    have q1 := BaseChangeAndInduction.Ai.hasProd_compl T (x := fun w => ((P₀ w).eval ((SymplecticTransfer.qv w : ℂ) ^ (-s)))⁻¹) (fun i _ => inv_ne_zero (nz i s h3).1) b₁
    have q2 := BaseChangeAndInduction.Ai.hasProd_compl T (x := fun w => ((Pd₀ w).eval ((SymplecticTransfer.qv w : ℂ) ^ (-s)))⁻¹) (fun i _ => inv_ne_zero (nz i s h3).2) b₂
    have hE : (fun v : {v // v ∉ T} => (TwistedEulerFactor ν {π} v.1 s)⁻¹) = fun v : {v // v ∉ T} => ((P₀ v.1).eval ((SymplecticTransfer.qv v.1 : ℂ) ^ (-s)))⁻¹ := funext fun v => by
      simp only [TwistedEulerFactor, sat1]
      rw [(ev_unr I π ν (sph _ v.2) (nR _ v.2) (J v.1) _).1]
    have hE' : (fun v : {v // v ∉ T} => (Eu' ν {π} v.1 s)⁻¹) = fun v : {v // v ∉ T} => ((Pd₀ v.1).eval ((SymplecticTransfer.qv v.1 : ℂ) ^ (-s)))⁻¹ := funext fun v => by
      simp only [Eu', sat1]
      rw [(ev_unr I π ν (sph _ v.2) (nR _ v.2) (J v.1) _).2]
    refine ⟨⟨_, hE ▸ q1, ?_⟩, _, hE' ▸ q2, ?_⟩
    · simp only [inv_inv, evq]
      rw [c₁, mul_assoc]
    · simp only [inv_inv, evq]
      rw [c₂, mul_assoc]
  · rw [pc1]
    have hfin : ∀ s, ∏ᶠ w, ε₀ w s = ∏ w ∈ T, ε₀ w s := fun s => finprod_eq_prod_of_mulSupport_subset _ fun w hw => by
      by_contra c
      exact hw (by simp [hF w (nF w c)])
    filter_upwards [arch_c M π u ν su a t hA hG, AutomorphicTensorProduct.Ar.gam_ne hG] with s h1 h2
    have f0 := fe s
    rw [hfin] at f0
    rw [← h1, Finset.prod_mul_distrib]
    have e : f s = x s / y s * (∏ w ∈ T, ε₀ w s) * g (1 - s) := by
      field_simp
      linear_combination f0
    rw [e]; ring
end CyclicBaseChange.E.LocalFactorPoleOrder
end
end
section
open NumberField Filter Topology
open scoped Classical
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace CyclicBaseChange.E.LocalFactorPoleOrder
open AutomorphicRepresentationsGL hiding IsCusp SCusp blk WBC
open AdelicSymplecticBasics (Fv)
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement AutomorphicTensorProduct BaseChangeAndInduction
open TwistedEulerPolynomials DegreeOneGammaFactors
open BaseChangeAndInduction.Ar UnitaryConverseTheorem.SolubleBaseChangeInduction.CyclicInfinitesimalCharacter DirichletSeriesPositivity
theorem ext_hp {f g : ℂ → ℂ} (df : DifferentiableOn ℂ f {s | 0 < s.re}) (dg : DifferentiableOn ℂ g {s | 0 < s.re}) (x₀ : ℝ)
    (h : ∀ s : ℂ, x₀ < s.re → f s = g s) (s : ℂ) (hs : 0 < s.re) : f s = g s := by
  have o : IsOpen {s : ℂ | 0 < s.re} := isOpen_lt continuous_const Complex.continuous_re
  set z₀ : ℂ := ((max x₀ 0 + 1 : ℝ) : ℂ) with hz
  have r : z₀.re = max x₀ 0 + 1 := by simp [hz]
  have m0 : 0 < z₀.re := by rw [r]; linarith [le_max_right x₀ 0]
  have m1 : x₀ < z₀.re := by rw [r]; linarith [le_max_left x₀ 0]
  have o2 : IsOpen {s : ℂ | x₀ < s.re} := isOpen_lt continuous_const Complex.continuous_re
  have e : f =ᶠ[𝓝 z₀] g := Filter.eventually_of_mem (o2.mem_nhds m1) fun y hy => h y hy
  exact (df.analyticOnNhd o).eqOn_of_preconnected_of_eventuallyEq (dg.analyticOnNhd o)
    (convex_halfSpace_re_gt 0).isPreconnected m0 e hs
theorem strip_id {E D N N' Z Zd : ℂ → ℂ} (dE : Differentiable ℂ E) (dD : Differentiable ℂ D) (dN : Differentiable ℂ N) (dN' : Differentiable ℂ N')
    (dZ : DifferentiableOn ℂ Z {s | 0 < s.re}) (dZd : DifferentiableOn ℂ Zd {s | 0 < s.re}) (x₀ : ℝ)
    (h1 : ∀ s : ℂ, x₀ < s.re → D s * E s = Z s * N s) (h2 : ∀ s : ℂ, x₀ < s.re → D (1 - s) * E (1 - s) = Zd s * N' s)
    (s : ℂ) (a : 0 < s.re) (b : s.re < 1) : D s * E s = Z s * N s ∧ D s * E s = Zd (1 - s) * N' (1 - s) := by
  have r : Differentiable ℂ fun s : ℂ => 1 - s := by fun_prop
  have e1 := ext_hp (f := fun s => D s * E s) (g := fun s => Z s * N s) (dD.mul dE).differentiableOn (dZ.mul dN.differentiableOn) x₀ h1 s a
  have e2 := ext_hp (f := fun s => D (1 - s) * E (1 - s)) (g := fun s => Zd s * N' s)
    ((dD.comp r).mul (dE.comp r)).differentiableOn (dZd.mul dN'.differentiableOn) x₀ h2 (1 - s) (by simpa using b)
  simp only [sub_sub_cancel] at e2
  exact ⟨e1, e2⟩
theorem monomialEquality_of_eq_on_critical_strip {f g : ℂ → ℂ} (hf : IsMeromorphicNowhereLocallyZero f) (hg : IsMeromorphicNowhereLocallyZero g) (h : ∀ᶠ s in codiscrete ℂ, 0 < s.re → s.re < 1 → f s = g s) : MeromorphicEq f g := by
  have mh : MeromorphicOn (fun s => f s - g s) Set.univ := fun s _ => (hf.at s).sub (hg.at s)
  have o : IsOpen {s : ℂ | 0 < s.re ∧ s.re < 1} :=
    (isOpen_lt continuous_const Complex.continuous_re).inter (isOpen_lt Complex.continuous_re continuous_const)
  have z0 : ((1 / 2 : ℝ) : ℂ) ∈ {s : ℂ | 0 < s.re ∧ s.re < 1} := by simp; norm_num
  have top0 : meromorphicOrderAt (fun s => f s - g s) ((1 / 2 : ℝ) : ℂ) = ⊤ := by
    rw [meromorphicOrderAt_eq_top_iff]
    filter_upwards [ev_cod.1 h _, nhdsWithin_le_nhds (o.mem_nhds z0)] with y a b
    rw [a b.1 b.2, sub_self]
  have all : ∀ z : ℂ, meromorphicOrderAt (fun s => f s - g s) z = ⊤ := fun z => by
    by_contra c
    have := (MeromorphicOn.exists_meromorphicOrderAt_ne_top_iff_forall mh isConnected_univ).1 ⟨⟨z, trivial⟩, c⟩ ⟨((1 / 2 : ℝ) : ℂ), trivial⟩
    exact this top0
  refine meromorphicEq_iff.2 fun z => ?_
  filter_upwards [meromorphicOrderAt_eq_top_iff.1 (all z)] with y a
  exact sub_eq_zero.1 a
theorem hasOrd_gM (X : Multiset (ℤ × ℂ)) (τ : ℂ) : HasOrd (gM X) τ (oG X τ) := by
  have e : gM X = fun s => cX X * Ar.gR X s := funext (gM_eq X)
  rw [e]
  have := (hasOrd_zero (f := fun _ => cX X) analyticAt_const (multiset_constant_ne_zero X)).mul (hasOrd_gammaQuotient X τ)
  rw [zero_add] at this
  exact this
theorem ord_nn {f : ℂ → ℂ} (d : Differentiable ℂ f) {z : ℂ} (h : f z ≠ 0) (τ : ℂ) : ∃ m : ℤ, 0 ≤ m ∧ HasOrd f τ m := by
  have hm := isMeromorphicNowhereLocallyZero_of_entire d h
  obtain ⟨m, e⟩ := WithTop.ne_top_iff_exists.1 (hm.2 τ)
  refine ⟨m, ?_, hm.at τ, e.symm⟩
  have := (d.analyticAt τ).meromorphicOrderAt_nonneg
  rw [← e] at this
  exact_mod_cast this
theorem ord_0 {f : ℂ → ℂ} (d : Differentiable ℂ f) {τ : ℂ} (h : f τ ≠ 0) : HasOrd f τ 0 := hasOrd_zero (d.analyticAt τ) h
theorem ord_eq {f g : ℂ → ℂ} (e : MeromorphicEq f g) {τ : ℂ} {m n : ℤ} (a : HasOrd f τ m) (b : HasOrd g τ n) : m = n := by
  have := e.order τ
  rw [a.2, b.2] at this
  exact_mod_cast this
theorem eval_qpow_ne_zero_of_re_ne_zero {k : Fld} [NumberField k] {w : AutomorphicTensorProduct.Pl k} {c : ℂ} (hc : ‖c‖ = 1) {s : ℂ} (hs : s.re ≠ 0) : evq w (1 - Polynomial.C c * Polynomial.X) s ≠ 0 := by
  have q1 : (1 : ℝ) < SymplecticTransfer.qv w := SymplecticTransfer.one_lt_residueCard₇ w
  simp only [evq, Polynomial.eval_sub, Polynomial.eval_one, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
  intro e
  have h : ‖c * (SymplecticTransfer.qv w : ℂ) ^ (-s)‖ = 1 := by rw [← sub_eq_zero.1 e]; simp
  rw [norm_mul, hc, one_mul, Complex.norm_cpow_eq_rpow_re_of_pos (by linarith)] at h
  have : (SymplecticTransfer.qv w : ℝ) ^ (-s).re = 1 := h
  rcases lt_or_gt_of_ne hs with h0 | h0
  · exact (Real.one_lt_rpow q1 (by simpa using h0)).ne' this
  · exact (Real.rpow_lt_one_of_one_lt_of_neg q1 (by simpa using h0)).ne this
end CyclicBaseChange.E.LocalFactorPoleOrder
end
end
section
open NumberField Filter Topology MeasureTheory
open scoped Classical
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace CyclicBaseChange.E.DegreeOneGammaFactors
open AutomorphicRepresentationsGL hiding IsCusp SCusp blk WBC
open AdelicSymplecticBasics (Fv)
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement AutomorphicTensorProduct BaseChangeAndInduction
open TwistedEulerPolynomials
open LocalHarmonicAnalysis.LinkedSegments (Cl supp Cu dm IsGenericClass)
theorem glue {Z Z' E E' : ℂ → ℂ} (dZ : DifferentiableOn ℂ Z {s | 0 < s.re}) (dZ' : DifferentiableOn ℂ Z' {s | 0 < s.re})
    (bZ : ∀ a b : ℝ, 0 < a → ∃ c, ∀ s : ℂ, a ≤ s.re → s.re ≤ b → ‖Z s‖ ≤ c)
    (bZ' : ∀ a b : ℝ, 0 < a → ∃ c, ∀ s : ℂ, a ≤ s.re → s.re ≤ b → ‖Z' s‖ ≤ c)
    (dE : Differentiable ℂ E) (dE' : Differentiable ℂ E') (pE : RankinSelbergTheory.Poly E) (pE' : RankinSelbergTheory.Poly E')
    (hs : ∀ s : ℂ, 0 < s.re → s.re < 1 → Z s * E s = Z' (1 - s) * E' (1 - s)) :
    ∃ F : ℂ → ℂ, Differentiable ℂ F ∧ RankinSelbergTheory.Poly F ∧ (∀ s : ℂ, 0 < s.re → F s = Z s * E s) ∧
      ∀ s : ℂ, s.re < 1 → F s = Z' (1 - s) * E' (1 - s) := by
  let F : ℂ → ℂ := fun s => if 0 < s.re then Z s * E s else Z' (1 - s) * E' (1 - s)
  have h1 : ∀ s : ℂ, 0 < s.re → F s = Z s * E s := fun s h => if_pos h
  have h2 : ∀ s : ℂ, s.re < 1 → F s = Z' (1 - s) * E' (1 - s) := fun s h => by
    by_cases c : 0 < s.re
    · rw [h1 s c, hs s c h]
    · exact if_neg c
  have o1 : IsOpen {s : ℂ | 0 < s.re} := isOpen_lt continuous_const Complex.continuous_re
  have o2 : IsOpen {s : ℂ | s.re < 1} := isOpen_lt Complex.continuous_re continuous_const
  refine ⟨F, fun s => ?_, fun a b => ?_, h1, h2⟩
  · by_cases c : 0 < s.re
    · have e : F =ᶠ[𝓝 s] fun s => Z s * E s := Filter.eventually_of_mem (o1.mem_nhds c) fun y hy => h1 y hy
      exact (((dZ s c).differentiableAt (o1.mem_nhds c)).mul (dE s)).congr_of_eventuallyEq e
    · have c' : s.re < 1 := by linarith [not_lt.1 c]
      have e : F =ᶠ[𝓝 s] fun s => Z' (1 - s) * E' (1 - s) := Filter.eventually_of_mem (o2.mem_nhds c') fun y hy => h2 y hy
      have m : 0 < (1 - s).re := by simp; exact c'
      have d1 : DifferentiableAt ℂ (fun s : ℂ => 1 - s) s := by fun_prop
      have d2 : DifferentiableAt ℂ (fun s => Z' (1 - s)) s :=
        DifferentiableAt.comp s ((dZ' _ m).differentiableAt (o1.mem_nhds m)) d1
      have d3 : DifferentiableAt ℂ (fun s => E' (1 - s)) s := DifferentiableAt.comp s (dE' _) d1
      exact (d2.mul d3).congr_of_eventuallyEq e
  · obtain ⟨c₁, hc₁⟩ := bZ (1 / 2) (max b 1) (by norm_num)
    obtain ⟨c₃, hc₃⟩ := bZ' (1 / 2) (max (1 - a) 1) (by norm_num)
    obtain ⟨C₂, N₂, h₂⟩ := pE a b
    obtain ⟨C₄, N₄, h₄⟩ := pE' (1 - b) (1 - a)
    refine ⟨|c₁| * |C₂| + |c₃| * |C₄|, N₂ + N₄, fun s ha hb => ?_⟩
    have t1 : (1 : ℝ) ≤ 1 + |s.im| := by linarith [abs_nonneg s.im]
    have p2 : (1 + |s.im|) ^ N₂ ≤ (1 + |s.im|) ^ (N₂ + N₄) := pow_le_pow_right₀ t1 (by omega)
    have p4 : (1 + |s.im|) ^ N₄ ≤ (1 + |s.im|) ^ (N₂ + N₄) := pow_le_pow_right₀ t1 (by omega)
    have q0 : (0 : ℝ) ≤ (1 + |s.im|) ^ (N₂ + N₄) := by positivity
    have w1 : 0 ≤ |c₁| * |C₂| := by positivity
    have w3 : 0 ≤ |c₃| * |C₄| := by positivity
    by_cases c : 1 / 2 ≤ s.re
    · rw [h1 s (by linarith), norm_mul]
      have b1 : ‖Z s‖ ≤ |c₁| := (hc₁ s c (hb.trans (le_max_left _ _))).trans (le_abs_self _)
      have b2 : ‖E s‖ ≤ |C₂| * (1 + |s.im|) ^ (N₂ + N₄) :=
        (h₂ s ha hb).trans (mul_le_mul (le_abs_self _) p2 (by positivity) (abs_nonneg _))
      calc ‖Z s‖ * ‖E s‖ ≤ |c₁| * (|C₂| * (1 + |s.im|) ^ (N₂ + N₄)) := mul_le_mul b1 b2 (norm_nonneg _) (abs_nonneg _)
        _ = (|c₁| * |C₂|) * (1 + |s.im|) ^ (N₂ + N₄) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) q0
    · have c' : s.re < 1 / 2 := not_le.1 c
      rw [h2 s (by linarith), norm_mul]
      have e1 : (1 - s).re = 1 - s.re := by simp
      have e2 : |(1 - s).im| = |s.im| := by simp
      have b1 : ‖Z' (1 - s)‖ ≤ |c₃| := (hc₃ _ (by rw [e1]; linarith)
        (by rw [e1]; exact le_max_of_le_left (by linarith))).trans (le_abs_self _)
      have b2 : ‖E' (1 - s)‖ ≤ |C₄| * (1 + |s.im|) ^ (N₂ + N₄) := by
        have := h₄ (1 - s) (by rw [e1]; linarith) (by rw [e1]; linarith)
        rw [e2] at this
        exact this.trans (mul_le_mul (le_abs_self _) p4 (by positivity) (abs_nonneg _))
      calc ‖Z' (1 - s)‖ * ‖E' (1 - s)‖ ≤ |c₃| * (|C₄| * (1 + |s.im|) ^ (N₂ + N₄)) := mul_le_mul b1 b2 (norm_nonneg _) (abs_nonneg _)
        _ = (|c₃| * |C₄|) * (1 + |s.im|) ^ (N₂ + N₄) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) q0
theorem strip {Z Z' E E' : ℂ → ℂ} (dZ : DifferentiableOn ℂ Z {s | 0 < s.re}) (dZ' : DifferentiableOn ℂ Z' {s | 0 < s.re})
    (dE : Differentiable ℂ E) (dE' : Differentiable ℂ E')
    (h : ∀ᶠ s : ℂ in codiscrete ℂ, 0 < s.re → s.re < 1 → Z s * E s = Z' (1 - s) * E' (1 - s)) :
    ∀ s : ℂ, 0 < s.re → s.re < 1 → Z s * E s = Z' (1 - s) * E' (1 - s) := fun s h0 h1 => by
  have o1 : IsOpen {s : ℂ | 0 < s.re} := isOpen_lt continuous_const Complex.continuous_re
  have o2 : IsOpen {s : ℂ | s.re < 1} := isOpen_lt Complex.continuous_re continuous_const
  have m : 0 < (1 - s).re := by simp; exact h1
  have d1 : ContinuousAt (fun s : ℂ => 1 - s) s := by fun_prop
  have cZ : ContinuousAt Z s := ((dZ s h0).differentiableAt (o1.mem_nhds h0)).continuousAt
  have cZ' : ContinuousAt (fun s => Z' (1 - s)) s :=
    ContinuousAt.comp (g := Z') ((dZ' _ m).differentiableAt (o1.mem_nhds m)).continuousAt d1
  have cE : ContinuousAt (fun s => E' (1 - s)) s := ContinuousAt.comp (g := E') (dE' _).continuousAt d1
  have t1 : Tendsto (fun s => Z s * E s - Z' (1 - s) * E' (1 - s)) (𝓝[≠] s) (𝓝 (Z s * E s - Z' (1 - s) * E' (1 - s))) :=
    ((cZ.mul (dE s).continuousAt).sub (cZ'.mul cE)).tendsto.mono_left nhdsWithin_le_nhds
  have ev : ∀ᶠ y in 𝓝[≠] s, Z y * E y - Z' (1 - y) * E' (1 - y) = 0 := by
    have a1 : ∀ᶠ y in 𝓝[≠] s, 0 < y.re := nhdsWithin_le_nhds (o1.mem_nhds h0)
    have a2 : ∀ᶠ y in 𝓝[≠] s, y.re < 1 := nhdsWithin_le_nhds (o2.mem_nhds h1)
    filter_upwards [BaseChangeAndInduction.ev_cod.1 h s, a1, a2] with y b c d
    rw [b c d, sub_self]
  have t2 := tendsto_nhds_unique t1 (tendsto_const_nhds.congr' (ev.mono fun y hy => hy.symm))
  exact sub_eq_zero.1 t2
end CyclicBaseChange.E.DegreeOneGammaFactors
end
end
section
open NumberField Filter Topology MeasureTheory
open scoped Classical
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace CyclicBaseChange.E
open AutomorphicRepresentationsGL hiding IsCusp SCusp blk WBC
open AdelicSymplecticBasics (Fv)
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement AutomorphicTensorProduct BaseChangeAndInduction
open DegreeOneGammaFactors
theorem DegreeOneGammaFactors.unC_mul {L : Type} [Field L] [NumberField L] {T : Finset (AdelicSymplecticBasics.Pl L)} {a χ : IdeleGroup₃ L →* ℂˣ} (h : UnC T a) (c : Continuous χ)
    (u : ∀ x, ‖(χ x : ℂ)‖ = 1) (r : ∀ v (x : (Fv L v)ˣ), ‖x.val‖ = 1 → χ (localIdeleEmbedding₂ v x) = 1) : UnC T (χ * a) :=
  ⟨c.mul h.1, fun x => by simp [u x, h.2.1 x], fun w hw x hx => by simp [r w x hx, h.2.2 w hw x hx]⟩
theorem DegreeOneGammaFactors.unC_inv {L : Type} [Field L] [NumberField L] {T : Finset (AdelicSymplecticBasics.Pl L)} {a : IdeleGroup₃ L →* ℂˣ} (h : UnC T a) : UnC T a⁻¹ :=
  ⟨h.1.inv, fun x => by simp [h.2.1 x], fun w hw x hx => by simp [h.2.2 w hw x hx]⟩
theorem degreeOneBaseCase_of_local_factors (I : AutomorphicTensorProduct.In) (M : TotallyRealFunctoriality.MbX) (sb : SchwartzTwoVariableClosure) (fz : DoubleTateEulerProduct) (lt : TateLocalFunctionalEquations) (lc : CharacterLocalFactors) : DegreeOneBaseCase := by
  intro k _ _ D ν hν hS Φ hΦ m hm
  obtain ⟨⟨e', t', l', r', hA⟩, -⟩ := BaseChangeAndInduction.tate_thesis_unitary_hecke k ν hν
  have c1 := fun w => continuous_localChar_of_unramified D.C.χ₁ w fun x hx => (D.C.unr w x hx).1
  have c2 := fun w => continuous_localChar_of_unramified D.C.χ₂ w fun x hx => (D.C.unr w x hx).2
  choose P₁ Pd₁ ε₁ h₁ using fun w => (lc k w (lc1 D.C.χ₁ w) ν (c1 w)).1
  choose P₂ Pd₂ ε₂ h₂ using fun w => (lc k w (lc1 D.C.χ₂ w) ν (c2 w)).1
  let P : Fin 2 → AutomorphicTensorProduct.Pl k → Polynomial ℂ := ![P₁, P₂]
  let Pd : Fin 2 → AutomorphicTensorProduct.Pl k → Polynomial ℂ := ![Pd₁, Pd₂]
  let ε : Fin 2 → AutomorphicTensorProduct.Pl k → ℂ → ℂ := ![ε₁, ε₂]
  have HL : ∀ w, AutomorphicRepresentationsGL.HasPairLAndEpsilonFactors (ν.cusp.loc w) (ch (lc1 D.C.χ₁ w)).out.2 (ψv w) (P 0 w) (Pd 0 w) (ε 0 w) ∧
      AutomorphicRepresentationsGL.HasPairLAndEpsilonFactors (ν.cusp.loc w) (ch (lc1 D.C.χ₂ w)).out.2 (ψv w) (P 1 w) (Pd 1 w) (ε 1 w) := fun w => ⟨h₁ w, h₂ w⟩
  obtain ⟨hsw, -, -, -, hT, -⟩ := sb k Φ hΦ
  obtain ⟨T, ⟨uT, E, E', hE, hE', hc⟩, sT, sT'⟩ := ((twisted_functional_equation_localFactorProduct I M lc D ν hν hS hA HL).and hT).exists
  have uα : UnC T (D.C.χ₁ * ν.χ) := unC_mul uT D.C.c₁ D.C.u₁ fun v x hx => (D.C.unr v x hx).1
  have uβ : UnC T (D.C.χ₂ * ν.χ) := unC_mul uT D.C.c₂ D.C.u₂ fun v x hx => (D.C.unr v x hx).2
  obtain ⟨dZ, bZ, pZ, -⟩ := fz k T m _ _ Φ hm uα uβ hΦ sT
  obtain ⟨dZ', bZ', pZ', -⟩ := fz k T m _ _ (swappedFourierTransform Φ) hm (unC_inv uβ) (unC_inv uα) hsw sT'
  have loc := fun s h0 h1 => lt k D.C D.l D.t ν e' t' l' r' T m P Pd ε D.arch hν hA hm uT (fun w _ => HL w) Φ hΦ sT s h0 h1
  have id := strip dZ dZ' hE.1 hE'.1 (by
    filter_upwards [hc] with s ⟨g0, a0, fe⟩ h0 h1
    have l0 := loc s h0 h1
    refine mul_left_cancel₀ (mul_ne_zero g0 a0) ?_
    change _ * DualLocalFactorProduct Pd T s = ComplexGammaFactorProduct D.l D.t l' r' s * FiniteEpsilonPolynomialProduct P ε T s * _ at l0
    linear_combination (ComplexGammaFactorProduct D.l D.t l' r' s * FiniteEpsilonPolynomialProduct P ε T s * DoubleTateIntegral (IdelesUnitOutside T) m (D.C.χ₁ * ν.χ) (D.C.χ₂ * ν.χ) Φ s) * fe -
      (ComplexGammaFactorProduct D.l D.t l' r' s * FiniteEpsilonPolynomialProduct P ε T s * E' (1 - s)) * l0)
  obtain ⟨F, dF, pF, f1, f2⟩ := glue dZ dZ' bZ bZ' hE.1 hE'.1 hE.2.1 hE'.2.1 id
  refine ⟨F, pF, dF, fun s h1 => ?_, fun s h1 => ?_⟩
  · obtain ⟨e, -, he, hz⟩ := pZ s h1
    rw [f1 s (by linarith), hz, (hE.2.2 s h1).unique he]
  · have h1' : 1 < (1 - s).re := by simp; linarith
    obtain ⟨e, -, he, hz⟩ := pZ' (1 - s) h1'
    rw [f2 s (by linarith), hz, (hE'.2.2 _ h1').unique he]
end CyclicBaseChange.E
end
end
section
open NumberField Filter Topology MeasureTheory
open scoped Classical
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace CyclicBaseChange.E.LocalFactorPoleOrder
open AutomorphicRepresentationsGL hiding IsCusp SCusp blk WBC
open AdelicSymplecticBasics (Fv)
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement AutomorphicTensorProduct BaseChangeAndInduction
open TwistedEulerPolynomials DegreeOneGammaFactors
open BaseChangeAndInduction.Ar UnitaryConverseTheorem.SolubleBaseChangeInduction.CyclicInfinitesimalCharacter DirichletSeriesPositivity
variable {k : Fld} [NumberField k]
def CharacterPairParameters (l : Fin 2 → CP k → ℤ) (t : Fin 2 → CP k → ℝ) (w : CP k) : Multiset (ℤ × ℂ) :=
  {(l 0 w, (t 0 w * Complex.I : ℂ)), (l 1 w, (t 1 w * Complex.I : ℂ))}
theorem gammaFactor_eq_gammaProduct_shiftedParameters (l : Fin 2 → CP k → ℤ) (t₀ : Fin 2 → CP k → ℝ) (a : CP k → ℤ) (t : CP k → ℝ) (s : ℂ) :
    ComplexGammaFactorProduct l t₀ (fun w => 2 * a w) t s = gM (shT a t (CharacterPairParameters l t₀)) s := by
  rw [gammaProduct_shiftedParameters]
  refine Finset.prod_congr rfl fun w _ => ?_
  simp only [CharacterPairParameters, Multiset.insert_eq_cons, Multiset.map_cons, Multiset.map_singleton, Multiset.prod_cons, Multiset.prod_singleton, Fin.prod_univ_two]
  congr 2 <;> (push_cast; ring)
theorem localFactor_eval_ne_zero_of_re_ne_zero (lc : CharacterLocalFactors) (χ : IdeleGroup₃ k →* ℂˣ) (ν : Hecke k) (hν : UH ν) (w : AutomorphicTensorProduct.Pl k) (c : Continuous (lc1 χ w)) (uχ : ∀ a, ‖(χ a : ℂ)‖ = 1)
    {P Pd ε} (H : AutomorphicRepresentationsGL.HasPairLAndEpsilonFactors (ν.cusp.loc w) (ch (lc1 χ w)).out.2 (ψv w) P Pd ε) {s : ℂ} (hs : s.re ≠ 0) : evq w P s ≠ 0 ∧ evq w Pd s ≠ 0 := by
  obtain ⟨h1, h2⟩ := (lc k w (lc1 χ w) ν c).2 P Pd ε H
  by_cases hu : ∀ u : (Fv k w)ˣ, ‖u.val‖ = 1 → lc1 χ w u * ν.loc w u = 1
  · obtain ⟨p, pd, -⟩ := h1 hu
    have n1 : ‖(lc1 χ w (SymplecticTransfer.unif w) : ℂ)‖ = 1 := uχ _
    have n : ‖(lc1 χ w (SymplecticTransfer.unif w) : ℂ) * (ν.loc w (SymplecticTransfer.unif w) : ℂ)‖ = 1 := by
      rw [norm_mul, Hecke.loc_apply, hν, n1, one_mul]
    rw [p, pd]
    exact ⟨eval_qpow_ne_zero_of_re_ne_zero n hs, eval_qpow_ne_zero_of_re_ne_zero (by rw [norm_inv, n, inv_one]) hs⟩
  · simp only [not_forall] at hu
    obtain ⟨u, hu, hn⟩ := hu
    obtain ⟨p, pd⟩ := h2 ⟨u, hu, hn⟩
    rw [p, pd]
    simp [evq]
theorem ord_cmp [IsTotallyComplex k] (I : AutomorphicTensorProduct.In) (M : TotallyRealFunctoriality.MbX) (sb : SchwartzTwoVariableClosure) (fz : DoubleTateEulerProduct) (lt : TateLocalFunctionalEquations) (lc : CharacterLocalFactors) (C : UnitaryIdeleCharacterPair k)
    (l : Fin 2 → CP k → ℤ) (t₀ : Fin 2 → CP k → ℝ) (hC : ArC C l t₀) (S : Finset (AutomorphicTensorProduct.Pl k)) (A : Isob k) (hM : Mat C S A) (ν : Hecke k) (hν : UH ν)
    (hN : IsNiceCharacterPair (C.χ₁ * ν.χ) (C.χ₂ * ν.χ)) (a : CP k → ℤ) (t : CP k → ℝ) (hA : AtInf ν 0 0 (fun w => 2 * a w) t) :
    (∀ τ : ℂ, τ.re < 0 → oG (shT a t (complexPlaceParameters A)) τ ≤ oG (shT a t (CharacterPairParameters l t₀)) τ) ∧
      ∀ τ : ℂ, 1 < τ.re → oG (shT a t (CharacterPairParameters l t₀)) τ ≤ oG (shT a t (complexPlaceParameters A)) τ := by
  let m : Measure (IdeleGroup₃ k) := Measure.haar
  have hm : m.IsHaarMeasure := inferInstance
  set α := C.χ₁ * ν.χ with hα
  set β := C.χ₂ * ν.χ with hβ
  have ram : {v : AutomorphicTensorProduct.Pl k | ¬ ν.Unr v}.Finite := by
    have := UnitarityOfLifts.glob_sph I.glob (cf ν.cusp one_pos)
    refine (Filter.eventually_cofinite.1 this).subset fun v hv h => hv ((sph_unr ν).1 h)
  have uT0 : ∀ T : Finset (AutomorphicTensorProduct.Pl k), ram.toFinset ⊆ T → UnC T ν.χ := fun T hT => ⟨ν.cont, hν, fun v hv x hx => by
    have : ν.Unr v := by
      by_contra h
      exact hv (hT (by simpa using h))
    have := this x hx
    rwa [Hecke.loc_apply] at this⟩
  have uα : ∀ T : Finset (AutomorphicTensorProduct.Pl k), ram.toFinset ⊆ T → UnC T α := fun T hT =>
    unC_mul (uT0 T hT) C.c₁ C.u₁ fun v x hx => (C.unr v x hx).1
  have uβ : ∀ T : Finset (AutomorphicTensorProduct.Pl k), ram.toFinset ⊆ T → UnC T β := fun T hT =>
    unC_mul (uT0 T hT) C.c₂ C.u₂ fun v x hx => (C.unr v x hx).2
  have T0 := (uα _ subset_rfl)
  have T0' := (uβ _ subset_rfl)
  obtain ⟨Φ, T₁, hΦ, h01, s1, z1⟩ := nvZ m α β T0.1 T0'.1 T0.2.1 T0'.2.1 ram.toFinset
  obtain ⟨e₁, e₁0, -, he₁⟩ := (fz k T₁ m α β Φ hm (uα _ h01) (uβ _ h01) hΦ s1).2.2.1 2 (by norm_num)
  have zu : DoubleTateIntegral Set.univ m α β Φ 2 ≠ 0 := by rw [he₁]; exact mul_ne_zero z1 e₁0
  obtain ⟨hsw, -, -, -, hT, -⟩ := sb k Φ hΦ
  have gdA : ∀ B : Isob k, (∀ π ∈ B, π.f.Unitary) → ∀ᶠ T in atTop, Gd ν a t T B := fun B => by
    induction B using Multiset.induction_on with
    | empty => exact fun _ => Eventually.of_forall fun T => twistedPartialLFunctionData_zero ν a t T
    | cons π B ih =>
      intro h
      filter_upwards [gd1 I M ν hν a t hA π (h π (by simp)), ih fun p hp => h p (by simp [hp])] with T b c
      have := twistedPartialLFunctionData_add b c
      rwa [Multiset.singleton_add] at this
  obtain ⟨T, ⟨sT, sT'⟩, g, hTS⟩ := (hT.and ((gdA A hM.1).and (eventually_ge_atTop (S ∪ ram.toFinset)))).exists
  have hR : ram.toFinset ⊆ T := Finset.subset_union_right.trans hTS
  have c1 := fun w => continuous_localChar_of_unramified C.χ₁ w fun x hx => (C.unr w x hx).1
  have c2 := fun w => continuous_localChar_of_unramified C.χ₂ w fun x hx => (C.unr w x hx).2
  choose P₁ Pd₁ ε₁ h₁ using fun w => (lc k w (lc1 C.χ₁ w) ν (c1 w)).1
  choose P₂ Pd₂ ε₂ h₂ using fun w => (lc k w (lc1 C.χ₂ w) ν (c2 w)).1
  let P : Fin 2 → AutomorphicTensorProduct.Pl k → Polynomial ℂ := ![P₁, P₂]
  let Pd : Fin 2 → AutomorphicTensorProduct.Pl k → Polynomial ℂ := ![Pd₁, Pd₂]
  let ε : Fin 2 → AutomorphicTensorProduct.Pl k → ℂ → ℂ := ![ε₁, ε₂]
  have HL : ∀ w, AutomorphicRepresentationsGL.HasPairLAndEpsilonFactors (ν.cusp.loc w) (ch (lc1 C.χ₁ w)).out.2 (ψv w) (P 0 w) (Pd 0 w) (ε 0 w) ∧
      AutomorphicRepresentationsGL.HasPairLAndEpsilonFactors (ν.cusp.loc w) (ch (lc1 C.χ₂ w)).out.2 (ψv w) (P 1 w) (Pd 1 w) (ε 1 w) := fun w => ⟨h₁ w, h₂ w⟩
  obtain ⟨dZ, bZ, pZ, -⟩ := fz k T m α β Φ hm (uα T hR) (uβ T hR) hΦ sT
  obtain ⟨dZ', bZ', pZ', -⟩ := fz k T m β⁻¹ α⁻¹ (swappedFourierTransform Φ) hm (DegreeOneGammaFactors.unC_inv (uβ T hR)) (DegreeOneGammaFactors.unC_inv (uα T hR)) hsw sT'
  have loc := fun s h0 h1 => lt k C l t₀ ν 0 0 (fun w => 2 * a w) t T m P Pd ε hC hν hA hm (uT0 T hR) (fun w _ => HL w) Φ hΦ sT s h0 h1
  obtain ⟨E, pE, dE, f1, f2⟩ := hN Φ hΦ m hm
  obtain ⟨N, D, N', U, Y, dN, dN', dU, dY, eD, ⟨x₀, hx⟩, hU, hY, fe⟩ := g
  have sat2 : ∀ v : {v // v ∉ T}, satI A v.1 = {(C.χ₁ (localIdeleEmbedding₂ v.1 (SymplecticTransfer.unif v.1)) : ℂ), (C.χ₂ (localIdeleEmbedding₂ v.1 (SymplecticTransfer.unif v.1)) : ℂ)} := fun v =>
    (hM.2.2 v.1 fun h => v.2 (hTS (Finset.mem_union_left _ h))).2
  have eu : ∀ s, (fun v : {v // v ∉ T} => (TwistedEulerFactor ν A v.1 s)⁻¹) = fun w : {w // w ∉ T} =>
      ((1 - α (localIdeleEmbedding₂ w.1 (SymplecticTransfer.unif w.1)) * (SymplecticTransfer.qv w.1 : ℂ) ^ (-s)) * (1 - β (localIdeleEmbedding₂ w.1 (SymplecticTransfer.unif w.1)) * (SymplecticTransfer.qv w.1 : ℂ) ^ (-s)))⁻¹ := fun s => funext fun v => by
    rw [TwistedEulerFactor, sat2 v, eM_pair, Hecke.loc_apply]
    simp [hα, hβ, mul_assoc]
  have eu' : ∀ s, (fun v : {v // v ∉ T} => (Eu' ν A v.1 s)⁻¹) = fun w : {w // w ∉ T} =>
      ((1 - β⁻¹ (localIdeleEmbedding₂ w.1 (SymplecticTransfer.unif w.1)) * (SymplecticTransfer.qv w.1 : ℂ) ^ (-s)) * (1 - α⁻¹ (localIdeleEmbedding₂ w.1 (SymplecticTransfer.unif w.1)) * (SymplecticTransfer.qv w.1 : ℂ) ^ (-s)))⁻¹ := fun s => funext fun v => by
    rw [Eu', sat2 v, Hecke.loc_apply, eM_dual]
    simp only [hα, hβ, MonoidHom.inv_apply, MonoidHom.mul_apply, Units.val_inv_eq_inv_val, Units.val_mul]
  set Z := DoubleTateIntegral (IdelesUnitOutside T) m α β Φ with hZ
  set Zd := DoubleTateIntegral (IdelesUnitOutside T) m β⁻¹ α⁻¹ (swappedFourierTransform Φ) with hZd
  have E2 : E 2 ≠ 0 := by rw [f1 2 (by norm_num)]; exact zu
  have mE : IsMeromorphicNowhereLocallyZero E := isMeromorphicNowhereLocallyZero_of_entire dE E2
  have h1 : ∀ s : ℂ, max x₀ 1 < s.re → D s * E s = Z s * N s := fun s hs => by
    have r1 : x₀ < s.re := lt_of_le_of_lt (le_max_left _ _) hs
    have r2 : 1 < s.re := lt_of_le_of_lt (le_max_right _ _) hs
    obtain ⟨⟨e₂, b₂, c₂⟩, -⟩ := hx s r1
    obtain ⟨e, -, he, hz⟩ := pZ s r2
    have ee : e₂ = e := (eu s ▸ b₂).unique he
    rw [f1 s r2, hz, c₂, ee]; ring
  have h2 : ∀ s : ℂ, max x₀ 1 < s.re → D (1 - s) * E (1 - s) = Zd s * N' s := fun s hs => by
    have r1 : x₀ < s.re := lt_of_le_of_lt (le_max_left _ _) hs
    have r2 : 1 < s.re := lt_of_le_of_lt (le_max_right _ _) hs
    obtain ⟨-, e₂, b₂, c₂⟩ := hx s r1
    obtain ⟨e, -, he, hz⟩ := pZ' s r2
    have ee : e₂ = e := (eu' s ▸ b₂).unique he
    rw [f2 (1 - s) (by simp; linarith), sub_sub_cancel, hz, c₂, ee]; ring
  have st := strip_id dE eD.1 dN dN' dZ dZ' (max x₀ 1) h1 h2
  have nzF : ∀ w (i : Fin 2) {s : ℂ}, s.re ≠ 0 → evq w (P i w) s ≠ 0 ∧ evq w (Pd i w) s ≠ 0 := fun w i s hs => by
    fin_cases i
    · exact localFactor_eval_ne_zero_of_re_ne_zero lc C.χ₁ ν hν w (c1 w) C.u₁ (HL w).1 hs
    · exact localFactor_eval_ne_zero_of_re_ne_zero lc C.χ₂ ν hν w (c2 w) C.u₂ (HL w).2 hs
  have mo : ∀ w (i : Fin 2), Differentiable ℂ (ε i w) ∧ ∀ s, ε i w s ≠ 0 := fun w i => by
    fin_cases i
    · exact mono_d (gam_mono I ν w (c1 w) (HL w).1)
    · exact mono_d (gam_mono I ν w (c2 w) (HL w).2)
  have dAf : Differentiable ℂ (DualLocalFactorProduct Pd T) := by
    show Differentiable ℂ fun s => ∏ w ∈ T, ∏ i, evq w (Pd i w) (1 - s)
    exact Differentiable.fun_finsetProd fun w _ => Differentiable.fun_finsetProd fun i _ => (differentiable_localPolynomialEval w _).comp (by fun_prop)
  have dBf : Differentiable ℂ (FiniteEpsilonPolynomialProduct P ε T) := by
    show Differentiable ℂ fun s => ∏ w ∈ T, ∏ i, ε i w s * evq w (P i w) s
    exact Differentiable.fun_finsetProd fun w _ => Differentiable.fun_finsetProd fun i _ => (mo w i).1.mul (differentiable_localPolynomialEval w _)
  have afn : ∀ s : ℂ, s.re ≠ 1 → DualLocalFactorProduct Pd T s ≠ 0 := fun s hs => Finset.prod_ne_zero_iff.2 fun w _ => Finset.prod_ne_zero_iff.2 fun i _ =>
    (nzF w i (s := 1 - s) (by simp only [Complex.sub_re, Complex.one_re]; intro h; apply hs; linarith)).2
  have bfn : ∀ s : ℂ, s.re ≠ 0 → FiniteEpsilonPolynomialProduct P ε T s ≠ 0 := fun s hs => Finset.prod_ne_zero_iff.2 fun w _ => Finset.prod_ne_zero_iff.2 fun i _ =>
    mul_ne_zero ((mo w i).2 s) (nzF w i hs).1
  have mg : ∀ X, IsMeromorphicNowhereLocallyZero (gM X) := fun X => ⟨fun s _ => (hasOrd_gM X s).1, fun s => by rw [(hasOrd_gM X s).2]; exact WithTop.coe_ne_top⟩
  have mU : IsMeromorphicNowhereLocallyZero U := isMeromorphicNowhereLocallyZero_of_entire dU (hU 1 (by simp))
  have mY : IsMeromorphicNowhereLocallyZero Y := isMeromorphicNowhereLocallyZero_of_entire dY (hY 0 (by simp))
  have mAf : IsMeromorphicNowhereLocallyZero (DualLocalFactorProduct Pd T) := isMeromorphicNowhereLocallyZero_of_entire dAf (afn 2 (by norm_num))
  have mBf : IsMeromorphicNowhereLocallyZero (FiniteEpsilonPolynomialProduct P ε T) := isMeromorphicNowhereLocallyZero_of_entire dBf (bfn 2 (by norm_num))
  have idW : MeromorphicEq (fun s => gM (shT a t (complexPlaceParameters A)) s * U s * DualLocalFactorProduct Pd T s) fun s => gM (shT a t (CharacterPairParameters l t₀)) s * FiniteEpsilonPolynomialProduct P ε T s * Y s := by
    refine monomialEquality_of_eq_on_critical_strip (((mg _).mul mU).mul mAf) (((mg _).mul mBf).mul mY) ?_
    filter_upwards [fe, mE.ne, eD.mer.ne] with s e1 g2 g3 a0 a1
    have e1' : N s * Y s = gM (shT a t (complexPlaceParameters A)) s * U s * N' (1 - s) := e1
    obtain ⟨q1, q2⟩ := st s a0 a1
    have l0 := loc s a0 a1
    change Zd (1 - s) * DualLocalFactorProduct Pd T s = ComplexGammaFactorProduct l t₀ (fun w => 2 * a w) t s * FiniteEpsilonPolynomialProduct P ε T s * Z s at l0
    rw [gammaFactor_eq_gammaProduct_shiftedParameters] at l0
    have de : D s * E s ≠ 0 := mul_ne_zero g3 g2
    have zn : Z s ≠ 0 := left_ne_zero_of_mul (q1 ▸ de)
    have nn : N' (1 - s) ≠ 0 := right_ne_zero_of_mul (q2 ▸ de)
    refine mul_left_cancel₀ (mul_ne_zero zn nn) ?_
    have st' : Z s * N s = Zd (1 - s) * N' (1 - s) := q1.symm.trans q2
    linear_combination (-(Z s * DualLocalFactorProduct Pd T s)) * e1' + (DualLocalFactorProduct Pd T s * Y s) * st' + (N' (1 - s) * Y s) * l0
  refine ⟨fun τ h => ?_, fun τ h => ?_⟩
  · obtain ⟨u, u0, oU⟩ := ord_nn dU (hU 1 (by simp)) τ
    have oY := ord_0 dY (hY τ h.le)
    have oA := ord_0 dAf (afn τ (by intro e; linarith))
    have oB := ord_0 dBf (bfn τ h.ne)
    have := ord_eq idW (((hasOrd_gM _ τ).mul oU).mul oA) (((hasOrd_gM _ τ).mul oB).mul oY)
    linarith
  · have oU := ord_0 dU (hU τ h.le)
    obtain ⟨y, y0, oY⟩ := ord_nn dY (hY 0 (by simp)) τ
    have oA := ord_0 dAf (afn τ h.ne')
    have oB := ord_0 dBf (bfn τ (by intro e; linarith))
    have := ord_eq idW (((hasOrd_gM _ τ).mul oU).mul oA) (((hasOrd_gM _ τ).mul oB).mul oY)
    linarith
end CyclicBaseChange.E.LocalFactorPoleOrder
end
end
