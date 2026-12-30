import Gln.Functoriality.SmallRank.LFunctions.GammaFactors.Telescoping
import Gln.Functoriality.SmallRank.LFunctions.LocalRankinSelberg.MaximalParabolic
import Gln.Functoriality.SmallRank.LFunctions.LocalRankinSelberg.GammaMultiplicativity
import Gln.Functoriality.SmallRank.GaloisRepresentations.WeilDeligne.Statement
import Gln.Functoriality.SmallRank.LFunctions.EpsilonFactors.Statement
section
open NumberField Filter Matrix
open scoped Classical Topology
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace BaseChangeAndInduction
open AutomorphicRepresentationsGL WeilDeligneTheory
open AutomorphicComparison (Rp GLv)
open LocalHarmonicAnalysis.LinkedSegments (Cl cl supp Cu dm IsGenericClass cl_eq cl_out dm_class_eq_card iso_of_class_eq₂ good_cl Dat ClassEmbedsInProduct ClassSubquotientOfProduct IsQuotientOfProduct₂ generic_iff_isGenericClass)
open LocalHarmonicAnalysis.ClassTwistDual (mirrorClass mirrorClass_cl mirrorClass_mirrorClass ind_cl class_eq_of_iso cl_rx' IsDualClass₂)
open LocalCoefficients (chr)
open AutomorphicRepresentationsGL.ZelevinskyClassification (tr sy iso_charTwist_of_iso reidx_charTwist_iso iso_of good_charTwist supercuspidal_charTwist)
open AutomorphicRepresentationsGL.Red (du th)
variable {x : Pt} {n m : ℕ} {ι ι' : Type} [Fintype ι] [DecidableEq ι] [Fintype ι'] [DecidableEq ι']
  {a b c : Cl x} {χ χ' : Chr x} {S T U : Multiset (Cl x)} {ψ : AddChar x.K Circle} {L : List (Cl x)}
open Polynomial
open LocalHarmonicAnalysis LocalHarmonicAnalysis.WhittakerTypeLFactors
open LocalHarmonicAnalysis.MirabolicRankinSelberg (La Xs lR)
variable {P Pd P' Pd' : ℂ[X]} {ε ε' : ℂ → ℂ}
namespace G
def IsClassRankinSelbergData (ψ : AddChar x.K Circle) (a b : Cl x) (P Pd : ℂ[X]) (ε : ℂ → ℂ) : Prop :=
  ∃ (n m : ℕ) (ρ : Rp (GLv (Fin n) x.v)) (ρ' : Rp (GLv (Fin m) x.v)), RankinSelbergGammaFactors.IsIrreducibleGeneric ψ ρ ∧ RankinSelbergGammaFactors.IsIrreducibleGeneric ψ ρ' ∧ cl ρ = a ∧ cl ρ' = b ∧
    HasPairLAndEpsilonFactors ρ ρ' ψ P Pd ε
variable {ρ : Rp (GLv (Fin n) x.v)} {ρ' : Rp (GLv (Fin m) x.v)}
theorem generic_class_of_irreducibleGeneric (g : RankinSelbergGammaFactors.IsIrreducibleGeneric ψ ρ) : 0 < dm (cl ρ) ∧ IsGenericClass ψ (cl ρ) := ⟨by simpa [dm_class_eq_card g.2.1] using g.1, (generic_class_iff_generic g.2.1).2 g.2.2⟩
theorem irreducibleGeneric_of_generic_class (h : 0 < dm (cl ρ)) (k : IsGenericClass ψ (cl ρ)) : RankinSelbergGammaFactors.IsIrreducibleGeneric ψ ρ := by
  have g := good_cl (cl_out _) (out_good h).1
  exact ⟨by simpa [dm_class_eq_card g] using h, g, (generic_class_iff_generic g).1 k⟩
theorem IsClassRankinSelbergData.any (g : ρ.Good) (g' : ρ'.Good) : IsClassRankinSelbergData ψ (cl ρ) (cl ρ') P Pd ε → HasPairLAndEpsilonFactors ρ ρ' ψ P Pd ε := by
  rintro ⟨n1, m1, τ, τ', i, i', e, e', L⟩
  obtain rfl : n1 = n := by simpa [dm_class_eq_card g, dm_class_eq_card i.2.1] using congrArg dm e
  obtain rfl : m1 = m := by simpa [dm_class_eq_card g', dm_class_eq_card i'.2.1] using congrArg dm e'
  exact ((Ld.eqv_iso g i.2.1 (iso_of_class_eq₂ g i.2.1 e.symm)).le (Ld.eqv_iso g' i'.2.1 (iso_of_class_eq₂ g' i'.2.1 e'.symm))).1 L
theorem IsClassRankinSelbergData.pos : IsClassRankinSelbergData ψ a b P Pd ε → (0 < dm a ∧ IsGenericClass ψ a) ∧ 0 < dm b ∧ IsGenericClass ψ b := by
  rintro ⟨n1, m1, τ, τ', i, i', rfl, rfl, L⟩; exact ⟨generic_class_of_irreducibleGeneric i, generic_class_of_irreducibleGeneric i'⟩
theorem IsClassRankinSelbergData.one : IsClassRankinSelbergData ψ a b P Pd ε → P.eval 0 = 1 ∧ Pd.eval 0 = 1 := fun ⟨_, _, _, _, _, _, _, _, L⟩ => LE.one L
theorem differentiable_evalQPow (P : ℂ[X]) : Differentiable ℂ (evq x.v P) := by
  unfold evq
  exact P.differentiable.comp (Differentiable.const_cpow (by fun_prop) (.inl Ld.q0))
theorem isMeromorphicNowhereLocallyZero_evalQPow (h : P.eval 0 = 1) : IsMeromorphicNowhereLocallyZero (evq x.v P) :=
  let ⟨s, hs⟩ := (MirabolicRankinSelberg.poly_ev (v := x.v) (P := P) (by rintro rfl; simp at h)).exists
  isMeromorphicNowhereLocallyZero_of_entire (differentiable_evalQPow P) hs
theorem mono_diff (h : Ja.Mono x.v ε) : Differentiable ℂ ε := by
  obtain ⟨c, f, -, h⟩ := h
  rw [funext h]
  exact (Differentiable.const_cpow (by fun_prop) (.inl Ld.q0)).const_mul c
theorem meromorphic_of_mono (h : Ja.Mono x.v ε) : IsMeromorphicNowhereLocallyZero ε := isMeromorphicNowhereLocallyZero_of_entire (mono_diff h) (h.ne 0)
variable (G : GoodPsi x ψ)
include G
theorem wt (g : RankinSelbergGammaFactors.IsIrreducibleGeneric ψ ρ) : HasWhittakerTypeFunctional ρ ψ := wt_good G.1 G.2 g.2.1 g.2.2
theorem IsClassRankinSelbergData.mono : IsClassRankinSelbergData ψ a b P Pd ε → Ja.Mono x.v ε := fun ⟨_, _, _, _, i, i', _, _, L⟩ =>
  Ja.mono_LE i.2.1 i'.2.1 G.1 G.2 i.2.2 i'.2.2 L
theorem exists_classRankinSelbergData (h : 0 < dm a) (h' : 0 < dm b) (k : IsGenericClass ψ a) (k' : IsGenericClass ψ b) : ∃ P Pd ε, IsClassRankinSelbergData ψ a b P Pd ε := by
  obtain ⟨n, ρ, -, g, rfl⟩ := rep h
  obtain ⟨m, ρ', -, g', rfl⟩ := rep h'
  have i := irreducibleGeneric_of_generic_class h k
  have i' := irreducibleGeneric_of_generic_class h' k'
  obtain ⟨P, Pd, ε, L⟩ := exists_LE i.1 i'.1 (wt G i) (wt G i')
  exact ⟨P, Pd, ε, _, _, _, _, i, i', rfl, rfl, L⟩
omit G in
theorem epsilon_mul_evalQPow_cross_eq {γ} (h : RankinSelbergGammaFactors.X.IsGammaOfEpsilon x.v γ P Pd ε) (h' : RankinSelbergGammaFactors.X.IsGammaOfEpsilon x.v γ P' Pd' ε') (s) :
    ε s * evq x.v P s * evq x.v Pd' (1 - s) = ε' s * evq x.v P' s * evq x.v Pd (1 - s) := by
  simpa using RankinSelbergGammaFactors.X.gam_of (I := Unit) (γ' := fun _ => γ) h (fun _ => h') (by simp) s
theorem uniq_aux (h : IsClassRankinSelbergData ψ a b P Pd ε) (h' : IsClassRankinSelbergData ψ a b P' Pd' ε' ∨ IsClassRankinSelbergData ψ b a P' Pd' ε') : P = P' ∧ Pd = Pd' ∧ ε = ε' := by
  have m1 := h.mono G
  have m2 := h'.elim (·.mono G) (·.mono G)
  obtain ⟨n1, m1, τ, τ', i, i', rfl, rfl, L⟩ := h
  have l := lPolynomial_of_lEpsilonFactors G.1 G.2 i.2.1.1 i'.2.1.1 L
  have k := RankinSelbergGammaFactors.X.link' G.1 G.2 (wt G i) (wt G i') i i' .rfl .rfl L
  have : (LL τ τ' ψ P' ∧ LL (th τ) (th τ') ψ Pd') ∧ RankinSelbergGammaFactors.X.IsGammaOfEpsilon x.v (RankinSelbergGammaFactors.X.gam ψ ⟨_, τ⟩ ⟨_, τ'⟩) P' Pd' ε' := by
    rcases h' with h' | h'
    · have L' := h'.any i.2.1 i'.2.1
      exact ⟨lPolynomial_of_lEpsilonFactors G.1 G.2 i.2.1.1 i'.2.1.1 L', RankinSelbergGammaFactors.X.link' G.1 G.2 (wt G i) (wt G i') i i' .rfl .rfl L'⟩
    · have L' := h'.any i'.2.1 i.2.1
      exact ⟨(lPolynomial_of_lEpsilonFactors G.1 G.2 i'.2.1.1 i.2.1.1 L').imp LL.symm LL.symm, RankinSelbergGammaFactors.X.gam_symm G.1 G.2 _ _ ▸
        RankinSelbergGammaFactors.X.link' G.1 G.2 (wt G i') (wt G i) i' i .rfl .rfl L'⟩
  obtain rfl := l.1.uniq this.1.1
  obtain rfl := l.2.uniq this.1.2
  refine ⟨rfl, rfl, MeromorphicEq.eq_of_cont ?_ (mono_diff ‹_›).continuous (mono_diff m2).continuous⟩
  exact MeromorphicEq.cancel_right (isMeromorphicNowhereLocallyZero_evalQPow (LE.one L).1) (MeromorphicEq.cancel_right ((isMeromorphicNowhereLocallyZero_evalQPow (LE.one L).2).refl 1) (.of_eq (epsilon_mul_evalQPow_cross_eq k this.2)))
theorem IsClassRankinSelbergData.symm (h : IsClassRankinSelbergData ψ a b P Pd ε) : IsClassRankinSelbergData ψ b a P Pd ε := by
  obtain ⟨_, _, _, h'⟩ := exists_classRankinSelbergData G h.pos.2.1 h.pos.1.1 h.pos.2.2 h.pos.1.2
  obtain ⟨rfl, rfl, rfl⟩ := uniq_aux G h (.inr h')
  exact h'
theorem repGamma_eq_epsilon_mul_div (i : RankinSelbergGammaFactors.IsIrreducibleGeneric ψ ρ) (i' : RankinSelbergGammaFactors.IsIrreducibleGeneric ψ ρ') (L : HasPairLAndEpsilonFactors ρ ρ' ψ P Pd ε) :
    rankinSelbergGammaFactor ρ ρ' ψ = fun s => ε s * evq x.v P s / evq x.v Pd (1 - s) := by
  have := Classical.epsilon_spec (p := fun t : ℂ[X] × ℂ[X] × (ℂ → ℂ) => HasPairLAndEpsilonFactors ρ ρ' ψ t.1 t.2.1 t.2.2) ⟨(P, Pd, ε), L⟩
  obtain ⟨e1, e2, e3⟩ := uniq_aux G ⟨_, _, _, _, i, i', rfl, rfl, this⟩ (.inl ⟨_, _, _, _, i, i', rfl, rfl, L⟩)
  funext s; simp only [rankinSelbergGammaFactor, e1, e2, e3]
theorem IsClassRankinSelbergData.gam (h : IsClassRankinSelbergData ψ a b P Pd ε) : BaseChangeAndInduction.gam a b ψ = fun s => ε s * evq x.v P s / evq x.v Pd (1 - s) := by
  have p := h.pos
  rw [← cl_out a, ← cl_out b] at h p
  have i := irreducibleGeneric_of_generic_class p.1.1 p.1.2
  have i' := irreducibleGeneric_of_generic_class p.2.1 p.2.2
  exact repGamma_eq_epsilon_mul_div G i i' (h.any i.2.1 i'.2.1)
theorem IsClassRankinSelbergData.mer (h : IsClassRankinSelbergData ψ a b P Pd ε) : IsMeromorphicNowhereLocallyZero (BaseChangeAndInduction.gam a b ψ) := by
  rw [h.gam G]; exact ((meromorphic_of_mono (h.mono G)).mul (isMeromorphicNowhereLocallyZero_evalQPow h.one.1)).div ((isMeromorphicNowhereLocallyZero_evalQPow h.one.2).refl 1)
theorem sub_sq {β : SymplecticTransfer.Blocks n} {π : ∀ i, Rp (GLv (β.B i) x.v)} : AutomorphicComparison.IsSubquotientRep (AutomorphicComparison.ParabolicInducedSpace β π 0) ρ → Sub ρ (parabolicProduct β π) ψ :=
  fun ⟨A, le, iv, T, p, q⟩ => sub_of G.1 Red.smooth_induced_rep (A := A.comap (AutomorphicComparison.ParabolicInducedSpace β π 0).subtype) (fun g y h => iv g _ h)
    (T ∘ₗ Submodule.subtype _ ∘ₗ Submodule.subtype _) (fun y =>
      let ⟨f, h, e⟩ := p.ge (Submodule.mem_top (x := y)); ⟨⟨⟨f, le h⟩, h⟩, e⟩) fun g y => q g _ y.2
theorem blocks_generic_of_classes_generic {β : SymplecticTransfer.Blocks n} {π : ∀ i, Rp (GLv (β.B i) x.v)} (d : Dat β π L) (h : ∀ c ∈ L, IsGenericClass ψ c) : HasIrreducibleGenericBlocks π ψ := fun i =>
  ⟨d.1 i, (generic_class_iff_generic (Lc.good_reidx _ (d.1 i))).1 (by rw [cl_rx']; exact h _ (d.mem i))⟩
end G
open G
variable (G : GoodPsi x ψ)
include G
theorem gam_comm (h : 0 < dm a) (h' : 0 < dm b) (k : IsGenericClass ψ a) (k' : IsGenericClass ψ b) : gam a b ψ = gam b a ψ :=
  let ⟨_, _, _, d⟩ := exists_classRankinSelbergData G h h' k k'; (d.gam G).trans ((d.symm G).gam G).symm
theorem isMeromorphicNowhereLocallyZero_gamma (h : 0 < dm a) (h' : 0 < dm b) (k : IsGenericClass ψ a) (k' : IsGenericClass ψ b) : IsMeromorphicNowhereLocallyZero (gam a b ψ) :=
  let ⟨_, _, _, d⟩ := exists_classRankinSelbergData G h h' k k'; d.mer G
theorem gam_sq (q : ClassSubquotientOfProduct a L) (h : 0 < dm a) (h' : 0 < dm b) (k : IsGenericClass ψ a) (k' : IsGenericClass ψ b) : MeromorphicEq (gam a b ψ) (multisetGammaFactor L {b} ψ) := by
  have gl := q.gp G k
  obtain ⟨n, ρ, β, π, g, rfl, d, q⟩ := q
  obtain ⟨m, ρ', -, g', rfl⟩ := rep h'
  have i := irreducibleGeneric_of_generic_class h k
  have i' := irreducibleGeneric_of_generic_class h' k'
  have gb := blocks_generic_of_classes_generic G d gl
  obtain ⟨P, Pd, ε, L0⟩ := exists_LE i.1 i'.1 (wt G i) (wt G i')
  obtain ⟨P1, Pd1, ε1, L1⟩ := exists_LE i.1 i'.1 (gb.wt G) (wt G i')
  have ig : ∀ j, RankinSelbergGammaFactors.IsIrreducibleGeneric ψ (reindexToFin (π j)) := fun j => ⟨card_B j, Lc.good_reidx _ (gb j).1, (gb j).2⟩
  choose Q Qd η L2 using fun j => exists_LE (card_B j) i'.1 (wt G (ig j)) (wt G i')
  have e1 := epsilon_mul_evalQPow_cross_eq (RankinSelbergGammaFactors.X.link' G.1 G.2 (wt G i) (wt G i') i i' .rfl .rfl L0)
    (RankinSelbergGammaFactors.X.link' G.1 G.2 (gb.wt G) (wt G i') i i' (sub_sq G q) .rfl L1)
  have e2 := (j31 x n m β π ρ' ψ _ _ _ _ _ _ i.1 i'.1 G gb g' i'.2.2).1 L1 L2
  have e3 : ∀ j, gam (cl (π j)) (cl ρ') ψ = _ := fun j =>
    IsClassRankinSelbergData.gam G ⟨_, _, _, _, ig j, i', by rw [reindexToFin, cl_rx'], rfl, L2 j⟩
  rw [IsClassRankinSelbergData.gam G ⟨_, _, _, _, i, i', rfl, rfl, L0⟩, ← d.2]
  filter_upwards [((isMeromorphicNowhereLocallyZero_evalQPow (x := x) (LE.one L0).2).refl 1).ne, ((isMeromorphicNowhereLocallyZero_evalQPow (x := x) (LE.one L1).2).refl 1).ne,
    eventually_all.2 fun j => ((isMeromorphicNowhereLocallyZero_evalQPow (x := x) (LE.one (L2 j)).2).refl 1).ne] with s p1 p2 p3
  simp only [multisetGammaFactor, Multiset.map_coe, Multiset.prod_coe, List.map_ofFn, List.prod_ofFn, Multiset.map_singleton,
    Multiset.prod_singleton, Function.comp, e3, Finset.prod_div_distrib]
  rw [(div_eq_div_iff p1 p2).2 (e1 s), div_eq_div_iff p2 (Finset.prod_ne_zero_iff.2 fun j _ => p3 j)]
  exact e2 s
theorem gam_supp_left (h : 0 < dm a) (h' : 0 < dm b) (k : IsGenericClass ψ a) (k' : IsGenericClass ψ b) : MeromorphicEq (gam a b ψ) (multisetGammaFactor (supp a) {b} ψ) := by
  obtain ⟨M, c, q⟩ := LocalHarmonicAnalysis.LinkedSegments.cs h
  rw [q.sq.supp_eq_of_subquotient_supercuspidal c]; exact gam_sq G q.sq h h' k k'
theorem multisetGamma_comm (h : AllCuspidal S) (h' : AllCuspidal T) : multisetGammaFactor S T ψ = multisetGammaFactor T S ψ := funext fun s => by
  rw [multisetGammaFactor, multisetGammaFactor, Multiset.prod_map_prod_map]
  exact congrArg _ (Multiset.map_congr rfl fun b m => congrArg _ (Multiset.map_congr rfl fun a m' => by
    rw [gam_comm G (h a m').pos (h' b m).pos ((h a m').gp G) ((h' b m).gp G)]))
theorem meromorphic_gamM_of_cuspidal (h : AllCuspidal S) (h' : AllCuspidal T) : IsMeromorphicNowhereLocallyZero (multisetGammaFactor S T ψ) := IsMeromorphicNowhereLocallyZero.mprod _ fun a m => IsMeromorphicNowhereLocallyZero.mprod _ fun b m' =>
  isMeromorphicNowhereLocallyZero_gamma G (h a m).pos (h' b m').pos ((h a m).gp G) ((h' b m').gp G)
theorem gam_supp (h : 0 < dm a) (h' : 0 < dm b) (k : IsGenericClass ψ a) (k' : IsGenericClass ψ b) : MeromorphicEq (gam a b ψ) (multisetGammaFactor (supp a) (supp b) ψ) := by
  refine (gam_supp_left G h h' k k').trans (MeromorphicEq.mprod _ fun c m => ?_)
  have u := allCuspidal_support h c m
  have := gam_supp_left G h' u.pos k' (u.gp G)
  rw [gam_comm G h' u.pos k' (u.gp G), multisetGamma_comm G (allCuspidal_support h') (by simpa [AllCuspidal] using u)] at this
  simp only [Multiset.map_singleton, Multiset.prod_singleton]
  convert this using 1; funext s; simp [multisetGammaFactor]
omit G
theorem gamLE : GammaFactorDependsOnSupports := fun x n m ρ ρ' ψ n0 m0 G g g' w w' => by
  have i : RankinSelbergGammaFactors.IsIrreducibleGeneric ψ ρ := ⟨n0, g, w⟩
  have i' : RankinSelbergGammaFactors.IsIrreducibleGeneric ψ ρ' := ⟨m0, g', w'⟩
  obtain ⟨P, Pd, ε, L0⟩ := exists_LE i.1 i'.1 (wt G i) (wt G i')
  have e : gam (cl ρ) (cl ρ') ψ = rankinSelbergGammaFactor ρ ρ' ψ := (IsClassRankinSelbergData.gam G ⟨_, _, _, _, i, i', rfl, rfl, L0⟩).trans (repGamma_eq_epsilon_mul_div G i i' L0).symm
  exact ⟨fun P Pd ε L => congrFun (repGamma_eq_epsilon_mul_div G i i' L), e, e ▸ gam_supp G (generic_class_of_irreducibleGeneric i).1 (generic_class_of_irreducibleGeneric i').1 (generic_class_of_irreducibleGeneric i).2 (generic_class_of_irreducibleGeneric i').2⟩
end BaseChangeAndInduction
end
end
section
open NumberField Filter Matrix
open scoped Classical Topology
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace BaseChangeAndInduction
open AutomorphicRepresentationsGL WeilDeligneTheory
open AutomorphicComparison (Rp GLv)
open LocalHarmonicAnalysis.LinkedSegments (Cl cl supp Cu dm IsGenericClass cl_eq cl_out dm_class_eq_card iso_of_class_eq₂ good_cl Dat ClassEmbedsInProduct ClassSubquotientOfProduct IsQuotientOfProduct₂ generic_iff_isGenericClass)
open LocalHarmonicAnalysis.ClassTwistDual (mirrorClass mirrorClass_cl mirrorClass_mirrorClass ind_cl class_eq_of_iso cl_rx' IsDualClass₂)
open LocalCoefficients (chr)
open AutomorphicRepresentationsGL.ZelevinskyClassification (tr sy iso_charTwist_of_iso reidx_charTwist_iso iso_of good_charTwist supercuspidal_charTwist)
open AutomorphicRepresentationsGL.Red (du th)
variable {x : Pt} {n m : ℕ} {ι ι' : Type} [Fintype ι] [DecidableEq ι] [Fintype ι'] [DecidableEq ι']
  {a b c : Cl x} {χ χ' : Chr x} {S T U : Multiset (Cl x)} {ψ : AddChar x.K Circle} {L : List (Cl x)}
open Polynomial
open LocalHarmonicAnalysis LocalHarmonicAnalysis.WhittakerTypeLFactors
open LocalHarmonicAnalysis.MirabolicRankinSelberg (La Xs lR)
variable {P Pd P' Pd' : ℂ[X]} {ε ε' : ℂ → ℂ}
open SymplecticTransfer AdelicSymplecticBasics MeasureTheory
open LocalHarmonicAnalysis.MirabolicRankinSelberg (GG emb lw)
namespace G
variable {ρ : Rp (GLv (Fin n) x.v)} {ρ' : Rp (GLv (Fin m) x.v)} {z : ℂ} {j : ℕ}
abbrev dt (g : GLv (Fin n) x.v) : x.Kˣ := GeneralLinearGroup.det g
def tc (χ : Chr x) (W : GLv (Fin n) x.v → ℂ) (g : GLv (Fin n) x.v) : ℂ := χ (dt g) * W g
theorem whittakerModel_twist_eq_image (ρ : Rp (GLv (Fin n) x.v)) (χ : Chr x) : Wh (twC ρ (dC _ χ)) ψ = tc χ '' Wh ρ ψ := by
  have k : ∀ Λ : ρ.Y →ₗ[ℂ] ℂ, WhF (twC ρ (dC _ χ)) ψ Λ ↔ WhF ρ ψ Λ := fun Λ => forall₂_congr fun u hu => by
    rw [show (twC ρ (dC _ χ)).π u = ρ.π u from show (χ (dt u) : ℂ) • ρ.π u = _ by
      rw [show dt u = 1 from Units.ext hu.det]; simp]; rfl
  have l : ∀ (Λ : ρ.Y →ₗ[ℂ] ℂ) y, (tc χ fun g => Λ (ρ.π g y)) = fun g => Λ ((twC ρ (dC _ χ)).π g y) :=
    fun Λ y => funext fun g => (map_smul Λ _ _).symm
  ext W
  exact ⟨fun ⟨Λ, a, y, e⟩ => ⟨_, ⟨Λ, (k Λ).1 a, y, rfl⟩, (l Λ y).trans e.symm⟩,
    fun ⟨_, ⟨Λ, a, y, rfl⟩, e⟩ => ⟨Λ, (k Λ).2 a, y, e.symm.trans (l Λ y)⟩⟩
theorem det_block₂ (hm : m ≤ n) (h : GLv (Fin m) x.v) (y : Fin j → Fin m → x.K) : dt (blk n h y) = dt h := by
  rw [MirabolicRankinSelberg.blk_eq hm, dt, map_mul, show GeneralLinearGroup.det (lw hm (of y)) = 1 from Units.ext ?_, mul_one]
  · exact Units.ext (MirabolicRankinSelberg.emb_det hm h)
  show (lw hm (of y)).val.det = 1
  rw [det_of_isLowerTriangular]
  · exact Finset.prod_eq_one fun a _ => by rw [MirabolicRankinSelberg.lowerUnipotent_val₃, Matrix.add_apply, MirabolicRankinSelberg.lowerBlockMatrix_apply, dif_neg (by omega)]; simp
  · intro a b l
    have l : a < b := l
    rw [MirabolicRankinSelberg.lowerUnipotent_val₃, Matrix.add_apply, MirabolicRankinSelberg.lowerBlockMatrix_apply, dif_neg (by have := Fin.lt_def.1 l; omega)]; simp [l.ne]
theorem integralModUnipotent_const_mul (c : ℂ) (f : GLv (Fin m) x.v → ℂ) : intN (fun g => c * f g) = c * intN f := by
  simp only [intN, integral_const_mul, ← tsum_mul_left, mul_left_comm c]
theorem tilde_tc_eq_mul_tc_inv_tilde (χ : Chr x) (W : GLv (Fin n) x.v → ℂ) :
    tilde (tc χ W) = fun g => χ (dt (Jn n _)) * tc χ⁻¹ (tilde W) g := funext fun g => by
  rw [tc, RankinSelbergGammaFactors.X.tilde_eq_antidiagonal_mul_inverseTranspose, RankinSelbergGammaFactors.X.tilde_eq_antidiagonal_mul_inverseTranspose, tc, dt, map_mul, show GeneralLinearGroup.det (invTranspose g) = (dt g)⁻¹ from by
    rw [← map_inv]; exact Units.ext (det_transpose _)]
  simp [mul_assoc]
theorem tilde_const_mul (c : ℂ) (W : GLv (Fin n) x.v → ℂ) : tilde (fun g => c * W g) = fun g => c * tilde W g := rfl
theorem tc_const_mul₂ (c : ℂ) (W : GLv (Fin n) x.v → ℂ) : tc χ (fun g => c * W g) = fun g => c * tc χ W g :=
  funext fun g => mul_left_comm _ _ _
theorem rt_const_mul_tc (c : ℂ) (W : GLv (Fin n) x.v → ℂ) (w) :
    rt w (fun g => c * tc χ W g) = fun g => (c * χ (dt w)) * tc χ (rt w W) g := funext fun g => by
  simp only [rt, tc, dt, map_mul, Units.val_mul]; ring
theorem sign_sh (p : ℕ) (h : p ≤ n + 1) : Equiv.Perm.sign (RankinSelbergGammaFactors.sh (n + 1) p) = (-1) ^ (p * n) := by
  induction p with
  | zero => rw [show RankinSelbergGammaFactors.sh (n + 1) 0 = 1 from Equiv.ext fun b => Fin.ext (by simp [RankinSelbergGammaFactors.sh_val h])]; simp
  | succ p ih =>
    have : RankinSelbergGammaFactors.sh (n + 1) (p + 1) * finRotate (n + 1) = RankinSelbergGammaFactors.sh (n + 1) p := Equiv.ext fun b => Fin.ext (by
      have := b.2
      simp only [Equiv.Perm.mul_apply, RankinSelbergGammaFactors.sh_val h, RankinSelbergGammaFactors.sh_val (Nat.le_of_succ_le h), coe_finRotate, Fin.ext_iff, Fin.val_last]
      split_ifs <;> omega)
    have e := ih (Nat.le_of_succ_le h)
    rw [← this, map_mul, sign_finRotate, Nat.add_sub_cancel] at e
    rw [add_mul, one_mul, pow_add, ← e, mul_assoc, ← mul_pow]; simp
theorem aux_value_of_rank_lt (hm : m < n) : dt (x := x) (Jn n _) * dt (Jn m _) = (-1) ^ (m * (n - 1)) * dt (partialLongWeylElement₂ n m x.v) := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_zero_of_lt hm)
  have := congrArg dt (RankinSelbergGammaFactors.X.J_emb (v := x.v) hm.le)
  rw [dt, dt, map_mul, map_mul] at this
  refine (congrArg _ (Units.ext (MirabolicRankinSelberg.emb_det hm.le _).symm)).trans (this.trans (congrArg (· * _) (Units.ext ?_)))
  show ((1 : Matrix _ _ x.K).submatrix id _).det = _
  rw [det_permute', sign_sh _ hm.le]; simp
theorem quot_sc {Ψ e} (c : ℂ) (q : Quot x.v P Ψ e) : Quot x.v P (fun s => c * Ψ s) fun s => c * e s :=
  MirabolicRankinSelberg.quot_iff.2 ⟨(MirabolicRankinSelberg.isLaurentPolynomialIn_const _).mul (MirabolicRankinSelberg.quot_iff.1 q).1, (MirabolicRankinSelberg.quot_iff.1 q).2.mono fun s e => by rw [e, mul_assoc]⟩
theorem quot_of_shift_mul_const {Ψ e} {c : ℂ} (c0 : c ≠ 0) (q : Quot x.v (Ld.sh x.v z P) (fun s => c * Ψ (s + z)) e) :
    Quot x.v P Ψ fun s => c⁻¹ * e (s - z) := by
  have := quot_sc c⁻¹ (Ld.quot_sh (-z) q)
  rw [show Ld.sh x.v (-z) (Ld.sh x.v z P) = P by
    simp [Ld.sh, comp_assoc, ← mul_assoc, ← C_mul, ← Complex.cpow_add _ _ (Ld.q0 (v := x.v))]] at this
  simpa [c0, sub_eq_add_neg] using this
theorem sgn_tw (g : ρ.Good) : centralCharacterNegOne (twC ρ (dC _ χ)) = χ (-1) ^ n * centralCharacterNegOne ρ := by
  have := g.2.1
  have : Nontrivial (twC ρ (dC _ χ)).Y := this
  rw [Ld.sgn_eq (cc_spec g (-1))]
  refine Ld.sgn_eq (show (χ (dt _) : ℂ) • ρ.π _ = _ from ?_)
  rw [cc_spec g, dt, det_sc, smul_smul]; simp
theorem neg_sq (χ : Chr x) : (χ (-1) : ℂ) * χ (-1) = 1 := by rw [← Units.val_mul, ← map_mul]; simp
theorem set_sc {I : Type} {W : Set (GLv (Fin n) x.v → ℂ)} (hW : ∀ w ∈ W, ∀ c : ℂ, (fun g => c * w g) ∈ W) {c : ℂ} (c0 : c ≠ 0)
    {p : I → Prop} {A B : (GLv (Fin n) x.v → ℂ) → I → ℂ → ℂ} (hB : ∀ (d : ℂ) w i, B (fun g => d * w g) i = fun s => d * B w i s)
    (e : ∀ w i, A w i = fun s => c * B w i (s + z)) :
    {Ψ | ∃ w ∈ W, ∃ i, p i ∧ Ψ = A w i} = (fun Ψ s => Ψ (s + z)) '' {Ψ | ∃ w ∈ W, ∃ i, p i ∧ Ψ = B w i} := Set.ext fun Ψ =>
  ⟨fun ⟨w, a, i, b, h⟩ => ⟨_, ⟨_, hW w a c, i, b, rfl⟩, by rw [h, e, hB]⟩, fun ⟨_, ⟨w, a, i, b, rfl⟩, h⟩ =>
    ⟨_, hW w a c⁻¹, i, b, by rw [← h, e, hB]; simp [c0]⟩⟩
variable (H : χ * χ' = nu x z)
include H
theorem prod_det (g : GLv (Fin n) x.v) : (χ (dt g) : ℂ) * χ' (dt g) = (‖g.val.det‖ : ℂ) ^ z := by
  rw [← Units.val_mul, ← MonoidHom.mul_apply, H, Lc.om_eq_norm_cpow]; rfl
theorem H_inv : χ⁻¹ * χ'⁻¹ = nu x (-z) := by rw [nu_neg, ← H, mul_inv χ]
theorem zetaIntegral_unequalRank_twist (hm : m ≤ n) (c c' : ℂ) (W : GLv (Fin n) x.v → ℂ) (W' : GLv (Fin m) x.v → ℂ) :
    PsiJ ψ j (fun g => c * tc χ W g) (fun g => c' * tc χ' W' g) = fun s => c * c' * PsiJ ψ j W W' (s + z) := funext fun s => by
  rw [PsiJ, PsiJ, ← integralModUnipotent_const_mul]
  refine congrArg intN (funext fun h => ?_)
  simp only [tc, det_block₂ hm, integral_const_mul]
  rw [show s + z - ((n : ℂ) - m) / 2 = z + (s - ((n : ℂ) - m) / 2) by ring, Complex.cpow_add _ _ (Lc.norm_det_ne_zero h), ← prod_det H]; ring
theorem zetaIntegral_equalRank_twist (c c' : ℂ) (W W' : GLv (Fin n) x.v → ℂ) (Φ) :
    PsiE (fun g => c * tc χ W g) (fun g => c' * tc χ' W' g) Φ = fun s => c * c' * PsiE W W' Φ (s + z) := funext fun s => by
  rw [PsiE, PsiE, ← integralModUnipotent_const_mul]
  refine congrArg intN (funext fun h => ?_)
  simp only [tc]
  rw [Complex.cpow_add _ _ (Lc.norm_det_ne_zero h), ← prod_det H]; ring
theorem prod_J : (χ (dt (Jn n _)) : ℂ) * χ' (dt (Jn n _)) = 1 := by
  rw [prod_det H, norm_det_K Jn_mem_integralGL]; simp
theorem neg_eq : (χ (-1) : ℂ) = χ' (-1) := by
  have : (χ (-1) : ℂ) * χ' (-1) = 1 := by rw [← Units.val_mul, ← MonoidHom.mul_apply, H, Lc.om_eq_norm_cpow]; simp
  linear_combination (χ (-1) : ℂ) * neg_sq χ' * (-1) + χ' (-1) * this
theorem lt_tw (hm : m < n) (g' : ρ'.Good) (L : LEpsilonFactorsOfLt ρ ρ' ψ P Pd ε) :
    LEpsilonFactorsOfLt (twC ρ (dC _ χ)) (twC ρ' (dC _ χ')) ψ (Ld.sh x.v z P) (Ld.sh x.v (-z) Pd) fun s => ε (s + z) := by
  have e1 : ∀ (W : GLv (Fin n) x.v → ℂ) (W' : GLv (Fin m) x.v → ℂ), PsiJ ψ 0 (tc χ W) (tc χ' W') =
      fun s => 1 * PsiJ ψ 0 W W' (s + z) := fun W W' => by simpa using zetaIntegral_unequalRank_twist H hm.le 1 1 W W'
  have l : ∀ (d : ℂ) (W : GLv (Fin n) x.v → ℂ) (W' : GLv (Fin m) x.v → ℂ), PsiJ ψ 0 (fun g => d * W g) W' =
      fun s => d * PsiJ ψ 0 W W' s := fun d W W' => by
    simpa [tc] using zetaIntegral_unequalRank_twist (χ := 1) (χ' := 1) (z := 0) (by rw [nu_zero]; ext; simp) hm.le d 1 W W'
  simp only [LEpsilonFactorsOfLt, whittakerModel_twist_eq_image, Set.exists_mem_image, Set.forall_mem_image]
  refine ⟨Ld.lFactorGenerator_shift _ (set_sc (fun _ => whittakerModel_smul_mem) one_ne_zero l e1) L.1,
    Ld.lFactorGenerator_shift _ (set_sc (B := fun w i => PsiJ ψ 0 (tilde w) (tilde i)) (fun _ => whittakerModel_smul_mem)
      (mul_ne_zero (χ (dt (Jn n _))).ne_zero (χ' (dt (Jn m _))).ne_zero) (fun d w i => l d (tilde w) _)
      fun w i => by rw [tilde_tc_eq_mul_tc_inv_tilde, tilde_tc_eq_mul_tc_inv_tilde, zetaIntegral_unequalRank_twist (H_inv H) hm.le]) L.2.1, fun W a W' b e e' q q' s => ?_⟩
  rw [e1] at q
  rw [tilde_tc_eq_mul_tc_inv_tilde, tilde_tc_eq_mul_tc_inv_tilde, rt_const_mul_tc, zetaIntegral_unequalRank_twist (H_inv H) hm.le] at q'
  have k : (χ (dt (Jn n _)) : ℂ) * χ⁻¹ (dt (partialLongWeylElement₂ n m x.v)) * χ' (dt (Jn m _)) = (χ' (-1) ^ m) ^ (n - 1) := by
    have d := congrArg (fun u => (χ u : ℂ)) (aux_value_of_rank_lt (x := x) hm)
    have j1 := prod_J (n := m) H
    have j2 : (χ (dt (Jn m _)) : ℂ) * χ (dt (Jn m _)) = 1 := by rw [← Units.val_mul, ← map_mul, ← map_mul, Jn_mul_self_eq_one]; simp
    simp only [map_mul, map_pow, Units.val_mul, Units.val_pow_eq_pow_val, neg_eq H] at d
    rw [← pow_mul, MonoidHom.inv_apply, Units.val_inv_eq_inv_val, mul_right_comm, mul_inv_eq_iff_eq_mul₀ (Units.ne_zero _), ← d]
    linear_combination (χ (dt (Jn n _)) : ℂ) * (χ (dt (Jn m _)) * j1 - χ' (dt (Jn m _)) * j2)
  rw [k] at q'
  have c0 : ((χ' (-1) : ℂ) ^ m) ^ (n - 1) ≠ 0 := by simp
  have := L.2.2 W a W' b _ _ (quot_of_shift_mul_const one_ne_zero q) (quot_of_shift_mul_const c0 q') (s + z)
  rw [inv_mul_eq_iff_eq_mul₀ c0, show 1 - (s + z) - -z = 1 - s by ring] at this
  rw [this, sgn_tw g', mul_pow]; simp [mul_assoc]
theorem eq_tw {ρ' : Rp (GLv (Fin n) x.v)} (g' : ρ'.Good) (L : LEpsilonFactorsOfEq ρ ρ' ψ P Pd ε) :
    LEpsilonFactorsOfEq (twC ρ (dC _ χ)) (twC ρ' (dC _ χ')) ψ (Ld.sh x.v z P) (Ld.sh x.v (-z) Pd) fun s => ε (s + z) := by
  have e1 : ∀ (W W' : GLv (Fin n) x.v → ℂ) Φ, PsiE (tc χ W) (tc χ' W') Φ =
      fun s => 1 * PsiE W W' Φ (s + z) := fun W W' Φ => by simpa using zetaIntegral_equalRank_twist H 1 1 W W' Φ
  have e2 : ∀ (W W' : GLv (Fin n) x.v → ℂ) Φ, PsiE (tilde (tc χ W)) (tilde (tc χ' W')) Φ =
      fun s => 1 * PsiE (tilde W) (tilde W') Φ (s + -z) := fun W W' Φ => by rw [tilde_tc_eq_mul_tc_inv_tilde, tilde_tc_eq_mul_tc_inv_tilde, zetaIntegral_equalRank_twist (H_inv H), prod_J H]
  simp only [LEpsilonFactorsOfEq, whittakerModel_twist_eq_image, Set.exists_mem_image, Set.forall_mem_image, e1, e2]
  refine ⟨Ld.lFactorGenerator_shift _ (Set.ext fun Ψ => ?_) L.1, Ld.lFactorGenerator_shift _ (Set.ext fun Ψ => ?_) L.2.1, fun W a W' b Φ c e e' q q' s => ?_⟩
  iterate 2
    simp only [one_mul]
    exact ⟨fun ⟨W, a, W', b, Φ, c, e⟩ => ⟨_, ⟨W, a, W', b, Φ, c, rfl⟩, e.symm⟩,
      fun ⟨_, ⟨W, a, W', b, Φ, c, rfl⟩, e⟩ => ⟨W, a, W', b, Φ, c, e.symm⟩⟩
  have := L.2.2 W a W' b Φ c _ _ (quot_of_shift_mul_const one_ne_zero q) (quot_of_shift_mul_const one_ne_zero q') (s + z)
  rw [show 1 - (s + z) - -z = 1 - s by ring] at this
  obtain ⟨k, hk⟩ := Nat.even_mul_pred_self n
  rw [sgn_tw g', mul_pow, ← pow_mul, hk, pow_add, ← mul_pow, neg_sq]; simpa using this
theorem le_tw (g : ρ.Good) (g' : ρ'.Good) (L : HasPairLAndEpsilonFactors ρ ρ' ψ P Pd ε) :
    HasPairLAndEpsilonFactors (twC ρ (dC _ χ)) (twC ρ' (dC _ χ')) ψ (Ld.sh x.v z P) (Ld.sh x.v (-z) Pd) fun s => ε (s + z) := by
  rcases L with ⟨l, L⟩ | ⟨l, L⟩ | ⟨rfl, L⟩
  · exact .inl ⟨l, lt_tw H l g' L⟩
  · exact .inr (.inl ⟨l, lt_tw ((mul_comm χ' χ).trans H) l g L⟩)
  · exact .inr (.inr ⟨rfl, eq_tw H g' L⟩)
theorem IsClassRankinSelbergData.tw (k : Continuous χ) (k' : Continuous χ') : IsClassRankinSelbergData ψ a b P Pd ε →
    IsClassRankinSelbergData ψ (BaseChangeAndInduction.tw χ a) (BaseChangeAndInduction.tw χ' b) (Ld.sh x.v z P) (Ld.sh x.v (-z) Pd) fun s => ε (s + z) := by
  rintro ⟨n, m, ρ, ρ', i, i', rfl, rfl, L⟩
  refine ⟨n, m, _, _, irreducibleGeneric_of_generic_class ?_ ?_, irreducibleGeneric_of_generic_class ?_ ?_, (tw_cl _ _).symm, (tw_cl _ _).symm, le_tw H i.2.1 i'.2.1 L⟩ <;> rw [← tw_cl]
  exacts [(rank_class_twist k _).symm ▸ (generic_class_of_irreducibleGeneric i).1, (generic_class_of_irreducibleGeneric i).2.tw k, (rank_class_twist k' _).symm ▸ (generic_class_of_irreducibleGeneric i').1, (generic_class_of_irreducibleGeneric i').2.tw k']
end G
open G
variable (G : GoodPsi x ψ)
include G
theorem gam_tw {z} (H : χ * χ' = nu x z) (c : Continuous χ) (c' : Continuous χ') (h : 0 < dm a) (h' : 0 < dm b) (k : IsGenericClass ψ a)
    (k' : IsGenericClass ψ b) : gam (tw χ a) (tw χ' b) ψ = fun s => gam a b ψ (s + z) := by
  obtain ⟨_, _, _, d⟩ := exists_classRankinSelbergData G h h' k k'
  rw [(d.tw H c c').gam G, d.gam G]
  funext s; simp only [Ld.evalQPowNeg_shift]; congr 2; ring
theorem gam_tw_move (c : Continuous χ) (h : 0 < dm a) (h' : 0 < dm b) (k : IsGenericClass ψ a) (k' : IsGenericClass ψ b) :
    gam (tw χ a) b ψ = gam a (tw χ b) ψ := by
  simpa [tw_inv] using gam_tw G (χ' := χ⁻¹) (z := 0) ((mul_inv_cancel χ).trans nu_zero.symm) c c.inv h ((rank_class_twist c b).symm ▸ h') k (k'.tw c)
theorem gam_nu (z) (h : 0 < dm a) (h' : 0 < dm b) (k : IsGenericClass ψ a) (k' : IsGenericClass ψ b) :
    gam (tw (nu x z) a) b ψ = fun s => gam a b ψ (s + z) := by
  simpa [tw_one] using gam_tw G (χ' := 1) (mul_one (nu x z)) (nu_cont z) continuous_const h h' k k'
theorem multisetGamma_map_twist_comm (c : Continuous χ) (h : AllCuspidal S) (h' : AllCuspidal T) : multisetGammaFactor (S.map (tw χ)) T ψ = multisetGammaFactor S (T.map (tw χ)) ψ :=
  funext fun s => by
  simp only [multisetGammaFactor, Multiset.map_map, Function.comp]
  exact congrArg _ (Multiset.map_congr rfl fun a m => congrArg _ (Multiset.map_congr rfl fun b m' => by
    rw [gam_tw_move G c (h a m).pos (h' b m').pos ((h a m).gp G) ((h' b m').gp G)]))
theorem multisetGamma_twist_absValuePow (z) (h : AllCuspidal S) (h' : AllCuspidal T) : multisetGammaFactor (S.map (tw (nu x z))) T ψ = fun s => multisetGammaFactor S T ψ (s + z) :=
  funext fun s => by
  simp only [multisetGammaFactor, Multiset.map_map, Function.comp]
  exact congrArg _ (Multiset.map_congr rfl fun a m => congrArg _ (Multiset.map_congr rfl fun b m' => by
    rw [gam_nu G z (h a m).pos (h' b m').pos ((h a m).gp G) ((h' b m').gp G)]))
omit G
theorem gamOps : GamOps := fun x ψ a b G h h' k k' =>
  ⟨gam_comm G h h' k k' ▸ .rfl, fun χ c => gam_tw_move G c h h' k k' ▸ .rfl, fun z => gam_nu G z h h' k k' ▸ .rfl,
    isMeromorphicNowhereLocallyZero_gamma G h h' k k'⟩
end BaseChangeAndInduction
end
end
section
open NumberField Filter Matrix
open scoped Classical Topology
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace BaseChangeAndInduction
open AutomorphicRepresentationsGL WeilDeligneTheory
open AutomorphicComparison (Rp GLv)
open LocalHarmonicAnalysis.LinkedSegments (Cl cl supp Cu dm IsGenericClass cl_eq cl_out dm_class_eq_card iso_of_class_eq₂ good_cl Dat ClassEmbedsInProduct ClassSubquotientOfProduct IsQuotientOfProduct₂ generic_iff_isGenericClass)
open LocalHarmonicAnalysis.ClassTwistDual (mirrorClass mirrorClass_cl mirrorClass_mirrorClass ind_cl class_eq_of_iso cl_rx' IsDualClass₂)
open LocalCoefficients (chr)
open AutomorphicRepresentationsGL.ZelevinskyClassification (tr sy iso_charTwist_of_iso reidx_charTwist_iso iso_of good_charTwist supercuspidal_charTwist)
open AutomorphicRepresentationsGL.Red (du th)
variable {x : Pt} {n m : ℕ} {ι ι' : Type} [Fintype ι] [DecidableEq ι] [Fintype ι'] [DecidableEq ι']
  {a b c : Cl x} {χ χ' : Chr x} {S T U : Multiset (Cl x)} {ψ : AddChar x.K Circle} {L : List (Cl x)}
open Polynomial
open LocalHarmonicAnalysis LocalHarmonicAnalysis.WhittakerTypeLFactors
open LocalHarmonicAnalysis.MirabolicRankinSelberg (La Xs lR)
variable {P Pd P' Pd' : ℂ[X]} {ε ε' : ℂ → ℂ}
open LocalHarmonicAnalysis.MirabolicRankinSelberg (GG)
namespace G
variable {ρ : Rp (GLv (Fin n) x.v)} {ρ' : Rp (GLv (Fin m) x.v)}
def IsRankinSelbergLPolynomial (ψ : AddChar x.K Circle) (a b : Cl x) (P : ℂ[X]) : Prop :=
  ∃ (n m : ℕ) (ρ : Rp (GLv (Fin n) x.v)) (ρ' : Rp (GLv (Fin m) x.v)), RankinSelbergGammaFactors.IsIrreducibleGeneric ψ ρ ∧ RankinSelbergGammaFactors.IsIrreducibleGeneric ψ ρ' ∧ cl ρ = a ∧ cl ρ' = b ∧ LL ρ ρ' ψ P
theorem cl_th (ρ : Rp (GLv (Fin n) x.v)) : cl (th ρ) = mirrorClass (cl ρ) := (cl_rx' _ _).trans (mirrorClass_cl ρ).symm
theorem irreducibleGeneric_dual (i : RankinSelbergGammaFactors.IsIrreducibleGeneric ψ ρ) : RankinSelbergGammaFactors.IsIrreducibleGeneric ψ (th ρ) :=
  ⟨i.1, Lc.good_reidx _ (Red.good_dual₂ i.2.1), inv_inv ψ ▸ Ld.gen_inv' (Ld.gen_th i.2.2)⟩
theorem meromorphicOrderAt_evalQPow (h : P.Separable) (h0 : P.eval 0 = 1) (s) :
    meromorphicOrderAt (evq x.v P) s = ((if evq x.v P s = 0 then 1 else 0 : ℕ) : ℤ) := by
  have an := (differentiable_evalQPow (x := x) P).analyticAt s
  rw [an.meromorphicOrderAt_eq]
  split_ifs with z
  · rw [an.analyticOrderAt_eq_one_of_zero_deriv_ne_zero z]; · rfl
    have d : HasDerivAt (evq x.v P) _ s := (P.hasDerivAt _).comp s ((hasDerivAt_neg s).const_cpow (.inl Ld.q0))
    rw [d.deriv]
    refine mul_ne_zero (h.aeval_derivative_ne_zero (x := Xs x.v s) z) (mul_ne_zero (mul_ne_zero (MirabolicRankinSelberg.residueCardNegPow_ne_zero s) ?_) (by simp))
    rw [← Complex.ofReal_log (SymplecticTransfer.residueCard_pos₃ x.v).le]; exact_mod_cast (Real.log_pos (SymplecticTransfer.one_lt_residueCard₇ x.v)).ne'
  · rw [an.analyticOrderAt_eq_zero.2 z]; rfl
theorem strip (h0 : P.eval 0 = 1) : ∃ B : ℝ, ∀ s, evq x.v P s = 0 → |s.re| ≤ B := by
  obtain ⟨B, hB⟩ := ((P.roots.finite_toSet).image fun z => |Real.logb (SymplecticTransfer.qv x.v) ‖z‖|).bddAbove
  refine ⟨B, fun s hs => le_of_eq_of_le ?_ (hB ⟨_, (mem_roots (by rintro rfl; simp at h0)).2 hs, rfl⟩)⟩
  simp only [Complex.norm_cpow_eq_rpow_re_of_pos (SymplecticTransfer.residueCard_pos₃ x.v)]
  rw [Real.logb_rpow (SymplecticTransfer.residueCard_pos₃ x.v) (SymplecticTransfer.one_lt_residueCard₇ x.v).ne']; simp
theorem one_of (h0 : P.eval 0 = 1) (h : ∀ s, evq x.v P s ≠ 0) : P = 1 := by
  by_cases d : P.degree = 0
  · rw [eq_C_of_degree_eq_zero d] at h0 ⊢; rw [eval_C] at h0; rw [h0, C_1]
  obtain ⟨z, hz⟩ := IsAlgClosed.exists_root P d
  obtain ⟨s, rfl⟩ := X_surj (v := x.v) (z := z) (by rintro rfl; simp [hz.eq_zero] at h0)
  exact (h s hz).elim
theorem cond_bd (h : 0 < dm a) (h' : 0 < dm b) : ∃ N, ∀ μ : Chr x, Continuous μ → N ≤ cond x μ → ∀ s, tw (nu x s) (tw μ a) ≠ b := by
  let _ : NontriviallyNormedField x.K := Valued.toNontriviallyNormedField _ _
  have : CharZero x.K := algebraRat.charZero _
  have e := (hasStrictDerivAt_pow (dm a) (1 : x.K)).map_nhds_eq (by simpa using h.ne')
  rw [one_pow] at e
  have V : {y : x.Kˣ | cc a y = 1 ∧ cc b y = 1 ∧ Valued.v (y : x.K) = 1} ∈ 𝓝 1 := by
    obtain ⟨i, hi⟩ := F.exists_principalUnits_le_ker _ (cc_cont h)
    obtain ⟨j, hj⟩ := F.exists_principalUnits_le_ker _ (cc_cont h')
    filter_upwards [(F.isOpen_principalUnits₃ x.v i).mem_nhds (one_mem _), (F.isOpen_principalUnits₃ x.v j).mem_nhds (one_mem _)] with y p q
    exact ⟨hi y p, hj y q, p.1⟩
  have V2 := image_mem_map (m := fun y : x.K => y ^ dm a) (Units.isOpenEmbedding_val.isOpenMap.image_mem_nhds V)
  rw [Units.val_one, e] at V2
  obtain ⟨k, hk⟩ := F.exists_principalUnits_subset (Units.continuous_val.continuousAt.preimage_mem_nhds (x := 1) V2)
  refine ⟨k.natAbs + 1, fun μ c l s eq => absurd (ClassFieldsTheory.H.cond_le (χ := μ) (m := k.natAbs) fun u p q => ?_) (by omega)⟩
  obtain ⟨_, ⟨y, ⟨y1, y2, y3⟩, rfl⟩, hy⟩ := hk (show u ∈ F.PrincipalUnits₅ x.v k from ⟨p, q.trans (WithZero.exp_le_exp.2 (by omega))⟩)
  obtain rfl : u = y ^ dm a := Units.ext (by simpa using hy.symm)
  have := congrArg (fun a => cc a y) eq
  simp only [tw_tw, cc_tw (χ := nu x s * μ) ((nu_cont s).mul c) h] at this
  simpa [y1, y2, E.normQuasicharacter_eq_one_of_valued_eq_one s y3] using this
variable (G : GoodPsi x ψ)
include G
theorem IsClassRankinSelbergData.ld : IsClassRankinSelbergData ψ a b P Pd ε → IsRankinSelbergLPolynomial ψ a b P ∧ IsRankinSelbergLPolynomial ψ (mirrorClass a) (mirrorClass b) Pd := by
  rintro ⟨n, m, ρ, ρ', i, i', rfl, rfl, L⟩
  have l := lPolynomial_of_lEpsilonFactors G.1 G.2 i.2.1.1 i'.2.1.1 L
  exact ⟨⟨_, _, _, _, i, i', rfl, rfl, l.1⟩, _, _, _, _, irreducibleGeneric_dual i, irreducibleGeneric_dual i', cl_th _, cl_th _, l.2⟩
theorem cuspidal_of_class_cuspidal (i : RankinSelbergGammaFactors.IsIrreducibleGeneric ψ ρ) (h : Cu (cl ρ)) : WhittakerTypeLFactors.Cu ρ ψ := WhittakerTypeLFactors.isGenericCuspidal_of_supercuspidal G ⟨i.1, i.2.1, h.sc⟩
theorem IsRankinSelbergLPolynomial.cusp (h : Cu a) (h' : Cu b) : IsRankinSelbergLPolynomial ψ a b P → P.Separable ∧ ∀ s, evq x.v P s = 0 ↔ tw (nu x s) a = mirrorClass b := by
  rintro ⟨n, m, ρ, ρ', i, i', rfl, rfl, L⟩
  have u := cuspidal_of_class_cuspidal G i h
  have u' := cuspidal_of_class_cuspidal G i' h'
  have sp := cusp_sep G.1 G.2 u u' L
  refine ⟨sp.1, fun s => ?_⟩
  by_cases k : n = m
  swap
  · refine iff_of_false (by simp [sp.2 k, evq]) fun e => k ?_
    simpa [rank_class_twist (nu_cont s), rank_classDual, dm_class_eq_card i.2.1, dm_class_eq_card i'.2.1] using congrArg dm e
  subst k
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero i.1.ne'
  obtain ⟨a, a0, hR⟩ := cusp_R u u'
  obtain ⟨Λ, S⟩ := wt G i
  obtain ⟨Λ', S'⟩ := wt G i'
  obtain ⟨P, Pd, ε, E⟩ := le_eq S S'.flip
  obtain ⟨l, ld⟩ := lPolynomial_of_lEpsilonFactors G.1 G.2 S.s S'.s (.inr (.inr ⟨rfl, E⟩))
  obtain rfl := L.uniq l
  have hR' := fun j p (q : j ≤ k + 1) => hR j p (by simpa using q)
  have r1 := QQ_of_forall_eq_one (v := x.v) (R := fun j => if j = k.succ ∧ j = k.succ then X - C a else 1) k fun j _ l => if_neg (by omega)
  have gt := Lc.good_tw i.2.1 s
  have d : IsDualClass₂ (cl ρ') (mirrorClass (cl ρ')) := LocalHarmonicAnalysis.ClassTwistDual.Cu.du h'
  have nn : ∀ g : GG (k + 1) x.v, (‖g.val.det‖ : ℂ) ^ s * SymplecticTransfer.E2.nd (0 - s) g = 1 := fun g => by
    rw [SymplecticTransfer.E2.nd, ← Complex.cpow_add _ _ (Lc.norm_det_ne_zero g)]; simp
  rw [tw_nu]
  constructor
  · intro p
    obtain ⟨c, hc⟩ := SymplecticTransfer.exists_conductor ψ S.c S.c1
    obtain ⟨e, e', η, EE, q, n0, fe⟩ := le_ev S S'.flip hc E
    obtain ⟨x0, t, U, t0, t1, -, U2⟩ := core_eq2 S S'.flip hR'
    have z : e x0 s = 0 := by rw [ev_const (EE.q _) t1, show P.eval (Xs x.v s) = 0 from p, mul_zero]
    obtain ⟨B, a1, b⟩ := pairing (EE.sat S S'.flip s) fun y w => by
      simpa [-and_self, r1] using U2 y w ℂ _ _ (τs_unr _) (EE.sat S S'.flip s) z
    obtain ⟨x', hx⟩ := EE.ne s
    refine (LocalHarmonicAnalysis.ClassTwistDual.isDualClass_of_isDual gt i'.2.1 ⟨B, fun e => hx (by simp [a1, e]), fun g y y' => ?_⟩).symm.uniq d
    show B ((‖g.val.det‖ : ℂ) ^ s • ρ.π g y) _ = _
    rw [map_smul, LinearMap.smul_apply, b, smul_eq_mul, ← mul_assoc, nn, one_mul]; rfl
  · intro e
    obtain ⟨B, B0, b⟩ : ∃ B : ρ.Y →ₗ[ℂ] ρ'.Y →ₗ[ℂ] ℂ, B ≠ 0 ∧
      ∀ g y y', B ((‖g.val.det‖ : ℂ) ^ s • ρ.π g y) (ρ'.π g y') = B y y' := (e ▸ d).symm.any gt i'.2.1
    obtain ⟨y, y', hy⟩ : ∃ y y', B y y' ≠ 0 := by
      by_contra! z; exact B0 (LinearMap.ext₂ z)
    have := pair_pole S S'.flip E hR' r1 (if_pos ⟨rfl, rfl⟩) (s := s) (B := B) (fun g y y' => by
      rw [← b g y y', map_smul, LinearMap.smul_apply, smul_eq_mul, ← mul_assoc, mul_comm (SymplecticTransfer.E2.nd _ _), nn, one_mul]) hy
    simpa [evq, Xs] using cusp_root G.1 G.2 u.th u'.th ld ((LL_congr_of_Wh_eq (th_th _) (th_th _)).2 l) _ this
theorem isRankinSelbergLPolynomial_class {ρ : Rp (GLv ι x.v)} {ρ' : Rp (GLv ι' x.v)} (i : RankinSelbergGammaFactors.IsIrreducibleGeneric ψ (reindexToFin ρ)) (i' : RankinSelbergGammaFactors.IsIrreducibleGeneric ψ (reindexToFin ρ')) (h : IsReindexedLPolynomial ρ ρ' ψ P) :
    IsRankinSelbergLPolynomial ψ (cl ρ) (cl ρ') P := ⟨_, _, _, _, i, i', cl_rx' _ _, cl_rx' _ _, h⟩
omit G in
theorem exists_tempered_exponents_of_cuspidal {β : SymplecticTransfer.Blocks n} {π : ∀ i, Rp (GLv (β.B i) x.v)} (u : ∀ i, WhittakerTypeLFactors.Cu (reindexToFin (π i)) ψ) :
    ∃ t : Fin β.r → ℝ, ∀ i, SatisfiesTemperedBound (π i) (t i) := by
  refine Classical.skolem (p := fun i t => SatisfiesTemperedBound (π i) t) |>.1 fun i => ?_
  obtain ⟨e, h⟩ := BernsteinZelevinskyTheory.exists_isCentralExponent (u i).2.1
  refine ⟨e / Fintype.card (β.B i), SatisfiesTemperedBound.satisfiesTemperedBound_of_reindex _ (of_hc zero_le_one (SquareIntegrableExponents.hc_cusp (u i).1 (u i).2.2.1 (u i).2.1 ?_ 1))⟩
  rw [mul_div_cancel₀ _ (LocalHarmonicAnalysis.LinkedSegments.card_ne β i)]; exact LocalHarmonicAnalysis.ClassTwistDual.centralExponent_iff.2 h
theorem IsRankinSelbergLPolynomial.root {s} : IsRankinSelbergLPolynomial ψ a b P → evq x.v P s = 0 → FF (supp a) (supp b) s ≠ 0 := by
  rintro ⟨n, m, ρ, ρ', i, i', rfl, rfl, L⟩ z
  obtain ⟨M, c, q⟩ := LocalHarmonicAnalysis.LinkedSegments.cs (generic_class_of_irreducibleGeneric i).1
  obtain ⟨M', c', q'⟩ := LocalHarmonicAnalysis.LinkedSegments.cs (generic_class_of_irreducibleGeneric i').1
  rw [q.sq.supp_eq_of_subquotient_supercuspidal c, q'.sq.supp_eq_of_subquotient_supercuspidal c']
  obtain ⟨β, π, d⟩ := LocalHarmonicAnalysis.LinkedSegments.exists_dat (n := n) q.dim.2 (by simpa [dm_class_eq_card i.2.1] using q.dim.1.symm)
  obtain ⟨β', π', d'⟩ := LocalHarmonicAnalysis.LinkedSegments.exists_dat (n := m) q'.dim.2 (by simpa [dm_class_eq_card i'.2.1] using q'.dim.1.symm)
  have s1 := sub_sq G (q.sq.any i.2.1 d)
  have s2 := sub_sq G (q'.sq.any i'.2.1 d')
  have gb := blocks_generic_of_classes_generic G d fun a m => (c a m).gp G
  have gb' := blocks_generic_of_classes_generic G d' fun a m => (c' a m).gp G
  have ig : ∀ j, RankinSelbergGammaFactors.IsIrreducibleGeneric ψ (reindexToFin (π j)) := fun j => ⟨card_B j, Lc.good_reidx _ (gb j).1, (gb j).2⟩
  have ig' : ∀ j, RankinSelbergGammaFactors.IsIrreducibleGeneric ψ (reindexToFin (π' j)) := fun j => ⟨card_B j, Lc.good_reidx _ (gb' j).1, (gb' j).2⟩
  obtain ⟨t, T⟩ := exists_tempered_exponents_of_cuspidal fun j => cuspidal_of_class_cuspidal G (ig j) (by unfold reindexToFin; rw [cl_rx']; exact c _ (d.mem j))
  obtain ⟨t', T'⟩ := exists_tempered_exponents_of_cuspidal fun j => cuspidal_of_class_cuspidal G (ig' j) (by unfold reindexToFin; rw [cl_rx']; exact c' _ (d'.mem j))
  choose Q Qd l ld using exists_isReindexedLPolynomial_and_dual G gb gb'
  obtain ⟨P1, _, _, L1⟩ := exists_LE i.1 i'.1 (gb.wt G) (gb'.wt G)
  have L1 := (lPolynomial_of_lEpsilonFactors G.1 G.2 Red.smooth_induced_rep Red.smooth_induced_rep L1).1
  obtain ⟨R, hR⟩ := (lGenerator_dvd_of_subset L L1 (FK_subset_of_Wh_subset s1.1 s2.2)).trans (ub j31 G i.1 i'.1 gb gb' T T' l ld L1)
  have := congrArg (eval (Xs x.v s)) hR
  rw [eval_mul, show P.eval (Xs x.v s) = 0 from z, zero_mul] at this
  simp only [eval_prod, Finset.prod_eq_zero_iff] at this
  obtain ⟨j, -, j', -, e⟩ := this
  exact fun f => twistDualCount_eq_zero_iff.1 f _ (d.mem j) _ (d'.mem j')
    ((((isRankinSelbergLPolynomial_class G (ig j) (ig' j') (l j j')).cusp G (c _ (d.mem j)) (c' _ (d'.mem j'))).2 s).1 e)
theorem cusp_pair (h : Cu a) (h' : Cu b) : ∃ P Pd ε, IsClassRankinSelbergData ψ a b P Pd ε ∧ P.Separable ∧ Pd.Separable ∧
    (∀ s, FF {a} {b} s = if evq x.v P s = 0 then 1 else 0) ∧ ∀ s, FF {a} {b} (-s) = if evq x.v Pd s = 0 then 1 else 0 := by
  obtain ⟨P, Pd, ε, d⟩ := exists_classRankinSelbergData G h.pos h'.pos (h.gp G) (h'.gp G)
  have l := (d.ld G).1.cusp G h h'
  have l' := (d.ld G).2.cusp G h.dualClass_supercuspidal h'.dualClass_supercuspidal
  refine ⟨P, Pd, ε, d, l.1, l'.1, fun s => by simp only [twistDualCount_singleton, l.2], fun s => ?_⟩
  rw [← twistDualCount_map_classDual, Multiset.map_singleton, Multiset.map_singleton, twistDualCount_singleton]; simp only [l'.2]
def GammaOrderProperties (ψ : AddChar x.K Circle) (S T : Multiset (Cl x)) : Prop :=
  (∀ s, meromorphicOrderAt (multisetGammaFactor S T ψ) s = ((FF S T s : ℤ) - (FF S T (s - 1) : ℤ) : ℤ)) ∧
  (∃ B : ℝ, ∀ s, FF S T s ≠ 0 → |s.re| ≤ B) ∧ ((∀ s, FF S T s = 0) → Ja.Mono x.v (multisetGammaFactor S T ψ)) ∧
  ∃ N, ∀ μ : Chr x, Continuous μ → N ≤ cond x μ → ∀ s, FF (S.map (tw μ)) T s = 0
theorem gammaOrderProperties_singleton (h : Cu a) (h' : Cu b) : GammaOrderProperties ψ {a} {b} := by
  obtain ⟨P, Pd, ε, d, s1, s2, f1, f2⟩ := cusp_pair G h h'
  have m := meromorphic_of_mono (d.mono G)
  rw [GammaOrderProperties, multisetGamma_singleton, d.gam G]
  refine ⟨fun s => ?_, (strip d.one.1).imp fun B hB s e => hB s (by simpa [f1] using e), fun z => ?_, ?_⟩
  · have := meromorphicOrderAt_div ((m.mul (isMeromorphicNowhereLocallyZero_evalQPow (x := x) d.one.1)).at s) (((isMeromorphicNowhereLocallyZero_evalQPow (x := x) d.one.2).refl 1).at s)
    refine this.trans ?_
    rw [m.order_mul (isMeromorphicNowhereLocallyZero_evalQPow d.one.1), order_refl, meromorphicOrderAt_evalQPow s1 d.one.1, meromorphicOrderAt_evalQPow s2 d.one.2, ← f1, ← f2, neg_sub,
      ((mono_diff (d.mono G)).analyticAt s).meromorphicOrderAt_eq,
      ((mono_diff (d.mono G)).analyticAt s).analyticOrderAt_eq_zero.2 ((d.mono G).ne s)]
    simp
  · obtain rfl := one_of d.one.1 fun s => by simpa [f1] using z s
    obtain rfl := one_of d.one.2 fun s => by simpa [f2] using z (-s)
    simpa [evq] using d.mono G
  · exact (cond_bd h.pos h'.dualClass_supercuspidal.pos).imp fun N hN μ c l s => by simp [twistDualCount_singleton, hN μ c l s]
omit G in
theorem gammaOrderProperties_zero (h : S = 0 ∨ T = 0) : GammaOrderProperties ψ S T := by
  rcases h with rfl | rfl <;> simp [GammaOrderProperties, meromorphicOrderAt_const, mono_const]
omit G in
theorem gammaOrderProperties_add {S' T' U V : Multiset (Cl x)} (m : IsMeromorphicNowhereLocallyZero (multisetGammaFactor S T ψ)) (m' : IsMeromorphicNowhereLocallyZero (multisetGammaFactor S' T' ψ)) (d : GammaOrderProperties ψ S T) (d' : GammaOrderProperties ψ S' T')
    (e : multisetGammaFactor U V ψ = fun s => multisetGammaFactor S T ψ s * multisetGammaFactor S' T' ψ s)
    (f : ∀ (g : Cl x → Cl x) s, FF (U.map g) V s = FF (S.map g) T s + FF (S'.map g) T' s) : GammaOrderProperties ψ U V := by
  have f0 : ∀ s, FF U V s = FF S T s + FF S' T' s := by simpa using f id
  obtain ⟨a, ⟨B, b⟩, c, N, n⟩ := d
  obtain ⟨a', ⟨B', b'⟩, c', N', n'⟩ := d'
  refine ⟨fun s => ?_, ⟨max B B', fun s h => ?_⟩, fun z => ?_, max N N', fun μ k l s => ?_⟩
  · rw [e, m.order_mul m', a, a', f0, f0, ← WithTop.coe_add]; congr 1; push_cast; ring
  · rw [f0] at h; rw [le_max_iff]
    exact (by omega : FF S T s ≠ 0 ∨ FF S' T' s ≠ 0).imp (b s) (b' s)
  · simp only [f0, Nat.add_eq_zero_iff] at z
    rw [e]; exact mono_mul (c fun s => (z s).1) (c' fun s => (z s).2)
  · rw [f, n μ k (le_of_max_le_left l), n' μ k (le_of_max_le_right l)]
theorem gammaOrderProperties_of_allCuspidal (h : AllCuspidal S) (h' : AllCuspidal T) : GammaOrderProperties ψ S T := by
  have c1 : ∀ {a : Cl x}, Cu a → AllCuspidal {a} := fun h b m => Multiset.mem_singleton.1 m ▸ h
  induction S using Multiset.induction_on with
  | empty => exact gammaOrderProperties_zero (.inl rfl)
  | cons a S ih =>
    have ha := h a (by simp)
    have hS : AllCuspidal S := fun b m => h b (by simp [m])
    refine gammaOrderProperties_add (meromorphic_gamM_of_cuspidal G (c1 ha) h') (meromorphic_gamM_of_cuspidal G hS h') ?_ (ih hS) multisetGamma_cons_left fun g s => by
      rw [← Multiset.singleton_add, Multiset.map_add, twistDualCount_add_left]
    clear ih
    induction T using Multiset.induction_on with
    | empty => exact gammaOrderProperties_zero (.inr rfl)
    | cons b T ih =>
      have hb := h' b (by simp)
      have hT : AllCuspidal T := fun b m => h' b (by simp [m])
      exact gammaOrderProperties_add (meromorphic_gamM_of_cuspidal G (c1 ha) (c1 hb)) (meromorphic_gamM_of_cuspidal G (c1 ha) hT) (gammaOrderProperties_singleton G ha hb) (ih hT) multisetGamma_cons_right fun g s => by
        rw [← Multiset.singleton_add, twistDualCount_add_right]
end G
open G
theorem divLoc : DivLoc := fun x ψ S T G h h' =>
  let ⟨a, b, c, d⟩ := gammaOrderProperties_of_allCuspidal G h h'
  ⟨a, b, fun z => let ⟨c, f, c0, e⟩ := c z; ⟨f, c, c0, .of_eq e⟩, d⟩
theorem lDiv : LFactorDividesSupportProduct := fun x n m ρ ρ' ψ P Pd ε n0 m0 G g g' w w' L s => by
  have d : IsClassRankinSelbergData ψ (cl ρ) (cl ρ') P Pd ε := ⟨_, _, _, _, ⟨n0, g, w⟩, ⟨m0, g', w'⟩, rfl, rfl, L⟩
  refine ⟨(d.ld G).1.root G, fun z => ?_⟩
  have := (d.ld G).2.root G z
  rwa [support_classDual d.pos.1.1, support_classDual d.pos.2.1, twistDualCount_map_classDual, neg_sub] at this
end BaseChangeAndInduction
end
end
