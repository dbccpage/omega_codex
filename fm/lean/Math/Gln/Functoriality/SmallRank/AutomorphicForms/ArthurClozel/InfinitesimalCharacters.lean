import Gln.Functoriality.SmallRank.AutomorphicForms.ArthurClozel.InducedModules
import Gln.Functoriality.SmallRank.AutomorphicForms.LocalBaseChange.Statement
import Gln.Functoriality.SmallRank.AutomorphicForms.LocalBaseChange.UnitaryInduction
import Gln.Functoriality.SmallRank.RealGroups.LanglandsClassification.Twisting
open NumberField Matrix Filter
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSimpArgs false
noncomputable section
namespace AutomorphicRepresentationsGL.ArchimedeanBaseChange
open CharactersWithLocalConditions AutomorphyLiftingStatement BadulescuRenardClassification Loc ShintaniLocalBaseChange
variable {n : ℕ}
def WW (β : SymplecticTransfer.Blocks n) (φ : Fin β.r → SymmetricPowerDeduction.RI × ℝ) (e : Fin β.r → Bool) (a : Fin n) : ℤ × ℂ :=
  match φ (β.blk a) with
  | (.inl c, x) => (0, x + c.2 * Complex.I)
  | (.inr c, x) => (if (∃ b, a < b ∧ β.blk b = β.blk a) ↔ e (β.blk a) = true then ((c.1 : ℕ) : ℤ)
      else -((c.1 : ℕ) : ℤ), x + c.2 * Complex.I)
theorem liftCh_eq_liftedCharacterExponents (β : SymplecticTransfer.Blocks n) (φ e) : liftedInducingCharacter β φ e = fun a => chC (WW β φ e a).1 (WW β φ e a).2 := by
  funext a; simp only [liftedInducingCharacter, WW]; rcases φ (β.blk a) with ⟨c | c, x⟩ <;> rfl
theorem sg (I : Type) [Fintype I] {Λ : Type} (f : I → Λ) : Finset.univ.val.map f = ∑ i, {f i} :=
  (Multiset.bind_singleton _ _).symm
theorem map_WW_eq_resRC {β : SymplecticTransfer.Blocks n} {a : Fin β.r → SymmetricPowerDeduction.RI × ℝ} (e) (a0 : ∀ i, Fintype.card (β.B i) = (a i).1.dim) :
    Finset.univ.val.map (WW β a e) = restrictRealParameterToComplex (Finset.univ.val.map a) := by
  rw [sg, sg, res_sum, ← Fintype.sum_fiberwise β.blk]
  refine Finset.sum_congr rfl fun i _ => ?_
  have := a0 i
  rcases q : a i with ⟨c | c, y⟩ <;> rw [q] at this
  · rw [Finset.sum_congr rfl (g := fun _ => {(0, y + c.2 * Complex.I)}) fun x _ => by simp only [WW, x.2, q],
      Finset.sum_const, Finset.card_univ, this]; simp [SymmetricPowerDeduction.RI.dim, restrictRealParameterToComplex]
  · obtain ⟨x, y, h1, h2⟩ := two this
    rw [Fintype.sum_eq_add x y (fun z => h1.ne (congrArg _ z)) fun z hz => absurd (h2 z) (not_or.2 hz)]
    have hx : ∃ b, x.1 < b ∧ β.blk b = i := ⟨y, h1, y.2⟩
    have hy : ¬ ∃ b, y.1 < b ∧ β.blk b = i := by
      rintro ⟨b, b1, b2⟩
      rcases h2 ⟨b, b2⟩ with rfl | rfl
      exacts [lt_asymm h1 b1, lt_irrefl _ b1]
    simp only [WW, x.2, y.2, q, hx, hy, restrictRealParameterToComplex, Multiset.singleton_bind]
    cases e i
    · simpa using Multiset.pair_comm _ _
    · simp
theorem inf_std {β : SymplecticTransfer.Blocks n} {a : Fin β.r → SymmetricPowerDeduction.RI × ℝ} (ε) (a0 : ∀ i, Fintype.card (β.B i) = (a i).1.dim) :
    Inf tR (realStandardModule β a ε) (pz (restrictRealParameterToComplex (Finset.univ.val.map a))) := by
  rw [← map_WW_eq_resRC (fun _ => true) a0, pz, Multiset.map_map]
  have := inf_R (fun i => (LocalHarmonicAnalysis.Lr.G.InducingCharacterData β a ε i).1) fun i => (LocalHarmonicAnalysis.Lr.G.InducingCharacterData β a ε i).2
  simp only [← LocalHarmonicAnalysis.Lr.G.realInducingCharacter_eq_realCharacter] at this
  have := this.mono (V := realStandardModule β a ε) (Submodule.span_le.2 fun _ h => h.1)
  rw [show ((fun a : ℤ × ℂ => a.2 + (a.1 : ℂ) / 2) ∘ WW β a fun _ => true) = fun i => (LocalHarmonicAnalysis.Lr.G.InducingCharacterData β a ε i).2 from ?_]
  · exact this
  funext i; simp only [WW, LocalHarmonicAnalysis.Lr.G.InducingCharacterData, Function.comp]
  rcases a (β.blk i) with ⟨c | c, x⟩
  · simp
  · dsimp only; split_ifs <;> simp_all <;> ring
theorem inf_parR {M : Submodule ℂ (GL (Fin n) ℝ → ℂ)} (i : IsIrreducibleAdmissibleLieKModule M) {φ} (h : HasRealParameter (MonoidHom.id _) M φ) :
    Inf tR M (pz (restrictRealParameterToComplex φ)) := by
  obtain ⟨β, a, ε, p, -, rfl, m⟩ := h
  exact (inf_std ε p).maps (realStandardModule_eq_span β a ε ▸ isLieKModule_span_standard) i m
theorem infinitesimalCharacter_of_hasComplexParameter {M : Submodule ℂ (GL (Fin n) ℂ → ℂ)} (i : IsIrreducibleAdmissibleLieKModule M) {φ} (h : HasComplexParameter (MonoidHom.id _) M φ) :
    Inf tP M (pz φ) ∧ Inf tQ M (antiholomorphicExponents φ) := by
  obtain ⟨a, -, rfl, m⟩ := h
  rw [span_principalSeriesKFinite] at m
  exact ⟨(inf_C a).1.maps (span_principalSeriesKFinite (𝕜 := ℂ) _ ▸ isGK_span_prin) i m, (inf_C a).2.maps (span_principalSeriesKFinite (𝕜 := ℂ) _ ▸ isGK_span_prin) i m⟩
theorem holomorphicExponents_neg (φ) : pz (ng φ) = antiholomorphicExponents φ := by simp [pz, antiholomorphicExponents, sub_eq_add_neg, neg_div]
theorem antiholomorphicExponents_neg (φ) : antiholomorphicExponents (ng φ) = pz φ := by rw [← holomorphicExponents_neg, conjParameter_conjParameter]
theorem antiholomorphicExponents_restrict (φ) : antiholomorphicExponents (restrictRealParameterToComplex φ) = pz (restrictRealParameterToComplex φ) := by rw [← holomorphicExponents_neg, conjParameter_restrictRealToComplex]
theorem abs_re_lt_half_of_restrictReal {φ} (h : ∀ a ∈ φ, |a.2| < 1 / 2) : ∀ a ∈ restrictRealParameterToComplex φ, |a.2.re| < 1 / 2 := fun a ha => by
  obtain ⟨⟨c | c, x⟩, hb, ha⟩ := Multiset.mem_bind.1 ha
  · rw [Multiset.mem_singleton.1 ha]; simpa using h _ hb
  · simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at ha
    rcases ha with rfl | rfl <;> simpa using h _ hb
theorem iso_inf {𝕜 : Type} [RCLike 𝕜] {τ : ComplexifiedSimpleFactor 𝕜} {M X : Submodule ℂ (GL (Fin n) 𝕜 → ℂ)} (h : IsGKModuleIso M X) (g : IsGK M)
    (s : ∀ f ∈ X, SmoothG f) {U} (i : Inf τ X U) : Inf τ M U := let ⟨_, a, b⟩ := h; i.inj g s a b.injOn
variable {K : Type} [Field K] [NumberField K] (I : T.LocInf) (MS : BoundTowardsRamanujanArchimedean)
include I MS
theorem smR {π : Cusp K (Fin n)} (hn : 0 < n) (u : π.Unitary) (w) : ∀ a ∈ π.parR w, |a.2| < 1 / 2 := fun a ha =>
  ((MS K n π hn u).1 w _ ((((I K n π).1 w).1 _).2 rfl) a ha).trans_lt (sub_lt_self _ (by positivity))
theorem smC {π : Cusp K (Fin n)} (hn : 0 < n) (u : π.Unitary) (w) : ∀ a ∈ π.parC w, |a.2.re| < 1 / 2 := fun a ha =>
  ((MS K n π hn u).2 w _ ((((I K n π).2 w).1 _).2 rfl) a ha).trans_lt (sub_lt_self _ (by positivity))
theorem isobaric_real_exponent_lt_half (Q : IC K n) (w) : ∀ a ∈ ∑ i, (Q.c i).parR w, |a.2| < 1 / 2 := fun a ha =>
  let ⟨i, _, h⟩ := Multiset.mem_sum.1 ha; smR I MS (ne_o Q.o i).some.pos (Q.un i) w a h
theorem isobaric_complex_exponent_lt_half (Q : IC K n) (w) : ∀ a ∈ ∑ i, (Q.c i).parC w, |a.2.re| < 1 / 2 := fun a ha =>
  let ⟨i, _, h⟩ := Multiset.mem_sum.1 ha; smC I MS (ne_o Q.o i).some.pos (Q.un i) w a h
omit MS
theorem icR {Q : IC K n} {w X} (h : Q.IsRealPlaceComponent w X) : IsGK X ∧ Inf tR X (pz (restrictRealParameterToComplex (∑ i, (Q.c i).parR w))) := by
  obtain ⟨M, hM, rfl⟩ := h
  rw [res_sum, pz, ← Multiset.coe_mapAddMonoidHom, map_sum]
  exact ⟨isLieKModule_ind fun i => (hM i).1.1, inf_ind (fun i => (hM i).1.1) fun i =>
    inf_parR (hM i).1 ((LocalHarmonicAnalysis.Lr.parR_comp I (hM i) _).2 rfl)⟩
theorem icC {Q : IC K n} {w X} (h : Q.IsComplexPlaceComponent w X) : IsGK X ∧ Inf tP X (pz (∑ i, (Q.c i).parC w)) ∧
    Inf tQ X (antiholomorphicExponents (∑ i, (Q.c i).parC w)) := by
  obtain ⟨M, hM, rfl⟩ := h
  rw [pz, antiholomorphicExponents, ← Multiset.coe_mapAddMonoidHom, ← Multiset.coe_mapAddMonoidHom, map_sum, map_sum]
  have := fun i => infinitesimalCharacter_of_hasComplexParameter (hM i).1 ((LocalHarmonicAnalysis.Lr.parC_iff_eq_of_irrGK_maps I (hM i) _).2 rfl)
  exact ⟨isLieKModule_ind fun i => (hM i).1.1, inf_ind (fun i => (hM i).1.1) fun i => (this i).1,
    inf_ind (fun i => (hM i).1.1) fun i => (this i).2⟩
include MS
variable {K' : Type} [Field K'] [NumberField K'] {π : Cusp K (Fin n)} {Q : IC K' n} (hn : 0 < n) (u : π.Unitary)
include hn u
theorem rc {v w M X} (hM : Comp (jR v) π.1 M) (hX : Q.IsComplexPlaceComponent w X) (h : IsArchimedeanBaseChangeLift M X) :
    restrictRealParameterToComplex (π.parR v) = ∑ i, (Q.c i).parC w := by
  obtain ⟨β, a, e, a0, -, m, x⟩ := h
  obtain ⟨g, p, q⟩ := icC I hX
  rw [liftCh_eq_liftedCharacterExponents, span_principalSeriesKFinite] at x
  have ne : X ≠ ⊥ := by
    rintro rfl
    obtain ⟨T, -, t⟩ := x
    exact complex_principalSeries_ne_bot _ ((Submodule.eq_bot_iff _).2 fun f hf => by
      obtain ⟨y, hy, rfl⟩ := t.surjOn hf
      rw [show y = 0 from hy, map_zero])
  have s := fun f hf => (g f hf).1
  have e1 := (inf_parR hM.1 ((LocalHarmonicAnalysis.Lr.parR_comp I hM _).2 rfl)).uniq
    (iso_inf m hM.1.1 (fun f hf => ((realStandardModule_eq_span β a 0 ▸ isLieKModule_span_standard : IsGK _) f hf).1) (inf_std 0 a0)) (fun f hf => (hM.1.1 f hf).1) hM.1.2.1
  have e2 := p.uniq (iso_inf x g (fun _ h => h.1) (inf_C _).1) s ne
  have e3 := q.uniq (iso_inf x g (fun _ h => h.1) (inf_C _).2) s ne
  rw [map_WW_eq_resRC e a0] at e2 e3
  exact characters_eq_of_exponents_eq_of_abs_re_lt_half (abs_re_lt_half_of_restrictReal (smR I MS hn u v)) (isobaric_complex_exponent_lt_half I MS Q w) (e1.trans e2.symm) (by rw [e3, antiholomorphicExponents_restrict, antiholomorphicExponents_restrict, e1])
theorem rr {v w M X} (hM : Comp (jR v) π.1 M) (hX : Q.IsRealPlaceComponent w X) (h : IsGKModuleIso M X) :
    restrictRealParameterToComplex (π.parR v) = restrictRealParameterToComplex (∑ i, (Q.c i).parR w) := by
  obtain ⟨g, p⟩ := icR I hX
  have e1 := (inf_parR hM.1 ((LocalHarmonicAnalysis.Lr.parR_comp I hM _).2 rfl)).uniq
    (iso_inf h hM.1.1 (fun f hf => (g f hf).1) p) (fun f hf => (hM.1.1 f hf).1) hM.1.2.1
  exact characters_eq_of_exponents_eq_of_abs_re_lt_half (abs_re_lt_half_of_restrictReal (smR I MS hn u v)) (abs_re_lt_half_of_restrictReal (isobaric_real_exponent_lt_half I MS Q w)) e1 (by rw [antiholomorphicExponents_restrict, antiholomorphicExponents_restrict, e1])
theorem cc' {v w M X} (hM : Comp (jC v) π.1 M) (hX : Q.IsComplexPlaceComponent w X) : (IsGKModuleIso M X → π.parC v = ∑ i, (Q.c i).parC w) ∧
    (IsGKModuleIso M (X.map (LinearMap.funLeft ℂ ℂ Loc.cjG)) → π.parC v = ng (∑ i, (Q.c i).parC w)) := by
  obtain ⟨g, p, q⟩ := icC I hX
  obtain ⟨p', q'⟩ := infinitesimalCharacter_of_hasComplexParameter hM.1 ((LocalHarmonicAnalysis.Lr.parC_iff_eq_of_irrGK_maps I hM _).2 rfl)
  have s := fun f hf => (g f hf).1
  have s' := fun f hf => (hM.1.1 f hf).1
  refine ⟨fun h => characters_eq_of_exponents_eq_of_abs_re_lt_half (smC I MS hn u v) (isobaric_complex_exponent_lt_half I MS Q w) (p'.uniq (iso_inf h hM.1.1 s p) s' hM.1.2.1)
    (q'.uniq (iso_inf h hM.1.1 s q) s' hM.1.2.1), fun h => ?_⟩
  have sc : ∀ f ∈ X.map (LinearMap.funLeft ℂ ℂ Loc.cjG), SmoothG f := by
    rintro _ ⟨f, hf, rfl⟩
    exact smoothG_comp (s f hf) fun a b => ⟨fun x => RCLike.conjCLE (x a b), by fun_prop, fun _ => rfl⟩
  refine characters_eq_of_exponents_eq_of_abs_re_lt_half (smC I MS hn u v) (fun a ha => ?_) ?_ ?_
  · obtain ⟨b, hb, rfl⟩ := Multiset.mem_map.1 ha
    exact isobaric_complex_exponent_lt_half I MS Q w b hb
  · rw [holomorphicExponents_neg]; exact p'.uniq (iso_inf h hM.1.1 sc (infinitesimalCharacter_conj (τ := tQ) (τ' := tP) rfl (by simp [tP, tQ, neg_div]) s q)) s' hM.1.2.1
  · rw [antiholomorphicExponents_neg]; exact q'.uniq (iso_inf h hM.1.1 sc (infinitesimalCharacter_conj (τ := tP) (τ' := tQ) rfl (by simp [tP, tQ, neg_div]) s p)) s' hM.1.2.1
end AutomorphicRepresentationsGL.ArchimedeanBaseChange
