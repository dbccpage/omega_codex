import Gln.Reciprocity.RegularWeight.PadicGroups.LocalLanglands.WeilDeligneComparison
import Gln.Functoriality.SmallRank.PadicGroups.LocalLanglands.GlobalInducedFamily
open NumberField Matrix MeasureTheory LocalCorrespondence LocalCorrespondence.LF CharactersWithLocalConditions SymmetricPowerDeduction.Loc
open scoped Pointwise
noncomputable section
namespace WeilDeligneDictionary
namespace CompletionModels
section Pa
variable {k : Fld} [NumberField k] {K : Type} [Field K] [NumberField K]
theorem ext_of {σ : k ≃+* K} {v : RamanujanSelberg.Pl K} (M : LocalFieldModel (lf v)) (P : WeilDeligneTheory.Pt) (h : M.pt = P) (c : P.K ≃+* (lf v).K)
    (hc : h ▸ M.c = c)
    (H : ∀ (a : P.k) (b : k), (a : Qb) = b → c (algebraMap _ _ a) = algebraMap K (lf v).K (σ b)) : Ext' σ M := by
  subst h
  subst hc
  exact H
end Pa
end CompletionModels
namespace CompletionModels
section Pb
variable {x : LF} {n : ℕ}
def idE (x : LF) : Ext x x := ⟨RingHom.id _, continuous_id, RingEquiv.refl _, fun _ => rfl⟩
theorem theta_ext (M : LocalFieldModel x) (w w' : x.W) (h : ∀ z, w.1.1 z = w'.1.1 z) : w = w' := by
  apply M.θ.injective
  apply Subtype.ext
  apply AlgEquiv.ext
  intro z
  apply M.ι.injective
  rw [M.eq, M.eq, h]
theorem isRes_self (M : LocalFieldModel x) (V : WD x n) : WD.IsRes (idE x) V V :=
  ⟨1, by simp, fun w' w h => by
    obtain rfl := theta_ext M w w' h
    simp⟩
theorem res_cast (I : Indep) {P Q : WeilDeligneTheory.Pt} (hp : P = Q) (s : CharactersWithLocalConditions.G) (ho : WeilDeligneTheory.Ov P Q s) (φ : WeilDeligneTheory.Par P) :
    AutomorphicRepresentationsGL.resP P Q s φ = hp ▸ φ := by
  subst hp
  rw [(I.2.1 P P s 1 ho ⟨le_rfl, one_mem _, (one_smul _ _).symm⟩).1]
  exact I.2.2 P φ
theorem cast_cast {P Q : WeilDeligneTheory.Pt} (h : Q = P) (φ : WeilDeligneTheory.Par P) :
    (h ▸ ((h.symm ▸ φ : WeilDeligneTheory.Par Q)) : WeilDeligneTheory.Par P) = φ := by
  subst h
  rfl
theorem par_eq (I : Indep) (O : ModelExtensionCompat) (R : LocalCorrespondence.ParameterRestrictionCompat) (P : WeilDeligneTheory.Pt) (M M' : LocalFieldModel x) (h : M.pt = P) (h' : M'.pt = P)
    (A : ∀ z : Qb, z ∈ P.k → M.ι z = M'.ι z) (V : WD x n) :
    (h' ▸ M'.par V : WeilDeligneTheory.Par P) = h ▸ M.par V := by
  subst h
  obtain ⟨s, hs⟩ := I.1 x.Kb M.ι M'.ι
  have hov : LocalCorrespondence.ModelLiesOver (idE x) M M' s := ⟨by rw [h'], fun a => M'.ι.injective ((hs _).symm.trans (A _ a.2)), hs⟩
  have e := (R x x (idE x) M M' s hov n V V).1 (isRes_self M V)
  have hW := (O x x (idE x) M M' s hov).1
  rw [e, res_cast I h'.symm s hW]
  exact cast_cast h' _
variable {k : Fld} [NumberField k] {K : Type} [Field K] [NumberField K]
theorem iota_of {σ : k ≃+* K} {v : RamanujanSelberg.Pl K} (M : LocalFieldModel (lf v)) (h : M.pt = ptOf σ v) (E : Ext' σ M) (b : k) :
    M.ι b = algebraMap (lf v).K (lf v).Kb (algebraMap K (lf v).K (σ b)) := by
  have hk : M.pt.k = k := by rw [h]; rfl
  have hb : (b : Qb) ∈ M.pt.k := by rw [hk]; exact b.2
  have := M.alg ⟨b, hb⟩
  rw [E ⟨b, hb⟩ b rfl] at this
  exact this
end Pb
end CompletionModels
namespace CompletionModels
section Pc
variable {x : LF}
def ExQ (x : LF) (P : WeilDeligneTheory.Pt) (F : ∀ n, WD x n → WeilDeligneTheory.Par P → Prop) : Prop := ∀ n,
  (∀ φ, parameterDim φ = n → ∃ V : WD x n, F n V φ) ∧
  ∀ V : WD x n, (∃ φ, F n V φ) ∧ ∀ φ, F n V φ → parameterDim φ = n ∧ (∀ φ', F n V φ' → φ = φ') ∧
    ∀ U, F n U φ ↔ V.Iso U
def LocalCorrespondenceClauses (x : LF) (P : WeilDeligneTheory.Pt) (F : ∀ n, WD x n → WeilDeligneTheory.Par P → Prop) : Prop :=
  (∀ (ι : Type) [Fintype ι] (d : ι → ℕ) (V : ∀ i, WD x (d i)) (t : ι → ℝ) (φ : ι → WeilDeligneTheory.Par P) n (U : WD x n),
    (∀ i, F _ (V i) (φ i)) → (F n U (∑ i, shift (t i) (φ i)) ↔ WD.IsSum V (fun i => t i) U)) ∧
  (∀ n m l (V : WD x n) (V' : WD x m) (U : WD x l) φ φ' ψ, F n V φ → F m V' φ' → F l U ψ →
    (ψ = tenP φ φ' ↔ V.IsTensorProductWD V' U) ∧ (sup ψ = sup (tenP φ φ') ↔ U.tr = V.tr * V'.tr)) ∧
  (∀ j (V : WD x 2) (U : WD x (j + 1)) φ ψ, F 2 V φ → F _ U ψ → TotallyRealAndCMFunctoriality.IsSymPowerFinitePlace _ j φ ψ → V.IsSym j U) ∧
  ∀ n (V : WD x n) φ, F n V φ → (V.IsTemperedParameter ↔ ∀ a ∈ φ, a.2 = 0) ∧ (V.Unr ↔ Unr φ) ∧
    ((∃ C, ∀ w i j, ‖V.ρ w i j‖ ≤ C) ↔ ∀ a ∈ sup φ, a.2 = 0)
theorem model_character_mul₂ (M : LocalFieldModel x) (t t' : x.W → ℂ) : M.ch (t * t') = M.ch t * M.ch t' := by
  funext g
  by_cases h : g ∈ M.pt.W
  · simp [LocalFieldModel.ch, WeilDeligneTheory.subgroupExtendByZero_of_mem₂ _ h]
  · simp [LocalFieldModel.ch, WeilDeligneTheory.subgroupExtendByZero_of_not_mem _ h]
theorem model_character_injective (M : LocalFieldModel x) {t t' : x.W → ℂ} (h : M.ch t = M.ch t') : t = t' := by
  funext w
  have := congrFun h (M.θ w : CharactersWithLocalConditions.G)
  simpa [LocalFieldModel.ch] using this
theorem ex_core (Fl : Flat) (I : LocalCorrespondence.WeilDeligneParameterBijection) (M : LocalFieldModel x) : ExQ x M.pt fun _ V φ => M.par V = φ := fun n =>
  ⟨fun φ d => (I x M n).2 φ d, fun V => ⟨⟨_, rfl⟩, by
    rintro _ rfl
    exact ⟨((Fl x M).2 n).1 V |>.2.1, fun _ e => e, fun U => eq_comm.trans ((I x M n).1 V U).symm⟩⟩⟩
theorem loc_core (Fl : Flat) (S : LocalCorrespondence.PSum) (T : LocalCorrespondence.ParameterTensorCompat) (Y : LocalCorrespondence.WeilDeligneParameterSymPower) (E : ParameterTemperedCompat) (N : ParameterUnramifiedCompat) (M : LocalFieldModel x) :
    LocalCorrespondenceClauses x M.pt fun _ V φ => M.par V = φ := by
  refine ⟨fun ι _ d V t φ n U h => ?_, fun n m l V V' U φ φ' ψ h h' hU => ?_, fun j V U φ ψ h hU hs => ?_,
    fun n V φ h => ?_⟩
  · obtain rfl : (fun i => M.par (V i)) = φ := funext h
    exact (S x M ι d V t n U).symm
  · subst h h' hU
    refine ⟨⟨fun e => (T x M n m l V V' U).2 e, fun e => (T x M n m l V V' U).1 e⟩, ?_⟩
    rw [← LocalLanglandsCorrespondence.recs.paramChar_eq_iff_support_eq, LocalLanglandsCorrespondence.recs.chP_tenP, ((Fl x M).2 l).1 U |>.2.2.1, ((Fl x M).2 n).1 V |>.2.2.1,
      ((Fl x M).2 m).1 V' |>.2.2.1, ← model_character_mul₂]
    exact ⟨fun e => model_character_injective M e, fun e => by rw [e]⟩
  · subst h hU
    exact Y x M j V U hs
  · subst h
    exact ⟨(E x M n V).1, (N x M n V).1, (E x M n V).2⟩
theorem ex_tr (Fl : Flat) (I : LocalCorrespondence.WeilDeligneParameterBijection) (M : LocalFieldModel x) (P : WeilDeligneTheory.Pt) (h : M.pt = P) (F : ∀ n, WD x n → WeilDeligneTheory.Par P → Prop)
    (hF : ∀ n V φ, F n V φ ↔ (h ▸ M.par V : WeilDeligneTheory.Par P) = φ) : ExQ x P F := by
  subst h
  obtain rfl : F = fun _ V φ => M.par V = φ := by
    funext n V φ
    exact propext (hF n V φ)
  exact ex_core Fl I M
theorem loc_tr (Fl : Flat) (S : LocalCorrespondence.PSum) (T : LocalCorrespondence.ParameterTensorCompat) (Y : LocalCorrespondence.WeilDeligneParameterSymPower) (E : ParameterTemperedCompat) (N : ParameterUnramifiedCompat) (M : LocalFieldModel x) (P : WeilDeligneTheory.Pt)
    (h : M.pt = P) (F : ∀ n, WD x n → WeilDeligneTheory.Par P → Prop)
    (hF : ∀ n V φ, F n V φ ↔ (h ▸ M.par V : WeilDeligneTheory.Par P) = φ) : LocalCorrespondenceClauses x P F := by
  subst h
  obtain rfl : F = fun _ V φ => M.par V = φ := by
    funext n V φ
    exact propext (hF n V φ)
  exact loc_core Fl S T Y E N M
variable {k : Fld} [NumberField k] {K : Type} [Field K] [NumberField K]
theorem fin_iff (O : GOne) {σ : k ≃+* K} {v : RamanujanSelberg.Pl K} (M : LocalFieldModel (lf v)) (h : M.pt = ptOf σ v) (E : Ext' σ M)
    (n : ℕ) (V : WD (lf v) n) (φ : WeilDeligneTheory.Par (ptOf σ v)) : FinPar σ v V φ ↔ (h ▸ M.par V : WeilDeligneTheory.Par (ptOf σ v)) = φ :=
  ⟨fun H => H M h E, fun e => e ▸ O k K σ v n V M h E⟩
end Pc
end CompletionModels
theorem gMod : LocalCorrespondence.ModelExistsAtPoint → LocalModelExistence := fun D k _ K _ _ σ v => by
  obtain ⟨M, h, hc⟩ := D (lf v) (ptOf σ v) (AutomorphicRepresentationsGL.completionTransportEquiv σ v) ⟨AutomorphicRepresentationsGL.norm_completionTransportEquiv v, (AutomorphicRepresentationsGL.Over.residue_card_eq_of_over (AutomorphicRepresentationsGL.over_placeTransport σ v)).symm⟩
  refine ⟨M, h, CompletionModels.ext_of M _ h _ hc fun a b e => ?_⟩
  obtain rfl : a = b := Subtype.ext e
  exact AutomorphicRepresentationsGL.completionTransportEquiv_toV v a
theorem gOne : Indep → ModelExtensionCompat → LocalCorrespondence.ParameterRestrictionCompat → GOne := fun I O R k _ K _ _ σ v n V M h E M' h' E' =>
  CompletionModels.par_eq I O R _ M M' h h' (fun z hz => (CompletionModels.iota_of M h E ⟨z, hz⟩).trans
    (CompletionModels.iota_of M' h' E' ⟨z, hz⟩).symm) V
theorem gEx : Flat → LocalCorrespondence.WeilDeligneParameterBijection → LocalModelExistence → GOne → GEx := fun Fl I G O k _ K _ _ σ v n => by
  obtain ⟨M, h, E⟩ := G k K σ v
  exact CompletionModels.ex_tr Fl I M _ h (fun n V φ => FinPar σ v V φ) (CompletionModels.fin_iff O M h E) n
theorem gLoc : Flat → LocalModelExistence → GOne → GEx → LocalCorrespondence.PSum → LocalCorrespondence.ParameterTensorCompat → LocalCorrespondence.WeilDeligneParameterSymPower → ParameterTemperedCompat → ParameterUnramifiedCompat → GlobalModelLocalCompat :=
  fun Fl G O _ S T Y E N k _ K _ _ σ v => by
  obtain ⟨M, h, H⟩ := G k K σ v
  exact CompletionModels.loc_tr Fl S T Y E N M _ h (fun n V φ => FinPar σ v V φ) (CompletionModels.fin_iff O M h H)
end WeilDeligneDictionary
