import Gln.Functoriality.Statements.Statements.LanglandsQuotients.Duality
import Gln.Functoriality.Statements.AutomorphicForms.InducedModules.OrthogonalProjection
import Gln.Functoriality.Statements.RealGroups.LanglandsQuotients.InfinitePlaces
section
open Matrix MeasureTheory
set_option linter.unusedVariables false
noncomputable section
namespace InducedModule.SimpleModuleMaps
open SymplecticTransfer (rt)
open AutomorphicRepresentationsGL AutomorphicRepresentationsGL.BadulescuRenardClassification
open AutomorphicRepresentationsGL.Loc (hasDerivAt_lD_of_smoothG lD_eq_of_hasDerivAt)

variable {n : ℕ}

theorem sm {f : GLFunction n ℝ} (h : SmoothG f) (X : Matrix (Fin n) (Fin n) ℝ) (g : GLn n ℝ) :
    HasDerivAt (fun t : ℝ => f (g * (MonoidHom.id _) (matrixExpGL X t))) (lieDerivativeAlong (.id _) X f g) 0 := hasDerivAt_lD_of_smoothG h X g

theorem bij_of_rec {M P : Submodule ℂ (GLFunction n ℝ)} (hM : Simp M) (hP : Simp P) (gM : IsGK M) (gP : IsGK P)
    (h : HasNonzeroMapToQuotient ⊥ P M) : ∃ A, IsGKModuleMap (.id _) M P A ∧ Set.BijOn A M P := by
  obtain ⟨T, ⟨f₀, hf₀, hne⟩, hT⟩ := h
  have hne' : T f₀ ≠ 0 := fun e => hne (by rw [e]; exact Submodule.zero_mem _)
  have hTk : ∀ f ∈ M, ∀ k ∈ UnitaryMaximalCompact ℝ (Fin n), T (rt k f) = rt k (T f) := fun f hf k hk =>
    sub_eq_zero.1 ((Submodule.mem_bot ℂ).1 ((hT f hf).2.1 k hk))
  have hTX : ∀ f ∈ M, ∀ X, T (lieDerivativeAlong (.id _) X f) = lieDerivativeAlong (.id _) X (T f) := fun f hf X =>
    sub_eq_zero.1 ((Submodule.mem_bot ℂ).1 ((hT f hf).2.2 X))
  have hG : IsGKModuleMap (.id _) M P T := fun f hf => ⟨(hT f hf).1, hTk f hf, fun X g => by
    rw [hTX f hf X]; exact sm (gP _ (hT f hf).1).1 X g⟩
  have gN : IsGK (M ⊓ LinearMap.ker T) := by
    intro f hf
    have hfM : f ∈ M := hf.1
    have hf0 : T f = 0 := hf.2
    refine ⟨(gM f hfM).1, (gM f hfM).2.1, fun k hk => ⟨(gM f hfM).2.2.1 k hk, ?_⟩, fun X => ⟨(gM f hfM).2.2.2 X, ?_⟩⟩
    · show T (rt k f) = 0
      rw [hTk f hfM k hk, hf0]; funext g; rfl
    · show T (lieDerivativeAlong (.id _) X f) = 0
      rw [hTX f hfM X, hf0]; funext g; simp [lieDerivativeAlong]
  have hinj : Set.InjOn T M := by
    rcases hM.2 _ inf_le_left gN with e | e
    · intro x hx y hy hxy
      have : x - y ∈ M ⊓ LinearMap.ker T := ⟨M.sub_mem hx hy, by simp [hxy]⟩
      rw [e] at this
      exact sub_eq_zero.1 ((Submodule.mem_bot ℂ).1 this)
    · exact absurd (((inf_eq_left.1 e) hf₀ : f₀ ∈ LinearMap.ker T)) hne'
  have gI : IsGK (M.map T) := by
    rintro _ ⟨f, hf, rfl⟩
    have hp := gP _ (hT f hf).1
    refine ⟨hp.1, hp.2.1, fun k hk => ⟨_, (gM f hf).2.2.1 k hk, hTk f hf k hk⟩, fun X => ⟨_, (gM f hf).2.2.2 X, hTX f hf X⟩⟩
  have hI : M.map T = P := by
    rcases hP.2 _ (by rintro _ ⟨f, hf, rfl⟩; exact (hT f hf).1) gI with e | e
    · exact absurd ((Submodule.mem_bot ℂ).1 (e ▸ (⟨f₀, hf₀, rfl⟩ : T f₀ ∈ M.map T))) hne'
    · exact e
  refine ⟨T, hG, fun f hf => (hT f hf).1, hinj, fun f hf => ?_⟩
  have : f ∈ M.map T := hI ▸ hf
  obtain ⟨x, hx, rfl⟩ := this
  exact ⟨x, hx, rfl⟩

theorem onto_of_bij {M P : Submodule ℂ (GLFunction n ℝ)} {A} (hA : IsGKModuleMap (.id _) M P A) (hb : Set.BijOn A M P) : Onto M P :=
  ⟨A, hA, fun f hf => by obtain ⟨x, hx, e⟩ := hb.surjOn hf; exact ⟨x, hx, e⟩⟩

theorem inv_onto {M P : Submodule ℂ (GLFunction n ℝ)} (gM : IsGK M) (gP : IsGK P) {A} (hA : IsGKModuleMap (.id _) M P A)
    (hb : Set.BijOn A M P) : Onto P M := by
  let r : M →ₗ[ℂ] P := A.restrict fun f hf => (hA f hf).1
  have bij : Function.Bijective r := by
    refine ⟨fun x y h => Subtype.ext (hb.injOn x.2 y.2 (congrArg Subtype.val h)), fun y => ?_⟩
    obtain ⟨x, hx, e⟩ := hb.surjOn y.2
    exact ⟨⟨x, hx⟩, Subtype.ext e⟩
  let e := LinearEquiv.ofBijective r bij
  obtain ⟨B, hB⟩ := LinearMap.exists_extend (M.subtype ∘ₗ e.symm.toLinearMap)
  have hBA : ∀ f ∈ M, B (A f) = f := fun f hf => by
    have h1 := LinearMap.congr_fun hB (⟨A f, (hA f hf).1⟩ : P)
    have h2 : e.symm (⟨A f, (hA f hf).1⟩ : P) = ⟨f, hf⟩ := by
      rw [LinearEquiv.symm_apply_eq]; rfl
    simpa [h2] using h1
  refine ⟨B, fun f hf => ?_, fun f hf => ⟨A f, (hA f hf).1, hBA f hf⟩⟩
  obtain ⟨x, hx, rfl⟩ := hb.surjOn hf
  refine ⟨by rw [hBA x hx]; exact hx, fun k hk => ?_, fun X g => ?_⟩
  · have e2 : rt k (A x) = A (rt k x) := ((hA x hx).2.1 k hk).symm
    rw [e2, hBA _ ((gM x hx).2.2.1 k hk), hBA x hx]; rfl
  · have e1 : lieDerivativeAlong (.id _) X (A x) = A (lieDerivativeAlong (.id _) X x) := funext fun g => lD_eq_of_hasDerivAt ((hA x hx).2.2 X g)
    rw [hBA x hx, e1, hBA _ ((gM x hx).2.2.2 X)]
    exact sm (gM x hx).1 X g

end InducedModule.SimpleModuleMaps
end
end
section
open Matrix MeasureTheory
set_option linter.unusedVariables false
noncomputable section
namespace InducedModule.SimpleModuleMaps
open SymplecticTransfer (rt)
open AutomorphicRepresentationsGL AutomorphicRepresentationsGL.BadulescuRenardClassification
open LocalHarmonicAnalysis.Lr.G (InducingCharacterData)

variable {n : ℕ}

theorem EU_snd_of_inl (β : SymplecticTransfer.Blocks n) (a : Fin β.r → SymmetricPowerDeduction.RI × ℝ) (ε) {c : Fin n} {p x} (h : a (β.blk c) = (.inl p, x)) :
    (InducingCharacterData β a ε c).2 = (x : ℂ) + p.2 * Complex.I := by simp [InducingCharacterData, h]

theorem EU_snd_of_inr_of_exists_lt (β : SymplecticTransfer.Blocks n) (a : Fin β.r → SymmetricPowerDeduction.RI × ℝ) (ε) {c : Fin n} {p x} (h : a (β.blk c) = (.inr p, x))
    (hc : ∃ b, c < b ∧ β.blk b = β.blk c) :
    (InducingCharacterData β a ε c).2 = (x : ℂ) + p.2 * Complex.I + ((p.1 : ℕ) : ℂ) / 2 := by simp [InducingCharacterData, h, hc]

theorem EU_snd_of_inr_of_not_exists_lt (β : SymplecticTransfer.Blocks n) (a : Fin β.r → SymmetricPowerDeduction.RI × ℝ) (ε) {c : Fin n} {p x} (h : a (β.blk c) = (.inr p, x))
    (hc : ¬ ∃ b, c < b ∧ β.blk b = β.blk c) :
    (InducingCharacterData β a ε c).2 = (x : ℂ) + p.2 * Complex.I - ((p.1 : ℕ) : ℂ) / 2 := by
  simp only [InducingCharacterData, h]; rw [if_neg hc]

theorem peel_of_two_blocks (β : SymplecticTransfer.Blocks n) (a : Fin β.r → SymmetricPowerDeduction.RI × ℝ) (ε) (hC : Card β a) (s t : Fin β.r)
    (hall : ∀ i, i = s ∨ i = t) (hx : (a s).2 = (a t).2) (hne : a s ≠ a t) : Peel β a ε := by
  intro b hb
  by_cases hL : ∀ t' ≤ β.blk b, (a t').1.isLeft ∧ (a t').2 = (a (β.blk b)).2
  · exact Or.inr hL
  left; intro c hc heq
  have hx' : ∀ i j, (a i).2 = (a j).2 := fun i j => by
    rcases hall i with rfl | rfl <;> rcases hall j with rfl | rfl <;> simp [hx]
  have two : β.blk c ≠ β.blk b → ∀ i, i = β.blk c ∨ i = β.blk b := fun h i => by
    rcases hall i with rfl | rfl <;> rcases hall (β.blk c) with h1 | h1 <;> rcases hall (β.blk b) with h2 | h2 <;> simp_all
  have hnb : ¬ ∃ b', b < b' ∧ β.blk b' = β.blk b := fun ⟨c', h1, h2⟩ => hb c' h1 h2
  rcases hcv : a (β.blk c) with ⟨p | p, x⟩ <;> rcases hbv : a (β.blk b) with ⟨q | q, y⟩
  · have hxy : x = y := by simpa [hcv, hbv] using hx' (β.blk c) (β.blk b)
    have hneq : β.blk c ≠ β.blk b := fun e => by
      have h1 := hC (β.blk b)
      rw [hbv] at h1
      have := Fintype.card_le_one_iff.1 (le_of_eq h1) ⟨c, e⟩ ⟨b, rfl⟩
      exact hc.ne (congrArg Subtype.val this)
    apply hL; intro t' _
    refine ⟨?_, hx' _ _⟩
    rcases two hneq t' with rfl | rfl
    · simp [hcv]
    · simp [hbv]
  · have hxy : x = y := by simpa [hcv, hbv] using hx' (β.blk c) (β.blk b)
    have hq : (0 : ℝ) < ((q.1 : ℕ) : ℝ) := by exact_mod_cast q.1.pos
    rw [EU_snd_of_inl β a ε hcv, EU_snd_of_inr_of_not_exists_lt β a ε hbv hnb] at heq
    have h1 := congrArg Complex.re heq
    simp at h1
    linarith
  · have hxy : x = y := by simpa [hcv, hbv] using hx' (β.blk c) (β.blk b)
    have hp : (0 : ℝ) < ((p.1 : ℕ) : ℝ) := by exact_mod_cast p.1.pos
    by_cases hl : ∃ b', c < b' ∧ β.blk b' = β.blk c
    · rw [EU_snd_of_inr_of_exists_lt β a ε hcv hl, EU_snd_of_inl β a ε hbv] at heq
      have h1 := congrArg Complex.re heq
      simp at h1
      linarith
    · rw [EU_snd_of_inr_of_not_exists_lt β a ε hcv hl, EU_snd_of_inl β a ε hbv] at heq
      have h1 := congrArg Complex.re heq
      simp at h1
      linarith
  · have hxy : x = y := by simpa [hcv, hbv] using hx' (β.blk c) (β.blk b)
    have hp : (0 : ℝ) < ((p.1 : ℕ) : ℝ) := by exact_mod_cast p.1.pos
    have hq : (0 : ℝ) < ((q.1 : ℕ) : ℝ) := by exact_mod_cast q.1.pos
    by_cases hl : ∃ b', c < b' ∧ β.blk b' = β.blk c
    · rw [EU_snd_of_inr_of_exists_lt β a ε hcv hl, EU_snd_of_inr_of_not_exists_lt β a ε hbv hnb] at heq
      have h1 := congrArg Complex.re heq
      simp at h1
      linarith
    · rw [EU_snd_of_inr_of_not_exists_lt β a ε hcv hl, EU_snd_of_inr_of_not_exists_lt β a ε hbv hnb] at heq
      have h1 := congrArg Complex.re heq
      have h2 := congrArg Complex.im heq
      simp at h1 h2
      have hk : ((p.1 : ℕ) : ℝ) = ((q.1 : ℕ) : ℝ) := by linarith
      have hpq : p = q := Prod.ext (PNat.eq (by exact_mod_cast hk)) h2
      have hneq : β.blk c ≠ β.blk b := fun e => hl ⟨b, hc, e.symm⟩
      have hab : a (β.blk c) = a (β.blk b) := by rw [hcv, hbv, hpq, hxy]
      rcases hall (β.blk c) with h3 | h3 <;> rcases hall (β.blk b) with h4 | h4
      · exact hneq (h3.trans h4.symm)
      · exact hne (by rw [← h3, ← h4]; exact hab)
      · exact hne (by rw [← h3, ← h4]; exact hab.symm)
      · exact hneq (h3.trans h4.symm)

theorem ofFn_two {X : Type} {r : ℕ} (h : r = 2) (f : Fin r → X) :
    List.ofFn f = [f ⟨0, by omega⟩, f ⟨1, by omega⟩] := by
  subst h; simp [List.ofFn_succ]

theorem same_std {β β' : SymplecticTransfer.Blocks n} {a : Fin β.r → SymmetricPowerDeduction.RI × ℝ} {a' : Fin β'.r → SymmetricPowerDeduction.RI × ℝ} (hC : Card β a)
    (hC' : Card β' a') (hl : List.ofFn a = List.ofFn a') (ε : Fin β.r → ℕ) :
    ∃ ε', realStandardModule β a ε = realStandardModule β' a' ε' := by
  obtain ⟨r, f, hf, sf⟩ := β
  obtain ⟨r', g, hg, sg⟩ := β'
  obtain ⟨rfl, e⟩ := Sigma.mk.inj_iff.1 (List.ofFn_inj'.1 hl)
  obtain rfl := eq_of_heq e
  exact ⟨ε, InducedModule.StandardModuleBlocks.std_congr _ _ _ _ _ _ hC hC' rfl⟩

theorem simp_stdR_of_two_blocks (hR : PeelableUniqueMaximalSubmodule) (hS : SimpleOfHermitianDualSimple) (hT : TwoBlockCloseExponents) (β : SymplecticTransfer.Blocks n) (h2 : β.r = 2) (a : Fin β.r → SymmetricPowerDeduction.RI × ℝ) (ε)
    (hC : Card β a) (s t : Fin β.r) (hst : s < t) (hall : ∀ i, i = s ∨ i = t) (hne : a s ≠ a t)
    (h1 : (a s).2 < (a t).2 + 1) (h3 : (a t).2 < (a s).2 + 1) : Simp (realStandardModule β a ε) := by
  rcases lt_trichotomy (a s).2 (a t).2 with h | h | h
  · refine (hS n β a ε hC).1 (hT n β (hermitianDual a) ε s t hC h2 hst ?_ ?_)
    · simpa [hermitianDual] using h
    · simp only [hermitianDual]; linarith
  · have hx' : ∀ i j, (a i).2 = (a j).2 := fun i j => by
      rcases hall i with rfl | rfl <;> rcases hall j with rfl | rfl <;> simp [h]
    exact (hS n β a ε hC).2 hx' ((hR.1 n β a ε hC (fun i j _ => (hx' i j).ge) (peel_of_two_blocks β a ε hC s t hall h (hne))))
  · exact hT n β a ε s t hC h2 hst h h1

theorem simp_list (hR : PeelableUniqueMaximalSubmodule) (hS : SimpleOfHermitianDualSimple) (hT : TwoBlockCloseExponents) (β : SymplecticTransfer.Blocks n) (a : Fin β.r → SymmetricPowerDeduction.RI × ℝ) (ε)
    (hC : Card β a) (x y : SymmetricPowerDeduction.RI × ℝ) (hl : List.ofFn a = [x, y]) (hne : x ≠ y)
    (h1 : x.2 < y.2 + 1) (h3 : y.2 < x.2 + 1) : Simp (realStandardModule β a ε) := by
  have h2 : β.r = 2 := by simpa using congrArg List.length hl
  have e := (ofFn_two h2 a).symm.trans hl
  simp only [List.cons.injEq, and_true] at e
  obtain ⟨e1, e2⟩ := e
  refine simp_stdR_of_two_blocks hR hS hT β h2 a ε hC ⟨0, by omega⟩ ⟨1, by omega⟩ (Fin.mk_lt_mk.2 (by omega)) (fun i => ?_)
    (by rw [e1, e2]; exact hne) (by rw [e1, e2]; exact h1) (by rw [e1, e2]; exact h3)
  have := i.2
  rcases Nat.lt_or_ge i.val 1 with h | h
  · exact Or.inl (Fin.ext (by simp; omega))
  · exact Or.inr (Fin.ext (by simp; omega))

end InducedModule.SimpleModuleMaps
end
end
section
open Matrix MeasureTheory Filter Topology
set_option linter.unusedVariables false
noncomputable section
namespace InducedModule.SimpleModuleMaps
open SymplecticTransfer (rt)
open AutomorphicRepresentationsGL AutomorphicRepresentationsGL.BadulescuRenardClassification

variable {n : ℕ}

theorem isGK_bot_real : IsGK (⊥ : Submodule ℂ (GLFunction n ℝ)) := by
  intro f hf
  obtain rfl := (Submodule.mem_bot ℂ).1 hf
  have hs : SmoothG (0 : GLFunction n ℝ) := ⟨fun _ => 0, contDiffOn_const, fun _ => rfl⟩
  refine ⟨hs, ?_, fun k hk => ?_, fun X => ?_⟩
  · have h0 : Submodule.span ℂ ((fun k : GL (Fin n) ℝ => SymplecticTransfer.rt k (0 : GLFunction n ℝ)) '' (UnitaryMaximalCompact ℝ (Fin n))) = ⊥ := by
      rw [Submodule.span_eq_bot]; rintro _ ⟨k, _, rfl⟩; rfl
    unfold IsRightTranslationFinite; rw [h0]; infer_instance
  · exact (Submodule.mem_bot ℂ).2 (funext fun g => rfl)
  · exact (Submodule.mem_bot ℂ).2 (funext fun g => by simp [lieDerivativeAlong])

theorem bij_asc (hR : PeelableUniqueMaximalSubmodule) (hS : SimpleOfHermitianDualSimple) (hT : TwoBlockCloseExponents) (β β' : SymplecticTransfer.Blocks n) (a : Fin β.r → SymmetricPowerDeduction.RI × ℝ) (ε)
    (a' : Fin β'.r → SymmetricPowerDeduction.RI × ℝ) (hC : Card β a) (hC' : Card β' a') (x y : SymmetricPowerDeduction.RI × ℝ)
    (hl : List.ofFn a = [x, y]) (hl' : List.ofFn a' = [y, x]) (hlt : x.2 < y.2) (h1 : y.2 < x.2 + 1) :
    ∃ ε' A, IsGKModuleMap (.id _) (realStandardModule β' a' ε') (realStandardModule β a ε) A ∧ Set.BijOn A (realStandardModule β' a' ε') (realStandardModule β a ε) := by
  have hne : x ≠ y := fun e => by rw [e] at hlt; exact lt_irrefl _ hlt
  have hP : Simp (realStandardModule β a ε) := simp_list hR hS hT β a ε hC x y hl hne (by linarith) h1
  have hmem : ∀ i, a i = x ∨ a i = y := fun i => by
    have : a i ∈ List.ofFn a := List.mem_ofFn.2 ⟨i, rfl⟩
    rw [hl] at this; simpa using this
  obtain ⟨γ, a₂, ε₂, hC₂, hA₂, hm₂, hr₂⟩ := InducedModule.t4R n β a ε ((x.2 + y.2) / 2) hC (fun i => by
    rcases hmem i with h | h <;> rw [h, abs_sub_lt_iff] <;> constructor <;> linarith)
    ⊥ (bot_lt_iff_ne_bot.2 hP.1) isGK_bot_real
  have hl₂ : List.ofFn a₂ = [y, x] := InducedModule.StandardModuleBlocks.two_list x y hlt a₂ hA₂ (by
    rw [← Fin.univ_val_map, ← hm₂, Fin.univ_val_map, hl])
  have hM : Simp (realStandardModule γ a₂ ε₂) := simp_list hR hS hT γ a₂ ε₂ hC₂ y x hl₂ hne.symm (by linarith) (by linarith)
  obtain ⟨ε', e⟩ := same_std hC₂ hC' (hl₂.trans hl'.symm) ε₂
  obtain ⟨A, hA, hb⟩ := bij_of_rec hM hP (InducedModule.StandardModuleBlocks.isGK_stdR _ _ _) (InducedModule.StandardModuleBlocks.isGK_stdR _ _ _) hr₂
  exact ⟨ε', A, e ▸ hA, e ▸ hb⟩

end InducedModule.SimpleModuleMaps

namespace InducedModule
open InducedModule.SimpleModuleMaps
open AutomorphicRepresentationsGL AutomorphicRepresentationsGL.BadulescuRenardClassification
theorem twoBlockExchangeOfSimplicity_holds : TwoBlockExchangeOfSimplicity := by
  intro hR hD hS hT hW hF n β β' a ε a' ε' hC hC' h2 hl hb
  have hl0 := ofFn_two h2 a
  set x := a ⟨0, by omega⟩ with hx
  set y := a ⟨1, by omega⟩ with hy
  have hl1 : List.ofFn a' = [y, x] := by rw [hl, hl0]; rfl
  have h2' : β'.r = 2 := by simpa using congrArg List.length hl1
  have hb1 : x.2 < y.2 + 1 := hb _ _
  have hb2 : y.2 < x.2 + 1 := hb _ _
  have tr := (hF.2 ℝ n).1
  by_cases hne : x = y
  · obtain ⟨ε₂, e⟩ := same_std hC' hC (by rw [hl1, hl0, hne]) ε'
    rw [e]; exact hF.1 n β a ε ε₂ hC
  rcases lt_trichotomy x.2 y.2 with h | h | h
  · obtain ⟨ε₁, A, hA, hB⟩ := bij_asc hR hS hT β β' a ε a' hC hC' x y hl0 hl1 h hb2
    exact tr _ _ _ (hF.1 n β' a' ε₁ ε' hC') (onto_of_bij hA hB)
  · let c : Fin β.r → ℝ := fun i => if i.val = 0 then 0 else 1
    let c' : Fin β'.r → ℝ := fun i => if i.val = 0 then 1 else 0
    have ea := (ofFn_two h2' a').symm.trans hl1
    simp only [List.cons.injEq, and_true] at ea
    have hw : ∀ᶠ s : ℝ in 𝓝[>] 0, ∃ ε₁ A, IsGKModuleMap (.id _) (realStandardModule β' (fun t => ((a' t).1, (a' t).2 + s * c' t)) ε₁)
        (realStandardModule β (fun t => ((a t).1, (a t).2 + s * c t)) ε) A ∧ Set.BijOn A (realStandardModule β' (fun t => ((a' t).1, (a' t).2 + s * c' t)) ε₁)
        (realStandardModule β (fun t => ((a t).1, (a t).2 + s * c t)) ε) := by
      filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num)] with u hu
      have e1 : List.ofFn (fun t => ((a t).1, (a t).2 + u * c t)) = [x, (y.1, y.2 + u)] := by
        rw [ofFn_two h2]; simp [c, hx, hy]
      have e2 : List.ofFn (fun t => ((a' t).1, (a' t).2 + u * c' t)) = [(y.1, y.2 + u), x] := by
        rw [ofFn_two h2']; simp [c', ea.1, ea.2]
      exact bij_asc hR hS hT β β' _ ε _ hC hC' x (y.1, y.2 + u) e1 e2 (by simp only; linarith [hu.1])
        (by simp only; linarith [hu.2])
    obtain ⟨ε₁, ho⟩ := hW n β β' a ε a' c c' hC hC' (simp_list hR hS hT β a ε hC x y hl0 hne hb1 hb2)
      (fun ε₂ => simp_list hR hS hT β' a' ε₂ hC' y x hl1 (Ne.symm hne) hb2 hb1) hw
    exact tr _ _ _ (hF.1 n β' a' ε₁ ε' hC') ho
  · obtain ⟨ε₁, A, hA, hB⟩ := bij_asc hR hS hT β' β a' ε' a hC' hC y x hl1 hl0 h hb1
    exact tr _ _ _ (inv_onto (InducedModule.StandardModuleBlocks.isGK_stdR _ _ _) (InducedModule.StandardModuleBlocks.isGK_stdR _ _ _) hA hB) (hF.1 n β a ε ε₁ hC)
end InducedModule
end
end
section
open Matrix MeasureTheory
set_option linter.unusedVariables false
noncomputable section
namespace InducedModule.SimpleModuleMaps
open SymplecticTransfer (rt)
open AutomorphicRepresentationsGL AutomorphicRepresentationsGL.BadulescuRenardClassification
open LocalHarmonicAnalysis.Lr.P (InducedFromLeviSubmodule tn)
open InducedModule.StandardModuleBlocks

variable {n : ℕ}

theorem two_blocks (m d e : ℕ) (hd : 0 < d) (he : 0 < e) (h : d + e = m) :
    ∃ γ : SymplecticTransfer.Blocks m, ∃ h2 : γ.r = 2, Fintype.card (γ.B ⟨0, by omega⟩) = d ∧ Fintype.card (γ.B ⟨1, by omega⟩) = e := by
  subst h
  let f : Fin (d + e) → Fin 2 := fun x => if x.val < d then 0 else 1
  have hf : Monotone f := fun x y hxy => by
    have : x.val ≤ y.val := hxy
    simp only [f]; split_ifs <;> first | exact le_rfl | (exfalso; omega) | exact Fin.zero_le _
  have sf : Function.Surjective f := fun i => by
    have hi := i.2
    rcases Nat.lt_or_ge i.val 1 with h | h
    · exact ⟨⟨0, by omega⟩, by simp only [f, if_pos hd]; exact Fin.ext (by simp; omega)⟩
    · exact ⟨⟨d, by omega⟩, by simp only [f, lt_irrefl, if_false]; exact Fin.ext (by simp; omega)⟩
  refine ⟨⟨2, f, hf, sf⟩, rfl, ?_, ?_⟩
  · let e0 : Fin d ≃ {x : Fin (d + e) // f x = ⟨0, by omega⟩} :=
      { toFun := fun i => ⟨⟨i.val, by omega⟩, by simp [f, i.2]⟩
        invFun := fun x => ⟨x.1.val, by
          by_contra hx
          have := x.2
          simp only [f, if_neg hx] at this
          exact absurd (congrArg Fin.val this) (by simp)⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    exact (Fintype.card_congr e0).symm.trans (Fintype.card_fin d)
  · let e1 : Fin e ≃ {x : Fin (d + e) // f x = ⟨1, by omega⟩} :=
      { toFun := fun i => ⟨⟨d + i.val, by omega⟩, by simp [f]⟩
        invFun := fun x => ⟨x.1.val - d, by
          have hx : ¬ x.1.val < d := fun hx => by
            have := x.2
            simp only [f, if_pos hx] at this
            exact absurd (congrArg Fin.val this) (by simp)
          have := x.1.2
          omega⟩
        left_inv := fun i => Fin.ext (by simp)
        right_inv := fun x => by
          have hx : ¬ x.1.val < d := fun hx => by
            have := x.2
            simp only [f, if_pos hx] at this
            exact absurd (congrArg Fin.val this) (by simp)
          exact Subtype.ext (Fin.ext (by simp; omega)) }
    exact (Fintype.card_congr e1).symm.trans (Fintype.card_fin e)

theorem blocks_sum {m : ℕ} (γ : SymplecticTransfer.Blocks m) (h2 : γ.r = 2) :
    Fintype.card (γ.B ⟨0, by omega⟩) + Fintype.card (γ.B ⟨1, by omega⟩) = m := by
  obtain ⟨r, f, hf, sf⟩ := γ
  obtain rfl : r = 2 := h2
  have h := Fintype.card_congr (Equiv.sigmaFiberEquiv f)
  rw [Fintype.card_sigma, Fin.sum_univ_two, Fintype.card_fin] at h
  exact h

theorem dim_pos (x : SymmetricPowerDeduction.RI) : 0 < x.dim := by
  rcases x with x | x <;> simp [SymmetricPowerDeduction.RI.dim]

theorem swap_step (hF : DiscreteSeriesSignFlip) (hW : TwoBlockExchange) (β : SymplecticTransfer.Blocks n) (a : Fin β.r → SymmetricPowerDeduction.RI × ℝ) (ε : Fin β.r → ℕ) (hC : Card β a)
    (t : ℕ) (ht : t + 1 < β.r) (h1 : (a (tz β t ht)).2 < (a (tz1 β t ht)).2 + 1)
    (h2 : (a (tz1 β t ht)).2 < (a (tz β t ht)).2 + 1) :
    ∃ (γ : SymplecticTransfer.Blocks n) (a'' : Fin γ.r → SymmetricPowerDeduction.RI × ℝ) (ε'' : Fin γ.r → ℕ), Card γ a'' ∧
      List.ofFn a'' = List.ofFn (a ∘ Equiv.swap (tz β t ht) (tz1 β t ht)) ∧ Onto (realStandardModule γ a'' ε'') (realStandardModule β a ε) := by
  have hc := mergeAdjacentIndex_monotone β.r t ht
  have sc := mergeAdjacentIndex_surjective β.r t ht
  have hP := fam_eq induction_in_stages β (mergeAdjacentIndex β.r t ht) hc sc a ε hC
  have hl₀ : List.ofFn (fun j => a (fiberOrderIso β (mergeAdjacentIndex β.r t ht) (iz β t ht) j).1) = [a (tz β t ht), a (tz1 β t ht)] := by
    have e := congrArg (List.map a) (ofFn_fiberOrderIso_merge_eq_pair β t ht)
    rw [List.map_ofFn] at e; exact e
  have hr : (gam β (mergeAdjacentIndex β.r t ht) hc sc (iz β t ht)).r = 2 := by
    have := congrArg List.length hl₀
    exact (by simpa using this : Fintype.card {j // mergeAdjacentIndex β.r t ht j = iz β t ht} = 2)
  have hCg := gam_Card β (mergeAdjacentIndex β.r t ht) hc sc a hC (iz β t ht)
  have hsum := blocks_sum _ hr
  have e2 := (ofFn_two hr (fun j => a (fiberOrderIso β (mergeAdjacentIndex β.r t ht) (iz β t ht) j).1)).symm.trans hl₀
  simp only [List.cons.injEq, and_true] at e2
  have hm : (a (tz1 β t ht)).1.dim + (a (tz β t ht)).1.dim = Fintype.card ((coarsenBlocks β (mergeAdjacentIndex β.r t ht) hc sc).B (iz β t ht)) := by
    have e3 := (hCg ⟨0, by omega⟩).trans (congrArg (fun x : SymmetricPowerDeduction.RI × ℝ => x.1.dim) e2.1)
    have e4 := (hCg ⟨1, by omega⟩).trans (congrArg (fun x : SymmetricPowerDeduction.RI × ℝ => x.1.dim) e2.2)
    rw [← hsum, e3, e4, add_comm]
  obtain ⟨γ₂, h2₂, hd₀, hd₁⟩ := two_blocks _ _ _ (dim_pos _) (dim_pos _) hm
  let a₂ : Fin γ₂.r → SymmetricPowerDeduction.RI × ℝ := fun i => if i.val = 0 then a (tz1 β t ht) else a (tz β t ht)
  let ε₂ : Fin γ₂.r → ℕ := fun _ => 0
  have hC₂ : Card γ₂ a₂ := fun i => by
    obtain ⟨iv, hiv⟩ := i
    rcases Nat.lt_or_ge iv 1 with h | h
    · obtain rfl : iv = 0 := by omega
      simpa [a₂] using hd₀
    · obtain rfl : iv = 1 := by omega
      simpa [a₂] using hd₁
  have hl₂ : List.ofFn a₂ = [a (tz1 β t ht), a (tz β t ht)] := by
    rw [ofFn_two h2₂]; simp [a₂]
  have hTw := hW _ (gam β (mergeAdjacentIndex β.r t ht) hc sc (iz β t ht)) γ₂ _
    (fun j => ε (fiberOrderIso β (mergeAdjacentIndex β.r t ht) (iz β t ht) j).1) a₂ ε₂ hCg hC₂ hr ((hl₂.trans (show [a (tz1 β t ht), a (tz β t ht)] = [a (tz β t ht), a (tz1 β t ht)].reverse from rfl)).trans (congrArg List.reverse hl₀).symm) (fun s u => by
      rcases fiberOrderIso_merge_eq_or_eq β t ht s with h | h <;> rcases fiberOrderIso_merge_eq_or_eq β t ht u with h' | h' <;> simp only [h, h'] <;> linarith)
  let F : ∀ i, StandardModuleDatum₂ (Fintype.card ((coarsenBlocks β (mergeAdjacentIndex β.r t ht) hc sc).B i)) := fun i =>
    ⟨gam β (mergeAdjacentIndex β.r t ht) hc sc i, fun j => a (fiberOrderIso β (mergeAdjacentIndex β.r t ht) i j).1, fun j => ε (fiberOrderIso β (mergeAdjacentIndex β.r t ht) i j).1⟩
  let F' := Function.update F (iz β t ht) ⟨γ₂, a₂, ε₂⟩
  have hCF : ∀ i, Card (F' i).1 (F' i).2.1 := fun i => by
    by_cases hi : i = iz β t ht
    · subst hi
      rw [show F' (iz β t ht) = ⟨γ₂, a₂, ε₂⟩ from Function.update_self _ _ _]; exact hC₂
    · rw [show F' i = F i from Function.update_of_ne hi _ _]; exact gam_Card β (mergeAdjacentIndex β.r t ht) hc sc a hC i
  have hQ := (hF.2 ℝ n).2.2 (coarsenBlocks β (mergeAdjacentIndex β.r t ht) hc sc) _ (omO β (mergeAdjacentIndex β.r t ht) hc sc)
    (fun i => realStandardModule (F i).1 (F i).2.1 (F i).2.2) (fun i => realStandardModule (F' i).1 (F' i).2.1 (F' i).2.2) (fun i => by
      refine ⟨isGK_stdR _ _ _, isGK_stdR _ _ _, ?_⟩
      by_cases hi : i = iz β t ht
      · subst hi
        rw [show F' (iz β t ht) = ⟨γ₂, a₂, ε₂⟩ from Function.update_self _ _ _]; exact hTw
      · rw [show F' i = F i from Function.update_of_ne hi _ _]
        exact hF.1 _ _ _ _ _ (gam_Card β (mergeAdjacentIndex β.r t ht) hc sc a hC i))
  obtain ⟨γ'', a'', ε'', hC'', hl'', he''⟩ := ind_list induction_in_stages (coarsenBlocks β (mergeAdjacentIndex β.r t ht) hc sc) _ (omO β (mergeAdjacentIndex β.r t ht) hc sc)
    (fun i => (F' i).1) (fun i => (F' i).2.1) (fun i => (F' i).2.2) hCF
  have hla : List.ofFn a'' = List.ofFn (a ∘ Equiv.swap (tz β t ht) (tz1 β t ht)) := by
    have h1 := congrArg (List.map Prod.fst) hl''
    simp only [List.map_ofFn, List.map_flatten, Function.comp_def] at h1
    rw [h1, ← flatten_update_eq_ofFn_comp_swap β t ht a]
    refine congrArg List.flatten (congrArg List.ofFn (funext fun i => ?_))
    rw [← hl₂]
    exact Function.apply_update (fun i (x : StandardModuleDatum₂ _) => List.ofFn x.2.1) F (iz β t ht) _ i
  refine ⟨γ'', a'', ε'', hC'', hla, ?_⟩
  rw [← he'', ← hP]; exact hQ

end InducedModule.SimpleModuleMaps
end
end
section
open Matrix MeasureTheory
set_option linter.unusedVariables false
noncomputable section
namespace InducedModule.SimpleModuleMaps
open AutomorphicRepresentationsGL AutomorphicRepresentationsGL.BadulescuRenardClassification
open InducedModule.StandardModuleBlocks

variable {n : ℕ}

abbrev RealParameterDatum := SymmetricPowerDeduction.RI × ℝ

def Reach (n : ℕ) (l' l : List RealParameterDatum) : Prop := ∀ (β : SymplecticTransfer.Blocks n) (a : Fin β.r → RealParameterDatum) (ε : Fin β.r → ℕ), Card β a →
  List.ofFn a = l → ∃ (γ : SymplecticTransfer.Blocks n) (a' : Fin γ.r → RealParameterDatum) (ε' : Fin γ.r → ℕ), Card γ a' ∧ List.ofFn a' = l' ∧
    Onto (realStandardModule γ a' ε') (realStandardModule β a ε)

theorem reach_refl (hF : DiscreteSeriesSignFlip) (l : List RealParameterDatum) : Reach n l l := fun β a ε hC hl => ⟨β, a, ε, hC, hl, hF.1 n β a ε ε hC⟩

theorem reach_trans (hF : DiscreteSeriesSignFlip) {l l' l'' : List RealParameterDatum} (h1 : Reach n l'' l') (h2 : Reach n l' l) : Reach n l'' l :=
  fun β a ε hC hl => by
    obtain ⟨γ, a', ε', hC', hl', ho⟩ := h2 β a ε hC hl
    obtain ⟨γ₂, a₂, ε₂, hC₂, hl₂, ho₂⟩ := h1 γ a' ε' hC' hl'
    exact ⟨γ₂, a₂, ε₂, hC₂, hl₂, (hF.2 ℝ n).1 _ _ _ ho₂ ho⟩

theorem swap_list {X : Type} {r : ℕ} (pre suf : List X) (x y : X) (a : Fin r → X)
    (hl : List.ofFn a = pre ++ x :: y :: suf) : ∃ ht : pre.length + 1 < r, a ⟨pre.length, by omega⟩ = x ∧
      a ⟨pre.length + 1, ht⟩ = y ∧
      List.ofFn (a ∘ Equiv.swap ⟨pre.length, by omega⟩ ⟨pre.length + 1, ht⟩) = pre ++ y :: x :: suf := by
  have hr : r = pre.length + (suf.length + 2) := by simpa [add_comm, add_left_comm, add_assoc] using congrArg List.length hl
  have ht : pre.length + 1 < r := by omega
  have ga : ∀ i (hi : i < r), a ⟨i, hi⟩ = (pre ++ x :: y :: suf)[i]'(by simp; omega) := fun i hi => by
    have := List.getElem_of_eq hl (i := i) (by simpa using hi)
    simpa using this
  have e1 : a ⟨pre.length, by omega⟩ = x := (ga _ _).trans (by simp)
  have e2 : a ⟨pre.length + 1, ht⟩ = y := (ga _ _).trans (by simp)
  refine ⟨ht, e1, e2, List.ext_getElem (by simp; omega) fun i h1 h2 => ?_⟩
  have hi : i < r := by simpa using h1
  simp only [List.getElem_ofFn, Function.comp]
  rcases lt_trichotomy i pre.length with h | rfl | h
  · rw [Equiv.swap_apply_of_ne_of_ne (by simp [Fin.ext_iff]; omega) (by simp [Fin.ext_iff]; omega), ga i hi,
      List.getElem_append_left h, List.getElem_append_left h]
  · simp [e2]
  · rcases Nat.lt_or_ge (pre.length + 1) i with h' | h'
    · obtain ⟨k, rfl⟩ : ∃ k, i = pre.length + (k + 2) := ⟨i - pre.length - 2, by omega⟩
      rw [Equiv.swap_apply_of_ne_of_ne (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff]), ga _ hi]
      simp
    · obtain rfl : i = pre.length + 1 := by omega
      simp [e1]

theorem reach_swap (hF : DiscreteSeriesSignFlip) (hW : TwoBlockExchange) (pre suf : List RealParameterDatum) (x y : RealParameterDatum) (h1 : x.2 < y.2 + 1) (h2 : y.2 < x.2 + 1) :
    Reach n (pre ++ y :: x :: suf) (pre ++ x :: y :: suf) := fun β a ε hC hl => by
  obtain ⟨ht, e1, e2, e3⟩ := swap_list pre suf x y a hl
  obtain ⟨γ, a'', ε'', hC'', hla, ho⟩ := swap_step hF hW β a ε hC pre.length ht
    (show (a ⟨pre.length, by omega⟩).2 < (a ⟨pre.length + 1, ht⟩).2 + 1 by rw [e1, e2]; exact h1)
    (show (a ⟨pre.length + 1, ht⟩).2 < (a ⟨pre.length, by omega⟩).2 + 1 by rw [e1, e2]; exact h2)
  exact ⟨γ, a'', ε'', hC'', hla.trans e3, ho⟩

theorem reach_move (hF : DiscreteSeriesSignFlip) (hW : TwoBlockExchange) (y : RealParameterDatum) (q p pre : List RealParameterDatum) (hg : ∀ u ∈ p, u.2 < y.2 + 1 ∧ y.2 < u.2 + 1) :
    Reach n (pre ++ y :: (p ++ q)) (pre ++ (p ++ y :: q)) := by
  induction p generalizing pre with
  | nil => exact reach_refl hF _
  | cons u p ih =>
    have h1 := ih (pre ++ [u]) (fun v hv => hg v (List.mem_cons_of_mem _ hv))
    have hu := hg u List.mem_cons_self
    have h2 := reach_swap (n := n) hF hW pre (p ++ q) u y hu.1 hu.2
    have e1 : pre ++ (u :: p ++ y :: q) = (pre ++ [u]) ++ (p ++ y :: q) := by simp
    have e2 : (pre ++ [u]) ++ y :: (p ++ q) = pre ++ u :: y :: (p ++ q) := by simp
    have e3 : pre ++ y :: (u :: p ++ q) = pre ++ y :: u :: (p ++ q) := by simp
    rw [e1, e3]; rw [e2] at h1
    exact reach_trans hF h2 h1

theorem reach_perm (hF : DiscreteSeriesSignFlip) (hW : TwoBlockExchange) {l₁ l₂ : List RealParameterDatum} (h : l₁.Perm l₂) :
    (∀ u ∈ l₁, ∀ v ∈ l₁, u.2 < v.2 + 1) → ∀ pre, Reach n (pre ++ l₂) (pre ++ l₁) := by
  induction h with
  | nil => exact fun _ pre => reach_refl hF _
  | cons x _ ih =>
    intro hg pre
    have := ih (fun u hu v hv => hg u (List.mem_cons_of_mem _ hu) v (List.mem_cons_of_mem _ hv)) (pre ++ [x])
    simpa using this
  | swap x y l =>
    intro hg pre
    exact reach_swap hF hW pre l y x (hg _ (by simp) _ (by simp)) (hg _ (by simp) _ (by simp))
  | trans h1 _ ih1 ih2 =>
    intro hg pre
    exact reach_trans hF (ih2 (fun u hu v hv => hg u (h1.mem_iff.2 hu) v (h1.mem_iff.2 hv)) pre) (ih1 hg pre)

theorem reach_sorted (hF : DiscreteSeriesSignFlip) (hW : TwoBlockExchange) (l' : List RealParameterDatum) : ∀ (l pre : List RealParameterDatum), l.Perm l' →
    l.Pairwise (fun u v => v.2 ≤ u.2) → l'.Pairwise (fun u v => v.2 ≤ u.2) → Reach n (pre ++ l') (pre ++ l) := by
  induction l' with
  | nil =>
    intro l pre hp _ _
    obtain rfl := List.perm_nil.1 hp
    exact reach_refl hF _
  | cons y l' ih =>
    intro l pre hp hs hs'
    have hy : y ∈ l := hp.mem_iff.2 List.mem_cons_self
    obtain ⟨p, q, rfl⟩ := List.append_of_mem hy
    have hs2 := List.pairwise_cons.1 hs'
    have hs3 := (List.pairwise_append.1 hs).2.2
    have hg : ∀ u ∈ p, u.2 < y.2 + 1 ∧ y.2 < u.2 + 1 := fun u hu => by
      have h1 : y.2 ≤ u.2 := hs3 u hu y List.mem_cons_self
      have h2 : u.2 ≤ y.2 := by
        have : u ∈ y :: l' := hp.mem_iff.1 (by simp [hu])
        rcases List.mem_cons.1 this with rfl | h
        · exact le_rfl
        · exact hs2.1 u h
      constructor <;> linarith
    have hmv := reach_move (n := n) hF hW y q p pre hg
    have hp' : (p ++ q).Perm l' := List.Perm.cons_inv (List.perm_middle.symm.trans hp)
    have hih := ih (p ++ q) (pre ++ [y]) hp'
      (hs.sublist (List.Sublist.append_left (List.sublist_cons_self y q) p)) hs2.2
    have e1 : (pre ++ [y]) ++ l' = pre ++ y :: l' := by simp
    have e2 : (pre ++ [y]) ++ (p ++ q) = pre ++ y :: (p ++ q) := by simp
    rw [e1, e2] at hih
    exact reach_trans hF hih hmv

end InducedModule.SimpleModuleMaps

namespace InducedModule
open InducedModule.SimpleModuleMaps
open AutomorphicRepresentationsGL AutomorphicRepresentationsGL.BadulescuRenardClassification

theorem blockExchangeOntoImplication_holds : BlockExchangeOntoImplication := by
  intro hF hW n β β' a ε a' ε' hC hC' hm hc
  have hp : (List.ofFn a).Perm (List.ofFn a') := by
    rw [Fin.univ_val_map, Fin.univ_val_map] at hm; exact Multiset.coe_eq_coe.1 hm
  have hr : Reach n (List.ofFn a') (List.ofFn a) := by
    rcases hc with hb | ⟨h1, h2⟩
    · exact reach_perm hF hW hp (fun u hu v hv => by
        obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hu
        obtain ⟨j, rfl⟩ := List.mem_ofFn.1 hv
        exact hb i j) []
    · exact reach_sorted hF hW _ _ [] hp (List.pairwise_ofFn.2 fun i j h => h1 h.le)
        (List.pairwise_ofFn.2 fun i j h => h2 h.le)
  obtain ⟨γ, a₂, ε₂, hC₂, hl₂, ho⟩ := hr β a ε hC rfl
  obtain ⟨ε₃, e⟩ := same_std hC' hC₂ hl₂.symm ε'
  rw [e]
  exact (hF.2 ℝ n).1 _ _ _ (hF.1 n γ a₂ ε₂ ε₃ hC₂) ho

end InducedModule

end
end
