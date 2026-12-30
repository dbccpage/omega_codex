import Gln.ArtinConjecture.GaloisFields.Statements.LocalConstants.BrauerOrthogonality
import Gln.Functoriality.Statements.Assembly.LocalLanglands.Part01
import Gln.Functoriality.Statements.AutomorphicForms.LocalGlobal.CompletionModels
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
open NumberField Matrix IsDedekindDomain
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.StrongArtinFromAutomorphy
open DworkFamily.St (Qb Fld AbsGaloisRat)
open LocalCorrespondence (lf)
variable {k : Fld} [NumberField k] {n : ℕ}

theorem weil_group_le_galois_group (P : Ideal CharactersWithLocalConditions.Zb) : WeilDeligneTheory.WW k P ≤ CharactersWithLocalConditions.Gal k :=
  (Subgroup.closure_le _).2 fun _ h => h.1

def rq (ρ : CharactersWithLocalConditions.Gal k →* Matrix (Fin n) (Fin n) ℂ) : AbsGaloisRat → GL (Fin n) ℂ :=
  fun g => if h : g ∈ CharactersWithLocalConditions.Gal k then ρ.toHomUnits ⟨g, h⟩ else 1

theorem val_extended_rep_eq (ρ : CharactersWithLocalConditions.Gal k →* Matrix (Fin n) (Fin n) ℂ) (g : CharactersWithLocalConditions.Gal k) : (rq ρ g.1).val = ρ g := by
  simp [rq]

theorem artinRep_rq₂ (ρ : CharactersWithLocalConditions.Gal k →* Matrix (Fin n) (Fin n) ℂ) (hc : Continuous ρ) : ArtinGalois.Aut.ArtinRep k (rq ρ) := by
  refine ⟨fun a ha b hb => ?_, ?_⟩
  · ext1
    rw [Units.val_mul]
    exact ((val_extended_rep_eq ρ (⟨a, ha⟩ * ⟨b, hb⟩)).trans (map_mul ρ _ _)).trans
      (congrArg₂ (· * ·) (val_extended_rep_eq ρ ⟨a, ha⟩).symm (val_extended_rep_eq ρ ⟨b, hb⟩).symm)
  · rw [continuousOn_iff_continuous_domRestrict]
    exact hc.congr fun g => (val_extended_rep_eq ρ g).symm

theorem artinIrr_rq₂ (ρ : CharactersWithLocalConditions.Gal k →* Matrix (Fin n) (Fin n) ℂ) (h : WeilDeligneTheory.Irred ρ) : ArtinGalois.Aut.ArtinIrr k (rq ρ) :=
  ⟨h.1, fun W hW => h.2 W fun g v hv => val_extended_rep_eq ρ g ▸ hW g.1 g.2 v hv⟩

def wd (ρ : CharactersWithLocalConditions.Gal k →* Matrix (Fin n) (Fin n) ℂ) (E : CharactersWithLocalConditions.Fld) (hf : FiniteDimensional ℚ E)
    (hE : ∀ g : CharactersWithLocalConditions.Gal k, (g : CharactersWithLocalConditions.G) ∈ CharactersWithLocalConditions.Gal E → ρ g = 1) (P : Ideal CharactersWithLocalConditions.Zb) : WeilDeligneTheory.WeilDeligneRep₂ k P ℂ n where
  ρ := ρ.comp (Subgroup.inclusion (weil_group_le_galois_group P))
  N := 0
  smooth := ⟨E, hf, fun g _ hg => hE (Subgroup.inclusion (weil_group_le_galois_group P) g) hg⟩
  nil := IsNilpotent.zero
  rel _ := by simp

theorem K_eq {K : CharactersWithLocalConditions.Fld} {P : Ideal CharactersWithLocalConditions.Zb} (V : WeilDeligneTheory.WeilDeligneRep₂ K P ℂ n) (h : V.N = 0) (j : ℕ) :
    V.K j = if j = 0 then ⊤ else ⊥ := by
  cases j <;> simp [WeilDeligneTheory.WeilDeligneRep₂.K, h]

theorem trOn_top (A : Matrix (Fin n) (Fin n) ℂ) : WeilDeligneTheory.trOn A ⊤ = A.trace := by
  rw [WeilDeligneTheory.trOn, dif_pos (show ∀ v ∈ (⊤ : Submodule ℂ (Fin n → ℂ)), A.mulVecLin v ∈ (⊤ : Submodule ℂ (Fin n → ℂ)) from
    fun _ _ => trivial), ← Matrix.trace_toLin'_eq,
    ← LinearMap.trace_conj' _ Submodule.topEquiv]
  congr 1

theorem trOn_bot (A : Matrix (Fin n) (Fin n) ℂ) : WeilDeligneTheory.trOn A ⊥ = 0 := by
  unfold WeilDeligneTheory.trOn
  split
  · rename_i h
    rw [Subsingleton.elim (A.mulVecLin.restrict h) 0, map_zero]
  · rfl

theorem par_congr {K : CharactersWithLocalConditions.Fld} {P : Ideal CharactersWithLocalConditions.Zb} (V V' : WeilDeligneTheory.WeilDeligneRep₂ K P ℂ n) (h : V.N = 0) (h' : V'.N = 0)
    (ht : ∀ w, (V.ρ w).trace = (V'.ρ w).trace) : V.par = V'.par := by
  have hp : ∀ j, V.prim j = V'.prim j := fun j => by
    unfold WeilDeligneTheory.WeilDeligneRep₂.prim
    congr 1
    funext w
    rw [K_eq V h, K_eq V h, K_eq V' h', K_eq V' h']
    cases j <;> simp [trOn_top, trOn_bot, ht]
  unfold WeilDeligneTheory.WeilDeligneRep₂.par
  simp only [hp]

theorem par_model {x : LocalCorrespondence.LF} (M : LocalCorrespondence.LocalFieldModel x) (pt : WeilDeligneTheory.Pt) (hp : M.pt = pt) (V : LocalCorrespondence.WD x n)
    (V' : WeilDeligneTheory.WeilDeligneRep₂ pt.k pt.P ℂ n) (h : V.N = 0) (h' : V'.N = 0)
    (ht : ∀ (w : x.W) (g : pt.W), (g : CharactersWithLocalConditions.G) = M.θ w → (V.ρ w).trace = (V'.ρ g).trace) :
    hp ▸ M.par V = V'.par := by
  subst hp
  refine par_congr (M.fl V) V' h h' fun g => ?_
  have := ht (M.θ.symm g) g (by rw [MulEquiv.apply_symm_apply])
  exact this

theorem fin_key {m : ℕ} (ρ : CharactersWithLocalConditions.Gal k →* Matrix (Fin m) (Fin m) ℂ) (E : CharactersWithLocalConditions.Fld) (hf : FiniteDimensional ℚ E)
    (hE : ∀ g : CharactersWithLocalConditions.Gal k, (g : CharactersWithLocalConditions.G) ∈ CharactersWithLocalConditions.Gal E → ρ g = 1) (A : ∀ v : RamanujanSelberg.Pl k, LocalCorrespondence.WD (lf v) m)
    (hA : ∀ (v : RamanujanSelberg.Pl k) (i : Qb →+* (lf v).Kb), RegularReciprocity.St.Over v i → (A v).N = 0 ∧
      ∀ w g, RegularReciprocity.St.IsWeilGroupImage i w g → (A v).tr w = (rq ρ g).val.trace)
    (U : ∀ v : RamanujanSelberg.Pl k, LocalCorrespondence.WD (lf v) m) (hU : ∀ v, (A v).Iso (U v)) (φ : ∀ u : RamanujanSelberg.Pl k, WeilDeligneTheory.Par (WeilDeligneTheory.ptV k u))
    (hφ : ∀ v, WeilDeligneDictionary.FinPar (RingEquiv.refl k) v (U v) (φ (AutomorphicRepresentationsGL.plE (RingEquiv.refl k) v))) (u : RamanujanSelberg.Pl k) :
    φ u = (wd ρ E hf hE (WeilDeligneTheory.ptV k u).P).par := by
  obtain ⟨v, rfl⟩ : ∃ v, AutomorphicRepresentationsGL.plE (RingEquiv.refl k) v = u := (AutomorphicRepresentationsGL.plE (RingEquiv.refl k)).surjective u
  obtain ⟨M, hp, hx⟩ := WeilDeligneDictionary.gMod LocalCorrespondence.Fin0.modelExistsAtPoint_holds k k (RingEquiv.refl k) v
  have hk : M.pt.k = k := congrArg WeilDeligneTheory.Pt.k hp
  obtain ⟨hN, htr⟩ := hA v M.ι fun b => by
    have := M.alg ⟨b.1, hk.symm ▸ b.2⟩
    rw [hx ⟨b.1, hk.symm ▸ b.2⟩ b rfl] at this
    exact this
  obtain ⟨X, hXN, hXρ⟩ := hU v
  rw [← hφ v M hp hx]
  refine par_model M _ hp (U v) (wd ρ E hf hE _) ?_ rfl fun w g hg => ?_
  · rw [hN, mul_zero] at hXN
    simpa using congrArg (· * (X⁻¹).val) hXN
  · have e : (U v).ρ w = X.val * (A v).ρ w * (X⁻¹).val := by rw [← hXρ, mul_assoc, Units.mul_inv, mul_one]
    rw [e, Matrix.trace_units_conj]
    refine (htr w g.1 ?_).trans ?_
    · intro z
      rw [hg]
      exact M.eq w z
    · exact congrArg Matrix.trace (val_extended_rep_eq ρ (Subgroup.inclusion (weil_group_le_galois_group _) g))

end ArtinGaloisProofs.StrongArtinFromAutomorphy
end
