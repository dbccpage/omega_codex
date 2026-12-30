import Gln.ArtinConjecture.AllFields.Complexes.ZetaOperator.BocksteinCap.WordCocycle
import Gln.ArtinConjecture.AllFields.Complexes.ZetaOperator.AmalgamChangeOfRings
import Gln.ArtinConjecture.AllFields.Complexes.ZetaOperator.AmalgamBasic
import Gln.ArtinConjecture.AllFields.Complexes.OrdinaryChains.Epsilon
noncomputable section
open scoped Classical
namespace ArtinAllFields.Zeta.BocksteinCap
open Matrix Ch ArtinAllFields.Cx AmalgamFibre
variable {p n q r : ℕ} [Fact p.Prime] {K R : Type} [Field K] [NumberField K] [CommRing R] [Algebra ℤ_[p] R] {X : Side p K} {S : Set (Pl K)}
  {σ : Fin (r + 1)} {τ : Fin (r + 1) → Chr q K} {H : Hyp n R X S} {a : GA K n × GA K 1}

variable (n R S σ τ) in
def wd (η : List (CyclicPatchedModules.Cap r)) (s : List (AmalgamVertex n K)) : R := wordCo S σ τ η (s.map AmalgamVertex.u)

theorem wd_move (η : List (CyclicPatchedModules.Cap r)) (g : Aff n K) (s) : wd n R S σ τ η (List.map (AmalgamVertex.move g) s) = wd n R S σ τ η s := by
  rw [wd, wd, ← wordCo_mul g.m.2 η (s.map AmalgamVertex.u), List.map_map, List.map_map]; rfl

theorem wd_closed (c : IsCyc R q) (η : List (CyclicPatchedModules.Cap r)) (s) : cob (wd n R S σ τ η) s = 0 :=
  (ArtinSoluble.Z.K.cob_map AmalgamVertex.u (fun s => (wordCo S σ τ η s : R)) s).symm.trans (wordCo_closed c η _)

variable (σ τ H a) in
theorem inv_mir_one_wd (η : List (CyclicPatchedModules.Cap r)) : Inv (H.mir 1 a .univ) (wd n R S σ τ η) := ⟨ParabolicAmalgam.mir_system_valid, fun g => wd_move η g.1⟩

variable (c : IsCyc R q) (sm : ∀ i, IsLocallyConstant (τ i ∘ part S)) (h : H.Ok 1) (red : ∀ i, IsRed R q (H.red (τ i) .univ))
  {cap : CyclicPatchedModules.Cap r → Module.End R (H.high 1 .univ).Ch} (bock : ∀ i, IsIteratedBockstein R q (H.red (τ (i.getD σ)) .univ) (len i) (cap i))
include c sm h red bock

variable (a) in
theorem cap_letter (i) : Htpy R (-len i) (cap i ∘ H.mirrorChainMap 1 a .univ _) (H.mirrorChainMap 1 a .univ _ ∘ cp _ (len i) (wd n R S σ τ [i])) := by
  have := neZero c
  refine bockstein_comp_htpy_cap_product (Φ' := (H.ext q).mir (univ R (τ (i.getD σ))) a .univ) (red _) c (bock i) (by unfold len; split <;> omega) (inv_mir_one_wd σ τ H a [i])
    ParabolicAmalgam.mir_system_valid (post _ (H.upW q)) (fun g => τ (i.getD σ) (toH S g.1.m.2)) (fun x => τ (i.getD σ) (toH S x.u)) rfl (by simp)
    (fun g F => funext fun z => ?_) (fun _ _ => sub_up) (fun _ _ m => vanish_comp (H.upW q) m) (fun s l => ?_)
    (isHom_mirrorChainMap (admissible_ext_univ h (sm _)) a .univ .univ).2 (isHom_mirrorChainMap h a .univ .univ).2 fun s F m => ?_
  · rw [Hyp.mir_ρ, wt_up, mul_smul]
    exact congrArg (fun w : (H.ext q).W => MonoidAlgebra.of R _ (τ (i.getD σ) (toH S g.1.m.2)) • w) ((H.upW q).map_smulₛₗ _ _)
  · rw [wd, wordCo_letter i _ (by simpa using l), List.map_map]; rfl
  · rw [red_mirrorChainMap h (sm _)]
    exact congrArg _ ((isChange_downW_ext_mir.of (sub_up m)).trans (congrArg _ (funext fun z => down_up (F z))))

variable (a) in
theorem cap_word (η : List (CyclicPatchedModules.Cap r)) : IsHom (-(η.map len).sum) (η.map cap).prod ∧
    Htpy R (-(η.map len).sum) ((η.map cap).prod ∘ H.mirrorChainMap 1 a .univ _) (H.mirrorChainMap 1 a .univ _ ∘ cp _ (η.map len).sum (wd n R S σ τ η)) := by
  have v := inv_mir_one_wd σ τ H a
  induction η with
  | nil =>
    have : cp (H.mir 1 a .univ) 0 (wd n R S σ τ []) = .id := Sys.hom_ext fun s ne F m => by
      rw [cp, ((v []).isCo 0).desc_of m]
      simp [capCo, aw, List.drop_length_sub_one ne, wd, wordCo]
    exact ⟨.id, .of_eq fun x => by simp [this]⟩
  | cons i η ih =>
    have k := (red _).isHom_of_isIteratedBockstein c (bock i)
    simp only [List.map_cons, List.sum_cons, List.prod_cons]
    rw [← (v [i]).cp_mul_cp (v η) (v (i :: η)) fun s => by rw [wd, wordCo_cons]; simp [wd]]
    exact ⟨(k.comp ih.1).cast (by omega), .trans ((ih.2.left k).cast (by omega))
      (((cap_letter a c sm h red bock i).right ((v η).isHom (g := (η.map len).sum) (wd_closed c η))).cast (by omega))⟩

theorem cap_sweep (κ : X.KroneckerData R) {η} (hη : CyclicPatchedModules.deg η = r) {Γ : Subgroup (grp X S a)} {ζ} (hζ : IsCycles (R := R) X S 1 a Γ (deg K * n + r : ℕ) ζ) :
    ∃ ζ', IsCycles X S 1 a Γ (deg K * n : ℕ) ζ' ∧
      Htpy R (deg K * n : ℕ) ((η.map cap).prod ∘ H.mirrorChainMap 1 a .univ _ ∘ H.sweep 1 a .univ Γ ζ) (H.mirrorChainMap 1 a .univ _ ∘ H.sweep 1 a .univ Γ ζ') ∧
      ∀ j a₁, SubLat S a₁ a.1 → Sys.desc _ (val S (a₁, a.2) κ) (ζ' [j]) = num S a σ τ κ η a₁ (ζ [j]) := by
  have w := (cap_word a c sm h red bock η).2
  rw [Nat.cast_injective ((deg_eq η).symm.trans hη)] at w
  have v : Inv (cover X S 1 a .univ) (wd n R S σ τ η) := ⟨ParabolicAmalgam.cover_valid, fun g => wd_move η g.1.1⟩
  have hom := v.isHom (g := r) (wd_closed c η)
  have cy : IsCycles X S 1 a Γ (deg K * n : ℕ) fun s => cp _ r (wd n R S σ τ η) (ζ s) := by
    refine ⟨hζ.levi, by rw [hζ.nil, map_zero], fun s => ?_, fun s => v.mem_chainsOnVertices (hζ.mem s), fun g m s => ?_, fun s => ?_⟩
    · have := hom.deg (hζ.deg s)
      rwa [Nat.cast_add, ← add_assoc, add_neg_cancel_right] at this
    · obtain ⟨_, k⟩ := (ParabolicAmalgam.uni_valid (R := R) (χ := 1) (T := .univ)).isMap_deck (fibGrp X S a).subtype
        (by rw [Subgroup.range_subtype]; exact MonoidHom.normal_ker _) g
      rw [hζ.eqv g m]
      exact (v.map_scalarCapProduct v k (wd_move η g.1) _).symm
    · rw [hom.comm, hζ.closed, ArtinSoluble.Z.K.map_cob]
  refine ⟨_, cy, ?_, fun j a₁ le => ?_⟩
  · have : H.sweep 1 a .univ Γ (fun s => cp _ r (wd n R S σ τ η) (ζ s)) = cp _ r (wd n R S σ τ η) ∘ₗ H.sweep 1 a .univ Γ ζ :=
      Sys.hom_ext fun s _ f m => by
        rw [LinearMap.comp_apply, Hyp.sweep, Hyp.sweep, (ParabolicAmalgam.isCo_sweep cy.nil cy.mem cy.eqv).desc_of m, (ParabolicAmalgam.isCo_sweep hζ.nil hζ.mem hζ.eqv).desc_of m]
        exact v.map_scalarCapProduct (inv_mir_one_wd σ τ H a η) (ParabolicAmalgam.isMap_tmul m) (by simp) _
    rw [this]
    exact (w.right (H.isHom_sweep 1 a h.lev hζ).2).cast (by omega)
  · obtain ⟨co, cl⟩ := val_cocycle a .univ κ h.lev le
    exact v.comm (wd_closed c η) co cl (X.even_deg.mul_right n) (by simpa using hζ.deg [j]) (by simp [hζ.closed, ArtinSoluble.Z.K.cob_cons, hζ.nil])

end ArtinAllFields.Zeta.BocksteinCap
