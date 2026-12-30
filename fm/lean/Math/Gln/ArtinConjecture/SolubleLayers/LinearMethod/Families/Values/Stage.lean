import Gln.ArtinConjecture.SolubleLayers.LinearMethod.ZetaOperator.GaloisCharacters
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.ZetaOperator.GaloisCentralCharacter
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Families.LimitFields.AlgebraicTwists
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.LocalModel.Properties
import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.Zeta.FunctionalEquation.Avatar
import Gln.ArtinConjecture.SolubleLayers.Main.LayerFamilies.Places
noncomputable section
open Filter Topology NumberField
namespace ArtinSoluble.L.Fam.Stage
open Op Loc
open ArtinGalois.Z (FiniteAdeles₈ Under auxiliaryObject₂)
variable {p : ℕ} [Fact p.Prime] {B : Base p} {𝔰 : Source B} {W : Basic} {L : LimitField p} [B.Over L.toSubgroup] {ν : Ch L}
  {S : Set (Place p)} [Fact (IsLevel L.toSubgroup S)] (st : Stage B ν S) {χ : Chars (Cl L.toSubgroup S) ℂ_[p]} {s : Bool}

theorem F₀_le : B.F₀ ≤ st.K := by
  rw [← InfiniteGalois.fixedField_fixingSubgroup st.K]
  exact (IntermediateField.le_iff_le _ _).2 st.le_E₀

instance algebraF₀ : Algebra B.F₀ st.K := (IntermediateField.inclusion st.F₀_le).toAlgebra
instance towerF₀ : IsScalarTower B.F₀ st.K Qb := .of_algebraMap_eq fun _ => rfl
instance totallyComplex : IsTotallyComplex st.K := Hecke.totallyComplex B.toZ st.K st.le_E

variable (𝔰) in
theorem exists_frame : ∃ X : Frame 𝔰.Q st.K fun v : B.PrimesAboveP L => v.K, X.Along st.g :=
  exists_along 𝔰 st.g_E₀ (fun v s => by rw [st.grp, B.fixingSubgroup_fld]; rfl) st.rep

theorem q_notMem (t) : st.q t ∉ st.T := (st.q_good t _ rfl).1
theorem q_char (t) : (st.q t).char ≠ p := fun h => st.q_notMem t (st.lev.2 _ h)

theorem exists_aux : ∃ A : Aux p st.K, above p A.S = st.T ∪ Z.primeOf st.G (st.q false) ∧ Under st.K (st.q true) A.q' :=
  Op.exists_aux st.lev (st.q_char _) (st.q_notMem _) st.q_ne

theorem resDeg_q (t) : Z.resDeg st.G (st.q t) = 1 :=
  Nat.dvd_one.1 (((Main.LayerFamilies.resDeg_spec (k := st.K) (st.frob t)).2 1).1 (by
    rw [pow_one]; exact Subgroup.mem_sup_left ⟨(st.frob t).mem_D, st.φ_mem t⟩))

theorem isFrob (t) : Z.IsFrob st.G (st.q t) (st.φ t) := ⟨st.φ_mem t, _, st.frob t, by simp [st.resDeg_q]⟩

def tw₀ (χ : Chars (Cl L.toSubgroup S) ℂ_[p]) (x : GQ) : ℂ_[p] := χ (st.ρ x)

theorem tw_eq : st.tw χ = st.ν' * st.tw₀ χ := rfl

theorem isChar_mono {G T T'} {ψ : GQ → ℂ_[p]} (h : Z.IsChar G T ψ) (le : T ⊆ T') : Z.IsChar G T' ψ :=
  { h with unr := fun v n => h.unr v (mt (le ·) n) }

theorem isChar_mul {G T} {φ ψ : GQ → ℂ_[p]} (h : Z.IsChar G T φ) (k : Z.IsChar G T ψ) : Z.IsChar G T (φ * ψ) :=
  ⟨h.1.mul k.1, by simp [h.one, k.one], fun a i b j => by simp only [Pi.mul_apply, h.mul a i b j, k.mul a i b j]; ring,
    fun v n i a b => by simp [h.unr v n i a b, k.unr v n i a b]⟩

section
variable (hχ : ∀ x ∈ st.N, χ x = 1)
include hχ

theorem isChar_tw₀ : Z.IsChar st.G st.T (st.tw₀ χ) := by
  let j : _ ⧸ st.N →* ℂ_[p] := (Units.coeHom _).comp (QuotientGroup.lift st.N χ.toMonoidHom hχ)
  have c : Continuous j := Units.continuous_val.comp (continuous_quot_lift _ χ.continuous)
  exact ⟨c.comp_continuousOn st.isChar.cont, (congrArg j st.isChar.one).trans j.map_one,
    fun a i b k => (congrArg j (st.isChar.mul a i b k)).trans (j.map_mul _ _), fun v n i a b => (congrArg j (st.isChar.unr v n i a b)).trans j.map_one⟩

theorem isChar_tw : Z.IsChar st.G .univ (st.tw χ) := isChar_mul st.isChar' (isChar_mono (st.isChar_tw₀ hχ) (Set.subset_univ _))

theorem isChar_tw_unr (h : Z.UnrOut S ν) : Z.IsChar st.G st.T (st.tw χ) := isChar_mul (st.ν_unr h) (st.isChar_tw₀ hχ)

theorem idelic_tw₀ (y) : (idelic st.K (st.tw₀ χ) y : ℂ_[p]) = χ (st.ρ (recip st.K y)) :=
  (idelic_spec (isChar_mono (st.isChar_tw₀ hχ) (Set.subset_univ _))).2 y

theorem idelic_tw : idelic st.K (st.tw χ) = idelic st.K st.ν' * idelic st.K (st.tw₀ χ) := by
  ext y
  rw [ContinuousMonoidHom.mul_apply, Units.val_mul, st.idelic_tw₀ hχ, (idelic_spec st.isChar').2, (idelic_spec (st.isChar_tw hχ)).2]; rfl

end

theorem exists_ray (A : Aux p st.K) : ∃ V : OpenSubgroup (FiniteAdeles₈ st.K)ˣ, ∀ χ : Chars (Cl L.toSubgroup S) ℂ_[p], (∀ x ∈ st.N, χ x = 1) →
    ∀ u ∈ V, idelic st.K (st.tw₀ χ) (part A.S u) = 1 ∧ idelic st.K (st.tw χ) (part A.S u) = 1 := by
  obtain ⟨V, h⟩ := Op.exists_ray A.finite A.sub 1
  obtain ⟨V', h'⟩ := Op.exists_ray A.finite A.sub (idelic st.K st.ν')
  refine ⟨V ⊓ V', fun χ hχ u m => ?_⟩
  have := h (idelic st.K (st.tw₀ χ)) (fun y => by rw [st.idelic_tw₀ hχ]; exact Chars.norm_sub_one_lt χ _) u m.1
  exact ⟨this, by rw [st.idelic_tw hχ, ContinuousMonoidHom.mul_apply, this, h' _ (by simp) u m.2, one_mul]⟩

variable {st} {X : Frame 𝔰.Q st.K fun v : B.PrimesAboveP L => v.K} (hX : X.Along st.g)
include hX

theorem ν_inc (v) : (idelic st.K st.ν').comp (X.inc v) = B.comp v.emb ν := by
  ext u
  exact (hX.idelic_inc st.isChar' v u).trans (st.ν_loc v _ (B.loc L v.emb (art _ u)).2)

theorem tw₀_inc (hχ : ∀ x ∈ st.N, χ x = 1) (v) : (idelic st.K (st.tw₀ χ)).comp (X.inc v) = B.comp v.emb (χ.comp (toCl _ S)) := by
  ext u
  exact (hX.idelic_inc (isChar_mono (st.isChar_tw₀ hχ) (Set.subset_univ _)) v u).trans
    (congrArg (fun x => (QuotientGroup.lift st.N χ.toMonoidHom hχ x).val) (st.ρ_loc v _ (B.loc L v.emb (art _ u)).2))

theorem tw_inc (hχ : ∀ x ∈ st.N, χ x = 1) (v) : (idelic st.K (st.tw χ)).comp (X.inc v) = B.comp v.emb (Fam.tw ν χ) := by
  rw [st.idelic_tw hχ]
  ext1 u
  exact congrArg₂ (· u * · u) (ν_inc hX v) (tw₀_inc hX hχ v)

theorem cen_eq {π : Z.Form} (hG : π.G = st.G) {ω} (h : IsCC B π ω) (v) : st.cen π v = (idelic st.K ω).comp (X.inc v) := by
  have e := hX.idelic_inc (χ := ω) (by have := h.1; rwa [hG] at this) v
  obtain ⟨ω', h', e'⟩ := Classical.epsilon_spec
    (p := fun ϰ : Chars v.Kˣ ℂ_[p] => ∃ ω, IsCC B π ω ∧ ∀ u, (ϰ u : ℂ_[p]) = ω (decompositionEmbedding₂ B (st.g v) (art v.K u))) ⟨(idelic st.K ω).comp (X.inc v), ω, h, e⟩
  ext u
  exact (e' u).trans ((LimitFieldTwists.cc_unique h' h _ (hG.ge ((st.grp v _).2 (B.loc L v.emb (art _ u)).2))).trans (e u).symm)

theorem posOn_of_crit (hW : 0 < W.κ) {ψ k} (h : HasWt B st.G ψ k) (hk : Crit B W s k) (v : B.PrimesAboveP L) :
    (𝔰.F v.K).PosOn s (𝔰.𝒱 W) ((idelic st.K ψ).comp (X.inc v)) := by
  choose a ha using fun σ => (CentralCharacterReciprocity.exists_aut st.K Qb.toC (X.emb ⟨v, σ⟩) (Subsingleton.elim ..)).imp fun _ e => hX.wt_eq h e
  refine ⟨(isAlg_of_wt fun σ => (ha σ).1).1, fun i => ?_⟩
  have := hk.1 _ ((ha _).2.trans ((𝔰.F v.K).side_emb s i))
  rw [integerWeights_eq_of_wt_eq (ha _).1, (𝔰.basic W hW).low]; omega

theorem posOn (hW : 0 < W.κ) (h : st.Adm W s χ) (v : B.PrimesAboveP L) : (𝔰.F v.K).PosOn s (𝔰.𝒱 W) (B.comp v.emb (Fam.tw ν χ)) := by
  obtain ⟨hχ, k, h, hk⟩ := h
  rw [← tw_inc hX hχ]; exact posOn_of_crit hX hW h hk v

end ArtinSoluble.L.Fam.Stage
