import Gln.Functoriality.SmallRank.GaloisRepresentations.AutomorphyLifting.SmoothPoints
import Gln.Functoriality.SmallRank.AutomorphicForms.InductionCuspidality.TensorReducibility
import Gln.Functoriality.SmallRank.GaloisRepresentations.HarrisTrick.Induction
import Gln.Functoriality.SmallRank.GaloisRepresentations.AttachedRepresentations.Main

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing NumberField
open AutomorphicRepresentationsGL (Cusp Hecke)
open AutomorphicTensorProduct (cf)
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace AutomorphyLifting.T
open PolarisedDeformation AutomorphyLifting.CommutingMatrixReducibility

lemma hom_of {l : ℕ} [Fact l.Prime] {H : Subgroup G} {θ : G → (Ol l)ˣ} (h : IsHom H (c1 θ)) : IsHom H θ :=
  fun a ha b hb => Units.ext (by
    have := congrArg (fun X : GL (Fin 1) (Ol l) => X.val 0 0) (h a ha b hb)
    simpa [Matrix.mul_apply, TensorProductLifting.diagonalCharacters_val₂] using this)

theorem cyclicStepInduction_of_baseChange_exists (I : PolarisedDeformation.IsobaricInputs) (hAt : PolarisedDeformation.K.At) (hUp : PolarisedDeformation.K.Up) (hLo : PolarisedDeformation.K.Lo) (hBc : PolarisedDeformation.K.BaseChangeExistsAlongTower) : AutomorphyLifting.T.CyclicStepInduction := by
  intro l n c d e _ L M _ _ σ ι e' w θ W χ A ρ har st fil hn hcsd hatt hee hinf hsph irrM irrT
  have S : da.Sp := ⟨I.smo, I.glob, I.exp, I.wops, I.p1, I.locN, I.bc, I.ai, I.locS, I.locBC, I.inf⟩
  have tLM : FieldTower₃ L M := .single ⟨d, st⟩
  have fdL := har.fdL
  have le : L ≤ M := har.le
  have N := da.nor_of_step st
  have hAu : A.Unitary := hcsd.1
  have h1 : ∀ j, σ j ∈ Gal L := fun j => (har.mem j).1
  have h2 := har.rep
  obtain ⟨A₁, uA₁, b1⟩ := hBc l n L M ι A e ρ hn tLM hAu hatt irrM
  have att1 : IsAttachedIntegerExponent A₁ ι e ρ := ((hAt l n L ι A e ρ hn hAu hatt).1 M A₁ le).1 b1
  have UA1 := hUp n L M A A₁ fdL tLM hAu uA₁ b1
  have hd : d.Prime := st.2.2.1
  obtain ⟨⟨⟨_, u1⟩, ⟨_, u2⟩⟩, s, σ', η, C⟩ := step_cyc st
  have hs' : s ∉ Gal M := fun q => by
    obtain ⟨ξ, hξ, e₁⟩ := C.hom
    have h0 := (hξ ⟨s, C.mem⟩).2 q
    rw [e₁] at h0
    have : Fact d.Prime := ⟨hd⟩
    exact one_ne_zero (Multiplicative.ofAdd.injective h0)
  have hrs : da.rs M s = σ' := RingEquiv.ext fun x => Subtype.ext ((da.coe_rs_apply N C.mem x).trans (C.res x).symm)
  have sing : ∀ (h : L ≤ M) (hn : 0 < n) (κ : Hecke M) (B : AutomorphicTensorProduct.Isob L), κ.cusp = χ → AutomorphicTensorProduct.Unit B →
      AutomorphicTensorProduct.IsWeakAutomorphicInduction h {cf (A₁.tw κ) hn} B → B.card = 1 := by
    rintro h hn' κ B rfl uB ai
    have uκ : BaseChangeAndInduction.UH κ := κ.unitary_iff.1 fil.conjSelfDual₂.1
    have uΨ := BaseChangeAndInduction.CuspFormLocalComponents₂.tw_unitary A₁ κ uκ uA₁
    have hF := I.desc L M d s σ' η C hd u1 u2
    refine (hF.2.1 _ B (da.unit_one uΨ) uB ai).1 fun e₁ => ?_
    have fix : (A₁.tw κ).cj (da.rs M s) = A₁.tw κ := by
      rw [hrs]
      exact da.cusp_eq_of_isobaric_singleton_eq (hn := hn') e₁
    exact no_fix hAt I.glob hn' ι N le h1 h2 fil.ind C.mem hs' hatt.1 (hom_of fil.att.1.1) uΨ
      (attached_twist_heckeCharacter I.glob hn' att1 fil.att (hom_of fil.att.1.1)) fix irrM irrT
  obtain ⟨B, -, cB, aB, iB, sB⟩ := aiC S fdL tLM N h1 h2 hAu uA₁ fil.conjSelfDual₂.1 b1 sing
  have attB : IsAttachedIntegerExponent B ι (hf (n * c)) (tn ρ W) := by
    have := aB l ι e' θ W fil.att fil.ind fil.rep e ρ hatt
    rwa [hee] at this
  have hwt : B.Wt 0 := by
    refine (kb.weight_zero_iff_arith_progression_one B).2 fun φ => ?_
    obtain ⟨Φ, hΦ⟩ := AutomorphicRepresentationsGL.La.ext_emb φ
    have e1 : rsC L Φ = φ := RingHom.ext hΦ
    obtain ⟨bb, hbb⟩ := fil.inf
    have hb1 : ∀ ψ, χ.inf (rsC M ψ) = {bb ψ} := fun ψ => (hbb ψ).1
    rw [← e1, iB Φ]
    simp_rw [hb1]
    rw [hi.sum_multisetSumset_singleton, (hbb Φ).2, hinf]
  refine ⟨B, ⟨cB (UA1.2.1 hcsd) fil.conjSelfDual₂, hwt⟩, attB, fun P hP => sB P hP (fil.out P hP (by simp)).2.1 fun g _ => ?_⟩
  have hgP := WeilDeligneTheory.max_smul g hP
  exact ⟨(UA1.2.2.2.2.2.2 _).2.1 (hsph _ hgP), (fil.out _ hgP (by simp)).1⟩

end AutomorphyLifting.T
