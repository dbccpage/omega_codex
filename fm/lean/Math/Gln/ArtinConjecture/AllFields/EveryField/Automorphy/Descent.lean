import Gln.ArtinConjecture.AllFields.EveryField.Automorphy.Statement
import Gln.ArtinConjecture.AllFields.EveryField.Automorphy.Descent.TowerDatum
import Gln.ArtinConjecture.AllFields.EveryField.Automorphy.Descent.CyclicDescent
noncomputable section
namespace ArtinAllFields.EF.EveryFieldAutomorphy
open ArtinSoluble ArtinSoluble.L NumberField
variable {p : ℕ} [Fact p.Prime] {C : Const p} {M k k' K : DworkFamily.St.Fld} [NumberField M] [NumberField k] [IsCMField k] [NumberField k'] [NumberField K] {w : ℕ}

theorem matched (mid : AutomorphyBeforeDescent p) (hk : IsGround C k) (su : Suits p M k k') (hp : p < C.N) (hw : 2 * (p ^ 2 - 1) ∣ w)
    (path : ∀ 𝒦₁ V, KPlain 𝒦₁ → Unbroken C w 𝒦₁ V → IsLiftQ (fun s : 𝒦₁.fixingSubgroup => (V s).val) →
      ∃ 𝒦₂, IsGaloisTower₂ 𝒦₁ 𝒦₂ ∧ Plain 𝒦₂ ∧ ∀ 𝒦 ≥ 𝒦₂, ∀ [FiniteDimensional ℚ_[p] 𝒦], Reaches C 𝒦 w fun s => (V s).val)
    {ι : PadicAlgCl p ≃+* ℂ} (hι : ∀ a, C.B.ι (ι a) = a) {r} (el : Eligible C k w r) (pu : Pure ι k r) (ge : k' ≤ K) (le : K ≤ M ⊔ k') :
    Matched ι K r := by
  obtain ⟨P, hP⟩ := FixedFieldDescent.exists_plus (p := p) hk.abelian
  obtain ⟨g₀, e₀, m₀, 𝒦₁, t₁, kp, ub⟩ := el.deep
  have dk (s : 𝒦₁.fixingSubgroup) := (FixedFieldDescent.mem_fld _).1 (IntermediateField.fixingSubgroup_le (FixedFieldDescent.le_of_isGaloisTower t₁) s.2)
  obtain ⟨𝒦₂, t₂, pl, reach⟩ := path 𝒦₁ _ kp ub (FixedFieldDescent.isLiftQ_galoisRep_comp el ((C.B.dec g₀).toMonoidHom.comp 𝒦₁.fixingSubgroup.subtype)
    ((C.B.dec g₀).continuous.comp continuous_subtype_val) dk fun s => by have := kp.mu s s.2; rwa [← FixedFieldDescent.eps_dec C.B g₀] at this)
  obtain ⟨𝒦, t, pl, deg, inM⟩ := FixedFieldDescent.exists_local C.B pl (100 * (3 * C.N) ^ 4) (FixedFieldDescent.normal_of su.normal) su.unr
  have := pl.fd
  have Kk : LimitField.ofField p K ≤ .ofField p k := fun g m => ((su.mu g).1 (FixedFieldDescent.of_le ge m)).1
  have kK : k ≤ K := fun x m => FrobeniusInertiaGalois₂.mem_of_fixed ((toAbsGaloisRat_surjective (p := p)).forall.2 fun g h => FrobeniusInertiaGalois₂.mem_Gal.1 (Kk (FixedFieldDescent.mem_of.2 h)) x m)
  refine FixedFieldDescent.descend kK el.rep el.unr pu (Kk.trans hP.le) fun T pT => ?_
  filter_upwards [FixedFieldDescent.ev_unr p M, FixedFieldDescent.ev_unr p k, Filter.eventually_ge_atTop {p}] with T' uM uk pT'
  replace pT' := Finset.singleton_subset_iff.1 pT'
  obtain ⟨F, st, fx, real, loc⟩ := hP.exists_field hk m₀.1 (.trans t₁ (.trans t₂ t)) pT T'
  have FP := FixedFieldDescent.steps_le st.to_reflTransGen
  have dj {g} (m : g ∈ LimitField.ofField p M ⊓ .ofField p k) :=
    FixedFieldDescent.disjoint el (L := .ofField p M ⊓ .ofField p k) st.to_reflTransGen pT' inf_le_right (fun w o => le_inf (uM w o) (uk w o)) (hP.le m.2) m
  obtain ⟨D, rfl, rfl, eL, eK⟩ := FixedFieldDescent.exists_setting hk su ge le hP FP fx real
    (fun u => let ⟨_, a, b, e⟩ := su.onto u; (dj ⟨a, b⟩).imp fun _ h => ⟨h.1, h.2.1.trans e⟩) (fun g => (loc g).imp fun _ h => ⟨h.1, h.2.1⟩) pl deg inM
  obtain ⟨_, ⟨F', ex, st', rfl⟩, au⟩ := mid D T T' w _ (FixedFieldDescent.onG r) 𝒦 hk.a hp ⟨pT, pT', fun w o g m => eL.ge ⟨⟨uM w o m.1, uk w o m.1⟩, m.2⟩⟩ hw
    (reach 𝒦 (FixedFieldDescent.le_of_isGaloisTower t)) (FixedFieldDescent.fits hk el hP FP e₀ m₀ loc (FixedFieldDescent.span el su hp fun g m e =>
      let ⟨x, a, b, c⟩ := dj m; ⟨x, ⟨eL.ge a, b.trans e⟩, c⟩))
  refine ⟨F', st.trans_left st', ex.fixed, fun L _ e rep => au ι L r hι ?_ rep fun _ => rfl⟩
  change D.K.K ⊓ F' = _
  rw [eK, inf_assoc, inf_of_le_right ex.le, e]

end ArtinAllFields.EF.EveryFieldAutomorphy
