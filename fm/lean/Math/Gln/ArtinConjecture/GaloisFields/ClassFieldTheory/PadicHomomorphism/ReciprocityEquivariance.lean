import Gln.ArtinConjecture.SolubleLayers.ClassicalTheorems.ClassFieldTheory.ZpExtensions
import Gln.Functoriality.SmallRank.NumberFields.QuadraticCMExtensions.GaloisGroups
import Gln.ArtinConjecture.GaloisFields.ClassFieldTheory.PadicHomomorphism.PadicLogarithm
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option linter.unusedSectionVars false
open scoped NumberField Pointwise
open CharactersWithLocalConditions AutomorphyLiftingStatement WeilDeligneTheory WeilDeligneTheory.F WeilDeligneTheory.A WeilDeligneTheory.R IsDedekindDomain NumberField
noncomputable section
namespace ArtinGaloisProofs.PadicHomomorphismExistence

variable {K : Fld} [NumberField K]

def Acts (a : G) (s : K ≃+* K) : Prop := ∀ x : K, ((s x : K) : Qb) = a (x : Qb)

lemma Acts.mul {a b : G} {s t : K ≃+* K} (ha : Acts a s) (hb : Acts b t) : Acts (a * b) (t.trans s) := fun x => by
  rw [AlgEquiv.mul_apply, ← hb, ← ha]; rfl

lemma Acts.inv {a : G} {s : K ≃+* K} (ha : Acts a s) : Acts a⁻¹ s.symm := fun x => by
  have := ha (s.symm x)
  rw [RingEquiv.apply_symm_apply] at this
  rw [this, ← AlgEquiv.mul_apply, inv_mul_cancel, AlgEquiv.one_apply]

lemma acts_one_iff {a : G} : Acts a (RingEquiv.refl K) ↔ a ∈ Gal K := by
  rw [show Gal K = K.fixingSubgroup from rfl, IntermediateField.mem_fixingSubgroup_iff]
  exact ⟨fun h x hx => (h ⟨x, hx⟩).symm, fun h x => (h x x.2).symm⟩

lemma Acts.conj {a : G} {s : K ≃+* K} (ha : Acts a s) {h : G} (hh : h ∈ Gal K) : a * h * a⁻¹ ∈ Gal K := by
  refine acts_one_iff.1 fun x => ?_
  have h1 := ha.inv x
  have h2 := acts_one_iff.2 hh (s.symm x)
  rw [AlgEquiv.mul_apply, AlgEquiv.mul_apply, ← h1, ← h2, ← ha]; simp

lemma Acts.inv_mul {a b : G} {s : K ≃+* K} (ha : Acts a s) (hb : Acts b s) : a⁻¹ * b ∈ Gal K := by
  refine acts_one_iff.1 fun x => ?_
  rw [AlgEquiv.mul_apply, ← hb, ← ha.inv, RingEquiv.symm_apply_apply]; rfl

def ChosenPrimeOver (v : HeightOneSpectrum (𝓞 K)) : Ideal Zb := (WeilDeligneTheory.exists_over K v).choose
lemma isMaximal_Pv (v : HeightOneSpectrum (𝓞 K)) : (ChosenPrimeOver v).IsMaximal := (WeilDeligneTheory.exists_over K v).choose_spec.1
lemma under_Pv_eq_asIdeal (v : HeightOneSpectrum (𝓞 K)) : (ChosenPrimeOver v).under (𝓞 K) = v.asIdeal := (WeilDeligneTheory.exists_over K v).choose_spec.2

def mv (a : G) (v : HeightOneSpectrum (𝓞 K)) : HeightOneSpectrum (𝓞 K) :=
  (ptP K inferInstance (a • ChosenPrimeOver v) (max_smul (isMaximal_Pv v) a)).v
lemma under_smul_chosenPrimeOver (a : G) (v : HeightOneSpectrum (𝓞 K)) : (a • ChosenPrimeOver v).under (𝓞 K) = (mv a v).asIdeal := rfl

def pt (v : HeightOneSpectrum (𝓞 K)) : Pt := ⟨K, inferInstance, v, ChosenPrimeOver v, isMaximal_Pv v, under_Pv_eq_asIdeal v⟩
def pt' (a : G) (v : HeightOneSpectrum (𝓞 K)) : Pt :=
  ⟨K, inferInstance, mv a v, a • ChosenPrimeOver v, max_smul (isMaximal_Pv v) a, under_smul_chosenPrimeOver a v⟩

lemma ex_tr {a : G} {s : K ≃+* K} (ha : Acts a s) (v : HeightOneSpectrum (𝓞 K)) :
    ∃ F : FinitePlaceCompletion v ≃+* FinitePlaceCompletion (mv a v), Tp (pt v) (pt' a v) a s F := exists_localTransport (x := pt v) (x' := pt' a v) (s := a) (σ := s) ha rfl

def tr {a : G} {s : K ≃+* K} (ha : Acts a s) (v : HeightOneSpectrum (𝓞 K)) : FinitePlaceCompletion v ≃+* FinitePlaceCompletion (mv a v) := (ex_tr ha v).choose
lemma completionTransport_isTransport {a : G} {s : K ≃+* K} (ha : Acts a s) (v : HeightOneSpectrum (𝓞 K)) :
    Tp (pt v) (pt' a v) a s (tr ha v) := (ex_tr ha v).choose_spec

lemma tr_ex {a : G} {s : K ≃+* K} (ha : Acts a s) (v : HeightOneSpectrum (𝓞 K)) :
    Ex s.toRingHom (tr ha v).toRingHom := (completionTransport_isTransport ha v).ex

lemma tr_alg {a : G} {s : K ≃+* K} (ha : Acts a s) (v : HeightOneSpectrum (𝓞 K)) (x : K) :
    tr ha v (algebraMap K (FinitePlaceCompletion v) x) = algebraMap K (FinitePlaceCompletion (mv a v)) (s x) := (tr_ex ha v).2 x

lemma tr_val {a : G} {s : K ≃+* K} (ha : Acts a s) (v : HeightOneSpectrum (𝓞 K)) (y : FinitePlaceCompletion v) :
    Valued.v (tr ha v y) = Valued.v y := (completionTransport_isTransport ha v).val y

lemma mv_mem {p : ℕ} [Fact p.Prime] {a : G} {s : K ≃+* K} (ha : Acts a s) {v : HeightOneSpectrum (𝓞 K)} (hv : (p : 𝓞 K) ∈ v.asIdeal) :
    (p : 𝓞 K) ∈ (mv a v).asIdeal := by
  have e : a⁻¹ • ((p : ℕ) : Zb) = p := map_natCast (MulSemiringAction.toRingHom G Zb a⁻¹) p
  exact (mem_over (under_smul_chosenPrimeOver a v)).1 (Ideal.mem_pointwise_smul_iff_inv_smul_mem.2 (by rw [e]; exact (mem_over (under_Pv_eq_asIdeal v)).2 hv))

lemma mv_inj {a : G} {s : K ≃+* K} (ha : Acts a s) {v₁ v₂ : HeightOneSpectrum (𝓞 K)} (h : mv a v₁ = mv a v₂) : v₁ = v₂ := by
  have e : (a • ChosenPrimeOver v₁).under (𝓞 K) = (a • ChosenPrimeOver v₂).under (𝓞 K) := by rw [under_smul_chosenPrimeOver, under_smul_chosenPrimeOver, h]
  have := (max_smul (isMaximal_Pv v₁) a).isPrime
  have := (max_smul (isMaximal_Pv v₂) a).isPrime
  obtain ⟨g, hg, e'⟩ := trans_primes K (a • ChosenPrimeOver v₁) (a • ChosenPrimeOver v₂) e
  have : ChosenPrimeOver v₂ = (a⁻¹ * g * a⁻¹⁻¹) • ChosenPrimeOver v₁ := by rw [inv_inv, mul_smul, mul_smul, ← e', inv_smul_smul]
  refine HeightOneSpectrum.ext ?_
  rw [← under_Pv_eq_asIdeal, ← under_Pv_eq_asIdeal, this, BaseChangeAndInduction.Q.under_smul (ha.inv.conj hg)]

lemma tr_near {p : ℕ} {a : G} {s : K ≃+* K} (ha : Acts a s) (v : HeightOneSpectrum (𝓞 K)) {u : FinitePlaceCompletion v}
    (hu : ‖u - 1‖ < ‖(p : FinitePlaceCompletion v)‖) : ‖tr ha v u - 1‖ < ‖(p : FinitePlaceCompletion (mv a v))‖ := by
  rw [Valued.toNormedField.norm_lt_iff] at hu ⊢
  rwa [← map_one (tr ha v), ← map_sub, ← map_natCast (tr ha v) p, tr_val, tr_val]

lemma tr_rec {a : G} {s : K ≃+* K} (ha : Acts a s) (v : HeightOneSpectrum (𝓞 K)) (g : Gal K) (hg : g.1 ∈ Ine (ChosenPrimeOver v)) :
    ∃ (g' : Gal K) (hg' : g'.1 ∈ Ine (a • ChosenPrimeOver v)), g'.1 = a * g.1 * a⁻¹ ∧
      (((ArtinSoluble.CFT.recI (mv a v) (a • ChosenPrimeOver v) (max_smul (isMaximal_Pv v) a) (under_smul_chosenPrimeOver a v) g' hg' : (FinitePlaceCompletion (mv a v))ˣ)) : FinitePlaceCompletion (mv a v)) =
        tr ha v (((ArtinSoluble.CFT.recI v (ChosenPrimeOver v) (isMaximal_Pv v) (under_Pv_eq_asIdeal v) g hg : (FinitePlaceCompletion v)ˣ)) : FinitePlaceCompletion v) := by
  let g' : Gal K := ⟨_, ha.conj g.2⟩
  have hgi : g'.1 ∈ Ine (a • ChosenPrimeOver v) := fun x => by
    show g'.1 • x - x ∈ a • ChosenPrimeOver v
    simpa [g', Ideal.mem_pointwise_smul_iff_inv_smul_mem, mul_smul, smul_sub] using hg (a⁻¹ • x)
  refine ⟨g', hgi, rfl, ?_⟩
  obtain ⟨⟨w, hw⟩, e1, e2⟩ := (completionTransport_isTransport ha v).rc ClassFieldsTheory.classFieldTheory_of_reciprocity ⟨g, localInertiaGroup_le_weilGroup ⟨hg, g.2⟩⟩
  obtain rfl : w = g'.1 := e1
  exact congrArg Units.val e2

end ArtinGaloisProofs.PadicHomomorphismExistence
