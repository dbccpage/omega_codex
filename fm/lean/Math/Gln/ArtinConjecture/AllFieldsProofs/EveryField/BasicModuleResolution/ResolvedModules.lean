import Gln.ArtinConjecture.AllFieldsProofs.EveryField.BasicModuleResolution.Basic
set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
noncomputable section
open scoped Classical
namespace ArtinAllFieldsProofs.NeatLevelAdelicPowers
open CategoryTheory Topology Filter ArtinAllFields.EF.Sh

variable {R G : Type} [CommRing R] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

variable (p : ℕ) in
def ModP' (V V' : Rep.{0} R G) : Prop := Module.Free R V ∧ ∃ f : V ⟶ V', Function.Surjective f.hom ∧ Function.Exact (fun v : V => p • v) f.hom

def Step (p : ℕ) (Lv Bs : Rep.{0} R G → Prop) (T : Set (Rep.{0} R G)) (V : Rep.{0} R G) : Prop :=
  Lv V ∧ (∃ ι : Type, Nonempty (V ≃ₗ[R] ι →₀ R ⧸ Ideal.span {(p : R)})) ∧ ∃ V'' ∈ T, ∃ V' ∈ T, ∃ (a : V'' ⟶ V') (b : V' ⟶ V) (s : V →ₗ[R] V'),
    Function.Injective a.hom ∧ Function.Exact a.hom b.hom ∧ Function.LeftInverse b.hom s ∧ ∃ V₀, Bs V₀ ∧ Lv V₀ ∧ ModP' p V₀ V'

def gfp (p : ℕ) (Lv Bs : Rep.{0} R G → Prop) : Set (Rep.{0} R G) := {V | ∃ T : Set (Rep.{0} R G), (∀ W ∈ T, Step p Lv Bs T W) ∧ V ∈ T}

theorem Step.mono {p : ℕ} {Lv Bs : Rep.{0} R G → Prop} {T T' : Set (Rep.{0} R G)} (le : T ⊆ T') {V : Rep.{0} R G}
    (h : Step p Lv Bs T V) : Step p Lv Bs T' V := by
  unfold Step at h ⊢
  obtain ⟨a, b, V'', h'', V', h', rest⟩ := h
  exact ⟨a, b, V'', le h'', V', le h', rest⟩

theorem gfp_step {p : ℕ} {Lv Bs : Rep.{0} R G → Prop} : ∀ V ∈ gfp p Lv Bs, Step p Lv Bs (gfp p Lv Bs) V := by
  intro V hV'
  obtain ⟨T, hT, hV⟩ := hV'
  exact (hT V hV).mono fun W hW => by unfold gfp; exact ⟨T, hT, hW⟩

theorem le_gfp {p : ℕ} {Lv Bs : Rep.{0} R G → Prop} {T : Set (Rep.{0} R G)} (hT : ∀ W ∈ T, Step p Lv Bs T W) :
    T ⊆ gfp p Lv Bs := fun V hV => by unfold gfp; exact ⟨T, hT, hV⟩

def T₀ (P H : Subgroup G) (p : ℕ) : Set (Rep.{0} R G) :=
  {V | ∃ U : Rep.{0} R P, IsSmoothTrivialFreeModQuotient P (Ideal.span {(p : R)}) H U ∧ V = indP P U}

theorem step_T₀ {P H : Subgroup G} (p : ℕ) (oH : IsOpen (H : Set G)) (oP : IsOpen (P : Set G)) (le : H ≤ P) (nrm : Nrm P H)
    {Lv Bs : Rep.{0} R G → Prop} (hLv : ∀ U, IsSmoothTrivialFreeModQuotient P (Ideal.span {(p : R)}) H U → Lv (indP P U))
    (hLvB : ∀ ι : Type, Lv (basicG (R := R) H (ι →₀ R))) (hBs : ∀ ι : Type, Bs (basicG (R := R) H (ι →₀ R))) :
    ∀ V ∈ T₀ (R := R) P H p, Step p Lv Bs (T₀ P H p) V := by
  intro V hV
  obtain ⟨U, gU, rfl⟩ := hV
  obtain ⟨ι, ⟨e⟩⟩ := gU.free
  have hG := isGraph_of_isOpen_subgroup (R := R) P oP
  have smU := isSmoothAlong_of_isSmooth P gU.sm
  have gC := isSmoothTrivialFreeModQuotient_freeCoverRep (I := Ideal.span {(p : R)}) (ι := ι) oH nrm
  have gK := isSmoothTrivialFreeModQuotient_ker oH nrm gU.triv e
  refine ⟨hLv U gU, ⟨(G ⧸ P) × ι, ⟨(hG.sumEquiv U smU).trans ((Finsupp.mapRange.linearEquiv e).trans
      (Finsupp.curryLinearEquiv R).symm)⟩⟩,
    indP P (kerRep (covB gU.triv e)), ⟨_, gK, rfl⟩, indP P (freeCoverRep _ H ι), ⟨_, gC, rfl⟩,
    (ind (gP P)).map (kerι _), (ind (gP P)).map (covB gU.triv e), indSec hG (isSmoothAlong_of_isSmooth P gC.sm) smU (freeCoverSection e),
    ind_map_injective _ _ (fun x y h => Subtype.ext h), ind_exact_ker _ _,
    indSec_spec hG _ _ _ _ (freeCoverMap_freeCoverSection gU.triv e),
    basicG H (ι →₀ R), hBs ι, hLvB ι, basic_free oH ι, psiHom _ ι oH oP le, psiHom_surjective oH oP le nrm,
    psiHom_exact p oH oP le⟩

theorem rho_idempotent_induced {P H : Subgroup G} (oP : IsOpen (P : Set G)) (le : H ≤ P) {U : Rep.{0} R P}
    (triv : ∀ l : P, (l : G) ∈ H → U.ρ l = 1) (κ : G →* G) (idem : ∀ x, κ (κ x) = κ x) (kerH : ∀ k, κ k = 1 → k ∈ H)
    (a : G) : (indP P U).ρ (κ a) = (indP P U).ρ a :=
  rho_idem κ idem (fun f hf g k hk => by
    rw [(isGraph_of_isOpen_subgroup P oP).equivariant hf (le (kerH k hk)), φP_of P (le (kerH k hk)),
      show (⟨k, le (kerH k hk)⟩ : P)⁻¹ = ⟨k⁻¹, le (H.inv_mem (kerH k hk))⟩ from rfl, triv _ (H.inv_mem (kerH k hk))]
    rfl) a

theorem rho_idem_basic {H : Subgroup G} (F : Type) [AddCommGroup F] [Module R F] (κ : G →* G) (idem : ∀ x, κ (κ x) = κ x)
    (kerH : ∀ k, κ k = 1 → k ∈ H) (a : G) : (basicG (R := R) H F).ρ (κ a) = (basicG (R := R) H F).ρ a :=
  rho_idem κ idem (fun f hf g k hk => basic_inv hf (kerH k hk)) a

end ArtinAllFieldsProofs.NeatLevelAdelicPowers
