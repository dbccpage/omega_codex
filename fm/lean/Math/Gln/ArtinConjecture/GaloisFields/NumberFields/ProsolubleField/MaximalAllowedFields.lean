import Gln.ArtinConjecture.GaloisFields.Statements.Families.DataSlopesBreaks
import Gln.ForMathlib.Compatibility.Lemmas

set_option autoImplicit false

open DworkFamily.St ArtinGalois.Data

noncomputable section
namespace ArtinGaloisProofs.b1_omega

theorem mem_Gal {k : Fld} {g : AbsGaloisRat} : g ∈ Gal k ↔ ∀ x ∈ k, g x = x := by
  simp [Gal, IntermediateField.fixingSubgroup, mem_fixingSubgroup_iff, AlgEquiv.smul_def]

def Stab (F E : Fld) : Prop := ∀ g ∈ Gal F, ∀ x ∈ E, g x ∈ E

def Der (F : Fld) (m : ℕ) : Subgroup AbsGaloisRat := (derivedSeries (Gal F) m).map (Gal F).subtype

theorem Der_anti (F : Fld) {m n : ℕ} (h : m ≤ n) : Der F n ≤ Der F m :=
  Subgroup.map_mono (derivedSeries_antitone (↥(Gal F)) h)

theorem Der_le (F : Fld) (m : ℕ) : Der F m ≤ Gal F := by
  rintro _ ⟨g, -, rfl⟩; exact g.2

def U (F : Fld) : Fld := ⨆ m, IntermediateField.fixedField (Der F m)

theorem fix_mono (F : Fld) : Monotone fun m => IntermediateField.fixedField (Der F m) := by
  intro m n h
  rw [IntermediateField.le_iff_le]
  exact (Der_anti F h).trans ((IntermediateField.le_iff_le _ _).mp le_rfl)

theorem fin_le_of_directed {ι : Type} [Nonempty ι] {t : ι → Fld} (dir : Directed (· ≤ ·) t) (K : Fld)
    [FiniteDimensional ℚ K] (h : K ≤ ⨆ i, t i) : ∃ i, K ≤ t i := by
  have hfg : K.FG := IntermediateField.essFiniteType_iff.mp inferInstance
  obtain ⟨s, hs⟩ := hfg
  have hc : IsCompactElement K := hs ▸ IntermediateField.adjoin_finset_isCompactElement s
  obtain ⟨u, hu⟩ := CompleteLattice.IsCompactElement.exists_finset_of_le_iSup Fld hc t h
  obtain ⟨z, hz⟩ := dir.finset_le u
  exact ⟨z, hu.trans (iSup₂_le fun i hi => hz i hi)⟩

def PS (F E : Fld) : Prop := E ≤ U F

theorem exists_derived_le_gal_of_prosoluble {F E K : Fld} (h : PS F E) (hK : K ≤ E) [FiniteDimensional ℚ K] : ∃ m, Der F m ≤ Gal K := by
  obtain ⟨m, hm⟩ := fin_le_of_directed (fix_mono F).directed_le K (hK.trans h)
  exact ⟨m, (IntermediateField.le_iff_le _ _).mp hm⟩

theorem prosoluble_of_derived_le_gal {F E : Fld} (m : ℕ) (h : Der F m ≤ Gal E) : PS F E :=
  ((IntermediateField.le_iff_le _ _).mpr h).trans (le_iSup (fun m => IntermediateField.fixedField (Der F m)) m)

def Allowed (F W Ω : Fld) : Prop := F ≤ Ω ∧ Stab F Ω ∧ TotReal Ω ∧ PS F Ω ∧ Ω ⊓ W = F

theorem TotReal_iff {E : Fld} : TotReal E ↔ ∀ c, RegularReciprocity.St.IsComplexConjugationElement c → E ≤ IntermediateField.fixedField (Subgroup.zpowers c) := by
  constructor
  · intro h c hc
    rw [IntermediateField.le_iff_le, Subgroup.zpowers_le, ← Gal, mem_Gal]
    exact h c hc
  · intro h c hc x hx
    have := (IntermediateField.le_iff_le _ _).mp (h c hc)
    rw [Subgroup.zpowers_le, ← Gal, mem_Gal] at this
    exact this x hx

theorem TotReal_sup {E E' : Fld} (h : TotReal E) (h' : TotReal E') : TotReal (E ⊔ E') := by
  rw [TotReal_iff] at *
  exact fun c hc => sup_le (h c hc) (h' c hc)

theorem Stab_iff {F E : Fld} : Stab F E ↔ ∀ g ∈ Gal F, E.map (g : Qb →ₐ[ℚ] Qb) ≤ E := by
  constructor
  · rintro h g hg _ ⟨x, hx, rfl⟩; exact h g hg x hx
  · intro h g hg x hx; exact h g hg ⟨x, hx, rfl⟩

theorem Stab_sup {F E E' : Fld} (h : Stab F E) (h' : Stab F E') : Stab F (E ⊔ E') := by
  rw [Stab_iff] at *
  intro g hg
  rw [IntermediateField.map_sup]
  exact sup_le_sup (h g hg) (h' g hg)

theorem mem_sSup_chain {c : Set Fld} (hc : IsChain (· ≤ ·) c) (hne : c.Nonempty) {x : Qb} (hx : x ∈ sSup c) :
    ∃ E ∈ c, x ∈ E := by
  have : Nonempty c := hne.to_subtype
  rw [sSup_eq_iSup', ← SetLike.mem_coe, IntermediateField.coe_iSup_of_directed hc.directedOn.directed_val] at hx
  obtain ⟨E, hE⟩ := Set.mem_iUnion.mp hx
  exact ⟨E.1, E.2, hE⟩

theorem Allowed_sSup {F W : Fld} {c : Set Fld} (hc : IsChain (· ≤ ·) c) (hs : ∀ E ∈ c, Allowed F W E) {y : Fld}
    (hy : y ∈ c) : Allowed F W (sSup c) := by
  refine ⟨(hs y hy).1.trans (le_sSup hy), ?_, ?_, sSup_le fun E hE => (hs E hE).2.2.2.1, le_antisymm ?_ ?_⟩
  · intro g hg x hx
    obtain ⟨E, hE, hxE⟩ := mem_sSup_chain hc ⟨y, hy⟩ hx
    exact le_sSup hE ((hs E hE).2.1 g hg x hxE)
  · intro c' hc' x hx
    obtain ⟨E, hE, hxE⟩ := mem_sSup_chain hc ⟨y, hy⟩ hx
    exact (hs E hE).2.2.1 c' hc' x hxE
  · intro x hx
    obtain ⟨E, hE, hxE⟩ := mem_sSup_chain hc ⟨y, hy⟩ hx.1
    rw [← (hs E hE).2.2.2.2]; exact ⟨hxE, hx.2⟩
  · have h1 := (hs y hy).2.2.2.2
    exact le_inf ((hs y hy).1.trans (le_sSup hy)) (h1 ▸ inf_le_right)

theorem exists_max {F W : Fld} (h0 : Allowed F W F) :
    ∃ Ω, Allowed F W Ω ∧ ∀ Ω', Allowed F W Ω' → Ω ≤ Ω' → Ω' ≤ Ω := by
  obtain ⟨m, -, hm⟩ := zorn_le_nonempty₀ {Ω | Allowed F W Ω}
    (fun c hcs hc y hy => ⟨sSup c, Allowed_sSup hc hcs hy, fun z hz => le_sSup hz⟩) F h0
  exact ⟨m, hm.1, fun Ω' h' hle => hm.2 h' hle⟩

theorem absorb {F W Ω E : Fld} (hΩ : Allowed F W Ω) (hmax : ∀ Ω', Allowed F W Ω' → Ω ≤ Ω' → Ω' ≤ Ω)
    (hS : Stab F E) (hT : TotReal E) (hP : PS F E) (hW : (Ω ⊔ E) ⊓ W = F) : E ≤ Ω :=
  le_sup_right.trans (hmax _ ⟨hΩ.1.trans le_sup_left, Stab_sup hΩ.2.1 hS, TotReal_sup hΩ.2.2.1 hT,
    sup_le hΩ.2.2.2.1 hP, hW⟩ le_sup_left)

end ArtinGaloisProofs.b1_omega
