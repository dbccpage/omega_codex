import Gln.AnabelianGeometry.TeichmullerForms.Moduli.Nodal
import Gln.AnabelianGeometry.TeichmullerForms.Moduli.Nodal.Global
import Gln.AnabelianGeometry.TeichmullerForms.Prym.VanishingCycles.Components
import Gln.AnabelianGeometry.TeichmullerForms.Prym.VanishingCycles.Homology

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.Forms.Prym.VanishingCycles
open Moduli Nodal Rigidity MulAction Function
open IsScalarTower (toAlgHom)

theorem ncard_range_congr {α β γ : Type} {f : α → β} {g : α → γ} (h : ∀ x y, f x = f y ↔ g x = g y) :
    (Set.range f).ncard = (Set.range g).ncard :=
  Nat.card_congr ((Setoid.quotientKerEquivRange f).symm.trans
    ((Quotient.congrRight h).trans (Setoid.quotientKerEquivRange g)))

variable {k E G : Type} [Field k] [CommRing E] [Algebra k E] {X : Gluing k E} {c : Component k E}

theorem mem_branchesOn {v : Place k c.F} : v ∈ X.branchesOn c ↔ ⟨c, v⟩ ∈ X.branches := Finset.mem_preimage

theorem card_branchesOn : (X.branchesOn c).card = {P | P ∈ X.branches ∧ P.component = c}.ncard := by
  rw [← Set.ncard_coe_finset]
  exact Set.ncard_congr (fun v _ => ⟨c, v⟩) (by simp [mem_branchesOn]) (by simp)
    (by rintro P ⟨h, rfl⟩; exact ⟨P.place, mem_branchesOn.2 h, rfl⟩)

def dualGraph (h : X.IsConnected) : SerreGraph (Component k E) X.branches where
  source b := b.1.component
  reverse b := ⟨X.partner b, by simpa [X.mem_branches] using ((X.mem_branches _).1 b.2).symm⟩
  reverse_reverse _ := by simp
  connected S hS closed := h.2 S hS fun P hP => by
    by_cases e : X.partner P = P
    exacts [e.symm ▸ hP, closed ⟨P, (X.mem_branches P).2 e⟩ hP]

variable [IsFunctionRing k E] [Group G] [MulSemiringAction G E] [SMulCommClass G k E]

theorem smul_mk_eq_iff {γ : stabilizer G c} {v w : Place k c.F} :
    γ.1 • (⟨c, v⟩ : Point k E) = ⟨c, w⟩ ↔ γ • v = w := by
  simp [Point.smul_mk]

theorem mk_mem_orbit_iff {v w : Place k c.F} :
    (⟨c, v⟩ : Point k E) ∈ orbit G (⟨c, w⟩ : Point k E) ↔ v ∈ orbit (stabilizer G c) w :=
  ⟨fun ⟨γ, h⟩ => ⟨⟨γ, congrArg Point.component h⟩, smul_mk_eq_iff.1 h⟩, fun ⟨γ, h⟩ => ⟨γ, smul_mk_eq_iff.2 h⟩⟩

variable (hX : X.IsAdmissible G)
include hX

theorem smul_mem_branches (γ : G) (P : Point k E) : γ • P ∈ X.branches ↔ P ∈ X.branches := by
  simp [X.mem_branches, hX.partner_smul]

theorem isAdmissible_subgroup (K : Subgroup G) : X.IsAdmissible K :=
  ⟨fun γ => hX.partner_smul γ, fun P hP γ h => Subtype.ext (hX.free P hP γ h),
    fun P hP γ => hX.smul_ne_partner P hP γ⟩

theorem stabilizer_eq_bot (v : Place k c.F) (h : v ∉ X.branchesOn c) : stabilizer (stabilizer G c) v = ⊥ :=
  eq_bot_iff.2 fun γ hγ => Subtype.ext (hX.free _ (mt mem_branchesOn.2 h) γ (smul_mk_eq_iff.2 hγ))

theorem faithfulSMul_component (c : Component k E) : FaithfulSMul (stabilizer G c) c.F := by
  obtain ⟨v, hv⟩ := (X.branchesOn c).exists_notMem
  refine faithfulSMul_iff.2 fun γ h => inv_eq_one.1 ((stabilizer_eq_bot hX v hv).le (Place.ext ?_))
  ext f
  simp only [← Place.ord_nonneg_iff, Place.smul_ord, inv_inv, h]

variable [IsAlgClosed k] [CharZero k]

theorem degree_smul (γ : G) (c : Component k E) : X.degree (γ • c) = X.degree c := by
  rw [Gluing.degree, Gluing.degree, genus_congr (c.translate γ), card_branchesOn, card_branchesOn]
  congr 2
  exact (Nat.card_congr ((toPerm γ).subtypeEquiv (by simp [smul_mem_branches hX]))).symm

variable [Finite G]

theorem isCyclic_stabilizer (P : Point k E) : IsCyclic (stabilizer G P) :=
  isCyclic_of_injective_ringHom _ <| Point.tangentCharacter_injective <|
    (X.branchesOn P.component).exists_notMem.imp fun _ h => hX.free _ (mt mem_branchesOn.2 h)

theorem exists_isStableCover [RiemannExistence] (A : Type) [CommGroup A] [Finite A] (hc : X.IsConnected)
    (pos : ∀ c, 0 < X.degree c) [MulAction G X.branches] (coe_smul : ∀ (γ : G) (b : X.branches), (γ • b).1 = γ • b.1) :
    ∃ genus, (dualGraph hc).IsStableCover G A X.degree genus := by
  have := faithfulSMul_component hX
  choose B _ _ using fun c : Component k E => exists_quotientCurve k c.F (stabilizer G c)
  have stabilizer_eq (b : X.branches) : stabilizer G b = stabilizer G b.1 := by
    ext; simp only [mem_stabilizer_iff, Subtype.ext_iff, coe_smul]
  have orbit_iff (a b : X.branches) : a ∈ orbit G b ↔ a.1 ∈ orbit G b.1 := by
    simp only [mem_orbit_iff, Subtype.ext_iff, coe_smul]
  have le_ker {χ : G →* A} {c : Component k E} {v} (h : ∀ h, stabilizer G (⟨⟨c, v⟩, h⟩ : X.branches) ≤ χ.ker) :
      stabilizer (stabilizer G c) v ≤ (χ.comp (Subgroup.subtype _)).ker := by
    by_cases hv : v ∈ X.branchesOn c
    · exact fun γ hγ => h (mem_branchesOn.1 hv) ((stabilizer_eq _).ge (smul_mk_eq_iff.2 hγ))
    · exact (stabilizer_eq_bot hX v hv).trans_le bot_le
  refine ⟨fun c => genus k (B c), pos, degree_smul hX, fun c => ?_, fun b => ?_, fun c => ?_, ?_⟩
  · refine (riemannHurwitz_log (B c) (fun γ w => ?_) (stabilizer_eq_bot hX)).trans ?_
    · simp [mem_branchesOn, ← Point.smul_mk, smul_mem_branches hX]
    have : {b | (dualGraph hc).source b = c} =
        Set.range fun v : X.branchesOn c => (⟨_, mem_branchesOn.1 v.2⟩ : X.branches) :=
      Set.ext fun b => ⟨by rintro rfl; exact ⟨⟨b.1.place, mem_branchesOn.2 b.2⟩, rfl⟩, by rintro ⟨v, rfl⟩; rfl⟩
    rw [SerreGraph.valence, this, ← Set.range_comp, Set.image_eq_range]
    congr 3
    refine ncard_range_congr fun v w => (comap_eq_comap (B c) (stabilizer G c)).trans ?_
    simp only [comp_apply, Quotient.eq, orbitRel_apply, orbit_iff, mk_mem_orbit_iff]
  · rw [← Subgroup.isCyclic_iff_exists_zpowers_eq_top, stabilizer_eq]
    exact isCyclic_stabilizer hX b.1
  · obtain ⟨x, hx⟩ := exists_generators k (B c) c.F (stabilizer G c) A
    exact ⟨x, fun χ h₁ h₂ γ hγ =>
      (DFunLike.congr_fun (hx (χ.comp (Subgroup.subtype _)) (fun v => le_ker fun _ => h₁ _) h₂) ⟨γ, hγ⟩ :)⟩
  · rintro ⟨⟨c, w⟩, hw⟩ χ h γ hγ
    rw [stabilizer_eq] at hγ
    have (v : Place k c.F) : IsCyclic (stabilizer (stabilizer G c) v) :=
      have := isCyclic_stabilizer hX ⟨c, v⟩
      isCyclic_of_injective (G' := stabilizer G (⟨c, v⟩ : Point k E))
        (.mk' (fun γ => ⟨γ.1.1, smul_mk_eq_iff.2 γ.2⟩) fun _ _ => rfl)
        fun _ _ h => Subtype.ext (Subtype.ext (congrArg Subtype.val h :))
    have := stabilizer_le_ker (w := w) fun v hv =>
      le_ker fun _ => h _ (by rwa [orbit_iff, mk_mem_orbit_iff]) rfl
    exact @this ⟨γ, congrArg Point.component hγ⟩ (smul_mk_eq_iff.1 hγ)

end MainClauses.AnabelianReciprocity.Forms.Prym.VanishingCycles
