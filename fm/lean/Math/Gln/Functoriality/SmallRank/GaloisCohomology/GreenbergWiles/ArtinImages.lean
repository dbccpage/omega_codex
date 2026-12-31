import Gln.Functoriality.SmallRank.GaloisCohomology.GreenbergWiles.SplittingField
import Gln.Functoriality.SmallRank.GaloisCohomology.GreenbergWiles.UnramifiedPlaces
import Gln.Functoriality.SmallRank.GaloisCohomology.GreenbergWiles.CoinducedModule
section

open scoped NumberField Pointwise Classical Topology
open CharactersWithLocalConditions AutomorphyLiftingStatement WeilDeligneTheory WeilDeligneTheory.F WeilDeligneTheory.A NumberField Filter
set_option linter.unusedSectionVars false
noncomputable section
namespace PolarisedDeformation.GreenbergWilesCohomology
namespace SplittingFieldTranslation
variable {l : ℕ} {E : Dat l} {k M : Type} [Field k] [AddCommGroup M] [Module k M] {a : G → M ≃ₗ[k] M}
  (O : Obj E)

theorem phiLoc (v : ClassFieldsTheory.Pl E.K) {P : Ideal Zb} (hP : P.IsMaximal) (ov : P.under (𝓞 E.K) = v.asIdeal)
    (b : (FinitePlaceCompletion v)ˣ) : ∃ g : Gal E.K, (g : G) ∈ Dec P ∧ (od b = 0 → (g : G) ∈ Ine P) ∧
      globalArtinMap₂ E.K (atI v b) = toAb g := by
  let x : Pt := ⟨E.K, E.fd, v, P, hP, ov⟩
  obtain ⟨σ, hσ⟩ := QuotientGroup.mk_surjective (localArtinMap₂ x b)
  have hσ' : localArtinMap₂ x b = toAb σ := hσ.symm
  have e := (globalArtinMap_spec₂ ClassFieldsTheory.classFieldTheory_of_reciprocity.gr E.K).2.1 x.v P hP x.ov b _ σ (isLocalIdeleAtFinitePlace_localIdele _ _) hσ'
  refine ⟨⟨σ, σ.2.2⟩, σ.2.1, fun h0 => ?_, e⟩
  have hd := phi_deg (phi_spec ClassFieldsTheory.classFieldTheory_of_reciprocity.lr x) hσ'
  rw [h0] at hd
  have hW : (σ : G) ∈ x.W := (weil.mem x σ).2 ⟨0, hd⟩
  exact ((weil.ker x σ hW).1.1 (weil.uniq x σ 0 hd)).1

theorem decomp (h : Adm E a) {x : Gal E.F → M} (hx : Coc E a x) (f₀ : GroupRingModuleOfAction O.aX →ₗ[IntegralGroupRing₂ E.Γ] GroupRingModule E a h)
    (hf₀ : ∀ n : Gal E.F, E.p n = 1 → x n = f₀ (O.r n))
    (hD : ∀ (P : E.T) (g : Gal E.F), (g : G) ∈ Dec P.1 → E.p g = 1 → x g = 0) (W : Finset (ClassFieldsTheory.Pl E.K))
    (hW : ∀ v : ClassFieldsTheory.Pl E.K, v ∉ W → (∀ i (γ : E.Γ), γ • E.y i ≠ v) →
      ∀ g : Gal E.F, (g : G) ∈ Ine (ptV E.K v).P → x g = 0)
    (u : GroupRingModuleOfAction O.aJ) (hu : u ∈ O.U) (hu0 : ∀ w ∈ W, O.pr w u = 0) : f₀ (O.Φ u) = 0 := by
  have hle : Gal E.K ≤ Gal E.F := IsPerfectModEll.gal_le (E := E)
  have key : ∀ g : Gal E.K, f₀ (GroupRingModuleOfAction.mk _ (toAb g)) = x ⟨g, hle g.2⟩ := fun g => by
    rw [hf₀ _ (E.p_one.2 g.2), IsPerfectModEll.r_of O _ g.2]
  let Y : Subgroup (Ab (Gal E.K)) :=
    { carrier := {z | f₀ (GroupRingModuleOfAction.mk _ z) = 0}
      one_mem' := by
        show f₀ (GroupRingModuleOfAction.mk _ 1) = 0
        exact (congrArg f₀ (GroupRingModuleOfAction.ext rfl : GroupRingModuleOfAction.mk O.aX 1 = 0)).trans (map_zero f₀)
      mul_mem' := fun {z z'} hz hz' => by
        show f₀ (GroupRingModuleOfAction.mk _ (z * z')) = 0
        rw [show GroupRingModuleOfAction.mk O.aX (z * z') = GroupRingModuleOfAction.mk _ z + GroupRingModuleOfAction.mk _ z' from rfl, map_add, hz, hz', add_zero]
      inv_mem' := fun {z} hz => by
        show f₀ (GroupRingModuleOfAction.mk _ z⁻¹) = 0
        rw [show GroupRingModuleOfAction.mk O.aX z⁻¹ = -GroupRingModuleOfAction.mk _ z from rfl, map_neg, hz, neg_zero] }
  have hY : IsOpen (Y : Set (Ab (Gal E.K))) := by
    obtain ⟨N, hN, hxN⟩ := hx.2
    have h1 : IsOpen ((QuotientGroup.mk : Gal E.K → Ab (Gal E.K)) ⁻¹' Y) := by
      refine Subgroup.isOpen_mono (H₁ := (Gal N).comap (Gal E.K).subtype)
        (H₂ := Y.comap (QuotientGroup.mk' _)) (fun n hn => ?_) ((isOpen_Gal N).preimage continuous_subtype_val)
      change f₀ (GroupRingModuleOfAction.mk _ (toAb n)) = 0
      rw [key]; exact hxN _ hn
    have := QuotientGroup.isOpenMap_coe (N := (commutator (Gal E.K)).topologicalClosure) _ h1
    rwa [Set.image_preimage_eq _ (QuotientGroup.mk_surjective)] at this
  let Z : Subgroup (IdeleGroup₄ E.K) := Y.comap (globalArtinMap₂ E.K)
  have hZ : IsClosed (Z : Set (IdeleGroup₄ E.K)) :=
    Z.isClosed_of_isOpen (hY.preimage (globalArtinMap_spec₂ ClassFieldsTheory.classFieldTheory_of_reciprocity.gr E.K).1)
  have e0 : O.Φ u = GroupRingModuleOfAction.mk _ (globalArtinMap₂ E.K (1, u.val)) := GroupRingModuleOfAction.ext (O.hΦ u)
  rw [e0]
  change ((1, u.val) : IdeleGroup₄ E.K) ∈ Z
  refine hZ.mem_of_tendsto (tends_prod (1, u.val)) (Eventually.of_forall fun S => Z.prod_mem fun v _ => ?_)
  change f₀ (GroupRingModuleOfAction.mk _ (globalArtinMap₂ E.K (atI v (evI v (1, u.val))))) = 0
  by_cases hv : v ∈ W
  · have e1 := IsPerfectModEll.ideleComponent_proj O v u
    rw [hu0 v hv, IsPerfectModEll.evI_zero] at e1
    rw [← e1, map_one, map_one]; exact Y.one_mem
  obtain ⟨g, hgD, hgI, hg⟩ := phiLoc v (ptV E.K v).max (ptV E.K v).ov (evI v (1, u.val))
  rw [hg, key]
  by_cases hT : ∃ i, ∃ γ : E.Γ, γ • E.y i = v
  · obtain ⟨i, γ, hγ⟩ := hT
    obtain ⟨s, rfl⟩ := E.p_surj γ
    have e2 : IsPerfectModEll.ptK E (ptV E.K v).P (ptV E.K v).max =
        IsPerfectModEll.ptK E ((s : G) • i.1) (WeilDeligneTheory.A.max_smul (E.reps.1 i.1 i.2) _) := by
      rw [IsPerfectModEll.place_of_placePoint_eq, ← IsPerfectModEll.smul_pt, ← IsPerfectModEll.y_eq, hγ]
      exact E.reps.1 i.1 i.2
    obtain ⟨n, hn, e3⟩ := IsPerfectModEll.pt_same E _ _ e2
    let t : Gal E.F := s⁻¹ * ⟨n, hle hn⟩
    have ht : (t : G) • (ptV E.K v).P = i.1 := by
      simp only [t, Subgroup.coe_mul, Subgroup.coe_inv, mul_smul, ← e3, inv_smul_smul]
    have hD' : ((t * ⟨g, hle g.2⟩ * t⁻¹ : Gal E.F) : G) ∈ Dec i.1 := by
      change ((t * ⟨g, hle g.2⟩ * t⁻¹ : Gal E.F) : G) • i.1 = i.1
      rw [← ht]
      simp only [Subgroup.coe_mul, Subgroup.coe_inv, mul_smul, inv_smul_smul]
      rw [show (g : G) • (ptV E.K v).P = (ptV E.K v).P from hgD]
    have h4 := hD i _ hD' (E.p_one.2 (E.gal.2 t t.2 g g.2))
    rw [hx.conj h t _ g.2] at h4
    exact (a t).map_eq_zero_iff.1 h4
  · push Not at hT
    exact hW v hv hT _ (hgI (mem_completionUnits_iff_ord.1 ((O.hU u).1 hu v hT)))

end SplittingFieldTranslation
end PolarisedDeformation.GreenbergWilesCohomology
end
end
section

open scoped NumberField Pointwise Classical Topology
open CharactersWithLocalConditions AutomorphyLiftingStatement WeilDeligneTheory WeilDeligneTheory.F WeilDeligneTheory.A NumberField Filter
set_option linter.unusedSectionVars false
noncomputable section
namespace PolarisedDeformation.GreenbergWilesCohomology
namespace SplittingFieldTranslation
variable {l : ℕ} {E : Dat l} (O : Obj E) {w : ClassFieldsTheory.Pl E.K}

def extendUnitCharacter₃ (χ : CompletionUnits w →* Multiplicative (ZMod l)) : (FinitePlaceCompletion w)ˣ →* Multiplicative (ZMod l) where
  toFun b := χ ⟨b * (ex_pi w).choose ^ (-od b), split (ex_pi w).choose_spec b⟩
  map_one' := by
    rw [← map_one χ]; congr 1; apply Subtype.ext
    simp [od]
  map_mul' b c := by
    rw [← map_mul]; congr 1; apply Subtype.ext
    simp only [Subgroup.coe_mul, completion_ord_mul, neg_add, zpow_add]
    rw [mul_mul_mul_comm, ← mul_assoc]

theorem extendUnitCharacter_unit₃ (χ : CompletionUnits w →* Multiplicative (ZMod l)) (b : CompletionUnits w) : extendUnitCharacter₃ χ b = χ b := by
  change χ _ = χ b; congr 1; apply Subtype.ext
  simp [mem_completionUnits_iff_ord.1 b.2]

def ideleLocalCharacter (χ : CompletionUnits w →* Multiplicative (ZMod l)) : GroupRingModuleOfAction O.aJ →+ ZMod l where
  toFun a := Multiplicative.toAdd (extendUnitCharacter₃ χ (evI w (1, a.val)))
  map_zero' := by rw [IsPerfectModEll.evI_zero, map_one]; rfl
  map_add' a b := by
    rw [← toAdd_mul, ← map_mul, ← map_mul]; congr 3

variable {O} (hF : O.IsClassFieldData) (hw : ∀ i (γ : E.Γ), γ • E.y i ≠ w) (χ : CompletionUnits w →* Multiplicative (ZMod l))

include hF hw in
theorem exPsi : ∃ F : LocalPresentationModule O →+ ZMod l, (∀ a, F (inJ E.p E.D O.ρ a) = ideleLocalCharacter O χ a) ∧
    ∀ (γ : E.Γ) i g, F (o γ • dd E.p E.D O.ρ i g) = 0 :=
  Sp.exists_addMonoidHom_from_Sp (ideleLocalCharacter O χ) (fun _ _ _ => 0) (fun _ _ _ _ => by rw [add_zero]) fun γ i n hn => by
    have e1 : O.pr (E.y i) (O.ρ i n) = O.ρ i n := (hF.ρ_range i _).2 ⟨n, n.2, hn, rfl⟩
    rw [← e1, hF.projectionSmul₂]
    change (0 : ZMod l) = Multiplicative.toAdd (extendUnitCharacter₃ χ (evI w (1, (O.pr _ _).val)))
    rw [IsPerfectModEll.ideleComponent_proj_of_ne O (hw i γ).symm, map_one]; rfl

def presentationLocalCharacter : LocalPresentationModule O →+ ZMod l := (exPsi hF hw χ).choose
theorem presentationLocalCharacter_inclusion (a) : presentationLocalCharacter hF hw χ (inJ E.p E.D O.ρ a) = ideleLocalCharacter O χ a := (exPsi hF hw χ).choose_spec.1 a
theorem presentationLocalCharacter_localCocycle (γ : E.Γ) (i g) : presentationLocalCharacter hF hw χ (o γ • dd E.p E.D O.ρ i g) = 0 :=
  (exPsi hF hw χ).choose_spec.2 γ i g

end SplittingFieldTranslation
end PolarisedDeformation.GreenbergWilesCohomology
end
end
section

open scoped NumberField Pointwise Classical Topology
open CharactersWithLocalConditions AutomorphyLiftingStatement WeilDeligneTheory WeilDeligneTheory.F WeilDeligneTheory.A NumberField Filter
set_option linter.unusedSectionVars false
noncomputable section
namespace PolarisedDeformation.GreenbergWilesCohomology.U
open SplittingFieldTranslation
variable {l : ℕ} {E : Dat l} {O : Obj E} {w : ClassFieldsTheory.Pl E.K}

def odJ (O : Obj E) (w : ClassFieldsTheory.Pl E.K) : GroupRingModuleOfAction O.aJ →+ ZMod l where
  toFun a := (od (evI w (1, a.val)) : ℤ)
  map_zero' := by rw [IsPerfectModEll.evI_zero]; simp [od]
  map_add' a b := by
    rw [← Int.cast_add, ← completion_ord_mul, ← map_mul, Prod.mk_mul_mk, one_mul]; rfl

theorem exists_pow_eq_of_kummer (hF : O.IsClassFieldData) (hw : ∀ i (γ : E.Γ), γ • E.y i ≠ w) (b : GroupRingModuleOfAction E.aK) (c : SpU E.p E.D O.ρ O.U)
    (y : LocalPresentationModule O) (e : inJ E.p E.D O.ρ (O.κ b) = c - l • y) :
    (l : ℤ) ∣ od (evI w (principalIdele₄ E.K b.val)) ∧ ∀ χ : CompletionUnits w →* Multiplicative (ZMod l),
      (∀ u, χ u = 1 ↔ ∃ z : (FinitePlaceCompletion w)ˣ, (u : (FinitePlaceCompletion w)ˣ) = z ^ l) → presentationLocalCharacter hF hw χ c = 0 →
      ∃ z, evI w (principalIdele₄ E.K b.val) = z ^ l := by
  have ev : evI w (1, (O.κ b).val) = evI w (principalIdele₄ E.K b.val) := by rw [O.hκ]; rfl
  have lz : ∀ x : ZMod l, l • x = 0 := fun x => by rw [nsmul_eq_mul, ZMod.natCast_self, zero_mul]
  obtain ⟨F, F1, F2⟩ : ∃ F : LocalPresentationModule O →+ ZMod l, (∀ a, F (inJ E.p E.D O.ρ a) = odJ O w a) ∧
      ∀ (γ : E.Γ) i g, F (o γ • dd E.p E.D O.ρ i g) = 0 :=
    Sp.exists_addMonoidHom_from_Sp (odJ O w) (fun _ _ _ => 0) (fun _ _ _ _ => by rw [add_zero]) fun γ i n hn => by
      have e1 : O.pr (E.y i) (O.ρ i n) = O.ρ i n := (hF.ρ_range i _).2 ⟨n, n.2, hn, rfl⟩
      rw [← e1, hF.projectionSmul₂]
      change (0 : ZMod l) = (od (evI w (1, (O.pr _ _).val)) : ℤ)
      rw [IsPerfectModEll.ideleComponent_proj_of_ne O (hw i γ).symm]; simp [od]
  have Fc : F c = 0 := by
    obtain ⟨_, ⟨a, ha, rfl⟩, z, hz, h⟩ := Submodule.mem_sup.1 (mem_SpU.1 c.2)
    have h1 : ∀ γ : E.Γ, F (o γ • z) = 0 := by
      clear h
      induction hz using Submodule.span_induction with
      | mem x hx => obtain ⟨i, g, rfl⟩ := hx; exact fun γ => F2 γ i g
      | zero => intro γ; rw [smul_zero, map_zero]
      | add x y _ _ hx hy => intro γ; rw [smul_add, map_add, hx, hy, add_zero]
      | smul t x _ hx =>
        intro γ
        refine IntegralGroupRing₂.ind (q := fun t => F (o γ • t • x) = 0) t (fun g => by rw [o_smul_smul, hx])
          (fun s t hs ht => by rw [add_smul, smul_add, map_add, hs, ht, add_zero]) fun n s hs => ?_
        rw [smul_assoc, smul_comm, map_zsmul, hs, smul_zero]
    have h2 := h1 1
    rw [o_one_smul] at h2
    rw [← h, map_add, h2, F1, add_zero]
    change ((od (evI w (1, a.val)) : ℤ) : ZMod l) = 0
    rw [show od (evI w (1, a.val)) = 0 from (O.hU a).1 ha w hw, Int.cast_zero]
  have d : (l : ℤ) ∣ od (evI w (principalIdele₄ E.K b.val)) := by
    have := congrArg F e
    rw [F1, map_sub, Fc, map_nsmul, lz, sub_zero] at this
    rw [← ev]; exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 this
  refine ⟨d, fun χ hχ h => ?_⟩
  have := congrArg (presentationLocalCharacter hF hw χ) e
  rw [presentationLocalCharacter_inclusion, map_sub, h, map_nsmul, lz, sub_zero] at this
  change Multiplicative.toAdd (extendUnitCharacter₃ χ (evI w (1, (O.κ b).val))) = 0 at this
  rw [ev] at this
  obtain ⟨z, hz⟩ := (hχ _).1 this
  obtain ⟨j, hj⟩ := d
  refine ⟨z * (ex_pi w).choose ^ j, ?_⟩
  rw [mul_pow, ← hz, ← zpow_natCast, ← zpow_mul, mul_comm j, ← hj]
  simp
end PolarisedDeformation.GreenbergWilesCohomology.U
end
end
section

open scoped NumberField Pointwise Classical Topology
open CharactersWithLocalConditions AutomorphyLiftingStatement WeilDeligneTheory WeilDeligneTheory.F WeilDeligneTheory.A NumberField Filter
set_option linter.unusedSectionVars false
noncomputable section
namespace PolarisedDeformation.GreenbergWilesCohomology
namespace SplittingFieldTranslation

theorem orbit_sum {Γ Y V : Type} [Group Γ] [Fintype Γ] [MulAction Γ Y] [AddCommMonoid V] (w : Y)
    (F : Y → V) : ∑ γ : Γ, F (γ • w) =
      Nat.card (MulAction.stabilizer Γ w) • ∑ y ∈ Finset.univ.image (fun γ : Γ => γ • w), F y := by
  rw [Finset.sum_comp, Finset.smul_sum]
  refine Finset.sum_congr rfl fun y hy => ?_
  obtain ⟨δ, -, rfl⟩ := Finset.mem_image.1 hy
  congr 1
  rw [Nat.card_eq_fintype_card, ← Finset.card_univ (α := MulAction.stabilizer Γ w)]
  refine Finset.card_bij (fun γ hγ => (⟨δ⁻¹ * γ, by
      rw [MulAction.mem_stabilizer_iff, mul_smul, (Finset.mem_filter.1 hγ).2, inv_smul_smul]⟩ :
        MulAction.stabilizer Γ w)) (fun _ _ => Finset.mem_univ _) (fun γ _ γ' _ e => ?_)
    (fun s _ => ⟨δ * s, ?_, ?_⟩)
  · simpa using congrArg Subtype.val e
  · rw [Finset.mem_filter]; exact ⟨Finset.mem_univ _, by rw [mul_smul, MulAction.mem_stabilizer_iff.1 s.2]⟩
  · apply Subtype.ext; simp

variable {l : ℕ} {E : Dat l} {k M : Type} [Field k] [AddCommGroup M] [Module k M] {a : G → M ≃ₗ[k] M}
  (h : Adm E a) (O : Obj E)

def LocalArtinMap₃ (f₀ : GroupRingModuleOfAction O.aX →ₗ[IntegralGroupRing₂ E.Γ] GroupRingModule E a h) (w : ClassFieldsTheory.Pl E.K) : Additive (FinitePlaceCompletion w)ˣ →+ GroupRingModule E a h :=
  AddMonoidHom.mk' (fun b => f₀ (O.Φ (GroupRingModuleOfAction.mk _ (atI w (Additive.toMul b)).2))) fun b c => by
    rw [← map_add, ← map_add, toMul_add, map_mul]; rfl

theorem locP [NeZero l] (f₀ : GroupRingModuleOfAction O.aX →ₗ[IntegralGroupRing₂ E.Γ] GroupRingModule E a h) (w : ClassFieldsTheory.Pl E.K) (hl : ∀ m : GroupRingModule E a h, l • m = 0)
    (χ : CompletionUnits w →* Multiplicative (ZMod l)) (hχ : ∀ u, χ u = 1 → ∃ z : (FinitePlaceCompletion w)ˣ, (u : (FinitePlaceCompletion w)ˣ) = z ^ l)
    (b₀ : CompletionUnits w) (hb₀ : χ b₀ = Multiplicative.ofAdd 1) (b : CompletionUnits w) :
    LocalArtinMap₃ h O f₀ w (Additive.ofMul (b : (FinitePlaceCompletion w)ˣ)) =
      (Multiplicative.toAdd (χ b)).val • LocalArtinMap₃ h O f₀ w (Additive.ofMul (b₀ : (FinitePlaceCompletion w)ˣ)) := by
  set t := Multiplicative.toAdd (χ b)
  have e1 : χ (b * (b₀ ^ t.val)⁻¹) = 1 := by
    rw [map_mul, map_inv, map_pow, hb₀, ← ofAdd_nsmul, nsmul_one, ZMod.natCast_zmod_val]
    exact mul_inv_cancel _
  obtain ⟨z, hz⟩ := hχ _ e1
  have e2 : (b : (FinitePlaceCompletion w)ˣ) = z ^ l * (b₀ : (FinitePlaceCompletion w)ˣ) ^ t.val := by
    rw [← hz]; simp
  rw [e2, ofMul_mul, map_add, ofMul_pow, map_nsmul, hl, zero_add, ofMul_pow, map_nsmul]

end SplittingFieldTranslation
end PolarisedDeformation.GreenbergWilesCohomology
end
end
section

open scoped NumberField Pointwise Classical Topology
open CharactersWithLocalConditions AutomorphyLiftingStatement WeilDeligneTheory WeilDeligneTheory.F WeilDeligneTheory.A NumberField Filter
set_option linter.unusedSectionVars false
noncomputable section
namespace PolarisedDeformation.GreenbergWilesCohomology
namespace SplittingFieldTranslation
variable {l : ℕ} {E : Dat l} {k M : Type} [Field k] [AddCommGroup M] [Module k M] {a : G → M ≃ₗ[k] M}
  {Q : Finset (Ideal Zb)} (hQ : Reps E.F Q)

abbrev placeBelowMember (P : Q) : ClassFieldsTheory.Pl E.K := IsPerfectModEll.ptK E P.1 (hQ.1 P.1 P.2)

theorem smul_place_ne_auxiliaryPlace₂ (hQT : ∀ P ∈ Q, Out E.F E.T P) (P : Q) : ∀ i (γ : E.Γ), γ • E.y i ≠ placeBelowMember hQ P :=
  fun i γ => U.off (hQ.1 P.1 P.2) (hQT P.1 P.2) i γ

theorem eq_of_smul_auxiliaryPlace_eq₂ {P P' : Q} {γ γ' : E.Γ} (e : γ • placeBelowMember hQ P = γ' • placeBelowMember hQ P') : P = P' := by
  obtain ⟨s, rfl⟩ := E.p_surj γ
  obtain ⟨s', rfl⟩ := E.p_surj γ'
  rw [IsPerfectModEll.smul_pt, IsPerfectModEll.smul_pt] at e
  obtain ⟨κ, hκ, e2⟩ := IsPerfectModEll.pt_same E _ _ e
  refine Subtype.ext (hQ.2 P.1 P.2 P'.1 P'.2 ⟨(s' : G)⁻¹ * κ * s, ?_, ?_⟩)
  · exact mul_mem (mul_mem (inv_mem s'.2) (IsPerfectModEll.gal_le hκ)) s.2
  · rw [mul_smul, mul_smul, ← e2, inv_smul_smul]

theorem outside_of_not_mem_auxiliaryPlace_orbits (v : ClassFieldsTheory.Pl E.K)
    (hv : v ∉ Finset.univ.biUnion fun P : Q => Finset.univ.image fun γ : E.Γ => γ • placeBelowMember hQ P) :
    Out E.F Q (ptV E.K v).P := by
  rintro P' hP' ⟨s, hs, e⟩
  refine hv (Finset.mem_biUnion.2 ⟨⟨P', hP'⟩, Finset.mem_univ _, Finset.mem_image.2 ⟨E.p ⟨s, hs⟩,
    Finset.mem_univ _, ?_⟩⟩)
  rw [IsPerfectModEll.smul_pt]
  refine Eq.trans ?_ (IsPerfectModEll.place_of_placePoint_eq v)
  exact IsPerfectModEll.pt_congr E _ _ e.symm

theorem stepB [NeZero l] (h : Adm E a) {O : Obj E} (hF : O.IsClassFieldData) (hQT : ∀ P ∈ Q, Out E.F E.T P)
    (hl : ∀ m : GroupRingModule E a h, l • m = 0) {x : Gal E.F → M} (hx : Coc E a x)
    (f₀ : GroupRingModuleOfAction O.aX →ₗ[IntegralGroupRing₂ E.Γ] GroupRingModule E a h) (hf₀ : ∀ n : Gal E.F, E.p n = 1 → x n = f₀ (O.r n))
    (hDK : ∀ (P : E.T) (g : Gal E.F), (g : G) ∈ Dec P.1 → E.p g = 1 → x g = 0)
    (hUnr : ∀ P : Ideal Zb, P.IsMaximal → Out E.F E.T P → Out E.F Q P → ∀ g : Gal E.F,
      (g : G) ∈ Ine P → x g = 0)
    (χ : ∀ P : Q, CompletionUnits (placeBelowMember hQ P) →* Multiplicative (ZMod l))
    (hχ : ∀ P u, χ P u = 1 → ∃ z : (FinitePlaceCompletion (placeBelowMember hQ P))ˣ, (u : (FinitePlaceCompletion (placeBelowMember hQ P))ˣ) = z ^ l)
    (b₀ : ∀ P : Q, CompletionUnits (placeBelowMember hQ P)) (hb₀ : ∀ P, χ P (b₀ P) = Multiplicative.ofAdd 1)
    (hst : ∀ P : Q, ((Nat.card (MulAction.stabilizer E.Γ (placeBelowMember hQ P)) : k) ≠ 0))
    (u : GroupRingModuleOfAction O.aJ) (hu : u ∈ O.U) :
    f₀ (O.Φ u) = ∑ P : Q, ∑ γ : E.Γ, (ideleLocalCharacter O (χ P) (o γ⁻¹ • u)).val • o γ •
      ((Nat.card (MulAction.stabilizer E.Γ (placeBelowMember hQ P)) : k)⁻¹ •
        LocalArtinMap₃ h O f₀ (placeBelowMember hQ P) (Additive.ofMul ((b₀ P : CompletionUnits _) : (FinitePlaceCompletion (placeBelowMember hQ P))ˣ))) := by
  set W : Finset (ClassFieldsTheory.Pl E.K) := Finset.univ.biUnion fun P : Q => Finset.univ.image fun γ : E.Γ =>
    γ • placeBelowMember hQ P with hWdef
  set u' := u - ∑ v ∈ W, O.pr v u with hu'def
  have hu' : u' ∈ O.U := O.U.sub_mem hu (O.U.sum_mem fun v _ => hF.projection_on_subgroup v u hu)
  have hu0 : ∀ v ∈ W, O.pr v u' = 0 := fun v hv => by
    rw [hu'def, map_sub, map_sum, Finset.sum_eq_single_of_mem v hv fun v' _ ne => hF.projectionOrthogonal₂ v v' u ne.symm,
      hF.pr_idem, sub_self]
  have hdec := decomp O h hx f₀ hf₀ hDK W (fun v hv hT g hg => hUnr _ (ptV E.K v).max (IsPerfectModEll.out_w hT)
    (outside_of_not_mem_auxiliaryPlace_orbits hQ v hv) g hg) u' hu' hu0
  have e1 : f₀ (O.Φ u) = ∑ v ∈ W, f₀ (O.Φ (O.pr v u)) := by
    have : u = u' + ∑ v ∈ W, O.pr v u := by rw [hu'def, sub_add_cancel]
    conv_lhs => rw [this]
    rw [map_add, map_add, hdec, zero_add, map_sum, map_sum]
  rw [e1, hWdef, Finset.sum_biUnion (fun P _ P' _ hne => Finset.disjoint_left.2 fun v hv hv' => by
    obtain ⟨γ, -, rfl⟩ := Finset.mem_image.1 hv
    obtain ⟨γ', -, e⟩ := Finset.mem_image.1 hv'
    exact hne (eq_of_smul_auxiliaryPlace_eq₂ hQ e).symm)]
  refine Finset.sum_congr rfl fun P _ => ?_
  set w := placeBelowMember hQ P
  set c : k := (Nat.card (MulAction.stabilizer E.Γ w) : k)
  have hγ : ∀ γ : E.Γ, f₀ (O.Φ (O.pr (γ • w) u)) = (ideleLocalCharacter O (χ P) (o γ⁻¹ • u)).val • o γ •
      LocalArtinMap₃ h O f₀ w (Additive.ofMul ((b₀ P : CompletionUnits _) : (FinitePlaceCompletion w)ˣ)) := fun γ => by
    have huγ : o γ⁻¹ • u ∈ O.U := O.U.smul_mem _ hu
    have e2 : O.pr (γ • w) u = o γ • O.pr w (o γ⁻¹ • u) := by
      rw [hF.projectionSmul₂, o_smul_smul, mul_inv_cancel, o_one_smul]
    have hb : evI w (1, (o γ⁻¹ • u).val) ∈ CompletionUnits w := (O.hU _).1 huγ w (smul_place_ne_auxiliaryPlace₂ hQ hQT P)
    have e3 : O.pr w (o γ⁻¹ • u) = GroupRingModuleOfAction.mk _ (atI w (⟨_, hb⟩ : CompletionUnits w)).2 := GroupRingModuleOfAction.ext (O.hpr w _)
    have e4 : ideleLocalCharacter O (χ P) (o γ⁻¹ • u) = Multiplicative.toAdd (χ P ⟨_, hb⟩) :=
      congrArg Multiplicative.toAdd (extendUnitCharacter_unit₃ (χ P) ⟨_, hb⟩)
    rw [e2, map_smul, map_smul, e3, e4, ← smul_comm (o γ)]
    congr 1
    exact locP h O f₀ w hl (χ P) (hχ P) (b₀ P) (hb₀ P) ⟨_, hb⟩
  have ho := orbit_sum (Γ := E.Γ) w fun v => f₀ (O.Φ (O.pr v u))
  rw [Finset.sum_congr rfl fun γ _ => hγ γ] at ho
  have e5 : ∑ v ∈ Finset.univ.image fun γ : E.Γ => γ • w, f₀ (O.Φ (O.pr v u)) =
      c⁻¹ • ∑ γ : E.Γ, (ideleLocalCharacter O (χ P) (o γ⁻¹ • u)).val • o γ •
        LocalArtinMap₃ h O f₀ w (Additive.ofMul ((b₀ P : CompletionUnits _) : (FinitePlaceCompletion w)ˣ)) := by
    rw [ho, ← Nat.cast_smul_eq_nsmul k, smul_smul, inv_mul_cancel₀ (hst P), one_smul]
  rw [e5, Finset.smul_sum]
  refine Finset.sum_congr rfl fun γ _ => ?_
  rw [smul_comm c⁻¹, smul_comm (o γ) c⁻¹]

end SplittingFieldTranslation
end PolarisedDeformation.GreenbergWilesCohomology
end
end
section

open scoped NumberField Pointwise Classical Topology
open CharactersWithLocalConditions AutomorphyLiftingStatement WeilDeligneTheory WeilDeligneTheory.F WeilDeligneTheory.A NumberField Filter
set_option linter.unusedSectionVars false
noncomputable section
namespace PolarisedDeformation.GreenbergWilesCohomology
namespace SplittingFieldTranslation
variable {l : ℕ} {E : Dat l} {k M : Type} [Field k] [AddCommGroup M] [Module k M] {a : G → M ≃ₗ[k] M}
  {Q : Finset (Ideal Zb)} (hQ : Reps E.F Q) {O : Obj E}

def auxiliaryPrimeCharacter (hF : O.IsClassFieldData) (hQT : ∀ P ∈ Q, Out E.F E.T P) (χ : ∀ P : Q, CompletionUnits (placeBelowMember hQ P) →* Multiplicative (ZMod l))
    (P : Q) : SpU E.p E.D O.ρ O.U →+ ZMod l :=
  (presentationLocalCharacter hF (smul_place_ne_auxiliaryPlace₂ hQ hQT P) (χ P)).comp (SpU E.p E.D O.ρ O.U).subtype.toAddMonoidHom

set_option maxHeartbeats 1000000 in
theorem exists_hom_of_framedCocycle [NeZero l] (h : Adm E a) (hF : O.IsClassFieldData) (hQT : ∀ P ∈ Q, Out E.F E.T P)
    (hl : ∀ m : GroupRingModule E a h, l • m = 0) (e : Ideal Zb → M)
    (χ : ∀ P : Q, CompletionUnits (placeBelowMember hQ P) →* Multiplicative (ZMod l))
    (hχ : ∀ P u, χ P u = 1 → ∃ z : (FinitePlaceCompletion (placeBelowMember hQ P))ˣ, (u : (FinitePlaceCompletion (placeBelowMember hQ P))ˣ) = z ^ l)
    (b₀ : ∀ P : Q, CompletionUnits (placeBelowMember hQ P)) (hb₀ : ∀ P, χ P (b₀ P) = Multiplicative.ofAdd 1)
    (hst : ∀ P : Q, ((Nat.card (MulAction.stabilizer E.Γ (placeBelowMember hQ P)) : k) ≠ 0))
    (z : (Gal E.F → M) × (E.T ⊕ InfinitePlace E.F → M))
    (hz : (z.1, fun P => z.2 (.inl P)) ∈ FramedCocycles E.F a E.T Q e ∧
      ∀ v, z.1 (E.c v) = a (E.c v) (z.2 (.inr v)) - z.2 (.inr v)) :
    ∃ f : GlobalPresentationModule O →ₗ[IntegralGroupRing₂ E.Γ] GroupRingModule E a h, dat h f = z ∧ ∃ m : Q → GroupRingModule E a h,
      (∀ P, m P ∈ (Submodule.span k {(e P.1 : GroupRingModule E a h)}).toAddSubgroup) ∧
      ∀ c : SpU E.p E.D O.ρ O.U, f (dm O hF c) =
        ∑ P, ∑ γ : E.Γ, (auxiliaryPrimeCharacter hQ hF hQT χ P (o γ⁻¹ • c)).val • o γ • m P := by
  obtain ⟨x, α⟩ := z
  obtain ⟨⟨hZ1, hDec, hUnr, hIne⟩, hc⟩ := hz
  simp only at hZ1 hDec hUnr hIne hc
  obtain ⟨f₀, f, hdat, hf₀, hfI, hfd⟩ := ofPair O h hF (x := x) hZ1 α hDec hc
  have hDK : ∀ (P : E.T) (g : Gal E.F), (g : G) ∈ Dec P.1 → E.p g = 1 → x g = 0 := fun P g hg hp => by
    rw [hDec P g hg, h.triv _ (E.p_one.1 hp)]; simp
  have hle : Gal E.K ≤ Gal E.F := IsPerfectModEll.gal_le (E := E)
  have mem : ∀ P : Q, LocalArtinMap₃ h O f₀ (placeBelowMember hQ P) (Additive.ofMul ((b₀ P : CompletionUnits _) : (FinitePlaceCompletion (placeBelowMember hQ P))ˣ)) ∈
      Submodule.span k {(e P.1 : GroupRingModule E a h)} := fun P => by
    obtain ⟨g, -, hgI, hg⟩ := phiLoc (placeBelowMember hQ P) (hQ.1 P.1 P.2) (ptP E.K E.fd P.1 (hQ.1 P.1 P.2)).ov
      ((b₀ P : CompletionUnits _) : (FinitePlaceCompletion (placeBelowMember hQ P))ˣ)
    have e1 : O.Φ (GroupRingModuleOfAction.mk _ (atI (placeBelowMember hQ P) ((b₀ P : CompletionUnits _) : (FinitePlaceCompletion (placeBelowMember hQ P))ˣ)).2) = GroupRingModuleOfAction.mk _ (toAb g) :=
      GroupRingModuleOfAction.ext (by rw [O.hΦ, GroupRingModuleOfAction.val_mk, GroupRingModuleOfAction.val_mk, IsPerfectModEll.one_at, hg])
    change f₀ (O.Φ (GroupRingModuleOfAction.mk _ (atI (placeBelowMember hQ P) ((b₀ P : CompletionUnits _) : (FinitePlaceCompletion (placeBelowMember hQ P))ˣ)).2)) ∈ _
    rw [e1]
    have e2 : f₀ (GroupRingModuleOfAction.mk _ (toAb g)) = x ⟨g, hle g.2⟩ := by
      rw [hf₀ _ (E.p_one.2 g.2), IsPerfectModEll.r_of O _ g.2]
    rw [e2]
    obtain ⟨t, ht⟩ := hIne P.1 P.2 ⟨g, hle g.2⟩ (hgI (mem_completionUnits_iff_ord.1 (b₀ P).2))
    rw [ht]
    exact (Submodule.span k {(e P.1 : GroupRingModule E a h)}).smul_mem t (Submodule.subset_span (Set.mem_singleton _))
  let m : Q → GroupRingModule E a h := fun P => ((Nat.card (MulAction.stabilizer E.Γ (placeBelowMember hQ P)) : k)⁻¹ : k) •
    LocalArtinMap₃ h O f₀ (placeBelowMember hQ P) (Additive.ofMul ((b₀ P : CompletionUnits _) : (FinitePlaceCompletion (placeBelowMember hQ P))ˣ))
  refine ⟨f, hdat, m, fun P => Submodule.smul_mem _ _ (mem P), fun c => ?_⟩
  obtain ⟨y, hy, s, hs, hys⟩ := Submodule.mem_sup.1 (mem_SpU.1 c.2)
  obtain ⟨u, hu, rfl⟩ := hy
  have hs0 : f (dm O hF s) = 0 := by
    have : Submodule.span (IntegralGroupRing₂ E.Γ) {w | ∃ i g, w = dd E.p E.D O.ρ i g} ≤ LinearMap.ker (f ∘ₗ dm O hF) :=
      Submodule.span_le.2 (by rintro _ ⟨i, g, rfl⟩; exact hfd i g)
    exact this hs
  let V : Submodule (IntegralGroupRing₂ E.Γ) (LocalPresentationModule O) := mkSub
    { carrier := {t | ∀ (δ : E.Γ) (P : Q), presentationLocalCharacter hF (smul_place_ne_auxiliaryPlace₂ hQ hQT P) (χ P) (o δ • t) = 0}
      zero_mem' := fun δ P => by rw [smul_zero, map_zero]
      add_mem' := fun ha hb δ P => by rw [smul_add, map_add, ha, hb, add_zero]
      neg_mem' := fun ha δ P => by rw [smul_neg, map_neg, ha, neg_zero] }
    fun g t ht δ P => by rw [o_smul_smul]; exact ht _ P
  have hsψ : s ∈ V := (Submodule.span_le (p := V)).2 (by
    rintro _ ⟨i, g, rfl⟩ δ P; exact presentationLocalCharacter_localCocycle hF _ _ δ i g) hs
  have e5 : f (dm O hF c.1) = f₀ (O.Φ u) := by
    have h1 := congrArg (fun t => f (dm O hF t)) hys
    refine h1.symm.trans ?_
    show f (dm O hF (inJ E.p E.D O.ρ u + s)) = _
    rw [map_add (dm O hF), map_add f, hs0, add_zero, hfI u]
  have e6 : ∀ (P : Q) (γ : E.Γ), auxiliaryPrimeCharacter hQ hF hQT χ P (o γ⁻¹ • c) = ideleLocalCharacter O (χ P) (o γ⁻¹ • u) := fun P γ => by
    have h1 := congrArg (fun t => presentationLocalCharacter hF (smul_place_ne_auxiliaryPlace₂ hQ hQT P) (χ P) (o γ⁻¹ • t)) hys
    refine h1.symm.trans ?_
    show presentationLocalCharacter hF (smul_place_ne_auxiliaryPlace₂ hQ hQT P) (χ P) (o γ⁻¹ • (inJ E.p E.D O.ρ u + s)) = _
    rw [smul_add, map_add, hsψ γ⁻¹ P, add_zero, ← map_smul, presentationLocalCharacter_inclusion]
  refine e5.trans ((stepB hQ h hF hQT hl hZ1 f₀ hf₀ hDK hUnr χ hχ b₀ hb₀ hst u hu).trans ?_)
  refine Finset.sum_congr rfl fun P _ => Finset.sum_congr rfl fun γ _ => ?_
  rw [e6]

end SplittingFieldTranslation
end PolarisedDeformation.GreenbergWilesCohomology
end
end
section

open scoped NumberField Pointwise Classical Topology
open CharactersWithLocalConditions AutomorphyLiftingStatement WeilDeligneTheory WeilDeligneTheory.F WeilDeligneTheory.A NumberField Filter
set_option linter.unusedSectionVars false
noncomputable section
namespace PolarisedDeformation.GreenbergWilesCohomology
namespace SplittingFieldTranslation

instance actO (F : Fld) : DistribMulAction (Gal F) (Additive Qbˣ) where
  smul g ω := Additive.ofMul (Units.map (g : G).toRingEquiv.toMonoidHom (Additive.toMul ω))
  one_smul _ := Units.ext rfl
  mul_smul _ _ _ := Units.ext rfl
  smul_zero g := Units.ext (map_one (g : G))
  smul_add g _ _ := Units.ext (map_mul (g : G) _ _)

theorem smul_val {F : Fld} (g : Gal F) (ω : Additive Qbˣ) :
    ((Additive.toMul (g • ω) : Qbˣ) : Qb) = (g : G) (Additive.toMul ω : Qbˣ) := rfl

variable {l : ℕ} (E : Dat l)

def kap : GroupRingModuleOfAction E.aK →+ Additive Qbˣ :=
  AddMonoidHom.mk' (fun a => Additive.ofMul (Units.map (E.K.val : E.K →+* Qb) a.val)) fun _ _ => by
    rw [GroupRingModuleOfAction.val_add, map_mul]; rfl

theorem kap_val (a : GroupRingModuleOfAction E.aK) : ((Additive.toMul (kap E a) : Qbˣ) : Qb) = ((a.val : E.K) : Qb) := rfl

theorem kap_inj : Function.Injective (kap E) := fun _ _ e => GroupRingModuleOfAction.ext (Units.ext (Subtype.ext
  (congrArg (fun ω : Additive Qbˣ => ((Additive.toMul ω : Qbˣ) : Qb)) e)))

theorem kap_eqv (g : Gal E.F) (a : GroupRingModuleOfAction E.aK) : kap E (o (E.p g) • a) = g • kap E a := Units.ext (by
  change (((o (E.p g) • a).val : E.K) : Qb) = (g : G) ((a.val : E.K) : Qb)
  rw [GroupRingModuleOfAction.val_smul]; exact E.p_val g _)

theorem kap_fix (ω : Additive Qbˣ) (hω : ∀ g : Gal E.F, E.p g = 1 → g • ω = ω) :
    ω ∈ (kap E).range := by
  have hle : Gal E.K ≤ Gal E.F := IsPerfectModEll.gal_le (E := E)
  have hm : ∀ z : Qb, (∀ g : Gal E.F, E.p g = 1 → (g : G) z = z) → z ∈ E.K := fun z hz =>
    mem_of_fixed fun g hg => hz ⟨g, hle hg⟩ (E.p_one.2 hg)
  have h1 : ((Additive.toMul ω : Qbˣ) : Qb) ∈ E.K := hm _ fun g hg =>
    (congrArg (fun ω : Additive Qbˣ => ((Additive.toMul ω : Qbˣ) : Qb)) (hω g hg))
  have h2 : (((Additive.toMul ω)⁻¹ : Qbˣ) : Qb) ∈ E.K := hm _ fun g hg => by
    have := congrArg (fun ω : Additive Qbˣ => (((Additive.toMul ω)⁻¹ : Qbˣ) : Qb)) (hω g hg)
    simpa [smul_val] using this
  refine ⟨GroupRingModuleOfAction.mk _ ⟨⟨_, h1⟩, ⟨_, h2⟩, Subtype.ext (by simp), Subtype.ext (by simp)⟩, Units.ext rfl⟩

theorem kap_root (hl : 0 < l) (a : GroupRingModuleOfAction E.aK) : ∃ ω : Additive Qbˣ, l • ω = kap E a := by
  obtain ⟨z, hz⟩ := IsAlgClosed.exists_pow_nat_eq ((Additive.toMul (kap E a) : Qbˣ) : Qb) hl
  have hz0 : z ≠ 0 := by
    rintro rfl; rw [zero_pow hl.ne'] at hz; exact (Units.ne_zero _) hz.symm
  refine ⟨Additive.ofMul (Units.mk0 z hz0), ?_⟩
  rw [← ofMul_pow]
  change Additive.ofMul _ = Additive.ofMul (Additive.toMul (kap E a))
  congr 1; apply Units.ext; simpa using hz

theorem card_mu (hl : l.Prime) : Nat.card {ω : Additive Qbˣ // l • ω = 0} = l := by
  have : NeZero l := ⟨hl.ne_zero⟩
  refine (Nat.card_congr (Equiv.subtypeEquiv Additive.toMul fun ω => ?_)).trans
    (ClassFieldsTheory.R.isPrimitiveRoot_chosenRootOfUnity l).card_rootsOfUnity
  rw [mem_rootsOfUnity, ← toMul_nsmul, ← toMul_zero, Additive.toMul.injective.eq_iff]

theorem kap_mu (ω : Additive Qbˣ) (hω : l • ω = 0) : ω ∈ (kap E).range := by
  refine kap_fix E ω fun g hg => ?_
  have h1 : ((Additive.toMul ω : Qbˣ) : Qb) ^ (l ^ 2) = 1 := by
    rw [pow_two, pow_mul, ← Units.val_pow_eq_pow_val, ← toMul_nsmul, hω]; simp
  have h2 := E.mu _ h1
  apply Additive.toMul.injective; apply Units.ext
  rw [smul_val]
  exact mem_Gal.1 (E.p_one.1 hg) _ h2

theorem a_pow {k M : Type} [Field k] [AddCommGroup M] [Module k M] {a : G → M ≃ₗ[k] M} {F : Fld}
    (h : IsHom (Gal F) a) (g : Gal F) (n : ℕ) : a ((g ^ n : Gal F) : G) = a g ^ n := by
  induction n with
  | zero => simpa using a_one h
  | succ n ih => rw [pow_succ, Subgroup.coe_mul, h _ (g ^ n).2 _ g.2, ih, pow_succ]

theorem not_dvd_card_stabilizer_place {k M : Type} [Field k] [AddCommGroup M] [Module k M] {a : G → M ≃ₗ[k] M}
    (hl : l.Prime) (hA : IsHom (Gal E.F) a)
    (hK : ∀ g : Gal E.F, a g = 1 → (g : G) ∈ Gal (cyc (l ^ 2)) → (g : G) ∈ Gal E.K)
    {P : Ideal Zb} (hP : P.IsMaximal) (hcyc : AutomorphyLiftingStatement.loc E.F P ≤ Gal (cyc (l ^ 2)))
    (hord : ∀ g ∈ AutomorphyLiftingStatement.loc E.F P, ∃ n : ℕ, ¬ l ∣ n ∧ a g ^ n = 1) :
    ¬ l ∣ Nat.card (MulAction.stabilizer E.Γ (IsPerfectModEll.ptK E P hP)) := by
  intro hd
  have : Fact l.Prime := ⟨hl⟩
  rw [Nat.card_eq_fintype_card] at hd
  obtain ⟨δ, hδ⟩ := exists_prime_orderOf_dvd_card l hd
  obtain ⟨s, hs⟩ := E.p_surj δ.1
  have e1 := MulAction.mem_stabilizer_iff.1 δ.2
  rw [← hs, IsPerfectModEll.smul_pt] at e1
  obtain ⟨κ, hκ, e2⟩ := IsPerfectModEll.pt_same E _ _ e1
  let t : Gal E.F := ⟨κ, IsPerfectModEll.gal_le hκ⟩ * s
  have htD : (t : G) ∈ AutomorphyLiftingStatement.loc E.F P := ⟨by
    change ((κ * s : G)) • P = P
    rw [mul_smul]; exact e2.symm, t.2⟩
  have hpt : E.p t = δ.1 := by
    rw [map_mul, (E.p_one (g := ⟨κ, IsPerfectModEll.gal_le hκ⟩)).2 hκ, one_mul, hs]
  obtain ⟨n, hn, han⟩ := hord t htD
  have h3 : ((t ^ n : Gal E.F) : G) ∈ Gal E.K :=
    hK _ (by rw [a_pow hA, han]) (by rw [Subgroup.coe_pow]; exact pow_mem (hcyc htD) n)
  have h4 : δ ^ n = 1 := Subtype.ext (by
    rw [Subgroup.coe_pow, ← hpt, ← map_pow, E.p_one.2 h3]; rfl)
  exact hn (hδ ▸ orderOf_dvd_of_pow_eq_one h4)

theorem exChiQ (hl : l.Prime) {P : Ideal Zb} (hP : P.IsMaximal) (hlP : (l : Zb) ∉ P) :
    ∃ χ : CompletionUnits (IsPerfectModEll.ptK E P hP) →* Multiplicative (ZMod l), Function.Surjective χ ∧
      ∀ u, χ u = 1 ↔ ∃ z : (FinitePlaceCompletion (IsPerfectModEll.ptK E P hP))ˣ, (u : (FinitePlaceCompletion (IsPerfectModEll.ptK E P hP))ˣ) = z ^ l := by
  have hmu : ClassFieldsTheory.ContainsRootsOfUnity₂ E.K l := fun z hz => E.mu z (by rw [pow_two, pow_mul, hz, one_pow])
  obtain ⟨ζ, hζ⟩ := ClassFieldsTheory.K.ex_prim hl.pos hmu
  have hζ' := hζ.map_of_injective (f := algebraMap E.K (FinitePlaceCompletion (IsPerfectModEll.ptK E P hP))) (RingHom.injective _)
  refine exChi _ hl ((Nat.card_congr (Equiv.subtypeEquivRight fun z =>
    (Polynomial.mem_nthRootsFinset hl.pos (1 : FinitePlaceCompletion (IsPerfectModEll.ptK E P hP)) (x := z)).symm)).trans ?_) ?_
  · rw [Nat.card_eq_finsetCard]; exact hζ'.card_nthRootsFinset
  · exact fun h => hlP ((nat_mem_under E.K P l).1 h)

end SplittingFieldTranslation
end PolarisedDeformation.GreenbergWilesCohomology
end
end
section

open scoped NumberField Pointwise Classical Topology
open CharactersWithLocalConditions AutomorphyLiftingStatement WeilDeligneTheory WeilDeligneTheory.F WeilDeligneTheory.A NumberField Filter
set_option linter.unusedSectionVars false
noncomputable section
namespace PolarisedDeformation.GreenbergWilesCohomology
namespace SplittingFieldTranslation
variable {l : ℕ} {E : Dat l} {k M M' : Type} [Field k] [AddCommGroup M] [Module k M] [AddCommGroup M']
  [Module k M'] {a : G → M ≃ₗ[k] M} {a' : G → M' ≃ₗ[k] M'} {B : M →ₗ[k] M' →ₗ[k] k}
  {Q : Finset (Ideal Zb)} (hQ : Reps E.F Q) {O : Obj E}

def wF (hS : Setup l E.F k M M' a a' B E.T) (P : Ideal Zb) : ClassFieldsTheory.Pl E.K :=
  if hP : P ∈ Q then placeBelowMember hQ ⟨P, hP⟩ else E.y ⟨_, hS.ne.choose_spec⟩

theorem wF_eq (hS : Setup l E.F k M M' a a' B E.T) {P : Ideal Zb} (hP : P ∈ Q) :
    wF hQ hS P = placeBelowMember hQ ⟨P, hP⟩ := dif_pos hP

def toGroupRingModule (h : Adm E a) (m : M) : GroupRingModule E a h := m

theorem exists_kummer_decomposition (h7 : T.DualCocyclesOfKummerGenerators) (hS : Setup l E.F k M M' a a' B E.T) (h : Adm E a) (hF : O.IsClassFieldData)
    (hQT : ∀ P ∈ Q, Out E.F E.T P) (e : Ideal Zb → M) (hcl : ∀ P ∈ Q, AutomorphyLiftingStatement.loc E.F P ≤ Gal (cyc l))
    (he : ∀ P ∈ Q, ∀ g ∈ AutomorphyLiftingStatement.loc E.F P, a g (e P) = e P)
    (hordK : ∀ P ∈ Q, ∀ g ∈ AutomorphyLiftingStatement.loc E.F P, ∃ n : ℕ, ¬ l ∣ n ∧ g ^ n ∈ Gal E.K)
    (χ : ∀ P : Q, CompletionUnits (placeBelowMember hQ P) →* Multiplicative (ZMod l))
    (hχ : ∀ P u, χ P u = 1 ↔ ∃ z : (FinitePlaceCompletion (placeBelowMember hQ P))ˣ, (u : (FinitePlaceCompletion (placeBelowMember hQ P))ˣ) = z ^ l)
    (S : Finset (Gal E.F → GroupRingModule E a h →+ Additive Qbˣ))
    (hSp : ∀ φ ∈ S, (∀ g g' m, φ (g * g') m = φ g m + g • φ g' (o (E.p g)⁻¹ • m)) ∧
      (∀ g m, l • φ g m = 0) ∧ ∀ m, ∃ (α : Additive Qbˣ) (b : GroupRingModuleOfAction E.aK) (c : SpU E.p E.D O.ρ O.U) (y : LocalPresentationModule O),
        l • α = kap E b ∧ (inJ E.p E.D O.ρ ∘ₗ O.κ) b = c - l • y ∧
        (∀ g, E.p g = 1 → φ g m = g • α - α) ∧
        ∀ P : Q, m ∈ (Submodule.span k {(e P.1 : GroupRingModule E a h)}).toAddSubgroup → auxiliaryPrimeCharacter hQ hF hQT χ P c = 0) :
    S.card ≤ Nat.card (DualSelmerCocycles₃ E.F a' E.T Q fun P => B (e P)) := by
  have hQw : ∀ P ∈ Q, P.IsMaximal ∧ Out E.F E.T P ∧ P.under (𝓞 E.K) = (wF hQ hS P).asIdeal :=
    fun P hP => ⟨hQ.1 P hP, hQT P hP, by rw [wF_eq hQ hS hP]; rfl⟩
  obtain ⟨Θ, H⟩ := h7 l E k M M' a a' B Q e (wF hQ hS) hS (fun g hg => h.triv g hg) hQw hcl he hordK
  extract_lets SD at H
  obtain ⟨hinj, hmaps⟩ := H
  have hfin := U.dualSelmerCocycles_finite₂ (Q := Q) hS (fun P => B (e P))
  let S' : Finset (Gal E.F → M →+ Additive Qbˣ) := S
  have hsub : ((S' : Set (Gal E.F → M →+ Additive Qbˣ))) ⊆ SD := fun φ hφ => by
    obtain ⟨h1, h2, h3⟩ := hSp φ hφ
    refine ⟨fun g g' m => ?_, h2, fun m => ?_⟩
    · have e1 : o (E.p g)⁻¹ • toGroupRingModule h m = toGroupRingModule h ((a g)⁻¹ m) := by
        rw [← map_inv, GroupRingModule.smul_p, Subgroup.coe_inv, a_inv h.hom g.2]; rfl
      have := congrArg (fun x : Additive Qbˣ => ((Additive.toMul x : Qbˣ) : Qb)) (h1 g g' (toGroupRingModule h m))
      rw [e1] at this
      simp only [toMul_add, Units.val_mul, smul_val] at this
      exact this
    · obtain ⟨α, b, c, y, hα, hc, hg, hψ⟩ := h3 (toGroupRingModule h m)
      refine ⟨Additive.toMul α, b.val, ?_, fun g hgK => ?_, fun v hv => ?_, fun P hP ⟨t, ht⟩ => ?_⟩
      · have := congrArg (fun x : Additive Qbˣ => ((Additive.toMul x : Qbˣ) : Qb)) hα
        simpa [kap_val] using this
      · have e2 := congrArg (fun x : Additive Qbˣ => ((Additive.toMul x : Qbˣ) : Qb)) (hg g (E.p_one.2 hgK))
        simp only [toMul_sub, Units.val_div_eq_div_val, smul_val] at e2
        exact (congrArg (· * ((Additive.toMul α : Qbˣ) : Qb)) e2).trans (div_mul_cancel₀ _ (Units.ne_zero _))
      · exact (U.exists_pow_eq_of_kummer hF hv b c y hc).1
      · rw [wF_eq hQ hS hP]
        refine (U.exists_pow_eq_of_kummer hF (smul_place_ne_auxiliaryPlace₂ hQ hQT ⟨P, hP⟩) b c y hc).2 (χ ⟨P, hP⟩) (hχ ⟨P, hP⟩) (hψ ⟨P, hP⟩ ?_)
        change m ∈ Submodule.span k {e P}
        rw [ht]
        exact (Submodule.span k {e P}).smul_mem t (Submodule.subset_span (Set.mem_singleton _))
  rw [← Set.ncard_coe_finset, Nat.card_coe_set_eq]
  exact Set.ncard_le_ncard_of_injOn Θ (fun φ hφ => hmaps (hsub hφ)) (hinj.mono hsub) hfin

end SplittingFieldTranslation
end PolarisedDeformation.GreenbergWilesCohomology
end
end
section

open scoped NumberField Pointwise Classical Topology
open CharactersWithLocalConditions AutomorphyLiftingStatement WeilDeligneTheory WeilDeligneTheory.F WeilDeligneTheory.A NumberField Filter Module
set_option linter.unusedSectionVars false
noncomputable section
namespace PolarisedDeformation.GreenbergWilesCohomology
namespace SplittingFieldTranslation

theorem card_span_le {k M : Type} [Field k] [Finite k] [AddCommGroup M] [Module k M] (x : M) :
    Nat.card (Submodule.span k {x}).toAddSubgroup ≤ Nat.card k :=
  Nat.card_le_card_of_surjective (fun t : k => (⟨t • x, Submodule.smul_mem _ t (Submodule.subset_span rfl)⟩ :
    (Submodule.span k {x}).toAddSubgroup)) fun y => by
      obtain ⟨t, ht⟩ := Submodule.mem_span_singleton.1 ((Submodule.mem_toAddSubgroup _).1 y.2)
      exact ⟨t, Subtype.ext ht⟩

end SplittingFieldTranslation

theorem gw (h1 : T.AlgebraicGreenbergWilesBound) (h2 : T.Build) (h3 : T.FormAll) (h4 : T.ObjEx) (_h5 : T.FinHom) (_h6 : T.RecipNeg)
    (h7 : T.DualCocyclesOfKummerGenerators) : GreenbergWilesInequality := by
  intro l F k M M' _ _ _ _ _ a a' B T Q e ρ t hS hQ hQT hcyc he hord hρ ht
  obtain ⟨E, rfl, rfl, hK⟩ := SplittingFieldTranslation.exDat hS F hS.tr.1
    (fun g hg h' hh _ => mul_mem (mul_mem hg hh) (inv_mem hg)) (fun P _ _ => inf_le_right)
  have hl := hS.prime
  have : NeZero l := ⟨hl.ne_zero⟩
  have : Finite k := hS.fin
  have : Module.Finite k M := hS.fd
  have : CharP k l := (CharP.charP_iff_prime_eq_zero hl).2 hS.char
  have hA : SplittingFieldTranslation.Adm E a := ⟨hS.hom, fun g hg => ((hK g (IsPerfectModEll.gal_le hg)).1 hg).2.1⟩
  let O := (h4 l E).some
  have hF : O.IsClassFieldData := h3 l E O
  have hT := h2 l E.Γ (Gal E.F) E.p (GroupRingModuleOfAction O.aX) (GroupRingModuleOfAction O.aJ) (GroupRingModuleOfAction E.aK) (ClassFieldsTheory.Pl E.K) E.T (InfinitePlace E.F) O.r O.Φ
    O.κ O.pr O.U E.D E.y O.ρ E.c hF (SplittingFieldTranslation.dm O hF) (SplittingFieldTranslation.localToPresentation_inclusion O hF) (SplittingFieldTranslation.localToPresentation_localCocycle O hF)
  have hlM : ∀ m : SplittingFieldTranslation.GroupRingModule E a hA, l • m = 0 := fun m => by
    rw [← Nat.cast_smul_eq_nsmul k, hS.char, zero_smul]
  have hK' : ∀ g : Gal E.F, a g = 1 → (g : G) ∈ Gal (cyc (l ^ 2)) → (g : G) ∈ Gal E.K :=
    fun g ha hc => (hK g g.2).2 ⟨g.2, ha, hc⟩
  have hχex : ∀ P : Q, ∃ χ : CompletionUnits (SplittingFieldTranslation.placeBelowMember hQ P) →* Multiplicative (ZMod l), Function.Surjective χ ∧
      ∀ u, χ u = 1 ↔ ∃ z : (FinitePlaceCompletion (SplittingFieldTranslation.placeBelowMember hQ P))ˣ, (u : (FinitePlaceCompletion (SplittingFieldTranslation.placeBelowMember hQ P))ˣ) = z ^ l := fun P =>
    SplittingFieldTranslation.exChiQ E hl (hQ.1 P.1 P.2) (hS.ell P.1 (hQ.1 P.1 P.2) (hQT P.1 P.2))
  choose χ hχs hχk using hχex
  choose b₀ hb₀ using fun P => hχs P (Multiplicative.ofAdd 1)
  have hst : ∀ P : Q, ((Nat.card (MulAction.stabilizer E.Γ (SplittingFieldTranslation.placeBelowMember hQ P)) : k) ≠ 0) := fun P => by
    rw [Ne, CharP.cast_eq_zero_iff k l]
    exact SplittingFieldTranslation.not_dvd_card_stabilizer_place E hl hS.hom hK' (hQ.1 P.1 P.2) (hcyc P.1 P.2) (hord P.1 P.2)
  have A := h1 l E.Γ (SplittingFieldTranslation.GlobalPresentationModule O) (SplittingFieldTranslation.LocalPresentationModule O) (GroupRingModuleOfAction E.aK) (SpU E.p E.D O.ρ O.U) (SplittingFieldTranslation.dm O hF)
    (inJ E.p E.D O.ρ ∘ₗ O.κ) (SplittingFieldTranslation.GroupRingModule E a hA) (Gal E.F) (Additive Qbˣ) Q E.p (SplittingFieldTranslation.kap E)
    (SplittingFieldTranslation.auxiliaryPrimeCharacter hQ hF hQT χ) (fun P => (Submodule.span k {e P.1}).toAddSubgroup) hT hlM E.p_surj
    (SplittingFieldTranslation.kap_inj E) (SplittingFieldTranslation.kap_eqv E) (SplittingFieldTranslation.kap_fix E) (SplittingFieldTranslation.kap_root E hl.pos) (SplittingFieldTranslation.card_mu hl) (SplittingFieldTranslation.kap_mu E)
  extract_lets Sel at A
  obtain ⟨hSelfin, S, hSp, hSel⟩ := A
  have hsel := fun z (hz : z ∈ U.FrQ E a Q e) =>
    SplittingFieldTranslation.exists_hom_of_framedCocycle hQ hA hF hQT hlM e χ (fun P u hu => (hχk P u).1 hu) b₀ hb₀ hst z hz
  let Fz : (Gal E.F → M) × (E.T ⊕ InfinitePlace E.F → M) → (SplittingFieldTranslation.GlobalPresentationModule O →ₗ[IntegralGroupRing₂ E.Γ] SplittingFieldTranslation.GroupRingModule E a hA) :=
    fun z => if hz : z ∈ U.FrQ E a Q e then (hsel z hz).choose else 0
  have hFz : ∀ z (hz : z ∈ U.FrQ E a Q e), Fz z = (hsel z hz).choose := fun z hz => dif_pos hz
  have h8 : Nat.card (U.FrQ E a Q e) ≤ Sel.ncard := by
    rw [Nat.card_coe_set_eq]
    refine Set.ncard_le_ncard_of_injOn Fz (fun z hz => ?_) (fun z hz z' hz' e => ?_) hSelfin
    · rw [hFz z hz]; exact (hsel z hz).choose_spec.2
    · have := congrArg (SplittingFieldTranslation.dat hA) e
      rw [hFz z hz, hFz z' hz', (hsel z hz).choose_spec.1, (hsel z' hz').choose_spec.1] at this
      exact this
  have h9 : ∏ P : Q, Nat.card (Submodule.span k {e P.1}).toAddSubgroup ≤ Nat.card k ^ Q.card := by
    rw [← Fintype.card_coe Q]
    exact Finset.prod_le_pow_card _ _ _ fun P _ => SplittingFieldTranslation.card_span_le _
  have hcl : ∀ P ∈ Q, AutomorphyLiftingStatement.loc E.F P ≤ Gal (cyc l) := fun P hP g hg =>
    mem_Gal_cyc.2 fun z hz => mem_Gal_cyc.1 (hcyc P hP hg) z (by rw [pow_two, pow_mul, hz, one_pow])
  have hordK : ∀ P ∈ Q, ∀ g ∈ AutomorphyLiftingStatement.loc E.F P, ∃ n : ℕ, ¬ l ∣ n ∧ g ^ n ∈ Gal E.K := fun P hP g hg => by
    obtain ⟨n, hn, han⟩ := hord P hP g hg
    refine ⟨n, hn, ?_⟩
    have := hK' (⟨g, hg.2⟩ ^ n) (by rw [SplittingFieldTranslation.a_pow hS.hom, han])
      (by rw [Subgroup.coe_pow]; exact pow_mem (hcyc P hP hg) n)
    simpa using this
  have h10 := SplittingFieldTranslation.exists_kummer_decomposition hQ h7 hS hA hF hQT e hcl he hordK χ hχk S hSp
  have h11 := U.pow_finrank_framedCocycles_le_card hS hQ e hcyc hρ ht
  have h12 := U.card_dualSelmerCocycles₂ (Q := Q) hS (fun P => B (e P))
  refine ⟨U.finite_span_framedCocycles hS hQ e, U.finite_span_dualSelmerCocycles₂ hS _, ?_⟩
  have hk : 1 < Nat.card k := Finite.one_lt_card
  have h13 := h11.trans (h8.trans (hSel.trans (Nat.mul_le_mul h9 (h10.trans h12.le))))
  rw [← pow_add] at h13
  have := (Nat.pow_le_pow_iff_right hk).1 h13
  omega

end PolarisedDeformation.GreenbergWilesCohomology
end
end
