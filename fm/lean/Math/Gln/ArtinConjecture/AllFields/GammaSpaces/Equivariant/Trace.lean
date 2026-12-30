import Gln.ArtinConjecture.AllFields.GammaSpaces.Duality.SphereCoefficients
import Gln.ArtinConjecture.AllFields.GammaSpaces.Duality.HomotopyOrbits
import Gln.ArtinConjecture.AllFields.GammaSpaces.Duality.Degree
import Gln.ArtinConjecture.AllFields.GammaSpaces.FibrantReplacement.FreeGroup
import Gln.ArtinConjecture.AllFields.GammaSpaces.Delooping.StableRange
import Gln.ArtinConjecture.AllFields.GammaSpaces.SphericalWittVectors.Existence
import Gln.ArtinConjecture.AllFields.BaseChange.LefschetzCongruence.TraceTheorem.Statements
open CategoryTheory Limits Opposite MonoidalCategory ArtinAllFields.Tr
noncomputable section
namespace ArtinAllFields.GammaSpaceModel
open Dual

variable {p : ℕ} [Fact p.Prime]

lemma Dual.exists_operator {A Γ : Type} [CommGroup A] [Group Γ] (hA : ∀ n (a : A), a ^ p ^ n = 1 → a = 1) (R : Action SimplicialGammaGroup A) (Q : Dual.Fib)
    (h : HomologyTheory p) (S : StableTheory p) (j : ℤ) (σ : h.H 0 ⟶ cst ⋙ tensorRight (un.obj R).V ⋙ S.H j)
    (τ : cst ⋙ tensorRight (un.obj R).V ⋙ S.H j ⟶ h.H 0) {X : Space A} {N : ℕ} (hX : X.V.HasDimensionLT N) (ρ : Γ →* Aut X) (F : Aut X)
    (hF : ∀ γ, Commute (ρ γ) F) (hμ : IsEqv (ZMod p) (mu X X R Q)) : ∃ Ξ, ∀ n (s : Cyc p n →* Γ) (c : ℤ_[p]),
      IsEqv (ZMod p) (mu (fix (ρ (s (.ofAdd 1)))) X R Q) →
      (∀ B x, ∃ y, (S.H j).map (cst.obj B ◁ mu _ _ R Q) y = (S.H j).map (_ ◁ unit _ R Q) (σ.app B x) ∧
        τ.app B ((S.H j).map (_ ◁ eval R (fixMap (hF (s (.ofAdd 1))))) y) = c • x) → h.HasMark Ξ s c := by
  have eq : IsEquivariantMap ρ ρ F.hom := fun γ => congrArg Iso.hom (hF γ).eq.symm
  have iso {G : Type} [Group G] (ρ : G →* Aut X) := S.isIso j (isEqv_borelMap₂ _ (muA R Q ρ ρ) hμ)
  let σ' (B) : (h.H 0).obj B ⟶ (S.H j).obj (cst.obj B ⊗ (un.obj R).V) := σ.app B
  let τ' (B) : (S.H j).obj (cst.obj B ⊗ (un.obj R).V) ⟶ (h.H 0).obj B := τ.app B
  have nσ {B B'} (f : B ⟶ B') (x) : σ' _ ((h.H 0).map f x) = (S.H j).map (cst.map f ▷ _) (σ' _ x) := NatTrans.naturality_apply σ f x
  have nτ {B B'} (f : B ⟶ B') (x) : τ' _ ((S.H j).map (cst.map f ▷ _) x) = (h.H 0).map f (τ' _ x) := NatTrans.naturality_apply τ f x
  refine ⟨σ' _ ≫ (S.H j).map (borelUnit R Q ρ) ≫ inv ((S.H j).map (borelMap (muA R Q ρ ρ))) ≫ (S.H j).map (borelEval R eq) ≫ τ' _, fun n s c hP hc => ?_⟩
  have eq' : IsEquivariantMap (ρ.comp s) (ρ.comp s) F.hom := fun _ => eq _
  obtain ⟨d, hd⟩ := trace_fixed R Q (ρ.comp s) S j (isEquivariantMap_fixedInclusion _) (fun _ => layered_fix R _ (hA _) hX) (F' := fixMap (hF (s (.ofAdd 1)))) eq' rfl hP
  refine ⟨d, fun x => ?_⟩
  obtain ⟨y, h1, h2⟩ := hc _ x
  obtain ⟨t, ht⟩ := ((ConcreteCategory.isIso_iff_bijective _).1 (iso (ρ.comp s))).2 ((S.H j).map (borelUnit R Q (ρ.comp s)) (σ' _ x))
  obtain ⟨z, hz⟩ := hd _ t y ht h1
  obtain ⟨a, b, e1, e2, e3⟩ : ∃ a b, cst.map (ClassifyingSpaceMap s) ▷ _ ≫ borelUnit R Q ρ = borelUnit R Q (ρ.comp s) ≫ a ∧
      borelMap (muA R Q (ρ.comp s) (ρ.comp s)) ≫ a = b ≫ borelMap (muA R Q ρ ρ) ∧ b ≫ borelEval R eq = borelEval R eq' ≫ cst.map (ClassifyingSpaceMap s) ▷ _ :=
    ⟨borelRestrict s (MappingConjugationAction R Q ρ ρ), borelRestrict s (TA R ρ ρ), rfl, rfl, rfl⟩
  refine ⟨τ' _ z, ?_⟩
  simp only [ModuleCat.comp_apply]
  rw [nσ, map_sq _ e1, ← ht, map_sq _ e2, IsIso.hom_inv_id_apply, map_sq _ e3, nτ, sub_eq_iff_eq_add'.1 hz, map_add, nτ, ← h2]

variable (p) (κ : Type) [Field κ] [CharP κ p] [PerfectRing κ p]

theorem traceOperator_of_nontrivial [Nontrivial κˣ] : TraceOperator p κ := by
  rintro h ℓ X ⟨N, hX⟩ hf Γ _ ρ F hF
  obtain ⟨Q⟩ : Nonempty Dual.Fib := by obtain ⟨Q, η, h⟩ := exists_fibrant_terms; exact ⟨Q, η, fun X => (h X).1, fun X => (h X).2⟩
  obtain ⟨W⟩ := nonempty_wittSphere p κ
  obtain ⟨S, e⟩ := exists_stableTheory h
  obtain ⟨e⟩ := e 0
  obtain ⟨r, l, hl⟩ := coef_degree N W Q
  obtain ⟨j, σ, τ, H⟩ := exists_degree S N _ (fun _ => coef_low W Q) (fun _ => coef_high W Q) r (ℓ.comp l)
  have hμ {X Y} := coef_mu (N := N) W Q (X := X) (Y := Y)
  revert r l σ τ hμ
  generalize coef N W Q = R
  intro r l hl σ τ H hμ
  obtain ⟨Ξ, hΞ⟩ := exists_operator (A := κˣ) (fun n a h => Units.ext ((iterateFrobenius κ p n).injective
    (by simpa [iterateFrobenius_def] using congrArg Units.val h))) R Q h S j (e.hom ≫ σ) (τ ≫ e.inv) hX ρ F hF (hμ hX hf)
  refine ⟨Ξ, fun n s => ?_⟩
  have hP : (fix (ρ (s (.ofAdd 1)))).V.HasDimensionLT N := inferInstanceAs (SSet.HasDimensionLT (fixSub _) N)
  have hPf := hf.fix (g := ρ (s (.ofAdd 1))) (k := n + 1) ⟨N, hX⟩ (by
    rw [← map_pow, ← map_pow, ← ofAdd_nsmul, nsmul_one, ZMod.natCast_self, ofAdd_zero, map_one, map_one])
  refine hΞ n s _ (hμ hP hf) fun B x => ?_
  rw [lefschetzOnFixed, dif_pos (hF _)]
  generalize fixMap (hF (s (.ofAdd 1))) = F'
  generalize fix (ρ (s (.ofAdd 1))) = P at hP hPf F' ⊢
  obtain ⟨y, hy⟩ := ((ConcreteCategory.isIso_iff_bijective _).1 (S.isIso j ((hμ hP hPf).cst_tensor _ B))).2
    ((S.H j).map (_ ◁ unit P R Q) (σ.app B (e.hom.app B x)))
  refine ⟨y, hy, ?_⟩
  obtain ⟨Z, g, t, ht, sq⟩ := exists_square _ (eval R F') (hμ hP hPf)
  obtain ⟨a, ha⟩ := h.torsion 0 B x
  have ha : p ^ (a + 1) • x = 0 := by rw [pow_succ', mul_smul, ha, smul_zero]
  obtain ⟨r', z, h1, h2⟩ := H Z (unit P R Q ≫ g) t ht (a + 1)
  obtain ⟨c, hc⟩ := hl P F' hP hPf Z g t ht (sq ℤ) a r' z h1
  let k := tensorLeft (cst.obj B) ⋙ S.H j
  have sq := sq _ k fun _ _ f h => S.isIso j ((Formal.isEqv_ringHom ℤ (Int.castRingHom _) h).cst_tensor _ B)
  have := h2 B (e.hom.app B x) (k.map (eval R F') y) (by rw [← map_nsmul, ha, map_zero]) <|
    (k.map_comp_apply _ t y).symm.trans <| (ConcreteCategory.congr_hom sq y).symm.trans <| (k.map_comp_apply _ g y).trans <|
    (congrArg (k.map g) hy).trans (k.map_comp_apply (unit P R Q) g _).symm
  refine (congrArg (e.inv.app B) this).trans ?_
  rw [map_smul, Iso.hom_inv_id_app_apply, AddMonoidHom.comp_apply, sub_eq_iff_eq_add.1 hc, map_add, add_smul, ← Nat.cast_pow, ← nsmul_eq_mul,
    map_nsmul, smul_assoc, smul_comm, ha, smul_zero, zero_add]

theorem traceOperator (h2 : p ≠ 2) : TraceOperator p κ :=
  have : Fact (2 < p) := ⟨(Fact.out : p.Prime).two_le.lt_of_ne' h2⟩
  have : Nontrivial κˣ := ⟨-1, 1, fun h => CharP.neg_one_ne_one κ p (congrArg Units.val h)⟩
  traceOperator_of_nontrivial p κ

end ArtinAllFields.GammaSpaceModel
