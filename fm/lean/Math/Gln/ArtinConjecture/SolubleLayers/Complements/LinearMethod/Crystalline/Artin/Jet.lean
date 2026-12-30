import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Crystalline.ArtinFormalism.Jet
import Gln.ArtinConjecture.SolubleLayers.Complements.LinearMethod.Multivectors.ArtinTwist
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 200000
namespace ArtinSoluble.L.Crys.ArtinFormalism₂
open Multivectors
open Filter Topology
open Fam hiding Generic decompositionEmbedding₂ twist
open Blk (H twist Off Conj ofChar Weil gal weil recip)
variable {p : ℕ} [Fact p.Prime] {B : Base p} {W : Basic} {L L₁ : LimitField p} [B.Over L.toSubgroup] [B.Over L₁.toSubgroup] {V : Values B W}
  {S S₁ T T₁ : Set (Place p)} [Fact (IsLevel L.toSubgroup S)] [Fact (IsLevel L₁.toSubgroup S₁)] {Λ Λ₁ C A I : Type} [Fintype I] {a : 𝔾 p}
  [CommRing Λ] [IsLocalRing Λ] [IsNoetherianRing Λ] [PComplete p Λ] [IsAdicComplete (IsLocalRing.maximalIdeal Λ) Λ]
  [CommRing Λ₁] [IsLocalRing Λ₁] [IsNoetherianRing Λ₁] [PComplete p Λ₁] [IsAdicComplete (IsLocalRing.maximalIdeal Λ₁) Λ₁]
  [NontriviallyNormedField C] [NormedAlgebra (PadicAlgCl p) C] [NormedAlgebra ℂ_[p] C] [IsUltrametricDist C] [CompleteSpace C]
  [NormedCommRing A] [NormedAlgebra (PadicAlgCl p) A] [NormOneClass A] [IsUltrametricDist A] [CompleteSpace A] [NormedAlgebra C A]
  [IsAlgClosed C] [FiniteDimensional C A] [IsLocalRing A] [NormedAlgebra ℂ_[p] A] [IsScalarTower ℂ_[p] C A]
  [IsScalarTower (PadicAlgCl p) ℂ_[p] C] [IsScalarTower (PadicAlgCl p) C A]
  {X : Forms B W L Λ} {X₁ : Forms B W L₁ Λ₁} {𝔏 𝔏₁ : Locals p} {ι : Λ →+* A} {ι₁ : Λ₁ →+* A} {ν₁ : Ch L₁}
  {η : Blocks W.N A fun v : B.PrimesAboveP L => v.K} {η₁ : Blocks W.N A fun w : B.PrimesAboveP L₁ => w.K}

variable {Λ' : Type} [CommRing Λ'] [IsLocalRing Λ'] [IsNoetherianRing Λ'] [PComplete p Λ'] [IsAdicComplete (IsLocalRing.maximalIdeal Λ') Λ']
  {q : Λ →+* Λ'} {q₁ : Λ₁ →+* Λ'} [IsLocalHom q] [IsLocalHom q₁] {κ : Λ' →+* A} [IsIso B] [Fact (IsLevel L₁.toSubgroup S)] {V₁ : Values B W}

theorem jet_swap (eV : V₁ = V) (M : OnJet C V 𝔏 X q κ η) (M₁ : OnJet C V₁ 𝔏₁ X₁ q₁ κ η₁) (hκ : IsPoint κ) (hV : V.IsNormalisedByLocalModel) (le : L₁ ≤ L) (j : Λ₁ →+* Λ)
    (hj : q.comp j = q₁) (bc : X.Rel X₁ j fun _ => ArtinSoluble.Z.Form.IsBC)
    (mu : ∀ c : ℂ_[p], c ^ p = 1 → ∃ r, κ (q r) = algebraMap ℂ_[p] A c ∧ ∀ x ∈ X.pts, x r = algebraMap ℂ_[p] _ c)
    (has : V.HasΘ X 1 S) (has₁ : V₁.HasΘ X₁ 1 S) (wide : Wide B M.X.S₀ (1 : Ch L) S) (wide₁ : Wide B M₁.X.S₀ (1 : Ch L₁) S)
    (prim : ∀ t, (V.Θ X 1 S t).Primitive) (prim₁ : HasPrim V₁ X₁ 1 S) (hη : Above 1 (Multivectors.base W 1 η) (Multivectors.base W 1 η₁))
    (ω : L.toSubgroup →ₜ* Cˣ) (ker : ∀ g, ω g = 1 ↔ g.1 ∈ L₁) (pow : ∀ g, ω g ^ p = 1) {σ} (ne : ω σ ≠ 1) (unr : UnramOutside L L₁ S)
    (χ : Chars (Cl L.toSubgroup S) C) (δ : Fin p → Blocks W.N A fun v : B.PrimesAboveP L => v.K)
    (hδ : ∀ k v i x, (δ k v i x : A) = Multivectors.base W 1 η v i x *
      algebraMap C A (χ (toCl _ _ (B.loc L v.emb (art _ x))) * ω (B.loc L v.emb (art _ x)) ^ k.1 : Cˣ))
    (off : ∀ k v i, Off (δ k v i)) (δ₀) (h₀ : δ 0 = δ₀) (δ₁ : Blocks W.N A fun v : B.PrimesAboveP L₁ => v.K)
    (hδ₁ : ∀ v i x, (δ₁ v i x : A) = Multivectors.base W 1 η₁ v i x * algebraMap C A (χ (toCl _ _ ⟨_, le (B.loc L₁ v.emb (art _ x)).2⟩)))
    (off₁ : ∀ w i, Off (δ₁ w i)) (f : _ → Position δ₁) (hf : IsSum 1 δ f) (x y : Multivectors.AllPos A fun v : B.PrimesAboveP L => v.K)
    (same : ∀ k ≠ 0, x.at (δ k) = y.at (δ k)) :
    M₁.Z.z S (χ.comp (Cl.map le (subset_refl S))) δ₁ (f x) * M.Z.z S χ δ₀ (y.at _) =
      M₁.Z.z S (χ.comp (Cl.map le (subset_refl S))) δ₁ (f y) * M.Z.z S χ δ₀ (x.at _) := by
  subst V₁ h₀ hj
  have : IsLocalHom j := isLocalHom_of_comp j q
  have k : ω.toMonoidHom.ker = L₁.toSubgroup.subgroupOf L := Subgroup.ext ker
  obtain ⟨ξ, hξ⟩ : ∃ ξ : Chars (Cl L.toSubgroup S) C, ∀ g, ξ (toCl _ _ g) = ω g :=
    ⟨⟨QuotientGroup.lift (clKer L.toSubgroup S) ω.toMonoidHom (sInf_le ⟨k ▸ L₁.isOpen.preimage continuous_subtype_val,
      Abelianization.commutator_subset_ker _, ⟨1, fun g => by simpa using pow g⟩, fun w hw g hg => (ker g).2 (unr w hw ⟨hg, g.2⟩)⟩),
      continuous_quot_lift _ ω.continuous⟩, fun _ => rfl⟩
  have o := orderOf_eq_prime (pow σ) ne
  have pr := IsPrimitiveRoot.iff_orderOf.2 o
  have deg : Fintype.card (Fin p) = L₁.toSubgroup.relIndex L := by
    have : ω.toMonoidHom.range = .zpowers (ω σ) := le_antisymm (by
      rw [pr.zpowers_eq]; rintro _ ⟨x, rfl⟩; exact pow _) (Subgroup.zpowers_le.2 ⟨σ, rfl⟩)
    rw [Subgroup.relIndex, ← k, Subgroup.index_ker, this, Nat.card_zpowers, o, Fintype.card_fin]
  have wh (k : ℕ) (g) : whole 1 (ξ ^ k) g = (ω g ^ k : Cˣ) := by simp [whole, hξ]
  have inj : Function.Injective fun k : Fin p => whole 1 (ξ ^ k.1) := fun k l e =>
    Fin.ext (pr.pow_inj k.2 l.2 (Units.ext (by simpa only [wh] using congrFun e σ)))
  have res (k : Fin p) (g : L₁.toSubgroup) : whole 1 (ξ ^ k.1) ⟨g, le g.2⟩ = algebraMap ℂ_[p] C ((1 : Ch L₁) g) := by
    rw [wh, (ker _).2 g.2]; simp
  have hL (g) (h : g ∈ L₁.toSubgroup) : 1 * g * 1⁻¹ ∈ L.toSubgroup := by simpa using le h
  have prim' (t) : (V.Θ M.X 1 S t).Primitive := by rw [M.Θ_eq S (M.S₀_eq ▸ wide.sub), Edge.primitive_spec]; exact prim t
  obtain ⟨T, _, sub, prim₁⟩ := prim₁
  have m : Matches 1 (fun _ => M.Z) M₁.Z (Cl.map le (subset_refl S)) fun k : Fin p => ξ ^ k.1 := by
    refine Multivector.compare _ M₁.Z (one_mem _) (one_mem _) hL (by simp) (fun _ => wide) wide₁ (fun _ => ⟨S, ‹_›, le_rfl, prim'⟩)
      ⟨T, ‹_›, sub, fun t => by rw [M₁.Θ_eq T (M₁.S₀_eq ▸ wide₁.sub.trans sub), Edge.primitive_spec]; exact prim₁ t⟩ (above_of_base hL hη) inj
      (deg ▸ Subgroup.relIndex_mul_index le) (by simpa only [one_mul, inv_one, mul_one] using res) ?_
    let _ := NormedAlgebra.restrictScalars ℚ_[p] (PadicAlgCl p) C
    have s : X.S₀ ⊆ S := M.S₀_eq ▸ wide.sub
    have s₁ : X₁.S₀ ⊆ S := M₁.S₀_eq ▸ wide₁.sub
    refine (Multivector.cross_artin (ν := fun _ : Fin p => 1) q hκ hV le j bc (fun _ => wide.unr) subset_rfl (fun _ => ⟨has, has⟩) ⟨has₁, has₁⟩
      (fun _ => prim) inj deg res (fun k g c e => mu c ((algebraMap ℂ_[p] C).injective ?_)) (fun _ => M.isOver S s _) (M₁.isOver S s₁ _)).2.congr ?_
      (((isHom_map B le (subset_refl S)).tendsto C).eventually (M₁.val_eq S s₁ true).symm)
    · obtain ⟨g, rfl⟩ := toCl_surjective _ _ g
      rw [map_pow, e, ← Units.val_pow_eq_pow_val, Chars.pow_apply, hξ, pow_right_comm, pow, one_pow, map_one]; rfl
    · filter_upwards [eventually_all.2 fun k : Fin p => ((edge B L S).tendsto_mul (ξ ^ k.1)).eventually (M.val_eq S s true)] with χ h
      exact Finset.prod_congr rfl fun k _ => by rw [mul_comm, h]
  simpa only [Fin.val_zero, pow_zero, mul_one] using M.Z.swap M₁.Z le m wide wide₁ prim' χ δ
    (fun k => by ext v i x; simp [hδ, Base.comp_apply, hξ]) off δ₁ (by
        ext v i x; rw [hδ₁, Blk.twist_apply]; congr 3; exact congrArg (fun g => χ (toCl _ S g)) (Subtype.ext (by simp))) off₁ f hf x y 0 same

end ArtinSoluble.L.Crys.ArtinFormalism₂
