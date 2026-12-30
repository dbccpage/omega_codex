import Gln.ArtinConjecture.AllFields.Complexes.KroneckerClass.KatzMeasureDefs
import Gln.ArtinConjecture.AllFields.Complexes.KroneckerClass.Affine.Monic.RankOne
import Gln.ArtinConjecture.AllFields.Complexes.KroneckerClass.Affine.Monic.Support
noncomputable section
namespace ArtinAllFields.Kron
open Matrix NumberField
open ArtinSoluble.Z.K (Af Pl idem cob box CMTypeData Witt)
variable {E : Type} [Field E] [NumberField E] {p : ℕ} [Fact p.Prime] {X : CMTypeData E p} {χ : Eˣ →* Witt p} {μ : Set (Af E) → Witt p}

theorem IsSczechRelation.exists_unit_set (q : IsQuad X χ) (h : IsSczechRelation X.conn χ μ) (r : HasResidue X.conn μ p) (n : ℕ) (n0 : n ≠ 0) :
    ∃ (a b : E) (B : _), IsTest (punct X.conn) B ∧ IsUnit (μ B) ∧
      ∀ y ∈ B, y • pt X.conn (fun _ : Unit => a, fun _ => b) ∈ box .univ 1 (n : E) := by
  have := MonicAffineCocycles.charP_residue (p := p)
  obtain ⟨u, hu⟩ := MonicAffineCocycles.residue_shell r
  obtain ⟨a, B, t, ne, m⟩ := MonicAffineCocycles.exists_small (μ := fun U => IsLocalRing.residue _ (μ U)) (MonicAffineCocycles.wild q)
    (h.dist.map (IsLocalRing.residue _).toAddMonoidHom)
    (fun u => ⟨IsLocalRing.residue _ (χ u), fun U t => by rw [← map_mul, MonicAffineCocycles.equivariant h u t]⟩)
    (hu.trans_ne (u.isUnit.map (Int.castRingHom _)).ne_zero) n0
  refine ⟨a, a, B, t, (IsLocalRing.residue_ne_zero_iff_isUnit _).1 ne, fun y hy => ArtinSoluble.Z.K.Ad.mem_box.2 fun _ w _ => ?_⟩
  have := m y hy w
  rwa [ArtinSoluble.Z.K.Ad.val_alg, ← MonicAffineCocycles.piecewiseAdele_self (P := X.conn)] at this

theorem exists_kron_of (q : IsQuad X χ) (r : HasResidue X.conn μ p)
    (c : ∀ (J : Type) [Fintype J] [DecidableEq J], List (Vx E J) → Set (J → Af E) → Witt p)
    (cocycle : ∀ (J : Type) [Fintype J] [DecidableEq J], (aff J X.conn χ).IsCocycle (Fintype.card J) (c J))
    (normal : ∀ (J : Type) [Fintype J] [DecidableEq J] U (s : List (Vx E J)) v t, c J (s ++ v :: v :: t) U = 0)
    (prod : ∀ (J₁ J₂ J : Type) [Fintype J₁] [DecidableEq J₁] [Fintype J₂] [DecidableEq J₂] [Fintype J] [DecidableEq J] (e : J₁ ⊕ J₂ ≃ J),
      (aff J₁ X.conn χ).IsProd (aff J₂ X.conn χ) (Fintype.card J₁) (c J₁) (c J₂) (c J) (sumVertex e) (sumVec e))
    (symbol : ∀ (J : Type) [Fintype J] [DecidableEq J], HasSymbol X.conn μ fun s => c J (s.map (·, 0))) :
    ∃ κ : Kron p 1 X.conn χ, ∀ (J : Type) [Fintype J] [DecidableEq J], HasSymbol X.conn μ fun s => κ.c J (s.map (·, 0)) := by
  have := MonicAffineCocycles.charP_residue (p := p)
  obtain ⟨_, res⟩ := MonicAffineCocycles.residue_shell r
  have one := MonicAffineCocycles.signed_one (a := .mk0 (1 + p : E) MonicAffineCocycles.succ_ne) (cocycle Unit) rfl (MonicAffineCocycles.eps_succ q rfl) (MonicAffineCocycles.wild q) X.odd (symbol Unit) res
  have key (n : ℕ) : ∀ (J : Type) [Fintype J] [DecidableEq J], Fintype.card J = n → MonicAffineCocycles.Signed X.conn (IsLocalRing.residue _) n (c J) := by
    induction n with
    | zero => exact fun J _ _ z => MonicAffineCocycles.signed_zero z (symbol J)
    | succ n ih =>
      exact fun J _ _ z => .prod (Fintype.equivOfCardEq (by simp [z, add_comm])) (cocycle Unit) (cocycle (Fin n)).1
        (prod Unit (Fin n) J _) one (ih _ (Fintype.card_fin n))
  choose u hu using fun (J : Type) [Fintype J] [DecidableEq J] => (key _ J (mul_one _).symm).isMonic fun _ => MonicAffineCocycles.residue_eq_zero.1
  refine ⟨⟨fun J _ _ s U => (u J : ℤ) * c J s U, fun J _ _ => ?_, fun J₁ J₂ J _ _ _ _ _ _ e => ?_, hu⟩, fun J _ _ => ?_⟩
  · rw [mul_one]; exact MonicAffineCocycles.isCocycle_mul (cocycle J) _
  · rw [mul_one]; exact MonicAffineCocycles.isProd_sign (prod J₁ J₂ J e) _ _ _
  · obtain ⟨v, hv⟩ := symbol J
    refine ⟨v * u J, ?_⟩
    convert hv using 2
    simp only [cube, MonicAffineCocycles.kuhn_mul]
    rcases Int.units_eq_one_or (u J) with k | k <;> simp [k]

end ArtinAllFields.Kron
