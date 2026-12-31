import Gln.ArtinConjecture.SolubleLayers.LinearMethod.PatchedFamilies.ToralForms
import Gln.ArtinConjecture.SolubleLayers.Complements.LinearMethod.Assembly.LocalExactness
import Gln.ArtinConjecture.SolubleLayers.Complements.ZetaCocycles.InducedUnramified
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 200000
noncomputable section
namespace ArtinSoluble.L.PatchedFamilies
open Fam Z.Form Z.Form.FC Polynomial
open Z (Form IsPadicAvatar₂ resDeg)
open LocalCorrespondence.LF (deg)
variable {p : ℕ} [Fact p.Prime] {B : Base p} {π π₁ : Form} {v : QPlace}
namespace Tor
variable {a : LocalCorrespondence.ArtinMapFamily} {ε : LocalCorrespondence.EpsilonFactorFunction} {r : LocalCorrespondence.Rec}

theorem rank_le [IsIso B] (le : π.G ≤ B.E) (h : π.IsBC π₁) : π.N ≤ π₁.N := by
  obtain ⟨n, k⟩ := Z.PartialLFunctionIdentity.ae_iff.1 ((Fam.Partner.locWell.2.2.1 π (Fam.Aut.tc le)).and h.frob)
  obtain ⟨v, big, -⟩ := GQ.chebotarev (U := ⊤) isOpen_univ 1 n
  obtain ⟨u, a, e, e₁⟩ := k v big.le
  refine (Z.Ind.le_natDegree (B := B.toZ) le u).trans ?_
  rw [e, ← (Multivectors.Par.ofRoots_top a (h.deg_ne_zero v)).1, ← e₁]
  exact Fam.Partner.locWell.2.1 _ _
end Tor

theorem toralAt_of_baseChange_unramified (le : π.G ≤ B.E) (h : π.IsBC π₁) (ab : ∀ a ∈ π.G, ∀ b ∈ π.G, a * b * a⁻¹ * b⁻¹ ∈ π₁.G) {n : ℕ}
    (pow : ∀ g ∈ π.G, g ^ n ∈ π₁.G) (unr : π₁.Unr v) : ToralAt π v n := by
  have : IsIso B := ⟨fun z => (Set.ext_iff.1 B.range_ι z).trans (exists_congr fun _ => eq_comm)⟩
  have nm {a} (ha : a ∈ π.G) {g} (m : g ∈ π₁.G) : a * g * a⁻¹ ∈ π₁.G := by simpa using mul_mem (ab a ha g (h.le m)) m
  have nm' {a} (ha : a ∈ π.G) (g) : a * g * a⁻¹ ∈ π₁.G ↔ g ∈ π₁.G := ⟨fun m => by simpa [mul_assoc] using nm (inv_mem ha) m, nm ha⟩
  have : (π₁.G.subgroupOf π.G).Normal := ⟨fun _ m a => nm a.2 m⟩
  obtain ⟨f, -, hf⟩ := Multivectors.Par.resDeg_normal h.le v
  obtain ⟨I, _, α, card, hα, inj, i₀, -⟩ := Multivectors.Par.exists_dual (B := B) π₁.isOpen h.le ab
  have : Nonempty I := ⟨i₀⟩
  obtain ⟨s, hs⟩ := Z.PartialLFunctionIdentity.exists_above π π₁ v
  have tw (i) := Fam.Aut.isTwist (hα i).1
  have x := open Fam.Partner in (((inductionBaseChangeExact₂ locWell twEx lamEx functionalEquationInput_holds p B.toZ IsIso.out _ _ v h.le le).choose_spec.2.2
    _ _ _ rfl rfl hs).2 h I α _ card (fun j => ⟨(hα j).1.isChar, (hα j).2⟩) inj tw).2.1
  have big (w) (m : w ∈ s) : f * π.f.n ≤ ((π₁.euler (π₁.pl w)).comp (X ^ (resDeg π₁.G w / resDeg π.G w))).natDegree := by
    obtain ⟨g, hg, rfl⟩ := Z.PartialLFunctionIdentity.of_above h.le (hs.1 m)
    rw [Z.resDeg_conj (nm' hg), Z.resDeg_conj (Multivectors.Par.conj_mem_iff hg), hf, Nat.mul_div_cancel_left _ (π.resDeg_ne_zero v).bot_lt,
      ((Fam.Partner.locWell.2.2.2 _ _ g (Fam.Aut.tc (h.le.trans le)) (h.isConj hg (nm' hg))).2.2 v).1, natDegree_comp, natDegree_X_pow, mul_comm]
    exact Nat.mul_le_mul_right _ ((Tor.rank_le le h).trans (Z.Ind.le_natDegree (B := B.toZ) (h.le.trans le) unr))
  have pos : 0 < f * π.f.n := Nat.mul_pos (right_ne_zero_of_mul (hf ▸ π₁.resDeg_ne_zero v)).bot_lt π.odd.pos
  have d := s.card_nsmul_le_sum _ _ big
  rw [← natDegree_prod _ _ fun w m => ne_zero_of_natDegree_gt (pos.trans_le (big w m)), ← x, smul_eq_mul, ← mul_assoc] at d
  obtain ⟨a, ε, r, L⟩ := FC.llc.2.2.1
  obtain ⟨P, hP⟩ := π.exists_isCusp
  choose η _ _ av using fun i => FamilyFunctionalEquation.exists_hecke (K := π.K) (hα i).1
  obtain ⟨θ, mem, ine, eq⟩ := Tor.exists_weil (B := B) L v (w := π.pl v) rfl
  let c (i) : (LocalCorrespondence.lf (π.pl v)).W →* ℂˣ := ((η i).loc (π.pl v)).comp (a (LocalCorrespondence.lf (π.pl v)))
  replace eq (i u) : α i (θ u) = B.ι (c i u) := eq _ _ (hα i).1 (av i) u
  refine (Tor.toral (V := r _ _ (TwistParameter.irr P (π.pl v))) (e := n) c (fun i u => Units.ext (B.ι.injective ?_)) (fun i J e => ?_)
    (d.trans ((natDegree_prod_le ..).trans (Finset.sum_le_sum fun i _ => Tor.twist_deg L hP (av i) (tw i) v)))).imp
    fun U k => ⟨(TwistParameter.par_iff L hP).2 k.1, k.2⟩
  · rw [Units.val_pow_eq_pow_val, map_pow, ← eq, ← Z.PartialLFunctionIdentity.char_pow (hα i).1.isChar (mem u), (hα i).2 _ (pow _ (mem u))]; simp
  rw [← Fintype.card_coe J]
  refine Tor.card_le (α := fun j : J => α j) (β := α i) h.le (fun j => (hα j).1.isChar) (fun j => (hα j).2)
    (fun _ _ n => inj _ _ (Subtype.val_injective.ne n)) (fun j g a b => ?_) (fun w m => Z.PartialLFunctionIdentity.of_above h.le (hs.1 m)) (fun g m => ?_) hf (π₁.resDeg_ne_zero v)
  · obtain ⟨u, z, rfl⟩ := ine g a b
    simp only [eq, e j j.2 u z]
  · obtain ⟨w, a, b⟩ := hs.2.2 ⟨g • v, (Z.PartialLFunctionIdentity.place_eq_iff_exists_smul₃.2 ⟨g, m, rfl⟩).symm, rfl⟩
    exact ⟨w, a, Z.PartialLFunctionIdentity.place_eq_iff_exists_smul₃.1 b⟩

theorem toralOfBC {J : ArtinGalois.Fam.Base} (B : Base J.p) : ToralOfBC B := by
  intro π π₁ n χ le h k v
  have e {G : Type} [Group G] (χ : G →* Multiplicative (ZMod n)) (a b) : χ (a * b * a⁻¹ * b⁻¹) = 1 ∧ χ (a ^ n) = 1 :=
    ⟨by simp, Multiplicative.toAdd.injective (by simp)⟩
  replace e := e χ
  simp only [k, Subgroup.coe_mul, Subgroup.coe_inv, Subgroup.coe_pow, Subtype.forall] at e
  exact toralAt_of_baseChange_unramified le h (fun a x b y => (e a x b y).1) fun a x => (e a x a x).2

end ArtinSoluble.L.PatchedFamilies
