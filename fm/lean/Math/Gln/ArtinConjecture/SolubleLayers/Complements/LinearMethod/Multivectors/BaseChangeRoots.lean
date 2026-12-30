import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Multivectors.Parameters.BaseChangeEulerRoots
import Gln.ArtinConjecture.SolubleLayers.Complements.LinearMethod.Assembly.LocalExactness
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 200000
noncomputable section
namespace ArtinSoluble.L.Multivectors.Par
open Filter Topology Polynomial
open Fam hiding Generic decompositionEmbedding₂
open Z (resDeg ofRoots)
variable {p : ℕ} [hp : Fact p.Prime] {B : Base p} {π π₁ : Z.Form} {v q : QPlace} {f : ℕ} {G G₁ : Subgroup GQ}

theorem isCentralCharacter_baseChange {ω k} (c : IsCC B π ω) (al : HasWt B π.G ω k) (bc : π.IsBC π₁) (n : π₁.N = π.N) : IsCC B π₁ ω := by
  obtain ⟨α, e, av, -⟩ := al
  refine ⟨Z.PadicHeckeCharacter.char_res c.1 bc.le, ?_⟩
  filter_upwards [c.2, Z.PartialLFunctionIdentity.ae_unr av, bc.frob] with v k u ⟨a, h, h₁⟩ φ₁ f₁
  obtain ⟨φ, f⟩ := Z.PartialLFunctionIdentity.exists_frob π v
  have d : (ofRoots a).natDegree = π.N := h ▸ natDegree_eq_of_le_of_coeff_ne_zero (Partner.locWell.2.1 π _) fun z =>
    Z.PadicHeckeCharacter.char_ne c.1 f.1 (by simp [k φ f, Z.Form.H, z])
  obtain ⟨x, y⟩ := ofRoots_top a (bc.deg_ne_zero v)
  simp only [leadingCoeff, x, d, Odd.neg_one_pow (n := π.N) π.odd, neg_one_mul] at y
  rw [Z.PartialLFunctionIdentity.char_frob c.1 (e ▸ u) bc.le f f₁, k φ f]
  simp only [Z.Form.H, coeff_map, h, h₁, n, ← map_neg B.ι, y, map_pow]

variable [IsIso B]

theorem rootsUp_of_baseChange (le : π.G ≤ B.E) (h : π.IsBC π₁) (ab : ∀ a ∈ π.G, ∀ b ∈ π.G, a * b * a⁻¹ * b⁻¹ ∈ π₁.G) (v) :
    RootsUp B π π₁ v v (π₁.G.relIndex π.G) := by
  classical
  have nm {a} (ha : a ∈ π.G) {g} (m : g ∈ π₁.G) : a * g * a⁻¹ ∈ π₁.G := by simpa using mul_mem (ab a ha g (h.le m)) m
  have nm' {a} (ha : a ∈ π.G) (g) : a * g * a⁻¹ ∈ π₁.G ↔ g ∈ π₁.G := ⟨fun m => by simpa [mul_assoc] using nm (inv_mem ha) m, nm ha⟩
  have : (π₁.G.subgroupOf π.G).Normal := ⟨fun _ m a => nm a.2 m⟩
  obtain ⟨r, dv, hr⟩ := resDeg_normal h.le v
  obtain ⟨I, _, α, card, hα, inj, i, one⟩ := exists_dual (B := B) π₁.isOpen h.le ab
  obtain ⟨s, hs⟩ := Z.PartialLFunctionIdentity.exists_above π π₁ v
  obtain ⟨ρ, e, tw⟩ : ∃ ρ : I → Z.Form, ρ i = π ∧ ∀ j, π.IsTwist B.ι (α j) (ρ j) :=
    ⟨Function.update (fun j => Fam.twist B π (α j)) i π, by simp, (Function.forall_update_iff _ fun j => π.IsTwist B.ι (α j)).2
      ⟨⟨rfl, (Aut.isTwist (hα i).1).alg, by simp [one]⟩, fun j _ => Aut.isTwist (hα j).1⟩⟩
  have x := (((Partner.inductionBaseChangeExact₂ Partner.locWell Partner.twEx Partner.lamEx Partner.functionalEquationInput_holds p B.toZ IsIso.out _ _ v h.le le).choose_spec.2.2
    _ _ _ rfl rfl hs).2 h I α ρ card (fun j => ⟨(hα j).1.isChar, (hα j).2⟩) inj tw).2.1
  refine ⟨r, dv, hr, fun z hz => ?_⟩
  replace x := congrArg (fun P => (P.map B.ι).eval z) x
  simp only [Polynomial.map_prod, eval_prod] at x
  obtain ⟨w, m, k⟩ := Finset.prod_eq_zero_iff.1 (x.symm.trans (Finset.prod_eq_zero (Finset.mem_univ i) (by rwa [e])))
  obtain ⟨g, hg, rfl⟩ := Z.PartialLFunctionIdentity.of_above h.le (hs.1 m)
  rw [Z.resDeg_conj (nm' hg), Z.resDeg_conj (conj_mem_iff hg), hr, Nat.mul_div_cancel_left _ (π.resDeg_ne_zero v).bot_lt,
    ((Partner.locWell.2.2.2 _ _ g (Aut.tc (h.le.trans le)) (h.isConj hg (nm' hg))).2.2 v).1] at k
  simpa [Polynomial.map_comp, Z.Form.H] using k

end ArtinSoluble.L.Multivectors.Par
