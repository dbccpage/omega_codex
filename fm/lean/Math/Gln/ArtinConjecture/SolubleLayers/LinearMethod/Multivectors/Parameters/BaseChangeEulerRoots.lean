import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Multivectors.Parameters.OneField
noncomputable section
namespace ArtinSoluble.L.Multivectors.Par
open Filter Topology Polynomial
open Fam hiding Generic decompositionEmbedding₂
open Z (resDeg ofRoots)
variable {p : ℕ} [hp : Fact p.Prime] {B : Base p} {π π₁ : Z.Form} {v q : QPlace} {f : ℕ} {G G₁ : Subgroup GQ}

theorem ofRoots_top (a : Multiset ℂ) (f0 : f ≠ 0) : (ofRoots (a.map (· ^ f))).natDegree = (ofRoots a).natDegree ∧
    (-1) ^ (ofRoots a).natDegree * (ofRoots (a.map (· ^ f))).leadingCoeff = ((-1) ^ (ofRoots a).natDegree * (ofRoots a).leadingCoeff) ^ f := by
  induction a using Multiset.induction with
  | empty => simp [ofRoots]
  | cons z a ih =>
    simp only [Multiset.map_cons, Z.ofRoots_cons]
    obtain rfl | n := eq_or_ne z 0
    · simpa [f0] using ih
    have l := lin n
    have k := lin (pow_ne_zero f n)
    simp only [natDegree_mul (ne_zero_of_natDegree_gt (n := 0) l.1.ge) (Z.ofRoots_ne_zero _),
      natDegree_mul (ne_zero_of_natDegree_gt (n := 0) k.1.ge) (Z.ofRoots_ne_zero _), leadingCoeff_mul, l, k, ih.1, true_and]
    linear_combination z ^ f * ih.2

theorem cc_conj {ω a} (c : IsCC B π ω) (h : π₁.IsConj a π) (n : π₁.N = π.N) : IsCC B π₁ fun g => ω (a * g * a⁻¹) := by
  refine ⟨⟨c.1.1.comp (IsTopologicalGroup.continuous_conj a).continuousOn fun g => (h.field g).2, by simp [c.1.2],
    fun x hx y hy => by rw [← c.1.3 _ ((h.field x).2 hx) _ ((h.field y).2 hy), conj_mul], by simp⟩, ?_⟩
  filter_upwards [Z.PartialLFunctionIdentity.ae_smul c.2, h.frob] with v k e φ f
  rw [k a _ (Z.PartialLFunctionIdentity.frob_smul h.field f), Z.Form.H, e, n]; rfl

variable (B π π₁ v q f) in
def RootsUp : Prop := ∃ r, r ∣ f ∧ resDeg π₁.G q = resDeg π.G v * r ∧ ∀ z, (π.H B.ι v).eval z = 0 → (π₁.H B.ι q).eval (z ^ r) = 0

theorem conj_mem_iff {g} (h : g ∈ G) (x) : g * x * g⁻¹ ∈ G ↔ x ∈ G := by rw [mul_mem_cancel_right (inv_mem h), mul_mem_cancel_left h]

theorem RootsUp.of_mem {w} (h : RootsUp B π π₁ w q f) (m : w ∈ Z.primeOf π.G v) : RootsUp B π π₁ v q f := by
  obtain ⟨g, m, rfl⟩ := m
  rwa [RootsUp, Z.Form.H, Z.Form.place_smul₄ m, Z.resDeg_conj (conj_mem_iff m)] at h

theorem resDeg_normal (le : G₁ ≤ G) [(G₁.subgroupOf G).Normal] (v : QPlace) : ∃ r, r ∣ G₁.relIndex G ∧ resDeg G₁ v = resDeg G v * r := by
  have l : v.D ⊓ G ⊔ v.I ≤ v.D := sup_le inf_le_left v.I_le_D
  refine ⟨_, ?_, (Subgroup.relIndex_mul_relIndex _ _ _ (by gcongr) l).symm.trans (mul_comm ..)⟩
  have : (v.D ⊓ G₁ ⊔ v.I).relIndex (v.D ⊓ G) = (v.D ⊓ G₁ ⊔ v.I).relIndex (v.D ⊓ G ⊔ v.I) :=
    Nat.card_eq_of_bijective (Subgroup.quotientSubgroupOfEmbeddingOfLE _ le_sup_left) ⟨Function.Embedding.injective _, QuotientGroup.forall_mk.2 fun x => by
      obtain ⟨i, a, b⟩ := (Z.mem_inf_sup v.I_le_D (fun _ a _ b => QPlace.conj_mem_I a b) (l x.2)).1 x.2
      refine ⟨QuotientGroup.mk ⟨x * i, v.D.mul_mem (l x.2) (v.I_le_D a), b⟩, QuotientGroup.eq.2 (Subgroup.mem_sup_right (S := v.D ⊓ G₁) ?_)⟩
      show (x.1 * i)⁻¹ * x ∈ v.I
      simpa using a⟩
  rw [← this]
  refine (Subgroup.index_dvd_of_le (H := G₁.subgroupOf (v.D ⊓ G)) fun x h => Subgroup.mem_sup_left (S := v.D ⊓ G₁) ⟨x.2.1, h⟩).trans ?_
  rw [← Subgroup.relIndex, ← Subgroup.relIndex_subgroupOf inf_le_right]
  exact Subgroup.relIndex_dvd_index_of_normal ..

theorem exists_dual (o : IsOpen (G₁ : Set GQ)) (le : G₁ ≤ G) [(G₁.subgroupOf G).Normal] (ab : ∀ a ∈ G, ∀ b ∈ G, a * b * a⁻¹ * b⁻¹ ∈ G₁) :
    ∃ (I : Type) (_ : Fintype I) (α : I → GQ → ℂ_[p]), Fintype.card I = G₁.relIndex G ∧ (∀ i, HasWt B G (α i) 0 ∧ ∀ g ∈ G₁, α i g = 1) ∧
      (∀ i j, i ≠ j → ∃ g ∈ G, α i g ≠ α j g) ∧ ∃ i, ∀ g, α i g = 1 := by
  classical
  have := G₁.quotient_finite_of_isOpen o
  have := G₁.finiteIndex_of_finite_quotient
  obtain ⟨Q, _, _, q, sur, lc, card, ker⟩ : ∃ (Q : Type) (_ : CommGroup Q) (_ : Finite Q) (q : G →* Q), Function.Surjective q ∧ IsLocallyConstant q ∧
      Nat.card Q = G₁.relIndex G ∧ ∀ g, g.1 ∈ G₁ → q g = 1 :=
    have := QuotientGroup.discreteTopology (G.subgroupOf_isOpen G₁ o)
    ⟨G ⧸ G₁.subgroupOf G, ⟨QuotientGroup.forall_mk.2 fun a => QuotientGroup.forall_mk.2 fun b => commutatorElement_eq_one_iff_mul_comm.1
      ((QuotientGroup.eq_one_iff (a * b * a⁻¹ * b⁻¹)).2 (ab _ a.2 _ b.2))⟩, inferInstance, QuotientGroup.mk' _, Quot.mk_surjective,
      (IsLocallyConstant.iff_continuous _).2 QuotientGroup.continuous_mk, rfl, fun g h => (QuotientGroup.eq_one_iff g).2 h⟩
  have := Fintype.ofFinite (Q →* ℂ_[p]ˣ)
  refine ⟨_, this, fun χ g => if h : g ∈ G then χ (q ⟨g, h⟩) else 1, ?_, fun χ => ⟨?_, fun g h => by simp [le h, ker ⟨g, le h⟩ h]⟩, fun i j n => ?_, 1, by simp⟩
  · rw [← Nat.card_eq_fintype_card, CommGroup.card_monoidHom_of_hasEnoughRootsOfUnity, card]
  · refine ArtinSoluble.C.IsAlg.of_finite (B := B.toZ) (Subgroup.isOpen_mono le o) (show Z.IsChar G .univ _ from
      ⟨continuousOn_iff_continuous_restrict.2 ((lc.comp fun x => (χ x).1).continuous.congr (by simp)), ?_, fun a ha b hb => ?_, by simp⟩) (Nat.card_pos (α := Q)) fun g h => ?_
    · simp [ker ⟨1, one_mem _⟩ (one_mem _)]
    · simp only [dif_pos, ha, hb, mul_mem ha hb, ← Units.val_mul, ← map_mul]; rfl
    · simp only [dif_pos h, ← Units.val_pow_eq_pow_val, ← map_pow χ, pow_card_eq_one', map_one]; rfl
  · obtain ⟨g, h⟩ := sur.exists.1 (DFunLike.ne_iff.1 n)
    exact ⟨g, g.2, by simpa [Units.val_inj] using h⟩

variable [IsIso B]

variable {W : Basic} {L L₁ : LimitField p} [B.Over L.toSubgroup] [B.Over L₁.toSubgroup] {π π₁ : ℕ → Z.Form} {S₀ S₁ : Set (Place p)} {O O₁ : Coef p}
  (h : IsLim B W L π S₀ O) (h₁ : IsLim B W L₁ π₁ S₁ O₁)
include h h₁

theorem cen_conj {a : 𝔾 p} (hL) {a' : ℕ → GQ} (e : a⁻¹ * ofSeq p a' ∈ L₁) (r : ∀ᶠ m in NatHyperfilter, (π₁ m).IsConj (a' m) (π m)) :
    cen B L₁ π₁ = Ch.conj (cen B L π) a hL :=
  let ⟨_, l, cc⟩ := h.cen_spec
  h₁.cen_eq (l.conj a hL a' e) (by filter_upwards [cc, r, h.basic, h₁.basic] with m a b c d using cc_conj a b (d.rank.trans c.rank.symm))

end ArtinSoluble.L.Multivectors.Par
