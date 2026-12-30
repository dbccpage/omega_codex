import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.Zeta.FlippedTypes.Local
import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.Zeta.FlippedTypes.GammaFactor
import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.Zeta.FlippedTypes.Statement
noncomputable section
namespace ArtinSoluble.C.Zeta.Flip.Join
open Z PadicHodge Rec
open Mix (IsWtUnit)
variable {p : ℕ} [Fact p.Prime] {B : Base p} {t : Typ B} {star : Bool} {G : Subgroup GQ} {g : GQ} (L : Leg p)

section
open Classical
def om (P : Prop) : Rec.Char p L.𝒢 := if P then L.A.eps else 1
def sg (P : Prop) : L.𝒢 →ₜ* L.𝒢 := if P then .inv _ else .id _
def tw (P : Prop) (ψ : Rec.Char p L.𝒢) : Rec.Char p L.𝒢 := om L P * ψ.comp (sg L P)
def kk (P : Prop) (l : Emb p L.K → ℤ) : Emb p L.K → ℤ := if P then 1 - l else l
end

theorem sg_involutive₂ (P a) : sg L P (sg L P a) = a := by rw [sg]; split_ifs; exacts [inv_inv a, rfl]
theorem tw_pos {P} (h : P) : tw L P = (L.A.eps / ·) := funext fun ψ => by
  rw [tw, om, sg, if_pos h, if_pos h, div_eq_mul_inv]; exact congrArg _ (DFunLike.ext _ _ (map_inv ψ))
theorem tw_neg {P} (h : ¬ P) : tw L P = id := funext fun ψ => by rw [tw, om, sg, if_neg h, if_neg h]; exact one_mul ψ

theorem char_toC_div (χ ψ : Rec.Char p L.𝒢) (a) : Rec.Char.toC (χ / ψ) a = χ.toC a / ψ.toC a :=
  (congrArg (algebraMap (Qp p) ℂ_[p]) (Units.val_div_eq_div_val (χ a) (ψ a))).trans (map_div₀ ..)

theorem on_eq (ψ : Rec.Char p L.𝒢) {a : L.K} (h : a ≠ 0) : ψ.on L.A.art a = ψ.toC (L.A.art (.mk0 a h)) := by
  simp [Rec.Char.on, h]

variable (B g) in
def localWeights₂ (k : GQ → ℤ) (τ : Emb p L.K) : ℤ := k (g * B.loc g (Function.invFun (Rec.emb L.K) τ))

variable (B g) in
structure Has (ψ : Rec.Char p L.𝒢) (k : GQ → ℤ) : Prop where
  wt : HasIntegerWeights (ψ.on L.A.art) (localWeights₂ B g L k)
  eq : ∀ s, localWeights₂ B g L k (Rec.emb L.K s) = k (g * B.loc g s)
  ne : k 1 + k Qb.conj ≠ 0 → ∃ a ≠ 0, smooth (ψ.on L.A.art) (localWeights₂ B g L k) a ≠ 1

variable {L} (hL : L.IsAt t star G g) {ψ : Rec.Char p L.𝒢} {k : GQ → ℤ}
include hL

theorem has_of_alg (z : P.Roots p) {χ} (a : IsAlg B G χ k) (e : ∀ s : L.K.fixingSubgroup, ψ.toC (L.A.gal s) = χ (B.loc g s)) : Has B g L ψ k := by
  obtain ⟨l, h1, h2, h3⟩ := a.hasWts L.A hL.field z L.U e
  obtain rfl : l = localWeights₂ B g L k := funext fun τ => by rw [localWeights₂, ← h2, Function.invFun_eq ((Rec.emb_surjective L.K) τ)]
  exact ⟨h1, h2, fun h => (h3 h).1⟩

theorem Has.crit (h : Has B g L ψ k) (c : t.Crit k) : L.Crit (tw L (B.inducedPlace g ∈ B.P star) ψ) (kk L (B.inducedPlace g ∈ B.P star) (localWeights₂ B g L k)) := by
  refine ⟨?_, (Rec.emb_surjective L.K).forall.2 fun s => ?_⟩ <;> rw [kk] <;> split_ifs with hP
  · rw [tw_pos L hP]
    filter_upwards [h.wt, L.A.hasIntegerWeights_eps, eventually_ne_nhds one_ne_zero] with a x y n
    rw [on_eq L _ n] at x y ⊢
    rw [char_toC_div, x, y, algChar, algChar, ← Finset.prod_div_distrib]
    exact Finset.prod_congr rfl fun τ _ => (zpow_sub₀ ((map_ne_zero τ).2 n) _ _).symm
  · rw [tw_neg L hP]; exact h.wt
  · rw [hL.type, ← c, Pi.sub_apply, h.eq]; simp [hP]; omega
  · rw [hL.type, ← c, h.eq]; simp [hP]

theorem Has.kk_eq_indicator_range (h : Has B g L ψ (t.Φ.indicator 1)) :
    kk L (B.inducedPlace g ∈ B.P star) (localWeights₂ B g L (t.Φ.indicator 1)) = (Set.range (Rec.emb L.K ∘ L.s)).indicator 1 := by
  classical
  refine funext ((Rec.emb_surjective L.K).forall.2 fun s => ?_)
  simp only [Set.indicator_apply, hL.type]
  by_cases a : B.inducedPlace g ∈ B.P star <;> by_cases b : g * B.loc g s ∈ t.Φ <;> simp [kk, a, b, h.eq]

theorem exists_local (ht : t.Good) (hp : 7 ≤ p) (z : P.Roots p) {κ : Type} [Fintype κ] [DecidableEq κ] {s : κ → Γ p} (inj : Function.Injective (Rec.emb L.K ∘ s))
    (rg : ∀ σ, Rec.emb L.K σ ∈ Set.range (Rec.emb L.K ∘ s) ↔ g * B.loc g σ ∉ t.Φ) :
    ∃ ok c y u, L.IsLinear z s (tw L (B.inducedPlace g ∈ B.P star)) ok c ∧ IsWtUnit u ∧ ∀ ψ k, Has B g L ψ k → t.Crit k →
      (∃ a ≠ 0, smooth (ψ.on L.A.art) (localWeights₂ B g L k) a ≠ 1) → ok ψ (kk L (B.inducedPlace g ∈ B.P star) (localWeights₂ B g L k)) ∧
      ∀ S χ, IsLev p G S → Z.IsChar G S χ → IsAlg B G χ k → (∀ s : L.K.fixingSubgroup, ψ.toC (L.A.gal s) = χ (B.loc g s)) →
        ∀ I, IsFinitePlaceSet G I → I ⊆ S → (B.inducedPlace g ∈ I ↔ B.inducedPlace g ∈ B.P star) →
        ψ.toC y * c ψ (kk L (B.inducedPlace g ∈ B.P star) (localWeights₂ B g L k)) * t.val G S I χ =
          u k / (∏ j, ((-k (g * B.loc g (s j))).toNat.factorial : ℂ_[p])) * t.val G S (I ∪ primeOf G (B.inducedPlace g)) χ := by
  have fac : ∀ ψ k, Has B g L ψ k → t.Crit k →
      ∏ j, ((-k (g * B.loc g (s j))).toNat.factorial : ℂ_[p]) = ∏ τ, ((-localWeights₂ B g L k τ).toNat.factorial : ℂ_[p]) := fun ψ k h c =>
    Fintype.prod_of_injective _ inj _ _ ((Rec.emb_surjective L.K).forall.2 fun σ n => by
      rw [rg, not_not, ← c] at n
      rw [h.eq, Int.toNat_of_nonpos (by omega)]; simp) fun j => by simp [h.eq]
  by_cases hP : B.inducedPlace g ∈ B.P star
  · rw [tw_pos L hP]
    refine ⟨_, _, 1, 1, L.dual z s inj (Set.ext ((Rec.emb_surjective L.K).forall.2 fun σ => by rw [rg, hL.type]; simp [hP])), ⟨by simp, by simp⟩,
      fun ψ k h c _ => ⟨trivial, fun S χ _ _ _ _ I hI _ m => ?_⟩⟩
    rw [fac ψ k h c, (Set.union_eq_left (s := I) (t := primeOf G (B.inducedPlace g))).2 fun _ ⟨a, ha, e⟩ => e ▸ hI.stable a ha _ (m.2 hP)]
    simp [kk, hP]
  have cp : ∀ τ, τ ∈ Set.range (Rec.emb L.K ∘ s) ↔ τ ∉ Set.range (Rec.emb L.K ∘ L.s) := (Rec.emb_surjective L.K).forall.2 fun σ => by rw [rg, hL.type]; simp [hP]
  obtain ⟨C, hC, lin⟩ := L.direct z s hp ⟨L.base.inj.sumElim inj fun a b e => (cp _).1 ⟨b, rfl⟩ ⟨a, e⟩, fun τ => Sum.exists.2 ((em _).imp_right (cp τ).2)⟩
  obtain ⟨C', a, hC', a1, γ⟩ := ht.val_gamma L.A hL.field z L.U
  have a0 : a ≠ 0 := by rintro rfl; simp at a1
  have C0 : C' ≠ 0 := by rintro rfl; simp at hC'
  have n1 : ∀ l, ‖algChar (p := p) l a‖ = 1 := fun l => by
    rw [algChar, norm_prod]; exact Finset.prod_eq_one fun τ _ => by rw [norm_zpow, Rec.norm_emb, a1, one_zpow]
  rw [tw_neg L hP]
  simp only [kk, if_neg hP]
  refine ⟨_, _, L.A.art (.mk0 a a0), fun k => (-1) ^ (∑ i, localWeights₂ B g L k (Rec.emb L.K (s i))) * (C / C') * algChar (localWeights₂ B g L k) a, lin,
    ⟨fun k => ?_, fun k l => ?_⟩, fun ψ k h c n => ⟨n, fun S χ hS h1 h2 e I hI le m => ?_⟩⟩
  · rw [norm_mul, norm_mul, n1, norm_div, (eq_inv_of_mul_eq_one_left hC).trans (eq_inv_of_mul_eq_one_left hC').symm]; simp [C0]
  · simp only [algChar, localWeights₂, Pi.add_apply, Pi.zero_apply, Finset.sum_add_distrib, zpow_add₀ (neg_ne_zero.2 (one_ne_zero' ℂ_[p])),
      fun τ : Emb p L.K => zpow_add₀ ((map_ne_zero τ).2 a0), Finset.prod_mul_distrib, Finset.sum_const_zero, zpow_zero, Finset.prod_const_one]
    ring
  · rw [γ S I χ k ψ _ hS hI le (mt m.1 hP) h1 h2 c e h.wt n, fac ψ k h c, smooth, on_eq L _ a0]
    have : algChar (localWeights₂ B g L k) a ≠ 0 := norm_ne_zero_iff.1 (by simp [n1])
    field_simp

omit hL in
theorem prod_steps {ι : Type} [Fintype ι] {v : ι → QPlace} (hv : ∀ i, (v i).char = p) (inj : ∀ i j, v j ∈ primeOf G (v i) → i = j) {I₀ S}
    (h₀ : IsFinitePlaceSet G I₀) (le : I₀ ⊆ S) (hS : IsLev p G S) {V : Set QPlace → ℂ_[p]} {x y : ι → ℂ_[p]}
    (h : ∀ i I, IsFinitePlaceSet G I → I ⊆ S → (v i ∈ I ↔ v i ∈ I₀) → x i * V I = y i * V (I ∪ primeOf G (v i))) :
    (∏ i, x i) * V I₀ = (∏ i, y i) * V (I₀ ∪ ⋃ i, primeOf G (v i)) := by
  classical
  suffices ∀ s : Finset ι, (∏ i ∈ s, x i) * V I₀ = (∏ i ∈ s, y i) * V (I₀ ∪ ⋃ i ∈ s, primeOf G (v i)) by simpa using this .univ
  refine Finset.induction (by simp) fun i s n ih => ?_
  have sub : I₀ ∪ ⋃ i ∈ s, primeOf G (v i) ⊆ S := Set.union_subset le (Set.iUnion₂_subset fun j _ _ ⟨a, ha, e⟩ => e ▸ hS.stable a ha _ (hS.above _ (hv j)))
  rw [Finset.prod_insert n, Finset.prod_insert n, mul_assoc, ih, mul_left_comm, h i (I₀ ∪ ⋃ i ∈ s, primeOf G (v i)) ⟨fun a ha w => Or.imp (h₀.stable a ha w) fun k => ?_,
    hS.finite.subset (Set.image_mono sub)⟩ sub (or_iff_left fun k => ?_), Finset.set_biUnion_insert, Set.union_assoc, Set.union_comm (primeOf G (v i))]
  · ring
  · obtain ⟨j, hj, b, hb, rfl⟩ := Set.mem_iUnion₂.1 k
    exact Set.mem_iUnion₂.2 ⟨j, hj, _, mul_mem ha hb, mul_smul ..⟩
  · obtain ⟨j, hj, e⟩ := Set.mem_iUnion₂.1 k
    exact n (inj j i e ▸ hj)

end ArtinSoluble.C.Zeta.Flip.Join
