import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.SenTheory.SenOperator.IndexPSubgroup
import Gln.ForMathlib.Compatibility.MemLp

noncomputable section
namespace ProPGrothendieck.SO.G
open Finset AbsoluteGrothendieck.CharacterOnH2FromWeights.Adm
open scoped Classical
variable {p : ℕ} [hp : Fact p.Prime] {J : Type} [Fintype J]
theorem index_ker_eq_prime_of_ne_one {G : Type} [Group G] (f : G →* Multiplicative (ZMod p)) {s : G} (n : f s ≠ 1) : f.ker.index = p := by
  have : Fact (Nat.card (Multiplicative (ZMod p))).Prime := ⟨by simpa using hp.out⟩
  rw [Subgroup.index_ker, (f.range.eq_bot_or_eq_top_of_prime_card).resolve_left fun e => n (e.le ⟨s, rfl⟩)]
  simp
theorem card_dotProduct_ne_zero_zmod {a : J → ZMod p} (n : a ≠ 0) : #{l : J → ZMod p | l ⬝ᵥ a ≠ 0} = p ^ (Fintype.card J - 1) * (p - 1) := by
  obtain ⟨j, n⟩ := Function.ne_iff.1 n
  let f : Multiplicative (J → ZMod p) →* Multiplicative (ZMod p) := .mk' (fun l => .ofAdd (l.toAdd ⬝ᵥ a)) (by simp)
  have e := f.ker.card_mul_index
  rw [index_ker_eq_prime_of_ne_one f (s := .ofAdd (Pi.single j 1)) (by simpa [f] using n), Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_subtype, Fintype.card_multiplicative, Fintype.card_fun, ZMod.card,
    ← Nat.sub_add_cancel (Fintype.card_pos_iff.2 ⟨j⟩), pow_succ] at e
  have k := card_filter_add_card_filter_not (s := univ) fun l : J → ZMod p => l ⬝ᵥ a = 0
  rw [show #{l : J → ZMod p | l ⬝ᵥ a = 0} = p ^ (Fintype.card J - 1) from (card_equiv Multiplicative.ofAdd (by simp [f])).trans (Nat.eq_of_mul_eq_mul_right hp.out.pos e), card_univ, Fintype.card_fun, ZMod.card, ← Nat.sub_add_cancel (Fintype.card_pos_iff.2 ⟨j⟩), pow_succ, Nat.add_sub_cancel] at k
  rw [Nat.mul_sub_one]
  exact Nat.eq_sub_of_add_eq' k
variable {K Γ : Type} [NormedField K] [Group Γ] [MulSemiringAction Γ K] (φ : Γ →* Multiplicative (J → ZMod p))
abbrev sen_c (l : J → ZMod p) (g : Γ) : ZMod p := l ⬝ᵥ (φ g).toAdd
variable (K) in
def sen_L (β : ℝ) : Prop := ‖(p : K)‖ ≤ β ∧ β ≤ 1 ∧ (∀ l s, sen_c φ l s ≠ 0 → β < 1) ∧
  (∀ l (m : K), (∀ g, sen_c φ l g = 0 → g • m = m) → (∀ g, sen_c φ l g ≠ 0 → ‖g • m - m‖ = 1) → ∃ a ∈ sen_F K (⊤ : Subgroup Γ), ‖m - a‖ ^ (p - 1) * β ≤ 1) ∧
  (β < 1 → ∃ l s, sen_c φ l s ≠ 0 ∧ ∀ m ∈ sen_F K φ.ker, ∀ c ∈ sen_F K (⊤ : Subgroup Γ), ∀ D : ℝ, 1 ≤ D → ‖p * c‖ = 1 → (∀ h, sen_c φ l h = 0 → ‖h • m - m‖ ≤ D) → ‖s • m - m - c‖ ≤ D →
    β ^ (p ^ Fintype.card J - 1) ≤ (β ^ 2 * D) ^ (p ^ (Fintype.card J - 1) * (p - 1)))
variable [IsUltrametricDist K] [CharZero K] (p1 : ‖(p : K)‖ < 1) (iso : ∀ (g : Γ) (y : K), ‖g • y‖ = ‖y‖) (res : ∀ z : K, ‖z‖ = 1 → ∃ a ∈ sen_F K (⊤ : Subgroup Γ), ‖z - a‖ < 1)
include p1 iso res
theorem sen_l0 [Fintype Γ] (inj : Function.Injective φ) (disc : ∀ C : Subgroup Γ, ∃ π, sen_U (sen_F K C) π) (ft : ∀ g : Γ, (∀ y : K, g • y = y) → g = 1) : ∃ β, sen_L K φ β := by
  obtain ⟨μ, μ1, h⟩ := sen_x iso res disc ft
  let ψ : (J → ZMod p) → Γ →* Multiplicative (ZMod p) := fun l => .mk' (fun g => .ofAdd (sen_c φ l g)) (by simp [sen_c])
  have mk : ∀ l g, g ∈ (ψ l).ker ↔ sen_c φ l g = 0 := fun _ _ => Iff.rfl
  let B := fun l => ∏ g with ¬ g ∈ (ψ l).ker, μ g
  have C := fun l s (n : sen_c φ l s ≠ 0) => sen_C iso res disc hp.out p1 μ1 h (ψ l).ker (index_ker_eq_prime_of_ne_one (ψ l) (s := s) n) (B := B l) (by simp only [B]; convert rfl)
  have B0 : ∀ l, 0 ≤ B l := fun l => prod_nonneg fun g _ => (μ1 g).1
  have B1 : ∀ l, (∀ s, sen_c φ l s = 0) → B l = 1 := fun l z => prod_eq_one fun g m => absurd (z g) (mem_filter.1 m).2
  obtain ⟨l₀, mn⟩ := Finite.exists_min B
  refine ⟨B l₀, ?_, (mn 0).trans_eq (B1 0 (by simp)), fun l s n => (mn l).trans_lt (C l s n).2.1, fun l m k k' => ?_, fun o => ?_⟩
  · exact (em _).elim (fun z => B1 l₀ z ▸ p1.le) fun z => (not_forall.1 z).elim fun s n => (C l₀ s n).1
  · by_cases z : ∀ s, sen_c φ l s = 0
    · exact ⟨m, mem_fixedField_iff_forall_smul_eq.2 fun g _ => k g (z g), by simp [Nat.sub_ne_zero_of_lt hp.out.one_lt]⟩
    obtain ⟨s, n⟩ := not_forall.1 z
    exact ((C l s n).2.2.1 m (mem_fixedField_iff_forall_smul_eq.2 k) k').imp fun a i => ⟨i.1, (mul_le_mul_of_nonneg_left (mn l) (by positivity)).trans i.2⟩
  obtain ⟨s, n⟩ := not_forall.1 (mt (B1 l₀) o.ne)
  refine ⟨l₀, s, n, fun m _ c mc D D1 c1 k k' => le_trans ?_ (pow_le_pow_left₀ (prod_nonneg fun g _ => (μ1 g).1) ((C l₀ s n).2.2.2 s m c D D1 mc c1 k k') _)⟩
  have e : ∏ l, B l = (∏ g ∈ univ.erase 1, μ g) ^ (p ^ (Fintype.card J - 1) * (p - 1)) := by
    simp only [B, prod_filter]
    rw [prod_comm, ← prod_pow, ← mul_prod_erase _ _ (mem_univ 1), prod_eq_one fun l _ => if_neg (not_not.2 (one_mem _)), one_mul]
    refine prod_congr rfl fun g m => ?_
    rw [← prod_filter, prod_const, ← card_dotProduct_ne_zero_zmod (a := (φ g).toAdd) fun z => ne_of_mem_erase m (inj (by rw [map_one]; exact z))]
    simp only [mk]
  rw [← e, ← mul_prod_erase _ _ (mem_univ 0), B1 0 (by simp), one_mul]
  simpa using prod_le_prod₀ (s := univ.erase (0 : J → ZMod p)) (fun _ _ => B0 l₀) fun l _ => mn l
theorem sen_exists_level_invariant (disc : ∀ C : Subgroup Γ, φ.ker ≤ C → ∃ π, sen_U (sen_F K C) π) (ft : ∀ g : Γ, (∀ y ∈ sen_F K φ.ker, g • y = y) → g ∈ φ.ker) : ∃ β, sen_L K φ β := by
  let : MulSemiringAction (Γ ⧸ φ.ker) (sen_F K φ.ker) := inferInstanceAs (MulSemiringAction (Γ ⧸ φ.ker) (FixedPoints.subring K φ.ker))
  have sm : ∀ (g : Γ) (y : sen_F K φ.ker), ((g : Γ ⧸ φ.ker) • y).1 = g • y.1 := fun _ _ => rfl
  have : Finite (Γ ⧸ φ.ker) := .of_injective _ (QuotientGroup.kerLift_injective φ)
  have := Fintype.ofFinite (Γ ⧸ φ.ker)
  have mm : ∀ (C : Subgroup (Γ ⧸ φ.ker)) (y : sen_F K φ.ker), y ∈ sen_F _ C ↔ y.1 ∈ sen_F K (C.comap (QuotientGroup.mk' _)) := fun C y => by
    rw [mem_fixedField_iff_forall_smul_eq, mem_fixedField_iff_forall_smul_eq, QuotientGroup.forall_mk]
    exact forall₂_congr fun g _ => Subtype.ext_iff
  have kc : ∀ C : Subgroup (Γ ⧸ φ.ker), φ.ker ≤ C.comap (QuotientGroup.mk' _) := fun C g m => Subgroup.mem_comap.2 (((QuotientGroup.eq_one_iff g).2 m).symm ▸ one_mem C :)
  obtain ⟨β, b1, b2, b3, b4, b5⟩ := sen_l0 (K := sen_F K φ.ker) (QuotientGroup.kerLift φ) p1 (QuotientGroup.forall_mk.2 fun g y => iso g y.1)
    (fun z o => let ⟨a, m, k⟩ := res z.1 o; ⟨⟨a, sen_fixedField_top_le₂ m⟩, (mm ⊤ _).2 m, k⟩) (QuotientGroup.kerLift_injective φ)
    (fun C => let ⟨π, m, k1, k2, k3⟩ := disc _ (kc C); ⟨⟨π, mem_fixedField_iff_forall_smul_eq.2 fun g o => mem_fixedField_iff_forall_smul_eq.1 m g (kc C o)⟩, (mm C _).2 m, k1, k2, fun y o n => k3 _ ((mm C y).1 o) fun z => n (Subtype.ext z)⟩)
    (QuotientGroup.forall_mk.2 fun g k => (QuotientGroup.eq_one_iff g).2 (ft g fun y m => congrArg Subtype.val (k ⟨y, m⟩)))
  refine ⟨β, b1, b2, fun l s => b3 l s, fun l m k k' => ?_, fun o => ?_⟩
  · obtain ⟨a, i, j⟩ := b4 l ⟨m, mem_fixedField_iff_forall_smul_eq.2 fun g o => k g (by rw [sen_c, show φ g = 1 from o]; simp)⟩ (QuotientGroup.forall_mk.2 fun g o => Subtype.ext (k g o)) (QuotientGroup.forall_mk.2 k')
    exact ⟨a, (mm ⊤ a).1 i, j⟩
  obtain ⟨l, s, n, k⟩ := b5 o
  obtain ⟨s, rfl⟩ := QuotientGroup.mk_surjective s
  exact ⟨l, s, n, fun m i c j D D1 c1 k1 k2 => k ⟨m, i⟩ ((mm _ _).2 (mem_fixedField_iff_forall_smul_eq.2 fun g o => mem_fixedField_iff_forall_smul_eq.1 i g ((QuotientGroup.eq_one_iff g).1 (QuotientGroup.kerLift_injective φ (o.trans (map_one _).symm)))))
    ⟨c, sen_fixedField_top_le₂ j⟩ ((mm ⊤ _).2 j) D D1 c1 (QuotientGroup.forall_mk.2 k1) k2⟩
end ProPGrothendieck.SO.G
