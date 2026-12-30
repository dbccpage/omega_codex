import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.FlaggedLoci.GenericComponentSpan
import Gln.ArtinConjecture.AllFields.Monodromy.Lemmas
noncomputable section
namespace ArtinAllFields.EF.MC.ThinLocus
open ArtinSoluble ArtinSoluble.CA Gal RankInduction₂ RankInduction₂.FlaggedLoci IsLocalRing Function
variable {p m : ℕ} [Fact p.Prime] {E : ImagQuad p} {F : Fld E} {v : F.Prime} {B G ι : Type} [CommRing B]

theorem gram (Z : Submodule B (G → B)) (M : Submonoid B) (g : Fin m → G) (h : ∀ a, ∃ z ∈ Z, z (g a) ∈ M ∧ ∀ b < a, z (g b) = 0) (a) :
    ∃ z ∈ Z, z (g a) ∈ M ∧ ∀ b ≠ a, z (g b) = 0 := by
  suffices ∀ k, a.1 + 1 ≤ k → k ≤ m → ∃ z ∈ Z, z (g a) ∈ M ∧ ∀ b ≠ a, b.1 < k → z (g b) = 0 by simpa using this m a.2 le_rfl
  refine Nat.le_induction (fun _ => (h a).imp fun z s => ⟨s.1, s.2.1, fun b _ _ => s.2.2 b (by omega)⟩) fun k l ih lt => ?_
  obtain ⟨z, zm, za, zb⟩ := ih (by omega)
  obtain ⟨w, wm, wa, wb⟩ := h ⟨k, lt⟩
  refine ⟨w (g ⟨k, lt⟩) • z - z (g ⟨k, lt⟩) • w, sub_mem (Z.smul_mem _ zm) (Z.smul_mem _ wm), by simpa [wb a l] using mul_mem wa za, fun b ne s => ?_⟩
  obtain s | rfl := Nat.lt_succ_iff_lt_or_eq.1 s
  · simp [zb b ne s, wb b s]
  · simp [mul_comm]

variable [Group G] [TopologicalSpace G]

variable (p G) in
def homs : Submodule ℤ_[p] (G → ℤ_[p]) where
  carrier := {z | Continuous z ∧ ∀ g h, z (g * h) = z g + z h}
  zero_mem' := ⟨continuous_const, by simp⟩
  add_mem' a b := ⟨a.1.add b.1, fun g h => by simp only [Pi.add_apply, a.2, b.2]; ring⟩
  smul_mem' c _ a := ⟨continuous_const.mul a.1, fun g h => by simp [a.2, mul_add]⟩

def toHom {z} (h : z ∈ homs p G) : G →ₜ* Multiplicative ℤ_[p] := ⟨.mk' (fun g => .ofAdd (z g)) h.2, h.1⟩

def characterCocycles₅ (χ : G →* B) : Submodule B (G → B) where
  carrier := {z | IsCont B z ∧ ∀ g h, z (g * h) = z g + χ g * z h}
  zero_mem' := ⟨.const 0, by simp⟩
  add_mem' a b := ⟨a.1.add b.1, fun g h => by simp only [Pi.add_apply, a.2, b.2]; ring⟩
  smul_mem' c _ a := ⟨(IsCont.const c).mul a.1, fun g h => by simp only [Pi.smul_apply, smul_eq_mul, a.2]; ring⟩

theorem exists_comb [CompactSpace G] (g : ι → G) (a : ι → ℤ_[p]) (s : Finset ι) : ∃ x, ∀ z ∈ homs p G, z x = ∑ i ∈ s, a i * z (g i) := by
  induction s using Finset.cons_induction with
  | empty => exact ⟨1, fun z h => map_one (toHom h)⟩
  | cons i s _ ih =>
  obtain ⟨x, hx⟩ := ih
  obtain ⟨y, hy⟩ : (fun z : homs p G => a i * z.1 (g i)) ∈ Set.range fun y (z : homs p G) => z.1 y := by
    refine PadicInt.denseRange_natCast.induction_on (a i) ?_ fun k => ⟨g i ^ k, funext fun z => ?_⟩
    · exact (isCompact_range (continuous_pi fun z : homs p G => z.2.1)).isClosed.preimage (by fun_prop)
    · exact (congrArg Multiplicative.toAdd (map_pow (toHom z.2) _ k)).trans (nsmul_eq_mul k (z.1 (g i)))
  exact ⟨y * x, fun z h => by rw [h.2, Finset.sum_cons, hx z h, show z y = _ from congrFun hy ⟨z, h⟩]⟩

theorem exists_element_hom_eq_one_forall_eq_zero (f1 : F.F1) (hv : Wild v) (ψ : Fin m → homs p (Dec v)) (le : m ≤ v.place.locDeg F.G) :
    ∃ (g : _) (ν : homs p (Dec v)), ν.1 g = 1 ∧ ∀ j, (ψ j).1 g = 0 := by
  obtain ⟨L⟩ := nonempty_locBasis f1 hv
  have : CompactSpace (Dec v) := isCompact_iff_compactSpace.1 (v.place.isClosed_D.preimage continuous_subtype_val).isCompact
  obtain ⟨a, z, i, ne⟩ := (Fintype.not_linearIndependent_iff (R := ℤ_[p]) (v := fun i j => (ψ j).1 (L.g i))).1 fun h => by
    have := h.fintype_card_le_finrank
    rw [Fintype.card_fin, Module.finrank_fin_fun] at this; omega
  obtain ⟨k, mx⟩ := Finite.exists_max fun i => ‖a i‖
  replace ne : a k ≠ 0 := norm_pos_iff.1 ((norm_pos_iff.2 ne).trans_le (mx i))
  have dv (i) : ∃ b, a k * b = a i := ⟨⟨(a i : ℚ_[p]) / a k, by rw [norm_div]; exact div_le_one_of_le₀ (mx i) (norm_nonneg _)⟩,
    PadicInt.ext (mul_div_cancel₀ _ (PadicInt.coe_ne_zero.2 ne))⟩
  choose b hb using dv
  obtain ⟨x, hx⟩ := exists_comb L.g b .univ
  have l : (fun g => (L.l k g).toAdd) ∈ homs p _ := ⟨(L.l k).continuous, by simp⟩
  refine ⟨x, ⟨_, l⟩, (hx _ l).trans (by simpa [L.dual, ne] using hb k), fun j => mul_left_cancel₀ ne ?_⟩
  rw [hx _ (ψ j).2, Finset.mul_sum]
  simpa [← mul_assoc, hb] using congrFun z j

theorem exists_four (f1 : F.F1) (hv : Wild v) (le : 4 ≤ v.place.locDeg F.G) (γ : Dec v →ₜ* Multiplicative ℤ_[p]) (w : ∃ g, γ g = 1 ∧ F.σ g.1 ≠ 0) :
    ∃ g : Fin 4 → Dec v, ∀ a, γ (g a) = 1 ∧ (F.σ (g a) = 0 ↔ a ≠ 0) ∧ ∃ z ∈ homs p _, z (g a) = 1 ∧ ∀ b ≠ a, z (g b) = 0 := by
  obtain ⟨g0, k, w⟩ := w
  obtain ⟨z0, σ⟩ : ∃ z : homs p (Dec v), ∀ g : Dec v, F.σ g = PadicInt.toZMod (z.1 g) := by
    obtain ⟨c, h, -, e, -⟩ := F.exists_cyc
    obtain ⟨a, b, -⟩ := (Fld.Lev.mem_homs_iff_continuous (wildLev F) inferInstance).1 (h _)
    exact ⟨⟨fun g => c g, b.comp continuous_subtype_val, fun _ _ => a _ _⟩, fun g => (e g).symm⟩
  obtain ⟨y, hy⟩ : ∃ y : homs p (Dec v), ∀ g, y.1 g = 0 ↔ γ g = 1 := ⟨⟨fun g => (γ g).toAdd, γ.continuous, by simp⟩, fun _ => .rfl⟩
  obtain ⟨g1, z1, o1, k1⟩ := exists_element_hom_eq_one_forall_eq_zero f1 hv ![y, z0] (by omega)
  obtain ⟨g2, z2, o2, k2⟩ := exists_element_hom_eq_one_forall_eq_zero f1 hv ![y, z0, z1] (by omega)
  obtain ⟨g3, z3, o3, k3⟩ := exists_element_hom_eq_one_forall_eq_zero f1 hv ![y, z0, z1, z2] le
  simp [Fin.forall_fin_succ, hy] at k1 k2 k3
  rw [σ] at w
  have u : IsUnit (z0.1 g0) := notMem_maximalIdeal.1 (by rwa [← PadicInt.ker_toZMod])
  refine ⟨![g0, g1, g2, g3], fun a => ⟨by fin_cases a <;> simp [k, k1, k2, k3], by fin_cases a <;> simp [σ, w, k1, k2, k3], ?_⟩⟩
  obtain ⟨z, m, ⟨u, e⟩, o⟩ := gram (homs p _) (IsUnit.submonoid _) ![g3, g2, g1, g0] (fun a => ⟨_, (![z3, z2, z1, z0] a).2, by
    fin_cases a <;> simp [IsUnit.mem_submonoid_iff, Fin.forall_fin_succ, u, o1, o2, o3, k1, k2, k3]⟩) a.rev
  have r (a : Fin 4) : ![g0, g1, g2, g3] a = ![g3, g2, g1, g0] a.rev := by fin_cases a <;> rfl
  exact ⟨u⁻¹.1 • z, Submodule.smul_mem _ _ m, by simp [r, ← e], fun b ne => by simp [r, o _ (Fin.rev_injective.ne ne)]⟩

variable [IsDomain B]

theorem exists_move {χ : ι → G →* B} {z : ι → G → B} (c : ∀ j, z j ∈ characterCocycles₅ (χ j)) {φ} {e : ℕ → ℕ} (inj : ∀ j, Injective fun m => χ j φ ^ e m)
    (o : ∀ j, z j φ = 0) (ne : ∀ j, ∃ g, z j g ≠ 0) (g) (s : Finset ι) : ∃ g', Abelianization.of g' = .of g ∧ ∀ j ∈ s, z j g' ≠ 0 := by
  induction s using Finset.cons_induction with
  | empty => exact ⟨g, rfl, by simp⟩
  | cons i s hi ih =>
  obtain ⟨g', ab, H⟩ := ih
  obtain ⟨h, ne⟩ := ne i
  have val (j) (m : ℕ) : z j (φ ^ m * h * (h * φ ^ m)⁻¹ * g') = (χ j φ ^ m - 1) * z j h + z j g' := by
    have pw : z j (φ ^ m) = 0 := by
      induction m with
      | zero => simpa using (c j).2 1 1
      | succ m ih => simp [pow_succ, (c j).2, ih, o]
    have one : χ j (φ ^ m * h * (h * φ ^ m)⁻¹) = 1 := by rw [map_mul, map_mul, mul_comm _ (χ j h), ← map_mul, ← map_mul, mul_inv_cancel, map_one]
    have := (c j).2 (φ ^ m * h * (h * φ ^ m)⁻¹) (h * φ ^ m)
    rw [inv_mul_cancel_right, one, (c j).2 _ h, (c j).2 h, pw, map_pow] at this
    rw [(c j).2, one]; linear_combination -this
  have (j) (m : j ∈ s.cons i hi) : ∀ᶠ m in .cofinite, (χ j φ ^ e m - 1) * z j h + z j g' ≠ 0 := by
    by_cases q : z j h = 0
    · exact .of_forall fun _ => by simpa [q] using H j ((Finset.mem_cons.1 m).resolve_left fun e => ne (e ▸ q))
    · exact (Injective.tendsto_cofinite (f := fun m => (χ j φ ^ e m - 1) * z j h + z j g') fun a b e => inj j (by simpa [q] using e)).eventually (Filter.eventually_cofinite_ne 0)
  obtain ⟨m, hm⟩ := ((Filter.eventually_all_finset _).2 this).exists
  refine ⟨_, ?_, fun j k => (val j (e m)).trans_ne (hm j k)⟩
  rw [map_mul, map_mul, map_inv, map_mul, map_mul, mul_comm (Abelianization.of h), mul_inv_cancel, one_mul, ab]

omit [TopologicalSpace G] in
theorem ab_eq {M : Type} [CommMonoid M] (χ : G →* M) {g g'} (h : Abelianization.of g' = .of g) : χ g' = χ g :=
  congrArg (fun x => (Abelianization.lift χ.toHomUnits x).1) h

variable [IsCNL B]

theorem exists_cocycle_vanishing_ne_zero (hp : (p : B) ∈ maximalIdeal B) (hv : Wild v) {α : Dec v →* B} (ca : IsCont B α) (g : Fin m → Dec v) (le : m ≤ v.place.locDeg F.G) :
    ∃ z ∈ characterCocycles₅ α, (∀ a, z (g a) = 0) ∧ ∃ g, z g ≠ 0 := by
  obtain ⟨K, _, _, _⟩ : ∃ (K : Type) (_ : Field K) (_ : Algebra B K), IsFractionRing B K := ⟨FractionRing B, inferInstance, inferInstance, inferInstance⟩
  have inj := IsFractionRing.injective B K
  obtain ⟨e, ec, e1, e2⟩ : ∃ e : Tate.Loc F.G v.place →* Dec v, Continuous e ∧ (∀ g, e (toD v g) = g) ∧ ∀ g, toD v (e g) = g :=
    ⟨.mk' (fun g => ⟨⟨g, g.2.2⟩, g.2.1⟩) fun _ _ => rfl, (continuous_subtype_val.subtype_mk _).subtype_mk _, fun _ => rfl, fun _ => rfl⟩
  obtain ⟨χ, hχ⟩ : ∃ χ : Dec v →* Kˣ, ∀ g, χ g = algebraMap B K (α g) := ⟨(Units.map (algebraMap B K).toMonoidHom).comp α.toHomUnits, fun _ => rfl⟩
  let r := MatRep.ofChar (χ.comp e)
  have t : Tate.IsTate B r (r.tate B) := ⟨hp, .ofChar (((ca.algebraMap K).comp ec).congr fun _ => (hχ _).symm), rfl⟩
  obtain ⟨fd, d⟩ := t.finrank_contCocycles
  rw [Dual.pDeg, if_pos (show v.place ∈ pPlaces p from hv), Fintype.card_unit] at d
  let ev : contCocycles B r.lin ∅ →ₗ[K] Fin m → K := ⟨⟨fun h a => h.1 (toD v (g a)) (), fun _ _ => rfl⟩, fun _ _ => rfl⟩
  obtain ⟨h, h0, ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (LinearMap.ker_ne_bot_of_finrank_lt (f := ev) (by
    rw [d, Module.finrank_fin_fun]; change _ < _ + (1 + v.place.locDeg F.G) * 1; omega))
  replace h0 (a) : h.1 (toD v (g a)) () = 0 := congrFun h0 a
  have c : IsCont B fun g => h.1 (toD v g) () := (h.2.cont.apply ()).comp (toD v).continuous
  obtain ⟨N, fg, m, -⟩ := id c
  obtain ⟨a, a0, H⟩ := FractionalIdeal.isFractional_of_fg (S := nonZeroDivisors B) fg
  choose z hz using fun g => H _ (m g)
  refine ⟨z, ⟨.of_injective (Algebra.linearMap B K) inj ((c.const_smul a).congr fun g => (hz g).symm), fun g g' => inj ?_⟩, fun a => inj (by simp [hz, h0]), ?_⟩
  · simp [hz, h.2.mul, Matrix.mulVec, dotProduct, r, e1, hχ]
  · contrapose! ne
    ext g ⟨⟩
    simpa [ne, e2, nonZeroDivisors.ne_zero a0] using (hz (e g)).symm

variable (hp : (p : B) = 0) (hv : Wild v) (le : 4 ≤ v.place.locDeg F.G) [Fintype ι] {φ : Dec v} (g : Fin 3 → Dec v)
include hp hv le

theorem exists_three (χ : ι → Dec v →* B) (c : ∀ j, IsCont B (χ j)) (res : ∀ j, residue B (χ j φ) = 1) (ne : ∀ j, χ j φ ≠ 1) :
    ∃ g' : Fin 3 → Dec v, ∀ a, Abelianization.of (g' a) = .of (g a) ∧ ∀ j, ∃ z ∈ characterCocycles₅ (χ j), z (g' a) ∈ nonZeroDivisors B ∧ ∀ b ≠ a, z (g' b) = 0 := by
  have : CharP B p := (CharP.charP_iff_prime_eq_zero Fact.out).2 hp
  have inj (j) : Injective fun m => χ j φ ^ p ^ m := fun a b (e : _ ^ _ = _ ^ _) => Nat.pow_right_injective (Nat.Prime.two_le Fact.out) <|
    pow_injective_of_not_isUnit (q := χ j φ - 1) ((residue_eq_zero_iff _).1 (by simp [res])) (sub_ne_zero.2 (ne j))
      (show _ ^ p ^ a = _ ^ p ^ b by rw [sub_pow_char_pow, sub_pow_char_pow, e, one_pow, one_pow])
  have ex {m} (g : Fin m → Dec v) (l : m ≤ 4) (j) := exists_cocycle_vanishing_ne_zero (hp ▸ zero_mem _) hv (c j) g (l.trans le)
  choose z0 c0 k0 n0 using ex ![φ] (by omega)
  obtain ⟨g0, a0, n0⟩ := exists_move c0 inj (k0 · 0) n0 (g 0) .univ
  choose z1 c1 k1 n1 using ex ![φ, g0] (by omega)
  obtain ⟨g1, a1, n1⟩ := exists_move c1 inj (k1 · 0) n1 (g 1) .univ
  choose z2 c2 k2 n2 using ex ![φ, g0, g1] (by omega)
  obtain ⟨g2, a2, n2⟩ := exists_move c2 inj (k2 · 0) n2 (g 2) .univ
  simp [Fin.forall_fin_succ] at k1 k2 n0 n1 n2
  refine ⟨![g0, g1, g2], fun a => ⟨by fin_cases a; exacts [a0, a1, a2], fun j => gram _ _ _ (fun a => ⟨![z0 j, z1 j, z2 j] a, ?_⟩) a⟩⟩
  fin_cases a <;> simp [Fin.forall_fin_succ, c0, c1, c2, n0, n1, n2, k1, k2]

theorem exists_entries (dual : ∀ a, ∃ z ∈ homs p _, z (g a) = 1 ∧ ∀ b ≠ a, z (g b) = 0) (δ : ι → Dec v →* B) (c : ∀ i, IsCont B (δ i))
    (res : ∀ i g, residue B (δ i g) = 1) (inj : Injective (δ · φ)) : ∃ g' : Fin 3 → Dec v, ∀ a, Abelianization.of (g' a) = .of (g a) ∧
    ∀ i k, ∃ z : Dec v → B, IsCont B z ∧ (∀ g h, z (g * h) = δ i g * z h + z g * δ k h) ∧ (i = k → ∀ g : Dec v, g.1 ∈ Tors v → z g = 0) ∧
      z (g' a) ≠ 0 ∧ ∀ b ≠ a, z (g' b) = 0 := by
  classical
  have m : (p : B) ∈ maximalIdeal B := hp ▸ zero_mem _
  have : PComplete p B := .of_mem _ m
  have inv (i g) : δ i g⁻¹ * δ i g = 1 := by rw [← map_mul, inv_mul_cancel, map_one]
  obtain ⟨χ, hχ⟩ : ∃ χ : ι → ι → Dec v →* B, ∀ i k g, χ i k g = δ i g * δ k g⁻¹ :=
    ⟨fun i k => (Units.coeHom B).comp ((δ i).toHomUnits * (δ k).toHomUnits⁻¹), fun _ _ _ => rfl⟩
  obtain ⟨g', H⟩ := exists_three (φ := φ) hp hv le g (fun j : {j : ι × ι // j.1 ≠ j.2} => χ j.1.1 j.1.2)
    (fun j => ((c _).mul ((c _).comp continuous_inv)).congr fun _ => (hχ ..).symm) (fun j => by rw [hχ, map_mul, res, res, one_mul])
    fun j e => j.2 (inj (left_inv_eq_right_inv ((hχ ..).symm.trans e) (inv _ _)))
  refine ⟨g', fun a => ⟨(H a).1, fun i k => ?_⟩⟩
  obtain ⟨z, co, t, ne, o⟩ : ∃ z ∈ characterCocycles₅ (χ i k), (i = k → ∀ g : Dec v, g.1 ∈ Tors v → z g = 0) ∧ z (g' a) ≠ 0 ∧ ∀ b ≠ a, z (g' b) = 0 := by
    obtain rfl | ne := eq_or_ne i k
    · obtain ⟨z, h, one, o⟩ := dual a
      have e (b) : z (g' b) = z (g b) := ab_eq (toHom h).toMonoidHom (H b).1
      exact ⟨fun g => padicIntHom p B (z g), ⟨.padic m _ h.1, fun g _ => by simp only [hχ, mul_eq_one_comm.1 (inv i g), h.2, map_add, one_mul]⟩,
        fun _ g t => by simp [show z g = 0 from Pres.hom_tors (toHom h) t], by simp [e, one], fun b n => by simp [e, o b n]⟩
    · exact ((H a).2 ⟨(i, k), ne⟩).imp fun z h => ⟨h.1, (ne · |>.elim), nonZeroDivisors.ne_zero h.2.1, h.2.2⟩
  refine ⟨fun g => z g * δ k g, co.1.mul (c k), fun g h => ?_, fun e g m => by simp [t e g m],
    mul_ne_zero ne (right_ne_zero_of_mul_eq_one (inv _ _)), fun b n => by simp [o b n]⟩
  simp only [co.2, hχ, map_mul]; linear_combination δ i g * z h * δ k h * inv k g

end ArtinAllFields.EF.MC.ThinLocus
