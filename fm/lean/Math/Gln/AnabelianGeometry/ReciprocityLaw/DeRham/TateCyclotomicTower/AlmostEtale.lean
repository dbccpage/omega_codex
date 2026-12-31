import Gln.AnabelianGeometry.ReciprocityLaw.DeRham.TateCyclotomicTower.Cyclotomic
import Gln.AnabelianGeometry.ReciprocityLaw.DeRham.TateCyclotomicTower.Monogenic

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.DeRham.Tate
open Finset MulAction
open Polynomial hiding cyclotomic cyclotomic_one cyclotomic_ne_zero
open scoped Classical

variable {p : ℕ} [hp : Fact p.Prime] {H : Subgroup (LocalGroup p)} {G : OpenSubgroup (LocalGroup p)}
  {x y : PadicAlgCl p} {g : LocalGroup p}

@[simp] theorem norm_conj (g : LocalGroup p) (x : PadicAlgCl p) : ‖g x‖ = ‖x‖ :=
  (spectralNorm_eq_of_equiv g x).symm

def openStabilizer (x : PadicAlgCl p) : OpenSubgroup (LocalGroup p) :=
  ⟨stabilizer _ x, stabilizer_isOpen_of_isIntegral x⟩

theorem index_pos (G : OpenSubgroup (LocalGroup p)) : 0 < G.1.index :=
  Nat.pos_of_ne_zero G.1.index_ne_zero_of_finite

def conjugates (H : Subgroup (LocalGroup p)) (x : PadicAlgCl p) : Finset (PadicAlgCl p) :=
  ((Set.finite_of_ncard_pos ((index_pos (openStabilizer x)).trans_eq
    (index_stabilizer (LocalGroup p) x))).subset (orbit_subgroup_subset H x)).toFinset

theorem mem_conjugates : y ∈ conjugates H x ↔ ∃ g ∈ H, g x = y :=
  (Set.Finite.mem_toFinset _).trans ⟨fun ⟨g, h⟩ => ⟨g, g.2, h⟩, fun ⟨g, hg, h⟩ => ⟨⟨g, hg⟩, h⟩⟩

theorem self_mem_conjugates : x ∈ conjugates H x := mem_conjugates.2 ⟨1, one_mem _, rfl⟩

theorem card_conjugates : #(conjugates H x) = (stabilizer (LocalGroup p) x).relIndex H :=
  ((index_stabilizer H x).trans (Set.ncard_eq_toFinset_card _ _)).symm

theorem card_conjugates_le (hx : ∀ g ∈ G.1 ⊓ H, g x = x) : #(conjugates H x) ≤ G.1.index := by
  have : G.1.FiniteIndex := ⟨(index_pos G).ne'⟩
  rw [card_conjugates, ← G.1.relIndex_top_right]
  refine le_trans ?_ (Subgroup.relIndex_le_of_le_right (le_top (a := H)) (by simpa using this.1))
  exact Subgroup.index_antitone (H := G.1.subgroupOf H) fun g hg => hx g ⟨hg, g.2⟩

theorem conj_mem_conjugates (hg : g ∈ H) (hy : y ∈ conjugates H x) : g y ∈ conjugates H x := by
  obtain ⟨h, hh, rfl⟩ := mem_conjugates.1 hy
  exact mem_conjugates.2 ⟨g * h, mul_mem hg hh, rfl⟩

theorem image_conjugates (hg : g ∈ H) : (conjugates H x).image g = conjugates H x :=
  eq_of_subset_of_card_le (image_subset_iff.2 fun _ => conj_mem_conjugates hg)
    (card_image_of_injective _ g.injective).ge

theorem sum_conjugates {M : Type*} [AddCommMonoid M] (hg : g ∈ H) (f : PadicAlgCl p → M) :
    ∑ s ∈ conjugates H x, f (g s) = ∑ s ∈ conjugates H x, f s := by
  rw [← sum_image g.injective.injOn, image_conjugates hg]

theorem one_le_mul_norm_natCast {n : ℕ} (hn : 0 < n) : 1 ≤ n * ‖(n : ℚ_[p])‖ := by
  have := one_lt_prime p
  rw [Padic.norm_eq_zpow_neg_valuation (Nat.cast_ne_zero.2 hn.ne'), Padic.valuation_natCast, zpow_neg,
    zpow_natCast, le_mul_inv_iff₀ (by positivity), one_mul]
  exact_mod_cast Nat.le_of_dvd hn pow_padicValNat_dvd

theorem norm_meanTrace_le (hx : ∀ g ∈ G.1 ⊓ towerGroup p, g x = x) :
    ‖meanTrace p x‖ ≤ G.1.index * p * ‖x‖ := by
  set S := conjugates (towerGroup p) x
  have hS (s) (hs : s ∈ S) : meanTrace p s = meanTrace p x ∧ ‖s‖ ≤ ‖x‖ := by
    obtain ⟨g, -, rfl⟩ := mem_conjugates.1 hs
    exact ⟨meanTrace_conj g x, (norm_conj g x).le⟩
  have h := norm_meanTrace_le_of_tower (x := ∑ s ∈ S, s) fun g hg =>
    (map_sum g _ _).trans (sum_conjugates hg id)
  rw [map_sum, sum_eq_card_nsmul fun s hs => (hS s hs).1, nsmul_eq_mul, norm_mul] at h
  refine (le_mul_of_one_le_left (norm_nonneg _)
    (one_le_mul_norm_natCast (p := p) (n := #S) (card_pos.2 ⟨x, self_mem_conjugates⟩))).trans ?_
  grw [mul_assoc, mul_assoc, h]
  gcongr
  exacts [card_conjugates_le hx,
    IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (norm_nonneg _) fun s hs => (hS s hs).2]

def different (H : Subgroup (LocalGroup p)) (x s : PadicAlgCl p) : PadicAlgCl p :=
  ∏ t ∈ (conjugates H x).erase s, (s - t)

def euler (H : Subgroup (LocalGroup p)) (x s : PadicAlgCl p) : PadicAlgCl p :=
  s ^ (#(conjugates H x) - 1) / different H x s

theorem sum_euler (H : Subgroup (LocalGroup p)) (x : PadicAlgCl p) :
    ∑ s ∈ conjugates H x, euler H x s = 1 := by
  have := Lagrange.coeff_eq_sum (s := conjugates H x) (Set.injOn_id _)
    (P := X ^ (#(conjugates H x) - 1)) (by
      rw [degree_X_pow, Nat.cast_lt]
      exact Nat.sub_one_lt (card_ne_zero_of_mem self_mem_conjugates))
  simpa [euler, different] using this.symm

theorem conj_euler (hg : g ∈ H) (s : PadicAlgCl p) : g (euler H x s) = euler H x (g s) := by
  simp only [euler, different, map_div₀, map_pow, map_prod, map_sub]
  rw [← prod_image (f := (g s - ·)) g.injective.injOn, image_erase g.injective, image_conjugates hg]

theorem norm_euler_le (hx : ‖x‖ ≤ 1) : ‖euler H x x‖ ≤ ‖different H x x‖⁻¹ := by
  grw [euler, norm_div, norm_pow, hx, one_pow, one_div]

theorem norm_different_le (hx : ‖x‖ ≤ 1) (hfix : ∀ g ∈ G.1 ⊓ towerGroup p, g x = x) :
    ‖different G x x‖ ≤ ‖(#(conjugates G x) : ℚ_[p])‖ * (G.1.index * p) := by
  have h : ‖meanTrace p (∑ s ∈ conjugates G x, euler G x s)‖ = 1 := by
    rw [sum_euler, meanTrace_one, norm_one]
  rw [map_sum, sum_eq_card_nsmul (b := meanTrace p (euler G x x)) fun s hs => by
    obtain ⟨g, hg, rfl⟩ := mem_conjugates.1 hs
    rw [← conj_euler hg, meanTrace_conj], nsmul_eq_mul, norm_mul] at h
  have hpos : 0 < ‖different G x x‖ :=
    norm_pos_iff.2 (prod_ne_zero_iff.2 fun t ht => sub_ne_zero.2 (ne_of_mem_erase ht).symm)
  have hb := norm_meanTrace_le (G := G) (x := euler G x x) fun g hg => by
    rw [conj_euler (Subgroup.mem_inf.1 hg).1, hfix g hg]
  grw [← one_le_div hpos, ← h, hb, norm_euler_le hx, ← mul_assoc, div_eq_mul_inv]

theorem norm_conj_sub_le_prod (hx : ‖x‖ ≤ 1) (hy : y ∈ Algebra.adjoin ℤ_[p] {x})
    (S : Finset (PadicAlgCl p)) (hS : ∀ s ∈ S, ∃ h : LocalGroup p, h x = s ∧ h y = y)
    (g : LocalGroup p) : ‖g y - y‖ ≤ ∏ s ∈ S, ‖g x - s‖ := by
  let O := (NormedField.valuation (K := PadicAlgCl p)).integer
  let c (h : LocalGroup p) : O := ⟨h x, (norm_conj h x).trans_le hx⟩
  obtain ⟨P, hP⟩ : ∃ P : O[X], ∀ h, (P.eval (c h)).1 = h y := by
    clear hS
    induction hy using Algebra.adjoin_induction with
    | mem y hy => exact ⟨X, fun h => by rw [eval_X, Set.mem_singleton_iff.1 hy]⟩
    | algebraMap a =>
      exact ⟨C ⟨algebraMap ℚ_[p] _ a, (norm_algebraMap' (PadicAlgCl p) a.1).trans_le a.2⟩,
        fun h => (congrArg Subtype.val eval_C).trans (h.commutes a.1).symm⟩
    | add _ _ _ _ hP hQ => exact hP.elim fun P hP => hQ.elim fun Q hQ => ⟨P + Q, by simp [hP, hQ]⟩
    | mul _ _ _ _ hP hQ => exact hP.elim fun P hP => hQ.elim fun Q hQ => ⟨P * Q, by simp [hP, hQ]⟩
  suffices ∀ Q : O[X], (∀ s ∈ S, ∃ a : O, a.1 = s ∧ Q.IsRoot a) →
      ‖(Q.eval (c g)).1‖ ≤ ∏ s ∈ S, ‖g x - s‖ by
    simpa [hP] using this (P - C (P.eval (c 1))) fun s hs => (hS s hs).elim fun h hh =>
      ⟨c h, hh.1, Subtype.ext (by simp [hP, hh.2])⟩
  clear hS
  induction S using Finset.induction_on with
  | empty => exact fun Q _ => (Q.eval (c g)).2
  | insert s S hs ih =>
    intro Q hQ
    obtain ⟨a, rfl, ha⟩ := hQ s (mem_insert_self _ _)
    obtain ⟨R, rfl⟩ := dvd_iff_isRoot.2 ha
    rw [prod_insert hs, eval_mul, eval_sub, eval_X, eval_C, Subring.coe_mul, norm_mul]
    refine mul_le_mul_of_nonneg_left (ih R fun t ht => ?_) (norm_nonneg _)
    obtain ⟨b, rfl, hb⟩ := hQ t (mem_insert_of_mem ht)
    exact ⟨b, rfl, (root_mul.1 hb).resolve_left fun h => hs (root_X_sub_C.1 h ▸ ht)⟩

theorem norm_card_conjugates_le {n : ℕ} {ζ : PadicAlgCl p} (hζ : IsPrimitiveRoot ζ (p ^ (n + 1)))
    (hx : ∀ g : LocalGroup p, g x = x → g ∈ G ⊓ openStabilizer ζ) :
    ‖(#(conjugates G x) : ℚ_[p])‖ ≤ G.1.index * (p : ℝ)⁻¹ ^ n := by
  have hconj : conjugates ⊤ ζ = primitiveRoots (p ^ (n + 1)) (PadicAlgCl p) := by
    ext ξ
    rw [mem_conjugates, mem_primitiveRoots (NeZero.pos _)]
    exact ⟨fun ⟨g, _, h⟩ => h ▸ hζ.map_of_injective g.injective,
      fun h => (exists_apply_eq hζ h).imp fun _ h => ⟨trivial, h⟩⟩
  obtain ⟨k, hk⟩ : p ^ n ∣ #(conjugates G x) * G.1.index := by
    rw [card_conjugates, Subgroup.relIndex_mul_index fun g hg => (hx g hg).1]
    refine dvd_trans ?_ (Subgroup.index_dvd_of_le (K := stabilizer _ ζ) fun g hg => (hx g hg).2)
    rw [← Subgroup.relIndex_top_right, ← card_conjugates, hconj, hζ.card_primitiveRoots,
      Nat.totient_prime_pow_succ hp.out]
    exact dvd_mul_right _ _
  refine (le_mul_of_one_le_right (norm_nonneg _) (one_le_mul_norm_natCast (p := p) (index_pos G))).trans ?_
  rw [mul_left_comm, ← norm_mul, ← Nat.cast_mul, hk, Nat.cast_mul, Nat.cast_pow, norm_mul, norm_pow,
    Padic.norm_p]
  grw [IsUltrametricDist.norm_natCast_le_one, mul_one]

theorem exists_far_conjugates (G : OpenSubgroup (LocalGroup p)) {k : ℕ} (hk : k ≠ 0) :
    ∃ x : PadicAlgCl p, ‖x‖ ≤ 1 ∧ (∀ g ∈ G.1 ⊓ towerGroup p, g x = x) ∧
      ∀ g ∉ G, (p : ℝ)⁻¹ ≤ ‖g x - x‖ ^ k := by
  have hp1 := one_lt_prime p
  have hG := index_pos G
  obtain ⟨y, hy, hyG, -⟩ := exists_generator G
  obtain ⟨η, hη, hηy⟩ := ((conjugates ⊤ y).erase y).finite_toSet.isCompact.exists_forall_le'
    (f := fun s => ‖s - y‖) (by fun_prop) fun s hs => norm_sub_pos_iff.2 (ne_of_mem_erase hs)
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (x := η ^ k / (G.1.index * p) / G.1.index) (by positivity)
    (inv_lt_one_of_one_lt₀ hp1)
  rw [lt_div_iff₀' (by positivity), lt_div_iff₀ (by positivity)] at hn
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot (PadicAlgCl p) (p ^ (n + 1))
  obtain ⟨x, hx, hxG, hgen⟩ := exists_generator (G ⊓ openStabilizer ζ)
  have hfix (g) (hg : g ∈ G.1 ⊓ towerGroup p) : g x = x :=
    (hxG g).2 ⟨hg.1, (apply_eq_self_iff hζ g).2 (by simp [show cyclotomic g = 1 from hg.2])⟩
  have hle (g : LocalGroup p) : ‖g x - x‖ ≤ 1 := norm_sub_le_of_le (by simpa) hx
  refine ⟨x, hx, hfix, fun g hg => not_lt.1 fun hlt => hn.not_ge ?_⟩
  have herbrand := norm_conj_sub_le_prod hx (hgen y hy fun h hh => (hyG h).2 hh.1) (conjugates G x)
    (fun s hs => (mem_conjugates.1 hs).imp fun h hh => ⟨hh.2, (hyG h).2 hh.1⟩) g
  have hηg : η ≤ ‖g y - y‖ := hηy _ (mem_erase.2 ⟨mt (hyG g).1 hg, mem_conjugates.2 ⟨g, trivial, rfl⟩⟩)
  grw [← norm_card_conjugates_le hζ fun g => (hxG g).1, ← norm_different_le hx hfix, hηg, herbrand,
    ← mul_prod_erase _ _ self_mem_conjugates, hle g, one_mul, ← prod_pow, different, norm_prod]
  gcongr with s hs
  obtain ⟨h, hh, rfl⟩ := mem_conjugates.1 (mem_of_mem_erase hs)
  rw [← sub_sub_sub_cancel_right (g x) (h x) x, norm_sub_rev x]
  rcases le_total ‖g x - x‖ ‖h x - x‖ with hc | hc
  · grw [norm_sub_le_of_le hc le_rfl]
    exact pow_le_of_le_one (norm_nonneg _) (hle h) hk
  · grw [norm_sub_le_of_le le_rfl hc, hlt, le_norm_sub_rootOfUnity hζ.1
      (hζ.map_of_injective h.injective).1 fun e => ne_of_mem_erase hs ((hxG h).2 ⟨hh, e⟩)]
    simpa using norm_conj_sub_le_prod hx (hgen ζ (norm_rootOfUnity hζ.1).le fun _ e => e.2) {x}
      (fun s hs => ⟨1, (mem_singleton.1 hs).symm, rfl⟩) h

theorem exists_norm_euler_le (hH : H ≤ towerGroup p) (G : OpenSubgroup (LocalGroup p)) :
    ∃ x : PadicAlgCl p, (∀ g : LocalGroup p, g x = x → g ∈ G) ∧ ‖euler H x x‖ ≤ p := by
  have hp1 := one_lt_prime p
  have hG := (index_pos G).ne'
  obtain ⟨x, hx, hfix, hfar⟩ := exists_far_conjugates G hG
  refine ⟨x, fun g h => by_contra fun hg => (hfar g hg).not_gt ?_, (norm_euler_le hx).trans
    (inv_le_of_inv_le₀ (by positivity) (le_of_pow_le_pow_left₀ hG (norm_nonneg _) ?_))⟩
  · rw [h, sub_self, norm_zero, zero_pow hG]
    positivity
  refine (pow_le_pow_of_le_one (by positivity) (inv_le_one_of_one_le₀ hp1.le) ((card_erase_le (a := x)).trans
    (card_conjugates_le (H := H) fun g hg => hfix g ⟨hg.1, hH hg.2⟩))).trans ?_
  rw [← prod_const, different, norm_prod, ← prod_pow]
  gcongr with s hs
  obtain ⟨g, hg, rfl⟩ := mem_conjugates.1 (mem_of_mem_erase hs)
  rw [norm_sub_rev]
  exact hfar g fun h => ne_of_mem_erase hs (hfix g ⟨h, hH hg⟩)

end MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.DeRham.Tate
