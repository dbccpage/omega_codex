import Gln.Functoriality.SmallRank.ClassFieldTheory.ArtinMap.LocalNorm
import Gln.Functoriality.SmallRank.ClassFieldTheory.ArtinMap.Completions
section
open scoped NumberField Pointwise Classical Topology
open CharactersWithLocalConditions AutomorphyLiftingStatement IsDedekindDomain NumberField WithZero Filter
noncomputable section
namespace WeilDeligneTheory.L
open F
variable {x y z : Pt} {φ : x.Kˣ →* Ab x.D} {ψ : y.Kˣ →* Ab y.D}
lemma D_le (h : x.IsLocalExtension y) : y.D ≤ x.D := (ab_D h).le.trans inf_le_left
lemma ab_incl (h : x.IsLocalExtension y) {a b : y.D} (e : toAb a = toAb b) {a' b' : x.D} (ea : (a' : G) = a)
    (eb : (b' : G) = b) : toAb a' = toAb b' := by
  rw [← inv_mul_eq_one, ← toAb_inv, ← toAb_mul]
  by_contra hn
  obtain ⟨z, hz, m⟩ := exists_abelian_not_mem_of_toAb_ne_one₂ hn
  rw [Subgroup.coe_mul, Subgroup.coe_inv, ea, eb] at m
  exact m (mem_of_toAb (N := z.k) ((inf_le_inf_right _ (D_le h)).trans (ab_D hz.1).ge)
    (fun a ha b hb => hz.2 a (D_le h ha) b (D_le h hb)) e)
lemma lift (h : x.IsLocalExtension y) (a : y.D) : ∃ a' : x.D, (a' : G) = a := ⟨⟨a, D_le h a.2⟩, rfl⟩
lemma mem_decomposition_of_localNorm (hφ : IsPhiL x φ) (hψ : IsPhiL y ψ) (h : x.IsLocalExtension y) {a : x.Kˣ} {b : y.Kˣ}
    (e : (a : x.K) = x.nm y b) {σ : y.D} {τ : x.D} (hσ : ψ b = toAb σ) (hτ : φ a = toAb τ)
    (hz : x.Ab z) (m : (σ : G) ∈ z.D) : (τ : G) ∈ z.D := by
  let t := ptP (y.k ⊔ z.k) inferInstance y.P y.max
  have l1 : y.IsLocalExtension t := ⟨le_sup_left, rfl⟩
  have l2 : z.IsLocalExtension t := ⟨le_sup_right, hz.1.2.symm.trans h.2⟩
  have key : ∀ g ∈ y.D, g ∈ z.D → g ∈ t.D := fun g a b => ⟨a.1, mem_Gal_sup.2 ⟨a.2, b.2⟩⟩
  obtain ⟨c, hc⟩ := ((hψ.2 t ⟨l1, fun a ha b hb => key _ ((ab_self y).2 a ha b hb)
    (hz.2 a (D_le h ha) b (D_le h hb))⟩).1 b σ hσ).1 (key _ σ.2 m)
  obtain ⟨n, hn⟩ := exists_localNorm_hom l2
  exact ((hφ.2 z hz).1 a τ hτ).2 ⟨n c, by rw [e, hc, hn, localNorm_trans₂ h l1, localNorm_trans₂ hz.1 l2]⟩
lemma ab_conj (hz : x.Ab z) {g n : G} (hg : g ∈ x.D) (hn : n ∈ z.D) : g * n * g⁻¹ ∈ z.D := by
  simpa using mul_mem (hz.2 g hg n (D_le hz.1 hn)) hn
lemma exists_zpow_inv_mul_mem_decomposition₂ {σ τ : x.D} (H : ∀ z, x.Ab z → (σ : G) ∈ z.D → (τ : G) ∈ z.D) (hz : x.Ab z) :
    ∃ a : ℤ, ((σ : G) ^ a)⁻¹ * τ ∈ z.D := by
  have : (z.D.subgroupOf x.D).Normal := ⟨fun n hn g => ab_conj hz g.2 hn⟩
  have l : z.D ≤ (Subgroup.zpowers σ ⊔ z.D.subgroupOf x.D).map x.D.subtype := fun g hg =>
    ⟨⟨g, D_le hz.1 hg⟩, Subgroup.mem_sup_right hg, rfl⟩
  obtain ⟨t, ht, e⟩ := exists_pt x (Subgroup.map_subtype_le _) ((ab_D hz.1).ge.trans l)
  obtain ⟨g, hg, e'⟩ := e.le (H t ⟨ht, fun a ha b hb => e.ge (l (hz.2 a ha b hb))⟩
    (e.ge ⟨σ, Subgroup.mem_sup_left (Subgroup.mem_zpowers σ), rfl⟩))
  obtain rfl : g = τ := Subtype.ext e'
  obtain ⟨_, ⟨a, rfl⟩, n, hn, rfl⟩ := Subgroup.mem_sup_of_normal_right.1 hg
  exact ⟨a, by simpa [Subgroup.mem_subgroupOf] using hn⟩
lemma toAb_eq_of_isDeg (hφ : IsPhiL x φ) {σ τ : x.D} (H : ∀ z, x.Ab z → (σ : G) ∈ z.D → (τ : G) ∈ z.D) {f : ℕ}
    (f0 : 0 < f) (dσ : IsDeg x.k x.P σ f) (dτ : IsDeg x.k x.P τ f) : toAb σ = toAb τ := by
  rw [← inv_mul_eq_one, ← toAb_inv, ← toAb_mul]
  by_contra hn
  obtain ⟨y, hy, m⟩ := exists_abelian_not_mem_of_toAb_ne_one₂ hn
  have := finiteIndex_gal_of_finiteDimensional y.k
  obtain ⟨N, hN, -, hFN⟩ := (Gal y.k).exists_pow_mem_of_index_ne_zero Subgroup.FiniteIndex.index_ne_zero σ
  obtain ⟨z, hz, h1, h2⟩ := exists_unr x (Nat.mul_pos f0 hN).ne'
  obtain ⟨t, ht, l1, l2⟩ := ab_sup hy ⟨hz, fun a ha b hb => h1 (by
    simpa using inv_mul_mem_localInertiaGroup_of_toAb_eq hφ (toAb_one.trans (toAb_comm ⟨a, ha⟩ ⟨b, hb⟩).symm))⟩
  obtain ⟨a, ha⟩ := exists_zpow_inv_mul_mem_decomposition₂ H ht
  have wσ := mem_weilGroup_iff_exists_isDeg.2 ⟨_, dσ⟩
  have d := (isDeg_deg (zpow_mem wσ a)).inv.mul dτ
  obtain ⟨k, hk⟩ := h2 _ (mem_weilGroup_iff_exists_isDeg.2 ⟨_, d⟩) (l2 ha)
  rw [d.deg_eq, deg_zpow wσ, dσ.deg_eq] at hk
  have e : a = 1 + N * -k := mul_left_cancel₀ (Nat.cast_ne_zero.2 f0.ne' : (f : ℤ) ≠ 0) (by
    push_cast at hk; linear_combination -hk)
  have a1 : ((σ : G) ^ (N : ℤ)) ^ (-k) ∈ y.D := by
    rw [ab_D hy.1]
    exact zpow_mem (Subgroup.mem_inf.2 ⟨zpow_mem σ.2 _, by simpa using hFN⟩) _
  have := mul_mem a1 (l1 ha)
  rw [e, zpow_add, zpow_mul] at this
  exact m (by simpa [← mul_assoc] using this)
lemma unif (hφ : IsPhiL x φ) (hψ : IsPhiL y ψ) (h : x.IsLocalExtension y) {a : x.Kˣ} {b : y.Kˣ}
    (e : (a : x.K) = x.nm y b) (hb : od b = 1) {σ : y.D} (hσ : ψ b = toAb σ) {σ' : x.D}
    (es : (σ' : G) = σ) : φ a = toAb σ' := by
  obtain ⟨τ, hτ⟩ := toAb_surj (φ a)
  obtain ⟨f, f0, hf⟩ := exists_residueCard_eq_pow₃ h.1 x.P
  have d1 := phi_deg hφ hτ
  rw [ord_localNorm h f0 hf e, hb, mul_one] at d1
  have d2 := phi_deg hψ hσ
  rw [hb] at d2
  have d3 : IsDeg y.k x.P σ 1 := by rw [h.2]; exact d2
  have d4 := isDeg_sub h.1 hf d3
  rw [mul_one, ← es] at d4
  refine hτ.trans (toAb_eq_of_isDeg hφ (fun z hz m => ?_) f0 d4 d1).symm
  rw [es] at m
  exact mem_decomposition_of_localNorm hφ hψ h e hσ hτ hz m
end WeilDeligneTheory.L
namespace WeilDeligneTheory
open F L
theorem locNorm' (h1 : LocRec) : LocNorm := fun x y h b a g g' eg e hb => by
  have hφ := phi_spec h1 x
  have hψ := phi_spec h1 y
  obtain ⟨n, hn⟩ := exists_localNorm_hom h
  obtain rfl : a = n b := Units.ext (e.trans (hn b).symm)
  obtain ⟨π, hπ⟩ := ex_pi y.v
  obtain ⟨F, hF⟩ := toAb_surj (localArtinMap₂ y π)
  obtain ⟨F', hF'⟩ := toAb_surj (localArtinMap₂ y (b * π ^ (1 - od b)))
  have h3 : toAb (F' * F ^ (od b - 1)) = toAb g := by
    rw [toAb_mul, toAb_zpow, ← hF, ← hF', ← hb, ← map_zpow, ← map_mul, mul_assoc, ← zpow_add]; simp
  obtain ⟨E, eE⟩ := lift h F
  obtain ⟨E', eE'⟩ := lift h F'
  have h4 := ab_incl h h3 (a' := E' * E ^ (od b - 1))
    (by simp only [Subgroup.coe_mul, Subgroup.coe_zpow, eE, eE']) eg
  rw [← h4, toAb_mul, toAb_zpow, ← unif hφ hψ h (hn π) hπ hF eE,
    ← unif hφ hψ h (hn _) (by rw [completion_ord_mul, completion_ord_zpow, hπ]; ring) hF' eE', ← map_zpow, ← map_mul, ← map_zpow,
    ← map_mul, mul_assoc, ← zpow_add]
  simp
end WeilDeligneTheory
end
end
section
namespace WeilDeligneTheory
theorem locNorm (h1 : LocRec) (_h2 : LocEx) : LocNorm := locNorm' h1
theorem classFieldTheory_of_rec_of_existence (lr : LocRec) (le : LocEx) (gr : GlobRec) (ge : GlobEx) : CFT :=
  ⟨lr, le, locNorm' lr, gr, ge⟩
end WeilDeligneTheory
end
