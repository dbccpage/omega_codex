import Gln.AbelianVarieties.MumfordTate.TateForms.Families.TorsionTower.All

open Complex Matrix
noncomputable section
namespace MumfordTateTateForms.LG
open Raw
variable {K₀ : IntermediateField ℚ ℂ} {n g l : ℕ} {Φ : Raw K₀ n g} {K : IntermediateField ℚ ℂ} (h : Std Φ K l) (ν : ℕ)
include h

theorem odd_level_pow : Odd (l ^ ν) := h.fam.b_dvd.1.pow
theorem level_pow_ne_zero : l ^ ν ≠ 0 := (odd_level_pow h ν).pos.ne'
omit h in
theorem TowerCoefficients.All.mono {ι A : Type} {c : TowerCoefficients ι g A} {P Q : A → Prop} (hc : c.All P) (k : ∀ x, P x → Q x) : c.All Q :=
  ⟨fun _ => k _ (hc.1 _), fun _ => k _ (hc.2.1 _), fun _ _ => k _ (hc.2.2.1 _ _), fun _ _ _ => k _ (hc.2.2.2.1 _ _ _),
    fun _ _ _ _ => k _ (hc.2.2.2.2.1 _ _ _ _), fun _ _ _ _ => k _ (hc.2.2.2.2.2 _ _ _ _)⟩
theorem thetaJet_unimodular_levelRing : Uni (LevelRing Φ K (l ^ ν)) (dz Φ (l ^ ν)) := by
  obtain ⟨c, hc, hr⟩ := exists_thetaJet_relations h
  refine (hr _ (level_pow_ne_zero h ν)).uni (thetaJet_periodic h.fam (level_pow_ne_zero h ν)) (odd_level_pow h ν) _ (hc.mono fun _ k => regularRing_le_levelRing Φ K _ k) (rootOfUnity_mem_levelRing Φ K _)
    (thetaJet_zero_mem_levelRing Φ K _) fun m e he => funext fun τ => ?_
  obtain ⟨i, hi⟩ := exists_thetaJet_zero_ne_zero (N := l ^ ν) h.fam m τ
  exact (mul_eq_zero.1 (congrFun (he i) τ)).resolve_right hi
theorem thetaJet_mem_levelRing (m i α) : dz Φ (l ^ ν) m i α ∈ LevelRing Φ K (l ^ ν) := by
  obtain ⟨c, hc, hr⟩ := exists_thetaJet_relations h
  obtain ⟨u, hu, e⟩ := inv_reg (K := K) h.fam ν
  exact (hr _ (level_pow_ne_zero h ν)).mem _ (hc.mono fun _ k => regularRing_le_levelRing Φ K _ k) (thetaJet_zero_mem_levelRing Φ K _) (thetaJet_unimodular_levelRing h ν) ⟨u, regularRing_le_levelRing Φ K _ hu, e⟩ m i α
theorem isIntegral_of_mem_levelRing : ∀ f ∈ LevelRing Φ K (l ^ ν), IsIntegral (RegK Φ K) f := by
  obtain ⟨c, hc, hr⟩ := exists_thetaJet_relations h
  have hp := thetaJet_periodic h.fam (level_pow_ne_zero h ν)
  have : LevelRing Φ K (l ^ ν) ≤ (integralClosure (RegK Φ K) (BaseFunction Φ)).toSubring := by
    refine Subring.closure_le.2 ?_
    rintro f (hf | rfl | ⟨m, i, rfl⟩)
    · exact isIntegral_algebraMap (x := (⟨f, hf⟩ : RegK Φ K))
    · exact IsIntegral.of_pow (Nat.pos_of_ne_zero (level_pow_ne_zero h ν)) (hp.1 ▸ isIntegral_one)
    · exact (hr _ (level_pow_ne_zero h ν)).integral hp (level_pow_ne_zero h ν) _ hc m i
  exact fun f hf => this hf
def zs : Tab (g + g) Φ.ι g (LevelRing Φ K (l ^ ν)) := fun m i α => ⟨_, thetaJet_mem_levelRing h ν m i α⟩
theorem exists_levelThetaJet_relations : ∃ c : TowerCoefficients Φ.ι g (LevelRing Φ K (l ^ ν)), c.All (·.1 ∈ RegK Φ K) ∧ Rel c (l ^ ν) (zs h ν) := by
  obtain ⟨c, hc, hr⟩ := exists_thetaJet_relations h
  obtain ⟨c', rfl⟩ := c.lift _ (hc.mono fun _ k => regularRing_le_levelRing Φ K (l ^ ν) k)
  exact ⟨c', hc, Rel.of_inj (Subring.subtype _) Subtype.val_injective (hr _ (level_pow_ne_zero h ν))⟩
theorem levelTable_condition_top : Uni ⊤ (zs h ν) := fun m => by
  obtain ⟨r, hr, e⟩ := thetaJet_unimodular_levelRing h ν m
  exact ⟨fun i => ⟨r i, hr i⟩, fun _ => trivial, Subtype.ext (by simpa [zs] using e)⟩
theorem apt_top_primePow_level : Apt ⊤ l (l ^ ν) (zs h ν) := fun u a b => by
  obtain ⟨r, hr, e⟩ := apt_fibreDerivative_primePow_level h ν u a b
  exact ⟨fun i => ⟨r i, hr i⟩, fun _ => trivial, Subtype.ext (by simpa [zs] using e)⟩
theorem exists_inv_two_mul_level_levelRing : ∃ u : LevelRing Φ K (l ^ ν), u * ((2 * l ^ ν : ℕ) : LevelRing Φ K (l ^ ν)) = 1 := by
  obtain ⟨u, hu, e⟩ := inv_reg (K := K) h.fam ν
  exact ⟨⟨u, regularRing_le_levelRing Φ K _ hu⟩, Subtype.ext e⟩
theorem isUnit_level_levelRing : IsUnit ((l ^ ν : ℕ) : LevelRing Φ K (l ^ ν)) := by
  obtain ⟨u, e⟩ := exists_inv_two_mul_level_levelRing h ν
  rw [Nat.cast_mul, ← mul_assoc] at e
  exact IsUnit.of_mul_eq_one_right _ e
omit h in
def levelRootOfUnity₂ (Φ : Raw K₀ n g) (K) (N : ℕ) : LevelRing Φ K N := ⟨_, rootOfUnity_mem_levelRing Φ K N⟩
theorem levelThetaJet_periodic : Per (l ^ ν) (levelRootOfUnity₂ Φ K _) (zs h ν) := by
  have hp := thetaJet_periodic h.fam (level_pow_ne_zero h ν)
  exact ⟨Subtype.ext hp.1, fun m m' e => (hp.2 m m' e).imp fun _ k i α => Subtype.ext (k i α)⟩
theorem isPrimitiveRoot_levelRootOfUnity : IsPrimitiveRoot (levelRootOfUnity₂ Φ K (l ^ ν)) (l ^ ν) :=
  IsPrimitiveRoot.of_map_of_injective (f := (LevelRing Φ K (l ^ ν)).subtype) (root_isPrimitiveRoot h.fam (level_pow_ne_zero h ν)) Subtype.val_injective
theorem levelThetaJet_symplectic_similitude_law (s : LevelRing Φ K (l ^ ν) ≃+* LevelRing Φ K (l ^ ν)) (hs : Over Φ K s) :
    ∃ (U : Mx g ℤ) (e : ℕ), (∀ m i α, s (zs h ν m i α) = zs h ν (U *ᵥ m) i α) ∧ s (levelRootOfUnity₂ Φ K _) = levelRootOfUnity₂ Φ K _ ^ e ∧
      (U.map (↑) : Mx g (ZMod (l ^ ν)))ᵀ * Φ.E.map (↑) * U.map (↑) = (e : ZMod (l ^ ν)) • Φ.E.map (↑) := by
  obtain ⟨U, e, h1, h2, h3⟩ := levelRing_aut_symplectic_similitude_law h (level_pow_ne_zero h ν) s hs
  obtain ⟨c, hc, hr⟩ := exists_levelThetaJet_relations h ν
  have k := hr.map s.toRingHom
  rw [TowerCoefficients.map_fix (φ := s.toRingHom) (hc.mono fun x k => hs x k)] at k
  have := (hr.comp U).unique k (fun m i => Subtype.ext (h1 m i).symm) (fun m => levelTable_condition_top h ν _) (exists_inv_two_mul_level_levelRing h ν)
  exact ⟨U, e, fun m i α => (congrFun (congrFun (congrFun this m) i) α).symm, Subtype.ext h2, h3⟩
theorem exists_map_levelThetaJet_ne_zero {F : Type} [Field F] (φ : LevelRing Φ K (l ^ ν) →+* F) (m) : ∃ i, φ (zs h ν m i 0) ≠ 0 := by
  obtain ⟨r, -, e⟩ := levelTable_condition_top h ν m
  by_contra k
  push Not at k
  have := congrArg φ e
  simp [map_sum, k] at this
theorem congr_of_map_levelThetaJet_proportional {F : Type} [Field F] (φ : LevelRing Φ K (l ^ ν) →+* F) {m m' a} (e : ∀ i, φ (zs h ν m i 0) = a * φ (zs h ν m' i 0)) (s) :
    (m s : ZMod (l ^ ν)) = m' s := by
  obtain ⟨c, -, hr⟩ := exists_levelThetaJet_relations h ν
  exact hr.sep (levelTable_condition_top h ν) (apt_top_primePow_level h ν) φ e s
omit h in
theorem levelRing_induction {N : ℕ} {P : LevelRing Φ K N → Prop} (h0 : ∀ f, f.1 ∈ RegK Φ K → P f) (h1 : P (levelRootOfUnity₂ Φ K N)) (h2 : ∀ m i, P ⟨_, thetaJet_zero_mem_levelRing Φ K N m i⟩)
    (ha : ∀ a b, P a → P b → P (a + b)) (hm : ∀ a b, P a → P b → P (a * b)) (f) : P f := by
  obtain ⟨f, hf⟩ := f
  induction hf using Subring.closure_induction with
  | mem x hx =>
    rcases hx with hx | rfl | ⟨m, i, rfl⟩
    exacts [h0 _ hx, h1, h2 m i]
  | zero => exact h0 _ (zero_mem _)
  | one => exact h0 _ (one_mem _)
  | add x y hx hy a b => exact ha _ _ a b
  | neg x hx a =>
    have := hm _ _ (h0 (-1) (neg_mem (one_mem _))) a
    rwa [neg_one_mul] at this
  | mul x y hx hy a b => exact hm _ _ a b
omit h in
theorem levelRing_aut_eq_one_of_fixes_generators {N : ℕ} (s : LevelRing Φ K N ≃+* LevelRing Φ K N) (hs : Over Φ K s) (h1 : s (levelRootOfUnity₂ Φ K N) = levelRootOfUnity₂ Φ K N)
    (h2 : ∀ m i, s ⟨_, thetaJet_zero_mem_levelRing Φ K N m i⟩ = ⟨_, thetaJet_zero_mem_levelRing Φ K N m i⟩) : s = 1 :=
  RingEquiv.ext (levelRing_induction (P := fun f => s f = f) hs h1 h2 (fun a b x y => by rw [map_add, x, y]) fun a b x y => by rw [map_mul, x, y])
theorem baseDeriv_rootOfUnity_pow (k : Fin n) (N e : ℕ) : dy Φ (Finsupp.single k 1) (ze Φ N ^ e) = 0 := by
  have := coordDeriv_const_of_ne_zero h.fam (β := Finsupp.single k 1) (by simp) (ee (1 / N) ^ e)
  rwa [map_pow] at this
theorem exists_levelRing_baseDeriv_single_equivariant (k : Fin n) (f : LevelRing Φ K (l ^ ν)) : ∃ f' : LevelRing Φ K (l ^ ν), f'.1 = dy Φ (Finsupp.single k 1) f.1 ∧
    ∀ s : LevelRing Φ K (l ^ ν) ≃+* LevelRing Φ K (l ^ ν), Over Φ K s → (s f').1 = dy Φ (Finsupp.single k 1) (s f).1 := by
  have an : ∀ f : LevelRing Φ K (l ^ ν), f.1 ∈ AnalyticFunctionRing h.fam := fun f => levelRing_le_analyticFunctionRing h.fam f.2
  induction f using levelRing_induction with
  | h0 f hf => exact ⟨⟨_, regularRing_le_levelRing Φ K _ (coordDeriv_mem_regular h _ hf)⟩, rfl, fun s hs => by rw [hs f hf, hs _ (coordDeriv_mem_regular h _ hf)]⟩
  | h1 =>
    refine ⟨0, by simpa [levelRootOfUnity₂] using (baseDeriv_rootOfUnity_pow h k (l ^ ν) 1).symm, fun s hs => ?_⟩
    obtain ⟨U, e, -, h2, -⟩ := levelThetaJet_symplectic_similitude_law h ν s hs
    rw [h2, map_zero]
    exact (baseDeriv_rootOfUnity_pow h k _ e).symm
  | h2 m i =>
    obtain ⟨c₀, c₁, c₂, c₃, a₀, a₁, -, -, H⟩ := exists_thetaJet_heat_equation h
    have H' : ∀ m, dy Φ (Finsupp.single k 1) (zs h ν m i 0).1 = ((⟨_, regularRing_le_levelRing Φ K _ (a₀ k i)⟩ : LevelRing Φ K (l ^ ν)) * zs h ν m i 0 +
        ∑ t, ⟨_, regularRing_le_levelRing Φ K _ (a₁ k i t)⟩ * zs h ν m i (0 + Finsupp.single t.1 1 + Finsupp.single t.2 1)).1 := fun m => by
      simpa [zs, sh] using H (l ^ ν) k m i 0
    refine ⟨_, (H' m).symm, fun s hs => ?_⟩
    obtain ⟨U, e, h1, -, -⟩ := levelThetaJet_symplectic_similitude_law h ν s hs
    have b₀ := hs ⟨_, regularRing_le_levelRing Φ K _ (a₀ k i)⟩ (a₀ k i)
    have b₁ := fun t => hs ⟨_, regularRing_le_levelRing Φ K _ (a₁ k i t)⟩ (a₁ k i t)
    change _ = dy Φ _ (s (zs h ν m i 0)).1
    rw [h1, H', map_add, map_mul, map_sum]
    simp only [map_mul, h1, b₀, b₁]
  | ha a b x y =>
    obtain ⟨a', x, x'⟩ := x
    obtain ⟨b', y, y'⟩ := y
    refine ⟨a' + b', ?_, fun s hs => ?_⟩
    · rw [Subring.coe_add, Subring.coe_add, coordDeriv_add h.fam _ (an a) (an b), x, y]
    · rw [map_add, map_add, Subring.coe_add, Subring.coe_add, coordDeriv_add h.fam _ (an _) (an _), x' s hs, y' s hs]
  | hm a b x y =>
    obtain ⟨a', x, x'⟩ := x
    obtain ⟨b', y, y'⟩ := y
    refine ⟨a' * b + a * b', ?_, fun s hs => ?_⟩
    · simp only [Subring.coe_add, Subring.coe_mul, coordDeriv_single_mul h.fam _ (an a) (an b), x, y]
    · simp only [map_add, map_mul, Subring.coe_add, Subring.coe_mul, coordDeriv_single_mul h.fam _ (an _) (an _), x' s hs, y' s hs]
theorem exists_levelRing_baseDeriv_equivariant (β : Fin n →₀ ℕ) (f : LevelRing Φ K (l ^ ν)) : ∃ f' : LevelRing Φ K (l ^ ν), f'.1 = dy Φ β f.1 ∧
    ∀ s : LevelRing Φ K (l ^ ν) ≃+* LevelRing Φ K (l ^ ν), Over Φ K s → (s f').1 = dy Φ β (s f).1 := by
  have an : ∀ f : LevelRing Φ K (l ^ ν), f.1 ∈ AnalyticFunctionRing h.fam := fun f => levelRing_le_analyticFunctionRing h.fam f.2
  simp only [coordDeriv_eq_foldr_single h.fam β (an _)]
  induction β.toMultiset.toList with
  | nil => exact ⟨f, rfl, fun _ _ => rfl⟩
  | cons k L ih =>
    obtain ⟨a, x, x'⟩ := ih
    obtain ⟨b, y, y'⟩ := exists_levelRing_baseDeriv_single_equivariant h ν k a
    exact ⟨b, by rw [y, x]; rfl, fun s hs => by rw [y' s hs, x' s hs]; rfl⟩

end MumfordTateTateForms.LG
