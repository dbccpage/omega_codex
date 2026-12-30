import Gln.ArtinConjecture.AllFields.EisensteinDivisor.Ladder.FieldTowers.GroupTheory
import Gln.ArtinConjecture.AllFields.EisensteinDivisor.Ladder.AuxiliarySteps
import Gln.ArtinConjecture.AllFields.Monodromy.Lemmas
noncomputable section
namespace ArtinAllFields.EisensteinLadder.FieldTowers₂
open ArtinSoluble Gal
variable {p : ℕ} [hp : Fact p.Prime] {E : ImagQuad p} {F K K' K'' : Fld E} {N : Subgroup (𝔾 p)} {w : Place p} {ψ : K.G → ZMod p}

omit hp in
theorem finiteIndex {H : Subgroup (𝔾 p)} (h : IsGalPExt p H N) : N.FiniteIndex := LimitField.finiteIndex ⟨N, h.isOpen⟩

theorem exists_place (K : Fld E) (w : Place p) : ∃ (v : K.Prime) (g : K.G), (g : 𝔾 p) • v.place = w :=
  let ⟨g, hg, e⟩ := K.prime_eq_iff.1 (K.prime_place (K.prime w)).symm; ⟨_, ⟨g, hg⟩, e⟩

theorem IsAdd.van_smul (h : IsAdd ψ) (van : ∀ x : K.G, ↑x ∈ w.D → ψ x = 0) (g x : K.G) (hx : ↑x ∈ ((g : 𝔾 p) • w).D) : ψ x = 0 := by
  rw [← h.conj g⁻¹ x, inv_inv]
  exact van _ (Place.mem_D_smul.1 hx)

theorem deep_above {S : F.Lev} (h : S.IsDeep) (le : K ≤ F) : (S.above le).IsDeep := fun w hw => (h w hw).imp_right (·.mono le)

theorem homs_res {T : K.Lev} (h : ψ ∈ T.homs (ZMod p)) (le : K' ≤ K) : (fun g => ψ (Fld.res le g)) ∈ (T.above le).homs (ZMod p) :=
  let ⟨a, b, c⟩ := T.mem_homs_zmod.1 h
  (Fld.Lev.mem_homs_zmod _).2 ⟨fun g h => a (Fld.res le g) (Fld.res le h), b.comp (Fld.res le).continuous, fun w hw _ hg => c w hw _ hg⟩

theorem mk_step {T : K.Lev} (hT : T.IsDeep) (h : ψ ∈ T.homs (ZMod p)) (ne : ψ ≠ 0)
    (tors : ∀ w ∈ pPlaces p, ∀ g : K.G, ↑g ∈ w.D → IsOfFinOrder (cl (w.D ⊓ K.G) Set.univ g) → ψ g = 0)
    (wit : ∀ w ∈ pPlaces p, ∃ g : K.G, ↑g ∈ w.D ∧ K.σ g ≠ 0 ∧ ψ g = 0) : ∃ K', K.IsStep K' ψ := by
  obtain ⟨a, b, c⟩ := T.mem_homs_zmod.1 h
  let L : LimitField p := ⟨(IsAdd.hom a).ker.map K.G.subtype, K.K.isOpen.isOpenMap_subtype_val _ ((isOpen_discrete {0}).preimage b)⟩
  have le : L ≤ K.K := Subgroup.map_subtype_le _
  have k : ∀ g : K.G, ↑g ∈ L.toSubgroup ↔ ψ g = 0 := fun g => Subgroup.mem_map_iff_mem K.G.subtype_injective
  refine ⟨K.extend L le, le, a, ne, k, fun w => ?_, tors, wit⟩
  by_cases hw : w ∈ T
  · exact (hT w hw).imp_right .inl
  · exact .inr (.inr fun g hg => (k ⟨g, hg.2⟩).2 (c w hw _ hg.1))

variable (N K) in
def HasWildWitnesses : Prop := ∀ w ∈ pPlaces p, ∃ g : K.G, ↑g ∈ w.D ∧ K.σ g ≠ 0 ∧ ↑g ∈ N

theorem wit_iff_of_isStep (s : K.IsStep K' ψ) : HasWildWitnesses K' N ↔ ∀ w ∈ pPlaces p, ∃ g : K.G, ↑g ∈ w.D ∧ K.σ g ≠ 0 ∧ ↑g ∈ N ∧ ψ g = 0 := by
  simp only [HasWildWitnesses, Fld.σ, s.dε_eq]
  exact forall₂_congr fun w _ => ⟨fun ⟨g, a, b, c⟩ => ⟨Fld.res s.le g, a, b, c, (s.ker _).1 g.2⟩,
    fun ⟨g, a, b, c, d⟩ => ⟨⟨g, (s.ker g).2 d⟩, a, b, c⟩⟩

variable (F N K K' w) in
structure IsAdvancingStep : Prop where
  tame : w ∉ pPlaces p → ¬ w.Unram K.G K'.G
  wild : w ∈ pPlaces p → ¬ w.Split K.G K'.G
  shrink : w ∈ pPlaces p → ∀ K₀ ≤ F, ∀ ψ₀, K₀.IsStep K ψ₀ → ¬ w.Split K₀.G K.G → N.relIndex (w.D ⊓ K₀.G) ≠ 1 →
    N.relIndex (w.D ⊓ K'.G) < N.relIndex (w.D ⊓ K₀.G)

theorem IsAdvancingStep.congr (h : IsAdvancingStep F K K' N w) (e : w.D ⊓ K''.G = w.D ⊓ K'.G) : IsAdvancingStep F K K'' N w :=
  ⟨fun t u => h.tame t fun _ hg => (e.le ⟨w.I_le_D hg.1, u hg⟩).2, fun t u => h.wild t fun _ hg => (e.le ⟨hg.1, u hg⟩).2, e ▸ h.shrink⟩

theorem IsAdvancingStep.smul (h : IsAdvancingStep F K K' N w) (hN : IsGalPExt p F.G N) (le : K ≤ F) (s : K.IsStep K' ψ) {g : 𝔾 p} (hg : g ∈ K.G) :
    IsAdvancingStep F K K' N (g • w) := by
  have nor : ∀ {A B : Subgroup (𝔾 p)}, IsGalPExt p A B → g ∈ A → ∀ x, g * x * g⁻¹ ∈ B ↔ x ∈ B := fun h hg x =>
    ⟨fun k => by simpa [mul_assoc] using h.conj_mem _ (inv_mem hg) _ k, h.conj_mem g hg x⟩
  have ix : ∀ {A B : Subgroup (𝔾 p)}, (∀ x, g * x * g⁻¹ ∈ A ↔ x ∈ A) → (∀ x, g * x * g⁻¹ ∈ B ↔ x ∈ B) →
      B.relIndex ((g • w).D ⊓ A) = B.relIndex (w.D ⊓ A) := by
    intro A B hA hB
    rw [← Subgroup.relIndex_map_map_of_injective (f := (MulAut.conj g).toMonoidHom) B (w.D ⊓ A) (MulAut.conj g).injective,
      ← Place.Aux.eq_map hB, ← Place.Aux.eq_map (K := w.D ⊓ A) (L := (g • w).D ⊓ A) fun x => Place.conj_mem_D_smul.and (hA x)]
  refine ⟨fun t u => h.tame (by simpa using t) fun x hx => ?_, fun t => ?_, fun t K₀ l ψ₀ s₀ => ?_⟩
  · exact (nor s.galois hg x).1 (u ⟨Place.conj_mem_I_smul.2 hx.1, (Place.Aux.conj_iff hg x).2 hx.2⟩)
  · rw [Place.Split, ← Subgroup.relIndex_eq_one, ix (Place.Aux.conj_iff hg) (nor s.galois hg), Subgroup.relIndex_eq_one]
    exact h.wild (by simpa using t)
  · have h0 := Place.Aux.conj_iff (K := K₀.G) (s₀.le hg)
    rw [Place.Split, ← Subgroup.relIndex_eq_one, ix h0 (Place.Aux.conj_iff hg), Subgroup.relIndex_eq_one, ix h0 (nor hN (le hg)),
      ix (nor s.galois hg) (nor hN (le hg))]
    exact h.shrink (by simpa using t) K₀ l ψ₀ s₀

theorem idx_mono [N.FiniteIndex] (le : K' ≤ K) : N.relIndex (w.D ⊓ K'.G) ≤ N.relIndex (w.D ⊓ K.G) :=
  Subgroup.relIndex_le_of_le_right (inf_le_inf_left _ le) Subgroup.FiniteIndex.index_ne_zero

theorem exists_localClass_adv (hN : IsGalPExt p F.G N) (wit : HasWildWitnesses K N) (hw : w ∈ pPlaces p ∨ w.IsDeep K.G) :
    ∃ η, IsLocClass K w η ∧ (w ∈ pPlaces p → ∃ g : K.G, ↑g ∈ w.D ∧ K.σ g ≠ 0 ∧ ↑g ∈ N ∧ η g = 0) ∧
      ∀ K' ≤ K, (∀ g ∈ w.D ⊓ K'.G, η g = 0) → IsAdvancingStep F K K' N w := by
  have := finiteIndex hN
  rcases hw with hw | hw
  swap
  · obtain ⟨η, h, g, hg, ne⟩ := exists_ramified_class hw
    have t := hw.1.not_mem_pPlaces
    exact ⟨η, h, t.elim, fun K' _ van => ⟨fun _ u => ne (van g ⟨w.I_le_D hg.1, u hg⟩), t.elim, t.elim⟩⟩
  obtain ⟨a, a1, a2, a3⟩ := wit w hw
  by_cases c : ∃ η, IsLocClass K w η ∧ (∀ g ∈ w.D ⊓ K.G, g ∈ N → η g = 0) ∧ ∃ g ∈ w.D ⊓ K.G, η g ≠ 0
  · obtain ⟨η, h, k, g, hg, ne⟩ := c
    refine ⟨η, h, fun _ => ⟨a, a1, a2, a3, k a ⟨a1, a.2⟩ a3⟩, fun K' le van =>
      ⟨absurd hw, fun _ u => ne (van g ⟨hg.1, u hg⟩), fun _ K₀ _ _ s _ _ => lt_of_lt_of_le ?_ (idx_mono s.le)⟩⟩
    exact IsAdd.relIndex_lt (f := fun g : ↥(w.D ⊓ K.G) => η g) (fun x y => h.map_mul x x.2 y y.2) (fun x => k x x.2) ⟨⟨g, hg⟩, ne⟩
      (inf_le_inf_left _ le) fun x => van x
  · obtain ⟨η, h, k, g, hg, ne⟩ := exists_wild_class hw a1 a2
    refine ⟨η, h, fun _ => ⟨a, a1, a2, a3, k⟩, fun K' le van =>
      ⟨absurd hw, fun _ u => ne (van g ⟨hg.1, u hg⟩), fun _ K₀ l _ s ns n1 => (idx_mono le).trans_lt ?_⟩⟩
    obtain ⟨f, f1, f2, f3, f4⟩ := exists_class (D := w.D ⊓ K₀.G) hN (inf_le_right.trans l) le_rfl (mt Subgroup.relIndex_eq_one.2 n1)
    obtain ⟨f, rfl⟩ := exists_extend f
    have sub : w.D ⊓ K.G ≤ w.D ⊓ K₀.G := inf_le_inf_left _ s.le
    refine f1.relIndex_lt f3 f4 sub fun x hx => by_contra fun ne => c ⟨f, ⟨fun x hx y hy => f1 ⟨x, sub hx⟩ ⟨y, sub hy⟩, fun g hg => ?_,
      fun _ => ⟨a, a1, a2, f3 ⟨a, a1, s.le a.2⟩ a3⟩⟩, fun g hg => f3 ⟨g, sub hg⟩, x, hx, ne⟩
    exact class_torsion_of_not_split s hw ns (fun x hx y hy => f1 ⟨x, hx⟩ ⟨y, hy⟩) (continuousOn_iff_continuous_restrict.2 f2) le_rfl hg

theorem exists_auxiliary_step_adv (hN : IsGalPExt p F.G N) (le : K ≤ F) (wit : HasWildWitnesses K N) (T : K.Lev) {A : Set (Place p)} (hA : IsStable K.G A)
    (hT : ∀ w ∈ A, w ∈ T) (deep : ∀ w ∈ A, w ∈ pPlaces p ∨ w.IsDeep K.G) {𝒮 : Set K.Prime} (h𝒮 : IsFrobeniusDense 𝒮) :
    ∃ u ∈ 𝒮, Fresh u T ∧ ∃ K' ψ, K.IsStep K' ψ ∧ ψ ∈ (T.add u.place).homs (ZMod p) ∧ ¬ u.place.Unram K.G K'.G ∧ HasWildWitnesses K' N ∧
      (∀ w ∈ A, IsAdvancingStep F K K' N w) ∧ (∀ w ∈ T, w ∉ A → w.Split K.G K'.G) ∧
      ∀ c ∈ T.homs (ZMod p), (∀ v ∈ T.primes, ∀ g ∈ Dec v, c g = 0) → ∀ g ∈ Dec u, c g = 0 := by
  have : ∀ w, ∃ η, IsLocClass K w η ∧ (w ∈ pPlaces p → ∃ g : K.G, ↑g ∈ w.D ∧ K.σ g ≠ 0 ∧ ↑g ∈ N ∧ η g = 0) ∧ (w ∉ A → η = 0) ∧
      (w ∈ A → ∀ K' ≤ K, (∀ g ∈ w.D ⊓ K'.G, η g = 0) → IsAdvancingStep F K K' N w) := fun w => by
    by_cases hw : w ∈ A
    · exact (exists_localClass_adv hN wit (deep w hw)).imp fun _ h => ⟨h.1, h.2.1, absurd hw, fun _ => h.2.2⟩
    · exact ⟨0, ⟨by simp, by simp, fun h => (wit w h).imp fun _ k => ⟨k.1, k.2.1, rfl⟩⟩,
        fun h => (wit w h).imp fun _ k => ⟨k.1, k.2.1, k.2.2, rfl⟩, fun _ => rfl, hw.elim⟩
  choose η h1 h2 h3 h4 using this
  obtain ⟨u, hu, fr, K', ψ, s, lev, ram, loc, recip⟩ := exists_aux T (fun v => η v.place) (fun v _ => h1 _) h𝒮
  refine ⟨u, hu, fr, K', ψ, s, lev, ram, (wit_iff_of_isStep s).2 fun w hw => ?_, fun w hw => ?_, fun w hw nA x hx => ?_, recip⟩ <;>
    obtain ⟨v, g, rfl⟩ := exists_place K w
  · rw [Place.smul_mem_pPlaces] at hw
    obtain ⟨a, a1, a2, a3, a4⟩ := h2 _ hw
    refine ⟨g * a * g⁻¹, Place.conj_mem_D_smul.2 a1, by rwa [IsAdd.conj T.σ_mem.1], hN.conj_mem g (le g.2) a a3, ?_⟩
    rw [IsAdd.conj s.map_mul, loc v (T.mem_primes.2 (T.isLevel.pPlaces_subset hw)) a a1, a4]
  · rw [hA.smul_mem_iff g.2] at hw
    exact (h4 _ hw K' s.le fun x hx =>
      (loc v (T.mem_primes.2 (hT _ hw)) ⟨x, s.le hx.2⟩ hx.1).symm.trans ((s.ker _).1 hx.2)).smul hN le s g.2
  · rw [hA.smul_mem_iff g.2] at nA
    rw [T.smul_mem_iff g.2] at hw
    exact (s.ker ⟨x, hx.2⟩).2 (IsAdd.van_smul s.map_mul (fun y hy => (loc v (T.mem_primes.2 hw) y hy).trans (congrFun (h3 _ nA) _)) g _ hx.1)

theorem ramDeg_mul (le : K ≤ F) (le' : K' ≤ K) : ramDeg w F K' = ramDeg w F K * ramDeg w K K' := by
  have := Subgroup.relIndex_inf_mul_relIndex K'.G K.G (w.I ⊓ F.G)
  rw [inf_left_comm, inf_of_le_left (show K.G ≤ F.G from le), inf_of_le_left (show K'.G ≤ K.G from le')] at this
  exact this.symm.trans (mul_comm _ _)

theorem ramDeg_step (s : K.IsStep K' ψ) (h : ¬ w.Unram K.G K'.G) : ramDeg w K K' = p := by
  refine ((Nat.dvd_prime hp.out).1 ?_).resolve_left (mt Subgroup.relIndex_eq_one.1 h)
  have := s.galois.normal
  have := Subgroup.relIndex_dvd_index_of_normal (K'.G.subgroupOf K.G) ((w.I ⊓ K.G).subgroupOf K.G)
  rw [Subgroup.relIndex_subgroupOf inf_le_right] at this
  exact this.trans s.relIndex.dvd

theorem effacesAtPlace_mono {k} (h : EffacesAtPlace F N k K w) (le : K ≤ F) (le' : K' ≤ K) : EffacesAtPlace F N k K' w :=
  ⟨fun t _ hg => h.1 t ⟨hg.1, le' hg.2⟩, fun t => ramDeg_mul (w := w) le le' ▸ (h.2 t).mul_right _⟩

theorem advancingStep_induction (hN : IsGalPExt p F.G N) (A : Set (Place p)) (k : ℕ) (P : Fld E → Prop) (base : ∀ K, (∀ w ∈ A, EffacesAtPlace F N k K w) → P K)
    (step : ∀ K, (∀ K' ψ, K.IsStep K' ψ → (∀ w ∈ A, IsAdvancingStep F K K' N w) → P K') → P K) (le : K ≤ F) : P K := by
  have := finiteIndex hN
  suffices ∀ n, ∀ K ≤ F, (∀ w ∈ A, (w ∈ pPlaces p → N.relIndex (w.D ⊓ K.G) ≤ n + 1) ∧ (w ∉ pPlaces p → p ^ (k - n) ∣ ramDeg w F K)) → P K from
    this (k + N.relIndex ⊤) K le fun w _ =>
      ⟨fun _ => (Subgroup.relIndex_le_of_le_right le_top Subgroup.FiniteIndex.index_ne_zero).trans (by omega), fun _ => by simp⟩
  intro n
  induction n with
  | zero =>
    exact fun K _ h => base K fun w hw =>
      ⟨fun t => Subgroup.relIndex_eq_one.1 (((h w hw).1 t).antisymm (Nat.pos_of_ne_zero Subgroup.FiniteIndex.index_ne_zero)), (h w hw).2⟩
  | succ n ih =>
    refine fun K le h => step K fun K' ψ s a => step K' fun K'' _ s' a' => ih K'' (s'.le.trans (s.le.trans le)) fun w hw => ⟨fun t => ?_, fun t => ?_⟩
    · have h1 := (a' w hw).shrink t K le ψ s ((a w hw).wild t)
      have h2 := (h w hw).1 t
      have h3 := idx_mono (N := N) (w := w) (s'.le.trans s.le)
      omega
    · rw [ramDeg_mul (s.le.trans le) s'.le, ramDeg_mul le s.le, ramDeg_step s ((a w hw).tame t)]
      exact ((pow_dvd_pow p (show k - n ≤ k - (n + 1) + 1 by omega)).trans (mul_dvd_mul_right ((h w hw).2 t) p)).mul_right _
end ArtinAllFields.EisensteinLadder.FieldTowers₂
