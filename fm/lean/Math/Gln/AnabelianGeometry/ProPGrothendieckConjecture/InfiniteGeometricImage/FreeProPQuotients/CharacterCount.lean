import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.FreeProPQuotients.CharacterLemmas

noncomputable section
namespace ProPGrothendieck.SO.V
open MulAction Subgroup Topology Multiplicative AbsoluteGrothendieck.SecondMomentDistributions Module
open ProPGrothendieck.SO.U (IsFreeProPQuotient)
open ProPGrothendieck.SurfaceGroupOuterActions.C (IsZeroExtendedHom)
open LinearMap (funLeft ker range)
theorem c2_pos {K V : Type} [Field K] [AddCommGroup V] [Module K V] (S : Submodule K V) [FiniteDimensional K S] {x : V} (m : x ∈ S) (x0 : x ≠ 0) : 1 ≤ finrank K S :=
  Module.finrank_pos_iff_exists_ne_zero.2 ⟨⟨x, m⟩, fun e => x0 (congrArg Subtype.val e)⟩
theorem c2_a1 {p r β ρ : ℕ} (p2 : 2 ≤ p) (hr : r + p = p * β + 1) (h3 : p * ρ ≤ r) (h : β ≤ ρ) : False := by
  have := Nat.mul_le_mul_left p h
  omega
theorem c2_a2 {p r β m x e κ κ' : ℕ} (p2 : 2 ≤ p) (hr : r + p = p * β + 1) (h5 : r ≤ κ + (p - 1) * κ') (a : x ≤ m + β) (b : m + m + e = x) (c : κ + 1 ≤ x) (d : κ' + 1 ≤ e) : False := by
  obtain ⟨q, rfl⟩ : ∃ q, p = q + 2 := ⟨p - 2, by omega⟩
  have h : κ' + m + 1 ≤ β := by omega
  have := Nat.mul_le_mul_left (q + 1) h
  rw [show (q + 1) * (κ' + m + 1) = (q + 1) * κ' + (q * m + m) + (q + 1) by ring] at this
  rw [show (q + 2) * β = (q + 1) * β + β by ring] at hr
  rw [show q + 2 - 1 = q + 1 by omega] at h5
  omega
variable {p : ℕ} [hp : Fact p.Prime] {B : Type} [Group B] [TopologicalSpace B] [MeasureValuedCocycles.Pf B] {s : Finset B} (pr : ProP p B) (de : Dense (Subgroup.closure (s : Set B) : Set B))
theorem c2_kl {l : B → ℂ_[p]} (h : IsZeroExtendedHom (⊤ : Subgroup B) l) {C : Set B} (ct : ∀ c ∈ C, c ^ p = 1) : ∀ y ∈ (Subgroup.closure C).topologicalClosure, l y = 0 := by
  have ad : ∀ x y, l (x * y) = l x + l y := fun x y => h.2.2 x trivial y trivial
  have l1 : l 1 = 0 := form_map_one h
  refine fun y m => closure_minimal (t := {y | l y = 0}) (fun x m => ?_) (isClosed_eq h.1 continuous_const) m
  induction m using closure_induction with
  | mem x m =>
    have pw : ∀ n : ℕ, l (x ^ n) = n * l x := fun n => by
      induction n with
      | zero => simp [l1]
      | succ n i => rw [pow_succ, ad, i]; push_cast; ring
    have := pw p
    rw [ct x m, l1] at this
    exact (mul_eq_zero.1 this.symm).resolve_left (Nat.cast_ne_zero.2 hp.1.ne_zero)
  | one => exact l1
  | mul x y _ _ a b => exact (ad x y).trans (by rw [a, b, add_zero])
  | inv x _ a => exact (form_map_inv₂ h trivial).trans (by rw [a, neg_zero])
theorem character_eq_zero_on_topologicalClosure (f : c2H p B) {C : Set B} (e : ∀ c ∈ C, f.1 c = 0) : ∀ y ∈ (Subgroup.closure C).topologicalClosure, f.1 y = 0 := by
  refine fun y m => closure_minimal (t := {y | f.1 y = 0}) (fun x m => ?_) (f.2.1.isClosed_fiber 0) m
  induction m using closure_induction with
  | mem x m => exact e x m
  | one => exact c2_one f
  | mul x y _ _ a b => exact (f.2.2 x y).trans (by rw [a, b, add_zero])
  | inv x _ a => exact (c2_inv f x).trans (by rw [a, neg_zero])
include de
omit [MeasureValuedCocycles.Pf B] in
theorem c2_fd : FiniteDimensional (ZMod p) (c2H p B) :=
  Module.Finite.of_injective ((funLeft (ZMod p) (ZMod p) (fun x : s => x.1)).domRestrict (c2H p B)) ((injective_iff_map_eq_zero _).2 fun f o => c2_den f de fun x m => congrFun o ⟨x, m⟩)
include pr
theorem exists_annihilator_finrank_eq (fz : FZ) (ta : TA) {C : Set B} (cn : ∀ g : B, ∀ c ∈ C, g * c * g⁻¹ ∈ C) (ct : ∀ c ∈ C, c ^ p = 1) (f : IsFreeProPQuotient p (Subgroup.closure C)) :
    ∃ L : Submodule (ZMod p) (c2H p B), (∀ f, f ∈ L ↔ ∀ c ∈ C, f.1 c = 0) ∧ finrank (ZMod p) L = finrank ℂ_[p] (HomomorphismSpan p (⊤ : Subgroup B)) := by
  have nK : (Subgroup.closure C).Normal := by
    have : Group.conjugatesOfSet C = C := Set.Subset.antisymm (fun x hx => by
      obtain ⟨c, hc, hx⟩ := Group.mem_conjugatesOfSet_iff.1 hx
      obtain ⟨g, rfl⟩ := isConj_iff.1 hx
      exact cn g c hc) Group.subset_conjugatesOfSet
    rw [← this]; exact normalClosure_normal
  obtain ⟨K, eK⟩ : ∃ K, K = (Subgroup.closure C).topologicalClosure := ⟨_, rfl⟩
  have : K.Normal := eK ▸ is_normal_topologicalClosure _
  have cK : IsClosed (K : Set B) := eK ▸ isClosed_topologicalClosure _
  have := profinite_quo K cK
  have := profinite_t2Space (B := B ⧸ K)
  have cπ : Continuous (QuotientGroup.mk' K) := QuotientGroup.continuous_mk
  have sπ := QuotientGroup.mk'_surjective K
  have fq := freeQuotient_bot_of_dense_in_ker (QuotientGroup.mk' K) cπ sπ (K := Subgroup.closure C) (by rw [QuotientGroup.ker_mk', eK]; exact le_topologicalClosure _) (by rw [QuotientGroup.ker_mk', eK]; exact subset_rfl) f
  obtain ⟨n, x, dx, rk, -, -, hz⟩ := proPGroup_quo fz pr de K cK fq
  obtain ⟨fd, r1⟩ := c2_rk (p := p) dx fun a => (hz _ 1 (sh_one fun m => ⟨1, by simp⟩)).1 a
  refine ⟨range (c2P p (QuotientGroup.mk' K) cπ), fun f => ⟨?_, fun e => ?_⟩, ?_⟩
  · rintro ⟨f, rfl⟩ c m
    show f.1 (c : B ⧸ K) = 0
    rw [(QuotientGroup.eq_one_iff c).2 (eK ▸ le_topologicalClosure _ (Subgroup.subset_closure m)), c2_one]
  · obtain ⟨χ, cχ, eχ⟩ := c2_hom f
    have lK : K ≤ χ.ker := fun y m => toAdd_eq_zero.1 ((eχ y).trans (character_eq_zero_on_topologicalClosure f e y (eK ▸ m)))
    exact ⟨⟨fun q => (QuotientGroup.lift K χ lK q).toAdd, toAdd_mem_characters ((QuotientGroup.isQuotientMap_mk K).continuous_iff.2 cχ)⟩, Subtype.ext (funext fun g => eχ g)⟩
  · rw [LinearMap.finrank_range_of_inj fun f g e => Subtype.ext (funext (sπ.forall.2 fun x => congrFun (congrArg Subtype.val e) x)), r1, ← rk]
    refine Nat.cast_injective (R := ℂ_[p]) ?_
    obtain ⟨-, a, b⟩ := proPGroup_quo ta pr de K cK ⊤ ⊤ le_rfl isOpen_univ le_normalizer
    rw [← a, ← (ta p B s pr de ⊤ ⊤ le_rfl isOpen_univ le_normalizer).2.1, ← (b 1 (one_mem _)).2.2.2 B (QuotientGroup.mk' K) 1 cπ (by rw [MonoidHom.range_eq_top.2 sπ]) rfl fun l hl y hy =>
      c2_kl (by simpa using hl) ct y (by rwa [QuotientGroup.ker_mk', eK] at hy), comap_top]
theorem finrank_characters_eq_of_free (fz : FZ) (ta : TA) {F : Subgroup B} (o : IsOpen (F : Set B)) (f : IsFreeProPQuotient p (⊥ : Subgroup F)) : FiniteDimensional (ZMod p) (c2H p F) ∧ finrank (ZMod p) (c2H p F) = finrank ℂ_[p] (HomomorphismSpan p F) := by
  have := profinite_of_isClosed₃ (isClosed_of_isOpen F o)
  obtain ⟨n, x, dx, rk, -, -, hz⟩ := property_of_open_subgroup fz pr de o f
  obtain ⟨fd, r1⟩ := c2_rk (p := p) dx fun a => (hz _ 1 (sh_one fun m => ⟨1, by simp⟩)).1 a
  refine ⟨fd, r1.trans (rk.symm.trans (Nat.cast_injective (R := ℂ_[p]) ?_))⟩
  obtain ⟨-, a, b⟩ := ta p B s pr de F F le_rfl o le_normalizer
  rw [← a, ← (property_of_open_subgroup ta pr de o ⊤ ⊤ le_rfl isOpen_univ le_normalizer).2.1, ← (b 1 (one_mem _)).2.2.2 F F.subtype 1 continuous_subtype_val (by simp) rfl fun j k y v => by
    rw [(F.ker_subtype.le v : y = 1)]; simpa using k.2.2 1 (one_mem _) 1 (one_mem _), ← subgroupOf, subgroupOf_self]
omit pr de hp [Group B] [TopologicalSpace B] [MeasureValuedCocycles.Pf B]
theorem c2_of (_ : FreeOfNoDegreeTwoClass) (fz : FZ) (fc : FreeProPCentralizers) (d1 : D1) (c1 : C1) (ta : TA) : C2 := by
  intro p hp B _ _ _ t pr de F o nF fr i b nb ⟨c, cC⟩ hr
  have tf : ∀ z ∈ F, z ^ p = 1 → z = 1 := fun z m e => by_contra fun n => (property_of_open_subgroup fc pr de o fr ⟨z, m⟩ fun q => n (congrArg Subtype.val q)).1 (Subtype.ext e)
  obtain ⟨dt, m, s, sC, cj, H⟩ := d1 p B t pr de F o nF fr i b nb
  have nf : ∀ x : B, b⁻¹ * x ∈ F → x ∉ F := fun x k q => nb (by simpa using mul_mem q (inv_mem k))
  have cn : ∀ g : B, ∀ x ∈ {c | c ^ p = 1 ∧ b⁻¹ * c ∈ F}, g * x * g⁻¹ ∈ {c | c ^ p = 1 ∧ b⁻¹ * c ∈ F} := fun g x k => ⟨by rw [conj_pow, k.1]; simp, (QuotientGroup.eq_one_iff _).1 (by
    show (b : B ⧸ F)⁻¹ * ((g : B ⧸ F) * (x : B ⧸ F) * (g : B ⧸ F)⁻¹) = 1
    rw [d1_cm i (g : B ⧸ F), mul_inv_cancel_right]
    exact (QuotientGroup.eq_one_iff (b⁻¹ * x)).2 k.2)⟩
  obtain ⟨L, hL, rL⟩ := exists_annihilator_finrank_eq pr de fz ta cn (fun x k => k.1) (c1 p B t pr de F o nF fr i b nb)
  obtain ⟨fdA, rA⟩ := finrank_characters_eq_of_free pr de fz ta o fr
  have fdX := c2_fd (p := p) de
  have cF := nf c cC.2
  obtain ⟨D0, DN⟩ := sub_one_pow_pred_eq_geom_sum p (c2S p F c) (by rw [← map_pow, cC.1, map_one])
  obtain ⟨R, eR⟩ : ∃ R, R = c2P p F.subtype continuous_subtype_val := ⟨_, rfl⟩
  refine ⟨by_contra fun no => ?_, by_contra fun no => ?_⟩
  · simp only [not_exists, not_and, not_not] at no
    have im : L.map R ≤ range ((c2S p F c - 1) ^ (p - 1)) := by
      rintro _ ⟨f, hf, rfl⟩
      obtain ⟨y, gy, ey⟩ := isSumOverFiniteGSet_of_centralizer o dt (A := ZMod p) (fun m => ⟨1, by simp⟩) (d := f.1) (z1_top.2 ⟨f.2.1, by simpa using f.2.2⟩) fun x k g hg => by
        obtain ⟨j, hj⟩ := c2_cs i (nf x k.2) g
        have : g * x ^ j = 1 := mem_bot.1 (no x k ▸ ⟨mul_mem hg (pow_mem (mem_centralizer_singleton_iff.2 rfl) j), hj⟩)
        have e := f.2.2 g (x ^ j)
        rw [this, c2_one, c2_pow, (hL f).1 hf x k, mul_zero, add_zero] at e
        exact e.symm
      obtain ⟨φ, hφ⟩ := exists_norm_eq_finsum_cosets i cF gy
      exact ⟨φ, by rw [DN, eR]; exact Subtype.ext (funext fun z => (hφ z).trans (ey z).symm)⟩
    have bt : L ⊓ ker R = ⊥ := eq_bot_iff.2 fun f ⟨hf, hk⟩ => by
      refine (Submodule.mem_bot _).2 (Subtype.ext (funext fun g => ?_))
      obtain ⟨j, hj⟩ := c2_cs i cF g
      have e := f.2.2 g (c ^ j)
      rw [c2_pow, (hL f).1 hf c cC, mul_zero, add_zero] at e
      subst eR
      exact e.symm.trans (congrFun (congrArg Subtype.val hk) ⟨_, hj⟩)
    have h1 := c2_rn R L
    rw [bt, finrank_bot, add_zero] at h1
    have h2 := Submodule.finrank_mono im
    have h3 := c2_lo D0
    rw [Nat.sub_add_cancel hp.1.pos, rA] at h3
    exact c2_a1 hp.1.two_le hr h3 (by rw [← rL, ← h1]; exact h2)
  · simp only [not_exists, not_and] at no
    choose ψ1 k1 _ a1 m1 n1 using fun j => exists_centralizer_character_ne_one i (nf _ (sC j).2) tf (sC j).1 o pr (no _ (sC j)) (one_mem _)
    choose ψ2 k2 z2 a2 m2 n2 using fun j => exists_centralizer_character_ne_one i (nf _ (sC j).2) tf (sC j).1 o pr (no _ (sC j)) (m1 j)
    replace n1 : ∀ j, (ψ1 j ⟨a1 j, (m1 j).1⟩).toAdd ≠ 0 := fun j q => n1 j (toAdd_eq_zero.1 q)
    replace n2 : ∀ j, (ψ2 j ⟨a2 j, (m2 j).1⟩).toAdd ≠ 0 := fun j q => n2 j (toAdd_eq_zero.1 q)
    obtain ⟨E, eE⟩ : ∃ E : c2H p B →ₗ[ZMod p] Fin m ⊕ Fin m → ZMod p, E = (funLeft _ _ (Sum.elim a1 a2)).domRestrict _ := ⟨_, rfl⟩
    obtain ⟨T, eT⟩ : ∃ T : c2H p B →ₗ[ZMod p] Fin m → ZMod p, T = (funLeft _ _ s).domRestrict _ := ⟨_, rfl⟩
    have sE : Function.Surjective E := fun t => by
      obtain ⟨lam, el⟩ : ∃ lam : Fin m → ZMod p, ∀ j, lam j * (ψ1 j ⟨a1 j, (m1 j).1⟩).toAdd = t (.inl j) := ⟨fun j => t (.inl j) / _, fun j => div_mul_cancel₀ _ (n1 j)⟩
      obtain ⟨mu, em⟩ : ∃ mu : Fin m → ZMod p, ∀ j, mu j * (ψ2 j ⟨a2 j, (m2 j).1⟩).toAdd = t (.inr j) - lam j * (ψ1 j ⟨a2 j, (m2 j).1⟩).toAdd := ⟨fun j => _ / _, fun j => div_mul_cancel₀ _ (n2 j)⟩
      obtain ⟨χ, cχ, eχ⟩ := H (fun j => ψ1 j ^ (lam j).val * ψ2 j ^ (mu j).val) fun j => ((k1 j).pow _).mul ((k2 j).pow _)
      have ev : ∀ j y, (χ y.1).toAdd = lam j * (ψ1 j y).toAdd + mu j * (ψ2 j y).toAdd := fun j y => by rw [eχ j y]; simp
      refine ⟨⟨_, toAdd_mem_characters cχ⟩, funext fun x => ?_⟩
      subst eE
      rcases x with j | j
      · exact (ev j ⟨a1 j, (m1 j).1⟩).trans (by rw [z2 j, el]; simp)
      · exact (ev j ⟨a2 j, (m2 j).1⟩).trans (by rw [em]; ring)
    have kT : ker T = L := Submodule.ext fun f => ⟨fun e => (hL f).2 fun x k => by
      obtain ⟨j, q, -⟩ := cj x k
      obtain ⟨g, rfl⟩ := isConj_iff.1 q
      subst eT
      rw [f.2.2, f.2.2, c2_inv, show f.1 (s j) = 0 from congrFun e j]; ring, fun e => by subst eT; exact funext fun j => (hL f).1 e _ (sC j)⟩
    have hT := LinearMap.finrank_range_add_finrank_ker T
    have hT' : finrank (ZMod p) (range T) ≤ m := (Submodule.finrank_le _).trans_eq (finrank_fin_fun _)
    have hE := LinearMap.finrank_range_add_finrank_ker E
    rw [LinearMap.range_eq_top.2 sE, finrank_top, finrank_fintype_fun_eq_card, Fintype.card_sum, Fintype.card_fin] at hE
    obtain ⟨χ0, c0, s0, l0⟩ := exists_character_of_not_dense pr (H := F) fun dn => nb ((isClosed_of_isOpen F o).closure_eq.subset (dn b))
    obtain ⟨f0, e0⟩ : ∃ f0 : c2H p B, ∀ g, f0.1 g = (χ0 g).toAdd := ⟨⟨_, toAdd_mem_characters c0⟩, fun _ => rfl⟩
    have f1 : f0 ≠ 0 := fun e => by
      obtain ⟨g, hg⟩ := s0 (ofAdd 1)
      exact one_ne_zero (α := ZMod p) ((congrArg toAdd hg).symm.trans ((e0 g).symm.trans (congrFun (congrArg Subtype.val e) g)))
    have f2 : ∀ z ∈ F, f0.1 z = 0 := fun z hz => (e0 z).trans (toAdd_eq_zero.2 (l0 hz))
    have kR : f0 ∈ ker R := by subst eR; exact Subtype.ext (funext fun z => f2 z z.2)
    have kE : f0 ∈ ker E := by
      subst eE
      exact funext fun x => by
        rcases x with j | j
        · exact f2 _ (m1 j).2
        · exact f2 _ (m2 j).2
    have hR := LinearMap.finrank_range_add_finrank_ker R
    have p1 := c2_pos (ker R) kR f1
    have hM := c2_rn R (ker E)
    have p2 := c2_pos (ker E ⊓ ker R) ⟨kE, kR⟩ f1
    have ex : ∀ φ ∈ ker (c2S p F c - 1), ∃ f, R f = φ := fun φ hφ => eR ▸ c2_ex i cF tf cC.1 o (sub_eq_zero.1 hφ)
    have u0 : finrank (ZMod p) (ker (c2S p F c - 1)) ≤ finrank (ZMod p) (range R) := Submodule.finrank_mono ex
    have u1 : finrank (ZMod p) ↥(ker (c2S p F c - 1) ⊓ range (c2S p F c - 1)) ≤ finrank (ZMod p) ((ker E).map R) := Submodule.finrank_mono fun φ hφ => by
      obtain ⟨f, ef⟩ := ex φ hφ.1
      obtain ⟨ψ, eψ⟩ := hφ.2
      have van : ∀ j, ∀ a ∈ centralizer {s j} ⊓ F, f.1 a = 0 := fun j a ha => by
        have e1 : f.1 a = φ.1 ⟨a, ha.2⟩ := by rw [← ef, eR]; rfl
        rw [e1, ← eψ, conjOperator_eq_of_inv_mul_mem (g := s j) (g' := c) (by simpa [mul_assoc] using mul_mem (inv_mem (sC j).2) cC.2)]
        exact sub_eq_zero.2 (congrArg ψ.1 (Subtype.ext (by
          show (s j)⁻¹ * a * s j = a
          rw [mul_assoc, mem_centralizer_singleton_iff.1 ha.1, inv_mul_cancel_left])))
      refine ⟨f, ?_, ef⟩
      subst eE
      exact funext fun x => by
        rcases x with j | j
        · exact van j _ (m1 j)
        · exact van j _ (m2 j)
    have h5 := c2_up D0
    rw [rA] at h5
    rw [kT, rL] at hT
    exact c2_a2 hp.1.two_le hr (h5.trans (Nat.add_le_add u0 (Nat.mul_le_mul_left _ u1))) (x := finrank (ZMod p) (c2H p B)) (m := m) (by omega) hE (by omega) (by omega)
end ProPGrothendieck.SO.V
