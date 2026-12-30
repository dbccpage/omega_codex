import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CuspidalExtensions.SurfaceGroups.DescendingProducts

noncomputable section
namespace ProPGrothendieck.CuspidalExtension
open Multiplicative ProPGrothendieck.MeasureValuedCocycles

theorem exists_eval_conj_generators_eq (p : ℕ) [Fact p.Prime] (D : Type) [Group D] [Finite D] (hD : IsPGroup p D) {n : ℕ} (u₀ v₀ : D)
    (u v : ℕ → Fin n → D) (h : u₀ * v₀ * u₀⁻¹ * v₀⁻¹ * rsP (fun k => rsC (u k) (v k)) p = 1) :
    ∃ (W : Type) (_ : Group W) (_ : Finite W) (_ : IsPGroup p W) (α β : W) (ξ η : Fin n → W) (H : Subgroup W) (ev : W → D),
      α * β * α⁻¹ * β⁻¹ * rsC ξ η = 1 ∧ H.Normal ∧ (∀ x ∈ H, ∀ y, ev (x * y) = ev x * ev y) ∧
      α ∈ H ∧ β ^ p ∈ H ∧ (∀ i, ξ i ∈ H) ∧ (∀ i, η i ∈ H) ∧ ev α = u₀ ∧ ev (β ^ p) = v₀ ∧
      (∀ k < p, ∀ i, ev (β ^ k * ξ i * (β ^ k)⁻¹) = u k i) ∧ ∀ k < p, ∀ i, ev (β ^ k * η i * (β ^ k)⁻¹) = v k i := by
  have hp : p.Prime := Fact.out
  let ι : (ℕ → D) →* D ≀ᵣ Multiplicative (ZMod p) := MonoidHom.mk' (fun f => ⟨fun x => f (toAdd x).val, 1⟩) (fun f g => by ext <;> simp)
  let β : D ≀ᵣ Multiplicative (ZMod p) := ⟨fun x => if (toAdd x).val + 1 = p then v₀ else 1, ofAdd (-1)⟩
  have hr : ∀ k : ℕ, (β ^ k).right = ofAdd (-(k : ZMod p)) := fun k => by
    have := map_pow (RegularWreathProduct.rightHom : D ≀ᵣ Multiplicative (ZMod p) →* _) β k
    rw [RegularWreathProduct.rightHom_eq_right] at this
    rw [this]; simp only [β, ← ofAdd_nsmul]; simp
  have hs : ∀ k < p, (β ^ (k + 1)).left 1 = (β ^ k).left 1 * if k + 1 = p then v₀ else 1 := fun k hk => by
    rw [pow_succ, RegularWreathProduct.mul_left, hr]
    simp [β, ZMod.val_cast_of_lt hk]
  have hl : ∀ k < p, (β ^ k).left 1 = 1 := fun k => by
    induction k with
    | zero => simp
    | succ k ih => intro hk; rw [hs k (by omega), ih (by omega), if_neg hk.ne, one_mul]
  have hc : ∀ k < p, ∀ f, (β ^ k * ι f * (β ^ k)⁻¹).left 1 = f k := fun k hk f => by
    simp [ι, hr, hl k hk, ZMod.val_cast_of_lt hk]
  have hm : ∀ f, ι f ∈ (RegularWreathProduct.rightHom : D ≀ᵣ Multiplicative (ZMod p) →* _).ker := fun f => rfl
  refine ⟨D ≀ᵣ Multiplicative (ZMod p), inferInstance, inferInstance, ?_, ι fun k => rsP (fun k => rsC (u k) (v k)) k * u₀, β,
    fun i => ι fun k => u k i, fun i => ι fun k => v k i, RegularWreathProduct.rightHom.ker, fun x => x.left 1,
    ?_, inferInstance, ?_, hm _, ?_, fun i => hm _, fun i => hm _, ?_, ?_, fun k hk i => hc k hk _, fun k hk i => hc k hk _⟩
  · obtain ⟨e, he⟩ := IsPGroup.iff_card.1 hD
    refine IsPGroup.of_card (n := e * p + 1) ?_
    rw [RegularWreathProduct.card, he, show Nat.card (Multiplicative (ZMod p)) = p from by simp]; ring
  · rw [← map_commutatorProduct₂ ι]
    have e : ∀ k, rsC (fun i k => u k i) (fun i k => v k i) k = rsC (u k) (v k) := fun k =>
      map_commutatorProduct₂ (Pi.evalMonoidHom (fun _ => D) k) _ _
    generalize rsC (fun i k => u k i) (fun i k => v k i) = ω at e
    suffices H : β * ι (fun k => rsP (fun k => rsC (u k) (v k)) k * u₀) =
        ι ω * ι (fun k => rsP (fun k => rsC (u k) (v k)) k * u₀) * β by
      rw [← mul_inv_eq_iff_eq_mul, ← mul_inv_eq_iff_eq_mul] at H
      rw [← H]; group
    ext x
    · have hx := ZMod.val_lt (toAdd x)
      have hv : (1 + toAdd x : ZMod p).val = ((toAdd x).val + 1) % p := by
        rw [ZMod.val_add, ZMod.val_one, add_comm]
      simp only [ι, β, MonoidHom.mk'_apply, RegularWreathProduct.mul_left, RegularWreathProduct.mul_right, Pi.mul_apply,
        toAdd_mul, toAdd_inv, toAdd_ofAdd, neg_neg, hv, inv_one, one_mul, e]
      split_ifs with h1
      · rw [h1, Nat.mod_self, ← mul_assoc (rsC _ _)]
        have : rsP (fun k => rsC (u k) (v k)) ((toAdd x).val + 1) = rsP (fun k => rsC (u k) (v k)) p := by rw [h1]
        rw [rsP] at this
        rw [this, ← inv_eq_of_mul_eq_one_right h, rsP]; group
      · rw [Nat.mod_eq_of_lt (by omega), rsP]; group
    · simp [ι]
  · intro x hx y
    have : x.right = 1 := hx
    simp [this]
  · change (β ^ p).right = 1
    rw [hr]; simp
  · simp [ι, rsP]
  · obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hp.ne_zero
    have := hs k (by omega)
    rw [hl k (by omega), if_pos (by omega), one_mul, show k + 1 = p by omega] at this
    exact this

theorem surface_group_open_subgroups (hK : SurfaceGroupBasicProperties) : IndexPSubgroupGenerators := by
  obtain ⟨hDN, -, -, hFT, -⟩ := hK
  intro p _ g Q _ _ _ S U hU ha hb
  have hp : p.Prime := Fact.out
  have hN := normal_of_openSubgroup_index_eq_prime p Q S.pro U hU
  have hD := hDN p _ _ Q S
  have h1 := S.one
  rw [relator_eq_commutator_mul_commutatorProduct] at h1
  set a := S.a 0 with ea
  set b := S.b 0 with eb
  have hbp : b ^ p ∈ U := hU ▸ U.toSubgroup.pow_index_mem b
  have hx : ∀ (k : ℕ) (i : Fin (g + 1)), b ^ k * S.a i.succ * (b ^ k)⁻¹ ∈ U := fun k i => hN.conj_mem _ (ha _) _
  have hy : ∀ (k : ℕ) (i : Fin (g + 1)), b ^ k * S.b i.succ * (b ^ k)⁻¹ ∈ U := fun k i =>
    hN.conj_mem _ (hb _ (Fin.succ_ne_zero i)) _
  have hw : ∀ k : ℕ, b ^ k * rsC (fun i => S.a i.succ) (fun i => S.b i.succ) * (b ^ k)⁻¹ =
      rsC (fun i => b ^ k * S.a i.succ * (b ^ k)⁻¹) (fun i => b ^ k * S.b i.succ * (b ^ k)⁻¹) := fun k =>
    map_commutatorProduct₂ (MulAut.conj (b ^ k)).toMonoidHom _ _
  have hcj := pow_conj_eq_descendingProduct_mul _ _ _ h1
  simp only [hw] at hcj
  have key0 : ∀ K : Subgroup Q, IsOpen (K : Set Q) → a ∈ K → b ^ p ∈ K →
      (∀ k < p, ∀ i : Fin (g + 1), b ^ k * S.a i.succ * (b ^ k)⁻¹ ∈ K) →
      (∀ k < p, ∀ i : Fin (g + 1), b ^ k * S.b i.succ * (b ^ k)⁻¹ ∈ K) → ∀ x, ∃ k : ℤ, x * (b ^ k)⁻¹ ∈ K := by
    intro K hK h2 h3 h4 h5
    refine exists_mul_zpow_inv_mem p hp.pos Q _ hD K hK b h3 ?_
    rintro s ((⟨i, rfl⟩ | ⟨i, rfl⟩) | ⟨i, -⟩)
    · right
      refine Fin.cases (fun r hr => ?_) (fun i r hr => h4 r hr i) i
      rw [← ea, hcj]
      refine K.mul_mem ?_ h2
      induction r with
      | zero => exact K.one_mem
      | succ r ih => exact K.mul_mem (commutatorProduct_mem K _ _ (h4 r (by omega)) (h5 r (by omega))) (ih (by omega))
    · exact Fin.cases (Or.inl rfl) (fun i => Or.inr fun r hr => h5 r hr i) i
    · exact i.elim0
  have hbU : b ∉ U.toSubgroup := fun hb' => by
    have : U.toSubgroup = ⊤ := eq_top_iff.2 fun x _ => by
      obtain ⟨k, hk⟩ := key0 U.toSubgroup U.isOpen (ha 0) hbp (fun k _ => hx k) (fun k _ => hy k) x
      simpa using U.toSubgroup.mul_mem hk (U.toSubgroup.zpow_mem hb' k)
    rw [this, Subgroup.index_top] at hU
    exact hp.one_lt.ne hU
  have key : ∀ K : Subgroup U, IsOpen (K : Set U) → ⟨a, ha 0⟩ ∈ K → ⟨b ^ p, hbp⟩ ∈ K →
      (∀ k < p, ∀ i, ⟨_, hx k i⟩ ∈ K) → (∀ k < p, ∀ i, ⟨_, hy k i⟩ ∈ K) → ∀ x, x ∈ K := by
    intro K hK h2 h3 h4 h5 x
    obtain ⟨k, y, hyK, hk⟩ := key0 (K.map U.toSubgroup.subtype) (U.isOpen.isOpenMap_subtype_val _ hK) ⟨_, h2, rfl⟩ ⟨_, h3, rfl⟩
      (fun k hk i => ⟨_, h4 k hk i, rfl⟩) (fun k hk i => ⟨_, h5 k hk i, rfl⟩) x
    have hk' : (y : Q) = x * (b ^ k)⁻¹ := hk
    have h6 : b ^ k ∈ U.toSubgroup := by
      have := U.toSubgroup.mul_mem (U.toSubgroup.inv_mem y.2) x.2
      rw [hk'] at this; simpa using this
    have ho : orderOf (QuotientGroup.mk' U.toSubgroup b) = p := orderOf_eq_prime
      (by rw [← map_pow]; exact (QuotientGroup.eq_one_iff _).2 hbp) fun e => hbU ((QuotientGroup.eq_one_iff _).1 e)
    obtain ⟨q, rfl⟩ : (p : ℤ) ∣ k := by
      rw [← ho, orderOf_dvd_iff_zpow_eq_one, ← map_zpow]; exact (QuotientGroup.eq_one_iff _).2 h6
    have : x = y * (⟨b ^ p, hbp⟩ : U) ^ q := Subtype.ext (by
      change (x : Q) = y * (b ^ p) ^ q
      rw [hk', zpow_mul, zpow_natCast]; group)
    rw [this]
    exact K.mul_mem hyK (K.zpow_mem h3 q)
  refine ⟨⟨rsN p ⟨a, ha 0⟩ fun k i => ⟨_, hx k i⟩, rsN p ⟨b ^ p, hbp⟩ fun k i => ⟨_, hy k i⟩, Fin.elim0,
    ((hFT p Q S.pro U.toSubgroup).2 U.isClosed).2, ?_, ?_⟩, ?_⟩
  · rw [relator_blockTuple]
    apply SubgroupClass.subtype_injective U
    simp only [map_mul, map_inv, map_one, map_descendingProduct, map_commutatorProduct₂, SubgroupClass.subtype_apply]
    rw [← mul_inv_eq_iff_eq_mul.2 (hcj p)]; group
  · intro D _ _ hDp u v w hr
    obtain ⟨u₀, u, rfl⟩ := exists_eq_blockTuple p u
    obtain ⟨v₀, v, rfl⟩ := exists_eq_blockTuple p v
    rw [relator_blockTuple] at hr
    obtain ⟨W, _, _, hW, α, β, ξ, η, H, ev, e1, hH, e2, m1, m2, m3, m4, v1, v2, v3, v4⟩ := exists_eval_conj_generators_eq p D hDp u₀ v₀ u v hr
    obtain ⟨t, ⟨tl, ta, tb, -⟩, -⟩ := S.univ W hW (Fin.cons α ξ) (Fin.cons β η) Fin.elim0 (by rw [relator_eq_commutator_mul_commutatorProduct]; simpa using e1)
    have ta0 : t a = α := ta 0
    have tb0 : t b = β := tb 0
    have ta1 : ∀ i : Fin (g + 1), t (S.a i.succ) = ξ i := fun i => ta i.succ
    have tb1 : ∀ i : Fin (g + 1), t (S.b i.succ) = η i := fun i => tb i.succ
    have tl' : IsLocallyConstant fun x : U => t x := tl.comp_continuous continuous_subtype_val
    have hUH : ∀ x : U, t x ∈ H := key (H.comap (t.comp (SubgroupClass.subtype U))) (tl' H)
      (by simpa [ta0] using m1) (by simpa [tb0] using m2)
      (fun k _ i => by simpa [tb0, ta1] using hH.conj_mem _ (m3 i) (β ^ k))
      (fun k _ i => by simpa [tb0, tb1] using hH.conj_mem _ (m4 i) (β ^ k))
    refine existsUnique_of_exists_of_unique ⟨MonoidHom.mk' (fun x : U => ev (t x)) fun x y => by
      rw [← e2 _ (hUH x), ← map_mul]; rfl, tl'.comp ev, ?_, ?_, fun i => i.elim0⟩ ?_
    · refine (forall_blockTuple_iff p (fun (x : U) d => ev (t x) = d) _ _ _ _).2 ⟨by simpa [ta0] using v1, fun k hk i => ?_⟩
      simpa [tb0, ta1] using v3 k hk i
    · refine (forall_blockTuple_iff p (fun (x : U) d => ev (t x) = d) _ _ _ _).2 ⟨by simpa [tb0] using v2, fun k hk i => ?_⟩
      simpa [tb0, tb1] using v4 k hk i
    · rintro s s' ⟨l, sa, sb, -⟩ ⟨l', sa', sb', -⟩
      rw [forall_blockTuple_iff p (fun x d => s x = d)] at sa sb
      rw [forall_blockTuple_iff p (fun x d => s' x = d)] at sa' sb'
      ext x
      exact key (s.eqLocus s') ((l.prodMk l') {z | z.1 = z.2}) (sa.1.trans sa'.1.symm) (sb.1.trans sb'.1.symm)
        (fun k hk i => (sa.2 k hk i).trans (sa'.2 k hk i).symm) (fun k hk i => (sb.2 k hk i).trans (sb'.2 k hk i).symm) x
  · intro l m
    unfold ProPSurfaceGroup.om
    refine (sum_blockTuple p (fun x y : U => toAdd (l x) * toAdd (m y) - toAdd (l y) * toAdd (m x)) _ _ _ _
      (fun i => toAdd (l (S.a i.succ)) * toAdd (m (S.b i.succ)) - toAdd (l (S.b i.succ)) * toAdd (m (S.a i.succ)))
      (fun k i => by simp)).trans ?_
    rw [Fin.sum_univ_succ (n := g + 1), ← ea, ← eb]
    simp only [map_pow, toAdd_pow, nsmul_eq_mul]
    ring
end ProPGrothendieck.CuspidalExtension
