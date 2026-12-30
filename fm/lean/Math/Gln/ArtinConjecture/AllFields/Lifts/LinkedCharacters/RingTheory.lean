import Gln.ArtinConjecture.AllFields.Lifts.LinkedCharacters.DiamondDivision
import Gln.ArtinConjecture.AllFields.Lifts.LinkedCharacters.Defs
noncomputable section
open scoped Classical
namespace ArtinAllFields.GaloisLifts.LinkedCharacters
open Ideal CyclicPatchedModules LocalRingTheory ArtinSoluble Fld.Lev
variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {F : Fld E} {S : F.Lev} {n : ℕ} {R G : Type} [CommRing R] [CommGroup G] [Fintype G] {v : S.primes}
  {χ : S.Tor (n + 1) →* R} {I K : Ideal R} {L' g x u : R} {τ : v.1.H} {c : Finset (Fin n)} {P Q : S.Tor (n + 1) → Prop}

theorem perm_apply (s) (t : S.Tor n) (i u) : S.proj u (S.perm v s t i) = S.proj u (t (if u = v then s⁻¹ i else i)) := by
  change S.proj u (S.part _ _ * S.part _ _) = S.proj u _
  split_ifs with h <;> simp [proj_part, h]

theorem perm_perm (i j) (t : S.Tor n) : S.perm v (.swap i j) (S.perm v (.swap i j) t) = t := by
  refine funext fun k => S.ext_proj fun u => ?_; by_cases h : u = v <;> simp [perm_apply, h]

theorem incl_self (h) : S.incl v h v = h := S.proj_incl v h

theorem coroot_apply (i j : Fin n) (h) : S.coroot v i j h = S.emb i (S.incl v h) / S.emb j (S.incl v h) := rfl

theorem perm_mul (i j) (t : S.Tor n) : S.perm v (.swap i j) t * S.coroot v i j (S.proj v (t i) / S.proj v (t j)) = t := by
  refine funext fun k => S.ext_proj fun u => ?_
  rw [coroot_apply, Pi.mul_apply, Pi.div_apply, _root_.map_mul, map_div (S.proj u)]
  simp only [perm_apply, Sd.emb_apply, apply_ite (S.proj u)]
  obtain rfl | ne := eq_or_ne u v
  · simp only [if_true, Equiv.swap_inv, Equiv.swap_apply_def]; split_ifs <;> subst_vars <;> simp
  · simp [S.proj_incl_of_ne (Subtype.coe_ne_coe.2 ne), ne]

theorem mem_kill {t} (f : IsOfFinOrder t) (h : P t) : χ t - 1 ∈ kill χ P := subset_span ⟨t, ⟨f, h⟩, rfl⟩
theorem kill_le (h : ∀ t, IsOfFinOrder t → P t → χ t - 1 ∈ I) : kill χ P ≤ I := span_le.2 (Set.image_subset_iff.2 fun t k => h t k.1 k.2)
theorem kill_mono (h : ∀ t, P t → Q t) : kill χ P ≤ kill χ Q := kill_le fun t f k => mem_kill f (h t k)

theorem mk_dvd : Ideal.Quotient.mk K u ∣ Ideal.Quotient.mk K x ↔ x ∈ K ⊔ span {u} := by
  rw [sup_comm, ← mem_quotient_iff_mem_sup, map_span, Set.image_singleton, mem_span_singleton]

theorem sup_eq_of_le {A B : Ideal R} (h : I ⊔ A = I ⊔ B) (le : I ≤ K) : K ⊔ A = K ⊔ B := by rw [← sup_eq_left.2 le, sup_assoc, h, sup_assoc]

theorem div_tors (eI : K ⊔ span {(p : R)} = I) {k : G →* S.Tor (n + 1)} (fl : FlatOver K (χ.comp k))
    (su : ∀ t, IsOfFinOrder t → ∃ g, (k g / t) ^ F.q = 1 ∧ χ (k g) - χ t ∈ K) {e : ℕ} (l : CommGroup.torsion (S.Tor (n + 1)) →* Multiplicative (ZMod (p ^ e)))
    (M : Subgroup _) (ge : (powMonoidHom F.q).ker ≤ M) (le : M ≤ l.ker) (t) (lt : l t = .ofAdd 1) : Div (p ^ e) (kill χ fun _ => True) (I ⊔ AugmentationIdeal₃ fun a : M => χ a.1.1) (χ t - 1) := by
  rw [← eI, show kill χ (fun _ => True) = AugmentationIdeal₃ (χ.comp (CommGroup.torsion _).subtype) from
    le_antisymm (kill_le fun t f _ => subset_span ⟨⟨t, f⟩, rfl⟩) (AI_le_iff_sub_one_mem.2 fun t => mem_kill t.2 trivial)]
  exact div_flat (χ := χ.comp (CommGroup.torsion _).subtype) (k := k.codRestrict (CommGroup.torsion _) fun g => k.isOfFinOrder (isOfFinOrder_of_finite g))
    (by rw [MonoidHom.comp_assoc]; convert fl using 2 <;> rfl) M
    (fun t => (su t t.2).imp fun _ k => ⟨ge (Subtype.ext k.1), k.2⟩) l le lt

namespace Collides
variable (h : Collides χ I L' g v τ c)
include h

theorem fin : IsOfFinOrder τ := orderOf_pos_iff.1 (lt_of_lt_of_le (by have := (q_ne F).pos; positivity) h.big)

theorem coroot_mem {i} (m : i ∈ c) (t) : χ (S.coroot v (Fin.last n) i.castSucc t) - 1 ∈ locus χ I := by
  rw [← neg_mem_iff, neg_sub, coroot_apply, div_eq_mul_inv]
  simpa only [sub_mul, ← χ.map_mul, mul_inv_cancel, χ.map_one] using mul_mem_right (χ (S.emb i.castSucc (S.incl v t))⁻¹) _ (h.coll i m t)

theorem exists_log : ∃ (e : ℕ) (l : CommGroup.torsion (S.Tor (n + 1)) →* Multiplicative (ZMod (p ^ e))), (n + 1) ^ 2 ≤ p ^ e ∧ (∀ t, t ^ F.q = 1 → l t = 1) ∧
    ∀ t (k : ℤ), t.1 (Fin.last n) v = τ ^ k → l t = .ofAdd (k : ZMod _) := by
  have : Finite (Subgroup.zpowers τ) := h.fin.finite_zpowers
  obtain ⟨f, hf⟩ := IsPGroup.iff_orderOf.1 (isPGroup (p := p) (Subgroup.zpowers τ).subtype fun _ k => Subtype.ext k) ⟨τ, Subgroup.mem_zpowers τ⟩
  rw [Subgroup.orderOf_mk] at hf
  obtain ⟨a, -, ha⟩ := F.q_spec
  obtain ⟨e, rfl⟩ := exists_add_of_le ((Nat.pow_le_pow_iff_right (n := a) (m := f) (Fact.out : p.Prime).one_lt).1
    (by rw [← ha, ← hf]; exact (Nat.le_mul_of_pos_right _ (by positivity)).trans h.big))
  rw [pow_add, ← ha] at hf
  obtain ⟨l, hl⟩ : ∃ l : Subgroup.zpowers τ →* Multiplicative (ZMod (p ^ e)), l ⟨τ, Subgroup.mem_zpowers τ⟩ = .ofAdd 1 :=
    ⟨_, monoidHomOfForallMemZpowers_apply_gen (by rintro ⟨_, k, rfl⟩; exact ⟨k, rfl⟩) (by simp [hf, orderOf_ofAdd_eq_addOrderOf])⟩
  let π : S.Tor (n + 1) →* v.1.H := .mk' (· (Fin.last n) v) fun _ _ => rfl
  let ρ := (π.comp (CommGroup.torsion _).subtype).codRestrict (Subgroup.zpowers τ) fun t => h.gen _ (π.isOfFinOrder t.2)
  have key (t) (k : ℤ) (e : (ρ t).1 = τ ^ k) : l (ρ t) = .ofAdd (k : ZMod _) := by
    rw [show ρ t = ⟨τ, Subgroup.mem_zpowers τ⟩ ^ k from Subtype.ext e, map_zpow, hl, ← ofAdd_zsmul, zsmul_one]
  refine ⟨e, l.comp ρ, Nat.le_of_mul_le_mul_left (hf ▸ h.big) (q_ne F).pos, fun t o => ?_, key⟩
  obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.1 (ρ t).2
  refine (key t k hk.symm).trans (congrArg _ ((ZMod.intCast_zmod_eq_zero_iff_dvd ..).2 ?_))
  rw [← mul_dvd_mul_iff_left (Nat.cast_ne_zero.2 (q_ne F).1), ← Nat.cast_mul, ← hf, orderOf_dvd_iff_zpow_eq_one, zpow_mul', hk, zpow_natCast,
    ← Subgroup.coe_pow, ← _root_.map_pow, o, ρ.map_one]; rfl

theorem mem_locus (eI : K ⊔ span {(p : R)} = I) {k : G →* S.Tor (n + 1)} (fl : FlatOver K (χ.comp k))
    (su : ∀ t, IsOfFinOrder t → ∃ g, (k g / t) ^ F.q = 1 ∧ χ (k g) - χ t ∈ K) (m : L' ∈ I) : g ∈ locus χ I := by
  obtain ⟨e, l, big, lq, lk⟩ := h.exists_log
  let o : CommGroup.torsion _ := ⟨S.emb (Fin.last n) (S.incl v τ), ((S.emb _).comp (S.incl v)).toMonoidHom.isOfFinOrder h.fin⟩
  have lo : l o = .ofAdd 1 := by simpa using lk o 1 (show S.proj v (o.1 _) = _ by simp [o, Sd.emb_apply])
  refine sup_le (sup_le_sup_left (AI_le_iff_sub_one_mem.2 fun t : l.ker => mem_kill t.1.2 trivial) I) ((pow_one _).trans_le le_sup_right)
    (Div.prod (s := c) (m := 1) (fun _ _ => div_tors eI fl su l l.ker lq le_rfl o lo) (by have := card_finset_fin_le c; nlinarith only [this, big]) ?_)
  rw [add_comm 1, Finset.prod_const]
  exact sup_le (sup_le_sup (sup_le_sup_left (kill_le fun t f k => sub_one_mem_augmentationIdeal (fun a : l.ker => χ a.1.1) ⟨⟨t, f⟩, by simpa using lk ⟨t, f⟩ 0 (by rwa [zpow_zero])⟩) I)
    ((span_singleton_le_iff_mem _).2 (pow_mem_pow (mem_kill o.2 trivial) _))) ((span_singleton_le_iff_mem _).2 (mem_sup_left (mem_sup_left m))) (h.eq.ge OneModule₂.self_mem)

set_option maxHeartbeats 600000 in
theorem exists_rel {𝔞 A : Ideal R} {t γ a} (ht : t = χ (S.emb (Fin.last n) a) - 1) (eK : 𝔞 ⊔ span {t} = K) (eI : K ⊔ span {(p : R)} = I)
    (uK : ∀ a ∈ S.U, χ (S.emb (Fin.last n) a) - 1 ∈ I) {k : G →* S.Tor (n + 1)} (fl : FlatOver K (χ.comp k))
    (su : ∀ t, IsOfFinOrder t → ∃ g, (k g / t) ^ F.q = 1 ∧ χ (k g) - χ t ∈ K) (eA : A = 𝔞 ⊔ span {(p : R)} ⊔ kill χ (· ^ F.q = 1))
    (sym : ∀ i ∈ c, ∃ s : R →+* R, (∀ r, s (s r) = r) ∧ (∀ t, s (χ t) = χ (S.perm v (.swap (Fin.last n) i.castSucc) t)) ∧ 𝔞 ≤ A.comap s)
    (rel : t * γ ∈ A) (hγ : I ⊔ span {γ} = I ⊔ span {L'}) : ∃ g', t ^ (c.card + 1) * g' ∈ locus χ A ∧ locus χ I ⊔ span {g'} = locus χ I ⊔ span {g} := by
  obtain ⟨e, l, big, lq, lk⟩ := h.exists_log
  replace big : c.card + 1 + c.card ^ 2 ≤ p ^ e := by have := card_finset_fin_le c; nlinarith only [this, big]
  have l1 (t : CommGroup.torsion (S.Tor (n + 1))) (k : S.proj v (t.1 (Fin.last n)) = τ) : l t = .ofAdd 1 := by simpa using lk t 1 (by rwa [zpow_one])
  have dv := div_tors eI fl su l
  choose! s ss sχ sa using sym
  have st (i) (m : i ∈ c) : kill χ (fun _ => True) ≤ (kill χ fun _ => True).comap (s i) := kill_le fun t f _ => by
    rw [mem_comap, map_sub, (s i).map_one, sχ i m]; exact mem_kill ((S.perm v _).toMonoidHom.isOfFinOrder f) trivial
  have sA (i) (m : i ∈ c) : A ≤ A.comap (s i) := eA.le.trans <| sup_le (sup_le (sa i m) (by
    rw [span_singleton_le_iff_mem, mem_comap, map_natCast]; exact eA.ge (mem_sup_left OneModule₂.self_mem))) <| kill_le fun t f k => by
    rw [mem_comap, map_sub, (s i).map_one, sχ i m]
    exact eA.ge (mem_sup_right (mem_kill ((S.perm v _).toMonoidHom.isOfFinOrder f) (by rw [← _root_.map_pow, k, _root_.map_one])))
  have At : A ⊔ span {t} = I ⊔ kill χ (· ^ F.q = 1) := by rw [eA, sup_right_comm, sup_right_comm 𝔞, eK, eI]
  have mul (i) (m : i ∈ c) (a) : s i (χ (S.emb (Fin.last n) a)) * χ (S.coroot v (Fin.last n) i.castSucc (S.proj v a)) = χ (S.emb (Fin.last n) a) := by
    simpa [sχ i m, Sd.emb_apply] using congrArg χ (perm_mul (v := v) (Fin.last n) i.castSucc (S.emb (Fin.last n) a))
  let d (i : Fin n) : CommGroup.torsion _ := ⟨S.coroot v (Fin.last n) i.castSucc τ, (S.coroot v _ _).toMonoidHom.isOfFinOrder h.fin⟩
  have ld (i) := l1 (d i) (by simp [d, coroot_apply, Sd.emb_apply, (Fin.castSucc_lt_last i).ne', incl_self])
  have dm (i) (m : i ∈ c) : χ (d i) - 1 ∈ A ⊔ span {t} ⊔ span {s i t} := by
    obtain ⟨b, hb, (e : S.proj v b = τ)⟩ := h.onto τ
    have u := At.ge (mem_sup_left (uK b hb))
    refine OneModule₂.mem_eq (Ideal.sub_mem _ (mem_sup_left u) (mul_mem_right (χ (d i)) _ (sup_le_sup_right (le_sup_left (a := A)) _ (mem_comap.1 (sup_one_le (sA i m) t u))))) ?_
    have := mul i m b
    rw [e] at this; rw [map_sub, (s i).map_one, sub_mul, this]; ring
  have tm (i) (m : i ∈ c) : s i t ∈ locus χ I := by
    refine OneModule₂.mem_eq (Ideal.sub_mem _ (mem_sup_left (eI.le (mem_sup_left (eK.le OneModule₂.self_mem)))) (mul_mem_left _ (s i t + 1) (h.coroot_mem m (S.proj v a)))) ?_
    rw [ht, map_sub, (s i).map_one, sub_add_cancel, mul_sub, mul i m]; ring
  have D (i) (m : i ∈ c) : Div (p ^ e) (kill χ fun _ => True) (A ⊔ span {t}) (s i t) := .of_mem (k := dm i m) <| by
    rw [At, show kill χ (· ^ F.q = 1) = AugmentationIdeal₃ fun a : (powMonoidHom (α := CommGroup.torsion (S.Tor (n + 1))) F.q).ker => χ a.1.1 from
      le_antisymm (kill_le fun t f k => subset_span ⟨⟨⟨t, f⟩, Subtype.ext k⟩, rfl⟩) (AI_le_iff_sub_one_mem.2 fun t => mem_kill t.1.2 (congrArg Subtype.val t.2))]
    exact dv _ le_rfl lq _ (ld i)
  obtain ⟨g', fac⟩ := exists_factor (t := (s · t)) (𝔱 := kill χ fun _ => True) rel (fun j m => ⟨by simpa only [ss j m] using (D j m).conj (ss j m) (sA j m) (st j m), fun i k ne => by
    have : s j (s i t) = s i t := by
      simp only [ht, map_sub, _root_.map_one, sχ i k, sχ j m]
      refine congrArg (χ · - 1) (.trans ?_ (perm_mul (v := v) (Fin.last n) j.castSucc _))
      simp [perm_apply, Sd.emb_apply, Equiv.swap_apply_def, ne.symm]
    exact this ▸ (D i k).conj (ss j m) (sA j m) (st j m)⟩) big
  refine ⟨g', ?_, ?_⟩
  · have z : (∏ i ∈ c, s i t) * t * g' ∈ locus χ A :=
      OneModule₂.mem_eq (Ideal.sub_mem _ (mem_sup_left rel) (mul_mem_left _ t (sup_le_sup_left (pow_le_self (by omega)) A fac))) (by ring)
    rw [← Quotient.eq_zero_iff_mem] at z ⊢
    rw [← zero_dvd_iff, ← z, pow_succ, ← Finset.prod_const]; simp only [_root_.map_mul, map_prod]
    refine mul_dvd_mul_right (mul_dvd_mul_right (Finset.prod_dvd_prod_of_dvd _ _ fun i m => mk_dvd.2 ?_) _) _
    have : s i t ∈ locus χ A ⊔ span {t} := by rw [locus, sup_right_comm, At]; exact sup_le_sup_right (le_sup_left (a := I)) _ (tm i m)
    simpa only [mem_comap, ss i m] using sup_one_le (K := locus χ A) ((sup_le_sup (sA i m) (st i m)).trans (le_comap_sup _)) t this
  obtain ⟨W, hW⟩ : ∃ W, (I ⊔ AugmentationIdeal₃ fun a : l.ker => χ a.1.1) ⊔ kill χ (fun _ => True) ^ (c.card + 1) = W := ⟨_, rfl⟩
  obtain ⟨⟨w1, w2⟩, w3⟩ := (sup_le_iff.1 hW.le).imp_left sup_le_iff.1
  replace w2 (t) (e : l t = 1) : χ t - 1 ∈ W := AI_le_iff_sub_one_mem.1 w2 ⟨t, e⟩
  let o : CommGroup.torsion _ := ⟨S.emb (Fin.last n) (S.incl v τ), ((S.emb _).comp (S.incl v)).toMonoidHom.isOfFinOrder h.fin⟩
  have lo := l1 o (by simp [o, Sd.emb_apply, incl_self])
  have same {a b} (e : l a = l b) : Ideal.Quotient.mk W (χ a - 1) = Ideal.Quotient.mk W (χ b - 1) := Ideal.Quotient.eq.2 <| by
    simpa [sub_mul, ← _root_.map_mul] using mul_mem_right (χ b) _ (w2 (a / b) (by simp [e]))
  have wA : A ⊔ span {t} ≤ W := At ▸ sup_le w1 (kill_le fun t f k => w2 ⟨t, f⟩ (lq _ (Subtype.ext k)))
  have wX : locus χ I ≤ W ⊔ span {χ o - 1} := sup_le (le_sup_of_le_left w1) <| kill_le fun t f _ => by
    rw [← mk_dvd, same (a := ⟨t, f⟩) (b := o ^ (l ⟨t, f⟩).toAdd.val) (by rw [l.map_pow, lo, ← ofAdd_nsmul]; simp), Subgroup.coe_pow, χ.map_pow]
    exact map_dvd _ (sub_one_dvd_pow_sub_one ..)
  have e1 := (sup_eq_of_le hγ w1).trans (sup_eq_of_le h.eq (sup_le (sup_le w1 (kill_le fun t f k => w2 ⟨t, f⟩ (by simpa using lk ⟨t, f⟩ 0 (by rwa [zpow_zero]))))
    ((span_singleton_le_iff_mem _).2 (w3 (pow_mem_pow (mem_kill o.2 trivial) _)))))
  have e2 : W ⊔ span {(χ o - 1) ^ c.card * g'} = W ⊔ span {γ} := by
    refine le_antisymm ?_ ?_ <;> refine sup_le le_sup_left ?_ <;>
      rw [span_singleton_le_iff_mem, ← mk_dvd, Ideal.Quotient.eq.2 (sup_le (le_sup_left.trans wA) w3 fac), ← Finset.prod_const] <;>
      simp only [_root_.map_mul, map_prod] <;> refine mul_dvd_mul_right (Finset.prod_dvd_prod_of_dvd _ _ fun i m => mk_dvd.2 ?_) _
    exacts [mk_dvd.1 ((mk_dvd.2 (sup_le_sup_right wA _ (dm i m))).trans (same ((ld i).trans lo.symm)).dvd), wX (tm i m)]
  have key {x y} (e : W ⊔ span {(χ o - 1) ^ c.card * x} = W ⊔ span {(χ o - 1) ^ c.card * y}) : locus χ I ⊔ span {x} ≤ locus χ I ⊔ span {y} := by
    refine sup_le le_sup_left ((span_singleton_le_iff_mem _).2 (mem_sup_one.2 ((mem_sup_one.1 (e.le OneModule₂.self_mem)).imp fun z k => ?_)))
    refine sup_le (sup_le_sup_left (AI_le_iff_sub_one_mem.2 fun t : l.ker => mem_kill t.1.2 trivial) I) ((pow_one _).trans_le le_sup_right)
      (Div.prod (s := c) (m := 1) (fun _ _ => dv l.ker lq le_rfl o lo) (by omega) ?_)
    rwa [add_comm 1, hW, Finset.prod_const, mul_sub, ← mul_assoc]
  exact le_antisymm (key (e2.trans e1)) (key (e2.trans e1).symm)

end Collides
end ArtinAllFields.GaloisLifts.LinkedCharacters
