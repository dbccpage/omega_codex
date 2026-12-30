import Gln.ForMathlib.GroupTheory.RelIndex

noncomputable section
namespace HerbrandQuotient
open GroupIndex
open scoped Classical

variable {M A B C : Type} [CommGroup M] [CommGroup A] [CommGroup B] [CommGroup C]

def diffMap (σ : M →* M) : M →* M := σ / MonoidHom.id M

def normMap (σ : M →* M) (n : ℕ) : M →* M := ∏ i ∈ Finset.range n, ((show Monoid.End M from σ) ^ i : Monoid.End M)

def cardH0 (σ : M →* M) (n : ℕ) : ℕ := (normMap σ n).range.relIndex (diffMap σ).ker

def cardH1 (σ : M →* M) (n : ℕ) : ℕ := (diffMap σ).range.relIndex (normMap σ n).ker

def HasPeriod (σ : M →* M) (n : ℕ) : Prop := 0 < n ∧ ∀ x, σ^[n] x = x

theorem normMap_apply (σ : M →* M) (n : ℕ) (x : M) : normMap σ n x = ∏ i ∈ Finset.range n, σ^[i] x := by
  refine (MonoidHom.finsetProd_apply _ _ _).trans ?_
  exact Finset.prod_congr rfl fun i _ => congrFun (Monoid.End.coe_pow M σ i) x

theorem diffMap_apply (σ : M →* M) (x : M) : diffMap σ x = σ x / x := rfl

theorem mem_ker_diffMap {σ : M →* M} {x : M} : x ∈ (diffMap σ).ker ↔ σ x = x := by
  rw [MonoidHom.mem_ker, diffMap_apply, div_eq_one]

theorem comp_normMap {f : A →* B} {a : A →* A} {b : B →* B} (h : ∀ x, f (a x) = b (f x)) (n : ℕ) :
    f.comp (normMap a n) = (normMap b n).comp f := by
  ext x
  simp only [MonoidHom.comp_apply, normMap_apply, map_prod, (Function.Semiconj.iterate_right h _).eq]

theorem comp_diffMap {f : A →* B} {a : A →* A} {b : B →* B} (h : ∀ x, f (a x) = b (f x)) :
    f.comp (diffMap a) = (diffMap b).comp f := by
  ext x
  simp only [MonoidHom.comp_apply, diffMap_apply, map_div, h]

theorem apply_normMap {σ : M →* M} {n : ℕ} (h : HasPeriod σ n) (x : M) : σ (normMap σ n x) = normMap σ n x := by
  have e := Finset.prod_range_succ (fun i => σ^[i] x) n
  rw [Finset.prod_range_succ', h.2 x] at e
  simp only [normMap_apply, map_prod]
  simp only [Function.iterate_zero, id_eq] at e
  rw [← mul_right_cancel e]
  exact Finset.prod_congr rfl fun i _ => (Function.iterate_succ_apply' _ _ _).symm

theorem normMap_apply_apply {σ : M →* M} {n : ℕ} (h : HasPeriod σ n) (x : M) : normMap σ n (σ x) = normMap σ n x := by
  have := DFunLike.congr_fun (comp_normMap (f := σ) (a := σ) (b := σ) (fun _ => rfl) n) x
  exact this.symm.trans (apply_normMap h x)

theorem range_normMap_le_ker_diffMap {σ : M →* M} {n : ℕ} (h : HasPeriod σ n) : (normMap σ n).range ≤ (diffMap σ).ker := by
  rintro _ ⟨x, rfl⟩
  exact mem_ker_diffMap.2 (apply_normMap h x)

theorem range_diffMap_le_ker_normMap {σ : M →* M} {n : ℕ} (h : HasPeriod σ n) : (diffMap σ).range ≤ (normMap σ n).ker := by
  rintro _ ⟨x, rfl⟩
  rw [MonoidHom.mem_ker, diffMap_apply, map_div, normMap_apply_apply h, div_self']

theorem cardH0_ne_zero_and_cardH1_ne_zero [Group.FG M] (σ : M →* M) (n : ℕ) (h : HasPeriod σ n) : cardH0 σ n ≠ 0 ∧ cardH1 σ n ≠ 0 := by
  refine ⟨relIndex_ne_zero_of_pow_mem h.1.ne' fun x hx => ⟨x, ?_⟩, relIndex_ne_zero_of_pow_mem h.1.ne' fun x hx => ?_⟩
  · rw [normMap_apply, Finset.prod_congr rfl fun i _ => Function.iterate_fixed (mem_ker_diffMap.1 hx) i]
    simp
  · have e : x ^ n = ∏ i ∈ Finset.range n, (σ^[i] x / x)⁻¹ := by
      rw [Finset.prod_inv_distrib, Finset.prod_div_distrib, ← normMap_apply, MonoidHom.mem_ker.1 hx]
      simp
    rw [e]
    refine prod_mem fun i _ => inv_mem ?_
    clear * -
    induction i with
    | zero => simp
    | succ i ih =>
      rw [Function.iterate_succ_apply', ← div_mul_div_cancel (σ (σ^[i] x)) (σ^[i] x) x]
      exact mul_mem ⟨σ^[i] x, rfl⟩ ih

theorem cardH0_eq_cardH1_of_finite [Finite M] (σ : M →* M) (n : ℕ) (h : HasPeriod σ n) : cardH0 σ n = cardH1 σ n := by
  have p := card_mul_relIndex (range_normMap_le_ker_diffMap h)
  have q := card_mul_relIndex (range_diffMap_le_ker_normMap h)
  have e := card_ker_mul_card_range (normMap σ n)
  rw [← card_ker_mul_card_range (diffMap σ), ← p, ← q] at e
  refine Nat.eq_of_mul_eq_mul_left
    (Nat.mul_pos (Nat.card_pos (α := (normMap σ n).range)) (Nat.card_pos (α := (diffMap σ).range))) ?_
  unfold cardH0 cardH1
  linarith [e]

theorem relIndex_map_mul_relIndex_comap (D N : M →* M) (F : Subgroup M) (h : N.range ≤ D.ker) (hN : F.map N ≤ F) (hD : F.map D ≤ F) :
    (F.map N).relIndex (F ⊓ D.ker) * (N.range ⊔ F).relIndex (F.comap D)
      = N.range.relIndex D.ker * (F.map N).relIndex (N.range ⊓ F) * (F.map D).relIndex (D.range ⊓ F) := by
  have e1 : (F.map N).relIndex (F ⊓ D.ker)
      = (F.map N).relIndex (N.range ⊓ F) * N.range.relIndex (F ⊓ D.ker) := by
    rw [← Subgroup.inf_relIndex_right N.range (F ⊓ D.ker), show N.range ⊓ (F ⊓ D.ker) = N.range ⊓ F by
      rw [inf_left_comm, inf_eq_left.2 h, inf_comm], Subgroup.relIndex_mul_relIndex]
    · exact le_inf (Subgroup.map_le_range _ _) hN
    · exact le_inf inf_le_right (inf_le_left.trans h)
  have e2 : N.range.relIndex D.ker
      = N.range.relIndex (F ⊓ D.ker) * (N.range ⊔ F ⊓ D.ker).relIndex D.ker := by
    rw [← Subgroup.relIndex_sup_left (K := N.range) (H := F ⊓ D.ker), Subgroup.relIndex_mul_relIndex]
    · exact le_sup_left
    · exact sup_le h inf_le_right
  have hc : F ≤ F.comap D := Subgroup.map_le_iff_le_comap.1 hD
  have e3 : (N.range ⊔ F).relIndex (F.comap D)
      = (N.range ⊔ F ⊓ D.ker).relIndex D.ker * (F.map D).relIndex (D.range ⊓ F) := by
    have a : (F.map D).relIndex (D.range ⊓ F) = (F ⊔ D.ker).relIndex (F.comap D) := by
      rw [← Subgroup.map_comap_eq, Subgroup.relIndex_map_map,
        sup_eq_left.2 (Subgroup.ker_le_comap D F)]
    rw [a, ← sup_inf_assoc_of_le F h, Subgroup.inf_relIndex_right,
      ← Subgroup.relIndex_sup_left (K := N.range ⊔ F) (H := D.ker),
      show F ⊔ D.ker = N.range ⊔ F ⊔ D.ker by rw [sup_comm N.range, sup_assoc, sup_eq_right.2 h],
      Subgroup.relIndex_mul_relIndex]
    · exact le_sup_left
    · exact sup_le (sup_le (h.trans (Subgroup.ker_le_comap D F)) hc) (Subgroup.ker_le_comap D F)
  rw [e1, e2, e3]
  ring

theorem map_range_and_map_ker_of_injective {f : A →* B} {α : A →* A} {β : B →* B} (hf : Function.Injective f)
    (h : f.comp α = β.comp f) : α.range.map f = f.range.map β ∧ α.ker.map f = f.range ⊓ β.ker := by
  refine ⟨?_, ?_⟩
  · rw [← MonoidHom.range_comp, ← MonoidHom.range_comp, h]
  · have e : α.ker = β.ker.comap f := by
      rw [MonoidHom.comap_ker, ← h]
      ext x
      simp [MonoidHom.mem_ker, map_eq_one_iff f hf]
    rw [e, Subgroup.map_comap_eq]

theorem comap_range_and_comap_ker_of_surjective {g : B →* C} {α : B →* B} {β : C →* C} (hg : Function.Surjective g)
    (h : g.comp α = β.comp g) : β.range.comap g = α.range ⊔ g.ker ∧ β.ker.comap g = g.ker.comap α := by
  refine ⟨?_, ?_⟩
  · rw [← Subgroup.comap_map_eq, ← MonoidHom.range_comp, h, MonoidHom.range_comp,
      MonoidHom.range_eq_top.2 hg, ← MonoidHom.range_eq_map]
  · rw [MonoidHom.comap_ker, MonoidHom.comap_ker, h]

theorem cardH_mul_of_exact (n : ℕ) (a : A →* A) (b : B →* B) (c : C →* C) (hb : HasPeriod b n) (f : A →* B) (g : B →* C)
    (hf : Function.Injective f) (hg : Function.Surjective g) (hfg : f.range = g.ker)
    (h1f : ∀ x, f (a x) = b (f x)) (h1g : ∀ x, g (b x) = c (g x)) :
    cardH0 b n * cardH1 a n * cardH1 c n = cardH1 b n * cardH0 a n * cardH0 c n := by
  obtain ⟨n1, n2⟩ := map_range_and_map_ker_of_injective hf (comp_normMap h1f n)
  obtain ⟨d1, d2⟩ := map_range_and_map_ker_of_injective hf (comp_diffMap h1f)
  obtain ⟨n3, n4⟩ := comap_range_and_comap_ker_of_surjective hg (comp_normMap h1g n)
  obtain ⟨d3, d4⟩ := comap_range_and_comap_ker_of_surjective hg (comp_diffMap h1g)
  rw [← hfg] at n3 n4 d3 d4
  have iN : f.range.map (normMap b n) ≤ f.range := n1 ▸ Subgroup.map_le_range _ _
  have iD : f.range.map (diffMap b) ≤ f.range := d1 ▸ Subgroup.map_le_range _ _
  have p := relIndex_map_mul_relIndex_comap (diffMap b) (normMap b n) f.range (range_normMap_le_ker_diffMap hb) iN iD
  have q := relIndex_map_mul_relIndex_comap (normMap b n) (diffMap b) f.range (range_diffMap_le_ker_normMap hb) iD iN
  have a0 : cardH0 a n = (f.range.map (normMap b n)).relIndex (f.range ⊓ (diffMap b).ker) := by
    rw [← n1, ← d2, Subgroup.relIndex_map_map_of_injective _ _ hf]; rfl
  have a1 : cardH1 a n = (f.range.map (diffMap b)).relIndex (f.range ⊓ (normMap b n).ker) := by
    rw [← d1, ← n2, Subgroup.relIndex_map_map_of_injective _ _ hf]; rfl
  have c0 : cardH0 c n = ((normMap b n).range ⊔ f.range).relIndex (f.range.comap (diffMap b)) := by
    rw [← n3, ← d4, Subgroup.relIndex_comap, Subgroup.map_comap_eq_self_of_surjective hg]; rfl
  have c1 : cardH1 c n = ((diffMap b).range ⊔ f.range).relIndex (f.range.comap (normMap b n)) := by
    rw [← d3, ← n4, Subgroup.relIndex_comap, Subgroup.map_comap_eq_self_of_surjective hg]; rfl
  rw [mul_assoc, mul_assoc, a0, a1, c0, c1, p, q]
  unfold cardH0 cardH1
  ring

theorem HasPeriod.of_injective {f : A →* B} {a : A →* A} {b : B →* B} {n : ℕ} (hb : HasPeriod b n)
    (hf : Function.Injective f) (h : ∀ x, f (a x) = b (f x)) : HasPeriod a n :=
  ⟨hb.1, fun x => hf (by rw [Function.Semiconj.iterate_right h, hb.2])⟩

theorem HasPeriod.of_surjective {f : A →* B} {a : A →* A} {b : B →* B} (hf : Function.Surjective f)
    (h : ∀ x, f (a x) = b (f x)) {n : ℕ} (ha : HasPeriod a n) : HasPeriod b n :=
  ⟨ha.1, fun y => by obtain ⟨x, rfl⟩ := hf y; rw [← Function.Semiconj.iterate_right h, ha.2]⟩

def restrictStable (σ : M →* M) (H : Subgroup M) (h : ∀ x ∈ H, σ x ∈ H) : H →* H :=
  MonoidHom.restrict (M' := H.toSubmonoid) (N' := H.toSubmonoid) h

theorem cardH_mul_of_finite_ker_of_index_ne_zero [Group.FG B] (n : ℕ) (a : A →* A) (b : B →* B) (ha : HasPeriod a n) (hb : HasPeriod b n)
    (f : A →* B) (hk : Finite f.ker) (hr : f.range.index ≠ 0) (hf : ∀ x, f (a x) = b (f x)) :
    cardH0 a n * cardH1 b n = cardH1 a n * cardH0 b n := by
  let k := restrictStable a f.ker fun x hx => by rw [MonoidHom.mem_ker, hf, MonoidHom.mem_ker.1 hx, map_one]
  have hR : ∀ x ∈ f.range, b x ∈ f.range := by
    rintro _ ⟨x, rfl⟩
    exact ⟨a x, hf x⟩
  let r := restrictStable b f.range hR
  have hkp : HasPeriod k n := HasPeriod.of_injective ha Subtype.val_injective (f := f.ker.subtype) fun _ => rfl
  have hrp : HasPeriod r n := HasPeriod.of_injective hb Subtype.val_injective (f := f.range.subtype) fun _ => rfl
  have : Group.FG f.range := (Group.fg_iff_subgroup_fg _).2 (subgroup_fg_of_commGroup_fg _)
  have e := cardH_mul_of_exact n k a r ha f.ker.subtype f.rangeRestrict Subtype.val_injective
    f.rangeRestrict_surjective (by rw [Subgroup.range_subtype, MonoidHom.ker_rangeRestrict])
    (fun _ => rfl) (fun x => Subtype.ext (hf x))
  let c := QuotientGroup.map f.range f.range b hR
  have hcc : ∀ x, QuotientGroup.mk' f.range (b x) = c (QuotientGroup.mk' f.range x) := fun _ => rfl
  have hcp : HasPeriod c n := hb.of_surjective (QuotientGroup.mk'_surjective _) hcc
  have : Finite (B ⧸ f.range) := Nat.finite_of_card_ne_zero hr
  have e' := cardH_mul_of_exact n r b c hb f.range.subtype (QuotientGroup.mk' f.range) Subtype.val_injective
    (QuotientGroup.mk'_surjective _) (by rw [Subgroup.range_subtype, QuotientGroup.ker_mk'])
    (fun _ => rfl) hcc
  rw [cardH0_eq_cardH1_of_finite k n hkp] at e
  rw [cardH0_eq_cardH1_of_finite c n hcp] at e'
  have nk : cardH1 k n ≠ 0 := (cardH0_ne_zero_and_cardH1_ne_zero k n hkp).2
  have nc : cardH1 c n ≠ 0 := (cardH0_ne_zero_and_cardH1_ne_zero c n hcp).2
  obtain ⟨nr0, nr1⟩ := cardH0_ne_zero_and_cardH1_ne_zero r n hrp
  refine Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero (mul_ne_zero (mul_ne_zero nk nc) (mul_ne_zero nr0 nr1))) ?_
  linear_combination (cardH1 b n * cardH0 r n * cardH1 c n) * e - (cardH1 a n * cardH1 k n * cardH0 r n) * e'

theorem cardH_prodMap (n : ℕ) (a : A →* A) (b : B →* B) :
    cardH0 (a.prodMap b) n = cardH0 a n * cardH0 b n ∧ cardH1 (a.prodMap b) n = cardH1 a n * cardH1 b n := by
  have eN : normMap (a.prodMap b) n = (normMap a n).prodMap (normMap b n) := by
    refine MonoidHom.ext fun x => Prod.ext ?_ ?_ <;>
      simp only [normMap_apply, MonoidHom.coe_prodMap, Prod.map, Prod.fst_prod, Prod.snd_prod] <;>
      exact Finset.prod_congr rfl fun i _ => by rw [Prod.map_iterate]; rfl
  have eD : diffMap (a.prodMap b) = (diffMap a).prodMap (diffMap b) := rfl
  unfold cardH0 cardH1
  rw [eN, eD, MonoidHom.range_prodMap, MonoidHom.range_prodMap, MonoidHom.ker_prodMap,
    MonoidHom.ker_prodMap, relIndex_prod_prod, relIndex_prod_prod]
  exact ⟨rfl, rfl⟩

theorem cardH_id_int (n : ℕ) (hn : 0 < n) :
    cardH0 (MonoidHom.id (Multiplicative ℤ)) n = n ∧ cardH1 (MonoidHom.id (Multiplicative ℤ)) n = 1 := by
  have hD1 : diffMap (MonoidHom.id (Multiplicative ℤ)) = 1 := div_self' _
  have hN1 : ∀ x, normMap (MonoidHom.id (Multiplicative ℤ)) n x = x ^ n := by
    intro x
    have h1 : (show Monoid.End (Multiplicative ℤ) from MonoidHom.id (Multiplicative ℤ)) = 1 := rfl
    simp only [normMap, h1, one_pow]
    refine (MonoidHom.finsetProd_apply _ _ _).trans ?_
    exact (Finset.prod_const x).trans (by rw [Finset.card_range])
  unfold cardH0 cardH1
  rw [hD1, MonoidHom.ker_one, MonoidHom.range_one, Subgroup.relIndex_top_right,
    Subgroup.relIndex_bot_left]
  constructor
  · rw [show normMap _ n = powMonoidHom n from MonoidHom.ext hN1]
    exact (AddSubgroup.index_range_nsmul ℤ n).trans (by simp)
  · rw [Nat.card_eq_one_iff_unique]
    refine ⟨⟨fun x y => Subtype.ext ?_⟩, ⟨1⟩⟩
    have key : ∀ z : (normMap (MonoidHom.id (Multiplicative ℤ)) n).ker, (z : Multiplicative ℤ) = 1 := by
      rintro ⟨z, hz⟩
      rw [MonoidHom.mem_ker, hN1] at hz
      exact (pow_eq_one_iff_left hn.ne').1 hz
    rw [key x, key y]

end HerbrandQuotient
