import Gln.ForMathlib.GroupTheory.HerbrandQuotient.Basic

noncomputable section
namespace HerbrandQuotient
open GroupIndex
open scoped Classical

theorem cardH_mul_of_range_of_ker {E W U : Type} [CommGroup E] [CommGroup W] [CommGroup U] [Group.FG E] [Group.FG W]
    [Group.FG U] (n : ℕ) (e : E →* E) (b : W →* W) (a : U →* U) (he : HasPeriod e n) (hb : HasPeriod b n)
    (ha : HasPeriod a n) (g : E →* W) (hg : ∀ x, g (e x) = b (g x)) (hgi : g.range.index ≠ 0)
    (J : g.ker →* U) (hJ : Function.Injective J) (hJi : J.range.index ≠ 0)
    (hJe : ∀ x y : g.ker, (y : E) = e x → J y = a (J x)) :
    cardH0 e n * cardH1 a n * cardH1 b n = cardH1 e n * cardH0 a n * cardH0 b n := by
  let c' := restrictStable b g.range (by rintro _ ⟨x, rfl⟩; exact ⟨e x, hg x⟩)
  let a' := restrictStable e g.ker fun x hx => by rw [MonoidHom.mem_ker, hg, MonoidHom.mem_ker.1 hx, map_one]
  have : Group.FG g.ker := (Group.fg_iff_subgroup_fg _).2 (subgroup_fg_of_commGroup_fg _)
  have : Group.FG g.range := Group.fg_range g
  have hpa' : HasPeriod a' n := he.of_injective (f := g.ker.subtype) Subtype.val_injective (fun _ => rfl)
  have hpc : HasPeriod c' n := hb.of_injective (f := g.range.subtype) Subtype.val_injective (fun _ => rfl)
  have h1' := cardH_mul_of_exact n a' e c' he g.ker.subtype g.rangeRestrict Subtype.val_injective
    g.rangeRestrict_surjective (by rw [Subgroup.range_subtype, MonoidHom.ker_rangeRestrict])
    (fun _ => rfl) (fun x => Subtype.ext (hg x))
  have h2 : cardH0 c' n * cardH1 b n = cardH1 c' n * cardH0 b n := cardH_mul_of_finite_ker_of_index_ne_zero n c' b hpc hb g.range.subtype
    (by rw [Subgroup.ker_subtype]; infer_instance) (by rwa [Subgroup.range_subtype]) (fun _ => rfl)
  have h3 : cardH0 a' n * cardH1 a n = cardH1 a' n * cardH0 a n := cardH_mul_of_finite_ker_of_index_ne_zero n a' a hpa' ha J
    (by rw [(MonoidHom.ker_eq_bot_iff J).2 hJ]; infer_instance) hJi fun x => hJe x _ rfl
  have n1 := (cardH0_ne_zero_and_cardH1_ne_zero a' n hpa').2
  have n2 := (cardH0_ne_zero_and_cardH1_ne_zero c' n hpc).2
  refine mul_right_cancel₀ (mul_ne_zero n1 n2) ?_
  calc cardH0 e n * cardH1 a n * cardH1 b n * (cardH1 a' n * cardH1 c' n)
      = cardH0 e n * cardH1 a' n * cardH1 c' n * (cardH1 a n * cardH1 b n) := by ring
    _ = cardH1 e n * (cardH0 a' n * cardH1 a n) * (cardH0 c' n * cardH1 b n) := by rw [h1']; ring
    _ = cardH1 e n * cardH0 a n * cardH0 b n * (cardH1 a' n * cardH1 c' n) := by rw [h2, h3]; ring

theorem index_range_sup_comap_eq_cardH0 {G M : Type} [CommGroup G] [CommGroup M] (ι : G →* M) (Nm : M →* G) (s : M →* M)
    (n : ℕ) (A : Subgroup M) (hA : A ≤ A.comap s) (hfix : ∀ z, s (ι z) = ι z)
    (hN : ∀ x, ι (Nm x) = normMap s n x) (h4 : ∀ x, s x / x ∈ A → ∃ z, x / ι z ∈ A) :
    (Nm.range ⊔ A.comap ι).index = cardH0 (QuotientGroup.map A A s hA) n := by
  let b : M ⧸ A →* M ⧸ A := QuotientGroup.map A A s hA
  have hb : ∀ x, QuotientGroup.mk' A (s x) = b (QuotientGroup.mk' A x) := fun x => rfl
  let q : G →* M ⧸ A := (QuotientGroup.mk' A).comp ι
  have hqr : q.range = (diffMap b).ker := by
    ext y
    rw [MonoidHom.mem_ker]
    change _ ↔ b y / y = 1
    constructor
    · rintro ⟨z, rfl⟩
      change b (QuotientGroup.mk' A _) / _ = 1
      rw [← hb, hfix]
      exact div_self' _
    · intro h
      obtain ⟨x, rfl⟩ := QuotientGroup.mk'_surjective A y
      rw [← hb, ← map_div, QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff] at h
      obtain ⟨z, hz⟩ := h4 x h
      exact ⟨z, ((QuotientGroup.eq_iff_div_mem).2 hz).symm⟩
  have hqN : ∀ x, q (Nm x) = normMap b n (QuotientGroup.mk' A x) := fun x =>
    (congrArg (QuotientGroup.mk' A) (hN x)).trans (DFunLike.congr_fun (comp_normMap hb n) x)
  have hM : (normMap b n).range.comap q = Nm.range ⊔ A.comap ι := by
    apply le_antisymm
    · rintro z ⟨y, hy⟩
      obtain ⟨x, rfl⟩ := QuotientGroup.mk'_surjective A y
      rw [← hqN] at hy
      rw [← mul_div_cancel (Nm x) z]
      refine Subgroup.mul_mem_sup ⟨x, rfl⟩ ?_
      rw [Subgroup.mem_comap, ← QuotientGroup.eq_one_iff]
      change q (z / Nm x) = 1
      rw [map_div, hy, div_self']
    · refine sup_le ?_ fun z hz => ⟨1, ?_⟩
      · rintro _ ⟨x, rfl⟩
        exact ⟨_, (hqN x).symm⟩
      · rw [map_one]
        exact ((QuotientGroup.eq_one_iff (ι z)).2 hz).symm
  rw [← hM, Subgroup.index_comap, hqr]
  rfl

theorem cardH0_quotient_ne_zero_and_le {M U : Type} [CommGroup M] [CommGroup U] [Group.FG U] (n : ℕ) (S A : Subgroup M)
    [Group.FG S] (s : M →* M) (hs : HasPeriod s n) (hA : A ≤ A.comap s) (e : S →* S) (he : ∀ x, (e x : M) = s x)
    (a : U →* U) (u : U →* M) (hu : Function.Injective u) (ha : ∀ x, u (a x) = s (u x))
    (huS : u.range ≤ S) (hSA : S ⊓ A ≤ u.range) (hidx : (S ⊔ A).index ≠ 0)
    (hrel : A.relIndex u.range ≠ 0) :
    cardH0 (QuotientGroup.map A A s hA) n ≠ 0 ∧
    cardH0 e n * cardH1 a n ≤ cardH1 e n * cardH0 a n * cardH0 (QuotientGroup.map A A s hA) n := by
  have hpe : HasPeriod e n := hs.of_injective (f := S.subtype) Subtype.val_injective he
  have hpa : HasPeriod a n := hs.of_injective hu ha
  let b : M ⧸ A →* M ⧸ A := QuotientGroup.map A A s hA
  have hpb : HasPeriod b n := HasPeriod.of_surjective (f := QuotientGroup.mk' A) (a := s) (QuotientGroup.mk'_surjective A)
    (fun _ => rfl) hs
  let g : S →* M ⧸ A := (QuotientGroup.mk' A).comp S.subtype
  have hg : ∀ x, g (e x) = b (g x) := fun x => congrArg (QuotientGroup.mk' A) (he x)
  have hgr : g.range.index ≠ 0 := by rwa [index_range_mk_comp, Subgroup.range_subtype]
  have : Group.FG (M ⧸ A) := fg_of_subgroup_fg_of_index_ne_zero g.range ((Group.fg_iff_subgroup_fg _).1 (Group.fg_range g)) hgr
  choose j hj using fun x : g.ker => hSA ⟨x.1.2, (QuotientGroup.eq_one_iff _).1 x.2⟩
  let J : g.ker →* U := MonoidHom.mk' j fun x y => hu <| by
    rw [map_mul, hj, hj, hj]
    rfl
  have hJ : Function.Injective J := fun x y h => Subtype.ext (Subtype.ext
    ((hj x).symm.trans ((congrArg u h).trans (hj y))))
  have hJr : J.range.index ≠ 0 := by
    have hle : A.comap u ≤ J.range := fun z hz =>
      ⟨⟨⟨_, huS ⟨z, rfl⟩⟩, (QuotientGroup.eq_one_iff (u z)).2 hz⟩, hu (hj _)⟩
    intro h0
    have h := Nat.eq_zero_of_zero_dvd (h0 ▸ Subgroup.index_dvd_of_le hle)
    rw [Subgroup.index_comap] at h
    exact hrel h
  have key := cardH_mul_of_range_of_ker n e b a hpe hpb hpa g hg hgr J hJ hJr fun x y h => hu <| by
    rw [ha]
    exact (hj y).trans (((congrArg Subtype.val h).trans (he _)).trans (congrArg s (hj x)).symm)
  obtain ⟨hb0, hb1⟩ := cardH0_ne_zero_and_cardH1_ne_zero b n hpb
  exact ⟨hb0, (Nat.le_mul_of_pos_right _ (Nat.pos_of_ne_zero hb1)).trans key.le⟩

end HerbrandQuotient
