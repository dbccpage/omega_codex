import Gln.ArtinConjecture.SolubleLayers.SelmerGroups.PoitouTate.Basic
import Gln.ArtinConjecture.SolubleLayers.SelmerGroups.Chebotarev.OpenSubgroups
noncomputable section
namespace ArtinSoluble.Brauer
open PoitouTate₃ Filter

def Gm : Type := Additive Qbˣ
instance : AddCommGroup Gm := inferInstanceAs (AddCommGroup (Additive Qbˣ))
namespace Gm
def val (a : Gm) : Qb := (Additive.toMul a : Qbˣ)
def mk (x : Qb) (h : x ≠ 0) : Gm := Additive.ofMul (Units.mk0 x h)
@[simp] theorem val_mk (x h) : (mk x h).val = x := rfl
@[ext] theorem ext {a b : Gm} (h : a.val = b.val) : a = b := Units.ext h
@[simp] theorem val_ne (a : Gm) : a.val ≠ 0 := Units.ne_zero _
@[simp] theorem val_zero : (0 : Gm).val = 1 := rfl
@[simp] theorem val_add (a b : Gm) : (a + b).val = a.val * b.val := rfl
@[simp] theorem val_nsmul (n : ℕ) (a : Gm) : (n • a).val = a.val ^ n := rfl
@[simp] theorem val_sum {ι : Type} (s : Finset ι) (a : ι → Gm) : (∑ i ∈ s, a i).val = ∏ i ∈ s, (a i).val := by
  induction s using Finset.cons_induction <;> simp [*]
instance : SMul GQ Gm := ⟨fun g a => mk (g a.val) (by simp)⟩
@[simp] theorem val_smul (g : GQ) (a : Gm) : (g • a).val = g a.val := rfl
instance : DistribMulAction GQ Gm where
  one_smul _ := ext rfl
  mul_smul _ _ _ := ext rfl
  smul_zero _ := by ext; simp
  smul_add _ _ _ := by ext; simp
theorem exists_div {n : ℕ} (hn : 0 < n) (a : Gm) : ∃ b, n • b = a := by
  obtain ⟨y, hy⟩ := IsAlgClosed.exists_pow_nat_eq a.val hn
  exact ⟨mk y (ne_zero_pow hn.ne' (hy ▸ a.val_ne)), ext hy⟩
theorem sm (a : Gm) : IsContinuousCochain1 fun g : GQ => g • a :=
  (isContinuousCochain1_of_isLocallyConstant (GQ.isLocallyConstant_apply a.val)).imp fun _ h g j hj => ext (h g j hj)
end Gm

def act (g : GQ) : Gm →+ Gm := DistribSMul.toAddMonoidHom Gm g
@[simp] theorem act_apply (g a) : act g a = g • a := rfl

variable {H N : Subgroup GQ} {c c' c'' : GQ → GQ → Gm} {u : GQ → Gm} {g h k : GQ}

theorem ev_smul {s : Set Gm} (hs : s.Finite) :
    ∀ᶠ W : OpenNormalSubgroup GQ in atBot, ∀ a ∈ s, IsRightInvariantOneCochain W fun g : GQ => g • a :=
  hs.eventually_all.2 fun a _ => a.sm.ev

theorem z2_d (hu : IsContinuousCochain1 u) : Z2 act H (d1 act u) := by
  obtain ⟨W, a, b⟩ := (hu.ev.and (ev_smul hu.isLocallyConstant.range_finite)).exists
  have : IsContinuousCochain2 fun g h : GQ => g • u h := ⟨W, rightInvariantTwoCochain_of_quotient fun _ _ _ _ e e' => by rw [a.eq e']; exact (b _ ⟨_, rfl⟩).eq e⟩
  refine ⟨(this.comp₂ hu.mul (· - ·)).comp₂ hu.fst (· + ·), fun _ _ _ _ _ _ => ?_⟩
  simp only [d2, d1, act_apply, smul_add, smul_sub, mul_smul, mul_assoc]; abel

theorem cyc (z : Z2 act H c) (hg : g ∈ H) (hh : h ∈ H) (hk : k ∈ H) :
    g • c h k + c g (h * k) = c (g * h) k + c g h := by
  rw [← sub_eq_zero, ← z.cyc g hg h hh k hk, d2, act_apply]; abel

def Coh (H : Subgroup GQ) (c c' : GQ → GQ → Gm) : Prop := IsContinuousCoboundary2 act H (c - c')
theorem Coh.symm (h : Coh H c c') : Coh H c' c := by simpa [Coh] using IsContinuousCoboundary2.neg h
theorem Coh.trans (h : Coh H c c') (h' : Coh H c' c'') : Coh H c c'' := by simpa [Coh] using IsContinuousCoboundary2.add h h'
theorem Coh.bd (h : Coh H c c') (h' : IsContinuousCoboundary2 act H c') : IsContinuousCoboundary2 act H c := by simpa using IsContinuousCoboundary2.add h h'
theorem coh_sub (hu : IsContinuousCochain1 u) : Coh H c (c - d1 act u) := ⟨u, hu, by simp⟩

theorem hilbert90 (hu : IsContinuousCochain1 u) (hc : ∀ g ∈ H, ∀ h ∈ H, u (g * h) = g • u h + u g) :
    ∃ m : Gm, ∀ g ∈ H, u g = g • m - m := by
  obtain ⟨W, hW⟩ := hu
  obtain ⟨L, -, hL⟩ := GQ.exists_field (U := W.toSubgroup) W.isOpen
  have : W.toSubgroup.FiniteIndex := Subgroup.finiteIndex_of_finite_quotient
  let Q := H ⧸ W.toSubgroup.subgroupOf H
  have := Fintype.ofFinite Q
  have key : ∀ a b : H, (a : Q) = b ↔ ∀ x ∈ L, (b : GQ) x = (a : GQ) x := fun a b => by
    rw [QuotientGroup.eq, Subgroup.mem_subgroupOf, ← hL, FrobeniusInertiaGalois₂.mem_Gal]
    exact forall₂_congr fun x _ => (a : GQ).symm_apply_eq
  let f : Q → L →* Qb := fun q => ((q.out : GQ) : Qb →* Qb).comp (L.val : L →* Qb)
  have hf : f.Injective := fun a b e => by
    simpa using (key a.out b.out).2 fun x hx => DFunLike.congr_fun e.symm ⟨x, hx⟩
  obtain ⟨x, hx⟩ : ∃ x : L, ∑ q : Q, (u q.out).val * (q.out : GQ) x ≠ 0 := by
    by_contra! h
    exact Gm.val_ne _ (Fintype.linearIndependent_iff.1 ((linearIndependent_monoidHom L Qb).comp f hf)
      (fun q => (u q.out).val) (funext fun x => by simpa [f] using h x) 1)
  refine ⟨-Gm.mk _ hx, fun g hg => ?_⟩
  rw [smul_neg, neg_sub_neg, eq_sub_iff_add_eq]
  ext
  simp only [Gm.val_add, Gm.val_smul, Gm.val_mk, map_sum, Finset.mul_sum]
  refine Fintype.sum_equiv (Equiv.mulLeft ((⟨g, hg⟩ : H) : Q)) _ _ fun q => ?_
  have e : ((⟨g, hg⟩ * q.out : H) : Q) = (Equiv.mulLeft ((⟨g, hg⟩ : H) : Q) q).out := by simp
  rw [(key _ _).1 e x x.2, ← hW.eq (a := g * q.out) (QuotientGroup.eq.2 (Subgroup.mem_subgroupOf.1 (QuotientGroup.eq.1 e))),
    hc g hg _ q.out.2]
  simp; ring

theorem normalise (z : Z2 act H c) (hN : N ≤ H) {W : OpenNormalSubgroup GQ} (hW : H ⊓ W.toSubgroup ≤ N)
    (b : IsContinuousCoboundary2 act N c) : ∃ c', Z2 act H c' ∧ Coh H c c' ∧ ∀ g ∈ H, ∀ n ∈ N, c' g n = 0 := by
  obtain ⟨e, z, he, h0⟩ : ∃ c', Z2 act H c' ∧ Coh H c c' ∧ ∀ g ∈ N, ∀ n ∈ N, c' g n = 0 :=
    let ⟨u, hu, e⟩ := b; ⟨_, z.sub (z2_d hu), coh_sub hu, fun g hg n hn => sub_eq_zero.2 (e g hg n hn)⟩
  obtain ⟨r, hr, hrH, er⟩ := exists_rep H W
  replace er : ∀ g ∈ H, (r g : GQ ⧸ N) = g := fun g hg =>
    QuotientGroup.eq.2 (hW ⟨H.mul_mem (inv_mem (hrH g)) hg, QuotientGroup.eq.1 (er g hg)⟩)
  have hu : IsContinuousCochain1 fun g => -e (r g : GQ ⧸ N).out ((r g : GQ ⧸ N).out⁻¹ * g) := by
    obtain ⟨V, a, b⟩ := ((IsContinuousCochain1.ev ⟨W, hr⟩).and z.sm.ev).exists
    exact ⟨V, fun g j hj => by simp only [a g j hj, ← mul_assoc, b.2 _ _ j hj]⟩
  refine ⟨_, z.sub (z2_d hu), he.trans (coh_sub hu), fun g hg n hn => ?_⟩
  have out : ∀ g : GQ, (g : GQ ⧸ N).out⁻¹ * g ∈ N := fun g => QuotientGroup.eq.1 (QuotientGroup.out_eq' _)
  have := cyc z (inv_mem_iff.1 ((mul_mem_cancel_right hg).1 (hN (out g)))) (hN (out g)) (hN hn)
  rw [h0 _ (out g) n hn, smul_zero, zero_add, mul_inv_cancel_left, mul_assoc] at this
  simp only [Pi.sub_apply, d1, er g hg, er n (hN hn), er _ (mul_mem hg (hN hn)), QuotientGroup.mk_mul_of_mem g hn, this,
    h0 _ (inv_mem_iff.1 ((mul_mem_cancel_right hn).1 (out n))) _ (out n), neg_zero, map_zero]
  abel

theorem congr_right (z : Z2 act H c) (hN : N ≤ H) (h0 : ∀ g ∈ H, ∀ n ∈ N, c g n = 0) (hg : g ∈ H) (hh : h ∈ H)
    (e : h⁻¹ * k ∈ N) : c g k = c g h := by
  simpa [h0 _ hh _ e, h0 _ (mul_mem hg hh) _ e] using cyc z hg hh (hN e)

theorem bd_nsmul (b : IsContinuousCoboundary2 act H c) (n : ℕ) : IsContinuousCoboundary2 act H (n • c) := by
  induction n with
  | zero => rw [zero_smul]; exact .zero
  | succ n ih => rw [succ_nsmul]; exact ih.add b

theorem cores (z : Z2 act H c) (hN : N ≤ H) {W : OpenNormalSubgroup GQ} (hW : H ⊓ W.toSubgroup ≤ N)
    (b : IsContinuousCoboundary2 act N c) : IsContinuousCoboundary2 act H (N.relIndex H • c) := by
  by_cases hi : N.relIndex H = 0
  · rw [hi, zero_smul]; exact .zero
  obtain ⟨e, z, he, h0⟩ := normalise z hN hW b
  have : Fintype (H ⧸ N.subgroupOf H) := Subgroup.fintypeOfIndexNeZero hi
  refine Coh.bd (c' := N.relIndex H • e) (by rw [Coh, ← smul_sub]; exact bd_nsmul he _)
    ⟨fun g => ∑ q : H ⧸ N.subgroupOf H, e g q.out, z.sm.imp fun _ h g j hj => by simp only [h.1 g j hj], fun g hg h hh => ?_⟩
  rw [d1, ← Fintype.sum_equiv (MulAction.toPerm (⟨h, hh⟩ : H)) (fun q : H ⧸ N.subgroupOf H => e g (h * q.out))
    (fun q => e g q.out) fun q => congr_right z hN h0 hg (Subtype.mem _) (Subgroup.mem_subgroupOf.1 (QuotientGroup.eq.1
      ((QuotientGroup.out_eq' _).trans (MulAction.Quotient.mk_smul_out _ (⟨h, hh⟩ : H) q).symm))),
    map_sum, sub_add_eq_add_sub, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  simp [cyc z hg hh, Subgroup.relIndex, Subgroup.index]

theorem inflate (z : Z2 act H c) (hN : N ≤ H) (hn : ∀ g ∈ H, ∀ n ∈ N, g⁻¹ * (n * g) ∈ N) {W : OpenNormalSubgroup GQ}
    (hW : H ⊓ W.toSubgroup ≤ N) (b : IsContinuousCoboundary2 act N c) :
    ∃ c', Z2 act H c' ∧ Coh H c c' ∧ (∀ g ∈ H, ∀ n ∈ N, c' g n = 0) ∧ ∀ g ∈ H, ∀ n ∈ N, c' n g = 0 := by
  obtain ⟨e, z, he, h0⟩ := normalise z hN hW b
  let m := fun g => Classical.epsilon fun m : Gm => ∀ n ∈ N, e n g = n • m - m
  have hm : ∀ g ∈ H, ∀ n ∈ N, e n g = n • m g - m g := fun g hg => Classical.epsilon_spec <|
    hilbert90 (u := (e · g)) (z.sm.imp fun _ h a j hj => congrFun (h.1 a j hj) g) fun a ha b hb => by
      rw [← congr_right z hN h0 (hN ha) hg (hn g hg b hb), cyc z (hN ha) (hN hb) hg, h0 a (hN ha) b hb, add_zero]
  have em : ∀ g ∈ H, ∀ k, g⁻¹ * k ∈ N → m k = m g := fun g hg k hk => congrArg Classical.epsilon <|
    funext fun _ => propext <| forall₂_congr fun n hn => by rw [congr_right z hN h0 (hN hn) hg hk]
  have hu : IsContinuousCochain1 fun g => m g - m 1 := z.sm.imp fun _ h a j hj => by simp only [m, h.2 _ a j hj]
  refine ⟨_, z.sub (z2_d hu), he.trans (coh_sub hu), fun g hg n h => ?_, fun g hg n h => ?_⟩
  · simp [d1, h0 g hg n h, em 1 H.one_mem n (by simpa), em g hg (g * n) (by simpa)]
  · simp [d1, hm g hg n h, em 1 H.one_mem n (by simpa), em g hg _ (hn g hg n h), smul_sub,
      sub_eq_zero.1 ((hm 1 H.one_mem n h).symm.trans (h0 n (hN h) 1 N.one_mem))]

theorem near {W : OpenNormalSubgroup GQ} (hg : g ∈ H ⊔ W.toSubgroup) : ∃ a ∈ H, (g : GQ ⧸ W.toSubgroup) = a := by
  obtain ⟨a, ha, b, hb, rfl⟩ := Subgroup.mem_sup_of_normal_right.1 hg
  exact ⟨a, ha, QuotientGroup.mk_mul_of_mem _ hb⟩

theorem spread1 {P : GQ → Prop} (s : IsContinuousCochain1 P) (h : ∀ g ∈ H, P g) :
    ∀ᶠ W : OpenNormalSubgroup GQ in atBot, ∀ g ∈ H ⊔ W.toSubgroup, P g :=
  s.ev.mono fun _ f _ hg => let ⟨a, ha, e⟩ := near hg; (f.eq e).mpr (h a ha)

theorem spread2 {P : GQ → GQ → Prop} (s : IsContinuousCochain2 P) (h : ∀ g ∈ H, ∀ k ∈ H, P g k) :
    ∀ᶠ W : OpenNormalSubgroup GQ in atBot, ∀ g ∈ H ⊔ W.toSubgroup, ∀ k ∈ H ⊔ W.toSubgroup, P g k :=
  s.ev.mono fun _ f _ hg _ hk => let ⟨a, ha, e⟩ := near hg; let ⟨b, hb, e'⟩ := near hk; (f.eq e e').mpr (h a ha b hb)

theorem spread_bd (s : IsContinuousCochain2 c) (b : IsContinuousCoboundary2 act H c) : ∀ᶠ W : OpenNormalSubgroup GQ in atBot, IsContinuousCoboundary2 act (H ⊔ W.toSubgroup) c :=
  let ⟨u, hu, e⟩ := b; (spread2 (s.comp₂ (z2_d (H := H) hu).sm Eq) e).mono fun _ h => ⟨u, hu, h⟩

theorem spread_le (hN : IsOpen (N : Set GQ)) (h : H ≤ N) : ∀ᶠ W : OpenNormalSubgroup GQ in atBot, H ⊔ W.toSubgroup ≤ N :=
  let ⟨V, hV⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one hN N.one_mem
  (eventually_le_atBot V).mono fun _ hW => sup_le h fun _ hx => hV (hW hx)

theorem isOpen_sup (H : Subgroup GQ) (W : OpenNormalSubgroup GQ) : IsOpen ((H ⊔ W.toSubgroup : Subgroup GQ) : Set GQ) :=
  Subgroup.isOpen_mono le_sup_right W.isOpen

end ArtinSoluble.Brauer
