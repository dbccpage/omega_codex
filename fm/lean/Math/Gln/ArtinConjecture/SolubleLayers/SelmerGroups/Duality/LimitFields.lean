import Gln.ArtinConjecture.SolubleLayers.SelmerGroups.PoitouTate.CocycleComparison
import Gln.ArtinConjecture.SolubleLayers.SelmerGroups.LocalCohomology.UnramifiedComplex
namespace ArtinSoluble.Dual
open DiscreteCohomology
open PoitouTate₃ hiding Z1 Z2 IsDual
variable {p : ℕ} [Fact p.Prime] {K : LimitField p} {R R' M M' A A' : Type} [Ring R] [Ring R']
  [AddCommGroup M] [Module R M] [AddCommGroup M'] [Module R' M'] [AddCommGroup A] [AddCommGroup A']
  {ρ α : Representation R K.toSubgroup M} {ρ' : Representation R' K.toSubgroup M'} {B : M →+ M' →+ A}
  {w : Place p} {S : Set (Place p)} {ι : Type} [Fintype ι] {v : ι → Place p} {q : Marked p}
  {c c' : K.toSubgroup → K.toSubgroup → M} {h k : K.toSubgroup → M} {h' k' : K.toSubgroup → M'}

theorem exists_dual (hρ : IsFin p ρ) {n : ℕ} (hn : ∀ m : M, p ^ n • m = 0) :
    ∃ ρ' : Representation ℤ K.toSubgroup (M →+ ZMod (p ^ n)), IsDual ρ ρ' AddMonoidHom.eval := by
  have := hρ.1
  have t := IsTorsionKilledByPow.zmod (p := p) n
  obtain ⟨U, hU⟩ := hρ.2.trivialOn
  obtain ⟨N, hN⟩ := (ev_tw t).exists
  let τ := twist K.toSubgroup t
  refine ⟨⟨⟨fun g => (AddMonoidHom.mk' (fun f : M →+ ZMod (p ^ n) => (τ g).toAddMonoidHom.comp (f.comp (ρ g⁻¹).toAddMonoidHom))
    fun _ _ => by ext; simp).toIntLinearMap, by ext; simp⟩, fun _ _ => by ext; simp⟩, ⟨t, fun g x y => ?_⟩, hρ,
    ⟨DFunLike.finite _, fun f => ⟨U ⊓ N, fun g hg => AddMonoidHom.ext fun m => ?_⟩, t.imp fun _ h f => AddMonoidHom.ext fun _ => h _⟩,
    inferInstance, eq_zero_of_hom hn, fun _ h => AddMonoidHom.ext h⟩
  · exact congrArg (fun x => τ g (y x)) (ρ.inv_self_apply g x)
  · exact (hN g hg.2 _).trans (congrArg f (hU g⁻¹ (U.inv_mem hg.1) m))

theorem inv_congr (e : ∀ a b : K.toSubgroup, (a : 𝔾 p) ∈ w.D → (b : 𝔾 p) ∈ w.D → c a b = c' a b) :
    inv w c = inv w c' := by
  unfold inv ext2
  congr 2; ext C
  exact and_congr_right fun _ => forall₄_congr fun a b ha hb => by rw [e a b ha hb]

theorem inv_map (hα : IsTwist α) (hA : IsTorsionKilledByPow p A) (f : M →+ A) (hc : c ∈ Z2 α w.D) :
    inv w (fun a b => f (c a b)) = f (inv w c) := by
  obtain ⟨C, e, z⟩ := exists_z2 rfl hα.ag hc
  rw [e.inv hα.1 z, (e.comp f).inv hA (z.map f fun _ _ => map_pmul hα.1 hA f _), limitLocalInvariant_map hα.1 hA f z]

theorem inv_add (hα : IsTwist α) (hc : c ∈ Z2 α w.D) (hc' : c' ∈ Z2 α w.D) :
    inv w (c + c') = inv w c + inv w c' := by
  obtain ⟨C, e, z⟩ := exists_z2 rfl hα.ag hc
  obtain ⟨C', e', z'⟩ := exists_z2 rfl hα.ag hc'
  rw [e.inv hα.1 z, e'.inv hα.1 z', ← (isInvL K w).add hα.1 z z']
  exact (e.comp₂ e' (· + ·)).inv hα.1 (z.add z')

theorem inv_eq_zero_iff (hα : IsTwist α) (hc : c ∈ Z2 α w.D) : inv w c = 0 ↔ c ∈ B2 α w.D := by
  obtain ⟨C, e, z⟩ := exists_z2 rfl hα.ag hc
  rw [e.inv hα.1 z, b2_iff rfl hα.ag e, (isInvL K w).eq_zero hα.1 z]

theorem inv_surj (hα : IsTwist α) (w : Place p) (x : M) : ∃ c ∈ Z2 α w.D, inv w c = x := by
  obtain ⟨C, z, h⟩ := (isInvL K w).surj hα.1 x
  exact ⟨_, (z2_iff rfl hα.ag z.1.e2).2 z, (z.1.e2.inv hα.1 z).trans h⟩

theorem inv_res (hα : IsTwist α) {L : LimitField p} (hL : L.toSubgroup ≤ K.toSubgroup) (hc : c ∈ Z2 α w.D) :
    inv w (fun a b => c (Subgroup.inclusion hL a) (Subgroup.inclusion hL b)) =
      L.toSubgroup.relIndex (w.D ⊓ K) • inv w c := by
  obtain ⟨C, e, z⟩ := exists_z2 rfl hα.ag hc
  rw [e.inv hα.1 z, ← limitLocalInvariant_res hL hα.1 z]
  exact E2.inv ⟨e.1, fun a b => e.2 (Subgroup.inclusion hL a) (Subgroup.inclusion hL b)⟩ hα.1 (z.mono (inf_le_inf_left _ hL))

theorem mem_B2_of_degree (hα : IsTwist α) (L : LimitField p)
    (hL : ∀ x : M, L.toSubgroup.relIndex (w.D ⊓ K) • x = 0) (hc : c ∈ Z2 α w.D) : c ∈ B2 α (w.D ⊓ L) := by
  obtain ⟨C, e, z⟩ := exists_z2 rfl hα.ag hc
  refine (b2_iff (inf_assoc _ _ _) hα.ag ⟨e.1, fun a b ha hb => e.2 a b ha.1 hb.1⟩).2 (((isInvL (L ⊓ K) w).eq_zero hα.1 (z.mono fun _ h => ⟨h.1, h.2.2⟩)).1 ?_)
  rw [limitLocalInvariant_res (L := L ⊓ K) (fun _ h => h.2) hα.1 z, ← hL (limitLocalInvariant K w M C)]
  exact congrArg (fun H : Subgroup ↥(w.D ⊓ K.toSubgroup) => H.index • limitLocalInvariant K w M C) (Subgroup.ext fun x => and_iff_left x.2.2)

theorem inv_deep (hα : IsTwist α) (hq : q.IsDeep K) (hu : q.w.I ≤ K) (hc : c ∈ Z2 α q.w.D)
    {τ φ : K.toSubgroup} (hτ : ↑τ = q.τ) (hφ : ↑φ = q.φ) :
    pmul (q.w.tame q.τ) (inv q.w c) = c τ φ - c φ τ := by
  obtain ⟨C, e, z⟩ := exists_z2 rfl hα.ag hc
  have a : ↑τ ∈ q.w.D := hτ ▸ q.w.I_le_D hq.isTau.1.1
  have b : ↑φ ∈ q.w.D := hφ ▸ hq.isFrob.mem_D
  rw [e.inv hα.1 z, limitLocalInvariant_of_isDeep hq hu hα.1 z, ← e.2 τ φ a b, ← e.2 φ τ b a, hτ, hφ]

theorem IsTwist.isSmooth (hα : IsTwist α) : Smooth α := fun m =>
  (ev_tw hα.1).exists.imp fun _ h g hg => (hα.2 g m).trans (h g hg m)

theorem trace_add (hM : IsTorsionKilledByPow p M) (hc : c ∈ Z2 ρ w.D) (hc' : c' ∈ Z2 ρ w.D) :
    trace ρ w (c + c') = trace ρ w c + trace ρ w c' := by
  rw [trace, trace, trace, ← inv_add (isTwist_twist _ _) (z2_mkQ hM hc) (z2_mkQ hM hc')]
  exact inv_congr fun a b _ _ => map_add _ _ _

theorem inv_of_trace (hM : IsTorsionKilledByPow p M) (hA : IsTorsionKilledByPow p A) (f : M →+ A)
    (hf : ∀ g : K.toSubgroup, (g : 𝔾 p) ∈ w.D → ∀ m, f (ρ g m) = pmul (eps p g : ℤ_[p]) (f m)) (hc : c ∈ Z2 ρ w.D) {m : M}
    (hm : trace ρ w c = (coinvRel ρ w).mkQ m) : inv w (fun a b => f (c a b)) = f m := by
  let F : M ⧸ coinvRel ρ w →+ A := QuotientAddGroup.lift (coinvRel ρ w).toAddSubgroup f fun x hx =>
    coinv_induction (P := (f · = 0)) hM (fun x y a b => by rw [map_add, a, b, add_zero])
      (fun g m hg => by rw [map_sub, hf g hg, map_pmul hM hA, sub_self]) hx
  exact (inv_map (isTwist_twist _ _) hA F (z2_mkQ hM hc)).trans (congrArg F hm)

theorem trace_map (hM : IsTorsionKilledByPow p M) (hM' : IsTorsionKilledByPow p M') (f : M →+ M')
    (hf : ∀ g : K.toSubgroup, (g : 𝔾 p) ∈ w.D → ∀ m, f (ρ g m) = ρ' g (f m)) (hc : c ∈ Z2 ρ w.D) {m : M}
    (hm : trace ρ w c = (coinvRel ρ w).mkQ m) :
    trace ρ' w (fun a b => f (c a b)) = (coinvRel ρ' w).mkQ (f m) :=
  inv_of_trace hM (hM'.quot _) ((coinvRel ρ' w).mkQ.toAddMonoidHom.comp f)
    (fun g hg m => (congrArg (coinvRel ρ' w).mkQ (hf g hg m)).trans (mkQ_equiv hM' g hg _)) hc hm

theorem trace_eq_zero_iff (hρ : Smooth ρ) (hM : IsTorsionKilledByPow p M) (hc : c ∈ Z2 ρ w.D) :
    trace ρ w c = 0 ↔ c ∈ B2 ρ w.D := by
  refine ⟨fun h => ?_, fun h => (inv_eq_zero_iff (isTwist_twist _ _) (z2_mkQ hM hc)).2
    (b2_map h (coinvRel ρ w).mkQ.toAddMonoidHom (mkQ_equiv hM))⟩
  obtain ⟨C, e⟩ := exists_e2 hc.1
  obtain ⟨N, σ, l, fin, hσ⟩ := exists_fin hρ hM e.1.finite
  obtain ⟨d, sd, hd⟩ : ∃ d : K.toSubgroup → K.toSubgroup → N, SmoothOn₂ w.D d ∧ ∀ a b : K.toSubgroup, ↑a ∈ w.D → ↑b ∈ w.D → c a b = d a b :=
    ⟨fun a b => ⟨C a b, l ⟨(a, b), rfl⟩⟩, (e.1.e2 (H := w.D) (K := K.toSubgroup)).smooth.imp fun _ h a b u v ha hb hu hv x y =>
      Subtype.ext (h a b u v ha hb hu hv x y), fun a b ha hb => (e.2 a b ha hb).symm⟩
  have z : d ∈ Z2 σ w.D := ⟨sd, fun a b g ha hb hg => Subtype.ext <| by
    simpa only [AddSubgroup.coe_add, hσ, hd a b ha hb, hd b g hb hg, hd (a * b) g (w.D.mul_mem ha hb) hg,
      hd a (b * g) ha (w.D.mul_mem hb hg)] using hc.2 a b g ha hb hg⟩
  obtain ⟨m, hm⟩ := Submodule.mkQ_surjective _ (trace σ w d)
  have : (m : M) ∈ coinvRel ρ w := (Submodule.Quotient.mk_eq_zero _).1 <|
    (trace_map fin.3 hM N.subtype (fun g _ => hσ g) z hm.symm).symm.trans <|
      (inv_congr fun a b ha hb => congrArg (coinvRel ρ w).mkQ (hd a b ha hb).symm).trans h
  obtain ⟨s, hs, k⟩ := coinv_induction (P := fun x => ∃ s : Set M, s.Finite ∧ ∀ (N : AddSubgroup M) (σ : Representation ℤ K.toSubgroup N),
      s ⊆ N → (∀ g m, (σ g m : M) = ρ g m) → ∃ y ∈ coinvRel σ w, (y : M) = x) hM
    (fun x y ⟨s, hs, a⟩ ⟨t, ht, b⟩ => ⟨_, hs.union ht, fun N σ l h => by
      obtain ⟨x, hx, rfl⟩ := a N σ (fun _ h => l (.inl h)) h
      obtain ⟨y, hy, rfl⟩ := b N σ (fun _ h => l (.inr h)) h
      exact ⟨_, add_mem hx hy, rfl⟩⟩)
    (fun g m hg => ⟨_, Set.finite_singleton m, fun N σ l h => ⟨_, Submodule.subset_span ⟨g, ⟨m, l rfl⟩, hg, rfl⟩,
      congrArg₂ (· - ·) (h _ _) (map_pmul (hM.sub N) hM N.subtype _ _)⟩⟩) this
  obtain ⟨N', σ', l', fin', hσ'⟩ := exists_fin hρ hM (hs.union (Set.finite_coe_iff (s := (N : Set M)).1 fin.1))
  let j : N →+ N' := AddSubgroup.inclusion fun _ h => l' (.inr h)
  have hj : ∀ g : K.toSubgroup, ↑g ∈ w.D → ∀ m, j (σ g m) = σ' g (j m) := fun g _ m => Subtype.ext ((hσ g m).trans (hσ' g (j m)).symm)
  have z' := z2_map z j hj
  obtain ⟨y, hy, e'⟩ := k N' σ' (fun _ h => l' (.inl h)) hσ'
  obtain rfl : y = j m := Subtype.ext e'
  have t0 := (trace_map fin.3 fin'.3 j hj z hm.symm).trans ((Submodule.Quotient.mk_eq_zero _).2 hy)
  suffices (fun a b => j (d a b)) ∈ B2 σ' w.D by
    obtain ⟨u, su, hu⟩ := b2_map this N'.subtype fun g _ => hσ' g
    exact ⟨u, su, fun a b ha hb => (hd a b ha hb).trans (hu a b ha hb)⟩
  obtain ⟨n, hn⟩ := fin'.3
  obtain ⟨τ, du⟩ := exists_dual fin' hn
  have dl := du.pt.mono (inf_le_right (a := w.D))
  obtain ⟨D, e, zD⟩ := exists_z2 rfl (ag_self_amb σ') z'
  refine (b2_iff rfl (ag_self_amb σ') e).2 ((localDuality_limitField K w).two dl zD fun y hy => ?_)
  refine ((e.comp y).inv du.tors (dl.z2 hy zD)).symm.trans ((inv_of_trace (m := 0) fin'.3 du.tors y (fun g hg m => ?_) z' t0).trans y.map_zero)
  rw [← ag_self_amb]; exact dl.equiv_inv hy g ⟨hg, g.2⟩ m

theorem trace_surj (hρ : Smooth ρ) (hM : IsTorsionKilledByPow p M) (x : M ⧸ coinvRel ρ w) :
    ∃ c ∈ Z2 ρ w.D, trace ρ w c = x := by
  obtain ⟨m, rfl⟩ := Submodule.mkQ_surjective _ x
  obtain ⟨N, σ, l, fin, hσ⟩ := exists_fin hρ hM (Set.finite_singleton m)
  let T := (AddMonoidHom.mk' (fun c : Z2 σ w.D => trace σ w c.1) fun a b => trace_add fin.3 a.2 b.2).range
  suffices (coinvRel σ w).mkQ ⟨m, l rfl⟩ ∈ T from this.elim fun c h =>
    ⟨_, z2_map c.2 N.subtype fun g _ => hσ g, trace_map fin.3 hM N.subtype (fun g _ => hσ g) c.2 h⟩
  obtain ⟨n, hn⟩ := fin.3
  have := fin.1
  let π := (QuotientAddGroup.mk' T).comp (coinvRel σ w).mkQ.toAddMonoidHom
  have sπ : Function.Surjective π := (QuotientAddGroup.mk'_surjective T).comp (Submodule.mkQ_surjective _)
  have := Finite.of_surjective π sπ
  refine (QuotientAddGroup.eq_zero_iff _).1 (eq_zero_of_hom (n := p ^ n) (sπ.forall.2 fun x => by rw [← map_nsmul, hn, map_zero]) _ fun f => ?_)
  obtain ⟨τ, du⟩ := exists_dual fin hn
  have dl := du.pt.mono (inf_le_right (a := w.D))
  have hy : f.comp π ∈ H0 (amb τ) (w.D ⊓ K) := (all_iff rfl).2 fun g hg => by
    rw [ag_self_amb]; ext x
    obtain ⟨x, rfl⟩ := (σ.apply_bijective g).2 x
    exact (du.equiv g x _).trans ((congrArg (f.comp (QuotientAddGroup.mk' T)) (mkQ_equiv (ρ := σ) fin.3 g hg x)).trans
      (map_pmul (IsTorsionKilledByPow.quot fin.3 _) du.tors _ _ _)).symm
  refine DFunLike.congr_fun ((localDuality_limitField K w).zero dl _ hy fun C z => ?_) ⟨m, l rfl⟩
  have zc := (z2_iff rfl (ag_self_amb σ) z.1.e2).2 z
  refine ((dl.z2 hy z).1.e2.inv du.tors (dl.z2 hy z)).symm.trans
    ((inv_map (isTwist_twist _ _) du.tors (f.comp (QuotientAddGroup.mk' T)) (z2_mkQ fin.3 zc)).trans ?_)
  exact (congrArg f ((QuotientAddGroup.eq_zero_iff (N := T) _).2 ⟨⟨_, zc⟩, rfl⟩)).trans f.map_zero

theorem mem_B2_of_unram (hρ : Smooth ρ) (hM : IsTorsionKilledByPow p M) (hI : TrivialOn ρ w.I) (hc : c ∈ Z2 ρ w.D)
    (hu : Unram2 w.D w c) : c ∈ B2 ρ w.D := unram_mem_B2 hρ hM hI hc hu

theorem cupOneOne_mem_Z2 (hB : IsPairing ρ ρ' B) {H : Subgroup (𝔾 p)} (hh : h ∈ Z1 ρ H) (hh' : h' ∈ Z1 ρ' H) :
    cupOneOne B h h' ∈ Z2 (twist K.toSubgroup hB.tors) H := by
  obtain ⟨f, e, z⟩ := exists_z1 rfl (ag_self_amb ρ) hh
  obtain ⟨f', e', z'⟩ := exists_z1 rfl (ag_self_amb ρ') hh'
  exact (z2_iff rfl (isTwist_twist _ _).ag (e.cup e' B)).2 (z.cup z' hB.amb)

theorem pair_add_left (hB : IsPairing ρ ρ' B) (hh : h ∈ Z1 ρ w.D) (hk : k ∈ Z1 ρ w.D) (hh' : h' ∈ Z1 ρ' w.D) :
    pair w B (h + k) h' = pair w B h h' + pair w B k h' := by
  rw [pair, cup_add_left]; exact inv_add (isTwist_twist _ _) (cupOneOne_mem_Z2 hB hh hh') (cupOneOne_mem_Z2 hB hk hh')

theorem pair_add_right (hB : IsPairing ρ ρ' B) (hh : h ∈ Z1 ρ w.D) (hh' : h' ∈ Z1 ρ' w.D) (hk' : k' ∈ Z1 ρ' w.D) :
    pair w B h (h' + k') = pair w B h h' + pair w B h k' := by
  rw [pair, cup_add_right]; exact inv_add (isTwist_twist _ _) (cupOneOne_mem_Z2 hB hh hh') (cupOneOne_mem_Z2 hB hh hk')

theorem pair_flip (hB : IsPairing ρ ρ' B) (hh : h ∈ Z1 ρ w.D) (hh' : h' ∈ Z1 ρ' w.D) :
    pair w B.flip h' h = - pair w B h h' := by
  obtain ⟨f, e, z⟩ := exists_z1 rfl (ag_self_amb ρ) hh
  obtain ⟨f', e', z'⟩ := exists_z1 rfl (ag_self_amb ρ') hh'
  have a := z.cup z' hB.amb; have b := z'.cup z hB.flip.amb
  rw [pair, pair, (e.cup e' B).inv hB.1 a, (e'.cup e B.flip).inv hB.1 b, eq_neg_iff_add_eq_zero, ← (isInvL K w).add hB.1 b a]
  exact ((isInvL K w).eq_zero hB.1 (b.add a)).2 (z.cup_flip z' hB.amb)

theorem pair_eq_zero_left (hB : IsPairing ρ ρ' B) (hh : h ∈ B1 ρ w.D) (hh' : h' ∈ Z1 ρ' w.D) :
    pair w B h h' = 0 := by
  obtain ⟨m, hm⟩ := hh
  obtain ⟨f, e⟩ := exists_e1 hh'.1
  have z := z2_d1 (H := w.D ⊓ K) (isContinuousCochain1_twist (p := p) (A := A)) ⟨fun m => by simpa [tw] using pmul_one hB.1 m,
    fun a _ b _ m => by simpa [tw] using pmul_mul hB.1 _ _ m⟩ (e.1.comp (B m))
  refine (E2.inv ⟨z.1, fun a b ha hb => ?_⟩ hB.1 z).trans (((isInvL K w).eq_zero hB.1 z).2 ⟨_, e.1.comp (B m), fun _ _ _ _ => rfl⟩)
  have : ∀ y, tw (epsL p) A a (B m y) = B (ρ a m) (ρ' a y) := fun y => (hB.2 a m y).symm
  simp only [d1, cupOneOne, this, e.2 a ha, e.2 b hb, ← Subgroup.coe_mul, e.2 (a * b) (w.D.mul_mem ha hb), hh'.2 a b ha hb, hm a ha,
    map_add, map_sub, AddMonoidHom.sub_apply]
  abel

theorem pair_eq_zero_right (hB : IsPairing ρ ρ' B) (hh : h ∈ Z1 ρ w.D) (hh' : h' ∈ B1 ρ' w.D) :
    pair w B h h' = 0 := by
  obtain ⟨m, hm⟩ := hh'
  obtain ⟨f, e⟩ := exists_e1 hh.1
  have s : IsContinuousCochain1 fun a => f a⁻¹ := e.1.imp fun N h => rightInvariantOneCochain_of_quotient fun a b e => h.eq (by simp only [QuotientGroup.mk_inv, e])
  obtain ⟨u, s, hu⟩ : ∃ u, E1 w.D (fun a => -B (h a) (ρ' a m)) u := ⟨_, (isContinuousCochain1_twist (p := p) (A := A)).comp₂ s fun t x => t (B x m), fun a ha => by
    have := hh.2 a a⁻¹ ha (w.D.inv_mem ha)
    rw [mul_inv_cancel, DiscreteCohomology.Z1.map_one hh, eq_comm, add_eq_zero_iff_neg_eq] at this
    refine (hB.2 a (f ↑a⁻¹) m).symm.trans ?_
    rw [e.2 a⁻¹ (w.D.inv_mem ha), ← this, map_neg]; rfl⟩
  have z := z2_d1 (H := w.D ⊓ K) (isContinuousCochain1_twist (p := p) (A := A)) ⟨fun m => by simpa [tw] using pmul_one hB.1 m,
    fun a _ b _ m => by simpa [tw] using pmul_mul hB.1 _ _ m⟩ s
  refine (E2.inv ⟨z.1, fun a b ha hb => ?_⟩ hB.1 z).trans (((isInvL K w).eq_zero hB.1 z).2 ⟨_, s, fun _ _ _ _ => rfl⟩)
  have : ∀ x y, tw (epsL p) A a (B x y) = B (ρ a x) (ρ' a y) := fun x y => (hB.2 a x y).symm
  simp only [d1, cupOneOne, this, hu a ha, hu b hb, ← Subgroup.coe_mul, hu (a * b) (w.D.mul_mem ha hb), hh.2 a b ha hb, hm a ha,
    hm (a * b) (w.D.mul_mem ha hb), map_add, map_sub, map_neg, AddMonoidHom.add_apply, map_mul, Module.End.mul_apply]
  abel

theorem pair_map (hB : IsPairing ρ ρ' B) (hh : h ∈ Z1 ρ w.D) (hh' : h' ∈ Z1 ρ' w.D) (hA : IsTorsionKilledByPow p A') (f : A →+ A')
    {N N' : Type} [AddCommGroup N] [AddCommGroup N'] (C : N →+ N' →+ A') (x : K.toSubgroup → N) (x' : K.toSubgroup → N')
    (e : ∀ a b : K.toSubgroup, (a : 𝔾 p) ∈ w.D → (b : 𝔾 p) ∈ w.D → C (x a) (x' b) = f (B (h a) (h' b))) :
    pair w C x x' = f (pair w B h h') := by
  rw [pair, pair, ← inv_map (isTwist_twist _ _) hA f (cupOneOne_mem_Z2 hB hh hh')]
  exact inv_congr fun a b ha hb => by simp only [cupOneOne, map_sub, e a a ha ha, e a (a * b) ha (w.D.mul_mem ha hb)]

theorem pair_eq_zero_of_unram (hB : IsPairing ρ ρ' B) (hw : w ∉ pPlaces p) (hh : h ∈ Z1 ρ w.D) (hh' : h' ∈ Z1 ρ' w.D)
    (u : ∀ g : K.toSubgroup, (g : 𝔾 p) ∈ w.I → h g = 0) (u' : ∀ g : K.toSubgroup, (g : 𝔾 p) ∈ w.I → h' g = 0) :
    pair w B h h' = 0 := by
  have t := isTwist_twist K.toSubgroup hB.1
  have z := cupOneOne_mem_Z2 hB hh hh'
  refine (inv_eq_zero_iff t z).2 (mem_B2_of_unram t.isSmooth hB.1 (fun g hg m => ?_) z fun a b j ha hb hj => ?_)
  · rw [t.2, Place.eps_eq_one_of_mem_I hw hg]; exact pmul_one hB.1 m
  have e : ∀ a j : K.toSubgroup, ↑a ∈ w.D → ↑j ∈ w.I → h' (a * j) = h' a := fun a j ha hj => by
    rw [hh'.2 a j ha (w.I_le_D hj), u' j hj, map_zero, add_zero]
  have := e (a * b) (b⁻¹ * j * b⁻¹⁻¹) (w.D.mul_mem ha hb) (Place.conj_mem_I (w.D.inv_mem hb) hj)
  rw [show a * b * (b⁻¹ * j * b⁻¹⁻¹) = a * j * b by group] at this
  simp only [cupOneOne, this, e a j ha hj, ← mul_assoc, e (a * b) j (w.D.mul_mem ha hb) hj, hh.2 a j ha (w.I_le_D hj), u j hj,
    map_zero, add_zero, and_self]

theorem pair_deep (hB : IsPairing ρ ρ' B) (hq : q.IsDeep K) (hu : q.w.I ≤ K) (hh : h ∈ Z1 ρ q.w.D)
    (hh' : h' ∈ Z1 ρ' q.w.D) {τ φ : K.toSubgroup} (hτ : ↑τ = q.τ) (hφ : ↑φ = q.φ) :
    pmul (q.w.tame q.τ) (pair q.w B h h') = B (h τ) (ρ' τ (h' φ)) - B (h φ) (ρ' φ (h' τ)) := by
  have a : ↑τ ∈ q.w.D := hτ ▸ q.w.I_le_D hq.isTau.1.1
  have b : ↑φ ∈ q.w.D := hφ ▸ hq.isFrob.mem_D
  rw [pair, inv_deep (isTwist_twist _ _) hq hu (cupOneOne_mem_Z2 hB hh hh') hτ hφ, cupOneOne, cupOneOne, hh'.2 τ φ a b, hh'.2 φ τ b a,
    add_sub_cancel_left, add_sub_cancel_left]

theorem mem_B1_of_pair (hB : IsDual ρ ρ' B) (hh : h ∈ Z1 ρ w.D) (h0 : ∀ h' ∈ Z1 ρ' w.D, pair w B h h' = 0) :
    h ∈ B1 ρ w.D := by
  obtain ⟨f, e, z⟩ := exists_z1 rfl (ag_self_amb ρ) hh
  exact (b1_iff rfl (ag_self_amb ρ) e).2 <| (localDuality_limitField K w).one (hB.pt.mono inf_le_right) z fun f' z' =>
    ((e.cup z'.1.e1 B).inv hB.tors (z.cup z' hB.amb)).symm.trans (h0 _ ((z1_iff rfl (ag_self_amb ρ') z'.1.e1).2 z'))

theorem card_Z1_local_euler_characteristic (hB : IsDual ρ ρ' B) (w : Place p) :
    Nat.card {h // h ∈ Z1 ρ w.D ∧ ∀ g : K.toSubgroup, (g : 𝔾 p) ∉ w.D → h g = 0} =
      Nat.card M ^ (1 + pDeg K w) * Nat.card (Z0 ρ' w.D) := by
  classical
  have := eulerL w (hB.pt.mono inf_le_right)
  rw [h0_eq rfl (ag_self_amb ρ')] at this
  rw [← show _ = _ * Nat.card (Z0 ρ' w.D) from this]
  refine Nat.card_eq_of_bijective (fun h => ⟨fun a => h.1 ⟨a, a.2.2⟩, ?_⟩) ⟨fun h k e => ?_, ?_⟩
  · exact (exists_z1 rfl (ag_self_amb ρ) h.2.1).imp fun f e => ⟨e.2, funext fun a => e.1.2 ⟨a, a.2.2⟩ a.2.1⟩
  · ext g
    by_cases hg : ↑g ∈ w.D
    exacts [congrFun (congrArg Subtype.val e) ⟨g, hg, g.2⟩, (h.2.2 g hg).trans (k.2.2 g hg).symm]
  · rintro ⟨_, f, z, rfl⟩
    exact ⟨⟨fun g => if ↑g ∈ w.D then f g else 0, (z1_iff rfl (ag_self_amb ρ) ⟨z.1, fun a ha => (if_pos ha).symm⟩).2 z, fun g hg => if_neg hg⟩,
      Subtype.ext (funext fun a => if_pos a.2.1)⟩

theorem finite_Z1S (hρ : IsFin p ρ) (hS : IsPrimeSet K S) : Finite (Z1S ρ S) := by
  obtain ⟨n, v, hv⟩ := hS.exists_reps
  obtain ⟨N, hN⟩ := (bdd_global K v).lev_limit (sub_fld K) (sub_out K v) (fun _ _ h => h.1) (isMod_amb_of_isFin hρ)
  have := hρ.1
  have := finite_resSet (C := SelmerCocycles₃ (amb ρ) K.toSubgroup (Out K v) (fun k => (v k).D ⊓ K) ∅) N fun f h => hN f h.1 h.2.1
  rw [resSet_selmer_eq hS.stable hv] at this
  exact (this.subset (t := (Z1S ρ S : Set _)) fun h z => ⟨z, by simp⟩).to_subtype

theorem sum_inv (hK : TotallyComplex K.toSubgroup) (hS : IsPrimeSet K S) (hv : IsReps K S v) (hα : IsTwist α)
    (hc : c ∈ Z2 α ⊤) (h0 : ∀ w ∉ S, c ∈ B2 α w.D) : ∑ i, inv (v i) c = 0 := by
  obtain ⟨C, e, z⟩ := exists_z2 (top_inf_eq _) hα.ag hc
  obtain ⟨T, hT, l⟩ := exists_level_rightInvariantTwoCochainOn (K := K) hα.1 z.1
  have hT := hT.union hS
  obtain ⟨n, u, hu, o⟩ := exists_reps_ext hS.stable hv hT.toIsPrimeSet Set.subset_union_right
  simpa only [← fun w : Place p => e.res.inv (w := w) hα.1 (z.mono inf_le_right), Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr,
    fun k => (inv_eq_zero_iff hα (Z2_anti le_top hc)).2 (h0 _ (o k)), Finset.sum_const_zero, add_zero]
    using sum_limitLocalInvariant_eq_zero hK hT hu hα.1 z (l Set.subset_union_left hT.stable hu).1

theorem sum_pair (hK : TotallyComplex K.toSubgroup) (hS : IsLevel K S) (hv : IsReps K S v) (hB : IsPairing ρ ρ' B)
    (hh : h ∈ Z1S ρ S) (hh' : h' ∈ Z1S ρ' S) : ∑ i, pair (v i) B h h' = 0 :=
  sum_inv hK hS.toIsPrimeSet hv (isTwist_twist _ _) (cupOneOne_mem_Z2 hB hh.1 hh'.1) fun w hw =>
    (inv_eq_zero_iff (isTwist_twist _ _) (Z2_anti le_top (cupOneOne_mem_Z2 hB hh.1 hh'.1))).1 <|
      pair_eq_zero_of_unram hB (fun h => hw (hS.pPlaces_subset h)) (Z1_anti le_top hh.1) (Z1_anti le_top hh'.1) (hh.2 w hw) (hh'.2 w hw)

theorem exists_global (hK : TotallyComplex K.toSubgroup) (hS : IsLevel K S) (hv : IsReps K S v) (hB : IsDual ρ ρ' B)
    (hu : ∀ w ∉ S, TrivialOn ρ w.I) (x : ι → K.toSubgroup → M) (hx : ∀ i, x i ∈ Z1 ρ (v i).D)
    (h0 : ∀ h' ∈ Z1S ρ' S, ∑ i, pair (v i) B (x i) h' = 0) :
    ∃ h ∈ Z1S ρ S, ∀ i, h - x i ∈ B1 ρ (v i).D := by
  choose f e z using fun i => exists_z1 rfl (ag_self_amb ρ) (hx i)
  obtain ⟨h, a, b, c⟩ := exists_global_cocycle_of_orthogonal hK hS hv hB.pt (triv_amb_of_trivialOn_inertia hS.stable hv hu) f z fun h' a b =>
    (Finset.sum_congr rfl fun i _ => (((e i).cup a.1.e1 B).inv hB.tors ((z i).cup (a.mono inf_le_right) hB.amb)).symm).trans
      (h0 _ ((mem_Z1S_iff_Z1_and_vanish hS.stable hv a.1.e1).2 ⟨a, b⟩))
  exact ⟨_, (mem_Z1S_iff_Z1_and_vanish hS.stable hv a.1.e1).2 ⟨a, b⟩, fun i => (b1_iff rfl (ag_self_amb ρ) (a.1.e1.comp₂ (e i) (· - ·))).2 (c i)⟩

theorem card_pairs [DecidableEq ι] (hK : TotallyComplex K.toSubgroup) (hS : IsLevel K S) (hv : IsReps K S v)
    (hB : IsDual ρ ρ' B) (hu : ∀ w ∉ S, TrivialOn ρ w.I) (Z : Finset ι) :
    Nat.card (Pairs ρ S v Z) * Nat.card M ^ (∑ i ∈ Z, pDeg K (v i)) =
      Nat.card M ^ (K.toSubgroup.index / 2) * Nat.card (Pairs ρ' S v Zᶜ) := by
  rw [card_pairs_eq hS.stable hv, card_pairs_eq hS.stable hv]
  refine wilesL hK hS hv hB.pt (triv_amb_of_trivialOn_inertia hS.stable hv hu) (triv_amb_of_trivialOn_inertia hS.stable hv fun w hw g hg y => ?_) Z
  refine sub_eq_zero.1 (hB.sepRight _ fun x => ?_)
  have := hB.equiv g x y
  rw [hu w hw g hg, Place.eps_eq_one_of_mem_I (fun h => hw (hS.pPlaces_subset h)) hg, Units.val_one, pmul_one hB.tors] at this
  rw [map_sub, this, sub_self]

theorem hasse [Finite M] (hK : TotallyComplex K.toSubgroup) (hα : IsTwist α) (hc : c ∈ Z2 α ⊤)
    (h0 : ∀ w : Place p, c ∈ B2 α w.D) : c ∈ B2 α ⊤ := by
  obtain ⟨C, e, z⟩ := exists_z2 (top_inf_eq _) hα.ag hc
  obtain ⟨S, hS, l⟩ := exists_level_rightInvariantTwoCochainOn (K := K) hα.1 z.1
  obtain ⟨n, hn⟩ := hα.1
  have : Finite (M →+ ZMod (p ^ n)) := DFunLike.finite _
  have t : IsTorsionKilledByPow p (M →+ ZMod (p ^ n)) := (IsTorsionKilledByPow.zmod n).imp fun _ h f => AddMonoidHom.ext fun _ => h _
  obtain ⟨T, hT, le, det⟩ := exists_detect t hS
  obtain ⟨_, v, hv⟩ := hT.exists_reps
  obtain ⟨u, s, -, h⟩ := sha_two_vanishes_limitField (B := .eval) hK hT hv ⟨isMod_tw hα.1 _, isMod_triv t _, .zmod n, inferInstance,
    fun g _ x y => map_pmul hα.1 (.zmod n) y _ x, eq_zero_of_hom hn, fun _ h => AddMonoidHom.ext h⟩ (l le hT.stable hv).2
    (fun f h => det hv f h.1 h.2.1 fun k _ => h.2.2 k (Finset.mem_univ _)) z (l le hT.stable hv).1
    fun k => (b2_iff rfl hα.ag e.res).1 (h0 _)
  exact (b2_iff (top_inf_eq _) hα.ag e).2 ⟨u, s, h⟩

theorem hasse_level (hK : TotallyComplex K.toSubgroup) (hS : IsLevel K S) (hB : IsDual ρ ρ' B)
    (hu : ∀ w ∉ S, TrivialOn ρ w.I) (h1 : ∀ h' ∈ Z1S ρ' S, (∀ w ∈ S, h' ∈ B1 ρ' w.D) → h' ∈ B1 ρ' ⊤)
    (hc : c ∈ Z2 ρ ⊤) (hl : ∀ w ∉ S, Unram2 ⊤ w c) (h0 : ∀ w ∈ S, c ∈ B2 ρ w.D) :
    ∃ u : K.toSubgroup → M, SmoothOn ⊤ u ∧ (∀ w ∉ S, ∀ a j : K.toSubgroup, (j : 𝔾 p) ∈ w.I → u (a * j) = u a) ∧
      ∀ a b, c a b = ρ a (u b) - u (a * b) + u a := by
  obtain ⟨C, e, z⟩ := exists_z2 (top_inf_eq _) (ag_self_amb ρ) hc
  obtain ⟨_, v, hv⟩ := hS.exists_reps
  obtain ⟨u, s, l, h⟩ := sha_two_vanishes_limitField hK hS hv hB.pt (triv_amb_of_trivialOn_inertia hS.stable hv hu)
    (fun f ⟨z, u, b⟩ => by
      have z' := (mem_Z1S_iff_Z1_and_vanish hS.stable hv z.1.e1).2 ⟨z, u⟩
      refine (b1_iff (top_inf_eq _) (ag_self_amb ρ') z.1.e1).1 (h1 _ z' fun w hw => ?_)
      obtain ⟨k, g, hg, rfl⟩ := hv.surj w hw
      exact b1_smul z'.1 ((b1_iff rfl (ag_self_amb ρ') z.1.e1).2 (b k (Finset.mem_univ _))) ⟨g, hg⟩) z
    (fun a ha b hb => (out_iff hS.stable hv).2 fun w hw j hj => by
      simpa only [← e.2 _ _ trivial trivial, Subgroup.coe_mul] using hl w hw ⟨a, ha⟩ ⟨b, hb⟩ j trivial trivial hj)
    fun k => (b2_iff rfl (ag_self_amb ρ) e.res).1 (h0 _ (hv.mem k))
  exact ⟨_, s.e1.smooth, fun w hw a => (out_iff hS.stable hv).1 (l a a.2) w hw,
    fun a b => (d1_iff (top_inf_eq _) (ag_self_amb ρ) e s.e1).1 h a trivial b trivial⟩

end ArtinSoluble.Dual
