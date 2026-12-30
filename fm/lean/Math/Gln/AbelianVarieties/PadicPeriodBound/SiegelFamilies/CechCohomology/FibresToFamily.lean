import Gln.AbelianVarieties.PadicPeriodBound.SiegelFamilies.CechCohomology.Finiteness

noncomputable section
namespace MumfordTateTateForms.LG.LevelRing.P
open Finset
variable {ι : Type} [LinearOrder ι] {L W : Type} [CommRing L] [AddCommGroup W] [Module L W]

def col (J : Ideal L) (a : L) : Ideal L := Submodule.comap (LinearMap.mulLeft L a) J
lemma mem_col {J : Ideal L} {a b : L} : b ∈ col J a ↔ a * b ∈ J := Iff.rfl
def Col (N : Submodule L W) : Prop := ∀ (J : Ideal L) (a : L), ∀ v ∈ N, a • v ∈ J • N → v ∈ col J a • N

lemma col_flat {M : Type} [AddCommGroup M] [Module L M] [Module.Flat L M] (f : M →ₗ[L] W) (hf : Function.Injective f) :
    Col (LinearMap.range f) := by
  classical
  rintro J a _ ⟨v, rfl⟩ h
  rw [← Submodule.map_top, ← Submodule.map_smul''] at h ⊢
  obtain ⟨y, hy, e⟩ := h
  rw [hf (e.trans (map_smul f a v).symm), ← Submodule.span_univ, ← Set.range_id] at hy
  obtain ⟨c, hc, e⟩ := (Submodule.mem_ideal_smul_span_iff_exists_sum J id _).1 hy
  obtain ⟨k, m, y, h1, h2⟩ := Module.Flat.isTrivialRelation_of_sum_smul_eq_zero (ι := Option c.support)
    (f := fun o => o.elim a fun i => -c i) (x := fun o => o.elim v fun i => i.1) (by
      rw [Fintype.sum_option]
      simp only [Option.elim, neg_smul, sum_neg_distrib]
      rw [sum_coe_sort c.support fun i => c i • i, ← e]
      exact add_neg_cancel _)
  refine ⟨v, ?_, rfl⟩
  rw [show v = _ from h1 none]
  refine sum_mem fun j _ => Submodule.smul_mem_smul (mem_col.2 ?_) trivial
  have := h2 j
  rw [Fintype.sum_option] at this
  rw [show a * m none j = _ from eq_neg_of_add_eq_zero_left this]
  exact neg_mem (sum_mem fun i _ => J.mul_mem_right _ (neg_mem (hc i)))

lemma smul_col {J : Ideal L} {a : L} {N : Submodule L W} {v : W} (h : v ∈ col J a • N) : a • v ∈ J • N :=
  Submodule.smul_induction_on h (fun r hr n hn => by rw [smul_smul]; exact Submodule.smul_mem_smul hr hn)
    fun x y a c => by rw [smul_add]; exact add_mem a c

variable (M : Finset ι → Submodule L W) (r : ℕ)
abbrev IdealQuotientObject (J : Ideal L) := Co M (r + 1) ⊓ (Co (fun s => J • M s) (r + 2)).comap (dL L)
def CocyclesModIdealComeFrom (E : Submodule L (Finset ι → W)) (J : Ideal L) : Prop := IdealQuotientObject M r J ≤ E ⊔ Co (fun s => J • M s) (r + 1)
variable {M r} {E : Submodule L (Finset ι → W)}

lemma key (hM : Monotone M) (hC : ∀ s, Col (M s)) (hE : E ≤ LinearMap.ker (dL L)) {J : Ideal L} {a : L} (h : CocyclesModIdealComeFrom M r E (J ⊔ Ideal.span {a}))
    {f} (hf : f ∈ IdealQuotientObject M r J) : ∃ f' ∈ IdealQuotientObject M r (col J a), f - a • f' ∈ E ⊔ Co (fun s => J • M s) (r + 1) := by
  obtain ⟨e, he, c, hc, rfl⟩ := Submodule.mem_sup.1 (h ⟨hf.1, Co_mono (fun s => Submodule.smul_mono_left le_sup_left) _ hf.2⟩)
  have : ∀ s, ∃ y, (y ∈ M s ∧ (s.card ≠ r + 1 → y = 0)) ∧ c s - a • y ∈ J • M s := fun s => by
    by_cases k : s.card = r + 1
    · have := (mem_Co.1 hc s).1
      rw [Submodule.sup_smul, Submodule.ideal_span_singleton_smul] at this
      obtain ⟨j, hj, y, hy, e⟩ := Submodule.mem_sup.1 this
      obtain ⟨y', hy', rfl⟩ := (Submodule.mem_smul_pointwise_iff_exists _ _ _).1 hy
      exact ⟨y', ⟨hy', fun h => (h k).elim⟩, by rw [← e, add_sub_cancel_right]; exact hj⟩
    · exact ⟨0, ⟨zero_mem _, fun _ => rfl⟩, by rw [(mem_Co.1 hc s).2 k, smul_zero, sub_zero]; exact zero_mem _⟩
  choose y hy hj using this
  have h1 : c - a • y ∈ Co (fun s => J • M s) (r + 1) := mem_Co.2 fun s => ⟨hj s, fun k => by
    show c s - a • y s = 0
    rw [(mem_Co.1 hc s).2 k, (hy s).2 k, smul_zero, sub_zero]⟩
  have h2 := mem_Co.1 (coboundary_mem_cochains_succ hM (mem_Co.2 hy))
  have h3 : a • dL L y ∈ Co (fun s => J • M s) (r + 2) := by
    have := sub_mem hf.2 (show c - a • y ∈ (Co (fun s => J • M s) (r + 2)).comap (dL L) from
      coboundary_mem_cochains_succ (fun s t h => Submodule.smul_mono le_rfl (hM h)) h1)
    rwa [Submodule.mem_comap, show e + c - (c - a • y) = e + a • y by abel, map_add, map_smul, show dL L e = 0 from hE he, zero_add] at this
  exact ⟨y, ⟨mem_Co.2 hy, mem_Co.2 fun s => ⟨hC s J a _ (h2 s).1 (mem_Co.1 h3 s).1, (h2 s).2⟩⟩, by
    rw [add_sub_assoc]; exact Submodule.add_mem_sup he h1⟩

theorem fam [IsNoetherianRing L] (hM : Monotone M) (hC : ∀ s, Col (M s)) (hE : E ≤ LinearMap.ker (dL L)) (hE' : (Co M r).map (dL L) ≤ E)
    (h1 : HasFiniteCechGroup M r) (h2 : ∀ J : Ideal L, HasFiniteCechGroup (fun s => J • M s) (r + 1)) (hm : ∀ m : Ideal L, m.IsMaximal → CocyclesModIdealComeFrom M r E m) (J : Ideal L) : CocyclesModIdealComeFrom M r E J := by
  induction J using WellFoundedGT.induction with
  | ind J ih =>
  have lt : ∀ a ∉ J, J < J ⊔ Ideal.span {a} := fun a ha =>
    lt_of_le_of_ne le_sup_left fun e => ha (e ▸ Submodule.mem_sup_right (Ideal.mem_span_singleton_self a))
  by_cases hp : J.IsPrime
  · by_cases hx : J.IsMaximal
    · exact hm J hx
    let E' := E ⊔ Co (fun s => J • M s) (r + 1)
    let N := (IdealQuotientObject M r J).map E'.mkQ
    have hN : N.FG := by
      obtain ⟨S, a, b⟩ := (step (fun s => Submodule.smul_le_right) h1 (h2 J)).mono le_rfl (sup_le_sup_right hE' _)
      refine Submodule.FG.of_le (a.map E'.mkQ) ((Submodule.map_mono b).trans ?_)
      rw [Submodule.map_sup, Submodule.mkQ_map_self, sup_bot_eq]
    have hT : N.annihilator = ⊤ := by
      by_contra hT
      obtain ⟨m, h3, h4⟩ := Ideal.exists_le_maximal _ hT
      have h5 : J ≤ N.annihilator := fun a ha => Submodule.mem_annihilator.2 (by
        rintro _ ⟨f, hf, rfl⟩
        rw [← map_smul]
        refine (Submodule.Quotient.mk_eq_zero _).2 (Submodule.mem_sup_right (mem_Co.2 fun s => ⟨?_, fun k => ?_⟩))
        · exact Submodule.smul_mem_smul ha (mem_Co.1 hf.1 s).1
        · rw [Pi.smul_apply, (mem_Co.1 hf.1 s).2 k, smul_zero])
      obtain ⟨a, ha, haJ⟩ := SetLike.exists_of_lt (lt_of_le_of_ne (h5.trans h4) fun e => hx (e ▸ h3))
      obtain ⟨c, h6, h7⟩ := Submodule.exists_sub_one_mem_and_smul_eq_zero_of_fg_of_le_smul m N hN (by
        rintro _ ⟨f, hf, rfl⟩
        obtain ⟨f', a1, a2⟩ := key hM hC hE (ih _ (lt a haJ)) hf
        rw [show col J a = J from Ideal.ext fun b => ⟨fun h => (hp.mem_or_mem h).resolve_left haJ, fun h => J.mul_mem_left a h⟩] at a1
        rw [show E'.mkQ f = a • E'.mkQ f' from (Submodule.Quotient.eq E').2 a2]
        exact Submodule.smul_mem_smul ha ⟨f', a1, rfl⟩)
      refine h3.ne_top ((Ideal.eq_top_iff_one _).2 ?_)
      have := sub_mem (h4 (Submodule.mem_annihilator.2 h7)) h6
      rwa [sub_sub_cancel] at this
    intro f hf
    have := Submodule.mem_annihilator.1 (hT ▸ Submodule.mem_top : (1 : L) ∈ N.annihilator) _ ⟨f, hf, rfl⟩
    rw [one_smul] at this
    exact (Submodule.Quotient.mk_eq_zero _).1 this
  · rcases Ideal.not_isPrime_iff.1 hp with rfl | ⟨a, ha, b, hb, hab⟩
    · exact fun f hf => Submodule.mem_sup_right (Co_mono (fun s => (Submodule.top_smul _).ge) _ hf.1)
    intro f hf
    obtain ⟨f', a1, a2⟩ := key hM hC hE (ih _ (lt a ha)) hf
    obtain ⟨e, he, c, hc, rfl⟩ := Submodule.mem_sup.1 (ih (col J a) (lt_of_le_of_ne (fun _ h => J.mul_mem_left a h)
      fun e => hb (e ▸ mem_col.2 hab)) a1)
    rw [← sub_add_cancel f (a • (e + c))]
    refine add_mem a2 ?_
    rw [smul_add]
    exact Submodule.add_mem_sup (E.smul_mem a he) (mem_Co.2 fun s => ⟨smul_col (mem_Co.1 hc s).1, fun k => by
      rw [Pi.smul_apply, (mem_Co.1 hc s).2 k, smul_zero]⟩)

lemma CocyclesModIdealComeFrom.bot (h : CocyclesModIdealComeFrom M r E ⊥) : Co M (r + 1) ⊓ LinearMap.ker (dL L) ≤ E := by
  intro f hf
  obtain ⟨e, he, c, hc, rfl⟩ := Submodule.mem_sup.1 (h ⟨hf.1, by
    show dL L f ∈ Co (fun s => (⊥ : Ideal L) • M s) (r + 2)
    rw [show dL L f = 0 from hf.2]; exact zero_mem _⟩)
  rw [show c = 0 from funext fun s => by simpa using (mem_Co.1 hc s).1, add_zero]
  exact he

lemma FinQ.tors [IsNoetherianRing L] {Z E : Submodule L W} (h : FinQ Z E) : ∃ m : ℕ, m ≠ 0 ∧ ∀ f ∈ Z, ∀ n : ℕ, n ≠ 0 → n • f ∈ E → m • f ∈ E := by
  let T : Submodule L W :=
    { carrier := {f | ∃ n : ℕ, n ≠ 0 ∧ n • f ∈ E}
      zero_mem' := ⟨1, one_ne_zero, by simp⟩
      add_mem' := fun {a b} ⟨n, h1, h2⟩ ⟨k, h3, h4⟩ => ⟨n * k, mul_ne_zero h1 h3, by
        rw [smul_add]
        refine add_mem ?_ ?_
        · rw [mul_comm, mul_smul]; exact nsmul_mem h2 _
        · rw [mul_smul]; exact nsmul_mem h4 _⟩
      smul_mem' := fun c a ⟨n, h1, h2⟩ => ⟨n, h1, by rw [smul_comm]; exact E.smul_mem c h2⟩ }
  obtain ⟨S, a, b, c⟩ := h.pull LinearMap.id (Z ⊓ T) ((Submodule.map_id _).le.trans inf_le_left)
  obtain ⟨k, z, rfl⟩ := Submodule.fg_iff_exists_fin_generating_family.1 a
  choose n h1 h2 using fun i => (b (Submodule.subset_span ⟨i, rfl⟩)).2
  refine ⟨∏ i, n i, prod_ne_zero_iff.2 fun i _ => h1 i, fun f hf j hj he => ?_⟩
  obtain ⟨y, hy, v, hv, rfl⟩ := Submodule.mem_sup.1 (c ⟨hf, j, hj, he⟩)
  obtain ⟨a, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun L).1 hy
  rw [smul_add, smul_sum]
  refine add_mem (sum_mem fun i _ => ?_) (nsmul_mem hv.2 _)
  rw [smul_comm, ← prod_erase_mul _ _ (mem_univ i), mul_smul]
  exact E.smul_mem _ (nsmul_mem (h2 i) _)

end MumfordTateTateForms.LG.LevelRing.P
