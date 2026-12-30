import Gln.ArtinConjecture.SolubleLayers.LinearMethod.ZetaOperator.TameSchwartzBasic
import Gln.ArtinConjecture.SolubleLayers.ZetaCocycles.KroneckerCocycle.Adele.StrongApproximation
noncomputable section
open Filter Topology NumberField IsDedekindDomain
namespace ArtinSoluble.L.Op
variable {p m c c' : ℕ} [Fact p.Prime] {k V V' A B : Type} [Field k] [NumberField k] [AddCommGroup V] [Module k V] [FiniteDimensional k V]
  [AddCommGroup V'] [Module k V'] [AddCommGroup A] [AddCommGroup B] {𝔠 𝔠' : Cut p} {𝒰 𝒰' : Set (Submodule k V)} {U U' : Submodule k V}
  {φ ψ : V → A}

open Tm Function

namespace Tm

theorem HasVanishingTranslateSum.restrict {H W : AddSubgroup V} (h : HasVanishingTranslateSum c φ H) (s : ∀ x, φ x ≠ 0 → x ∈ W) : HasVanishingTranslateSum c φ (H ⊓ W) := by
  classical
  obtain ⟨I, _, v, r, h1, h2, h3⟩ := h
  obtain ⟨ρ, hρ⟩ : ∃ ρ : V ⧸ W → H, ∀ i, ((ρ (v i)).1 : V ⧸ W) = v i :=
    ⟨invFun fun a : H => (a.1 : V ⧸ W), fun i => invFun_eq (f := fun a : H => (a.1 : V ⧸ W)) ⟨⟨_, h2 i⟩, rfl⟩⟩
  replace s : ∀ x : V, (x : V ⧸ W) ≠ 0 → φ x = 0 := fun x k => by_contra fun e => k ((QuotientAddGroup.eq_zero_iff x).2 (s x e))
  refine ⟨I, _, fun i => v i - ρ (v i), r, h1, fun i => ⟨H.sub_mem (h2 i) (ρ _).2, QuotientAddGroup.eq_iff_sub_mem.1 (hρ i).symm⟩, fun x => ?_⟩
  by_cases e : (x : V ⧸ W) = 0
  · rw [← Finset.sum_fiberwise_of_maps_to fun i => Finset.mem_image_of_mem fun i => (v i : V ⧸ W)]
    refine Finset.sum_eq_zero (Finset.forall_mem_image.2 fun j _ => ?_)
    rw [Finset.sum_filter]
    refine Eq.trans (Finset.sum_congr rfl fun i _ => ?_) (h3 (x - ρ (v j)))
    split_ifs with k
    · simp only [k]; congr 1; abel
    · exact (s _ (by simpa [e, hρ, neg_add_eq_zero] using Ne.symm k)).symm
  · exact Finset.sum_eq_zero fun i _ => s _ (by simpa [hρ] using e)

variable (c φ) in
def cls (G : AddSubgroup V) (T : Finset (AddSubgroup V)) : AddSubmonoid (V → ℤ) where
  carrier := {f | per φ ≤ per f ∧ (∀ x, (∀ v ∈ G, φ (x + v) = 0) → f x = 0) ∧ ∀ H ∈ T, HasVanishingTranslateSum c f H}
  zero_mem' := ⟨fun _ _ _ => rfl, fun _ _ => rfl, fun _ _ => ⟨Unit, inferInstance, 0, 0, by simp⟩⟩
  add_mem' a b := ⟨fun _ h => Periodic.add (a.1 h) (b.1 h), fun x h => by simp [a.2.1 x h, b.2.1 x h],
    fun H h => (a.2.2 H h).add (b.2.2 H h)⟩

theorem exists_sum_kl (G : AddSubgroup V) (fin : (φ '' {x | φ x ≠ 0}).Finite) (T : Finset (AddSubgroup V))
    (h : ∀ H ∈ T, H ≤ G ∧ HasVanishingTranslateSum c φ H) (hG : G ≤ away c (per φ)) :
    ∃ (r n : ℕ) (f : Fin n → V → ℤ) (a : Fin n → A), (∀ i, f i ∈ cls c φ G T) ∧ ∀ x, c ^ r • φ x = ∑ i, f i x • a i := by
  classical
  induction T using Finset.induction with
  | empty =>
    obtain ⟨n, a, e⟩ := fin.fin_embedding
    have ne : ∀ i, 0 ≠ a i := fun i => let ⟨_, h, k⟩ := e.le ⟨i, rfl⟩; k ▸ Ne.symm h
    refine ⟨0, n, fun i x => if φ x = a i then 1 else 0, a, fun i => ⟨fun v h x => by simp only [h x],
      fun x h => by simp [show φ x = 0 by simpa using h 0, ne], by simp⟩, fun x => ?_⟩
    by_cases k : φ x = 0
    · simp [k, ne]
    · obtain ⟨i, hi⟩ := e.ge ⟨x, k, rfl⟩; simp [← hi]
  | insert H T _ ih =>
    obtain ⟨⟨le, I, _, v, s, ⟨d, hd⟩, h2, h3⟩, h⟩ := (Finset.forall_mem_insert _ _ _).1 h
    obtain ⟨r, n, f, a, hf, e⟩ := ih h
    refine ⟨s + r, n, fun i => ∑ j, fun x => f i x - f i (x + v j), fun i => d • a i, fun i => sum_mem fun j _ => ?_, fun x => ?_⟩
    · obtain ⟨k1, k2, k3⟩ := hf i
      obtain ⟨t, ht⟩ := hG (le (h2 j))
      refine ⟨fun w h => Periodic.sub (k1 h) (Periodic.add_const (k1 h) _), fun x h => ?_, (Finset.forall_mem_insert _ _ _).2
        ⟨⟨Fin (c ^ t), inferInstance, fun a => a.1 • v j, t, by simp, fun _ => nsmul_mem (h2 j) _, fun x => ?_⟩, fun H' h => ?_⟩⟩
      · simp [k2 x h, k2 (x + v j) fun w k => by rw [add_assoc]; exact h _ (add_mem (le (h2 j)) k)]
      · simpa only [Finset.sum_range, succ_nsmul, add_assoc, k1 ht x, zero_smul, add_zero, sub_self]
          using Finset.sum_range_sub' (fun a => f i (x + a • v j)) (c ^ t)
      · obtain ⟨J, _, w, t, l1, l2, l3⟩ := k3 H' h
        exact ⟨J, _, w, t, l1, l2, fun x => by simp [add_right_comm _ _ (v j), l3]⟩
    · simp only [Finset.sum_apply, Finset.sum_smul]
      rw [Finset.sum_comm]
      simp only [smul_comm (_ : ℤ) d, ← Finset.smul_sum, sub_smul, Finset.sum_sub_distrib, ← e, h3, Finset.sum_const, Finset.card_univ, pow_add, hd]
      module

variable (𝔠 𝒰) in
def goods : AddSubgroup (V → ℤ) where
  carrier := {f | Good 𝔠 𝒰 f}
  zero_mem' := Good.zero
  add_mem' := Good.add
  neg_mem' h := Good.map h negAddMonoidHom

variable (𝔠 𝒰) in
theorem interpolate {F : Set (V → ℤ)} (h : F.Finite) : ∃ (S : Type) (_ : Fintype S) (x : S → V) (b : S → goods 𝔠 𝒰),
    ∀ f ∈ F, Good 𝔠 𝒰 f → f = ∑ s, f (x s) • (b s).1 := by
  induction F, h using Set.Finite.induction_on with
  | empty => exact ⟨Unit, inferInstance, 0, 0, by simp⟩
  | @insert f F _ _ ih =>
    obtain ⟨S, _, x, b, ih⟩ := ih
    rcases em' (Good 𝔠 𝒰 f) with hf | hf
    · exact ⟨S, _, x, b, Set.forall_mem_insert.2 ⟨hf.elim, ih⟩⟩
    have one : ∀ g ∈ goods 𝔠 𝒰, ∃ (T : Type) (_ : Fintype T) (y : T → V) (e : T → goods 𝔠 𝒰), g = ∑ t, g (y t) • (e t).1 := fun g hg => by
      obtain ⟨d, hd : _ = Ideal.span {d}⟩ := IsPrincipalIdealRing.principal (Ideal.span (Set.range g))
      choose e he using fun x => Ideal.mem_span_singleton.1 (hd.le (Ideal.subset_span ⟨x, rfl⟩))
      rcases eq_or_ne d 0 with rfl | ne
      · exact ⟨Unit, inferInstance, 0, 0, funext fun x => by simp [he]⟩
      obtain ⟨l, hl⟩ := Finsupp.mem_span_range_iff_exists_finsupp.1 (hd.ge (Ideal.mem_span_singleton_self d))
      lift e to goods 𝔠 𝒰 using good_of_map (f := .mulLeft d) (mul_right_injective₀ ne) (by rwa [funext he] at hg)
      refine ⟨l.support, inferInstance, (↑), fun t => l t • e, funext fun x => ?_⟩
      rw [he, ← hl, Finsupp.sum, ← Finset.sum_coe_sort, Finset.sum_apply, Finset.sum_mul]
      exact Finset.sum_congr rfl fun _ _ => by simp; ring
    obtain ⟨T, _, y, e, he⟩ := one (f - ∑ s, f (x s) • (b s).1) (sub_mem hf (sum_mem fun s _ => zsmul_mem (b s).2 _))
    let E : (V → ℤ) →+ V → ℤ := .mk' (fun g => ∑ t, g (y t) • (e t).1) fun _ _ => by simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
    refine ⟨S ⊕ T, inferInstance, Sum.elim x y, Sum.elim (fun s => ⟨b s - E (b s),
      sub_mem (b s).2 (AddSubgroup.sum_mem _ fun t _ => zsmul_mem (e t).2 _)⟩) e, fun g hg gd => ?_⟩
    rw [Fintype.sum_sum_type]
    change g = ∑ s, g (x s) • ((b s).1 - E (b s)) + E g
    simp only [smul_sub, Finset.sum_sub_distrib, ← map_zsmul, ← map_sum]
    rw [sub_add_eq_add_sub, add_sub_assoc, ← map_sub, ← sub_eq_iff_eq_add']
    rcases hg with rfl | hg
    exacts [he, by rw [← ih g hg gd, sub_self, map_zero]]

variable {J : Type} [Fintype J] [DecidableEq J] {f : (J → k) → ℤ}

variable (k J) in
abbrev axes : Set (Submodule k (J → k)) := Set.range fun i => LinearMap.ker (LinearMap.proj i : (J → k) →ₗ[k] k)

theorem update_shift (y : J → k) (i t a) : update y i (t + a) = update y i t + Pi.single i a := by
  rw [Pi.single, ← update_add, add_zero]

theorem finite_slices (h : IsTame m f) (i : J) : (Set.range fun y t => f (update y i t)).Finite := by
  obtain ⟨⟨L, hL, s⟩, P, hP, q⟩ := h
  let π : (J → k) →+ J → k := .mk' (update · i 0) fun _ _ => by simp [← update_add]
  refine ((finite_image (m := m) (φ := fun y t => f (update y i t)) hL (Full.comap hP.full π) fun a h y => funext fun t => ?_).insert 0).subset
    (Set.range_subset_iff.2 fun y => (em _).imp_right fun h => ?_)
  · simpa [π, ← update_add] using q _ (away_comap.1 h) (update y i t)
  · obtain ⟨t, h⟩ := Function.ne_iff.1 h
    exact ⟨_, s _ h, by simp⟩

theorem good_slice (h : Good 𝔠 (axes k J) f) (i y) : Good 𝔠 (∅ : Set (Submodule k k)) fun t => f (update y i t) := by
  obtain ⟨⟨L, hL, s⟩, P, hP, q⟩ := h.1
  obtain ⟨M, hM, ms⟩ := h.3 _ ⟨i, rfl⟩
  have lat := lat_map hL (Pi.evalAddMonoidHom _ i) (surjective_eval i)
  refine ⟨⟨⟨_, lat, fun t h => let ⟨n, h⟩ := s _ h; ⟨n, _, h, by simp⟩⟩, _, lat_inf lat (Full.comap hP.full (.single _ i)),
    fun a ⟨n, h⟩ t => ?_⟩, ⟨_, lat_inf lat (Full.comap hM.full (.single _ i)), fun u hu a ⟨n, h⟩ => ?_⟩, by simp, fun T e _ => ?_⟩
  · simp only [update_shift]; exact q _ (away_comap.1 ⟨n, h.2⟩) _
  · simp only [update_shift]; exact ms _ (by simpa using hu) _ (away_comap.1 ⟨n, h.2⟩)
  obtain rfl := Set.subset_empty_iff.1 e
  obtain ⟨I, _, v, r, h1, h2, h3⟩ := kill_iff.1 (h.4 _ (Set.image_subset_range _ {i}ᶜ)
    ((Submodule.ne_bot_iff _).2 ⟨Pi.single i 1, by simp +contextual, by simp⟩))
  have e a : Pi.single i (v a i) = v a := update_eq_iff.2 ⟨rfl, fun j k => Eq.symm (Submodule.mem_sInf.1 (h2 a).1 _ ⟨j, k, rfl⟩)⟩
  exact kill_iff.2 ⟨I, _, (v · i), r, h1, fun a => let ⟨n, h⟩ := (h2 a).2
    ⟨by simp, n, fun t => by simp only [update_shift, Pi.single_smul, e]; exact h _⟩, fun t => by simp only [update_shift, e, h3]⟩

theorem good_prod [Nonempty J] {f : J → k → ℤ} (h : ∀ i, Good 𝔠 (∅ : Set (Submodule k k)) (f i)) :
    Good 𝔠 (axes k J) fun x => ∏ i, f i (x i) := by
  obtain ⟨L₀, lat⟩ := exists_lat k (J → k)
  choose L hL s using fun i => (h i).1.supp
  choose P hP q using fun i => (h i).1.per
  have miss : ∀ i (U : Submodule k (J → k)), (∀ u ∈ U, u i = 0) → Miss 𝔠.d U fun x => ∏ i, f i (x i) := fun i U hU =>
    let ⟨M, hM, ms⟩ := (h i).2
    ⟨_, lat_inf lat (Full.comap hM.full (Pi.evalAddMonoidHom (fun _ => k) i)),
      fun u hu a ⟨n, h⟩ => Finset.prod_eq_zero (Finset.mem_univ i) (ms _ (hU u hu) _ ⟨n, h.2⟩)⟩
  refine ⟨⟨⟨_, lat_sup lat (AddSubgroup.FG.iSup _ fun i => fg_map (hL i).fg (.single (fun _ => k) i)), fun x ne => ?_⟩,
    _, lat_inf lat (Finset.inf_induction (s := .univ) (p := Full) (Full.mono lat.full le_top) (fun _ a _ b => a.inf b)
      fun i _ => Full.comap (hP i).full (Pi.evalAddMonoidHom (fun _ => k) i)), fun a ⟨n, _, h⟩ x => Finset.prod_congr rfl fun i hi => ?_⟩,
    miss (Classical.arbitrary J) _ (by simp), Set.forall_mem_range.2 fun i => miss i _ fun _ h => h, fun T le ne => ?_⟩
  · rw [← Finset.univ_sum_single x]
    exact sum_mem fun i hi => away_map (.single (fun _ => k) i) (fun _ h => AddSubgroup.mem_sup_right
      (AddSubgroup.mem_iSup_of_mem i (AddSubgroup.mem_map_of_mem _ h))) (s i _ (Finset.prod_ne_zero_iff.1 ne i hi))
  · have := Finset.inf_le (α := AddSubgroup (J → k)) hi h
    exact q i _ ⟨n, this⟩ _
  obtain ⟨u, hu, ne⟩ := (Submodule.ne_bot_iff _).1 ne
  obtain ⟨i, ne⟩ := Function.ne_iff.1 ne
  obtain ⟨I, _, v, r, h1, h2, h3⟩ := kill_iff.1 ((h i).4 ∅ le_rfl (by simp))
  have e (x : J → k) a : ∏ j, f j ((x + Pi.single i a : J → k) j) = f i (x i + a) * ∏ j ∈ {i}ᶜ, f j (x j) := by
    rw [Fintype.prod_eq_mul_prod_compl i]
    exact congrArg₂ _ (by simp) (Finset.prod_congr rfl (by simp +contextual))
  refine kill_iff.2 ⟨I, _, fun a => Pi.single i (v a), r, h1, fun a => let ⟨n, h⟩ := (h2 a).2
    ⟨Submodule.mem_sInf.2 fun U hU => ?_, n, fun x => by simp only [← Pi.single_smul, e, h (x i)]; rw [Fintype.prod_eq_mul_prod_compl i]⟩,
    fun x => by simp only [e, ← Finset.sum_mul, h3, zero_mul]⟩
  obtain ⟨j, rfl⟩ := le hU
  simp [show j ≠ i by rintro rfl; exact ne (Submodule.mem_sInf.1 hu _ hU)]

end Tm

theorem Good.exists_sum (h : Good 𝔠 𝒰 φ) (hA : Function.Bijective fun a : A => 𝔠.c • a) :
    ∃ (n : ℕ) (ψ : Fin n → V → ℤ) (a : Fin n → A), (∀ i, Good 𝔠 𝒰 (ψ i)) ∧ ∀ x, φ x = ∑ i, ψ i x • a i := by
  classical
  obtain ⟨⟨L, hL, s⟩, P, hP, q⟩ := h.tame
  let H (U : Submodule k V) := U.toAddSubgroup ⊓ away 𝔠.c P ⊓ away p L
  let key (U : Submodule k V) : Set (V ⧸ away p P) := (↑) '' (H U : Set V)
  have fin : (key '' {U | Kill 𝔠.c U φ}).Finite :=
    (finite_image (φ := ((↑) : V → V ⧸ away p P)) hL hP.full fun a h x => QuotientAddGroup.mk_add_of_mem x h).finite_subsets.subset
      (Set.image_subset_iff.2 fun U _ => Set.image_mono fun _ h => h.2)
  obtain ⟨T, hT, eT⟩ := Finset.subset_set_image_iff.1 fin.coe_toFinset.le
  obtain ⟨r, n, ψ, a, h1, h2⟩ := exists_sum_kl (c := 𝔠.c) (φ := φ) (away 𝔠.c P ⊓ away p L)
    ((finite_image (φ := φ) hL hP.full q).subset (Set.image_mono s)) (T.image H) (Finset.forall_mem_image.2 fun U hU =>
      ⟨fun _ h => ⟨h.1.2, h.2⟩, (kl_of_kill (hT hU) h.1 hP.full).restrict s⟩)
    (inf_le_left.trans (away_mono fun a k => q a (le_away k)))
  choose b hb using fun i => hA.2.iterate r (a i)
  have inj := hA.1.iterate r
  simp only [smul_iterate] at hb inj
  refine ⟨n, ψ, b, fun i => ?_, fun x => inj (by simp only [h2, ← hb, Finset.smul_sum, smul_comm (𝔠.c ^ r) (ψ _ x)])⟩
  obtain ⟨h3, h4, h5⟩ := h1 i
  have miss : ∀ U : Submodule k V, Miss 𝔠.d U φ → Miss 𝔠.d U (ψ i) := fun U ⟨M, hM, h⟩ => ⟨M, hM, fun u hu a ha => h4 _ fun v hv => by
    obtain ⟨z, k1, k2⟩ := Full.move hM.full hP.full hv.1
    rw [per_add (φ := φ) (q _ (le_away k2)), add_assoc]
    exact h u hu _ (add_mem ha (away_dvd 𝔠.dvd k1))⟩
  refine ⟨⟨⟨L, hL, fun x => not_imp_comm.1 fun k => h4 x fun v hv => by_contra fun e => k ((add_mem_cancel_right
    (show v ∈ away p L from hv.2)).1 (s _ e))⟩, P, hP, fun a k => h3 (q a k)⟩, miss _ h.2, fun U k => miss U (h.3 U k), fun S k1 k2 => ?_⟩
  obtain ⟨U, hU, e⟩ := Finset.mem_image.1 (eT.ge (fin.mem_toFinset.2 ⟨_, h.4 S k1 k2, rfl⟩))
  refine kill_iff.2 ((h5 _ (Finset.mem_image_of_mem H hU)).move fun v hv => ?_)
  obtain ⟨w, hw, e⟩ := e.le ⟨v, hv, rfl⟩
  exact ⟨w, ⟨hw.1.1, away_mono (fun a k => h3 (q a (le_away k))) hw.1.2⟩, h3 (q _ (QuotientAddGroup.eq_iff_sub_mem.1 e.symm))⟩

theorem extend_eq {R I : Type} [CommRing R] [Fintype I] {f : (V → ℤ) → R}
    (hf : ∀ φ ψ, Good 𝔠 𝒰 φ → Good 𝔠 𝒰 ψ → f (φ + ψ) = f φ + f ψ) {ψ : I → V → ℤ} (h : ∀ i, Good 𝔠 𝒰 (ψ i)) (r : I → R) :
    extend 𝔠 𝒰 f (fun x => ∑ i, ψ i x * r i) = ∑ i, f (ψ i) * r i := by
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin I
  rw [← e.symm.sum_comp fun i => f (ψ i) * r i]
  refine Classical.epsilon_spec (p := fun y : R => ∀ (n : ℕ) (ψ' : Fin n → V → ℤ) (r' : Fin n → R), (∀ i, Good 𝔠 𝒰 (ψ' i)) →
    (∀ x, ∑ i, ψ i x * r i = ∑ i, ψ' i x * r' i) → y = ∑ i, f (ψ' i) * r' i) ⟨∑ i, f (ψ i) * r i, fun n ψ' r' h' eq => ?_⟩
    n _ _ (fun _ => h _) fun x => (e.symm.sum_comp _).symm
  obtain ⟨S, _, x, b, hb⟩ := interpolate 𝔠 𝒰 ((Set.finite_range ψ).union (Set.finite_range ψ'))
  let F : goods 𝔠 𝒰 →+ R := .mk' (f ·) fun a b => hf _ _ a.2 b.2
  have key : ∀ g ∈ Set.range ψ ∪ Set.range ψ', Good 𝔠 𝒰 g → f g = ∑ s, F (b s) * g (x s) := fun g k l => by
    simp only [← zsmul_eq_mul', ← map_zsmul, ← map_sum]
    exact congrArg f ((hb g k l).trans (by simp))
  simp only [key _ (.inl ⟨_, rfl⟩) (h _), key _ (.inr ⟨_, rfl⟩) (h' _), Finset.sum_mul]
  rw [Finset.sum_comm, Finset.sum_comm (γ := Fin n)]
  simp only [mul_assoc, ← Finset.mul_sum, eq]

theorem good_axes_iff {J : Type} [Fintype J] [Nonempty J] (φ : (J → k) → ℤ) :
    Good 𝔠 (Set.range fun i => LinearMap.ker (LinearMap.proj i : (J → k) →ₗ[k] k)) φ ↔
      ∃ (n : ℕ) (ψ : Fin n → J → k → ℤ), (∀ a i, Good 𝔠 (∅ : Set (Submodule k k)) (ψ a i)) ∧ ∀ x, φ x = ∑ a, ∏ i, ψ a i (x i) := by
  classical
  refine ⟨fun h => ?_, fun ⟨n, ψ, h, e⟩ => ?_⟩
  · obtain ⟨S, _, x, b, hb⟩ := interpolate 𝔠 (∅ : Set (Submodule k k)) (Set.finite_iUnion (finite_slices h.1))
    have key : ∀ T : Finset J, ∃ (I : Type) (_ : Fintype I) (y : I → J → k) (ψ : I → J → goods 𝔠 (∅ : Set (Submodule k k))),
        ∀ z, φ z = ∑ a, φ (T.piecewise (y a) z) * ∏ i ∈ T, (ψ a i).1 (z i) := fun T => by
      induction T using Finset.induction with
      | empty => exact ⟨Unit, inferInstance, 0, 0, by simp⟩
      | insert i T hi ih =>
        obtain ⟨I, _, y, ψ, e⟩ := ih
        refine ⟨I × S, inferInstance, fun a => update (y a.1) i (x a.2), fun a => update (ψ a.1) i (b a.2), fun z => ?_⟩
        rw [e, Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun a _ => ?_
        have h1 := congrFun (hb _ (Set.mem_iUnion.2 ⟨i, T.piecewise (y a) z, rfl⟩) (good_slice h i _)) (T.piecewise (y a) z i)
        simp only [update_eq_self, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at h1
        rw [h1, Finset.sum_mul]
        refine Finset.sum_congr rfl fun s _ => ?_
        rw [Finset.prod_insert hi, mul_assoc]
        refine congrArg₂ (φ · * ·) (funext fun j => ?_) (congrArg₂ (· * ·) (by simp [hi]) (Finset.prod_congr rfl fun j k => ?_))
        · by_cases e : j = i <;> simp [Finset.piecewise, e]
        · simp [ne_of_mem_of_not_mem k hi]
    obtain ⟨I, _, y, ψ, e⟩ := key .univ
    obtain ⟨n, ⟨q⟩⟩ := Finite.exists_equiv_fin I
    obtain ⟨j⟩ := ‹Nonempty J›
    refine ⟨n, fun a i => (if i = j then φ (y (q.symm a)) else 1) • (ψ (q.symm a) i).1,
      fun a i => AddSubgroup.zsmul_mem _ (ψ _ i).2 _, fun z => ?_⟩
    rw [e, ← q.symm.sum_comp]
    simp only [Pi.smul_apply, smul_eq_mul, Finset.prod_mul_distrib, Fintype.prod_ite_eq', Finset.piecewise_univ]
  · rw [show φ = ∑ a, fun x => ∏ i, ψ a i (x i) from funext fun x => by simp [e]]
    exact (goods 𝔠 (axes k J)).sum_mem fun a _ => good_prod (h a)

instance neBot_comap (b : FiniteAdeleRing (𝓞 k) k) : ((𝓝 b).comap (algebraMap k _)).NeBot := 
  comap_neBot_iff_frequently.2 (mem_closure_iff_frequently.1 (Z.K.Ad.denseRange_algebraMap b))

namespace Tm
variable {L Q : AddSubgroup V} {b b' : FiniteAdeleRing (𝓞 k) k}

abbrev fl (b : FiniteAdeleRing (𝓞 k) k) : Filter k := (𝓝 b).comap (algebraMap k _)

theorem eventually_eventually_mul {P : k → Prop} (h : ∀ᶠ y in fl (b * b'), P y) : ∀ᶠ y in fl b, ∀ᶠ y' in fl b', P (y * y') :=
  have : Tendsto (fun a : k × k => a.1 * a.2) (fl b ×ˢ fl b') (fl (b * b')) := tendsto_comap_iff.2 (by
    simp only [comp_def, map_mul]; exact (tendsto_comap.comp tendsto_fst).mul (tendsto_comap.comp tendsto_snd))
  (this.eventually h).curry

theorem eventually_eventually_sub {P : k → Prop} (h : ∀ᶠ y in fl (b - b'), P y) : ∀ᶠ y in fl b, ∀ᶠ y' in fl b', P (y - y') :=
  have : Tendsto (fun a : k × k => a.1 - a.2) (fl b ×ˢ fl b') (fl (b - b')) := tendsto_comap_iff.2 (by
    simp only [comp_def, map_sub]; exact (tendsto_comap.comp tendsto_fst).sub (tendsto_comap.comp tendsto_snd))
  (this.eventually h).curry

theorem self_of_eventually_algebraMap {P : k → Prop} {y : k} (h : ∀ᶠ y in fl (algebraMap k _ y), P y) : P y := (eventually_comap.1 h).self_of_nhds y rfl

variable (b) in
theorem cauchy (hQ : Full Q) (x : V) : ∀ᶠ y in fl b, ∀ᶠ y' in fl b, y • x - y' • x ∈ Q := by
  simp only [← sub_smul]
  obtain ⟨n, n0, hn⟩ := hQ.all fun i => (RingOfIntegers.basis k i : k) • x
  have h1 : ∀ᶠ y in fl (algebraMap k _ (n : k)⁻¹ * 0), ((n : k) * y) • x ∈ Q := by
    rw [mul_zero]
    refine ⟨_, Z.K.Ad.isOpen_integral_finiteAdeles₂.mem_nhds (zero_mem _), fun y h => ?_⟩
    obtain ⟨a, rfl⟩ := Z.K.Ad.of_alg_mem (x := y) h
    rw [← (RingOfIntegers.basis k).sum_repr a]
    simp only [Set.mem_setOf, map_sum, map_zsmul, Finset.mul_sum, Finset.sum_smul]
    exact sum_mem fun i _ => by rw [mul_smul_comm, smul_assoc, mul_smul, Nat.cast_smul_eq_nsmul]; exact zsmul_mem (hn i) _
  refine eventually_eventually_sub (P := (· • x ∈ Q)) ?_
  rw [sub_self]
  exact (self_of_eventually_algebraMap (eventually_eventually_mul h1)).mono fun y h => by simpa [n0] using h

theorem near_one (e : b * b' = 1) (hQ : Full Q) (x : V) : ∀ᶠ y in fl b, ∀ᶠ y' in fl b', x - (y * y') • x ∈ Q :=
  eventually_eventually_mul (P := fun y => x - y • x ∈ Q) (by simpa only [e, map_one, one_smul] using self_of_eventually_algebraMap (cauchy (algebraMap k _ 1) hQ x))

variable (b) in
theorem exists_near (hL : IsLattice L) : ∃ f : V →+ V, ∀ᶠ y in fl b, ∀ x ∈ L, f x - y • x ∈ L := by
  obtain ⟨s, hs⟩ := hL.fg
  obtain ⟨y₀, h⟩ := (s.eventually_all.2 fun x _ => cauchy b hL.full x).exists
  exact ⟨smulAddHom k V y₀, (s.eventually_all.2 h).mono fun y h =>
    hs.ge.trans ((AddSubgroup.closure_le (L.comap (smulAddHom k V y₀ - smulAddHom k V y))).2 h)⟩

variable (m b) in
theorem exists_small (hL : IsLattice L) : ∃ Q, IsLattice Q ∧ ∀ᶠ y in fl b, ∀ x ∈ away m Q, y • x ∈ away m L := by
  obtain ⟨f, h⟩ := exists_near b hL
  exact ⟨_, lat_inf hL (Full.comap hL.full f), h.mono fun y h _ =>
    away_map (smulAddHom k V y) fun x k => by simpa using L.sub_mem (x := f x) k.2 (h x k.1)⟩

theorem dil_eq {x a} (h : ∀ᶠ y in fl b, φ (y • x) = a) : dil b φ x = a :=
  let ⟨_, h1, h2⟩ := (h.and (Classical.epsilon_spec (p := fun a => ∀ᶠ y in fl b, φ (y • x) = a) ⟨a, h⟩)).exists; h2.symm.trans h1

end Tm

theorem IsTame.eventually_dil (h : IsTame m φ) (b : FiniteAdeleRing (𝓞 k) k) (x : V) :
    ∀ᶠ y : k in (𝓝 b).comap (algebraMap k _), φ (y • x) = dil b φ x := by
  obtain ⟨y₀, k⟩ := (cauchy b (full_per h) x).exists
  replace k := k.mono fun _ k => (per_eq k).symm
  rwa [dil_eq k]

theorem IsTame.dil_mul (h : IsTame m φ) (b b' : (FiniteAdeleRing (𝓞 k) k)ˣ) : dil (b * b').val φ = dil b.val (dil b'.val φ) := 
  funext fun x => (dil_eq ((eventually_eventually_mul (h.eventually_dil (b.val * b'.val) x)).mono fun y k => dil_eq (by simpa only [smul_smul, mul_comm y, Units.val_mul] using k))).symm

theorem Tm.tame_dil (h : IsTame m φ) (b : (FiniteAdeleRing (𝓞 k) k)ˣ) : IsTame m (dil b.val φ) := by
  obtain ⟨⟨L, hL, s⟩, P, hP, q⟩ := id h
  obtain ⟨f, hf⟩ := exists_near b⁻¹.val hL
  obtain ⟨Q, hQ, sm⟩ := exists_small m b.val hP
  have hM := lat_sup hL (fg_map hL.fg f)
  refine ⟨⟨_, hM, fun x ne => ?_⟩, Q, hQ, fun a ha x => dil_eq ?_⟩
  · obtain ⟨y, h1, h2⟩ := (hf.and (near_one b.inv_mul hM.full x)).exists
    obtain ⟨y', h2, h3⟩ := (h2.and (h.eventually_dil b.val x)).exists
    have := away_map (Q := L ⊔ L.map f) (smulAddHom k V y) (fun x k => by
      simpa using sub_mem (AddSubgroup.mem_sup_right (L.mem_map_of_mem f k)) (AddSubgroup.mem_sup_left (h1 x k))) (s _ (h3.trans_ne ne))
    simpa [mul_smul] using add_mem (le_away h2) this
  · filter_upwards [sm, h.eventually_dil b.val x] with y h1 h2
    rw [smul_add, q _ (h1 a ha), h2]

theorem Tm.kill_dil (t : IsTame m φ) (b : (FiniteAdeleRing (𝓞 k) k)ˣ) (h : Kill c U φ) : Kill c U (dil b.val φ) := by
  obtain ⟨I, _, v, r, h1, h2, h3⟩ := kill_iff.1 h
  obtain ⟨z, hz⟩ := (eventually_all.2 fun i => near_one b.inv_mul (full_per t) (v i)).exists
  simp only [mul_comm z, mul_smul] at hz
  refine kill_iff.2 ⟨I, _, fun i => z • v i, r, h1, fun i => ?_, fun x => ?_⟩
  · obtain ⟨hU, n, hn⟩ := h2 i
    refine ⟨U.smul_mem z hU, n, fun x => dil_eq ?_⟩
    filter_upwards [hz i, t.eventually_dil b.val x] with y h1 h2
    exact (per_eq (by convert sub_mem hn (nsmul_mem h1 (c ^ n)) using 1; module)).trans h2
  · obtain ⟨y, hy⟩ := (eventually_all.2 fun i => (hz i).and (t.eventually_dil b.val (x + z • v i))).exists
    simp only [← (hy _).2, smul_add, ← per_add (hy _).1, h3]

theorem Tm.miss_dil (b : FiniteAdeleRing (𝓞 k) k) : Miss c U φ → Miss c U (dil b φ) := fun ⟨_, hL, h⟩ =>
  let ⟨Q, hQ, sm⟩ := exists_small c b hL
  ⟨Q, hQ, fun u hu a ha => dil_eq (sm.mono fun y k => by rw [smul_add]; exact h _ (U.smul_mem y hu) _ (k a ha))⟩

theorem IsThetaAdmissible.dil (h : IsThetaAdmissible m 𝒰 φ) (b : (FiniteAdeleRing (𝓞 k) k)ˣ) : IsThetaAdmissible m 𝒰 (dil b.val φ) := 
  ⟨tame_dil h.1 b, dil_eq (.of_forall fun y => by simp [h.2]), fun U a _ k => dil_eq (.of_forall fun y => h.3 U a _ (U.smul_mem y k)),
    fun T a k => (h.4 T a k).imp fun _ => And.imp_right (kill_dil h.1 b)⟩

theorem Good.dil (h : Good 𝔠 𝒰 φ) (b : (FiniteAdeleRing (𝓞 k) k)ˣ) : Good 𝔠 𝒰 (Op.dil b.val φ) := 
  ⟨tame_dil h.1 b, miss_dil _ h.2, fun U k => miss_dil _ (h.3 U k), fun T a k => kill_dil h.1 b (h.4 T a k)⟩

end ArtinSoluble.L.Op
