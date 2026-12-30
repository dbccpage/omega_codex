import Gln.AnabelianGeometry.GrothendieckTeichmuller.ProfiniteGroups.GroupLemmas.Preliminaries
import Gln.AnabelianGeometry.GrothendieckTeichmuller.ProfiniteGroups.GroupLemmas.Order
import Gln.AnabelianGeometry.GrothendieckTeichmuller.FundamentalGroups.GrothendieckTeichmuller.Lemmas

namespace PadicSections.GrothendieckTeichmullerTheory
open ModuliFrameLemmas

theorem PointPushingConjugation.cx (H : PureBraidPremises) {I : Type} [Finite I] (a : M I) (u : I) (U : Subgroup (G (M I)))
    (hU : OpenIn U (PointPushingSubgroup u a)) {p : G (M I)} (hp : p ∈ PointPushingSubgroup u a) (h : ∀ s ∈ U, Commute p s) :
    p = 1 := by
  by_cases hn : Nat.card I ≤ 2
  · have h1 : p ∈ ProfiniteFundamentalGroup a := hp.1
    rwa [(H.on I a a).1 hn, Subgroup.mem_bot] at h1
  obtain ⟨o, -, ho⟩ := ((H.ord I).1 [] (by simp [Lam])).2.1 u
  obtain ⟨g, hg⟩ := (H.fr I o a).1
  obtain ⟨e, he⟩ := FiniteOrderEnumeration.sort o
  obtain ⟨n, hn1⟩ : ∃ n, Nat.card I = n + 1 := ⟨Nat.card I - 1, by omega⟩
  have h2 : 2 ≤ n := by omega
  let e' : Fin (n + 1) ≃ I := (finCongr hn1.symm).trans e
  have hm : StrictMono (o ∘ e') := fun x y hxy => he (by simpa [e'] using hxy)
  have hu : e' (Fin.last n) = u := by
    apply o.injective
    refine le_antisymm (ho _) ?_
    have := hm.monotone (Fin.le_last (e'.symm u))
    simpa using this
  have h0 := H.sb I n e' o a g h2 hm hg
  extract_lets t y x at h0
  obtain ⟨-, hf, hc, -⟩ := h0
  clear_value x
  have hr : Set.range (fun i : Fin n => x i) = x '' Set.Iio n := by
    ext y
    constructor
    · rintro ⟨i, rfl⟩
      exact ⟨i, i.2, rfl⟩
    · rintro ⟨i, hi, rfl⟩
      exact ⟨⟨i, hi⟩, rfl⟩
  rw [hu, ← hr] at hc
  rw [← hc] at hp hU
  exact (H.h2.cx _ _ _ hf p hp).2.2 (Fin.nontrivial_iff_two_le.2 h2) U hU h

theorem PointPushingConjugation.conj {I : Type} {A : Set I} {a : M I} {t d : G (M I)} (ht : IsClusterTwist A a t)
    (hd : d ∈ ProfiniteFundamentalGroup a) : IsClusterTwist A a (d * t * d⁻¹) := by
  obtain ⟨b, γ, h, s, hs, rfl⟩ := ht
  exact ⟨b, γ, h, d * s, P.mul (mem_Pi.1 hd) hs, by group⟩

theorem PointPushingConjugation.tor (H : PureBraidPremises) {I : Type} [Finite I] (a : M I) (A : Set I) :
    ∃ o g, Tor o [A] a g := by
  have hl : Lam [A] := by simp [Lam, AreCompatibleSets]
  obtain ⟨o, ho⟩ := ((H.ord I).1 [A] hl).1
  obtain ⟨g, hg⟩ := (H.fr I o a).1
  exact ⟨o, g, hg, hl, ho⟩

theorem PointPushingConjugation.lift (H : PureBraidPremises) (hcu : CuspGroups₅) {I J : Type} [Finite I] [Finite J] (j : J ↪ I) (a : M I)
    {u v : J} (hv : v ≠ u) {t' : G (M J)} (ht' : IsClusterTwist {u, v} (fg j a) t') :
    ∃ t, IsClusterTwist {j u, j v} a t ∧ profinitePathMap (fg j) t = t' := by
  obtain ⟨o, g, hg, -, ho⟩ := PointPushingConjugation.tor H a {j u, j v}
  have hi : Itv o {j u, j v} := ho _ (by simp)
  obtain ⟨g', hg', hgg⟩ := ((H.fr I o a).2.2 g hg).2.2.2.2 J j
  have hi' : Itv (j.trans o) (j ⁻¹' {j u, j v}) :=
    fun i h1 k h2 x h3 h4 => hi (j i) h1 (j k) h2 (j x) h3 h4
  have h1 := (((H.fr J _ _).2.2 g' hg').1 _ hi').2
  rw [← hgg _ hi] at h1
  have he : j ⁻¹' {j u, j v} = {u, v} := by
    ext x; simp
  rw [he] at h1
  obtain ⟨d', hd', rfl⟩ := ((hcu J (fg j a) u (some v) (by simpa using hv)).1 _ h1).2.1 t' ht'
  obtain ⟨d, hd, rfl⟩ := ((H.on I a a).2 J j).1 (mem_Pi.1 hd'.1)
  refine ⟨_, PointPushingConjugation.conj (((H.fr I o a).2.2 g hg).1 _ hi).2 (mem_Pi.2 hd), ?_⟩
  rw [map_mul, map_mul, map_inv]

theorem PointPushingConjugation.key (H : PureBraidPremises) (hte : TorusEmbedsInAbelianisation) (hcu : CuspGroups₅) (n : ℕ) : ∀ (I : Type) [Finite I],
    Nat.card I = n → ∀ (a : M I) (u : I), ∀ c ∈ ProfiniteFundamentalGroup a,
    (∀ v, v ≠ u → ∀ t, IsClusterTwist {u, v} a t → Commute c t) → c = 1 := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro I _ hn a u c hc h
  by_cases h2 : Nat.card I ≤ 2
  · rwa [(H.on I a a).1 h2, Subgroup.mem_bot] at hc
  have : Nontrivial I := Finite.one_lt_card_iff_nontrivial.1 (by omega)
  obtain ⟨w, hw⟩ := exists_ne u
  obtain ⟨o, g, hT⟩ := PointPushingConjugation.tor H a {w, u}
  have ht : IsClusterTwist {w, u} a (g {w, u}) := (((H.fr I o a).2.2 g hT.1).1 _ (hT.2.2 _ (by simp))).2
  have hlt : Nat.card {i // i ≠ w} < n := hn ▸ Finite.card_subtype_lt (x := w) (by simp)
  have A : ∀ c ∈ ProfiniteFundamentalGroup a, (∀ v, v ≠ u → ∀ t, IsClusterTwist {u, v} a t → Commute c t) →
      c ∈ PointPushingSubgroup w a ∧ c ∈ cl {g {w, u}} := by
    intro c hc h
    have h1 : c ∈ PointPushingSubgroup w a := by
      refine ⟨hc, ?_⟩
      refine ih _ hlt {i // i ≠ w} rfl (fg (Function.Embedding.subtype (· ≠ w)) a) ⟨u, hw.symm⟩
        (profinitePathMap (fg (Function.Embedding.subtype (· ≠ w))) c) (mem_Pi.2 (P.map _ (mem_Pi.1 hc))) ?_
      intro v hv t' ht'
      obtain ⟨t, h3, rfl⟩ := PointPushingConjugation.lift H hcu _ a hv ht'
      exact (h v.1 (fun e => hv (Subtype.ext e)) t h3).map _
    refine ⟨h1, ((hcu I a w (some u) (by simpa using hw.symm)).1 _ ht).2.2.1 1 one_pos c h1 ?_⟩
    have h4 := h w hw (g {w, u}) (by rw [Set.pair_comm u w]; exact ht)
    rw [pow_one, h4.eq, mul_inv_cancel_right]
    exact Subgroup.le_topologicalClosure _ (Subgroup.subset_closure rfl)
  have hb := (hte I o _ a g hT).2.1
  have he : GrothendieckTeichmullerTheory.tor [{w, u}] g = cl {g {w, u}} := by simp [GrothendieckTeichmullerTheory.tor]
  rw [he] at hb
  refine PointPushingConjugation.cx H a w (PointPushingSubgroup w a) ⟨le_rfl, ⟨⊤, inferInstanceAs (⊤ : Subgroup _).Normal⟩,
    inf_le_left⟩ (A c hc h).1 ?_
  intro p hp
  have hp' : p ∈ ProfiniteFundamentalGroup a := hp.1
  have h5 := (A (p * c * p⁻¹) (mul_mem (mul_mem hp' hc) (inv_mem hp')) (by
    intro v hv t h6
    have h7 := (h v hv _ (PointPushingConjugation.conj h6 (inv_mem hp'))).map (MulAut.conj p)
    simpa [mul_assoc] using h7)).2
  have h8 : p * c * p⁻¹ * c⁻¹ ∈ cl {g {w, u}} ⊓ dr (ProfiniteFundamentalGroup a) :=
    Subgroup.mem_inf.2 ⟨mul_mem h5 (inv_mem (A c hc h).2),
      Subgroup.le_topologicalClosure _ (Subgroup.commutator_mem_commutator hp' hc)⟩
  rw [hb, Subgroup.mem_bot, mul_inv_eq_one, mul_inv_eq_iff_eq_mul] at h8
  exact h8.symm

theorem PointPushingConjugation.nm {I : Type} {a : M I} {u : I} {c p : G (M I)} (hc : c ∈ ProfiniteFundamentalGroup a) (hp : p ∈ PointPushingSubgroup u a) :
    c * p * c⁻¹ ∈ PointPushingSubgroup u a :=
  Subgroup.mem_inf.2 ⟨mul_mem (mul_mem hc hp.1) (inv_mem hc),
    (MonoidHom.normal_ker _).conj_mem p hp.2 c⟩

theorem PointPushingConjugation.as (H : PureBraidPremises) (hte : TorusEmbedsInAbelianisation) (hfxl : LastPointFixedGroup) (htw : TwistStatement) (htl : ForgetOntoCentralisers) (hcu : CuspGroups₅) : OpenFibreSubgroupTrivialCentraliser := by
  intro I _ a u U ⟨_, N, hN⟩ c hc h
  refine PointPushingConjugation.key H hte hcu _ I rfl a u c hc fun v hv p ht => ?_
  have hp : p ∈ PointPushingSubgroup u a := ((hcu I a u (some v) (by simpa using hv)).1 p ht).1
  have h1 : c * p * c⁻¹ * p⁻¹ = 1 := by
    refine PointPushingConjugation.cx H a u (PointPushingSubgroup u a ⊓ N.toSubgroup) ⟨inf_le_left, N, le_rfl⟩
      (mul_mem (PointPushingConjugation.nm hc hp) (inv_mem hp)) fun s hs => ?_
    have h2 := h s (hN hs)
    have h3 := h (p⁻¹ * s * p⁻¹⁻¹) (hN ⟨PointPushingConjugation.nm (inv_mem hp.1) hs.1,
      N.isNormal'.conj_mem s hs.2 p⁻¹⟩)
    have h4 : Commute (p * c⁻¹ * p⁻¹) s := by
      simpa [mul_assoc] using h3.inv_left.map (MulAut.conj p)
    simpa only [mul_assoc] using h2.mul_left h4
  rwa [mul_inv_eq_one, mul_inv_eq_iff_eq_mul] at h1

end PadicSections.GrothendieckTeichmullerTheory
