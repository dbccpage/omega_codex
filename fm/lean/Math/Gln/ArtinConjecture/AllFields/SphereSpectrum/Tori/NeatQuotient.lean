import Gln.ArtinConjecture.AllFields.SphereSpectrum.Tori.CyclicTowerStages
import Gln.ArtinConjecture.AllFields.Complexes.OrdinaryChains.Stages.CyclicStep
noncomputable section
namespace ArtinAllFields.SphereSpectrum.DeepPrimeTori
open ArtinSoluble Fld StageFunctoriality Function Filter
variable {p N n k l : ℕ} [Fact p.Prime] {E : ImagQuad p} {L : ℕ → Fld E} {S : (L 0).Lev} {γ : 𝔾 p} (T : IsTower L S γ n)

namespace IsTower
include T in
theorem cyc (h : k ≤ l) (hl : l ≤ n) : IsCyc (L k).G (L l).G (γ ^ p ^ k) (p ^ (l - k)) :=
  (T.base k (h.trans hl)).step (by rw [pow_mul_pow_sub p h]; exact T.base l hl) (T.anti k l h hl)

abbrev act : (T.lev n).H →ₜ* (T.lev n).H := (T.base n le_rfl).act _

theorem iter (h : k ≤ n) (x) : T.act^[p ^ k] x = (T.cyc h le_rfl).act (T.lev n) x :=
  conj_iterate_eq_conj_pow (T.lev n) _ (S.isLevel.stable γ (T.base n le_rfl).mem) ..

theorem iter_apply (j : ℕ) (t i) : (torMap N T.act)^[j] t i = T.act^[j] (t i) :=
  Semiconj.iterate_right (f := fun t : (T.lev n).Tor N => t i) (ga := torMap N T.act) (gb := T.act) (fun _ => rfl) j t

theorem order (t) : (torMap N T.act)^[p ^ n] t = t := funext fun i => by
  rw [T.iter_apply, T.iter le_rfl]; exact conj_eq_self_of_mem _ _ (T.cyc le_rfl le_rfl).mem _

theorem inc_act (h : k ≤ n) (x) : inc (T.lev k) (T.lev n) ((T.base k h).act _ x) = T.act (inc (T.lev k) (T.lev n) x) := by
  obtain ⟨s, e⟩ := (L n).K.exists_ofSeq γ
  have a (k) (h : k ≤ n) : Into (T.lev k) (T.lev k) s ∧ ∀ x, (T.base k h).act (T.lev k) x = limitTorusMap _ _ s x := by
    have c := (T.base k h).congr (T.anti k n h le_rfl e)
    have i : Into (T.lev k) (T.lev k) s := ⟨c.conj' c.mem, c.lev (S := S) rfl⟩
    exact ⟨i, by rw [i.limitTorusMap_eq_conj (c.conj _ c.mem)]; exact conj_congr_of_inv_mul_mem _ _ _ (T.anti k n h le_rfl e)⟩
  have i : Into (T.lev k) (T.lev n) 1 := into_one (T.anti k n h le_rfl) rfl
  rw [(a k h).2, (a n le_rfl).2, i.limitTorusMap_limitTorusMap (a k h).1, (a n le_rfl).1.limitTorusMap_limitTorusMap i, one_mul, mul_one]

theorem eventually_wild_part_eq_one (h : k ≤ n) {x : (L k).IdeleSequence} (t : ∀ᶠ m in NatHyperfilter, x m ^ p = 1) (e : prt _ (pPlaces p) (inc (T.lev k) (T.lev n) ((T.lev k).localArtinSymbol x)) = 1) :
    ∀ᶠ m in NatHyperfilter, ArtinAllFields.Cx.part (ArtinAllFields.Cx.wild p ((L k).StageField m)) (x m) = 1 := by
  obtain ⟨c, tor⟩ := wild_torsion (L k)
  filter_upwards [t, tor, prt_pow_of_isStable (T.lev k) (isLevel_pPlaces _).stable (isSt_wild _) S.isLevel.pPlaces_subset
    ((T.cyc h le_rfl).inj (S := T.lev k) (S' := T.lev n) rfl (isLevel_pPlaces _).stable (fun _ _ w => .inl ⟨p, w⟩) e) c] with m t tor ⟨y, a, b⟩
  rw [← b, tor y a (c + 1) (by rw [pow_succ, pow_mul, b, ← map_pow, t, map_one])]

theorem letters {Y : Type} {φ : S.LevelClassGroup → Y} {la : ∀ m k, (ArtinAllFields.Cx.Af ((L k).StageField m))ˣ → Y} {s} (e : γ⁻¹ * ofSeq p s ∈ (L n).G)
    (H : ∀ k ≤ n, ∀ x : (L k).IdeleSequence, ∀ᶠ m in NatHyperfilter, la m k (x m) = φ (downCl T.le S n k ((T.lev k).recCl x))) :
    ∀ᶠ m in NatHyperfilter, (∀ k ≤ n, ∀ x, la m k (up (L k) (L k) m (s m) x) = la m k x) ∧ ∀ k < n, ∀ x, la m (k + 1) (up (L k) (L (k + 1)) m 1 x) = la m k x := by
  have dn (k c) : downCl T.le S n k c = Cl.map (K := (L 0).G) (L := (L k).G) (S := S.set) (T.le k) le_rfl c ^ p ^ (n - k) := rfl
  have cg {F : Fld E} (S : F.Lev) {x y : F.IdeleSequence} (h : ∀ᶠ m in NatHyperfilter, x m = y m) : S.recCl x = S.recCl y := by
    rw [← div_eq_one, ← map_div, S.isRecCl.unram _ (h.mono fun m e v _ => by simp [e]), map_div, localArtinSymbol_congr S h, div_self', map_one]
  refine (all_le fun k h => eventually_forall fun x => ?_).and (all_lt fun k h => eventually_forall fun x => ?_)
  · filter_upwards [H k h x, H k h fun m => up (L k) (L k) m (s m) (x m)] with m a b
    rw [a, b, dn, dn, norm_recCl S (T.le k), norm_recCl S (T.le k),
      cg S (((T.base k h).congr (T.anti k n h le_rfl e)).stage.mono fun m c => c.ideles.norm_act (x m))]
  filter_upwards [H k h.le x, H (k + 1) h fun m => up (L k) (L (k + 1)) m 1 (x m)] with m a b
  have c := T.cyc (k.le_add_right 1) h
  rw [a, b, downCl, downCl, show n - k = (k + 1 - k) + (n - (k + 1)) by omega, pow_add, pow_mul]
  congr 2
  obtain ⟨_, -, -, z⟩ := c.exists_seq (S := T.lev k) (S' := T.lev (k + 1)) rfl
  rw [← map_pow, ← map_pow, ← cg (T.lev k) (y := x ^ _) (z.mono fun m c => c.norm_inc (x m)), ← norm_recCl (T.lev k) c.le]
  obtain ⟨g, q, -⟩ := (L (k + 1)).exists_artin fun m => up (L k) (L (k + 1)) m 1 (x m)
  rw [q, q, map_toCl (T.lev k) c.le]
  exact (map_toCl S (T.le (k + 1)) g).trans (map_toCl S (T.le k) (Fld.res c.le g)).symm

theorem chars {Y : Type} (f : S.Tor N → (T.lev n).Tor N → Y) (g : Y → Y) (eq : ∀ a t, f a (torMap N T.act t) = g (f a t))
    {τ : ∀ m k, Torus ((L k).StageField m) N → Y} {s} (e : γ⁻¹ * ofSeq p s ∈ (L n).G)
    (H : ∀ k ≤ n, ∀ t : Fin N → (L k).IdeleSequence, ∀ᶠ m in NatHyperfilter, τ m k (t · m) =
      f (fun i => (T.lev k).mapH S (T.le k) ((T.lev k).localArtinSymbol (t i)) ^ p ^ (n - k)) fun i => inc _ (T.lev n) ((T.lev k).localArtinSymbol (t i))) :
    ∀ᶠ m in NatHyperfilter, (∀ k ≤ n, ∀ t, τ m k (up (L k) (L k) m (s m) ∘ t) = g (τ m k t)) ∧ ∀ k < n, ∀ t, τ m (k + 1) (up (L k) (L (k + 1)) m 1 ∘ t) = τ m k t := by
  refine (all_le fun k h => eventually_forall fun t => ?_).and (all_lt fun k h => eventually_forall fun t => ?_)
  · filter_upwards [H k h fun i m => t m i, H k h fun i m => up (L k) (L k) m (s m) (t m i)] with m a b
    rw [comp_def, a, b, ← eq]
    simp only [← (T.base k h).act_localArtinSymbol (S := S) (S' := T.lev k) rfl (T.anti k n h le_rfl e), (T.base k h).norm_act (S := S) (S' := T.lev k) rfl, T.inc_act h]; rfl
  filter_upwards [H k h.le fun i m => t m i, H (k + 1) h fun i m => up (L k) (L (k + 1)) m 1 (t m i)] with m a b
  have c := T.cyc (k.le_add_right 1) h
  have q (x : (L k).IdeleSequence) : (T.lev (k + 1)).localArtinSymbol (fun m => up (L k) (L (k + 1)) m 1 (x m)) = inc (T.lev k) _ ((T.lev k).localArtinSymbol x) :=
    ((into_one (S := T.lev k) (S' := T.lev (k + 1)) c.le rfl).limitTorusMap_localArtinSymbol x).symm
  rw [comp_def, a, b]
  congr 1 <;> funext i <;> rw [q]
  · rw [← StageFunctoriality.norm_norm (S' := T.lev k) (S'' := T.lev (k + 1)) (T.le k) c.le rfl, c.norm_inc (S := T.lev k) (S' := T.lev (k + 1)) rfl, map_pow, ← pow_mul, ← pow_add]
    congr 2; omega
  · exact inc_inc (S := T.lev k) (S' := T.lev (k + 1)) (S'' := T.lev n) c.le (T.anti _ n h le_rfl) rfl rfl _

variable (Λ : Subgroup ((T.lev n).Tor N)) (c : ℕ) (closed : IsClosed (Λ : Set ((T.lev n).Tor N))) (stable : ∀ t ∈ Λ, torMap N T.act t ∈ Λ)
    (range : ∀ k ≤ n, ∀ t, (torMap N T.act)^[p ^ k] t / t ∈ Λ → ∃ y, torMap N (inc (T.lev k) (T.lev n)) y / t ∈ Λ)
    (neat : ∀ t y : (T.lev n).Tor N, t ^ p = 1 → y ^ p ^ c / t ∈ Λ → ∀ i, prt _ (pPlaces p) (t i) = 1)
include closed stable range neat

theorem exists_of_subgroup' :
    ∃ Q : Tori T.le S N n, (∀ k t, Q.q k t = Q.q n (torMap N (inc (T.lev k) (T.lev n)) t)) ∧ Q.c = c ∧ (∀ t, Q.q n (torMap N T.act t) = Q.g (Q.q n t)) ∧
      ∀ k, (Q.q k).toMonoidHom.ker = Λ.comap (torMap N (inc (T.lev k) (T.lev n))).toMonoidHom := by
  obtain ⟨𝒬, _, _, _, π, f, sj, ker, hf⟩ : ∃ (𝒬 : Type) (_ : CommGroup 𝒬) (_ : TopologicalSpace 𝒬) (_ : IsFiniteZpModule p 𝒬) (π : (T.lev n).Tor N →ₜ* 𝒬) (f : 𝒬 →* 𝒬),
      Surjective π ∧ (∀ x y, π x = π y ↔ x / y ∈ Λ) ∧ Semiconj π (torMap N T.act) f :=
    let π : _ →ₜ* _ ⧸ Λ := ⟨QuotientGroup.mk' Λ, QuotientGroup.continuous_mk⟩
    ⟨_ ⧸ Λ, _, _, .of_surjective π QuotientGroup.mk_surjective, π, QuotientGroup.map Λ Λ (torMap N T.act).toMonoidHom stable, QuotientGroup.mk_surjective,
      fun _ _ => QuotientGroup.eq_iff_div_mem, fun _ => rfl⟩
  have o : ∀ x, f^[p ^ n - 1 + 1] x = x := sj.forall.2 fun t => by rw [Nat.sub_add_cancel NeZero.one_le, ← hf.iterate_right, T.order]
  obtain ⟨g, hg⟩ : ∃ g : MulAut 𝒬, ∀ t, π (torMap N T.act t) = g (π t) :=
    ⟨⟨⟨f, f^[p ^ n - 1], o, fun x => (iterate_succ_apply' ..).symm.trans (o x)⟩, f.map_mul⟩, hf⟩
  have it (j : ℕ) (t) : (g ^ j) (π t) = π ((torMap N T.act)^[j] t) := by
    induction j with
    | zero => rfl
    | succ j ih => rw [pow_succ', MulAut.mul_apply, ih, ← hg, iterate_succ_apply']
  refine ⟨⟨𝒬, g, fun k => π.comp (torMap N (inc (T.lev k) (T.lev n))), c, MulEquiv.ext (sj.forall.2 fun t => by rw [it, T.order]; rfl),
    fun k h x => ⟨?_, fun e => ?_⟩, fun k h _ t => ?_, ?_⟩, fun k t => congrArg π (funext fun i => (inc_self (inc (T.lev k) (T.lev n) (t i))).symm),
    rfl, fun t => .trans (congrArg π (funext fun i => T.inc_act le_rfl _)) (hg _),
    fun k => Subgroup.ext fun t => by simpa using ker (torMap N (inc (T.lev k) (T.lev n)) t) 1⟩
  · rintro ⟨t, rfl⟩
    exact (it ..).trans (congrArg π (funext fun i => by rw [T.iter_apply, T.iter h]; exact (T.cyc h le_rfl).act_inc (S := T.lev k) rfl _))
  · obtain ⟨t, rfl⟩ := sj x
    exact (range k h t (by rwa [it, ker] at e)).imp fun _ => (ker _ _).2
  · show π (fun i => inc (T.lev k) (T.lev n) ((T.lev n).mapH (T.lev k) ‹_› (t i))) = Tr.layerNorm p n g k (π fun i => inc (T.lev n) (T.lev n) (t i))
    simp only [Tr.layerNorm, MonoidHom.finsetProd_apply, MulEquiv.coe_toMonoidHom, ← pow_mul, it, ← map_prod, inc_self]
    refine congrArg π (funext fun i => ((T.cyc h le_rfl).inc_norm (S := T.lev k) (S' := T.lev n) rfl _).trans ?_)
    rw [Finset.prod_apply]
    exact Finset.prod_congr rfl fun j _ => by rw [T.iter_apply, iterate_mul, funext (T.iter h)]
  intro D Q Y E₀ _ _ a b g' φ e sb eq kb _ ι τ la hι hτ hla
  obtain ⟨s, near⟩ := (L n).K.exists_ofSeq γ
  have nt : ∀ᶠ m in NatHyperfilter, ∀ k ≤ n, ∀ t, t ^ p = 1 → (∃ q, q ^ p ^ c = (τ m k t).2) → ∀ i, ArtinAllFields.Cx.part (ArtinAllFields.Cx.wild p ((L k).StageField m)) (t i) = 1 := by
    refine all_le fun k h => eventually_forall fun t => Z.los_eventually_imp fun tp => Z.los_eventually_imp fun ex => eventually_all.2 fun i => ?_
    have tp (i) : ∀ᶠ m in NatHyperfilter, t m i ^ p = 1 := tp.mono fun _ e => congrFun e i
    obtain ⟨m, ⟨q, e⟩, e'⟩ := (ex.and (hτ k h fun i m => t m i)).exists
    obtain ⟨y, rfl⟩ := (sb.comp sj) q
    let x : (T.lev n).Tor N := fun i => inc (T.lev k) _ ((T.lev k).localArtinSymbol (t · i))
    obtain ⟨z, hz⟩ := sj.exists.1 (kb (π x / π y ^ p ^ c) (by rw [map_div, map_pow, div_eq_one]; exact (e.trans (congrArg Prod.snd e')).symm))
    refine T.eventually_wild_part_eq_one h (tp i) (neat x (z * y) (funext fun i => ?_) ((ker _ _).1 (by rw [map_pow, map_mul, mul_pow, hz, div_mul_cancel])) i)
    rw [Pi.pow_apply, ← map_pow, ← map_pow, localArtinSymbol_congr _ (x := (t · i) ^ p) (y := 1) (tp i), map_one, map_one]; rfl
  filter_upwards [T.stage near, T.letters near hla, nt,
    T.chars (fun x y => (a x, b (π y))) (fun x => (x.1, g' x.2)) (fun _ _ => by rw [hg, eq]) (τ := fun m k => τ m k) near hτ] with m h A B C
  exact h.nonempty (hι m) C.1 C.2 B A.1 A.2

theorem exists_of_subgroup : ∃ Q : Tori T.le S N n, Q.c = c ∧ (∀ t, Q.q n (torMap N T.act t) = Q.g (Q.q n t)) ∧
    ∀ k, (Q.q k).toMonoidHom.ker = Λ.comap (torMap N (inc (T.lev k) (T.lev n))).toMonoidHom :=
  (T.exists_of_subgroup' Λ c closed stable range neat).imp fun _ => And.right

end ArtinAllFields.SphereSpectrum.DeepPrimeTori.IsTower
