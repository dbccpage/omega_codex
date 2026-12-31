import Gln.ArtinConjecture.AllFields.BaseChange.Main.InitialPointDefs
import Gln.ArtinConjecture.AllFields.BaseChange.Towers.UnitsKummerClasses
import Gln.ArtinConjecture.AllFields.BaseChange.Towers.ZetaChangeOfLevel
import Gln.ArtinConjecture.AllFields.Monodromy.InitialPointLemmas
noncomputable section
namespace ArtinAllFieldsProofs.RatioQuotientCollision
open ArtinSoluble Iwasawa ArtinAllFields ArtinAllFields.Fld ArtinAllFields.BaseChange₃
variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {F : Fld E} {S : F.Lev} {O : Type} [CommRing O] [IsCoef p O] {N : ℕ}
  {𝔰 : Ideal (S.𝔸 O N)}

theorem of_sub_one_mem_comap_pull_iff (φ : S.LevelClassGroup →ₜ* S.Tor N) (c : S.LevelClassGroup) :
    of ℤ_[p] c - 1 ∈ 𝔰.comap ((Pt.univ O (S.Tor N)).pull φ).zp ↔ Lev.Sd.ch 𝔰 (φ c) = 1 := by
  rw [Lev.Sd.character_eq_one_iff_sub_one_mem, Ideal.mem_comap]
  simp [Pt.zp, Pt.pull_apply, Pt.univ, mapCoeff_of, push_of]

theorem prod_glob (I : Finset (Fin N)) (c : S.LevelClassGroup) : (∏ i ∈ I, S.glob i) c = ∏ i ∈ I, S.glob i c :=
  map_prod ({ toFun := fun φ => φ c, map_one' := rfl, map_mul' := fun _ _ => rfl } : (S.LevelClassGroup →ₜ* S.Tor N) →* S.Tor N) _ _

def chi (𝔰 : Ideal (S.𝔸 O N)) (i : Fin N) : S.LevelClassGroup →* (S.𝔸 O N ⧸ 𝔰)ˣ := (Lev.Sd.ch 𝔰).comp (S.glob i).toMonoidHom

theorem character_emb_eq_chi_artin (hU : S.HasSplitArtinAndInjectiveUnits) (he : S.eis O N ≤ 𝔰) (i : Fin N) (h : S.H) : Lev.Sd.ch 𝔰 (S.emb i h) = chi 𝔰 i (S.art h) := by
  refine div_eq_one.1 ?_
  show Lev.Sd.ch 𝔰 (S.emb i h) / Lev.Sd.ch 𝔰 (S.emb i (S.sec (S.art h))) = 1
  rw [← map_div, ← map_div, Lev.Sd.character_eq_one_iff_sub_one_mem]
  exact (Lev.eis_le_iff.1 he).2 i _ (by rw [Lev.mem_U, map_div, hU.artin_section, div_self'])

theorem ch_eq_prod_chi (hU : S.HasSplitArtinAndInjectiveUnits) (he : S.eis O N ≤ 𝔰) (t : S.Tor N) : Lev.Sd.ch 𝔰 t = ∏ i, chi 𝔰 i (S.art (t i)) := by
  conv_lhs => rw [← Finset.univ_prod_mulSingle t, map_prod]
  exact Finset.prod_congr rfl fun i _ => character_emb_eq_chi_artin hU he i (t i)

theorem lift_apply {M : Type} [CommGroup M] [TopologicalSpace M] [IsTopologicalGroup M] (f : ∀ v : S.primes, v.1.H →ₜ* M) (a : S.H) :
    S.lift f a = ∏ v, f v (S.proj v a) :=
  map_prod ({ toFun := fun φ => φ a, map_one' := rfl, map_mul' := fun _ _ => rfl } : (S.H →ₜ* M) →* M) _ _

theorem proj_incl (v : F.Prime) (b : v.H) (u : S.primes) : S.proj u (S.incl v b) = Pi.mulSingle (M := fun v : F.Prime => v.H) v b u.1 := rfl

def loc' (v : S.primes) : v.1.H →ₜ* S.LevelClassGroup := Cl.map inf_le_right (Set.subset_univ _)

theorem art_eq_prod_loc (a : S.H) : S.art a = ∏ v, loc' v (S.proj v a) := lift_apply _ a

theorem art_incl_eq_loc (v : S.primes) (b : v.1.H) : S.art (S.incl v.1 b) = loc' v b := by
  rw [art_eq_prod_loc, Fintype.prod_eq_single v fun u hu => by
    rw [proj_incl, Pi.mulSingle_eq_of_ne (fun h => hu (Subtype.ext h)), map_one]]
  rw [proj_incl, Pi.mulSingle_eq_same]

theorem art_part_eq_prod_ite (V : Set S.primes) (a : S.H) [DecidablePred (· ∈ V)] :
    S.art (S.part V a) = ∏ v, if v ∈ V then loc' v (S.proj v a) else 1 := by
  rw [Lev.part, lift_apply, map_prod]
  refine Finset.prod_congr rfl fun v _ => ?_
  by_cases h : v ∈ V
  · rw [if_pos h, if_pos h, art_incl_eq_loc]
  · rw [if_neg h, if_neg h]; exact map_one _

theorem prime_mem {w : Place p} (hw : w ∈ S) : F.prime w ∈ S.primes :=
  S.mem_primes.2 (by rw [← F.mover_smul]; exact S.isLevel.stable _ (F.mover_mem w) _ hw)

theorem toCl_conj {w : Place p} (y : (F.prime w).D) :
    ∃ g : F.G, ↑g ∈ w.D ∧ S.toCl g = S.toCl ⟨y.1, y.2.2⟩ := by
  refine ⟨⟨F.mover w, F.mover_mem w⟩⁻¹ * ⟨y.1, y.2.2⟩ * ⟨F.mover w, F.mover_mem w⟩, ?_, by rw [map_mul, map_mul, map_inv, mul_comm, mul_inv_cancel_left]⟩
  have := y.2.1
  rw [← F.mover_smul] at this
  refine Place.conj_mem_D_smul (g := F.mover w).1 ?_
  convert this using 1
  simp [mul_assoc]

theorem prod_collides (hU : S.HasSplitArtinAndInjectiveUnits) (he : S.eis O N ≤ 𝔰) {I J : Finset (Fin N)} {w : Place p} (hw : w ∈ S)
    (hc : S.Collides (𝔰.comap ((Pt.univ O (S.Tor N)).pull ((∏ i ∈ I, S.glob i) / ∏ i ∈ J, S.glob i)).zp) w) (b : (F.prime w).H) :
    ∏ i ∈ I, chi 𝔰 i (loc' (S := S) ⟨F.prime w, prime_mem hw⟩ b) = ∏ i ∈ J, chi 𝔰 i (loc' (S := S) ⟨F.prime w, prime_mem hw⟩ b) := by
  obtain ⟨y, rfl⟩ := toCl_surjective _ _ b
  obtain ⟨g, hg, e⟩ := toCl_conj (S := S) y
  have hl : loc' (S := S) ⟨F.prime w, prime_mem hw⟩ (toCl _ _ y) = S.toCl ⟨y.1, y.2.2⟩ := by
    exact congrArg S.toCl (Subtype.ext (show (1 : 𝔾 p) * y.1 * 1⁻¹ = y.1 by simp))
  rw [hl, ← e, ← div_eq_one]
  have h := (of_sub_one_mem_comap_pull_iff _ _).1 (hc g hg)
  rw [div_eq_mul_inv, ContinuousMonoidHom.mul_apply, show ∀ (φ : S.LevelClassGroup →ₜ* S.Tor N) c, φ⁻¹ c = (φ c)⁻¹ from fun _ _ => rfl, prod_glob, prod_glob, map_mul, map_inv, map_prod, map_prod, ← div_eq_mul_inv] at h
  exact h

theorem isPlain_of_not_collides (hS : S.Full) {𝔭 : Ideal S.Λ} [𝔭.IsPrime] (hp : (p : S.Λ) ∈ 𝔭) (h : ∀ w ∈ S, ¬ S.Collides 𝔭 w) : IsPlain S 𝔭 := by
  obtain ⟨w, hw, hd⟩ := exists_deep hS
  simp only [Lev.Collides, not_forall] at h
  obtain ⟨g, hg, hne⟩ := h w hw
  exact ⟨‹_›, hp, g, MonoidHom.mem_ker.1 (hd.2 ⟨hg, g.2⟩), hne⟩

theorem exists_tame (hS : S.Full) : ∃ v ∈ S, v ∉ pPlaces p :=
  (exists_deep hS).imp fun _ h => ⟨h.1, h.2.1.not_mem_pPlaces⟩

theorem ratios_symm {i j : Fin N} (c : S.LevelClassGroup) :
    of ℤ_[p] c - 1 ∈ S.ratios 𝔰 i j ↔ of ℤ_[p] c - 1 ∈ S.ratios 𝔰 j i := by
  rw [of_sub_one_mem_comap_pull_iff, of_sub_one_mem_comap_pull_iff, Lev.Sd.glob_div, Lev.Sd.glob_div, map_div, map_div, div_eq_one, div_eq_one, eq_comm]

theorem ratios_not_collides (hS : S.Full) (h : S.IsSeedPt 𝔰) {i j : Fin N} (ne : i ≠ j) (w : Place p) (hw : w ∈ S) :
    ¬ S.Collides (S.ratios 𝔰 i j) w := by
  have := h.prime
  have key : ∀ k l : Fin N, k < l → ¬ S.Collides (S.ratios 𝔰 k l) w := fun k l lt hc => by
    obtain ⟨a, -, la, ua⟩ := h.seed l (Nat.zero_lt_of_lt lt)
    have hz : S.zeta ∈ S.ratios 𝔰 k l := zeta_mem_of_collides (exists_tame hS)
      (by rw [Ideal.mem_comap, map_natCast]; exact h.eis_le Lev.p_mem_eis) hw hc
    obtain rfl := ua k lt hz
    exact la.free w hw hc
  rcases lt_or_gt_of_ne ne with lt | lt
  · exact key i j lt
  · exact fun hc => key j i lt fun g hg => (ratios_symm _).1 (hc g hg)

theorem ratios_free (hS : S.Full) (h : S.IsSeedPt 𝔰) {i j : Fin N} (ne : i ≠ j) :
    IsPlain S (S.ratios 𝔰 i j) ∧ ∀ w ∈ S, ¬ S.Collides (S.ratios 𝔰 i j) w := by
  have := h.prime
  exact ⟨isPlain_of_not_collides hS (by rw [Ideal.mem_comap, map_natCast]; exact h.eis_le Lev.p_mem_eis) (ratios_not_collides hS h ne),
    ratios_not_collides hS h ne⟩

theorem quots_free (hS : S.Full) (h : S.IsSeedPt 𝔰) (hr : S.IsRegularPt 𝔰) {𝔭} (h𝔭 : 𝔭 ∈ quots S 𝔰) :
    IsPlain S 𝔭 ∧ ∀ w ∈ S, ¬ S.Collides 𝔭 w := by
  classical
  obtain ⟨I, J, ne, card, rfl⟩ := h𝔭
  have hU := hypU_of_full hS
  have := h.prime
  have key : ∀ w ∈ S, ¬ S.Collides (𝔰.comap ((Pt.univ O (S.Tor N)).pull ((∏ i ∈ I, S.glob i) / ∏ i ∈ J, S.glob i)).zp) w := fun w hw hc => by
    let v : S.primes := ⟨F.prime w, prime_mem hw⟩
    let I' : S.primes → Finset (Fin N) := fun u => if u = v then J else I
    have fam : S.IsFamily I' := by
      refine ⟨I.card, Nat.pos_of_ne_zero fun e => ne ?_, lt_of_le_of_ne (I.card_le_univ.trans (Fintype.card_fin N).le) fun e => ne ?_, fun u => ?_⟩
      · rw [Finset.card_eq_zero.1 e, Finset.card_eq_zero.1 (card.symm.trans e)]
      · rw [I.card_eq_iff_eq_univ.1 (e.trans (Fintype.card_fin N).symm), J.card_eq_iff_eq_univ.1 ((card.symm.trans e).trans (Fintype.card_fin N).symm)]
      · simp only [I']; split <;> simp [card]
    have le : S.famIdeal O I' ≤ 𝔰 := by
      refine augIdeal_le.2 ?_
      rintro _ ⟨a, ha, rfl⟩
      rw [← Lev.Sd.character_eq_one_iff_sub_one_mem, ch_eq_prod_chi hU h.eis_le]
      calc ∏ i, chi 𝔰 i (S.art (S.torusElementOfFamily I' a i))
          = ∏ i, ∏ u, if i ∈ I' u then chi 𝔰 i (loc' u (S.proj u a)) else 1 := by
            refine Finset.prod_congr rfl fun i _ => ?_
            rw [show S.torusElementOfFamily I' a i = S.part {u | i ∈ I' u} a from rfl, art_part_eq_prod_ite, map_prod]
            exact Finset.prod_congr rfl fun u _ => by
              rw [apply_ite (chi 𝔰 i), map_one]; exact if_congr Iff.rfl rfl rfl
        _ = ∏ u, ∏ i ∈ I' u, chi 𝔰 i (loc' u (S.proj u a)) := by
            rw [Finset.prod_comm]; exact Finset.prod_congr rfl fun u _ => by rw [Finset.prod_ite_mem, Finset.univ_inter]
        _ = ∏ u, ∏ i ∈ I, chi 𝔰 i (loc' u (S.proj u a)) := by
            refine Finset.prod_congr rfl fun u _ => ?_
            by_cases e : u = v
            · subst e
              rw [show I' v = J from if_pos rfl]
              exact (prod_collides hU h.eis_le hw hc _).symm
            · rw [show I' u = I from if_neg e]
        _ = 1 := by
            rw [Finset.prod_comm]
            refine Finset.prod_eq_one fun i _ => ?_
            rw [← map_prod, ← art_eq_prod_loc, S.mem_U.1 ha, map_one]
    obtain ⟨x, hx, hxd⟩ := exists_deep hS
    obtain ⟨y, hy, -⟩ := hS.witnessBar
    have hxy : (⟨F.prime x, prime_mem hx⟩ : S.primes) ≠ ⟨F.prime y, prime_mem (S.isLevel.pPlaces_subset hy.1)⟩ := fun e => by
      obtain ⟨g, -, rfl⟩ := F.prime_eq_iff.1 (congrArg Subtype.val e)
      exact hxd.1.not_mem_pPlaces (Place.smul_mem_pPlaces.2 hy.1)
    obtain ⟨u, hu⟩ : ∃ u : S.primes, u ≠ v := by
      by_contra! k; exact hxy ((k _).trans (k _).symm)
    have := hr I' fam le u v
    simp only [I', if_neg hu, if_true] at this
    exact ne this
  exact ⟨isPlain_of_not_collides hS (by rw [Ideal.mem_comap, map_natCast]; exact h.eis_le Lev.p_mem_eis) key, key⟩

theorem finite_quots (𝔰 : Ideal (S.𝔸 O N)) : (quots S 𝔰).Finite := by
  refine (Set.finite_range fun q : Finset (Fin N) × Finset (Fin N) =>
    𝔰.comap ((Pt.univ O (S.Tor N)).pull ((∏ i ∈ q.1, S.glob i) / ∏ i ∈ q.2, S.glob i)).zp).subset ?_
  rintro _ ⟨I, J, -, -, rfl⟩; exact ⟨(I, J), rfl⟩

theorem ratios_mem_quots {i j : Fin N} (h : i ≠ j) : S.ratios 𝔰 i j ∈ quots S 𝔰 :=
  ⟨{i}, {j}, by simpa using h, rfl, by simp only [Finset.prod_singleton]⟩

theorem exists_general (h : S.IsSeedPt 𝔰) : ∃ 𝔱 ≤ 𝔰, Minimal S.IsSeedPt 𝔱 := by
  have := h.prime
  obtain ⟨q, ⟨hq, hle⟩, hmin⟩ := (InvImage.wf Ideal.height (wellFounded_lt (α := ℕ∞))).has_min {q : Ideal (S.𝔸 O N) | S.IsSeedPt q ∧ q ≤ 𝔰} ⟨𝔰, h, le_rfl⟩
  refine ⟨q, hle, hq, fun r hr le => not_not.1 fun n => hmin r ⟨hr, le.trans hle⟩ ?_⟩
  have := hr.prime
  have := hq.prime
  exact Ideal.height_strict_mono_of_isPrime (lt_of_le_not_ge le n)

end ArtinAllFieldsProofs.RatioQuotientCollision
