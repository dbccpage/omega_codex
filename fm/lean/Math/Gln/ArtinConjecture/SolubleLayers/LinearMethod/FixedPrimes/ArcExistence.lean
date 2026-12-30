import Gln.ArtinConjecture.SolubleLayers.LinearMethod.FixedPrimes.Basic
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.FixedPrimes.ArcFromCharacters
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.FixedPrimes.ArcCharacters
import Gln.ArtinConjecture.SolubleLayers.FittingIdeals.BasicData.GoodPrimes
namespace ArtinSoluble.L.Fix
open Lines Polynomial IsLocalRing
variable {p : ℕ} [Fact p.Prime] {B : Base p} {D D' : ArtinSoluble.R.Setting p} [B.Over D.K.toSubgroup] [B.Over D'.K.toSubgroup]
  {Λ Λ' R : Type} [CommRing Λ] [CA.IsCNL Λ] [PComplete p Λ] [CommRing Λ'] [CA.IsCNL Λ'] [PComplete p Λ'] [CommRing R]
  {f : ℕ} {Z : Set (Place p)} {γ : D.GK}

namespace AA
variable {S : Lev D.K} (𝔫 : Ideal (𝔸 B Λ S)) [𝔫.IsPrime] (le : (S.edge B).𝕀 Λ ≤ 𝔫)

def classes : Set (Cl D.K.toSubgroup S.S) := {g | D.clToΓ S.level.2 g ≠ 1 ∧ Torus.ofCl _ _ g ∉ fix 𝔫}

include le

theorem exists_mul_mem_classes (g : D.GK) : ∃ a : D.GK, eps p a = 1 ∧ toCl _ _ a ∈ classes 𝔫 ∧ toCl _ _ (g * a) ∈ classes 𝔫 := by
  refine avoid ((epsKer p).subgroupOf D.K) D.toΓ.ker ((fix 𝔫).comap (toTorus _ _).toMonoidHom)
    (fun g n n0 h => of_not_not fun k => ((D.goodElt_pow g.2 n0).2 ⟨g.2, k⟩).2 h) (fun g n n0 h => fix_sat 𝔫 le n0 (by rwa [← map_pow])) (fun h => ?_) (fun h => ?_) g
  · obtain ⟨x, -, -, e, k⟩ := D.exists_goodElt (one_mem _) ⊤
    rw [one_mul] at k; exact k.2 (h e)
  have hw := B.place_mem 1
  obtain ⟨x, i, m, ne⟩ := B.exists_ell_ne D.K hw
  have m' : complexConjugation p * x * (complexConjugation p)⁻¹ ∈ D.K := D.conj_mem_K (by simpa using D.F_real 1) m
  have inD : ∀ w ∈ pPlaces p, ∀ g : D.GK, ↑g ∈ w.I → toTorus _ _ g ∈ (S.edge B).D := fun w a g b =>
    Subgroup.mem_iSup_of_mem w (Subgroup.mem_iSup_of_mem a ⟨g, b, rfl⟩)
  have := (fix_D 𝔫 le (div_mem (inD _ hw ⟨x, m⟩ i) (inD (complexConjugation p • B.place 1) ((isLevel_pPlaces ⊤).stable _ trivial _ hw) ⟨_, m'⟩
    (Place.conj_mem_I_smul.2 i)))).1 (by rw [← _root_.map_div]; exact h (show eps p _ = 1 by simp))
  rw [_root_.map_div, div_eq_one, Base.edge_ℓ, Base.HasEll.ellOn_apply, Base.HasEll.ellOn_apply, EmbeddingLike.apply_eq_iff_eq, B.ell_conj] at this
  have n : complexConjugation p ∉ B.LimitFieldOfE := by simpa [Base.LimitFieldOfE, complexConjugation] using B.toZ.imaginary
  simp [Base.sign, n, self_eq_neg, ne] at this

theorem enlarge {Θ : ∀ T : Lev D.K, 𝔸 B Λ T} {H : Place p → Λ[X]} (hΘ : NormRel D Θ H 1) (good : D.IsGoodModulus S.S) (ne : Θ S ∉ 𝔫)
    {Q} (hQ : IsPrimeSet D.K.toSubgroup Q) (nice : ∀ w ∈ Q, Nice (classes 𝔫) w) :
    ∃ T : Lev D.K, T.S = S.S ∪ Q ∧ D.IsGoodModulus T.S ∧ ∃ 𝔪 : Ideal (𝔸 B Λ T), 𝔪.IsPrime ∧ (T.edge B).𝕀 Λ ≤ 𝔪 ∧ Θ T ∉ 𝔪 ∧
      ∀ g, toTorus _ _ g ∈ fix 𝔪 ↔ toTorus _ _ g ∈ fix 𝔫 := by
  obtain ⟨n, v, hv⟩ := hQ.exists_reps
  obtain ⟨s, rfl⟩ : ∃ s : Finset (Fin n), Q = ⋃ i ∈ s, (v i).prime D.K := ⟨.univ, Set.ext fun w => by
    simp only [Finset.mem_univ, Set.iUnion_true, Set.mem_iUnion]
    exact ⟨hv.surj w, fun ⟨i, g, h, e⟩ => e ▸ hQ.stable g h _ (hv.mem i)⟩⟩
  clear hv hQ
  induction s using Finset.induction with
  | empty => exact ⟨S, by simp, good, 𝔫, ‹_›, le, ne, fun _ => .rfl⟩
  | insert i s _ ih =>
  rw [Finset.set_biUnion_insert, Set.union_comm ((v i).prime _)] at nice ⊢
  obtain ⟨T, e, good, h⟩ := ih fun w h => nice w (.inl h)
  rw [← Set.union_assoc, ← e]
  by_cases m : v i ∈ T.S
  · exact ⟨T, .symm (Set.union_eq_left.2 fun _ ⟨g, h, e⟩ => e ▸ T.level.stable g h _ m), good, h⟩
  obtain ⟨𝔪, pr, le', ne, eq⟩ := h
  obtain ⟨U, eU⟩ : ∃ U : Lev D.K, U.S = T.S ∪ (v i).prime D.K := ⟨⟨_, T.level.union ((v i).isPrimeSet_prime _)⟩, rfl⟩
  have sub : T.S ⊆ U.S := eU ▸ Set.subset_union_left
  have gU : D.IsGoodModulus U.S := ⟨⟨U.level, good.R_subset.trans sub⟩,
    fun w h n => (eU.le h).elim (good.good w · n) fun h => let ⟨_, φ, a, b⟩ := nice w (.inr h); ⟨n, φ, a.mem_D, φ.2, b.1⟩,
    fun w h n => (eU.le h).elim (good.deep w · n) fun h => (nice w (.inr h)).1⟩
  obtain ⟨deep, φ, fr, cl⟩ := nice _ (.inr (Place.mem_prime_self _ _))
  refine ⟨U, eU, gU, 𝔪.comap (lower B sub), inferInstance, Ideal.map_le_iff_le_comap.2 fun a h => ?_, ?_, fun g => ?_⟩
  · rw [Ideal.mem_comap, Ideal.mem_comap, lower, push, Edge.map_algebraMap]
    exact le' (Ideal.mem_map_of_mem _ ((isHom B le_rfl sub).I_le (.id Λ) h))
  · rw [Ideal.mem_comap, hΘ.lower_eq T U sub good gU _ m eU φ fr]
    refine pr.mul_notMem (fun h => cl.2 ((eq φ).1 (fix_poly 𝔪 le' ?_ h))) ne
    simpa using hΘ.coeff_zero _ (fun h => m (good.R_subset h)) ⟨fun h => m (T.level.2 h), φ, fr.mem_D, φ.2, cl.1⟩ deep
  · rw [← eq, mem_fix, mem_fix, Ideal.mem_comap, map_sub, map_one]
    exact iff_of_eq (congrArg (· - 1 ∈ 𝔪) (push_univ le_rfl sub (.id Λ) g))

end AA

open AA in
theorem exists_arc {Θ : ∀ T : Lev D.K, 𝔸 B Λ T} {H : Place p → Λ[X]} (hΘ : NormRel D Θ H 1) (ht : Through D Θ)
    (hZ : IsPrimeSet D.K.toSubgroup Z) (tame : ∀ z ∈ Z, z.IsFixed ∧ z ∉ pPlaces p) (γ₀ : D.GK) :
    ∃ γ : D.GK, (γ₀ : 𝔾 p)⁻¹ * γ ∈ ramKer D.K (D.pR ∪ Z) ∧ ∀ z ∈ Z, ∀ φ : D.GK, z.IsFrob D.K φ →
      ∃ (S : Lev D.K) (α : Arc B D S φ γ), D.IsGoodModulus S.S ∧ α.ord Λ (Θ S) = 0 ∧
        ∀ w ∈ Z \ z.prime D.K, ∀ g : D.GK, w.IsFrob D.K g → α.a (toCl _ _ g) ≠ 1 := by
  have pR := D.isGoodModulus_basePlaces
  obtain ⟨q, ov, -, -, new, fr, -⟩ := chebotarev (pR.1.1.1.union hZ) γ₀.2 Set.countable_empty
  replace new : ∀ w ∈ q.w.prime D.K, w ∉ D.pR ∪ Z := fun _ ⟨g, _, e⟩ => e ▸ new g
  refine ⟨⟨_, ov.isFrob.mem⟩, fr, fun z hz φ hφ => ?_⟩
  have ps := Place.isPrimeSet_prime D.K.toSubgroup
  have self := Place.mem_prime_self D.K.toSubgroup
  have zZ : z.prime D.K ⊆ Z := fun _ ⟨g, h, e⟩ => e ▸ hZ.stable g h _ hz
  obtain ⟨S, good, dis, 𝔫, _, le, dec, ne⟩ := ht _ (hZ.union (ps q.w)) (Set.disjoint_left.2 fun w h k =>
    k.elim (fun k => (pR.deep w h (tame w k).2).1 (tame w k).1) fun k => new w k (.inl h))
  have lev := S.level.union (hZ.union (ps q.w))
  have ind := fun {T P} => exists_indic (T := T) (P := P) D.p_ne_two D.K_complex (exists_mul_mem_classes 𝔫 le)
  obtain ⟨a, ha⟩ := ind lev Set.subset_union_left (ps z) fun _ h => .inr (.inl (zZ h))
  obtain ⟨b, hb⟩ := ind lev Set.subset_union_left (ps q.w) fun _ h => .inr (.inr h)
  have ab := ha.primeSet.union hb.primeSet
  have nice := fun w (h : w ∈ ram a ∪ ram b) => h.elim (ha.nice w) (hb.nice w)
  obtain ⟨c, hc⟩ := ind (lev.union ab) (fun _ h => .inl (.inl h)) ((lev.union ab).1.diff ((ps z).union (ps q.w)).stable) fun _ h => h.1
  obtain ⟨T, e, gT, 𝔪, _, le', ne', eq⟩ := enlarge 𝔫 le hΘ good ne (ab.union hc.primeSet) fun w h =>
    h.elim (fun h => (nice w h).2) fun h => (hc.nice w h).2
  have desc : ∀ F, ram F ⊆ ram a ∪ ram b ∪ ram c → ∃ F' : Cl D.K.toSubgroup T.S →ₜ* _, ∀ g : D.GK, F' (toCl _ _ g) = F g := fun F h =>
    (Aux.exists_cl F fun w n => not_not.1 fun k => n (e.ge (.inr (h k)))).imp fun _ k g => by simpa using k g g.2
  obtain ⟨a', ea⟩ := desc a fun _ h => .inl (.inl h)
  obtain ⟨b', eb⟩ := desc b fun _ h => .inl (.inr h)
  obtain ⟨c', ec⟩ := desc c fun _ => .inr
  have rm : ∀ w ∈ ram c, ∃ g : D.GK, ↑g ∈ w.I ∧ c' (toCl _ _ g) ≠ 1 := fun w h => by simpa [ram, ec] using h
  have wide : Wide D T c' := by
    refine ⟨fun w h => ?_, hc.ne.imp fun w h => ⟨⟨e.ge (.inr (.inr h)),
      fun k => (hc.nice w h).1 (.inl (.inl (Set.union_subset S.level.2 good.R_subset k)))⟩, rm w h⟩⟩
    rw [e, ← Set.union_assoc] at h
    obtain h | h := h.symm
    · exact (rm w h).imp fun _ k => ⟨w.I_le_D k.1, k.2⟩
    obtain ⟨g, f⟩ := w.exists_isFrob D.K
    have n : w ∉ Z ∪ q.w.prime D.K := h.elim (dis.notMem_of_mem_left ·) fun h k => (nice w h).1 (.inr k)
    exact ⟨⟨g, f.mem⟩, f.mem_D, by simp [ec, hc.one w ⟨h.imp_left .inl, fun k => n (k.imp_left (zZ ·))⟩ ⟨g, f.mem⟩ f]⟩
  have := arc_of_chars T 𝔪 le' (φ := φ) (γ := ⟨_, ov.isFrob.mem⟩) a' b' c' wide
  simp only [ea, eb, ec, eq] at this
  obtain ⟨α, rfl, h⟩ := this (fun w h g k => ⟨not_not.1 (fun r => (ha.nice w r).1 (.inl (S.level.2 h))) g k,
      not_not.1 (fun r => (hc.nice w r).1 (.inl (.inl (S.level.2 h)))) g k⟩)
    ⟨⟨(mem_fix 𝔫).2 (dec z (.inl hz) φ hφ.mem_D), hc.zero z (.inl (.inr (.inl hz))) (fun k => k.2 (.inl (self z))) φ hφ⟩,
      ha.one z (self z) φ hφ, hb.zero z (.inr (.inl hz)) (fun k => new z k (.inr hz)) φ hφ⟩
    ⟨⟨(mem_fix 𝔫).2 (dec q.w (.inr (self _)) ⟨_, ov.isFrob.mem⟩ ov.isFrob.mem_D), hc.zero q.w (.inl (.inr (.inr (self _)))) (fun k => k.2 (.inr (self _))) _ ov.isFrob⟩,
      ha.zero q.w (.inr (.inr (self _))) (fun k => new _ (self _) (.inr (zZ k))) _ ov.isFrob, hb.one q.w (self _) _ ov.isFrob⟩
  exact ⟨T, α, gT, h _ ne', fun w k g f => by simp [ec, hc.one w ⟨.inl (.inr (.inl k.1)), not_or_intro k.2 fun m => new w m (.inr k.1)⟩ g f]⟩

end ArtinSoluble.L.Fix
