import Gln.ArtinConjecture.AllFields.PatchedComplexes.DeepPrimes.DivisionAndAveraging
import Gln.ArtinConjecture.AllFields.PatchedComplexes.SmoothCrossing.Measures
import Gln.ArtinConjecture.AllFields.PatchedComplexes.SmoothCrossing.LowerTori
import Gln.ArtinConjecture.AllFields.EisensteinDivisor.Continuation.Sheet
import Gln.ArtinConjecture.AllFields.EisensteinDivisor.Continuation.Regularity
import Gln.ArtinConjecture.AllFields.BaseChange.Towers.UnitsKummerClasses
namespace ArtinAllFields.CyclicPatchedModules.DeepPrimes₂
open CategoryTheory ArtinSoluble ArtinSoluble.CA Iwasawa IsLocalRing Fld.Lev EisensteinContinuation₃
variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {F : Fld E} {S : F.Lev} {n m : ℕ} {O : Type} [CommRing O] [IsCoef p O]
  {Pa : Patched E O} {Th : Theory E O} {j : Fin (n + 1)} {σ : Spot Th S j} {𝔤 : Ideal σ.Λ} {c : S.LevelClassGroup →ₜ* S.H}
  {v : S.primes} {i : Fin (n + 2)} {ρ : σ.B →+* σ.B} {Y : σ.Λ}

theorem coord_prime {A ι : Type} [CommRing A] [Fintype ι] {τ : ι → A} (h : IsCoord τ) (i : ι) : Prime (τ i) := by
  have k := h.comp (f := fun _ : Unit => i) (Function.injective_of_subsingleton _)
  have pr := k.isFrame.prime
  obtain ⟨_, -, ind⟩ := k
  exact (Ideal.span_singleton_prime fun z => ind 1 (by simp [z]) () isUnit_one).1 (by simpa [EisensteinContinuation₃.ideal, Function.comp_def] using pr)

theorem cross {A : Type} [CommRing A] [IsDomain A] (τ : A →+* A) {z t γ r : A} (h : IsCoord ![z, t, τ t]) (fix : τ (t * γ) = t * γ)
    (gen : τ t ∈ Ideal.span {z, t, γ}) (hr : τ r = r) (d : t ^ m ∣ r) : t * γ ≠ 0 ∧ (t * γ) ^ m ∣ r := by
  have pt : Prime t := coord_prime h 1
  have pr : Prime (τ t) := coord_prime h 2
  obtain ⟨_, -, ind⟩ := h
  have nd : ¬ τ t ∣ t := fun ⟨c, e⟩ => ind ![0, 1, -c] (by
    convert zero_mem (maximalIdeal A ^ 2); simp [Fin.sum_univ_three]; linear_combination e) 1 isUnit_one
  obtain ⟨w, rfl⟩ := (pr.dvd_or_dvd ⟨τ γ, fix.symm.trans (map_mul ..)⟩).resolve_left nd
  obtain ⟨a, b, c, e⟩ := Submodule.mem_span_triple.1 gen
  have u : IsUnit w := isUnit_of_mul_isUnit_right (isUnit_of_mem_nonunits_one_sub_self (c * w) (ind ![-a, -b, 1 - c * w] (by
    convert zero_mem (maximalIdeal A ^ 2); simp [Fin.sum_univ_three] at e ⊢; linear_combination -e) 2))
  refine ⟨mul_ne_zero pt.ne_zero (mul_ne_zero pr.ne_zero u.ne_zero), ?_⟩
  have d' := map_dvd τ d
  rw [hr, map_pow] at d'
  obtain ⟨x, rfl⟩ := d
  rw [mul_pow, mul_pow]
  exact mul_dvd_mul_left _ ((u.pow m).mul_right_dvd.2 (pr.pow_dvd_of_dvd_mul_left m (mt pr.dvd_of_dvd_pow nd) d'))

variable (H : IsReal Pa Th) (a : At Pa σ 𝔤 c) {s : σ.Seed}

theorem cen (b : σ.B) : σ.π b ∈ 𝔤 ↔ a.f b ∈ maximalIdeal a.R := (SetLike.ext_iff.1 a.centre b).symm
theorem T₀_le (k) : a.T₀ (fun _ => true) k ≤ a.X k := fun _ h => Submodule.mem_iSup_of_mem 0 (Submodule.mem_colon.2 fun _ _ => Ideal.mul_mem_right _ _ h)
theorem T_le (k) : a.T (fun _ => true) k ≤ a.X k := le_sup_left.trans (T₀_le a k)

theorem map_parameterIdeal_eq_span_range (l) : (S.GlobalCharacterIdeal O l).map (σ.δ.map a.f) = Ideal.span (.range fun x : S.U => a.f (σ.δ.chr (S.emb l x)) - 1) := by
  rw [Fld.Lev.GlobalCharacterIdeal, Pt.map_augIdeal, Set.image_image, Set.image_eq_range]; rfl

theorem eis_le {N k} {D : Pt O (S.Tor N) a.R} {K} : (eisFrom S N O k).map D ≤ K ↔ ↑p ∈ K ∧ ∀ l : Fin N, k ≤ l.1 → (S.GlobalCharacterIdeal O l).map D ≤ K := by
  simp only [eisFrom, Ideal.map_le_iff_le_comap, sup_le_iff, iSup_le_iff, Ideal.span_singleton_le_iff_mem, Ideal.mem_comap, map_natCast]

variable {a} (sm : a.Smooth s)
include sm

theorem le_max : a.X (n + 2) ≤ maximalIdeal a.R ∧ ↑p ∈ maximalIdeal a.R := by
  have := sm.eis_regular
  exact (sup_le_iff.1 (le_maximalIdeal (J := a.X (n + 2) ⊔ a.𝔧) (Ideal.Quotient.nontrivial_iff.1 inferInstance))).imp_right fun h => ((eis_le a).1 h).1

include H

theorem map_IU_last_le_X_sup_span (lt : j < Fin.last n) (x : S.U) (tr : S.zetaDifferential (S.kummerClass x) ∉ S.ratios σ.δ.centre (Fin.last n).castSucc (Fin.last _)) :
    (S.GlobalCharacterIdeal O (Fin.last _)).map (σ.δ.map a.f) ≤ a.X (n + 2) ⊔ Ideal.span {a.f (σ.u (Fin.last _) x)} := by
  obtain ⟨ν, ⟨μ, ⟨w, hw⟩, cong⟩, hr⟩ := a.exists_isRankStep_subsequent (e := fun _ => true) H lt
  obtain ⟨z, -, si, -, st⟩ := hr true
  rw [Function.update_eq_self _ fun _ => true] at st
  rw [map_parameterIdeal_eq_span_range, Spot.u, map_sub, map_one]
  refine le_sup_right.trans (le_sup_left.trans ((st.quot x (notMem_maximalIdeal.1 fun hν => ?_)).ge.trans (sup_le_sup_right (T_le a _) _)))
  have hη := (BaseChange₃.isKummer_kummerClass_of_hypU (BaseChange₃.hypU_of_full σ.large.toFull) x.2).1
  have hT : a.T (fun _ => true) (n + 1) ≤ maximalIdeal a.R := le_maximalIdeal fun e => si.ne (Ideal.mem_sup_left (Ideal.mem_sup_left (e.ge trivial)))
  have hE := (SmoothCrossing.good_head H a (m := n + 1) (fun _ => true) j.2 (by omega)).global
  rw [SmoothCrossing.base_pt] at hE
  have hμ : S.der μ (S.kummerClass x) ∈ maximalIdeal a.R := (Submodule.sub_mem_iff_right _ hν).1 (sup_le hT (Ideal.map_le_iff_le_comap.2 hE) (cong _ (isFn_val hη)))
  let P : Pt ℤ_[p] S.LevelClassGroup σ.B := (σ.δ.pull (S.glob (Fin.last n).castSucc / S.glob (Fin.last n).succ)).zp
  have z0 : σ.π (P S.zeta) = 0 := σ.ker.ge
    (Ideal.mem_sup_right (Ideal.mem_iSup_of_mem _ (Ideal.mem_iSup_of_mem lt (Ideal.mem_map_of_mem _ (Ideal.subset_span (by simp))))))
  have e : aug a.R _ μ * aug a.R _ (w : Iwasawa a.R S.LevelClassGroup) = a.f (P S.zeta) := by rw [← map_mul, hw, Pt.aug_taylor]; rfl
  have aμ : aug a.R _ μ ∈ maximalIdeal a.R := (Ideal.mul_unit_mem_iff_mem _ (w.isUnit.map (aug a.R S.LevelClassGroup))).1 (e ▸ (cen a _).1 (z0 ▸ zero_mem _))
  have k : S.der (μ * w.1) (S.kummerClass x) ∈ maximalIdeal a.R :=
    comb (Ideal.mem_of_dvd _ (der_mul μ w hη) (le_max sm).2) (comb aμ hμ (S.der w.1 (S.kummerClass x)) (aug a.R _ w.1) rfl) 1 1 (by ring)
  rw [show S.der (μ * w.1) (S.kummerClass x) = a.f (P (S.zetaDifferential (S.kummerClass x))) by rw [hw]; exact (apply_zetaMul (isFn_val hη) (P.map a.f)).symm] at k
  exact tr fun u => k (u.map a.f)

theorem first (ej : j.1 = n) (cr : σ.Crossing v i 𝔤 Y) {b} (hb : σ.eis.dL b ∉ 𝔤) {x : S.U₀} {y}
    (hx : ∃ c ∉ 𝔤, ∃ c' ∉ 𝔤, c * σ.eis.dL x - c' * σ.π y ∈ Ideal.span {(p : σ.Λ), σ.eis.L}) : ∃ γ, a.f (σ.u j.succ x) - a.f (σ.u j.succ b) * γ ∈ a.X (n + 2) ∧
      ∀ K ≥ a.X (n + 2), ↑p ∈ K → a.f (σ.u j.succ b) ∈ K → γ ∈ K → a.X (n + 2) ⊔ a.𝔧 ⊔ Ideal.span {a.f y} ≤ K := by
  obtain ⟨μ, u, hμ, -, hr⟩ := a.exists_isRankStep_first_rank (e := fun _ => true) H
  obtain ⟨z, -, -, -, st⟩ := hr true
  rw [Function.update_eq_self _ fun _ => true, show j.1 + 2 = n + 2 by omega] at st
  obtain ⟨w, _, eL, -, ed⟩ := SmoothCrossing.first_moments H hμ
  have : PComplete p σ.B := .of_mem (maximalIdeal σ.B) fun u => (le_max sm).2 (by simpa using u.map a.f)
  have mp (x : S.U₀) : S.int (mapCoeff _ a.f μ) (fun g => (S.kummerClass x g).val) = a.f (S.der μ (S.kummerClass x)) := by
    rw [← map_int _ (isFn_val (BaseChange₃.isKummer_kummerClass_of_hypU (BaseChange₃.hypU_of_full σ.large.toFull) x.2.1).1)]; try rfl
  have two {A : Type} [CommRing A] {K : Ideal A} {x y} (a : x ∈ K) (b : y ∈ K) : Ideal.span {x, y} ≤ K := Ideal.span_le.2 (Set.pair_subset a b)
  have one {K : Ideal a.R} {x} := K.span_singleton_le_iff_mem (x := x)
  have q := st.quot ⟨b.1, b.2.1⟩ (notMem_maximalIdeal.1 fun k => hb <| (Ideal.unit_mul_mem_iff_mem _ w.isUnit).1 <|
    (Submodule.sub_mem_iff_right _ ((cen a _).2 (mp b ▸ k))).1 (two (by simpa only [map_natCast] using (cen a p).2 ((map_natCast a.f p).symm ▸ (le_max sm).2))
      (cr.le (cr.mem (Ideal.subset_span (by simp)))) (ed b)))
  have eu (x : S.H) : a.f (σ.u j.succ x) = a.f (σ.δ.chr (S.emb j.succ x)) - 1 := by rw [Spot.u, map_sub, map_one]
  obtain ⟨γ, t, ht, e⟩ := Ideal.mem_span_singleton_sup.1 ((q.ge.trans_eq (sup_comm _ _)) (Ideal.mem_sup_left (Ideal.mem_sup_right (Ideal.subset_span ⟨⟨x.1, x.2.1⟩, rfl⟩))))
  rw [eq_sub_of_add_eq' e, mul_comm γ] at ht
  simp only [eu]
  refine ⟨γ, T_le a _ ht, fun K hX hp hb hγ => ?_⟩
  obtain ⟨hr, hL⟩ := sup_le_iff.1 (q.ge.trans (sup_le ((T_le a _).trans hX) (one.2 hb)))
  have hj : a.X (n + 2) ⊔ a.𝔧 ≤ K := sup_le hX ((eis_le a).2 ⟨hp, fun l h => by
    rw [show l = j.succ from Fin.ext (by simp; omega), map_parameterIdeal_eq_span_range]; exact le_sup_right.trans hr⟩)
  have law := sup_le hr (two hp (one.1 hL)) (st.law ⟨b.1, b.2.1⟩ ⟨x.1, x.2.1⟩ γ (Ideal.mem_sup_left ht))
  obtain ⟨Q, hQ⟩ : ∃ Q : Ideal σ.Λ, ∀ b, σ.π b ∈ Q ↔ a.f b ∈ K := ⟨(K.comap a.f).map σ.π, SetLike.ext_iff.1 ((Ideal.comap_map_of_surjective _ σ.onto _).trans
    (sup_eq_left.2 ((Ideal.comap_mono bot_le).trans (Ideal.map_le_iff_le_comap.1 (sm.eis.ge.trans hj)))))⟩
  have le : Ideal.span {(p : σ.Λ), σ.eis.L} ≤ Q := two (by rwa [← map_natCast σ.π, hQ, map_natCast]) (by
    obtain ⟨k, pos, e⟩ := F.q_spec
    rw [← Ideal.unit_mul_mem_iff_mem _ w.isUnit, ← eL, hQ, map_int _ (by first | exact isFn_one | exact IsFn.one | exact isFn_const _ | exact IsFn.const _)]
    exact (K.add_mem_iff_left (K.mul_mem_right _ (by rw [e, Nat.cast_pow]; exact K.pow_mem_of_mem hp k pos))).1 (one.1 hL))
  have dx : σ.eis.dL x ∈ Q := (Ideal.unit_mul_mem_iff_mem _ w.isUnit).1 <|
    (Submodule.sub_mem_iff_right _ ((hQ _).2 (mp x ▸ (Submodule.sub_mem_iff_left _ (K.mul_mem_left _ hγ)).1 law))).1 (le (ed x))
  obtain ⟨c, -, d, hd, e⟩ := hx
  obtain ⟨d, rfl⟩ := σ.onto d
  refine sup_le hj (one.2 ?_)
  rw [← K.unit_mul_mem_iff_mem (notMem_maximalIdeal.1 (mt (cen a d).2 hd)), ← map_mul, ← hQ, map_mul]
  exact (Submodule.sub_mem_iff_right _ (Q.mul_mem_left c dx)).1 (le e)

end ArtinAllFields.CyclicPatchedModules.DeepPrimes₂
