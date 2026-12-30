import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.WeakInduction.NearlyEquivalentMember
set_option autoImplicit false
open NumberField IsDedekindDomain Filter Topology
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.e_core
open ArtinGalois.Pair ArtinGalois.BaseChangeIntermediate ArtinGalois.InducedConverseTheorem ArtinGaloisProofs.e_adj ArtinGaloisProofs.PointSequence ArtinGalois.Aut

section pprime2
variable {k : Type} [Field k] [NumberField k]

theorem sum_re_ge (Q : List (RamanujanSelberg.Form k)) (g : RamanujanSelberg.Form k → ℂ) (h : ∀ q ∈ Q, 1 ≤ (g q).re) :
    (Q.length : ℝ) ≤ ((Q.map g).sum).re := by
  induction Q with
  | nil => simp
  | cons q Q ih =>
    simp only [List.map_cons, List.sum_cons, Complex.add_re, List.length_cons, Nat.cast_succ]
    have := ih fun x hx => h x (List.mem_cons_of_mem _ hx)
    have := h q (List.mem_cons_self ..)
    linarith

theorem ip_dL_flatMap_replicate (hO : Orth) {Q : List (RamanujanSelberg.Form k)} (w : RamanujanSelberg.Form k → ℕ) {π : RamanujanSelberg.Form k}
    (hπ : Sph π.φ) (hQP : AllSpherical (Q.flatMap fun q => List.replicate (w q) q)) :
    ip (dL (Q.flatMap fun q => List.replicate (w q) q)) (cuspFormDatum π) =
      (Q.map fun q => if Near q π then (w q : ℂ) else 0).sum := by
  rw [ip_dL_datF_eq_sum_ite_near hO hQP hπ]
  clear hQP
  induction Q with
  | nil => simp
  | cons q Q ih =>
    simp only [List.flatMap_cons, List.map_append, List.sum_append, List.map_replicate, List.sum_replicate,
      nsmul_eq_mul, List.map_cons, List.sum_cons, ih]
    split_ifs <;> simp

theorem allSpherical_flatMap_replicate {Q : List (RamanujanSelberg.Form k)} (hQ : AllSpherical Q) (w : RamanujanSelberg.Form k → ℕ) :
    AllSpherical (Q.flatMap fun q => List.replicate (w q) q) := by
  intro f hf
  obtain ⟨q, hq, hf⟩ := List.mem_flatMap.1 hf
  rw [List.eq_of_mem_replicate hf]; exact hQ q hq

theorem pprime (hO : Orth) (hL : LuoRudnickSarnakExponentBound) {a : Dat k} (ha : HasFiniteNorm a) (hab : HasExponentBound a)
    (hI : ∀ π : RamanujanSelberg.Form k, Sph π.φ → ∃ n : ℤ, ip a (cuspFormDatum π) = n)
    {s : ℕ → List (RamanujanSelberg.Form k)} (hs : ∀ i, AllSpherical (s i))
    (hw : ∀ X, HasFiniteNorm X → HasExponentBound X → Tendsto (fun i => ip (dL (s i)) X) atTop (𝓝 (ip a X))) :
    ∃ P : List (RamanujanSelberg.Form k), AllSpherical P ∧ ip (a - dL P) (a - dL P) = 0 := by
  have hc : ∀ π : RamanujanSelberg.Form k, Sph π.φ → ∃ n : ℕ, ip a (cuspFormDatum π) = n := by
    intro π hπ
    obtain ⟨n, hn⟩ := hI π hπ
    have hlim := hw _ (finiteNorm_formDatum hO hπ) (hasExponentBound_formDatum hL hπ)
    have hre : 0 ≤ (ip a (cuspFormDatum π)).re := by
      refine ge_of_tendsto' ((Complex.continuous_re.tendsto _).comp hlim) fun i => ?_
      simp only [Function.comp_apply]; rw [ip_dL_datF_eq_sum_ite_near hO (hs i) hπ]; exact re_sum_indicator_near_nonneg _ _
    rw [hn] at hre
    simp only [Complex.intCast_re] at hre
    have hre' : (0 : ℤ) ≤ n := by exact_mod_cast hre
    refine ⟨n.toNat, ?_⟩
    rw [hn]
    have : ((n.toNat : ℤ) : ℂ) = (n.toNat : ℂ) := by push_cast; rfl
    rw [← this, Int.toNat_of_nonneg hre']
  have hnear : ∀ π π' : RamanujanSelberg.Form k, Sph π.φ → Sph π'.φ → Near π π' → ip a (cuspFormDatum π) = ip a (cuspFormDatum π') := by
    intro π π' hπ hπ' hn
    refine tendsto_nhds_unique (hw _ (finiteNorm_formDatum hO hπ) (hasExponentBound_formDatum hL hπ))
      ((hw _ (finiteNorm_formDatum hO hπ') (hasExponentBound_formDatum hL hπ')).congr fun i => ?_)
    rw [ip_dL_datF_eq_sum_ite_near hO (hs i) hπ, ip_dL_datF_eq_sum_ite_near hO (hs i) hπ', near_sum_congr _ hn]
  let Good : List (RamanujanSelberg.Form k) → Prop := fun Q => AllSpherical Q ∧ NN Q ∧ ∀ q ∈ Q, 1 ≤ (ip a (cuspFormDatum q)).re
  have hbound : ∀ Q, Good Q → (Q.length : ℝ) ≤ nq a := by
    rintro Q ⟨hQs, hQn, hQc⟩
    have hQf := finN_dL hO hQs
    have h0 := nq_nonneg₂ (fin_sub ha hQf)
    rw [nq_sub_expand ha hQf] at h0
    have e1 : nq (dL Q) = Q.length := by unfold nq; rw [ip_dL_self_eq_length hO hQs hQn]; simp
    have e2 : (Q.length : ℝ) ≤ (ip a (dL Q)).re := by
      rw [ip_dL_right_eq_sum hO hQs ha]; exact sum_re_ge Q _ hQc
    linarith
  have hbdd : BddAbove {n : ℕ | ∃ Q, Good Q ∧ Q.length = n} := by
    refine ⟨⌈nq a⌉₊, ?_⟩
    rintro n ⟨Q, hQ, rfl⟩
    exact Nat.cast_le.1 ((hbound Q hQ).trans (Nat.le_ceil _))
  have hne : {n : ℕ | ∃ Q, Good Q ∧ Q.length = n}.Nonempty :=
    ⟨0, [], ⟨fun _ h => by simp at h, List.Pairwise.nil, fun _ h => by simp at h⟩, rfl⟩
  obtain ⟨Q₀, hQ₀, hlen⟩ := Nat.sSup_mem hne hbdd
  have hmax : ∀ π : RamanujanSelberg.Form k, Sph π.φ → 1 ≤ (ip a (cuspFormDatum π)).re → ∃ q ∈ Q₀, Near q π := by
    intro π hπ h1
    by_contra hno
    simp only [not_exists, not_and] at hno
    have hg : Good (π :: Q₀) := ⟨fun f hf => by
        rcases List.mem_cons.1 hf with rfl | hf; exacts [hπ, hQ₀.1 f hf],
      List.Pairwise.cons (fun q hq hn => hno q hq (near_symm hn)) hQ₀.2.1,
      fun f hf => by rcases List.mem_cons.1 hf with rfl | hf; exacts [h1, hQ₀.2.2 f hf]⟩
    have := le_csSup hbdd ⟨π :: Q₀, hg, rfl⟩
    rw [← hlen] at this
    simp at this
  set w : RamanujanSelberg.Form k → ℕ := fun q => ⌊(ip a (cuspFormDatum q)).re⌋₊ with hwdef
  have hwq : ∀ q : RamanujanSelberg.Form k, Sph q.φ → ip a (cuspFormDatum q) = (w q : ℂ) := by
    intro q hq
    obtain ⟨n, hn⟩ := hc q hq
    rw [hwdef]; simp only; rw [hn]; simp
  set P := Q₀.flatMap fun q => List.replicate (w q) q
  have hPs : AllSpherical P := allSpherical_flatMap_replicate hQ₀.1 w
  have hPf := finN_dL hO hPs
  have hXf := fin_sub ha hPf
  have horth : ∀ π : RamanujanSelberg.Form k, Sph π.φ → ip (a - dL P) (cuspFormDatum π) = 0 := by
    intro π hπ
    rw [dataInner_sub_left ha hPf (finiteNorm_formDatum hO hπ), ip_dL_flatMap_replicate hO w hπ hPs]
    by_cases hx : ∃ q ∈ Q₀, Near q π
    · obtain ⟨q₀, hq₀, hn⟩ := hx
      rw [pick Q₀ hQ₀.2.1 (fun q => (w q : ℂ)) hq₀ hn, ← hnear q₀ π (hQ₀.1 q₀ hq₀) hπ hn,
        hwq q₀ (hQ₀.1 q₀ hq₀), sub_self]
    · have h0 : (Q₀.map fun q => if Near q π then (w q : ℂ) else 0).sum = 0 :=
        List.sum_eq_zero fun x hx' => by
          obtain ⟨f, hf, rfl⟩ := List.mem_map.1 hx'
          rw [if_neg fun hn => hx ⟨f, hf, hn⟩]
      rw [h0, sub_zero]
      obtain ⟨n, hn⟩ := hc π hπ
      rcases Nat.eq_zero_or_pos n with rfl | hpos
      · rw [hn]; simp
      · exfalso
        exact hx (hmax π hπ (by rw [hn]; simp; exact_mod_cast hpos))
  refine ⟨P, hPs, ?_⟩
  have e1 : ip (a - dL P) (dL P) = 0 := by
    rw [ip_dL_right_eq_sum hO hPs hXf]
    exact List.sum_eq_zero fun x hx => by
      obtain ⟨f, hf, rfl⟩ := List.mem_map.1 hx; exact horth f (hPs f hf)
  have e2 : ip a (a - dL P) = 0 := by
    refine tendsto_nhds_unique (hw _ hXf (hab.sub (bdP_dL hL hPs))) (tendsto_const_nhds.congr fun i => ?_)
    rw [ip_dL_left_eq_sum hO (hs i) hXf]
    symm
    exact List.sum_eq_zero fun x hx => by
      obtain ⟨f, hf, rfl⟩ := List.mem_map.1 hx
      rw [datumInner_conj_symm hXf (finiteNorm_formDatum hO (hs i f hf)), horth f (hs i f hf), star_zero]
  rw [dataInner_sub_right hXf ha hPf, e1, sub_zero, datumInner_conj_symm ha hXf, e2, star_zero]

end pprime2
end ArtinGaloisProofs.e_core
