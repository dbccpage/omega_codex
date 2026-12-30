import Gln.ArtinConjecture.AllFieldsProofs.GaloisPoints.GenericPoints.Span
import Gln.ArtinConjecture.AllFields.GaloisPoints.PointsAndPrimes
import Gln.ArtinConjecture.AllFields.GaloisPoints.NonSpanningLocus
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.YSeeds
open ArtinAllFields ArtinAllFields.Gal ArtinSoluble ArtinSoluble.CA IsLocalRing Module
variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {F : Fld E} {n : ℕ} {b : Frame F} {S : F.Lev} {z : Point (Y n b S)}

theorem prime_mem_primes {w : Place p} (hw : w ∈ S) : F.prime w ∈ S.primes := by
  rw [Fld.Lev.mem_primes, ← F.mover_smul]
  exact (S.isLevel.1.stable.smul_mem_iff (F.mover_mem w)).2 hw

theorem apart_ne (h : z.IsSeed) {v : F.Prime} (hv : v ∈ S.primes) {i l : Fin (n + 1)} (ne : i ≠ l) :
    ∃ g ∈ Dec v, F.ε g = 1 ∧ z.pt.χ i g ≠ z.pt.χ l g := by
  by_contra! k
  refine ne (Finset.singleton_injective (h.apart v hv {i} {l} rfl fun g hg he => ?_))
  simp only [Finset.prod_singleton, δ_eq_χ h.le, k g hg he]

theorem not_collides (h : z.IsSeed) {i l : Fin (n + 1)} (ne : i ≠ l) : ∀ w ∈ S, ¬ S.Collides (z.characterRatioPrimes i l) w := fun w hw c => by
  obtain ⟨g, hg, -, hne⟩ := apart_ne h (prime_mem_primes hw) ne
  exact hne ((collides_spots h.le w).1 c g hg)

theorem isLink_step (h : z.IsSeed) (j : Fin n) : S.IsLink (z.characterRatioPrimes j.castSucc j.succ) := by
  obtain ⟨i, -, hl, hu⟩ := h.seed j.succ (Nat.succ_pos _)
  rwa [hu j.castSucc Fin.castSucc_lt_succ (h.chain _ _ rfl)]

theorem corank_eq (ok : Ok n b S) (h : z.IsSeed) {i l : Fin (n + 1)} (hil : i < l) :
    z.corank i l = if i.1 + 1 = l.1 then 1 else 0 := by
  obtain ⟨hz, hs⟩ := zeta_mem_spots h.le ok hil (not_collides h hil.ne)
  obtain ⟨j, rfl⟩ := Fin.exists_succ_eq.2 (Fin.ne_zero_of_lt hil)
  obtain ⟨k, -, hlink, hu⟩ := h.seed j.succ (Nat.succ_pos _)
  split_ifs with e
  · obtain rfl : i = j.castSucc := Fin.ext (by simpa using e)
    exact hs.1 (BaseChange₃.isSimple_of_isLink (isLink_step h j))
  · by_contra k0
    have := hu i hil (hz.2 (Nat.pos_of_ne_zero k0))
    have := hu j.castSucc Fin.castSucc_lt_succ (h.chain _ _ rfl)
    subst this
    exact e (by simp [*])

theorem coranks_eq (ok : Ok n b S) (h : z.IsSeed) : z.coranks = n := by
  rw [Point.coranks, Fin.sum_univ_succ]
  have h0 : ∑ i ∈ Finset.Iio (0 : Fin (n + 1)), z.corank i 0 = 0 := Finset.sum_eq_zero fun i hi => absurd (Finset.mem_Iio.1 hi) (Fin.not_lt_zero i)
  have h1 (j : Fin n) : ∑ i ∈ Finset.Iio j.succ, z.corank i j.succ = 1 := by
    rw [Finset.sum_eq_single j.castSucc]
    · rw [corank_eq ok h Fin.castSucc_lt_succ, if_pos (by simp)]
    · intro i hi ne
      rw [corank_eq ok h (Finset.mem_Iio.1 hi), if_neg]
      exact fun e => ne (Fin.ext (by simpa using e))
    · exact fun hj => absurd (Finset.mem_Iio.2 Fin.castSucc_lt_succ) hj
  simp [h0, h1]

theorem sep_deep (h : z.IsSeed) {w : F.Prime} (hw : w ∈ S.primes) (hd : Deep w) : z.pt.Sep w := by
  intro i l ne
  rw [isUnit_iff_ne_zero, sub_ne_zero]
  intro e
  obtain ⟨g, hg, -, hne⟩ := apart_ne h hw ne
  exact hne (collides_of_frob h.le hd e g hg)

theorem exists_wild (hb : F.IsBase (n + 1) b.A) (s : Bool) :
    (∃ v : F.Prime, Wild v ∧ up v = s ∧ v.place ∈ b.A) ∧ ∃ v : F.Prime, Wild v ∧ up v = s ∧ v.place ∉ b.A := by
  classical
  let W := (wildLev F).primes.filter (up · = s)
  have hH : ∑ v ∈ W.filter (·.place ∈ b.A), v.place.locDeg F.G = F.degOn (b.A ∩ E.P) := by
    cases s
    on_goal 1 => rw [← hb.half_eq]
    all_goals
      refine (finsum_cond_eq_sum_of_cond_iff _ fun {v} _ => ?_).symm
      have := @hb.subset v.place
      simp only [W, Finset.mem_filter, mem_wildLev, Wild, up, ImagQuad.ConjugatePlaces, Set.mem_inter_iff, Set.mem_sdiff, decide_eq_true_eq, decide_eq_false_iff_not]
      tauto
  have tot := Finset.sum_filter_add_sum_filter_not W (·.place ∈ b.A) (·.place.locDeg F.G)
  rw [hH, sum_locDeg F s] at tot
  have pos : 0 < F.d := lt_of_lt_of_le (by positivity) (NonSpan.d_large hb).1
  have ge := hb.half_ge
  have le := hb.half_le
  refine ⟨?_, ?_⟩
  · obtain ⟨v, hv⟩ := Finset.nonempty_of_sum_ne_zero (hH.trans_ne (by omega))
    simp only [W, Finset.mem_filter, mem_wildLev] at hv
    exact ⟨v, hv.1.1, hv.1.2, hv.2⟩
  · obtain ⟨v, hv⟩ := Finset.nonempty_of_sum_ne_zero (s := W.filter (¬ ·.place ∈ b.A)) (f := (·.place.locDeg F.G)) (by omega)
    simp only [W, Finset.mem_filter, mem_wildLev] at hv
    exact ⟨v, hv.1.1, hv.1.2, hv.2⟩

theorem spans_of_seed (ok : Ok n b S) (h : z.IsSeed) : z.pt.Spans := by
  have t0 := (I0_le_iff.1 h.le).2
  have pt := z.isPt
  have om (g g' : F.G) : (z.pt.x (g * g')).y = triangularAlgebraMul 0 (z.pt.x g).y (z.pt.x g').y := by rw [pt.mul, groupMul_y_eq_algebraMul, t0]
  have chimul (i) (g g' : F.G) : z.pt.χ i (g * g') = z.pt.χ i g * z.pt.χ i g' := by
    simp only [GPt.χ, om, diag_twistedMul_zero]
  have chione (i) : z.pt.χ i 1 = 1 := by simp [GPt.χ, pt.one]
  obtain ⟨v₀, hv₀, -, -⟩ := (exists_wild ok.base true).1
  have hv₀ : v₀ ∈ S.primes := hv₀.mem S
  set 𝒜 := Submodule.span z.k ((fun g => (z.pt.x g).y) '' {g | F.ε g = 1}) with h𝒜
  have mem (g : F.G) (hg : F.ε g = 1) : (z.pt.x g).y ∈ 𝒜 := Submodule.subset_span ⟨g, hg, rfl⟩
  refine eq_top_of_layers 𝒜 (by simpa [pt.one] using mem 1 (map_one _)) ?_ (fun a c ne => ?_) fun a c hd => ?_
  · intro x hx y hy
    induction hx using Submodule.span_induction with
    | zero => simp
    | add u w _ _ hu hw => rw [add_orderMul]; exact add_mem hu hw
    | smul r u _ hu => rw [smul_orderMul]; exact Submodule.smul_mem _ r hu
    | mem u hu =>
      obtain ⟨g, hg, rfl⟩ := hu
      induction hy using Submodule.span_induction with
      | zero => simp
      | add u w _ _ hu hw => rw [orderMul_add]; exact add_mem hu hw
      | smul r u _ hu => rw [orderMul_smul]; exact Submodule.smul_mem _ r hu
      | mem w hw =>
        obtain ⟨g', hg', rfl⟩ := hw
        have := mem (g * g') (by simp only [Set.mem_ofPred_eq] at hg hg'; rw [map_mul, hg, hg', one_mul])
        rwa [om] at this
  · obtain ⟨g, -, hg, hne⟩ := apart_ne h hv₀ ne
    exact ⟨_, mem g hg, hne⟩
  · have ne : a ≠ c := by rintro rfl; simp [dst] at hd
    have adj : a.1 + 1 = c.1 ∨ c.1 + 1 = a.1 := by unfold dst at hd; omega
    obtain ⟨γ, -, hγ, hγne⟩ := apart_ne h hv₀ ne
    by_contra! k
    let lam := (z.pt.x γ).y a c / (z.pt.χ a γ - z.pt.χ c γ)
    have yac (g : F.G) (hg : F.ε g = 1) : (z.pt.x g).y a c = lam * (z.pt.χ a g - z.pt.χ c g) := by
      have := k _ (mem γ hγ) _ (mem g hg)
      change (z.pt.χ a γ - z.pt.χ c γ) * _ - (z.pt.χ a g - z.pt.χ c g) * _ = 0 at this
      simp only [lam]
      field_simp [sub_ne_zero.2 hγne]
      linear_combination this
    have hm := sub_mem (entry_mem_arrows h.le adj) (Submodule.smul_mem _ lam (cobd_mem_arrows h.le a c))
    obtain ⟨coc, -, -, -, loc, -⟩ := hm
    set B := ((z.pt.entry a c, fun v => -z.pt.k v a c) - lam • ((fun g => z.pt.ratio a c g - 1),
        fun v => if Wild v ∧ up v = decide (c < a) then (1 : z.k) else 0) : (F.G → z.k) × (F.Prime → z.k)) with hB
    have inv (g : F.G) : z.pt.χ c g * z.pt.χ c g⁻¹ = 1 := by rw [← chimul, mul_inv_cancel, chione]
    have B0 (g : F.G) (hg : F.ε g = 1) : B.1 g = 0 := by
      simp only [hB, Prod.fst_sub, Prod.smul_fst, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, GPt.entry, GPt.ratio, yac g hg]
      linear_combination -lam * inv g
    obtain ⟨rmul, rγ⟩ : (∀ g g', z.pt.ratio a c (g * g') = z.pt.ratio a c g * z.pt.ratio a c g') ∧ z.pt.ratio a c γ ≠ 1 := by
      refine ⟨fun g g' => by simp only [GPt.ratio, mul_inv_rev, chimul]; ring, fun e => hγne ?_⟩
      simp only [GPt.ratio] at e
      linear_combination z.pt.χ c γ * e - z.pt.χ a γ * inv γ
    have B1 (g : F.G) : B.1 g = 0 := by
      have e1 := coc γ g
      have e2 := coc g (g⁻¹ * γ * g)
      rw [show g * (g⁻¹ * γ * g) = γ * g by group, e1, B0 γ hγ,
        B0 (g⁻¹ * γ * g) (by rw [map_mul, map_mul, hγ, mul_one, ← map_mul, inv_mul_cancel, map_one])] at e2
      by_contra hne
      exact rγ (mul_right_cancel₀ hne (by linear_combination e2))
    have key (v : F.Prime) (hv : Wild v) (hu : up v = decide (c < a)) : z.pt.k v a c = -lam := by
      obtain ⟨g, hg, -, hgne⟩ := apart_ne h (hv.mem S) ne
      have e := loc v ⟨hv, hu⟩ g hg
      rw [B1] at e
      have : B.2 v = 0 := by
        refine (mul_eq_zero.1 e.symm).resolve_left fun e' => hgne ?_
        simp only [GPt.ratio] at e'
        linear_combination z.pt.χ c g * e' - z.pt.χ a g * inv g
      simp only [hB, Prod.snd_sub, Prod.smul_snd, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, if_pos (⟨hv, hu⟩ : Wild v ∧ up v = decide (c < a))] at this
      linear_combination -this
    obtain ⟨⟨v, hv, hu, hvA⟩, w, hw, hu', hwA⟩ := exists_wild ok.base (decide (c < a))
    refine NonSpan.flag_ne z v w hw hvA hwA a c ?_ adj ((key v hv hu).trans (key w hw hu').symm)
    rw [hu', Out]
    rcases lt_or_gt_of_ne ne with l | l <;> simp [l, l.not_gt]

end ArtinAllFieldsProofs.YSeeds
