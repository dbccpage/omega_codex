import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwentyThree.Part19.RadicialLayerResidues

noncomputable section
namespace ProPGrothendieck.CurveTowers.W
open Filter ProPGrothendieck.CurveTowers.F ProPGrothendieck.CurveTowers.T.K Multiplicative
open ProPGrothendieck.CurveTowers.A.P (Su DistinguishedElements)
open AbsoluteGrothendieck.L0 (Qb)
theorem fn_rep {G : Type} [Group G] {I O U : Subgroup G} (on : ∀ u ∈ U, ∃ d ∈ I, u * d⁻¹ ∈ O) (le : O ≤ U) {n : ℕ} (n0 : n ≠ 0) (ri : O.relIndex U = n) :
    ∃ f : Fin n → U, (∀ i, (f i).1 ∈ I) ∧ Function.Bijective fun i => (f i : U ⧸ O.subgroupOf U) := by
  have : ∀ c : U ⧸ O.subgroupOf U, ∃ g : U, g.1 ∈ I ∧ (g : U ⧸ O.subgroupOf U) = c := fun c => by
    obtain ⟨u, rfl⟩ := QuotientGroup.mk_surjective c
    obtain ⟨d, dI, m⟩ := on u⁻¹.1 u⁻¹.2
    have dU : d⁻¹ ∈ U := by simpa using U.mul_mem u.2 (le m)
    exact ⟨⟨d⁻¹, dU⟩, I.inv_mem dI, (QuotientGroup.eq.2 (Subgroup.mem_subgroupOf.2 (by simpa using m))).symm⟩
  choose g gI gc using this
  have : Finite (U ⧸ O.subgroupOf U) := Nat.finite_of_card_ne_zero (ri.trans_ne n0)
  have e : (U ⧸ O.subgroupOf U) ≃ Fin n := Finite.equivFinOfCardEq ri
  exact ⟨g ∘ e.symm, fun i => gI _, by simpa [gc, Function.comp_def] using e.symm.bijective⟩
variable {p : ℕ} [hp : Fact p.Prime] {Y : Su p} {T : BranchedGaloisCover (Qb p) Y.Q} {v : AbsoluteValue T.KK ℝ} {D : Derivation (Qb p) T.KK T.KK} {ζ : ℕ → Qb p} {O U : Subgroup Y.Q}
theorem norm_mem_fixedField_and_congr_pow (na : IsNonarchimedean v) [(O.subgroupOf U).FiniteIndex] {n : ℕ} {f : Fin n → U} (fI : ∀ i, (f i).1 ∈ DistinguishedElements T v) (fb : Function.Bijective fun i => (f i : U ⧸ O.subgroupOf U)) {b : T.KK}
    (hb : b ∈ fx (Qb p) T.af O) (b1 : v b ≤ 1) : ∏ i, T.af (f i) b ∈ fx (Qb p) T.af U ∧ fnC v (∏ i, T.af (f i) b) (b ^ n) := by
  refine ⟨(tower_mem_fixedField_iff T _ _).2 fun d o => ?_, by simpa using fnC.prod na Finset.univ fun i _ => fnC.of na b1 (fI i b b1)⟩
  simpa using act_prod_eq_transfer_mul_prod (T.af.comp U.subtype) (O.subgroupOf U) (1 : _ →* Multiplicative ℤ_[p]) (1 : _ →* T.KK) (fun _ _ => map_one _) (w := b) (fun a => by simpa using (tower_mem_fixedField_iff T _ _).1 hb _ a.2) f fb ⟨d, o⟩
theorem exists_kummerRoot_abv_eq_one (cv : ∀ c : Qb p, v (algebraMap _ _ c) = ‖c‖) (z : ∀ m, IsPrimitiveRoot (ζ m) (p ^ m) ∧ ζ (m + 1) ^ p = ζ m) {s : T.KK} (sm : IsSmoothWithCoordinate v D (fx _ T.af O) s) {l : O →* Multiplicative ℤ_[p]} {y : T.KK}
    (k : Km T ζ l 1 y) : ∃ y, Km T ζ l 1 y ∧ v y = 1 := by
  have m : y ^ p ∈ fx (Qb p) T.af O := (tower_mem_fixedField_iff T _ _).2 fun d o => (g2_kf z (isKummerRoot_pow z k _) ⟨d, o⟩).2 (by simp)
  obtain ⟨N, ϖ, -, mem, -, h⟩ := sm.2.1 {⟨_, m⟩}
  obtain ⟨n, hn⟩ := (h _ (mem _ (Finset.mem_singleton_self _))).1 (pow_ne_zero _ k.1)
  obtain ⟨c, hc⟩ := IsAlgClosed.exists_pow_nat_eq (ϖ ^ n) hp.out.pos
  have e : ‖c‖ = v y := (pow_left_inj₀ (norm_nonneg c) (v.nonneg y) hp.out.ne_zero).1 (by rw [← norm_pow, hc, norm_zpow, ← hn, map_pow])
  have c0 : c ≠ 0 := norm_ne_zero_iff.1 (e ▸ (v.pos k.1).ne')
  exact ⟨c⁻¹ • y, ⟨smul_ne_zero (inv_ne_zero c0) k.1, fun d => by rw [Algebra.smul_def, map_mul, T.lin.1, k.2, ← Algebra.smul_def, smul_comm, Algebra.smul_def c⁻¹ y]⟩, by
    rw [Algebra.smul_def, map_mul, cv, norm_inv, e, inv_mul_cancel₀ (v.pos k.1).ne']⟩
theorem fn_of (lu : CurveTowers.T.K.SmoothLayersFormModPower) : NormFormsOnRadicialLayer := fun p _ Y T v D ζ U s na cv z sm O C s' e l ξ le on ri hs' h => by
  obtain ⟨⟨I, hI, -, -⟩, -, lay, ku⟩ := lu p Y T v D ζ U s na cv z sm
  have vp : v p < 1 := (absoluteValue_prime_pos_le_half cv).2.trans_lt (by norm_num)
  have q0 : p ^ C ≠ 0 := pow_ne_zero _ (Fact.out : p.Prime).ne_zero
  have LE : fx (Qb p) T.af U ≤ fx (Qb p) T.af O := fun a m => (tower_mem_fixedField_iff T _ _).2 fun d o => (tower_mem_fixedField_iff T _ _).1 m d (le o)
  have fi : (O.toSubgroup.subgroupOf U).FiniteIndex := ⟨ri.trans_ne q0⟩
  obtain ⟨f, fI, fb⟩ := fn_rep (I := I) (fun u m => (on u m).imp fun d a => ⟨(Set.ext_iff.1 hI d).2 a.1, a.2⟩) le q0 ri
  replace fI : ∀ i, (f i).1 ∈ DistinguishedElements T v := fun i => (Set.ext_iff.1 hI _).1 (fI i)
  have s1 := fnC.of na sm.1.2.1 h
  have rd : ResidueNotPthPower v (fx _ T.af O) s' := ⟨hs', fn_l1 q0 s1.1, fun b hb => not_lt.1 fun lt => by
    have c : fnC v (b ^ p) s' := fnC.of na (fn_l1 q0 s1.1) (by rw [v.map_sub]; exact lt)
    have nm := norm_mem_fixedField_and_congr_pow na fI fb hb (fn_l1 (Fact.out : p.Prime).ne_zero c.1)
    exact absurd (((nm.2.pow na p).tr na (by rw [← pow_mul, mul_comm, pow_mul]; exact c.pow na _)).tr na s1).sy.2.2 (not_lt.2 (sm.1.2.2 _ nm.1))⟩
  obtain ⟨s'', sm''⟩ := (lay O le).1
  have smO : IsSmoothWithCoordinate v D (fx _ T.af O) s' := ((s0_holds p _ v D _ Y.odd na cv s'' sm'').2 s' hs').2.2 rd
  refine ⟨smO, fun a ha a' ha' a1 k => fn_df Y.odd na cv vp LE sm smO C h ha ha' a1 k, fun cl ⟨h', _, nd⟩ ld => ?_⟩
  obtain ⟨-, -, -, kuO⟩ := lu p Y T v D ζ O s' na cv z smO
  obtain ⟨y0, k0⟩ := (kuO l 1 cl).1
  obtain ⟨y, ky, y1⟩ := exists_kummerRoot_abv_eq_one cv z smO k0
  have hg : y ^ p ∈ fx (Qb p) T.af O := (tower_mem_fixedField_iff T _ _).2 fun d o => (g2_kf z (isKummerRoot_pow z ky _) ⟨d, o⟩).2 (by simp)
  have g1 : v (y ^ p) = 1 := by rw [map_pow, y1, one_pow]
  have tf := act_prod_eq_transfer_mul_prod (T.af.comp U.toSubgroup.subtype) _ (l.comp (Subgroup.subgroupOfEquivOfLe h').toMonoidHom) ((algebraMap _ T.KK).toMonoidHom.comp (g2c (z 1).1.1)) (fun a b => T.lin.1 _ _) (w := y)
    (fun a => (ky.2 ⟨a.1.1, a.2⟩).trans (Algebra.smul_def _ _)) f fb
  obtain ⟨N, hN⟩ : ∃ N, N = ∏ i, T.af (f i) y := ⟨_, rfl⟩
  have N0 : N ≠ 0 := hN ▸ Finset.prod_ne_zero_iff.2 fun i _ => (map_ne_zero _).2 ky.1
  have dv : ∀ d, (p : ℤ_[p]) ^ 1 ∣ ((l.comp (Subgroup.subgroupOfEquivOfLe h').toMonoidHom).transfer d).toAdd - ((e d).toAdd.appr 1 : ℕ) := fun d => by
    have := dvd_add (nd d) (by simpa using g2_as (e d).toAdd 1)
    rwa [sub_add_sub_cancel, ← pow_one (p : ℤ_[p])] at this
  have kN : Km T ζ e 1 N := ⟨N0, fun d => hN ▸ (tf d).trans ((congrArg (fun c : Qb p => algebraMap _ T.KK c * _) (g2_ap (z 1).1.1 (dv d))).trans (Algebra.smul_def _ _).symm)⟩
  have pd : ∀ {t : T.KK}, t ≠ 0 → v (p ^ 1 * t) < v t := fun t0 => by rw [pow_one, map_mul]; exact mul_lt_of_lt_one_left (v.pos t0) vp
  have ldN := (ku e 1 ld.1).2 _ N kN (pd sm.2.2.2.1)
  obtain ⟨m, h1, h2⟩ := (ld.2.and ldN.2).exists
  obtain ⟨w, kw⟩ := (ku e m ld.1).1
  have cmp := absoluteValue_sub_lt_of_lt₂ na (h2 w kw) (h1 w kw)
  rw [sub_sub_sub_cancel_left] at cmp
  have nm := norm_mem_fixedField_and_congr_pow na fI fb hg g1.le
  rw [show ∏ i, T.af (f i) (y ^ p) = N ^ p by rw [hN, ← Finset.prod_pow]; simp only [map_pow]] at nm
  have P := fn_df Y.odd na cv vp LE sm smO C h nm.1 hg nm.2.1 (by rw [v.map_sub]; exact nm.2.2.2)
  have a1 : v (N ^ p) = 1 := g2_one na nm.2.2.2 (by rw [map_pow, g1, one_pow])
  refine ⟨D (y ^ p) / D s' / y ^ p, div_mem (div_mem (smO.2.2.2.2 _ hg).1 (smO.2.2.2.2 _ hs').1) hg, ?_, ?_⟩
  · have := (kuO l 1 cl).2 _ y ky (pd smO.2.2.2.1)
    rwa [show (p : T.KK) ^ 1 * D y / y = D (y ^ p) / D s' / y ^ p * D s' by rw [div_right_comm, div_mul_cancel₀ _ smO.2.2.2.1, g2_dp D ky.1 p, pow_one, mul_div_assoc]] at this
  · have Z1 : v (D (N ^ p) / D s) ≤ 1 := by
      rw [map_div₀]; exact div_le_one_of_le₀ ((sm.2.2.2.2 _ nm.1).2.trans (by rw [a1, one_mul])) (v.nonneg _)
    have c1 := (fnC.of na Z1 P).mul na nm.2
    have e1 : v ((D (y ^ p) / D s' / y ^ p) ^ p ^ C - D (N ^ p) / D s / N ^ p) < 1 := by
      rw [div_pow, div_sub_div _ _ (pow_ne_zero _ (pow_ne_zero _ ky.1)) (pow_ne_zero _ N0), map_div₀, map_mul, a1, map_pow v (y ^ p), g1, one_pow, one_mul, div_one, mul_comm ((y ^ p) ^ p ^ C)]
      exact c1.2.2
    have e2 : v (D (N ^ p) / D s / N ^ p - ξ) < 1 := by
      rw [show ξ * D s - p ^ 1 * D N / N = (ξ - D (N ^ p) / D s / N ^ p) * D s by rw [sub_mul, div_right_comm, div_mul_cancel₀ _ sm.2.2.2.1, g2_dp D N0 p, pow_one, mul_div_assoc], map_mul] at cmp
      rw [v.map_sub]; exact lt_of_mul_lt_mul_right (by rwa [one_mul]) (v.nonneg _)
    simpa using g2_ad na e1 e2
end ProPGrothendieck.CurveTowers.W
