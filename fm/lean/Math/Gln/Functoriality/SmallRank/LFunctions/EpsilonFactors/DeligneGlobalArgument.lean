import Gln.Functoriality.SmallRank.LFunctions.EpsilonFactors.AuxiliaryCharacter
set_option autoImplicit false
open scoped NumberField Pointwise Classical Topology
open CharactersWithLocalConditions AutomorphyLiftingStatement WeilDeligneTheory WeilDeligneTheory.F WeilDeligneTheory.A IsDedekindDomain NumberField Finset Filter
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace ClassFieldsTheory.D
instance fiG (L : Fld) [NumberField L] : (Gal L).FiniteIndex := gal_fi inferInstance
abbrev rs {k L : Fld} (h : k ≤ L) (a : Gal k →* ℂˣ) : Gal L →* ℂˣ := a.comp (Subgroup.inclusion (Gal_anti h))
lemma localComponent_restrict_eq_norm (hc : CFT) {x y : Pt} (l : x.IsLocalExtension y) {a : Gal x.k →* ℂˣ} (f : HasFiniteLevel₄ a) (u : x.Kˣ) (b : y.Kˣ)
    (e : (u : x.K) = x.nm y b) : lc y (rs l.1 a) b = lc x a u := by
  obtain ⟨w, rfl⟩ := rec_surj hc y b
  have hw := ((E.memW l).1 w.2).1
  obtain rfl : u = weilReciprocityMap x ⟨w, hw⟩ := Units.ext (e.trans (rec_norm hc x y l _ w rfl).symm)
  rw [lc_rec hc y (f.res _), lc_rec hc x f]; rfl
variable {k : Fld} [NumberField k] {N : Fld} [FiniteDimensional ℚ N] [(Gal N).Normal]
lemma ex_twist (hc : CFT) (hC : Chevalley) (hO : T.OpenSub) (hS : T.Stab) (N : Fld) [FiniteDimensional ℚ N]
    [(Gal N).Normal] (v₀ : Pl k) : ∃ a : Gal k →* ℂˣ, HasFiniteLevel₄ a ∧ (∀ b, lc (ptV k v₀) a b = 1) ∧ ∀ v, ∃ γ : (ptV k v).Kˣ,
    v ≠ v₀ → ∀ (d : Dat k N), ∀ w ∈ placesOver₅ d.le v, ∀ γ', Up (ptV k v) (ptV d.L w) γ γ' → ∀ s,
      ep (ptV d.L w) (lc _ d.χ * lc _ (rs d.le a) * E.om _ s) =
        lc (ptV d.L w) d.χ γ' * E.om (ptV d.L w) s γ' * ep (ptV d.L w) (lc _ (rs d.le a)) := by
  have := fin_dat k N
  obtain ⟨S₁, h1⟩ := ae_unr k N
  have h2 : ∀ᶠ v in cofinite, ∀ d : Dat k N, ∀ w ∈ placesOver₅ d.le v, nPsi (ptV d.L w) (psi (ptV d.L w)) = 0 :=
    eventually_all.2 fun d => ((psi'.ae d.L).image (und (ic d.le))).subset fun v hv => by
      simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_forall] at hv
      obtain ⟨w, hw, e⟩ := hv
      exact ⟨w, e, placeUnder_eq_of_liesOver₂ (mem_placesOverHom.1 hw)⟩
  let S := (S₁ ∪ Set.Finite.toFinset h2).erase v₀
  have : ∀ᶠ c : ℕ in atTop, ∀ d : Dat k N, ∀ v ∈ S, ∀ w ∈ placesOver₅ d.le v,
      2 * (cond (ptV d.L w) (lc _ d.χ) + 1 + nPsi (ptV d.L w) (psi (ptV d.L w))) ≤ c :=
    eventually_all.2 fun d => (eventually_all_finset _).2 fun v _ => (eventually_all_finset _).2 fun w _ =>
      tendsto_natCast_atTop_atTop.eventually_ge_atTop _
  obtain ⟨c, h3, h4⟩ := (this.and (eventually_ge_atTop 2)).exists
  obtain ⟨a, fa, a1, a2, a3⟩ := ex_alpha hc hC hO v₀ S (notMem_erase _ _) c
  refine ⟨a, fa, a1, fun v => ?_⟩
  have ca := lc_cont hc (ptV k v) fa
  by_cases hv : v ∈ S
  · obtain ⟨⟨γ, g1⟩, g2⟩ := hS (ptV k v) _ _ _ (psi_good _) (psi'.sd _ _ (psi_good _)).1 ca (h4.trans (a2 v hv))
    exact ⟨γ, fun _ d w hw γ' u s => st_S hS (mid_le d.le hw) (α := lc (ptV k v) a) (lc_cont hc _ d.fl)
      (lc_cont hc _ (fa.res _)) (localComponent_restrict_eq_norm hc (mid_le d.le hw) fa) g1 (g2 γ g1).1
      ((h3 d v hv w hw).trans (Nat.cast_le.2 (a2 v hv))) u s⟩
  · obtain ⟨π, hπ⟩ := ex_pi v
    refine ⟨π ^ (cond (ptV k v) (lc (ptV k v) a) : ℤ), fun ne d w hw γ' u s => ?_⟩
    simp only [S, mem_erase, ne, ne_eq, not_false_eq_true, true_and, mem_union, not_or, Set.Finite.mem_toFinset,
      Set.mem_compl_iff, not_not] at hv
    have i := h1 v hv.1 _ (under_prime_eq_of_mem_placesOver d.le hw)
    exact st_T hc (mid_le d.le hw) (fun g hg => d.n (i hg.1)) (α := lc (ptV k v) a) (χ := lc (ptV d.L w) d.χ) ca
      ((lc_unr hc (ptV d.L w) d.fl).2 fun g hg => d.triv g (i hg.1)) (lc_cont hc _ (fa.res _))
      (localComponent_restrict_eq_norm hc (mid_le d.le hw) fa) (a3 v (by simp [S, hv.1, ne]; exact hv.2))
      ((completion_ord_zpow π _).trans (by rw [hπ, mul_one]; rfl)) (hv.2 d w hw) u s
set_option maxHeartbeats 1000000 in
theorem dg [IsTotallyComplex k] (hc : CFT) (hC : Chevalley) (hO : T.OpenSub) (hF : T.HeckeFunctionalEquation₃) (hL : T.LogEulerTermsSummable) (hS : T.Stab)
    (hN : T.TateNe) (hV : T.GlobalTransferIdeles) (N : Fld) [FiniteDimensional ℚ N] [(Gal N).Normal] (v₀ : Pl k) :
    ∃ Λ : ∀ (L : Fld) [NumberField L], k ≤ L → ℂ, (∀ (L : Fld) [NumberField L] h, Λ L h ≠ 0) ∧
    ∀ (I : Type) [Fintype I] (m : I → ℤ) (d : I → Dat k N), Rel k m (fun i => (d i).χ) → ∀ s,
      ∏ i, (Λ (d i).L (d i).le * ∏ w ∈ placesOver₅ (d i).le v₀,
        ep (ptV (d i).L w) (lc _ (d i).χ * E.om _ s)) ^ m i = 1 := by
  have := fin_dat k N
  obtain ⟨a, fa, a1, H⟩ := ex_twist hc hC hO hS N v₀
  choose γ hγ using H
  have f2 := fun d : Dat k N => d.fl.mul (fa.res (Gal_anti d.le))
  obtain ⟨Z, z1, z2⟩ := ((eventually_all.2 fun d : Dat k N =>
    (tends_bi (h := d.le)).eventually (eventually_functionalEquation hF ((f2 d).hk hc))).and (eventually_ge_atTop {v₀})).exists
  choose g hg using fun v => rec_surj hc (ptV k v) (γ v)
  choose c c0 hc' using fun (L : Fld) (_ : NumberField L) v => eig_ind (Gal k) (Gal L) ⟨g v, weilGroup_le_galoisGroup₂ _ (g v).2⟩
  refine ⟨fun (L : Fld) [i : NumberField L] h => ∏ v ∈ Z.erase v₀, (∏ w ∈ placesOver₅ h v, ep (ptV L w) (lc _ (rs h a))) / c L i v,
    fun L i h => prod_ne_zero_iff.2 fun v _ => div_ne_zero
      (prod_ne_zero_iff.2 fun w _ => localEpsilon_ne_zero hN _ (lc_cont hc _ (fa.res _))) (c0 L i v), fun I _ m d R s => ?_⟩
  have E1 := (R.tw (fun i => (d i).le) a).eps (fun i => (d i).le) hc hL hN (fun i => f2 (d i)) (fun i => z1 (d i)) s
  let χ' := fun d : Dat k N => d.χ.comp (Subgroup.subgroupOfEquivOfLe (Gal_anti d.le)).toMonoidHom
  have c1 : ∀ (d : Dat k N) (g : (Gal d.L).subgroupOf (Gal k)) (g' : Gal d.L), ((g : Gal k) : G) = g' →
      χ' d g = d.χ g' := fun d g g' e => congrArg d.χ (Subtype.ext e)
  let V := fun (d : Dat k N) v => (MonoidHom.transfer (χ' d) ⟨g v, weilGroup_le_galoisGroup₂ _ (g v).2⟩ : ℂ) * c d.L inferInstance v
  have E2 : ∀ v, ∏ i, V (d i) v ^ m i = 1 := fun v => eig_rel m (fun i => hc' _ _ v _ _ (c1 (d i)))
    (fun i => mul_ne_zero (Units.ne_zero _) (c0 _ _ _)) fun n => R _ (pow_mem (weilGroup_le_galoisGroup₂ _ (g v).2) n)
  have E3 := fun v => R.pw (fun i => (d i).le) (E.om (ptV k v) s (γ v)).ne_zero
  have K : ∀ d : Dat k N, ∏ w ∈ Z.biUnion (placesOver₅ d.le), ep (ptV d.L w) (lc _ (d.χ * rs d.le a) * E.om _ s) =
      ((∏ v ∈ Z.erase v₀, (∏ w ∈ placesOver₅ d.le v, ep (ptV d.L w) (lc _ (rs d.le a))) / c d.L inferInstance v) *
      ∏ w ∈ placesOver₅ d.le v₀, ep (ptV d.L w) (lc _ d.χ * E.om _ s)) * (∏ v ∈ Z.erase v₀, V d v) *
      ∏ v ∈ Z.erase v₀, (E.om (ptV k v) s (γ v) : ℂ) ^ (Gal d.L).relIndex (Gal k) := fun d => by
    have lm : ∀ w, lc (ptV d.L w) (d.χ * rs d.le a) = lc (ptV d.L w) d.χ * lc (ptV d.L w) (rs d.le a) := fun w =>
      congrArg (MonoidHom.comp · _) (hecke_mul d.fl (fa.res _))
    rw [prod_biUnion (t := placesOver₅ d.le) fun v _ v' _ ne => disjoint_left.2 fun w a b =>
      ne ((placeUnder_eq_of_liesOver₂ (mem_placesOverHom.1 a)).symm.trans (placeUnder_eq_of_liesOver₂ (mem_placesOverHom.1 b))), ← mul_prod_erase Z _ (z2 (mem_singleton_self _)),
      mul_comm (∏ v ∈ Z.erase v₀, _ / c d.L _ v), mul_assoc, mul_assoc, ← prod_mul_distrib, ← prod_mul_distrib]
    refine congrArg₂ _ (prod_congr rfl fun w hw => ?_) (prod_congr rfl fun v hv => ?_)
    · obtain ⟨n, hn⟩ := exists_localNorm_hom (mid_le d.le hw)
      rw [lm, show lc (ptV d.L w) (rs d.le a) = 1 from MonoidHom.ext fun b =>
        (localComponent_restrict_eq_norm hc (mid_le d.le hw) fa _ b (hn b)).trans (a1 _)]
      exact congrArg (fun η => ep _ (η * _)) (MonoidHom.ext fun _ => mul_one _)
    obtain ⟨b, hb⟩ := ex_up d.le v (γ v)
    have hF : HasFiniteLevel₄ (MonoidHom.transfer (χ' d)) := ⟨N, inferInstance, transfer_eq_one_of_trivial_on_normal₂ fun g hg => d.triv _ hg⟩
    have e1 := (lc_rec hc (ptV k v) hF (g v)).symm.trans ((congrArg _ (hg v)).trans
      (hV k d.L d.le N inferInstance d.χ _ d.triv (c1 d) v (γ v) b hb))
    have e2 : ∏ w ∈ placesOver₅ d.le v, (E.om (ptV d.L w) s (b w) : ℂ) =
        (E.om (ptV k v) s (γ v) : ℂ) ^ (Gal d.L).relIndex (Gal k) := by
      rw [← idx_sum d.le v, ← prod_pow_eq_pow_sum]
      refine prod_congr rfl fun w hw => ?_
      rw [normCharacter_inclusion_eq_pow (mid_le d.le hw) (hb w hw), Units.val_pow_eq_pow_val, coe_normCharacter_eq_cpow, coe_normCharacter_eq_cpow,
        show (mid d.le hw).q = (ptV k v).q from (liesOver_points_of_mem_placesOver d.le hw).q]; rfl
    rw [prod_congr rfl fun w hw => (congrArg (fun η => ep _ (η * _)) (lm w)).trans
      (hγ v (ne_of_mem_erase hv) d w hw _ (hb w hw) s), prod_mul_distrib, prod_mul_distrib, e2, ← Units.coe_prod]
    have := c0 d.L inferInstance v
    simp only [V]
    rw [show MonoidHom.transfer (χ' d) _ = ∏ w ∈ placesOver₅ d.le v, lc (ptV d.L w) d.χ (b w) from e1]
    field_simp
  simp only [K, mul_zpow _ (∏ _ ∈ Z.erase v₀, _), prod_mul_distrib, ← prod_zpow] at E1
  rw [Finset.prod_comm.trans (prod_eq_one fun v _ => E2 v), Finset.prod_comm.trans (prod_eq_one fun v _ => E3 v),
    mul_one, mul_one] at E1
  exact E1
end ClassFieldsTheory.D
